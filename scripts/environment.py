#!/usr/bin/env python3
"""Build the locked development image and expose its identity to callers."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import uuid


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "environment/toolchain.lock.json"
PROBE_TIMEOUT = 60
RUN_TIMEOUT = 10800
CLEANUP_TIMEOUT = 30


def publish(path, report):
    temporary = path.with_name(f".{path.name}.{uuid.uuid4().hex}.tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(path)


def identity():
    raw = LOCK.read_bytes()
    lock = json.loads(raw)
    digest = hashlib.sha256(raw).hexdigest()
    recipe = (ROOT / "environment/Dockerfile").read_bytes()
    build_digest = hashlib.sha256(raw + b"\0" + recipe).hexdigest()
    return lock, digest, f"cpp-contracts-toolchain:{build_digest[:16]}"


def smoke(args, lock, image):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    report_path = output / "environment-report.json"
    initial = {"schema_version": 1, "purpose": "environment-smoke", "status": "running", "profile_results": []}
    publish(report_path, initial)
    container = f"cpp-contracts-smoke-{uuid.uuid4().hex}"
    receipt = output / f"{container}.json"
    failure = None
    completed_report = None

    def fail(error):
        try:
            report = json.loads((receipt if receipt.exists() else report_path).read_text())
        except (OSError, ValueError):
            report = dict(initial)
        if not isinstance(report, dict):
            report = dict(initial)
        report.update(status="tool-error", error=str(error))
        report.pop("environment_cache_key", None)
        for profile in report.get("profile_results", []):
            if profile.get("status") == "running":
                profile.update(status="tool-error", error=str(error))
        publish(report_path, report)

    try:
        profiles = json.loads((ROOT / "environment/profiles.json").read_text())
        initial.update(profiles=profiles,
                       profile_results=[{"dialect": dialect, "mode": mode, "status": "unexamined"}
                                        for dialect in profiles["dialects"] for mode in profiles["modes"]])
        publish(report_path, initial)
        selected_image = lock["base_image"] if args.extraction_only else image
        image_id = subprocess.check_output(["docker", "image", "inspect", selected_image, "--format", "{{.Id}}"], text=True, timeout=PROBE_TIMEOUT).strip()
        revision = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True, timeout=PROBE_TIMEOUT).strip()
        command = ["docker", "run", "--init", "--name", container, "--platform", lock["platform"],
                   "--user", f"{os.getuid()}:{os.getgid()}",
                   "--env", "HOME=/tmp", "--env", "USER=cpp-contracts",
                   "--mount", f"type=bind,src={ROOT},dst=/workspace,readonly",
                   "--mount", f"type=bind,src={output},dst=/output"]
        options = ["--output", "/output", "--report-name", receipt.name,
                   "--image-id", image_id, "--infrastructure-revision", revision]
        if args.seastar:
            source = args.seastar.resolve()
            baseline = json.loads((ROOT / "docs/baselines/seastar.json").read_text())["baseline"]["sha"]
            observed = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True, timeout=PROBE_TIMEOUT).strip()
            dirty = subprocess.check_output(["git", "-C", str(source), "status", "--porcelain", "--untracked-files=all"], text=True, timeout=PROBE_TIMEOUT)
            if observed != baseline or dirty:
                raise RuntimeError("--seastar must be a clean checkout at the recorded baseline")
            command.extend(["--mount", f"type=bind,src={source},dst=/seastar,readonly"])
            options.extend(["--seastar", "/seastar", "--seastar-revision", observed])
        if args.extraction_only:
            command.extend(["--network", "none"])
            options.append("--extraction-only")
        command.extend([selected_image, "python3", "/workspace/environment/smoke.py", *options])
        result = subprocess.run(command, timeout=RUN_TIMEOUT)
        if result.returncode != 0:
            raise RuntimeError(f"Container smoke exited {result.returncode}")
        completed_report = json.loads(receipt.read_text())
        expected_status = "partial" if args.extraction_only else "passed"
        if not isinstance(completed_report, dict) or completed_report.get("status") != expected_status:
            raise RuntimeError("Container did not produce the expected completed smoke receipt")
    except (Exception, KeyboardInterrupt) as error:
        failure = error
        raise
    finally:
        cleanup_error = None
        try:
            cleanup = subprocess.run(["docker", "rm", "--force", container], capture_output=True,
                                     text=True, timeout=CLEANUP_TIMEOUT)
            if cleanup.returncode != 0 and "No such container:" not in cleanup.stderr:
                raise RuntimeError(f"docker rm exited {cleanup.returncode}: {cleanup.stderr.strip()}")
        except (OSError, RuntimeError, subprocess.SubprocessError) as error:
            cleanup_error = error
        if failure is not None or cleanup_error is not None:
            message = str(failure) if failure is not None else ""
            if cleanup_error is not None:
                message += f"; Container cleanup failed: {cleanup_error}"
            fail(message.lstrip("; "))
            if failure is None:
                raise RuntimeError("Container cleanup failed") from cleanup_error
        else:
            # The container writes a separate receipt; only this host publishes current success.
            publish(report_path, completed_report)
            receipt.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["build", "identity", "smoke"])
    parser.add_argument("--output", type=Path, default=ROOT / "build/environment")
    parser.add_argument("--seastar", type=Path)
    parser.add_argument("--extraction-only", action="store_true", help="Use base image, leave proof tools unexamined")
    args = parser.parse_args()
    if args.command == "smoke":
        args.output.mkdir(parents=True, exist_ok=True)
        report = args.output / "environment-report.json"
        publish(report, {"schema_version": 1, "purpose": "environment-smoke", "status": "running"})
        try:
            lock, digest, image = identity()
        except (OSError, ValueError) as error:
            publish(report, {"schema_version": 1, "purpose": "environment-smoke", "status": "tool-error", "error": str(error)})
            raise
        smoke(args, lock, image)
        return
    lock, digest, image = identity()
    if args.command == "identity":
        print(json.dumps({"lock_sha256": digest, "image": image, "toolchain": lock}, indent=2))
        return
    build_args = {
        "BASE_IMAGE": lock["base_image"],
        "RUSTUP_URL": lock["rustup"]["url"],
        "RUSTUP_SHA256": lock["rustup"]["sha256"],
        "RUST_TOOLCHAIN": lock["rust_toolchain"],
        "BAZEL_URL": lock["bazel"]["url"],
        "BAZEL_SHA256": lock["bazel"]["sha256"],
        "RATTLE_REPOSITORY": lock["rattle"]["repository"],
        "RATTLE_REVISION": lock["rattle"]["revision"],
    }
    command = ["docker", "build", "--platform", lock["platform"], "--progress", "plain", "--tag", image]
    for name, value in build_args.items():
        command.extend(["--build-arg", f"{name}={value}"])
    command.append(str(ROOT / "environment"))
    subprocess.run(command, check=True, timeout=86400)


if __name__ == "__main__":
    main()
