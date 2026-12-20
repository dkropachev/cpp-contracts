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
    failure = None

    def fail(error):
        try:
            report = json.loads(report_path.read_text())
        except (OSError, ValueError):
            report = {"schema_version": 1, "purpose": "environment-smoke"}
        report.update(status="tool-error", error=str(error))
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
        command = ["docker", "run", "--rm", "--init", "--name", container, "--platform", lock["platform"],
                   "--env", f"CPP_CONTRACTS_OUTPUT_UID={os.getuid()}",
                   "--env", f"CPP_CONTRACTS_OUTPUT_GID={os.getgid()}",
                   "--mount", f"type=bind,src={ROOT},dst=/workspace,readonly",
                   "--mount", f"type=bind,src={output},dst=/output"]
        options = ["--output", "/output", "--image-id", image_id, "--infrastructure-revision", revision]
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
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError, KeyboardInterrupt) as error:
        failure = error
        fail(error)
        raise
    finally:
        try:
            subprocess.run(["docker", "rm", "--force", container], stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, timeout=CLEANUP_TIMEOUT)
        except (OSError, subprocess.SubprocessError) as error:
            fail(f"Container cleanup failed: {error}")
            if failure is None:
                raise RuntimeError("Container cleanup failed") from error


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
