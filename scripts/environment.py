#!/usr/bin/env python3
"""Build the locked development image and expose its identity to callers."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import uuid


ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "environment/toolchain.lock.json"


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
    report_path.write_text(json.dumps({"schema_version": 1, "purpose": "environment-smoke", "status": "running"}) + "\n")
    container = f"cpp-contracts-smoke-{uuid.uuid4().hex}"
    try:
        selected_image = lock["base_image"] if args.extraction_only else image
        image_id = subprocess.check_output(["docker", "image", "inspect", selected_image, "--format", "{{.Id}}"], text=True).strip()
        revision = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "HEAD"], text=True).strip()
        command = ["docker", "run", "--rm", "--init", "--name", container, "--platform", lock["platform"],
                   "--mount", f"type=bind,src={ROOT},dst=/workspace,readonly",
                   "--mount", f"type=bind,src={output},dst=/output"]
        options = ["--output", "/output", "--image-id", image_id, "--infrastructure-revision", revision]
        if args.seastar:
            source = args.seastar.resolve()
            baseline = json.loads((ROOT / "docs/baselines/seastar.json").read_text())["baseline"]["sha"]
            observed = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
            dirty = subprocess.check_output(["git", "-C", str(source), "status", "--porcelain", "--untracked-files=all"], text=True)
            if observed != baseline or dirty:
                raise RuntimeError("--seastar must be a clean checkout at the recorded baseline")
            command.extend(["--mount", f"type=bind,src={source},dst=/seastar,readonly"])
            options.extend(["--seastar", "/seastar", "--seastar-revision", observed])
        if args.extraction_only:
            command.extend(["--network", "none"])
            options.append("--extraction-only")
        command.extend([selected_image, "python3", "/workspace/environment/smoke.py", *options])
        result = subprocess.run(command)
        if result.returncode != 0:
            raise RuntimeError(f"Container smoke exited {result.returncode}")
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError, KeyboardInterrupt) as error:
        report = json.loads(report_path.read_text())
        if report.get("status") not in {"tool-error", "unsupported"}:
            report.update(status="tool-error", error=str(error))
            report_path.write_text(json.dumps(report, indent=2) + "\n")
        raise
    finally:
        subprocess.run(["docker", "rm", "--force", container], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["build", "identity", "smoke"])
    parser.add_argument("--output", type=Path, default=ROOT / "build/environment")
    parser.add_argument("--seastar", type=Path)
    parser.add_argument("--extraction-only", action="store_true", help="Use base image, leave proof tools unexamined")
    args = parser.parse_args()
    lock, digest, image = identity()
    if args.command == "identity":
        print(json.dumps({"lock_sha256": digest, "image": image, "toolchain": lock}, indent=2))
        return
    if args.command == "smoke":
        smoke(args, lock, image)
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
    subprocess.run(command, check=True)


if __name__ == "__main__":
    main()
