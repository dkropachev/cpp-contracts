#!/usr/bin/env python3
"""Run one owned, monitored 12 GiB bounded proof container; never retry."""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading
import uuid

from proof_resources import cgroup_snapshot, inspect_resources, save


IMAGE_ID = "sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d"
LABEL = "io.cpp-contracts.issue13"
TIMEOUT = 5400


def command(arguments, timeout=60):
    return subprocess.check_output(arguments, text=True, timeout=timeout).strip()


def container_rows(nonce):
    return command(["docker", "ps", "-a", "--no-trunc", "--filter", f"label={LABEL}={nonce}",
                    "--format", "{{.ID}}"]).splitlines()


def recover(control):
    nonce = (control / "nonce").read_text().strip()
    rows = container_rows(nonce)
    if len(rows) > 1:
        raise ValueError("multiple containers match this exact ownership nonce")
    known = control / "container.id"
    cid = known.read_text().strip() if known.exists() else rows[0] if rows else None
    if cid and rows and rows != [cid]:
        raise ValueError("container ID and exact nonce disagree")
    if cid:
        existing = command(["docker", "ps", "-a", "--no-trunc", "--filter", "id=" + cid, "--format", "{{.ID}}"])
        if existing:
            row, = json.loads(command(["docker", "inspect", cid]))
            if row["Id"] != cid or row["Image"] != IMAGE_ID or row["Config"]["Labels"].get(LABEL) != nonce:
                raise ValueError("refusing cleanup of a container with mismatched ownership")
            subprocess.run(["docker", "rm", "-f", cid], check=True, capture_output=True, timeout=60)
        if container_rows(nonce) or command(["docker", "ps", "-a", "--no-trunc", "--filter", "id=" + cid, "--format", "{{.ID}}"]):
            raise ValueError("owned container remains after cleanup")
    result = {"status": "completed", "container_id": cid, "exact_nonce_absent": True}
    save(control / "cleanup.json", result)
    return result


def monitor(cid, control, stop):
    report = {"samples": 0, "interval_seconds": 5, "max_memory_current_bytes": 0, "max_memory_peak_bytes": 0,
              "max_oom_kill_events": 0,
              "latest": None, "errors": []}
    while True:
        try:
            row, = json.loads(command(["docker", "inspect", cid], timeout=15))
            sample = {"observed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(), "state": row["State"]}
            pid = row["State"]["Pid"]
            if pid:
                sample["cgroups"] = cgroup_snapshot(str(pid))
                for group in sample["cgroups"][:1]:
                    for filename, field in (("memory.current", "max_memory_current_bytes"), ("memory.peak", "max_memory_peak_bytes")):
                        if filename in group:
                            report[field] = max(report[field], int(group[filename]))
                # Retain event counters for this exact container, not only a live process observation.
                sample["container_cgroup"] = sample["cgroups"][0]
                events = dict(line.split() for line in sample["container_cgroup"].get("memory.events", "").splitlines())
                report["max_oom_kill_events"] = max(report["max_oom_kill_events"], int(events.get("oom_kill", 0)))
            report["latest"] = sample
            report["samples"] += 1
            if pid:
                report["last_running"] = sample
        except Exception as error:
            message = type(error).__name__ + ": " + str(error)
            if message not in report["errors"] and len(report["errors"]) < 10:
                report["errors"].append(message)
        save(control / "memory-monitor.json", report)
        if stop.wait(5):
            return


def frozen(root):
    files = command(["git", "-C", str(root), "ls-files"]).splitlines()
    return {"head": command(["git", "-C", str(root), "rev-parse", "HEAD"]),
            "files": {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in files}}


def terminal_observation(control):
    known = control / "container.id"
    if not known.exists():
        return
    cid = known.read_text().strip()
    terminal, = json.loads(command(["docker", "inspect", cid]))
    save(control / "container-terminal.json", {"id": terminal["Id"], "image": terminal["Image"], "state": terminal["State"]})
    started = json.loads((control / "command.json").read_text())["started"]
    try:
        kernel = subprocess.run(["journalctl", "-k", "--since", started, "--no-pager", "-o", "short-iso"],
                                capture_output=True, text=True, timeout=30)
        observation = {"exit_code": kernel.returncode,
            "exact_container_records": [line for line in kernel.stdout.splitlines() if cid in line],
            "diagnostic": kernel.stderr.strip(), "absence_is_not_proof_of_no_oom": True}
    except Exception as error:
        observation = {"diagnostic": str(error), "absence_is_not_proof_of_no_oom": True}
    save(control / "kernel-observation.json", observation)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control-directory", required=True, type=Path)
    parser.add_argument("--recover", action="store_true")
    parser.add_argument("--image", default=IMAGE_ID)
    parser.add_argument("--output-directory", type=Path)
    options = parser.parse_args()
    control = options.control_directory.resolve()
    if options.recover:
        try:
            recover(control)
            return 0
        except Exception as error:
            save(control / "cleanup.json", {"status": "unresolved", "diagnostic": str(error)})
            return 2
    if options.output_directory is None:
        parser.error("--output-directory is required for execution")
    root = Path(__file__).resolve().parents[1]
    control.mkdir(parents=True, exist_ok=False)
    nonce = uuid.uuid4().hex
    (control / "nonce").write_text(nonce + "\n")
    code = 2
    watcher = None
    stop = threading.Event()
    def interrupted(signum, frame):
        raise KeyboardInterrupt("proof controller interrupted")
    signal.signal(signal.SIGTERM, interrupted)
    try:
        before = frozen(root)
        save(control / "frozen-inputs.json", before)
        if command(["git", "-C", str(root), "status", "--porcelain"]):
            raise ValueError("proof execution requires a clean tracked checkout")
        resources = inspect_resources("host")
        save(control / "host-resources.json", resources)
        if resources["status"] != "passed":
            raise ValueError("host resource preflight failed: " + "; ".join(resources["failures"]))
        if command(["docker", "image", "inspect", options.image, "--format", "{{.Id}}"] ) != IMAGE_ID:
            raise ValueError("proof image config differs from the accepted image")
        common = Path(command(["git", "-C", str(root), "rev-parse", "--path-format=absolute", "--git-common-dir"]))
        arguments = ["docker", "create", "--name", "cpp-contracts-proof-" + nonce, "--label", LABEL + "=" + nonce,
            "--user", f"{os.getuid()}:{os.getgid()}", "--cpus", "2", "--memory", "12g", "--memory-swap", "12g", "--pids-limit", "1024",
            "--mount", f"type=bind,src={root},dst={root}"]
        if not common.is_relative_to(root):
            arguments += ["--mount", f"type=bind,src={common},dst={common},readonly"]
        arguments += ["--workdir", str(root), "--env", "HOME=/tmp/cpp-contracts-proof-home",
            "--env", "PYTHONDONTWRITEBYTECODE=1", "--env", "LIBCLANG_LIBRARY=/usr/local/lib64/libclang.so",
            "--env", "CPP_CONTRACTS_EXECUTION_IMAGE=" + options.image,
            "--env", "CPP_CONTRACTS_TEST_BUILD_JOBS=1", "--env", "CPP_CONTRACTS_TEST_BUILD_MEMORY_MB=12000",
            options.image, "sh", "-c", 'mkdir -p "$HOME"; exec python3 scripts/ci.py proof --output-directory "$1"',
            "proof-ci", str(options.output_directory.resolve())]
        save(control / "command.json", {"arguments": arguments, "timeout_seconds": TIMEOUT,
             "started": datetime.datetime.now(datetime.timezone.utc).isoformat()})
        cid = command(arguments)
        (control / "container.id").write_text(cid + "\n")
        with (control / "tests.log").open("wb") as log:
            child = subprocess.Popen(["docker", "start", "--attach", cid], stdout=log, stderr=subprocess.STDOUT)
            watcher = threading.Thread(target=monitor, args=(cid, control, stop), daemon=True)
            watcher.start()
            try:
                code = child.wait(timeout=TIMEOUT)
            finally:
                # The owned container is removed below; do not orphan the attached Docker client.
                if child.poll() is None:
                    child.terminate()
                    try:
                        child.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        child.kill()
                        child.wait(timeout=10)
        report = json.loads((control / "memory-monitor.json").read_text())
        if report["errors"] or not report.get("last_running") or report["max_oom_kill_events"]:
            raise ValueError("resource monitoring incomplete or container OOM-killed")
        after = frozen(root)
        save(control / "final-inputs.json", after)
        if before != after or command(["git", "-C", str(root), "status", "--porcelain"]):
            raise ValueError("tracked proof inputs changed during execution")
    except KeyboardInterrupt as error:
        code = 130
        save(control / "failure.json", {"diagnostic": str(error)})
    except Exception as error:
        code = 2
        save(control / "failure.json", {"diagnostic": type(error).__name__ + ": " + str(error)})
    finally:
        stop.set()
        if watcher:
            watcher.join(timeout=20)
            if watcher.is_alive():
                code = 2
        try:
            terminal_observation(control)
            terminal_path = control / "container-terminal.json"
            if terminal_path.exists() and json.loads(terminal_path.read_text())["state"].get("OOMKilled"):
                code = 2
        except Exception as error:
            code = 2
            save(control / "terminal-observation-error.json", {"diagnostic": str(error)})
        try:
            recover(control)
        except Exception as error:
            code = 2
            save(control / "cleanup.json", {"status": "unresolved", "diagnostic": str(error)})
        save(control / "exit.json", {"exit_code": code, "finished": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    return code


if __name__ == "__main__":
    raise SystemExit(main())
