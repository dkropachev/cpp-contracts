#!/usr/bin/env python3
"""Run one owned, monitored 12 GiB bounded proof container; never retry."""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
from queue import Empty, SimpleQueue
import signal
import subprocess
import threading
import uuid

from ci import PROOF_SELECTIONS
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


def monitor_samples(cid, control, stop):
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


def monitor(cid, control, stop, failures):
    # Persistence failures must survive even when the monitor receipt cannot be
    # written. A stale last successful sample cannot certify monitoring.
    try:
        monitor_samples(cid, control, stop)
    except BaseException as error:
        failures.put(type(error).__name__ + ": " + str(error))


def finish_monitor(stop, watcher, failures):
    stop.set()
    messages = []
    if watcher:
        try:
            watcher.join(timeout=20)
        except Exception as error:
            messages.append("memory monitor join failed: " + type(error).__name__ + ": " + str(error))
    if watcher and watcher.is_alive():
        messages.append("memory monitor did not stop within 20 seconds")
    while True:
        try:
            messages.append(failures.get_nowait())
        except Empty:
            return messages


def final_monitor_errors(control):
    """Validate the receipt only after the monitor has stopped publishing it."""
    try:
        report = json.loads((control / "memory-monitor.json").read_text())
        if (report["errors"] or not report.get("last_running")
                or not report.get("latest") or report["samples"] < 1
                or report["max_oom_kill_events"]):
            return ["resource monitoring incomplete or container OOM-killed"]
    except Exception as error:
        return ["final memory monitor receipt failed: " + type(error).__name__ + ": " + str(error)]
    return []


def save_diagnostic(control, name, report, failures):
    try:
        save(control / name, report)
    except Exception as error:
        # A broken evidence directory cannot prevent owned container cleanup.
        failures.append(name + ": " + type(error).__name__ + ": " + str(error))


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
    parser.add_argument("--proof-selection", choices=PROOF_SELECTIONS, default="bounded")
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
    child_code = None
    watcher = None
    stop = threading.Event()
    monitor_failures = SimpleQueue()
    persistence_errors = []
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
        cpus = min(4, int(resources["effective_cpus"]))
        # The pinned core and std theorems each reserve 10665 MB, so the
        # 8192 MB budget only allows smaller actions to overlap.
        parallel = cpus == 4 and options.proof_selection in {
            "codegen", "cli-positive", "cli-violation", "source-freshness", "tool-freshness",
        }
        jobs, memory_mb = (2, 8192) if parallel else (1, 12000)
        if command(["docker", "image", "inspect", options.image, "--format", "{{.Id}}"] ) != IMAGE_ID:
            raise ValueError("proof image config differs from the accepted image")
        common = Path(command(["git", "-C", str(root), "rev-parse", "--path-format=absolute", "--git-common-dir"]))
        arguments = ["docker", "create", "--name", "cpp-contracts-proof-" + nonce, "--label", LABEL + "=" + nonce,
            "--user", f"{os.getuid()}:{os.getgid()}", "--cpus", str(cpus), "--memory", "12g", "--memory-swap", "12g", "--pids-limit", "1024",
            "--mount", f"type=bind,src={root},dst={root}"]
        if not common.is_relative_to(root):
            arguments += ["--mount", f"type=bind,src={common},dst={common},readonly"]
        arguments += ["--workdir", str(root), "--env", "HOME=/tmp/cpp-contracts-proof-home",
            "--env", "PYTHONDONTWRITEBYTECODE=1", "--env", "LIBCLANG_LIBRARY=/usr/local/lib64/libclang.so",
            "--env", "CPP_CONTRACTS_EXECUTION_IMAGE=" + options.image,
            "--env", f"CPP_CONTRACTS_TEST_BUILD_JOBS={jobs}", "--env", f"CPP_CONTRACTS_TEST_BUILD_MEMORY_MB={memory_mb}",
            options.image, "sh", "-c", 'mkdir -p "$HOME"; exec python3 scripts/ci.py proof --proof-selection "$2" --output-directory "$1"',
            "proof-ci", str(options.output_directory.resolve()), options.proof_selection]
        save(control / "command.json", {"arguments": arguments, "proof_selection": options.proof_selection, "timeout_seconds": TIMEOUT,
             "started": datetime.datetime.now(datetime.timezone.utc).isoformat()})
        cid = command(arguments)
        (control / "container.id").write_text(cid + "\n")
        with (control / "tests.log").open("wb") as log:
            child = subprocess.Popen(["docker", "start", "--attach", cid], stdout=log, stderr=subprocess.STDOUT)
            watcher = threading.Thread(target=monitor, args=(cid, control, stop, monitor_failures), daemon=True)
            watcher.start()
            try:
                code = child_code = child.wait(timeout=TIMEOUT)
            finally:
                # The owned container is removed below; do not orphan the attached Docker client.
                if child.poll() is None:
                    child.terminate()
                    try:
                        child.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        child.kill()
                        child.wait(timeout=10)
        after = frozen(root)
        save(control / "final-inputs.json", after)
        if before != after or command(["git", "-C", str(root), "status", "--porcelain"]):
            raise ValueError("tracked proof inputs changed during execution")
    except KeyboardInterrupt as error:
        code = 130
        save_diagnostic(control, "failure.json", {"diagnostic": str(error)}, persistence_errors)
    except Exception as error:
        code = 2
        save_diagnostic(control, "failure.json", {"diagnostic": type(error).__name__ + ": " + str(error)}, persistence_errors)
    finally:
        monitor_errors = finish_monitor(stop, watcher, monitor_failures)
        # A handled sampling error may arrive after the child exits. A joined
        # worker cannot replace the final receipt while it is being validated.
        if watcher is not None and not watcher.is_alive():
            monitor_errors.extend(final_monitor_errors(control))
        if monitor_errors:
            code = 2
        try:
            terminal_observation(control)
            terminal_path = control / "container-terminal.json"
            if terminal_path.exists() and json.loads(terminal_path.read_text())["state"].get("OOMKilled"):
                code = 2
        except Exception as error:
            code = 2
            save_diagnostic(control, "terminal-observation-error.json", {"diagnostic": str(error)}, persistence_errors)
        try:
            recover(control)
        except Exception as error:
            code = 2
            save_diagnostic(control, "cleanup.json", {"status": "unresolved", "diagnostic": str(error)}, persistence_errors)
        if persistence_errors:
            code = 2
        save(control / "exit.json", {"exit_code": code, "child_exit_code": child_code, "monitor_failures": monitor_errors,
             "persistence_errors": persistence_errors, "finished": datetime.datetime.now(datetime.timezone.utc).isoformat()})
    return code


if __name__ == "__main__":
    raise SystemExit(main())
