#!/usr/bin/env python3
"""Inspect actual Linux limits before the bounded proof suite."""

import argparse
import datetime
import json
import os
from pathlib import Path
import shutil
import subprocess


GIB = 1024 ** 3
PROOF_MEMORY = 12 * GIB
HOST_RESERVE = GIB
MIN_DISK = 50 * GIB


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def cgroup_directories(pid="self"):
    """Resolve the visible unified mount, including a delegated mount root."""
    unified = next(line[3:] for line in Path(f"/proc/{pid}/cgroup").read_text().splitlines() if line.startswith("0::"))
    for line in Path("/proc/self/mountinfo").read_text().splitlines():
        before, after = line.split(" - ", 1)
        if after.split()[0] != "cgroup2":
            continue
        fields = before.split()
        root, mount = Path(fields[3]), Path(fields[4])
        relative = Path(unified).relative_to(root)
        current = mount / relative
        if not current.is_dir():
            raise ValueError("unified cgroup is not visible in the mounted hierarchy")
        result = []
        while True:
            result.append(current)
            if current == mount:
                return result
            current = current.parent
    raise ValueError("requires a visible unified cgroup v2 hierarchy")


def cgroup_snapshot(pid="self"):
    records = []
    for directory in cgroup_directories(pid):
        row = {"path": str(directory)}
        for name in ("memory.max", "memory.current", "memory.peak", "memory.events", "cpu.max"):
            path = directory / name
            if path.is_file():
                row[name] = path.read_text().strip()
        records.append(row)
    return records


def evaluate(memory_available, affinity, groups, scope, disk_free=None):
    limits, headroom, cpu = [], [memory_available], float(affinity)
    for row in groups:
        if "memory.max" in row and row["memory.max"] != "max":
            maximum = int(row["memory.max"])
            limits.append(maximum)
            headroom.append(max(0, maximum - int(row["memory.current"])))
        if "cpu.max" in row:
            quota, period = row["cpu.max"].split()
            if quota != "max":
                cpu = min(cpu, int(quota) / int(period))
    available = min(headroom)
    failures = []
    if cpu < 2:
        failures.append("requires at least 2 effective CPUs")
    if scope == "host":
        if available < PROOF_MEMORY + HOST_RESERVE:
            failures.append("requires 12 GiB available memory plus 1 GiB host reserve")
        if disk_free is None or disk_free < MIN_DISK:
            failures.append("requires 50 GiB free on the actual Docker storage filesystem")
    elif scope == "container":
        if not limits or min(limits) < PROOF_MEMORY:
            failures.append("requires an explicit effective cgroup memory limit of at least 12 GiB")
    else:
        raise ValueError("invalid resource scope")
    return {"effective_available_bytes": available, "effective_memory_limit_bytes": min(limits) if limits else None,
            "effective_cpus": cpu, "failures": failures}


def inspect_resources(scope):
    memory = {line.split(":", 1)[0]: int(line.split()[1]) * 1024
              for line in Path("/proc/meminfo").read_text().splitlines() if line.startswith(("MemTotal:", "MemAvailable:"))}
    groups = cgroup_snapshot()
    disk = None
    if scope == "host":
        result = subprocess.run(["docker", "info", "--format", "{{.DockerRootDir}}"],
                                capture_output=True, text=True, check=True, timeout=30)
        directory = Path(result.stdout.strip())
        if not directory.is_absolute():
            raise ValueError("Docker did not report an absolute storage directory")
        disk = {"directory": str(directory), "free_bytes": shutil.disk_usage(directory).free}
    evaluation = evaluate(memory["MemAvailable"], len(os.sched_getaffinity(0)), groups, scope,
                          disk["free_bytes"] if disk else None)
    return {"schema_version": 1, "kind": "proof-resource-preflight", "scope": scope,
            "observed_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "status": "failed" if evaluation["failures"] else "passed", "host_memory": memory,
            "cgroups": groups, "disk": disk, **evaluation,
            "limits": ["preflight estimates do not guarantee future resource availability or proof completion",
                       "Bazel jobs do not change the pinned Rattle theorem's 12 proof threads"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=("host", "container"))
    parser.add_argument("--output", required=True, type=Path)
    options = parser.parse_args()
    try:
        result = inspect_resources(options.scope)
    except Exception as error:
        result = {"schema_version": 1, "kind": "proof-resource-preflight", "scope": options.scope,
                  "status": "tool-error", "diagnostic": type(error).__name__ + ": " + str(error)}
    save(options.output, result)
    if result["status"] != "passed":
        print(json.dumps(result), file=__import__("sys").stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
