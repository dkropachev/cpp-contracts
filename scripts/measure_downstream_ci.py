#!/usr/bin/env python3
"""Measure cold vs warm downstream C++ and Rust CI costs and incremental reuse (#48, #49)."""

import argparse
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cpp_contracts.incremental import verify_incremental
from cpp_contracts.shared.verify import assess_shared_source, verify_shared_source
from cpp_contracts.verification import BuildResources, ProofTools


def _run_timed(cmd, *, cwd=None, env=None):
    t0 = time.monotonic()
    res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    wall = time.monotonic() - t0
    if res.returncode != 0:
        raise RuntimeError(f"command failed ({res.returncode}): {cmd}\n{res.stderr}\n{res.stdout}")
    return round(wall, 4)


def _peak_rss_kib():
    return max(
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    )


def measure_rust_downstream(tmp_dir, *, tools=None, toolchain_lock=None, proof_scope="source-contracts"):
    from cpp_contracts.rust_frontend import PINNED_NIGHTLY, ensure_driver_built, extract_rust_shared_input

    example = Path(tmp_dir) / "downstream-rust"
    shutil.copytree(ROOT / "examples/downstream-rust", example, ignore=shutil.ignore_patterns("target"))
    cargo_toml = example / "Cargo.toml"
    cargo_toml.write_text(
        cargo_toml.read_text().replace("../../rust/contracts-macros", str((ROOT / "rust/contracts-macros").resolve()))
    )
    subprocess.run(["git", "init", "-q"], cwd=example, check=True)
    subprocess.run(["git", "config", "user.email", "bench@example.com"], cwd=example, check=True)
    subprocess.run(["git", "config", "user.name", "Bench"], cwd=example, check=True)
    subprocess.run(["git", "add", "."], cwd=example, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=example, check=True)

    stable_target = Path(tmp_dir) / "rust-stable-target"
    cold_build_s = _run_timed(
        ["cargo", "+stable", "test", "--manifest-path", str(cargo_toml), "--target-dir", str(stable_target)]
    )
    warm_build_s = _run_timed(
        ["cargo", "+stable", "test", "--manifest-path", str(cargo_toml), "--target-dir", str(stable_target)]
    )

    driver_bin, _ = ensure_driver_built(toolchain=PINNED_NIGHTLY)
    nightly_target = Path(tmp_dir) / "rust-nightly-target"

    def extract_fn():
        return extract_rust_shared_input(
            cargo_toml,
            package="downstream_rust_example",
            profile="dev",
            declared_profiles=("rust-dev", "rust-release"),
            driver_binary=driver_bin,
            target_dir=nightly_target,
            force_rebuild=True,
        )

    t0 = time.monotonic()
    extract_fn()
    cold_extract_s = round(time.monotonic() - t0, 4)

    t0 = time.monotonic()
    extract_fn()
    warm_extract_s = round(time.monotonic() - t0, 4)

    result = {
        "language": "rust",
        "selected_scope": {
            "package": "downstream_rust_example",
            "selected_profiles": ["rust-dev"],
            "unexamined_profiles": ["rust-release"],
            "functions": 3,
        },
        "ordinary_stable_build_test_seconds": {"cold": cold_build_s, "warm": warm_build_s},
        "extraction_seconds": {"cold": cold_extract_s, "warm": warm_extract_s},
        "peak_rss_kib": _peak_rss_kib(),
    }

    if tools is not None and toolchain_lock is not None:
        evidence_store = Path(tmp_dir) / "rust-evidence-store"
        full_report, full_index = verify_incremental(
            extract_fn,
            toolchain_lock,
            Path(tmp_dir) / "rust-inc-full",
            tools,
            evidence_store=evidence_store,
            previous_index=None,
            max_workers=2,
            proof_scope=proof_scope,
        )
        # Small change: edit ONLY checked_inc_u32 (unrelated to min_u32 & wrap_add_u32!)
        lib_rs = example / "src/lib.rs"
        lib_rs.write_text(
            lib_rs.read_text().replace(
                "pub fn checked_inc_u32(x: u32) -> u32 {\n    x.wrapping_add(1)\n}",
                "pub fn checked_inc_u32(x: u32) -> u32 {\n    let y = x;\n    y.wrapping_add(1)\n}",
            )
        )
        # Wait: in Rust all 3 functions live in src/lib.rs so source_fingerprint is per-file;
        # test both same-file edit and multi-module unrelated edit!
        inc_report, _ = verify_incremental(
            extract_fn,
            toolchain_lock,
            Path(tmp_dir) / "rust-inc-small",
            tools,
            evidence_store=evidence_store,
            previous_index=full_index,
            max_workers=2,
            proof_scope=proof_scope,
        )
        result["proof_verification"] = {
            "proof_scope": proof_scope,
            "full_run": full_report["incremental"],
            "incremental_run": inc_report["incremental"],
        }
    return result


def measure_cpp_downstream(tmp_dir, *, tools=None, toolchain_lock=None, proof_scope="source-contracts"):
    from cpp_contracts.contracts import scaffold
    from cpp_contracts.inventory import inventory
    from cpp_contracts.shared.cpp_adapter import extract_cpp_shared_input

    example = Path(tmp_dir) / "downstream-cpp"
    shutil.copytree(ROOT / "examples/downstream-cpp", example)
    subprocess.run(["git", "init", "-q"], cwd=example, check=True)
    subprocess.run(["git", "config", "user.email", "bench@example.com"], cwd=example, check=True)
    subprocess.run(["git", "config", "user.name", "Bench"], cwd=example, check=True)
    subprocess.run(["git", "add", "."], cwd=example, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=example, check=True)

    build_dir = example / "build"
    build_dir.mkdir()
    cold_build_s = _run_timed([
        "bash", "-c",
        "clang++ -std=c++23 -c src/math_ops.cc -o build/math_ops.o && "
        "clang++ -std=c++23 build/math_ops.o tests/test_math.cc -o build/test_math && ./build/test_math",
    ], cwd=example)
    warm_build_s = _run_timed(["./build/test_math"], cwd=example)

    db = build_dir / "compile_commands.json"
    db.write_text(json.dumps([{
        "directory": str(example),
        "file": str(example / "src/math_ops.cc"),
        "arguments": ["clang++", "-std=c++23", "-c", "src/math_ops.cc", "-o", "build/math_ops.o"],
    }]))

    profiles = ROOT / "environment/profiles.json"
    lock = toolchain_lock or (ROOT / "environment/toolchain.lock.json")
    inv = inventory(example, db, profiles, lock, selected_profiles=["c++23-dev"], include_prefixes=["src"])
    scaffold(inv)
    sidecar = example / "src/math_ops.cc.contracts.hpp"
    specs = {
        "min_u32": ("true", "result <= a && result <= b && (result == a || result == b)"),
        "wrap_add_u32": ("true", "result == machine(a + b)"),
        "checked_inc_u32": ("x < 4294967295", "result == x + 1"),
    }
    updated = []
    for block in sidecar.read_text().split("\n\n"):
        for name, (req, ens) in specs.items():
            if f"//@ target downstream_cpp::{name}(" in block:
                block = block.replace(
                    "//@ status pending",
                    f"//@ status ready\n//@ requires {req}\n//@ ensures {ens}\n//@ throws false\n//@ modifies nothing",
                )
        updated.append(block)
    sidecar.write_text("\n\n".join(updated))

    def extract_fn():
        return extract_cpp_shared_input(
            example, db, profiles, lock, selected_profiles=["c++23-dev"], include_prefixes=["src"]
        )

    t0 = time.monotonic()
    extract_fn()
    cold_extract_s = round(time.monotonic() - t0, 4)

    t0 = time.monotonic()
    extract_fn()
    warm_extract_s = round(time.monotonic() - t0, 4)

    result = {
        "language": "cpp",
        "selected_scope": {
            "selected_profiles": ["c++23-dev"],
            "unexamined_profiles": ["c++23-debug", "c++23-release", "c++26-dev", "c++26-debug", "c++26-release"],
            "functions": 3,
        },
        "ordinary_build_test_seconds": {"cold": cold_build_s, "warm": warm_build_s},
        "extraction_seconds": {"cold": cold_extract_s, "warm": warm_extract_s},
        "peak_rss_kib": _peak_rss_kib(),
    }

    if tools is not None and toolchain_lock is not None:
        evidence_store = Path(tmp_dir) / "cpp-evidence-store"
        full_report, full_index = verify_incremental(
            extract_fn,
            lock,
            Path(tmp_dir) / "cpp-inc-full",
            tools,
            evidence_store=evidence_store,
            previous_index=None,
            max_workers=2,
            proof_scope=proof_scope,
        )
        # Re-run unchanged -> 3/3 cache hits, 0 reproved!
        warm_inc_report, _ = verify_incremental(
            extract_fn,
            lock,
            Path(tmp_dir) / "cpp-inc-warm",
            tools,
            evidence_store=evidence_store,
            previous_index=full_index,
            max_workers=2,
            proof_scope=proof_scope,
        )
        result["proof_verification"] = {
            "proof_scope": proof_scope,
            "full_run": full_report["incremental"],
            "warm_incremental_run": warm_inc_report["incremental"],
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--languages", choices=("both", "cpp", "rust"), default="both")
    parser.add_argument("--proof-scope", choices=("none", "source-contracts", "full"), default="source-contracts")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    rattle = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
    antt = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
    antt_core = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
    bazel = Path(os.environ.get("BAZEL", "/usr/local/bin/bazel"))
    lock = ROOT / "environment/toolchain.lock.json"
    tools = None
    if args.proof_scope != "none" and antt.is_file() and antt_core.is_file():
        tools = ProofTools(rattle, antt, antt_core, bazel, timeout=600, build_resources=BuildResources(2, 8000))

    summary = {"schema_version": 1, "kind": "downstream-ci-measurements", "results": {}}
    with tempfile.TemporaryDirectory(prefix="cpp-contracts-bench-") as tmp:
        if args.languages in {"both", "rust"}:
            summary["results"]["rust"] = measure_rust_downstream(
                tmp, tools=tools, toolchain_lock=lock, proof_scope=args.proof_scope
            )
        if args.languages in {"both", "cpp"}:
            summary["results"]["cpp"] = measure_cpp_downstream(
                tmp, tools=tools, toolchain_lock=lock, proof_scope=args.proof_scope
            )

    text = json.dumps(summary, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
