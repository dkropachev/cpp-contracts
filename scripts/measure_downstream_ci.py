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
from cpp_contracts.verification import BuildResources, ProofTools


def _run_timed(cmd, *, cwd=None, env=None):
    """Run a subprocess and return (wall_seconds, peak_rss_kib) for that child."""
    t0 = time.monotonic()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    _, status, rusage = os.wait4(proc.pid, 0)
    wall = round(time.monotonic() - t0, 4)
    stdout = proc.stdout.read() if proc.stdout else ""
    stderr = proc.stderr.read() if proc.stderr else ""
    if proc.stdout:
        proc.stdout.close()
    if proc.stderr:
        proc.stderr.close()
    code = os.waitstatus_to_exitcode(status)
    if code != 0:
        raise RuntimeError(f"command failed ({code}): {cmd}\n{stderr}\n{stdout}")
    return wall, int(rusage.ru_maxrss)


def _peak_rss_kib():
    return max(
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    )


def _refresh_sidecar_bindings(sidecar_path, inv):
    """Preserve authored contract clauses while refreshing //@ bind for a temp checkout path."""
    from cpp_contracts.contracts.sidecars import binding, entries_by_id, selector

    entries = entries_by_id(inv)
    by_target = {selector(item["entry"]): item for item in entries.values()}
    lines = sidecar_path.read_text().splitlines()
    out = []
    current_target = None
    for line in lines:
        if line.startswith("//@ target "):
            current_target = line[len("//@ target "):].strip()
            out.append(line)
        elif line.startswith("//@ bind ") and current_target in by_target:
            item = by_target[current_target]
            entry = item["entry"]
            payload = {
                **binding(entry),
                "profiles": item["profiles"],
                "toolchain": inv["toolchain"]["lock_fingerprint"],
            }
            out.append("//@ bind " + json.dumps(payload, sort_keys=True))
        else:
            out.append(line)
    sidecar_path.write_text("\n".join(out) + "\n")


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

    # Measure baseline without annotation macro crate vs with annotation macro crate
    plain = Path(tmp_dir) / "downstream-rust-plain"
    shutil.copytree(example, plain, ignore=shutil.ignore_patterns(".git", "target"))
    (plain / "Cargo.toml").write_text(
        '[package]\nname = "downstream_rust_example"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    plain_src = "\n".join(
        line for line in (plain / "src/lib.rs").read_text().splitlines()
        if not line.startswith("use cpp_contracts_macros")
        and not line.lstrip().startswith("#[contract(")
        and not line.lstrip().startswith("requires(")
        and not line.lstrip().startswith("ensures(")
        and line.strip() != ")]"
    ) + "\n"
    (plain / "src/lib.rs").write_text(plain_src)
    plain_target = Path(tmp_dir) / "rust-plain-target"
    plain_cold_s, plain_cold_rss = _run_timed(
        ["cargo", "+stable", "test", "--manifest-path", str(plain / "Cargo.toml"), "--target-dir", str(plain_target)]
    )
    plain_warm_s, plain_warm_rss = _run_timed(
        ["cargo", "+stable", "test", "--manifest-path", str(plain / "Cargo.toml"), "--target-dir", str(plain_target)]
    )

    stable_target = Path(tmp_dir) / "rust-stable-target"
    cold_build_s, cold_build_rss = _run_timed(
        ["cargo", "+stable", "test", "--manifest-path", str(cargo_toml), "--target-dir", str(stable_target)]
    )
    warm_build_s, warm_build_rss = _run_timed(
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
    bundle = extract_fn()
    cold_extract_s = round(time.monotonic() - t0, 4)

    t0 = time.monotonic()
    extract_fn()
    warm_extract_s = round(time.monotonic() - t0, 4)

    extract_peak_rss = _peak_rss_kib()
    selected_profiles = [p["id"] for p in bundle["profiles"] if p["status"] == "extracted"]
    unexamined_profiles = [p["id"] for p in bundle["profiles"] if p["status"] == "unexamined"]

    result = {
        "language": "rust",
        "selected_scope": {
            "package": "downstream_rust_example",
            "selected_profiles": selected_profiles,
            "unexamined_profiles": unexamined_profiles,
            "functions": sum(len(p["units"]) for p in bundle["profiles"]),
        },
        "ordinary_stable_build_test_seconds": {
            "plain_cold": plain_cold_s,
            "plain_warm": plain_warm_s,
            "annotated_cold": cold_build_s,
            "annotated_warm": warm_build_s,
            "macro_overhead_cold": round(cold_build_s - plain_cold_s, 4),
            "macro_overhead_warm": round(warm_build_s - plain_warm_s, 4),
        },
        "ordinary_build_peak_rss_kib": {
            "plain_cold": plain_cold_rss,
            "annotated_cold": cold_build_rss,
            "annotated_warm": warm_build_rss,
        },
        "extraction_seconds": {"cold": cold_extract_s, "warm": warm_extract_s},
        "extraction_peak_rss_kib": extract_peak_rss,
        "peak_rss_kib": _peak_rss_kib(),
    }

    if tools is not None and toolchain_lock is not None:
        evidence_store = Path(tmp_dir) / "rust-evidence-store"
        t0 = time.monotonic()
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
        cold_proof_s = round(time.monotonic() - t0, 4)

        # Warm unchanged re-run (all 3 contracts hit immutable evidence store)
        t0 = time.monotonic()
        warm_report, _ = verify_incremental(
            extract_fn,
            toolchain_lock,
            Path(tmp_dir) / "rust-inc-warm",
            tools,
            evidence_store=evidence_store,
            previous_index=full_index,
            max_workers=2,
            proof_scope=proof_scope,
        )
        warm_proof_s = round(time.monotonic() - t0, 4)

        # Small change: edit ONLY checked_inc_u32 body
        lib_rs = example / "src/lib.rs"
        lib_rs.write_text(
            lib_rs.read_text().replace(
                "pub fn checked_inc_u32(x: u32) -> u32 {\n    x.wrapping_add(1)\n}",
                "pub fn checked_inc_u32(x: u32) -> u32 {\n    let y = x;\n    y.wrapping_add(1)\n}",
            )
        )
        t0 = time.monotonic()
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
        small_change_proof_s = round(time.monotonic() - t0, 4)

        result["proof_verification"] = {
            "proof_scope": proof_scope,
            "wall_seconds": {
                "cold": cold_proof_s,
                "warm_unchanged": warm_proof_s,
                "incremental_small_change": small_change_proof_s,
            },
            "full_run": full_report["incremental"],
            "warm_run": warm_report["incremental"],
            "incremental_run": inc_report["incremental"],
        }
        result["peak_rss_kib"] = _peak_rss_kib()
    return result


def measure_cpp_downstream(tmp_dir, *, tools=None, toolchain_lock=None, proof_scope="source-contracts"):
    from cpp_contracts.contracts import lint, scaffold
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
    cold_build_s, cold_build_rss = _run_timed(
        ["bash", str(example / "scripts/build_and_test.sh")],
        cwd=example,
        env={**os.environ, "BUILD_DIR": str(build_dir)},
    )
    warm_build_s, warm_build_rss = _run_timed([str(build_dir / "test_math")], cwd=example)

    db = build_dir / "compile_commands.json"
    db.write_text(json.dumps([{
        "directory": str(example),
        "file": str(example / "src/math_ops.cc"),
        "arguments": ["clang++", "-std=c++23", "-c", "src/math_ops.cc", "-o", "build/math_ops.o"],
    }]))

    profiles = example / "contracts/profiles.json"
    lock = toolchain_lock or (ROOT / "environment/toolchain.lock.json")
    inv = inventory(example, db, profiles, lock, selected_profiles=["c++23-dev"], include_prefixes=["src"])
    sidecar = example / "src/math_ops.cc.contracts.hpp"
    if sidecar.exists():
        _refresh_sidecar_bindings(sidecar, inv)
    else:
        scaffold(inv)
    lint_result = lint(inv)
    if lint_result["status"] != "passed":
        raise RuntimeError(f"downstream-cpp sidecar lint failed: {lint_result['diagnostics']}")

    def extract_fn():
        return extract_cpp_shared_input(
            example, db, profiles, lock, selected_profiles=["c++23-dev"], include_prefixes=["src"]
        )

    t0 = time.monotonic()
    bundle = extract_fn()
    cold_extract_s = round(time.monotonic() - t0, 4)

    t0 = time.monotonic()
    extract_fn()
    warm_extract_s = round(time.monotonic() - t0, 4)

    extract_peak_rss = _peak_rss_kib()
    selected_profiles = [p["id"] for p in bundle["profiles"] if p["status"] == "extracted"]
    unexamined_profiles = [p["id"] for p in bundle["profiles"] if p["status"] == "unexamined"]

    result = {
        "language": "cpp",
        "selected_scope": {
            "selected_profiles": selected_profiles,
            "unexamined_profiles": unexamined_profiles,
            "functions": sum(len(p["units"]) for p in bundle["profiles"]),
        },
        "ordinary_build_test_seconds": {
            "cold": cold_build_s,
            "warm": warm_build_s,
            "sidecar_overhead_cold": 0.0,
            "sidecar_overhead_warm": 0.0,
        },
        "ordinary_build_peak_rss_kib": {
            "cold": cold_build_rss,
            "warm": warm_build_rss,
        },
        "extraction_seconds": {"cold": cold_extract_s, "warm": warm_extract_s},
        "extraction_peak_rss_kib": extract_peak_rss,
        "peak_rss_kib": _peak_rss_kib(),
    }

    if tools is not None and toolchain_lock is not None:
        evidence_store = Path(tmp_dir) / "cpp-evidence-store"
        t0 = time.monotonic()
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
        cold_proof_s = round(time.monotonic() - t0, 4)

        # Re-run unchanged -> 3/3 cache hits, 0 reproved
        t0 = time.monotonic()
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
        warm_proof_s = round(time.monotonic() - t0, 4)

        result["proof_verification"] = {
            "proof_scope": proof_scope,
            "wall_seconds": {
                "cold": cold_proof_s,
                "warm_unchanged": warm_proof_s,
            },
            "full_run": full_report["incremental"],
            "warm_incremental_run": warm_inc_report["incremental"],
        }
        result["peak_rss_kib"] = _peak_rss_kib()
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
