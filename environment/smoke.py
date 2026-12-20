#!/usr/bin/env python3
"""Run environment checks inside the locked container; never claim a C++ proof."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent


def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def write_report(path, report):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(path)


def restore_output_owner(directory, report_path):
    """Let the invoking host user read, replace and remove container output."""
    if os.getuid() != 0:
        return
    owner = int(os.environ.get("CPP_CONTRACTS_OUTPUT_UID", "0"))
    group = int(os.environ.get("CPP_CONTRACTS_OUTPUT_GID", "0"))
    for current, directories, files in os.walk(directory, followlinks=False):
        for name in [*directories, *files]:
            os.chown(Path(current) / name, owner, group, follow_symlinks=False)
    os.chown(directory, owner, group)
    os.chown(report_path, owner, group)


def run(command, directory, label, *, cwd=None, env=None, timeout=60, expected=0):
    """Preserve output even on failure; refusal must have its exact expected status."""
    stdout = directory / f"{label}.stdout"
    stderr = directory / f"{label}.stderr"
    with stdout.open("w") as out, stderr.open("w") as err:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=out, stderr=err, timeout=timeout)
    evidence = {"command": [str(item) for item in command], "exit_code": result.returncode,
                "stdout": str(stdout), "stderr": str(stderr), "status": "passed"}
    if result.returncode != expected:
        raise RuntimeError(f"{label}: expected exit {expected}, received {result.returncode}; see {stderr}")
    return evidence


def walk(node):
    if not isinstance(node, dict) or not isinstance(node.get("inner", []), list):
        raise ValueError("Unexpected Clang AST node shape")
    yield node
    for child in node.get("inner", []):
        yield from walk(child)


def profile_results(profiles):
    return [{"dialect": dialect, "mode": mode, "status": "unexamined",
             "flags": flags, "full_library_status": "unexamined"}
            for dialect in profiles["dialects"] for mode, flags in profiles["modes"].items()]


def extract_profile(directory, profiles, seastar, profile):
    fixture = ROOT / "extraction.cpp"
    dialect, mode, flags = profile["dialect"], profile["mode"], profile["flags"]
    label = f"{dialect}-{mode}"
    command = ["clang++", f"--target={profiles['target']}", f"-march={profiles['cpu']}",
               f"-std={dialect}", *flags, "-fsyntax-only", "-Xclang", "-ast-dump=json"]
    evidence = run([*command, str(fixture)], directory, label)
    tree = json.loads(Path(evidence["stdout"]).read_text())
    nodes = list(walk(tree))
    names = {node.get("name") for node in nodes}
    if not {"bounded_increment", "increment", "choose", "operator()"}.issubset(names):
        raise RuntimeError(f"{label}: incomplete AST fixture")
    evidence.update(dialect=dialect, mode=mode, source_sha256=digest(fixture),
                    full_library_status="unexamined", seastar_header_status="unexamined")
    if seastar:
        # Filter output to gate::try_enter, but parse the real header and dependencies.
        gate = seastar / "include/seastar/core/gate.hh"
        source = directory / f"{label}-gate.cpp"
        source.write_text('#include <seastar/core/gate.hh>\n')
        gate_command = [*command, *profiles["seastar_header_flags"],
                        "-I" + str(seastar / "include"),
                        "-Xclang", "-ast-dump-filter=seastar::gate::try_enter", str(source)]
        gate_evidence = run(gate_command, directory, f"{label}-gate")
        gate_tree = json.loads(Path(gate_evidence["stdout"]).read_text())
        if not isinstance(gate_tree, dict) or gate_tree.get("kind") != "CXXMethodDecl" or gate_tree.get("name") != "try_enter":
            raise RuntimeError(f"{label}: gate::try_enter absent from AST")
        gate_evidence["header_sha256"] = digest(gate)
        evidence.update(seastar_header=gate_evidence, seastar_header_status="passed")
    return evidence


def extract(directory, profiles, seastar, report, report_path):
    for profile in report["profile_results"]:
        profile["status"] = "running"
        write_report(report_path, report)
        try:
            evidence = extract_profile(directory, profiles, seastar, profile)
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError, KeyboardInterrupt) as error:
            profile.update(status="tool-error", error=str(error))
            write_report(report_path, report)
            raise
        report["checks"].append(evidence)
        profile["status"] = "passed"
        write_report(report_path, report)


def proof_smokes(directory):
    project = directory / "antt"
    (project / "src").mkdir(parents=True)
    (project / "antt-project.json").write_text(json.dumps({
        "name": "smoke", "mounts": {"std": "/opt/rattle/antt/lib"}
    }))
    source = project / "src/Lib.antt"
    imports = "from std.Nat use ℕ\nfrom std.Path use refl, ◌≡◌\n\n"
    source.write_text(imports + "pub identity : (n : ℕ) → n ≡ n\nidentity n = refl\n")
    environment = dict(os.environ, ANTT_CACHE_DIR=str(directory / "antt-cache-positive"))
    # A fresh cache is needed here: --no-cache writes no terms for antt-core.
    checks = [run(["antt", "check", str(project / "src")], directory,
                  "antt-positive", env=environment, timeout=300)]
    checks.append(run(["antt-core", "--show", "smoke.identity", environment["ANTT_CACHE_DIR"]],
                      directory, "antt-core", timeout=300))
    source.write_text(imports + "wrong : (n : ℕ) → n ≡ 0\nwrong n = refl\n")
    environment["ANTT_CACHE_DIR"] = str(directory / "antt-cache-negative")
    negative = run(["antt", "check", "--no-cache", str(project / "src")], directory,
                   "antt-negative", env=environment, timeout=300, expected=1)
    # An unrelated parse, import, or tool failure is not evidence of a rejected false proof.
    diagnostic = Path(negative["stderr"]).read_text() + Path(negative["stdout"]).read_text()
    if "TypeMismatch" not in diagnostic:
        raise RuntimeError("antt-negative: expected a type mismatch for false equality")
    checks.append(negative)
    checks.append(run(["bazel", "--batch", "build", "--define", "checked=off", "--lockfile_mode=error", "--jobs=4",
                       "//tests/programs/separate/a"], directory, "rattle-proof",
                      cwd="/opt/rattle/rattle", timeout=7200))
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--image-id", required=True)
    parser.add_argument("--infrastructure-revision", required=True)
    parser.add_argument("--seastar", type=Path)
    parser.add_argument("--seastar-revision")
    parser.add_argument("--extraction-only", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    report_path = args.output / "environment-report.json"
    directory = Path(tempfile.mkdtemp(prefix="run-", dir=args.output))
    report = {"schema_version": 1, "purpose": "environment-smoke", "status": "running",
              "image_id": args.image_id, "infrastructure_revision": args.infrastructure_revision,
              "seastar_revision": args.seastar_revision, "checks": [],
              "full_library_verification": "unexamined"}
    write_report(report_path, report)
    try:
        lock = json.loads((ROOT / "toolchain.lock.json").read_bytes())
        profiles = json.loads((ROOT / "profiles.json").read_bytes())
        report["profiles"] = profiles
        report["profile_results"] = profile_results(profiles)
        write_report(report_path, report)
        if platform.system() != "Linux" or platform.machine() != "x86_64":
            report["status"] = "unsupported"
            raise RuntimeError("Only Linux x86-64 is declared")
        if not args.extraction_only:
            if digest(ROOT / "toolchain.lock.json") != digest("/opt/cpp-contracts/toolchain.lock.json"):
                raise RuntimeError("Image's embedded lock differs from requested lock; rebuild")
            revision = subprocess.check_output(["git", "-C", "/opt/rattle", "rev-parse", "HEAD"], text=True, timeout=60).strip()
            if revision != lock["rattle"]["revision"] or revision != lock["antt"]["revision"]:
                raise RuntimeError("Rattle/AnTT source revision differs from lock")
        clang = subprocess.check_output(["clang++", "--version"], text=True, timeout=60)
        if f"clang version {lock['clang_version']} " not in clang or platform.python_version() != lock["python_version"]:
            raise RuntimeError("Clang/Python versions differ from lock")
        report["toolchain"] = lock
        report["observed_versions"] = {"clang": clang, "python": sys.version}
        report["input_sha256"] = {name: digest(ROOT / name) for name in
                                  ["toolchain.lock.json", "Dockerfile", "profiles.json", "extraction.cpp", "smoke.py"]}
        if args.seastar:
            baseline = json.loads((ROOT.parent / "docs/baselines/seastar.json").read_text())
            if args.seastar_revision != baseline["baseline"]["sha"]:
                raise RuntimeError("Seastar checkout differs from recorded synchronized baseline")
        extract(directory, profiles, args.seastar, report, report_path)
        if args.extraction_only:
            report["proof_tools"] = "unexamined"
            report["status"] = "partial"
        else:
            report["artifact_sha256"] = {name: digest(shutil.which(name)) for name in ["clang++", "python3", "rattle", "antt", "antt-core", "bazel"]}
            report["dependency_lock_sha256"] = {name: digest(Path("/opt/rattle") / name) for name in
                                                  ["antt/Cargo.lock", "rattle/MODULE.bazel.lock"]}
            report["checks"].extend(proof_smokes(directory))
            report["status"] = "passed"
        identity = {key: report[key] for key in ["image_id", "toolchain", "profiles", "input_sha256"]}
        identity["artifacts"] = report.get("artifact_sha256", {})
        report["environment_cache_key"] = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        if report["status"] != "unsupported":
            report["status"] = "tool-error"
        report["error"] = str(error)
    finally:
        write_report(report_path, report)
        restore_output_owner(directory, report_path)
    print(json.dumps({"status": report["status"], "report": str(report_path)}))
    return 0 if report["status"] in {"passed", "partial"} else 2


if __name__ == "__main__":
    raise SystemExit(main())
