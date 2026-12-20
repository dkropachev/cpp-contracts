"""Invoke real proof tools and bind their verdicts to fresh source extraction."""

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess

import cpp_contracts.contracts as contracts_package
from cpp_contracts.contracts import lint
from cpp_contracts.inventory import inventory
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import extract_ir
from cpp_contracts.ir.identity import implementation_identity as ir_identity

from .generate import generate, generate_counterexample, Unsupported


class VerificationError(ValueError):
    pass


def file_hash(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def implementation_identity():
    directory = Path(__file__).parent
    files = {}
    for package, package_directory in (("verification", directory), ("contracts", Path(contracts_package.__file__).parent)):
        files.update({package + "/" + p.name: file_hash(p) for p in sorted(package_directory.iterdir()) if p.suffix in {".py", ".antt"}})
    for name in ("docs/verification/README.md", "docs/contracts.md"):
        path = directory.parents[1] / name
        files[name] = file_hash(path) if path.is_file() else "not-packaged"
    return {"component": "cpp_contracts.verification", "files": files, "fingerprint": digest(files)}


def snapshot(directory):
    """Only inputs; Bazel links/outputs and private checker caches are excluded."""
    directory = Path(directory)
    prefixes = [directory / name for name in ("src", "specs", "proofs", "antt/src", "specification")]
    paths = [directory / name for name in ("BUILD.bazel", "MODULE.bazel", "antt/antt-project.json")]
    for prefix in prefixes:
        paths.extend(p for p in prefix.rglob("*") if p.is_file())
    return {str(p.relative_to(directory)): file_hash(p) for p in sorted(set(paths))}


def invoke(arguments, cwd, log, *, timeout, environment=None):
    """No shell, no inherited proof cache, and no orphan after a time limit."""
    env = {**os.environ, **(environment or {})}
    with Path(log).open("wb") as output:
        process = subprocess.Popen(list(map(str, arguments)), cwd=cwd, env=env, stdout=output,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            return {"status": "unproved", "reason": "checker time limit", "exit_code": None,
                    "log": str(log), "log_sha256": file_hash(log), "command": list(map(str, arguments)), "cwd": str(cwd)}
    return {"status": "checked" if code == 0 else "unproved" if code in {1, 3} else "tool-error",
            "exit_code": code, "log": str(log), "log_sha256": file_hash(log), "command": list(map(str, arguments)), "cwd": str(cwd)}


@dataclass(frozen=True)
class ProofTools:
    rattle_root: Path
    antt: Path
    antt_core: Path
    bazel: Path
    timeout: int = 1800

    @property
    def antt_root(self):
        return self.rattle_root.parent / "antt"

    def identity(self, lock):
        repository = self.rattle_root.parent
        revision = subprocess.run(["git", "-C", str(repository), "rev-parse", "HEAD"],
                                  text=True, capture_output=True, check=True).stdout.strip()
        dirty = subprocess.run(["git", "-C", str(repository), "status", "--porcelain", "--untracked-files=no"],
                               text=True, capture_output=True, check=True).stdout
        if revision != lock["rattle"]["revision"] or revision != lock["antt"]["revision"] or dirty:
            raise VerificationError("proof repository must be clean and match the pinned Rattle/AnTT revision")
        binaries = {"rattle": self.rattle_root / "build/rattle", "antt": self.antt,
                    "antt-core": self.antt_core, "bazel": self.bazel}
        identities = {name: {"file": str(path.resolve()), "sha256": file_hash(path)} for name, path in binaries.items()}
        if identities["bazel"]["sha256"] != lock["bazel"]["sha256"]:
            raise VerificationError("Bazel binary does not match the pinned toolchain lock")
        return {"repository_revision": revision, "repository_dirty": False,
                "binaries": identities, "rust_toolchain": lock["rust_toolchain"],
                "trust": "pinned repository, installed checker binaries, Rust build and Bazel driver"}

    def check_counterexample(self, project):
        project = Path(project).resolve()
        paths = (project / "src/Lib.antt", project / "antt-project.json")
        before = {str(path): file_hash(path) for path in paths}
        cache = project / "proof-cache"
        cache.mkdir()
        checks = {"elaboration": invoke([self.antt, "check", "src"], project, project / "antt.log",
                  timeout=self.timeout, environment={"ANTT_CACHE_DIR": str(cache)})}
        if checks["elaboration"]["status"] == "checked":
            checks["kernels"] = invoke([self.antt_core, "--kernel", "both", "--allow-native-ext", "nat",
                "--show", "counterevidence.checked_counterexample", cache], project, project / "antt-core.log", timeout=self.timeout)
        if before != {str(path): file_hash(path) for path in paths}:
            raise VerificationError("counterexample inputs changed during checking")
        return {"status": "checked" if all(c["status"] == "checked" for c in checks.values()) else "unproved", "checks": checks,
                "generated_inputs": before}

    def check(self, project):
        project = Path(project).resolve()
        before = snapshot(project)
        cache = project / "proof-cache"
        cache.mkdir()  # fresh, private: never use a previous accepted theorem
        antt = invoke([self.antt, "check", "src"], project / "antt", project / "antt.log",
                      timeout=self.timeout, environment={"ANTT_CACHE_DIR": str(cache)})
        checks = {"source_contract": antt}
        if antt["status"] == "checked":
            checks["source_contract_kernel"] = invoke(
                [self.antt_core, "--kernel", "both", "--allow-native-ext", "nat", "--show", "obligations.source_contract", cache],
                project, project / "antt-core.log", timeout=self.timeout)
        # The Rattle function's contract is the IR interpreter equality. A
        # successful standalone source contract cannot replace this MIR proof.
        checks["ir_to_rattle_mir"] = invoke(
            [self.bazel, "--batch", "--ignore_all_rc_files", "--output_user_root=" + str(project / "bazel-output"),
             "build", "--define=checked=off", "--jobs=2", "--local_resources=memory=12000", "//:checked"],
            project, project / "rattle.log", timeout=self.timeout)
        if before != snapshot(project):
            raise VerificationError("generated inputs changed during proof checking")
        output = project / "bazel-bin/checked"
        theorem = project / "bazel-bin/checked.theorem"
        if checks["ir_to_rattle_mir"]["status"] == "checked":
            if not output.is_file() or not theorem.is_file():
                raise VerificationError("successful Rattle invocation produced no executable/theorem")
            checks["ir_to_rattle_mir"]["artifacts"] = {str(p.relative_to(project)): file_hash(p) for p in (output, theorem)}
        statuses = {c["status"] for c in checks.values()}
        outcome = "tool-error" if "tool-error" in statuses else "unproved" if "unproved" in statuses else "proved"
        return {"outcome": outcome, "checks": checks, "generated_inputs": before}


def provenance(ir, profile, function, contract, contracts, tools):
    data = {"source_revision": ir["source_revision"], "source_dirty": ir["source_dirty"],
            "target_id": function["id"], "source_fingerprint": function["source_fingerprint"],
            "dependency_fingerprint": function["dependency_fingerprint"], "ir_fingerprint": function["ir_fingerprint"],
            "contract_fingerprint": contract["contract_fingerprint"], "contract": contract,
            "type_contracts": contracts["types"], "profile_id": profile["id"],
            "profile_input_fingerprint": profile["input_fingerprint"], "profile_definitions": ir["profile_definitions"],
            "toolchain": ir["toolchain"], "tools": tools, "extractor": ir["implementation"],
            "backend": implementation_identity(), "external_assumptions": function["assumptions"]}
    return {**data, "fingerprint": digest(data)}


def source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options):
    original = inventory(source_root, compilation_database, profiles, toolchain_lock, **options)
    contracts = lint(original, library=options.get("library"))
    if contracts["status"] != "passed":
        raise VerificationError("contract lint failed: " + json.dumps(contracts["diagnostics"]))
    ir = extract_ir(source_root, compilation_database, profiles, toolchain_lock, **options)
    if ir["implementation"] != ir_identity():
        raise VerificationError("extractor implementation changed")
    joined = {(entry["profile_id"], entry["target_id"]): entry for entry in contracts["contracts"]}
    for profile in ir["profiles"]:
        for function in profile["functions"]:
            entry = joined.get((profile["id"], function["id"]))
            if entry is None or any(entry[key] != function[key] for key in ("source_fingerprint", "dependency_fingerprint")):
                raise VerificationError("stale or missing canonical contract/IR join")
    return ir, contracts, joined


def verify(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *,
           selected_profiles=None, include_prefixes=(".",), exclude_prefixes=(), library=None, counterexamples=None):
    """Extract actual current C++ and check generated obligations with real tools.

    No API accepts a handwritten Rattle program as evidence for original source.
    Failure returns no previous successful evidence and no cache is consulted.
    """
    if counterexamples is not None and (not isinstance(counterexamples, dict) or any(not isinstance(key, str) or not isinstance(value, list) for key, value in counterexamples.items())):
        raise VerificationError("counterexamples must map canonical IDs to argument lists")
    backend_before = implementation_identity()
    directory = Path(output_directory).resolve()
    if directory.exists():
        raise VerificationError("output directory must be fresh")
    directory.mkdir(parents=True)
    options = {"selected_profiles": selected_profiles, "include_prefixes": include_prefixes,
               "exclude_prefixes": exclude_prefixes, "library": library}
    ir, contracts, joined = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    lock = json.loads(Path(toolchain_lock).read_text())
    identity = tools.identity(lock)
    inputs_fingerprint = digest({"ir": ir, "contracts": contracts})
    (directory / "input-ir.json").write_text(json.dumps(ir, indent=2) + "\n")
    (directory / "input-contracts.json").write_text(json.dumps(contracts, indent=2) + "\n")
    report = {"schema_version": 1, "kind": "checked-verification", "trusted_components": [
        *ir["trusted_components"], "IR reification into Scalar.antt", "Scalar.antt declared semantics",
        "Rattle source-to-MIR frontend", "AnTT elaborator and both kernels", "installed proof binaries and build drivers"],
        "external_assumptions": [], "progress": "no bounded-safety, termination or eventual-completion claims are inferred",
        "inputs_fingerprint": inputs_fingerprint, "profiles": []}
    for profile in ir["profiles"]:
        result = {"id": profile["id"], "status": "checked" if profile["status"] == "extracted" else profile["status"], "reason": profile["reason"], "functions": []}
        report["profiles"].append(result)
        for function in profile["functions"]:
            contract = joined[profile["id"], function["id"]]
            binding = provenance(ir, profile, function, contract, contracts, identity)
            item = {"target_id": function["id"], "qualified_name": function["qualified_name"],
                    "source": function["owner"], "annotation_status": contract["status"],
                    "binding": binding, "outcome": "unproved", "checks": {}}
            result["functions"].append(item)
            if contract["status"] != "ready":
                item["reason"] = "contract is pending"
                continue
            project = directory / binding["fingerprint"]
            try:
                generate(function, contract, project, tools.rattle_root, tools.antt_root)
            except Unsupported as error:
                item.update(outcome="unsupported", reason=str(error))
                continue
            (project / "binding.json").write_text(json.dumps(binding, indent=2) + "\n")
            item.update(tools.check(project))
            witness = (counterexamples or {}).get(function["id"])
            if witness is not None and item["outcome"] == "unproved" and item["checks"]["ir_to_rattle_mir"]["status"] == "checked":
                evidence_project = generate_counterexample(function, contract, project, witness, tools.antt_root)
                evidence = tools.check_counterexample(evidence_project)
                if item["generated_inputs"] != snapshot(project):
                    raise VerificationError("generated IR/program changed during counterexample checking")
                item["counterevidence"] = {"arguments": witness, **evidence}
                if evidence["status"] == "checked":
                    item["outcome"] = "violated"
            item["obligations"] = {"source_contract": str(project / "antt/src/Lib.antt"),
                                   "ir_to_rattle_mir": str(project / "src/main.rt")}
    current_ir, current_contracts, _ = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    if (digest({"ir": current_ir, "contracts": current_contracts}) != inputs_fingerprint
            or identity != tools.identity(lock) or implementation_identity() != backend_before):
        raise VerificationError("source, contract, dependency or proof tool changed during verification")
    report["status"] = "proved" if any(p["functions"] for p in report["profiles"]) and all(p["status"] in {"checked", "unexamined"} and all(f["outcome"] == "proved" for f in p["functions"]) for p in report["profiles"]) else "incomplete"
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
