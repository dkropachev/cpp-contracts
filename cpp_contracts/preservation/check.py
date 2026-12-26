"""Fresh source-linked AST-model checks. Full #15 preservation remains unproved."""

from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import (file_hash, invoke, provenance, source_inputs, VerificationError,
                                            implementation_identity as verification_identity)

from .ast import capture
from .generate import generate, Unsupported


SEMANTICS = "cpp-contracts.ast-scalar.v1"
AST_FINGERPRINT_FORMAT = "cpp-contracts.ast-buffer-digests.v1"


def _fingerprint_inputs(ir, contracts, ast):
    """Bind each shared buffer list once, keeping inline evidence for generators.

    The capture owns all lists and observations for the lifetime of these
    identity lookups. Only canonical content digests enter the fingerprints.
    """
    buffers, projected, profiles = {}, {}, []
    for profile in ast["profiles"]:
        observations = []
        for observation in profile["observations"]:
            parsed = observation["parsed_buffers"]
            key = id(parsed)
            if key not in buffers:
                buffers[key] = digest(parsed)
            view = {**observation, "parsed_buffers": buffers[key]}
            observations.append(view)
            projected[id(observation)] = view
        profiles.append({**profile, "observations": observations})
    fingerprint = digest({"format": AST_FINGERPRINT_FORMAT, "ir": ir, "contracts": contracts,
                          "ast": {**ast, "profiles": profiles}})
    return fingerprint, projected


def implementation_identity(*, semantics=SEMANTICS):
    directory = Path(__file__).parent
    files = {p.name: file_hash(p) for p in sorted(directory.iterdir()) if p.suffix in {".py", ".antt"}}
    specification = directory.parents[1] / "docs/preservation/README.md"
    files["specification"] = file_hash(specification) if specification.is_file() else "not-packaged"
    return {"semantics": semantics, "files": files, "fingerprint": digest({"semantics": semantics, "files": files})}


def _expected_assumptions(semantics, builtin_targets=()):
    from .state import SEMANTICS as STATE_SEMANTICS
    from .loop_generate import SEMANTICS as LOOP_SEMANTICS
    if semantics == SEMANTICS:
        return []
    if semantics == STATE_SEMANTICS:
        from cpp_contracts.lifetime.builtin import ASSUMPTION
        return ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1",
                "restricted-cpp-ast-state-model-v5", *((ASSUMPTION,) if builtin_targets else ())]
    if semantics == LOOP_SEMANTICS:
        return ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1",
                "restricted-cpp-ast-state-model-v5", "restricted-cpp-ast-loop-model-v1"]
    raise VerificationError("unknown preservation semantics")


def snapshot(project):
    raw = Path(project)
    if raw.is_symlink():
        raise VerificationError("preservation project must not redirect through a symlink")
    project = raw.resolve()
    src = project / "src"
    if src.is_symlink() or not src.is_dir():
        raise VerificationError("preservation project src directory is missing or indirect")
    paths = [project / "antt-project.json", project / "inputs.json",
             *sorted(p for p in src.rglob("*") if p.is_file() or p.is_symlink())]
    result = {}
    for path in paths:
        if path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(project):
            raise VerificationError("preservation project input is missing or indirect")
        result[str(path.relative_to(project))] = file_hash(path)
    return result


@dataclass(frozen=True)
class AnTTTools:
    antt_root: Path
    antt: Path
    antt_core: Path
    timeout: int = 120

    def identity(self, lock):
        root = Path(self.antt_root).resolve()
        # The locked image owns the repository, while proof CI runs as the host UID.
        git = ["git", "-c", "safe.directory=" + str(root.parent), "-C", str(root)]
        revision = subprocess.run([*git, "rev-parse", "HEAD"], check=True,
                                  capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run([*git, "status", "--porcelain", "--untracked-files=no"], check=True,
                               capture_output=True, text=True).stdout
        if revision != lock["antt"]["revision"] or dirty:
            raise VerificationError("AnTT repository must be clean and match the pinned revision")
        # Include the actual mounted standard/native modules. Even an untracked
        # module that changes import resolution invalidates this observation.
        library = {str(p.relative_to(root)): file_hash(p) for p in sorted((root / "lib").rglob("*"))
                   if p.is_file() and p.suffix in {".antt", ".json"}}
        return {"revision": revision, "library": library, "binaries": {
            "antt": {"file": str(Path(self.antt).resolve()), "sha256": file_hash(self.antt)},
            "antt_core": {"file": str(Path(self.antt_core).resolve()), "sha256": file_hash(self.antt_core)}},
            "environment_acceptance": "not assessed by this component API; installed checker identities are recorded"}

    def check(self, project):
        project = Path(project).resolve()
        before = snapshot(project)
        required = json.loads((project / "inputs.json").read_text()).get("required_theorems", ["preservation.ast_to_ir"])
        if not isinstance(required, list) or not required or any(not isinstance(name, str) or not name for name in required) or len(set(required)) != len(required):
            raise VerificationError("invalid required preservation theorem set")
        cache = project / "proof-cache"
        cache.mkdir()  # A previous proof result cannot survive this operation.
        checks = {"elaboration": invoke([self.antt, "check", "src"], project, project / "antt.log",
            timeout=self.timeout, environment={"ANTT_CACHE_DIR": str(cache)})}
        if checks["elaboration"]["status"] == "checked":
            for index, theorem in enumerate(required):
                key = "both_kernels" if index == 0 else "kernel:" + theorem
                log = project / ("antt-core.log" if index == 0 else "antt-core-" + str(index) + ".log")
                checks[key] = invoke([self.antt_core, "--kernel", "both", "--allow-native-ext", "nat",
                    "--show", theorem, cache], project, log, timeout=self.timeout)
                if checks[key]["status"] == "checked":
                    text = log.read_text()
                    if '"' + theorem + '"' not in text or "axioms: none" not in text:
                        checks[key].update(status="tool-error", reason="missing exact theorem or no-axioms receipt")
        if before != snapshot(project):
            raise VerificationError("preservation inputs changed during checking")
        statuses = {entry["status"] for entry in checks.values()}
        status = "tool-error" if "tool-error" in statuses else "unproved" if "unproved" in statuses else "checked"
        return {"status": status, "scope": "AST-model-to-IR only", "project": str(project), "checks": checks, "generated_inputs": before}


def _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *,
            relation_generator, semantics, external_assumptions=(), configuration=None,
            builtin_targets=(), builtin_ir_receipts=None, **options):
    """Re-extract original source and check every matching AST observation.

    This development API never emits a proved executable/source-preservation
    result. Its successful checks cover only the stated AST-model→IR relation.
    Source contracts are retained/bound, not established by this equality check.
    """
    directory = Path(output_directory).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    ir, contracts, joined = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    initial_ast_receipts = []
    ast = capture(source_root, compilation_database, profiles, toolchain_lock,
                  builtin_targets=builtin_targets, builtin_receipts=initial_ast_receipts, **options)
    lock = json.loads(Path(toolchain_lock).read_text())
    tool_identity, implementation = tools.identity(lock), implementation_identity(semantics=semantics)
    verification = verification_identity()
    input_fingerprint, projected = _fingerprint_inputs(ir, contracts, ast)
    for name, value in (("ir", ir), ("contracts", contracts), ("ast", ast)):
        (directory / ("input-" + name + ".json")).write_text(json.dumps(value, indent=2) + "\n")
    report = {"schema_version": 1, "kind": "preservation-development-assessment", "outcome": "unproved",
              "semantics": semantics, "implementation": implementation, "tools": tool_identity,
              "verification_implementation": verification,
              "ast_fingerprint_format": AST_FINGERPRINT_FORMAT,
              "inputs_fingerprint": input_fingerprint, "profiles": [],
              "trusted_bridges": ["Clang parsing/type checking and actual AST capture", "restricted C++ AST-model adequacy",
                                  "verification-IR reification and declared verification semantics", "AnTT elaborator/kernels/native Nat",
                                  "installed checker binaries, driver, artifact publication and digest implementation"],
              "external_assumptions": list(external_assumptions),
              "configuration": configuration,
              "required_pending": ["AST model adequacy beyond declared trust", "IR-to-Rattle-MIR checked relation",
                                   "remaining source-to-MIR heap/lifetime/exception composition and unsupported language forms",
                                   "backend/executable composition"]}
    for profile in ir["profiles"]:
        result = {"id": profile["id"], "status": profile["status"], "functions": []}
        report["profiles"].append(result)
        if profile["status"] != "extracted":
            continue
        actual = next(p for p in ast["profiles"] if p["id"] == profile["id"])
        inventory_profile = next(p for p in ast["inventory"]["profiles"] if p["id"] == profile["id"])
        if actual["status"] != "inventoried" or inventory_profile["input_fingerprint"] != profile["input_fingerprint"]:
            raise VerificationError("AST and IR parse context inputs differ")
        entries = {e["id"]: e for e in inventory_profile["functions"]}
        for function in profile["functions"]:
            contract = joined[profile["id"], function["id"]]
            observations = [o for o in actual["observations"] if o["target_id"] == function["id"]]
            entry = entries[function["id"]]
            if any(entry[key] != function[key] for key in ("source_fingerprint", "dependency_fingerprint")):
                raise VerificationError("AST and IR source identities differ")
            observation_digest = digest({"format": AST_FINGERPRINT_FORMAT,
                                         "observations": [projected[id(o)] for o in observations]})
            item = {"target_id": function["id"], "qualified_name": function["qualified_name"], "outcome": "unproved",
                    "binding": {"verification": provenance(ir, profile, function, contract, contracts, tool_identity),
                                "preservation": implementation, "ast_observations": observation_digest}, "relations": []}
            result["functions"].append(item)
            if function["closure_status"] != "extracted":
                item.update(outcome=function["closure_status"], reason="IR dependency closure is incomplete or unsupported")
                continue
            contexts = sorted(o["context"] for o in observations)
            if not contexts or contexts != sorted(function["observing_contexts"]):
                raise VerificationError("missing or duplicated AST definition contexts")
            for observation in observations:
                project = directory / digest({"target": function["id"], "context": observation["context"]})
                try:
                    relation_generator(observation, ir, profile, function, contract, contracts, project, tools.antt_root)
                    relation = tools.check(project)
                    relation["context"] = observation["context"]
                    item["relations"].append(relation)
                    if relation["status"] == "tool-error":
                        item["outcome"] = "tool-error"
                except Unsupported as error:
                    item.update(outcome="unsupported", reason=str(error))
                    break
    current_ir, current_contracts, _ = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    final_ast_receipts = []
    current_ast = capture(source_root, compilation_database, profiles, toolchain_lock,
                          builtin_targets=builtin_targets, builtin_receipts=final_ast_receipts, **options)
    if (_fingerprint_inputs(current_ir, current_contracts, current_ast)[0] != input_fingerprint
            or tools.identity(lock) != tool_identity or implementation_identity(semantics=semantics) != implementation
            or verification_identity() != verification):
        raise VerificationError("source/contract/profile/model/implementation/checker changed during preservation checking")
    if any(f["outcome"] == "tool-error" for p in report["profiles"] for f in p["functions"]):
        report["outcome"] = "tool-error"
    if builtin_targets:
        from .builtin import retain_receipts
        report["native_builtin_evidence"] = retain_receipts(directory, "native-builtin-receipts.json.gz",
            [initial_ast_receipts, final_ast_receipts, builtin_ir_receipts], ast)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, **options):
    """Fresh actual-source scalar AST-model relation; globally unproved."""
    def scalar_generator(observation, ir, profile, function, contract, contracts, project, antt_root):
        return generate(observation, function, contract, project, antt_root)
    return _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools,
                   relation_generator=scalar_generator, semantics=SEMANTICS, **options)


def assess_stateful(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *, builtin_targets=(), **options):
    """Fresh actual-source state/heap/exception relation; globally unproved."""
    from cpp_contracts.lifetime import extension
    from cpp_contracts.lifetime.builtin import targets
    from .state import generate_state, SEMANTICS as STATE_SEMANTICS
    selected = targets(builtin_targets)
    receipts = []
    return _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools,
                   relation_generator=generate_state, semantics=STATE_SEMANTICS,
                   extension=extension(builtin_targets=selected, builtin_receipts=receipts),
                   builtin_targets=selected, builtin_ir_receipts=receipts,
                   configuration={"builtin_targets": list(selected)} if selected else None,
                   external_assumptions=tuple(_expected_assumptions(STATE_SEMANTICS, selected)), **options)


def assess_loops(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *, loop_bounds, source_bound=2, **options):
    """Fresh source-loop correspondence with mandatory no-cutoff/trace proofs."""
    from cpp_contracts.lifetime import extension
    from cpp_contracts.lifetime.verification import LifetimeStrategy
    from cpp_contracts.ir.schema import walk_nodes
    from .loop_generate import generate_loop, SEMANTICS as LOOP_SEMANTICS
    from .state import generate_state
    bounds = json.loads(json.dumps(LifetimeStrategy(loop_bounds=loop_bounds).loop_bounds))
    if type(source_bound) is not int or not 0 <= source_bound <= 8:
        raise ValueError("source expansion bound must be an integer from zero through eight")
    def generator(observation, ir, profile, function, contract, contracts, project, antt_root):
        known = {node["id"] for f in profile["functions"] for node in walk_nodes(f["body"]) if node["op"] == "while"}
        if set(bounds) - known:
            raise Unsupported("loop bound does not name an actual canonical source while")
        if not contract["predicates"]["loop-invariant"]:
            return generate_state(observation, ir, profile, function, contract, contracts, project, antt_root)
        return generate_loop(observation, ir, profile, function, contract, contracts, project, antt_root,
                             bound=source_bound, loop_bounds=bounds)
    return _assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools,
        relation_generator=generator, semantics=LOOP_SEMANTICS, extension=extension(),
        configuration={"loop_bounds": bounds, "source_bound": source_bound},
        external_assumptions=tuple(_expected_assumptions(LOOP_SEMANTICS)), **options)


def require_current_inputs(report, source_root, compilation_database, profiles, toolchain_lock, tools, **options):
    """Reject stale provenance; this is not a semantic proof or receipt verifier."""
    from .state import SEMANTICS as STATE_SEMANTICS
    from .loop_generate import SEMANTICS as LOOP_SEMANTICS
    if report.get("kind") != "preservation-development-assessment" or report.get("outcome") not in {"unproved", "tool-error"}:
        raise VerificationError("invalid preservation assessment kind or outcome")
    if report.get("ast_fingerprint_format") != AST_FINGERPRINT_FORMAT:
        raise VerificationError("unknown preservation AST fingerprint format")
    if report["semantics"] not in {SEMANTICS, STATE_SEMANTICS, LOOP_SEMANTICS}:
        raise VerificationError("unknown preservation semantics")
    if report["semantics"] == SEMANTICS and report.get("configuration") is not None:
        raise VerificationError("scalar preservation configuration must be absent")
    if report["semantics"] == LOOP_SEMANTICS:
        requested = {"loop_bounds": options.pop("loop_bounds", None), "source_bound": options.pop("source_bound", None)}
        if requested != report.get("configuration"):
            raise VerificationError("preservation loop proof configuration is stale or missing")
    builtin_targets = options.pop("builtin_targets", ())
    from cpp_contracts.lifetime.builtin import targets
    builtin_targets = targets(builtin_targets)
    if builtin_targets or report["semantics"] == STATE_SEMANTICS and report.get("configuration") is not None:
        if report["semantics"] != STATE_SEMANTICS or report.get("configuration") != {"builtin_targets": list(builtin_targets)}:
            raise VerificationError("independent source builtin configuration differs")
    if report.get("external_assumptions") != _expected_assumptions(report["semantics"], builtin_targets):
        raise VerificationError("preservation external assumptions are stale or missing")
    if report["semantics"] in {STATE_SEMANTICS, LOOP_SEMANTICS}:
        from cpp_contracts.lifetime import extension
        options = {**options, "extension": extension(builtin_targets=builtin_targets, builtin_receipts=[])}
    ir, contracts, joined = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    ast = capture(source_root, compilation_database, profiles, toolchain_lock,
                  builtin_targets=builtin_targets, builtin_receipts=[], **options)
    lock = json.loads(Path(toolchain_lock).read_text())
    fingerprint, projected = _fingerprint_inputs(ir, contracts, ast)
    if (fingerprint != report["inputs_fingerprint"]
            or implementation_identity(semantics=report["semantics"]) != report["implementation"] or tools.identity(lock) != report["tools"]
            or verification_identity() != report.get("verification_implementation")):
        raise VerificationError("preservation assessment inputs are stale")
    if builtin_targets:
        if "native_builtin_evidence" not in report:
            raise VerificationError("missing independent source builtin raw receipt evidence")
        from .builtin import validate_receipts
        validate_receipts(report["native_builtin_evidence"], ast)
    elif report.get("native_builtin_evidence") is not None:
        raise VerificationError("unexpected builtin raw receipt evidence without builtin targets")
    if not isinstance(report.get("profiles"), list) or len(report["profiles"]) != len(ir["profiles"]):
        raise VerificationError("preservation report profiles differ from fresh extraction")
    for retained_profile, profile in zip(report["profiles"], ir["profiles"]):
        if retained_profile.get("id") != profile["id"] or retained_profile.get("status") != profile["status"]:
            raise VerificationError("preservation report profile status differs from fresh extraction")
        if profile["status"] != "extracted":
            if retained_profile.get("functions"):
                raise VerificationError("non-extracted preservation profile contains functions")
            continue
        actual = next(p for p in ast["profiles"] if p["id"] == profile["id"])
        if not isinstance(retained_profile.get("functions"), list) or len(retained_profile["functions"]) != len(profile["functions"]):
            raise VerificationError("preservation report functions differ from fresh extraction")
        for item, function in zip(retained_profile["functions"], profile["functions"]):
            contract = joined[profile["id"], function["id"]]
            observations = [o for o in actual["observations"] if o["target_id"] == function["id"]]
            expected_ast = digest({"format": AST_FINGERPRINT_FORMAT,
                                   "observations": [projected[id(o)] for o in observations]})
            expected_ver = provenance(ir, profile, function, contract, contracts, report["tools"])
            if (item.get("target_id") != function["id"]
                    or item.get("binding") != {"verification": expected_ver,
                                               "preservation": report["implementation"],
                                               "ast_observations": expected_ast}):
                raise VerificationError("preservation function binding is stale")
            if function["closure_status"] != "extracted":
                if item.get("outcome") != function["closure_status"] or item.get("relations"):
                    raise VerificationError("incomplete or unsupported closure outcome differs from fresh extraction")
                continue
            if item.get("outcome") not in {"unproved", "tool-error", "unsupported"}:
                raise VerificationError("invalid preservation function outcome")
            if item["outcome"] in {"unproved", "tool-error"}:
                if sorted(r.get("context") for r in item["relations"]) != sorted(function["observing_contexts"]):
                    raise VerificationError("preservation function relations omit observing contexts")
            for relation in item["relations"]:
                if snapshot(relation["project"]) != relation["generated_inputs"]:
                    raise VerificationError("generated preservation model or theorem inputs are stale")
                for check in relation["checks"].values():
                    log = Path(check["log"])
                    if log.is_symlink() or not log.is_file() or file_hash(log) != check["log_sha256"]:
                        raise VerificationError("retained checker log changed")
    return True
