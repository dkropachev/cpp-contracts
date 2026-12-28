"""Join fresh source component checks without inventing an executable theorem."""

import copy
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re

from cpp_contracts.executable.codegen.check import implementation_identity as codegen_identity
from cpp_contracts.executable.composition.capture import _implementation as composition_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.preservation.check import (
    AnTTTools, SEMANTICS as SCALAR_SEMANTICS, _validated_source_inputs, assess,
    implementation_identity as preservation_identity, require_current_inputs,
)
from cpp_contracts.runs import Run, load_run
from cpp_contracts.verification import ProofTools, VerificationError, assess_source_contracts
from cpp_contracts.verification.check import (
    file_hash, implementation_identity as verification_identity, provenance, source_inputs,
)
from cpp_contracts.verification.strategy import ScalarStrategy, strategy_identity


CANONICAL_TARGET_RE = re.compile(r"clang:[0-9a-f]{64}")
VALID_SOURCE_OUTCOMES = frozenset({"proved", "conditional", "violated", "unproved", "unsupported", "tool-error"})
VALID_PRESERVATION_OUTCOMES = frozenset({"unproved", "unsupported", "incomplete", "tool-error"})
VALID_EXECUTABLE_OUTCOMES = frozenset({"unproved", "conditional", "unsupported", "violated", "tool-error"})

_PROGRESS_STATUS = {
    "outcome": "unproved",
    "discharged_by_safety": False,
    "premises": [
        "fair scheduling and non-blocking system-call responses are separate progress premises",
        "pinned Rattle backend theorems permit resource aborts including stack overflow at any call",
    ],
    "reason": "safety components do not imply termination, resource sufficiency, or eventual completion",
}

_UNSUPPORTED_BOUNDARIES = {
    "ordinary_clang_seastar_executable": "unsupported; no assurance claim concerns a normal Clang-built Seastar binary",
    "cpp_unwinding": "unsupported in the closed generated-Rattle route",
    "foreign_code_ffi": "unsupported; foreign contracts are axioms and have no checked machine-code theorem",
    "user_assembly": "unsupported",
    "stateful_gate_representation": "unsupported until checked record/lifetime/ownership representation and contract proofs exist",
}

_CONDITIONAL_BOUNDARIES = {
    "x86_64_linux_machine_model": "conditional on x86-64-v3 CPU and modeled Linux 6.18 launch assumptions",
    "runtime_and_allocation": "conditional on pinned Rattle runtime memory-refusal/overflow model",
    "system_calls_and_loader": "conditional on explicit Linux syscall/loader/host assumptions",
    "backend_function_fallback": "conditional on pinned preset fallback rules; unproved compilation fallback forbidden",
}


def progress_status():
    """Return a fresh structured progress record strictly separate from safety."""
    return copy.deepcopy(_PROGRESS_STATUS)


def unsupported_boundaries(*, extra=None):
    result = dict(_UNSUPPORTED_BOUNDARIES)
    if extra:
        result.update(extra)
    return result


def conditional_boundaries(*, extra=None):
    result = dict(_CONDITIONAL_BOUNDARIES)
    if extra:
        result.update(extra)
    return result


def source_evidence_from_components(components_report, target):
    """Extract a validated Stage 1 source-evidence record from a pilot-component-assessment."""
    if type(target) is not Target:
        raise VerificationError("source_evidence_from_components requires an explicit immutable Target")
    target.__post_init__()
    if (not isinstance(components_report, dict)
            or components_report.get("kind") != "pilot-component-assessment"
            or components_report.get("schema_version") != 1):
        raise VerificationError("expected a schema_version 1 pilot-component-assessment report")
    if components_report.get("outcome") not in {"unproved", "tool-error"}:
        raise VerificationError("pilot component report cannot assert a proved or invalid outcome")
    matches = [
        item for item in components_report.get("targets", ())
        if isinstance(item, dict)
        and (item.get("profile_id"), item.get("target_id"), item.get("role"))
        == (target.profile_id, target.target_id, target.role)
    ]
    if len(matches) != 1:
        raise VerificationError("selected canonical pilot target/role is missing or duplicated in component report")
    entry = matches[0]
    binding = entry.get("binding")
    _verify_binding_fingerprint(binding, "pilot-component")
    outcomes = entry.get("component_outcomes")
    if not isinstance(outcomes, dict) or "source" not in outcomes:
        raise VerificationError("pilot component target lacks source outcome")
    source_outcome = outcomes["source"]
    if source_outcome not in VALID_SOURCE_OUTCOMES:
        raise VerificationError("pilot component target has invalid source outcome: " + repr(source_outcome))
    if components_report.get("outcome") == "tool-error" and source_outcome != "tool-error":
        source_outcome = "tool-error"
    source_location = entry.get("source")
    if not isinstance(source_location, dict) or not source_location:
        source_location = (binding.get("contract") or {}).get("location") or {}
    return {
        "source_revision": binding["source_revision"],
        "source_dirty": binding["source_dirty"],
        "target_id": binding["target_id"],
        "source_location": copy.deepcopy(source_location),
        "source_fingerprint": binding["source_fingerprint"],
        "dependency_fingerprint": binding["dependency_fingerprint"],
        "contract_fingerprint": binding["contract_fingerprint"],
        "ir_fingerprint": binding["ir_fingerprint"],
        "profile_id": binding["profile_id"],
        "profile_input_fingerprint": binding["profile_input_fingerprint"],
        "toolchain": copy.deepcopy(binding["toolchain"]),
        "source_outcome": source_outcome,
        "contract": copy.deepcopy(binding.get("contract")),
        "type_contracts": copy.deepcopy(binding.get("type_contracts", [])),
        "profile_definitions": copy.deepcopy(binding.get("profile_definitions")),
        "extractor": copy.deepcopy(binding.get("extractor")),
        "tools": copy.deepcopy(binding.get("tools")),
        "trusted_components": list(components_report.get("trusted_components", ())),
        "external_assumptions": list(binding.get("external_assumptions", ())),
        "obligation_locations": copy.deepcopy(entry.get("obligation_locations", ())),
        "unexamined_profiles": list(components_report.get("unexamined_profiles", ())),
    }


@dataclass(frozen=True)
class Target:
    profile_id: str
    target_id: str
    role: str

    def __post_init__(self):
        if type(self.profile_id) is not str or not self.profile_id or self.profile_id.strip() != self.profile_id:
            raise VerificationError("pilot selection needs a nonempty canonical profile_id")
        if type(self.target_id) is not str or not CANONICAL_TARGET_RE.fullmatch(self.target_id):
            raise VerificationError("pilot selection needs a profile and canonical Clang target")
        if type(self.role) is not str or self.role not in {"integration-probe", "stateful-pilot"}:
            raise VerificationError("unknown pilot role")


def implementation_identity():
    package = Path(__file__).parent
    files = {p.name: file_hash(p) for p in sorted(package.glob("*.py"))}
    document = package.parents[2] / "docs/executable/pilot/README.md"
    files["documentation"] = file_hash(document) if document.is_file() else "not-packaged"
    data = {
        "component": "cpp_contracts.executable.pilot",
        "files": files,
        "verification": verification_identity(),
        "preservation": preservation_identity(),
        "codegen": codegen_identity(),
        "composition": composition_identity(),
        "strategy": strategy_identity(ScalarStrategy()),
    }
    # Strategy identities contain immutable tuples in process. Persist and
    # compare the same JSON representation when revalidating retained runs.
    return {**json.loads(json.dumps(data)), "fingerprint": digest(data)}


def evidence_files(directory):
    """Identity of retained component inputs/logs, not proof authentication."""
    directory = Path(directory)
    if directory.is_symlink() or not directory.is_dir():
        raise VerificationError("component evidence directory is missing or indirect")
    root = directory.resolve(strict=True)
    files = {}
    for path in sorted(directory.rglob("*")):
        relative = path.relative_to(directory)
        if path.is_symlink():
            raise VerificationError("component evidence must not redirect through symlinks")
        if "proof-cache" in relative.parts:
            continue
        if path.is_dir():
            continue
        if not path.is_file() or not path.resolve(strict=True).is_relative_to(root):
            raise VerificationError("component evidence entry is not a regular local file")
        files[str(relative)] = file_hash(path)
    return files


def find(report, target):
    profiles = [p for p in report["profiles"] if p["id"] == target.profile_id]
    if len(profiles) != 1 or profiles[0]["status"] == "unexamined":
        raise VerificationError("selected pilot profile was not examined")
    functions = [f for f in profiles[0]["functions"] if f["target_id"] == target.target_id]
    if len(functions) != 1:
        raise VerificationError("selected canonical pilot target is missing or duplicated")
    return functions[0]


JOIN_FIELDS = (
    "source_revision", "source_dirty", "target_id", "source_fingerprint",
    "dependency_fingerprint", "ir_fingerprint", "contract_fingerprint", "contract",
    "type_contracts", "profile_id", "profile_input_fingerprint", "profile_definitions",
    "toolchain", "extractor", "backend", "external_assumptions",
)

SHARED_STAGE_BINDING_FIELDS = (
    "source_revision", "source_dirty", "target_id", "source_fingerprint",
    "dependency_fingerprint", "ir_fingerprint", "contract_fingerprint", "contract",
    "type_contracts", "profile_id", "profile_input_fingerprint", "profile_definitions",
    "toolchain", "extractor", "external_assumptions",
)


def _selection(targets):
    targets = tuple(targets)
    if not targets or any(type(t) is not Target for t in targets):
        raise VerificationError("pilot needs explicit immutable targets")
    for target in targets:
        target.__post_init__()
    if len({(t.profile_id, t.target_id) for t in targets}) != len(targets):
        raise VerificationError("duplicate pilot target selection")
    return targets


def _verify_binding_fingerprint(binding, label):
    if not isinstance(binding, dict) or not isinstance(binding.get("fingerprint"), str):
        raise VerificationError(label + " binding lacks a fingerprint")
    expected = digest({key: value for key, value in binding.items() if key != "fingerprint"})
    if binding["fingerprint"] != expected:
        raise VerificationError(label + " binding fingerprint does not match its fields")


def _tools_agree(source_tools, preservation_tools):
    """Verify source-contract and preservation components used identical AnTT tools."""
    if not isinstance(source_tools, dict) or not isinstance(preservation_tools, dict):
        return False
    source_rev = source_tools.get("repository_revision")
    pres_rev = preservation_tools.get("revision")
    if not isinstance(source_rev, str) or not source_rev or source_rev != pres_rev:
        return False
    source_lib = source_tools.get("antt_library")
    pres_lib = preservation_tools.get("library")
    if not isinstance(source_lib, dict) or source_lib != pres_lib:
        return False
    source_bins = source_tools.get("binaries")
    pres_bins = preservation_tools.get("binaries")
    if not isinstance(source_bins, dict) or not isinstance(pres_bins, dict):
        return False
    for source_key, pres_key in (("antt", "antt"), ("antt-core", "antt_core")):
        if (not isinstance(source_bins.get(source_key), dict)
                or source_bins.get(source_key) != pres_bins.get(pres_key)):
            return False
    return True


def _source_tools_agree(left_tools, right_tools):
    """Verify two ProofTools identities share identical AnTT revision, library, and binaries."""
    if not isinstance(left_tools, dict) or not isinstance(right_tools, dict):
        return False
    if (left_tools.get("repository_revision") != right_tools.get("repository_revision")
            or not isinstance(left_tools.get("repository_revision"), str)
            or not left_tools.get("repository_revision")):
        return False
    if (not isinstance(left_tools.get("antt_library"), dict)
            or left_tools.get("antt_library") != right_tools.get("antt_library")):
        return False
    left_bins, right_bins = left_tools.get("binaries"), right_tools.get("binaries")
    if not isinstance(left_bins, dict) or not isinstance(right_bins, dict):
        return False
    for key in ("antt", "antt-core"):
        if not isinstance(left_bins.get(key), dict) or left_bins.get(key) != right_bins.get(key):
            return False
    return True


def _obligation_locations(contract, bridge):
    locations = []
    source = contract.get("source")
    if isinstance(source, dict) and source:
        locations.append({"kind": "source-target", "source": source})
    obligations = contract.get("obligations")
    if isinstance(obligations, dict):
        for kind, path in sorted(obligations.items()):
            if path is not None:
                locations.append({"kind": kind, "artifact": path, "source": source})
    for relation in bridge.get("relations", []):
        if isinstance(relation, dict):
            locations.append({
                "kind": "ast-model-to-ir",
                "context": relation.get("context"),
                "project": relation.get("project"),
                "source": source,
            })
    return locations


def _validate_component_tools(tools):
    if type(tools) is not ProofTools or type(tools.timeout) is not int or tools.timeout < 1:
        raise VerificationError("pilot component checking requires concrete ProofTools with a positive timeout")


def _component_report(directory, source, preservation, targets, before):
    """Join both scoped reports under the caller's ordered selection."""
    if (not isinstance(source, dict) or not isinstance(preservation, dict)
            or source.get("kind") != "source-contract-assessment"
            or source.get("proof_scope") != "source-contracts"
            or source.get("status") != "unproved"
            or preservation.get("kind") != "preservation-development-assessment"
            or preservation.get("outcome") not in {"unproved", "tool-error"}
            or preservation.get("implementation") != before["preservation"]
            or json.loads(json.dumps(source.get("strategy"))) != before["strategy"]):
        raise VerificationError("pilot components have different proof scopes or implementations")
    source_profiles = [(p["id"], p["status"] == "unexamined") for p in source.get("profiles", [])]
    pres_profiles = [(p["id"], p["status"] == "unexamined") for p in preservation.get("profiles", [])]
    if not source_profiles or source_profiles != pres_profiles:
        raise VerificationError("pilot components examined different profiles")
    source_dir = Path(directory) / "source-contracts"
    retained_ir, retained_contracts = source_dir / "input-ir.json", source_dir / "input-contracts.json"
    if retained_ir.exists() or retained_contracts.exists():
        if (retained_ir.is_symlink() or retained_contracts.is_symlink()
                or not retained_ir.is_file() or not retained_contracts.is_file()):
            raise VerificationError("retained source-contract inputs are missing or indirect")
        if digest({"ir": json.loads(retained_ir.read_text()),
                   "contracts": json.loads(retained_contracts.read_text())}) != source["inputs_fingerprint"]:
            raise VerificationError("retained source-contract inputs disagree with inputs_fingerprint")
    selected = []
    dirty_targets = []
    unsupported_targets = []
    for target in targets:
        contract, bridge = find(source, target), find(preservation, target)
        if (contract.get("outcome") not in VALID_SOURCE_OUTCOMES
                or bridge.get("outcome") not in VALID_PRESERVATION_OUTCOMES):
            raise VerificationError("pilot component target has an invalid or over-claimed outcome")
        left, right = contract["binding"], bridge["binding"]["verification"]
        _verify_binding_fingerprint(left, "source-contract")
        _verify_binding_fingerprint(right, "source-preservation")
        if left.get("backend") != before["verification"] or right.get("backend") != before["verification"]:
            raise VerificationError("pilot components used a different verification implementation")
        if any(left.get(field) != right.get(field) for field in JOIN_FIELDS):
            raise VerificationError("pilot component source/contract/profile bindings disagree")
        if not _tools_agree(left.get("tools"), right.get("tools")):
            raise VerificationError("pilot component AnTT checker identities disagree")
        if (type(left.get("source_dirty")) is not bool
                or not isinstance(left.get("source_revision"), str) or not left["source_revision"].strip()):
            raise VerificationError("pilot component binding lacks canonical source revision metadata")
        if left["source_dirty"]:
            dirty_targets.append(target.target_id)
        if "unsupported" in (contract["outcome"], bridge["outcome"]):
            unsupported_targets.append({
                "profile_id": target.profile_id,
                "target_id": target.target_id,
                "role": target.role,
                "source_outcome": contract["outcome"],
                "preservation_outcome": bridge["outcome"],
                "source_reason": contract.get("reason"),
                "preservation_reason": bridge.get("reason"),
            })
        selected.append({
            **asdict(target),
            "source_revision": left["source_revision"],
            "source_dirty": left["source_dirty"],
            "source": contract["source"],
            "annotation_status": contract["annotation_status"],
            "binding": left,
            "source_contract": contract["checks"],
            "ast_model_to_ir": bridge["relations"],
            "obligation_locations": _obligation_locations(contract, bridge),
            "component_outcomes": {"source": contract["outcome"], "preservation": bridge["outcome"]},
            "executable_outcome": "unproved",
        })
    has_tool_error = (
        preservation.get("outcome") == "tool-error"
        or any("tool-error" in item["component_outcomes"].values() for item in selected)
    )
    outcome = "tool-error" if has_tool_error else "unproved"
    unexamined_profiles = [p["id"] for p in source["profiles"] if p["status"] == "unexamined"]
    limitations = [
        "source-contract and AST-model-to-IR checks do not establish compiler-MIR, backend, link, or executable preservation",
        "no claim concerns a normal Clang-built Seastar executable",
    ]
    if unexamined_profiles:
        limitations.append("unexamined declared profiles remain open: " + ", ".join(unexamined_profiles))
    if dirty_targets:
        limitations.append("dirty source tree recorded for target(s): " + ", ".join(dirty_targets))
    if any(t.role == "stateful-pilot" for t in targets):
        limitations.append("stateful gate pilot requires checked record/lifetime/ownership representation and contract proofs")
    if unsupported_targets:
        limitations.append("unsupported component target(s) recorded explicitly without axiom substitution")
    return {
        "schema_version": 1, "kind": "pilot-component-assessment", "outcome": outcome,
        "claim": "fresh source-contract and AST-model-to-IR components only",
        "implementation": before, "targets": selected,
        "profiles": [{"id": p["id"], "status": p["status"]} for p in source["profiles"]],
        "unexamined_profiles": unexamined_profiles,
        "source_report": "source-contracts/report.json",
        "preservation_report": "source-preservation/report.json",
        "source_inputs_fingerprint": source["inputs_fingerprint"],
        "evidence_files": {name: evidence_files(directory / name)
                           for name in ("source-contracts", "source-preservation")},
        "executable": None,
        "pending_edges": ["IR-to-Rattle-MIR correspondence", "checked whole-program dev/O3 build",
                          "ABI/link/runtime composition", "checked main/process observation",
                          "stateful gate representation and source-linked contract"],
        "unsupported_boundaries": unsupported_boundaries(),
        "unsupported_targets": unsupported_targets,
        "conditional_boundaries": conditional_boundaries(),
        "limitations": limitations,
        "trusted_components": source["trusted_components"],
        "trusted_bridges": preservation["trusted_bridges"],
        "external_assumptions": source["external_assumptions"],
        "progress": progress_status(),
    }


def _can_share_source_inputs(preservation, options):
    # Extensions and evidence sinks can change extraction or require separate observations.
    return not options and preservation.get("semantics") == SCALAR_SEMANTICS


def assess_components(source_root, compilation_database, profiles, toolchain_lock,
                      output_directory, tools, *, targets, **options):
    """Run both real source APIs in fresh outputs, retaining their exact scope.

    This API does not accept historical reports or caller-provided proof status.
    Its successful component checks never establish MIR or executable assurance.
    """
    _validate_component_tools(tools)
    targets = _selection(targets)
    run = Run(output_directory, source_root, "pilot-components")
    before = implementation_identity()
    try:
        source = assess_source_contracts(
            source_root, compilation_database, profiles, toolchain_lock,
            run.directory / "source-contracts", tools, **options)
        ast_tools = AnTTTools(tools.antt_root, tools.antt, tools.antt_core, tools.timeout)
        preservation = assess(
            source_root, compilation_database, profiles, toolchain_lock,
            run.directory / "source-preservation", ast_tools, **options)
        report = _component_report(run.directory, source, preservation, targets, before)
        outcome = report["outcome"]
        paths = source_root, compilation_database, profiles, toolchain_lock
        shared = _can_share_source_inputs(preservation, options)
        if shared:
            current_ir, current_contracts, _ = _validated_source_inputs(preservation, *paths, ast_tools)
        else:
            current_ir, current_contracts, _ = source_inputs(*paths, **options)
        if digest({"ir": current_ir, "contracts": current_contracts}) != source["inputs_fingerprint"]:
            raise VerificationError("source inputs changed between pilot component checks")
        if not shared:
            require_current_inputs(preservation, *paths, ast_tools, **options)
        if before != implementation_identity():
            raise VerificationError("pilot implementation changed during component checking")
        run.add("pilot.json", report)
        run.finish(2 if outcome == "tool-error" else 1)
        return report
    except KeyboardInterrupt:
        run.fail("pilot component checking interrupted", interrupted=True)
        raise
    except Exception as error:
        run.fail(str(error))
        raise


def require_current_components(directory, source_root, compilation_database, profiles,
                               toolchain_lock, tools, *, targets, **options):
    """Recheck freshness only. No historical proof result is authenticated."""
    _validate_component_tools(tools)
    targets = _selection(targets)
    manifest, artifacts = load_run(directory)
    if (manifest["command"] != "pilot-components" or manifest["state"] != "completed"
            or manifest["exit_code"] not in {1, 2} or set(artifacts) != {"pilot.json"}
            or manifest.get("source_root") != str(Path(source_root).resolve(strict=True))):
        raise VerificationError("pilot component run is incomplete or has an invalid outcome")
    before = implementation_identity()
    directory = Path(directory).resolve()
    source_path = directory / "source-contracts/report.json"
    preservation_path = directory / "source-preservation/report.json"
    if (source_path.is_symlink() or preservation_path.is_symlink()
            or not source_path.is_file() or not preservation_path.is_file()):
        raise VerificationError("pilot component reports are missing or indirect")
    source = json.loads(source_path.read_text())
    preservation = json.loads(preservation_path.read_text())
    expected = _component_report(directory, source, preservation, targets, before)
    if (digest(expected) != digest(artifacts["pilot.json"])
            or manifest["exit_code"] != (2 if expected["outcome"] == "tool-error" else 1)):
        raise VerificationError("pilot component selection, reports or retained files differ")

    def source_identity():
        # On the shared path discovery precedes the lock checks in contract lint.
        lock = json.loads(Path(toolchain_lock).read_text())
        match lock:
            case {"rattle": {"revision": str()}, "antt": {"revision": str()}, "rust_toolchain": str()}:
                return tools.identity(lock, proof_scope="source-contracts")
            case _:
                raise VerificationError("pilot toolchain lock lacks valid Rattle, AnTT or Rust settings")

    paths = source_root, compilation_database, profiles, toolchain_lock
    ast_tools = AnTTTools(tools.antt_root, tools.antt, tools.antt_core, tools.timeout)
    shared = _can_share_source_inputs(preservation, options)
    if shared:
        # Sample the source after tool discovery so edits during discovery are visible.
        identity = source_identity()
        ir, contracts, joined = _validated_source_inputs(preservation, *paths, ast_tools)
    else:
        ir, contracts, joined = source_inputs(*paths, **options)
    if digest({"ir": ir, "contracts": contracts}) != expected["source_inputs_fingerprint"]:
        raise VerificationError("pilot source/contract/profile/model/toolchain inputs are stale")
    if not shared:
        identity = source_identity()
    for target in targets:
        matches = [(p, f) for p in ir["profiles"] if p["id"] == target.profile_id
                   for f in p["functions"] if f["id"] == target.target_id]
        contract = joined.get((target.profile_id, target.target_id))
        if len(matches) != 1 or contract is None:
            raise VerificationError("pilot target has no unique current source and contract")
        profile, function = matches[0]
        binding = provenance(ir, profile, function, contract, contracts, identity, strategy=ScalarStrategy())
        retained = find(source, target)
        if (digest(binding) != digest(retained["binding"]) or retained["source"] != function["owner"]
                or retained["annotation_status"] != contract["status"]):
            raise VerificationError("pilot target differs from current source or proof inputs")
    if not shared:
        require_current_inputs(preservation, *paths, ast_tools, **options)
    if before != implementation_identity():
        raise VerificationError("pilot implementation changed during revalidation")
    return True
