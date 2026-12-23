"""Join fresh source component checks without inventing an executable theorem."""

from dataclasses import asdict, dataclass
import json
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.preservation.check import (
    AnTTTools, assess, implementation_identity as preservation_identity, require_current_inputs,
)
from cpp_contracts.runs import Run, load_run
from cpp_contracts.verification import VerificationError, assess_source_contracts
from cpp_contracts.verification.check import (
    file_hash, implementation_identity as verification_identity, provenance, source_inputs,
)
from cpp_contracts.verification.strategy import ScalarStrategy, strategy_identity


@dataclass(frozen=True)
class Target:
    profile_id: str
    target_id: str
    role: str

    def __post_init__(self):
        if not self.profile_id or not self.target_id.startswith("clang:"):
            raise VerificationError("pilot selection needs a profile and canonical Clang target")
        if self.role not in {"integration-probe", "stateful-pilot"}:
            raise VerificationError("unknown pilot role")


def implementation_identity():
    package = Path(__file__).parent
    files = {p.name: file_hash(p) for p in sorted(package.glob("*.py"))}
    document = package.parents[2] / "docs/executable/pilot/README.md"
    files["documentation"] = file_hash(document) if document.is_file() else "not-packaged"
    data = {"component": "cpp_contracts.executable.pilot", "files": files,
            "verification": verification_identity(), "preservation": preservation_identity(),
            "strategy": strategy_identity(ScalarStrategy())}
    # Strategy identities contain immutable tuples in process. Persist and
    # compare the same JSON representation when revalidating retained runs.
    return {**json.loads(json.dumps(data)), "fingerprint": digest(data)}


def evidence_files(directory):
    """Identity of retained component inputs/logs, not proof authentication."""
    directory = Path(directory)
    files = {}
    for path in sorted(directory.rglob("*")):
        relative = path.relative_to(directory)
        if "proof-cache" in relative.parts:
            continue
        if path.is_symlink():
            raise VerificationError("component evidence must not redirect through symlinks")
        if path.is_file():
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


def _selection(targets):
    targets = tuple(targets)
    if not targets or any(type(t) is not Target for t in targets):
        raise VerificationError("pilot needs explicit immutable targets")
    if len({(t.profile_id, t.target_id) for t in targets}) != len(targets):
        raise VerificationError("duplicate pilot target selection")
    return targets


def _component_report(directory, source, preservation, targets, before):
    """Join both scoped reports under the caller's ordered selection."""
    if (source.get("kind") != "source-contract-assessment" or source.get("proof_scope") != "source-contracts"
            or preservation.get("kind") != "preservation-development-assessment"
            or preservation.get("implementation") != before["preservation"]):
        raise VerificationError("pilot components have different proof scopes or implementations")
    selected = []
    for target in targets:
        contract, bridge = find(source, target), find(preservation, target)
        left, right = contract["binding"], bridge["binding"]["verification"]
        if any(left[field] != right[field] for field in JOIN_FIELDS):
            raise VerificationError("pilot component source/contract/profile bindings disagree")
        selected.append({
            **asdict(target), "source": contract["source"],
            "annotation_status": contract["annotation_status"], "binding": left,
            "source_contract": contract["checks"],
            "ast_model_to_ir": bridge["relations"],
            "component_outcomes": {"source": contract["outcome"], "preservation": bridge["outcome"]},
            "executable_outcome": "unproved",
        })
    outcome = "tool-error" if any("tool-error" in item["component_outcomes"].values()
                                  for item in selected) else "unproved"
    return {
        "schema_version": 1, "kind": "pilot-component-assessment", "outcome": outcome,
        "claim": "fresh source-contract and AST-model-to-IR components only",
        "implementation": before, "targets": selected,
        "profiles": [{"id": p["id"], "status": p["status"]} for p in source["profiles"]],
        "source_report": "source-contracts/report.json",
        "preservation_report": "source-preservation/report.json",
        "source_inputs_fingerprint": source["inputs_fingerprint"],
        "evidence_files": {name: evidence_files(directory / name)
                           for name in ("source-contracts", "source-preservation")},
        "executable": None,
        "pending_edges": ["IR-to-Rattle-MIR correspondence", "checked whole-program dev/O3 build",
                          "ABI/link/runtime composition", "checked main/process observation",
                          "stateful gate representation and source-linked contract"],
        "trusted_components": source["trusted_components"],
        "trusted_bridges": preservation["trusted_bridges"],
        "external_assumptions": source["external_assumptions"],
        "progress": {"outcome": "unproved", "reason": "safety components do not imply eventual completion"},
    }


def assess_components(source_root, compilation_database, profiles, toolchain_lock,
                      output_directory, tools, *, targets, **options):
    """Run both real source APIs in fresh outputs, retaining their exact scope.

    This API does not accept historical reports or caller-provided proof status.
    Its successful component checks never establish MIR or executable assurance.
    """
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
        current_ir, current_contracts, _ = source_inputs(
            source_root, compilation_database, profiles, toolchain_lock, **options)
        if digest({"ir": current_ir, "contracts": current_contracts}) != source["inputs_fingerprint"]:
            raise VerificationError("source inputs changed between pilot component checks")
        require_current_inputs(preservation, source_root, compilation_database,
                               profiles, toolchain_lock, ast_tools, **options)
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
    targets = _selection(targets)
    manifest, artifacts = load_run(directory)
    if (manifest["command"] != "pilot-components" or manifest["state"] != "completed"
            or manifest["exit_code"] not in {1, 2} or set(artifacts) != {"pilot.json"}
            or manifest.get("source_root") != str(Path(source_root).resolve(strict=True))):
        raise VerificationError("pilot component run is incomplete or has an invalid outcome")
    before = implementation_identity()
    directory = Path(directory).resolve()
    source = json.loads((directory / "source-contracts/report.json").read_text())
    preservation = json.loads((directory / "source-preservation/report.json").read_text())
    expected = _component_report(directory, source, preservation, targets, before)
    if (digest(expected) != digest(artifacts["pilot.json"])
            or manifest["exit_code"] != (2 if expected["outcome"] == "tool-error" else 1)):
        raise VerificationError("pilot component selection, reports or retained files differ")
    ir, contracts, joined = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    if digest({"ir": ir, "contracts": contracts}) != expected["source_inputs_fingerprint"]:
        raise VerificationError("pilot source/contract/profile/model/toolchain inputs are stale")
    identity = tools.identity(json.loads(Path(toolchain_lock).read_text()), proof_scope="source-contracts")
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
    ast_tools = AnTTTools(tools.antt_root, tools.antt, tools.antt_core, tools.timeout)
    require_current_inputs(preservation, source_root, compilation_database, profiles,
                           toolchain_lock, ast_tools, **options)
    if before != implementation_identity():
        raise VerificationError("pilot implementation changed during revalidation")
    return True
