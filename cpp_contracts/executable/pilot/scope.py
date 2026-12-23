"""Fresh source/contract obligation maps, without executing proof or build tools."""

from dataclasses import asdict
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime import extension
from cpp_contracts.runs import Run, load_run
from cpp_contracts.verification.check import source_inputs, VerificationError

from .check import Target, implementation_identity


def _selection(targets):
    targets = tuple(targets)
    if not targets or any(type(t) is not Target for t in targets):
        raise VerificationError("source scope needs explicit immutable pilot targets")
    if len({(t.profile_id, t.target_id) for t in targets}) != len(targets):
        raise VerificationError("duplicate pilot target selection")
    return targets


def _map(ir, joined, target):
    profiles = [p for p in ir["profiles"] if p["id"] == target.profile_id]
    if len(profiles) != 1 or profiles[0]["status"] != "extracted":
        raise VerificationError("selected source profile was not extracted")
    profile = profiles[0]
    functions = [f for f in profile["functions"] if f["id"] == target.target_id]
    if len(functions) != 1:
        raise VerificationError("selected canonical pilot target is missing or duplicated")
    function, = functions
    definitions = [*profile["functions"], *profile.get("supporting_definitions", []),
                   *profile.get("native_supporting_definitions", [])]
    known = {f["id"]: f for f in definitions}
    if len(known) != len(definitions):
        raise VerificationError("ambiguous pilot definition identity")
    unresolved = []
    pending, observed, missing = [target.target_id], {}, []
    while pending:
        identity = pending.pop()
        if identity in observed:
            continue
        actual = known[identity]
        observed[identity] = actual
        for reference in actual["source_references"]:
            if reference["id"] in known:
                pending.append(reference["id"])
            elif reference not in missing:
                missing.append(reference)
        # An implicit lifecycle call can have a lowered target without an
        # explicit reference in the spelling of the calling expression.
        for dependency in actual["dependencies"]:
            if dependency["target"] in known:
                pending.append(dependency["target"])
            else:
                unresolved.append({"caller": identity, "dependency": dependency})
    return {**asdict(target), "function": function,
            "contract": joined[target.profile_id, target.target_id],
            "observed_definitions": list(observed.values()), "unselected_references": missing,
            "unresolved_dependencies": unresolved,
            "reference_scope": "actual source references and lowered calls; unsupported lowering can omit semantic dependencies",
            "source_contract_outcome": "unproved", "executable_outcome": "unproved"}


def _scope_report(ir, contracts, joined, targets, before):
    selected = [_map(ir, joined, target) for target in targets]
    inputs = {"ir": ir, "contracts": contracts}
    return {"schema_version": 1, "kind": "pilot-source-scope", "outcome": "unproved",
            "claim": "source/typed-contract obligation mapping only; no checked theorem",
            "implementation": before, "inputs_fingerprint": digest(inputs), "targets": selected,
            "profiles": [{"id": p["id"], "status": p["status"]} for p in ir["profiles"]],
            "selected_definitions": ir.get("selected_definitions", []),
            "executable": None, "checked_theorems": [],
            "pending_edges": ["source contract and representation obligations", "AST-model correspondence",
                              "IR/MIR correspondence", "checked dev/O3 backend and literal artifact",
                              "ABI/link/runtime/loader", "constructed entry and process observation"],
            "trusted_components": ir["trusted_components"],
            "progress": "no termination, resource sufficiency or eventual-completion claim"}


def assess_source_scope(source_root, compilation_database, profiles, toolchain_lock,
                        output_directory, *, targets, **options):
    """Retain fresh public lifetime extraction and exact typed source contracts.

    The public source APIs invoke Clang/native AST tooling. No proof checker,
    Rattle build, pilot execution or historical proof report is invoked.
    A supported extracted body is still not a checked source theorem.
    Explicit selected definitions expand supporting scope, never annotation scope.
    """
    targets = _selection(targets)
    run = Run(output_directory, source_root, "pilot-source-scope")
    before = implementation_identity()
    try:
        ir, contracts, joined = source_inputs(source_root, compilation_database, profiles,
                                              toolchain_lock, extension=extension(), **options)
        report = _scope_report(ir, contracts, joined, targets, before)
        fresh_ir, fresh_contracts, _ = source_inputs(source_root, compilation_database, profiles,
                                                    toolchain_lock, extension=extension(), **options)
        if digest({"ir": fresh_ir, "contracts": fresh_contracts}) != report["inputs_fingerprint"]:
            raise VerificationError("source scope inputs changed during mapping")
        if before != implementation_identity():
            raise VerificationError("pilot implementation changed during source mapping")
        run.add("input-ir.json", ir)
        run.add("input-contracts.json", contracts)
        run.add("scope.json", report)
        run.finish(1)
        return report
    except KeyboardInterrupt:
        run.fail("pilot source mapping interrupted", interrupted=True)
        raise
    except Exception as error:
        run.fail(str(error))
        raise


def require_current_source_scope(directory, source_root, compilation_database, profiles,
                                 toolchain_lock, *, targets, **options):
    """Reparse the requested selection and compare every retained artifact."""
    targets = _selection(targets)
    manifest, artifacts = load_run(directory)
    if (manifest["command"] != "pilot-source-scope" or manifest["state"] != "completed"
            or manifest["exit_code"] != 1 or manifest.get("source_root") != str(Path(source_root).resolve(strict=True))
            or set(artifacts) != {"input-ir.json", "input-contracts.json", "scope.json"}):
        raise VerificationError("pilot source scope is incomplete or stale")
    before = implementation_identity()
    ir, contracts, joined = source_inputs(source_root, compilation_database, profiles,
                                          toolchain_lock, extension=extension(), **options)
    expected = _scope_report(ir, contracts, joined, targets, before)
    for name, fresh in (("input-ir.json", ir), ("input-contracts.json", contracts), ("scope.json", expected)):
        if digest(artifacts[name]) != digest(fresh):
            raise VerificationError("pilot source scope differs from current inputs: " + name)
    if before != implementation_identity():
        raise VerificationError("pilot implementation changed during revalidation")
    return True
