"""Fresh source/contract obligation maps, without executing proof or build tools."""

from dataclasses import asdict
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime import extension
from cpp_contracts.runs import Run, load_run
from cpp_contracts.verification.check import source_inputs, VerificationError

from .check import (
    Target, _selection, conditional_boundaries, implementation_identity,
    progress_status, unsupported_boundaries,
)


def _definition_unsupported(item):
    closure_status = item.get("closure_status")
    extraction_status = item.get("extraction_status")
    reasons = item.get("unsupported_reasons") or ()
    return (
        (closure_status is not None and closure_status != "extracted")
        or (extraction_status is not None and extraction_status != "extracted")
        or bool(reasons)
    )


def _obligation_locations(function, contract, unsupported_definitions):
    locations = []
    owner = function.get("owner")
    if isinstance(owner, dict) and owner:
        locations.append({"kind": "source-target", "source": owner})
    if isinstance(contract, dict) and isinstance(contract.get("location"), dict):
        locations.append({"kind": "typed-contract", "source": contract["location"]})
    for item in unsupported_definitions:
        locations.append({
            "kind": "unsupported-definition",
            "definition_id": item["id"],
            "closure_status": item["closure_status"],
            "extraction_status": item["extraction_status"],
            "reasons": item["reasons"],
            "source": item["source"],
        })
    return locations


def _map(ir, joined, target):
    target, = _selection((target,))
    profiles = [p for p in ir["profiles"] if p["id"] == target.profile_id]
    if len(profiles) != 1 or profiles[0]["status"] != "extracted":
        raise VerificationError("selected source profile was not extracted")
    profile = profiles[0]
    functions = [f for f in profile["functions"] if f["id"] == target.target_id]
    if len(functions) != 1:
        raise VerificationError("selected canonical pilot target is missing or duplicated")
    function, = functions
    contract = joined.get((target.profile_id, target.target_id))
    if contract is None:
        raise VerificationError("selected canonical pilot target has no joined typed contract")
    definitions = [*profile["functions"], *profile.get("supporting_definitions", []),
                   *profile.get("native_supporting_definitions", [])]
    known = {f["id"]: f for f in definitions}
    if len(known) != len(definitions):
        raise VerificationError("ambiguous pilot definition identity")
    unresolved, assumed = [], []
    pending, observed, missing = [target.target_id], {}, []
    while pending:
        identity = pending.pop()
        if identity in observed:
            continue
        actual = known[identity]
        observed[identity] = actual
        for reference in actual["source_references"]:
            if not isinstance(reference, dict) or not isinstance(reference.get("id"), str) or not reference["id"]:
                raise VerificationError("malformed source reference in pilot definition map")
            if reference["id"] in known:
                pending.append(reference["id"])
            elif reference not in missing:
                missing.append(reference)
        # An implicit lifecycle call can have a lowered target without an
        # explicit reference in the spelling of the calling expression.
        for dependency in actual["dependencies"]:
            if not isinstance(dependency, dict) or not isinstance(dependency.get("target"), str) or not dependency["target"]:
                raise VerificationError("malformed lowered dependency in pilot definition map")
            if dependency.get("used_as_axiom") is True:
                assumed.append({"caller": identity, "dependency": dependency})
            if dependency["target"] in known:
                pending.append(dependency["target"])
            else:
                unresolved.append({"caller": identity, "dependency": dependency})
    unsupported_definitions = [
        {
            "id": item["id"],
            "closure_status": item.get("closure_status"),
            "extraction_status": item.get("extraction_status"),
            "reasons": list(item.get("unsupported_reasons") or ()),
            "source": item.get("owner"),
        }
        for item in observed.values()
        if _definition_unsupported(item)
    ]
    closure_complete = (
        function.get("closure_status") == "extracted"
        and not missing
        and not unresolved
        and not assumed
        and not unsupported_definitions
    )
    return {
        **asdict(target),
        "function": function,
        "contract": contract,
        "observed_definitions": list(observed.values()),
        "unselected_references": missing,
        "unresolved_dependencies": unresolved,
        "assumed_dependencies": assumed,
        "unsupported_definitions": unsupported_definitions,
        "closure_complete": closure_complete,
        "obligation_locations": _obligation_locations(function, contract, unsupported_definitions),
        "reference_scope": "actual source references and lowered calls; unsupported lowering can omit semantic dependencies",
        "source_contract_outcome": "unproved",
        "executable_outcome": "unproved",
    }


def _scope_report(ir, contracts, joined, targets, before):
    selected = [_map(ir, joined, target) for target in targets]
    inputs = {"ir": ir, "contracts": contracts}
    unexamined_profiles = [p["id"] for p in ir["profiles"] if p["status"] == "unexamined"]
    limitations = [
        "source/typed-contract obligation mapping runs no proof checker, Rattle build, or pilot executable",
        "an empty lowered dependency list does not establish closure when source lowering stopped",
        "no claim concerns a normal Clang-built Seastar executable",
    ]
    if unexamined_profiles:
        limitations.append("unexamined declared profiles remain open: " + ", ".join(unexamined_profiles))
    if ir.get("source_dirty") is True:
        limitations.append("dirty source tree recorded in source scope")
    if any(not item["closure_complete"] for item in selected):
        limitations.append("selected source target closure is incomplete or unsupported")
    return {
        "schema_version": 1, "kind": "pilot-source-scope", "outcome": "unproved",
        "claim": "source/typed-contract obligation mapping only; no checked theorem",
        "implementation": before, "inputs_fingerprint": digest(inputs),
        "source_revision": ir.get("source_revision"),
        "source_dirty": ir.get("source_dirty"),
        "targets": selected,
        "profiles": [{"id": p["id"], "status": p["status"]} for p in ir["profiles"]],
        "unexamined_profiles": unexamined_profiles,
        "selected_definitions": ir.get("selected_definitions", []),
        "executable": None, "checked_theorems": [],
        "pending_edges": ["source contract and representation obligations", "AST-model correspondence",
                          "IR/MIR correspondence", "checked dev/O3 backend and literal artifact",
                          "ABI/link/runtime/loader", "constructed entry and process observation"],
        "unsupported_boundaries": unsupported_boundaries(),
        "conditional_boundaries": conditional_boundaries(),
        "limitations": limitations,
        "trusted_components": ir["trusted_components"],
        "progress": progress_status(),
    }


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
