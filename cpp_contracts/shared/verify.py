"""Shared source-level verification driver for C++ and Rust frontends.

Runs both frontends through the same Rattle/AnTT proof backend, keeps
source-to-model evidence independent from contract and Rattle MIR checks,
validates before/after input freshness, and never promotes source-level checks
to an ordinary Clang or Cargo executable guarantee.
"""

from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
from types import MappingProxyType

from .scalar import (
    SharedUnsupported,
    generate_counterexample_from_unit,
    generate_from_unit,
    shared_scalar_identity,
)
from .schema import (
    REPORT_KIND,
    SCHEMA_VERSION,
    SEMANTICS,
    canonical_digest,
    validate_shared_input,
    validate_shared_report,
)


class SharedVerificationError(ValueError):
    """Input, freshness, or proof-driver failure in shared verification."""


def _file_hash(path):
    with Path(path).open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def shared_verifier_identity():
    here = Path(__file__).parent
    files = {
        "shared/verify.py": _file_hash(here / "verify.py"),
        "shared/schema.py": _file_hash(here / "schema.py"),
        "shared/scalar.py": _file_hash(here / "scalar.py"),
        **{name: _file_hash(here.parent / name) for name in (
            "verification/check.py", "verification/backend.py", "verification/resources.py",
            "verification/generate.py", "verification/strategy.py", "verification/evidence.py",
            "incremental/runner.py", "incremental/store.py", "incremental/keys.py",
            "incremental/replay.py",
        )},
    }
    return {
        "component": "cpp_contracts.shared.verify",
        "files": files,
        "scalar": shared_scalar_identity(),
        "fingerprint": canonical_digest({"files": files, "scalar": shared_scalar_identity()}),
    }


def _provenance(bundle, profile, unit, tool_identity, verifier_id, checked_targets=None):
    data = {
        "language": bundle["language"],
        "source_revision": bundle["source_revision"],
        "source_dirty": bundle["source_dirty"],
        "target_id": unit["target_id"],
        "qualified_name": unit["qualified_name"],
        "profile_id": profile["id"],
        "profile_configuration": profile["configuration"],
        "freshness": unit["freshness"],
        "unit_fingerprint": unit["unit_fingerprint"],
        "source_receipt": unit["source_receipt"],
        "contract": unit["contract"],
        "frontend": bundle["frontend"],
        "toolchain": bundle["toolchain"],
        "tools": tool_identity,
        "verifier": verifier_id,
        "external_assumptions": unit["assumptions"],
    }
    if checked_targets is not None:
        data["checked_targets"] = [list(pair) for pair in checked_targets]
    return {**data, "fingerprint": canonical_digest(data)}


def _extract_tool_identity(tools, lock, proof_scope):
    try:
        return tools.identity(lock, proof_scope=proof_scope), None
    except Exception as error:
        return None, str(error)


def _stage_summary(unit, checks, proof_scope):
    if unit["extraction_status"] != "extracted":
        s2m_status = unit["extraction_status"]
    elif unit["closure_status"] != "extracted":
        s2m_status = unit["closure_status"]
    else:
        s2m_status = "checked"
    sc = checks.get("source_contract")
    sc_kernel = checks.get("source_contract_kernel")
    if sc is None:
        sc_status = "not-run"
    elif sc["status"] != "checked":
        sc_status = sc["status"]
    elif sc_kernel is None:
        sc_status = "unproved"
    else:
        sc_status = sc_kernel["status"]
    mir = checks.get("ir_to_rattle_mir")
    graph = checks.get("backend_action_graph")
    if mir is None:
        mir_status = "not-run"
    elif proof_scope != "full":
        mir_status = "unproved"
    elif mir["status"] != "checked":
        mir_status = mir["status"]
    elif graph is not None and graph["status"] != "checked":
        mir_status = graph["status"]
    else:
        mir_status = "checked"
    return {
        "source_to_model": {
            "status": s2m_status,
            "language": unit["language"],
            "closure_status": unit["closure_status"],
            "receipt": unit["source_receipt"],
        },
        "source_contract": {
            "status": sc_status,
            "elaboration": sc["status"] if sc else None,
            "kernels": sc_kernel["status"] if sc_kernel else None,
            "contract_fingerprint": unit["contract"]["contract_fingerprint"],
            "kernel_log_sha256": sc_kernel.get("log_sha256") if sc_kernel else None,
        },
        "ir_to_rattle_mir": {
            "status": mir_status,
            "mir_check": mir["status"] if mir else None,
            "action_graph": graph["status"] if graph else None,
            "retained_artifacts": mir.get("retained_artifacts") if mir else None,
            "selected_verdict": graph.get("selected_verdict") if graph else None,
        },
    }


def _shared_status(report, bundle, checked_target_set, proof_scope):
    if any(
        p["status"] == "tool-error" or any(fn["outcome"] == "tool-error" for fn in p["functions"])
        for p in report["profiles"]
    ):
        return "tool-error"
    all_targets = {(p["id"], u["target_id"]) for p in bundle["profiles"] for u in p["units"]}
    scope_selected = checked_target_set is None or checked_target_set == all_targets
    complete = (
        scope_selected
        and any(p["functions"] for p in report["profiles"])
        and all(
            p["status"] in {"checked", "unexamined"}
            and all(fn["outcome"] in {"proved", "conditional"} for fn in p["functions"])
            for p in report["profiles"]
        )
    )
    status = ("conditional" if report["external_assumptions"] else "proved") if complete else "incomplete"
    return status if proof_scope == "full" else "unproved"


def _local_call_proofs(unit, completed, proof_scope):
    """Use only checked leaves from this extraction and this proof run."""
    proofs = {}
    for site in unit["source_receipt"].get("expanded_calls", ()):
        target = site["target_id"]
        leaf = completed.get(target)
        if leaf is None:
            return {}
        binding = leaf["binding"]
        stages = leaf["evidence_stages"]
        source = stages["source_contract"]
        mir = stages["ir_to_rattle_mir"]
        if (binding["unit_fingerprint"] != site["unit_fingerprint"]
                or binding["contract"]["contract_fingerprint"] != site["contract_fingerprint"]
                or binding["external_assumptions"] or binding.get("callee_proofs")
                or source["status"] != "checked" or not source["kernel_log_sha256"]
                or stages["source_to_model"]["status"] != "checked"
                or (proof_scope == "full" and (
                    leaf["outcome"] != "proved" or mir["status"] != "checked"
                    or not mir["selected_verdict"] or not mir["retained_artifacts"]))):
            return {}
        proofs[target] = {
            "unit_fingerprint": binding["unit_fingerprint"],
            "contract_fingerprint": site["contract_fingerprint"],
            "binding_fingerprint": binding["fingerprint"],
            "proof_scope": proof_scope,
            "evidence_stages": stages,
        }
    return proofs


def _checked_target_pairs(targets):
    pairs = tuple((str(p), str(t)) for p, t in targets)
    if not pairs or len(set(pairs)) != len(pairs):
        raise SharedVerificationError("checked_targets must be nonempty distinct (profile_id, target_id) pairs")
    return pairs


def verify_shared_source(
    extract_fn,
    toolchain_lock,
    output_directory,
    tools,
    *,
    proof_scope="full",
    counterexamples=None,
    checked_targets=None,
    resolve_checked_targets=None,
    suite_workspace=False,
):
    """Run fresh shared scalar verification for either C++ or Rust.

    extract_fn() must freshly extract and return a validated shared-verification-input
    bundle. It is called both before and after proof execution to reject stale inputs.
    Instead of fixed checked_targets, resolve_checked_targets may return pairs
    from a read-only map of extracted profile IDs to qualified names and target IDs.
    """
    from cpp_contracts.verification.backend import backend_identity
    from cpp_contracts.verification.check import ProofTools, _fresh_dependency_cache
    if proof_scope not in {"full", "source-contracts"}:
        raise SharedVerificationError("unknown proof_scope: " + str(proof_scope))
    if type(tools) is not ProofTools or tools.timeout < 1:
        raise SharedVerificationError("verification requires a concrete ProofTools driver with positive timeout")
    if counterexamples is not None and (
        not isinstance(counterexamples, dict)
        or any(not isinstance(k, str) or not isinstance(v, list) for k, v in counterexamples.items())
    ):
        raise SharedVerificationError("counterexamples must map canonical target IDs to argument lists")
    if checked_targets is not None:
        if resolve_checked_targets is not None:
            raise SharedVerificationError("cannot combine checked_targets and resolve_checked_targets")
        checked_targets = _checked_target_pairs(checked_targets)

    directory = Path(output_directory).resolve()
    if directory.exists():
        raise SharedVerificationError("output directory must be fresh")
    if resolve_checked_targets is None:
        directory.mkdir(parents=True)

    verifier_before = shared_verifier_identity()
    bundle = validate_shared_input(extract_fn())
    if resolve_checked_targets is not None:
        profiles = MappingProxyType({
            p["id"]: MappingProxyType({u["qualified_name"]: u["target_id"] for u in p["units"]})
            for p in bundle["profiles"] if p["status"] == "extracted"
        })
        checked_targets = _checked_target_pairs(resolve_checked_targets(profiles))
        directory.mkdir(parents=True)
    checked_target_set = frozenset(checked_targets) if checked_targets is not None else None
    inputs_fingerprint = canonical_digest(bundle)
    (directory / "shared-input.json").write_text(json.dumps(bundle, indent=2) + "\n")

    lock = json.loads(Path(toolchain_lock).read_text())
    tool_identity, tool_error = _extract_tool_identity(tools, lock, proof_scope)
    backend_cfg = backend_identity(tools.backend)

    report = {
        "schema_version": SCHEMA_VERSION,
        "kind": REPORT_KIND,
        "semantics": SEMANTICS,
        "language": bundle["language"],
        "status": "tool-error" if tool_error else "incomplete",
        "proof_scope": proof_scope,
        "guarantee_level": "source-level-only",
        "guarantee_limits": [
            "source-level verification checks the extracted model against Rattle MIR and AnTT contracts",
            "no result from this report alone asserts correctness of an ordinary Clang or Cargo executable",
        ],
        "source_to_model": {
            "language": bundle["language"],
            "frontend": bundle["frontend"],
            "status": "extracted" if any(p["status"] == "extracted" for p in bundle["profiles"]) else "incomplete",
            "trusted_extraction_assumptions": list(bundle["trusted_components"]),
        },
        "trusted_components": [
            *bundle["trusted_components"],
            "shared scalar IR serialization and Scalar.antt semantics",
            "Rattle source-to-MIR frontend",
            "AnTT elaborator and both kernels",
            "installed proof binaries and build drivers",
        ],
        "external_assumptions": sorted({
            assumption
            for profile in bundle["profiles"]
            for unit in profile["units"]
            for assumption in unit["assumptions"]
        }),
        "progress": "no bounded-safety, termination or eventual-completion claims are inferred",
        "inputs_fingerprint": inputs_fingerprint,
        "verifier": verifier_before,
        "backend": backend_cfg,
        "tools": tool_identity,
        "profiles": [],
    }
    if tool_error:
        report["tool_error"] = tool_error
    if checked_targets is not None:
        report["checked_targets"] = [list(pair) for pair in checked_targets]

    target_count = len(checked_targets) if checked_targets else sum(len(p["units"]) for p in bundle["profiles"])
    share_dependencies = proof_scope == "full" and not tool_error and target_count > 1
    with _fresh_dependency_cache(directory, suite=suite_workspace) if share_dependencies else nullcontext():
        _check_profiles(report, bundle, directory, tools, checked_target_set, counterexamples)

    if not tool_error:
        current_bundle = validate_shared_input(extract_fn())
        current_tool_identity, current_tool_error = _extract_tool_identity(tools, lock, proof_scope)
        if (
            current_tool_error is not None
            or canonical_digest(current_bundle) != inputs_fingerprint
            or current_tool_identity != tool_identity
            or shared_verifier_identity() != verifier_before
        ):
            raise SharedVerificationError(
                "source, contract, dependency, profile, compiler, or proof tool changed during verification"
            )

    report["status"] = _shared_status(report, bundle, checked_target_set, proof_scope)
    validate_shared_report(report)
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def _check_profiles(report, bundle, directory, tools, checked_target_set, counterexamples):
    from cpp_contracts.verification.backend import rattle_build_file
    from cpp_contracts.verification.check import snapshot

    proof_scope = report["proof_scope"]
    tool_error = report.get("tool_error")
    for profile in bundle["profiles"]:
        p_result = {
            "id": profile["id"],
            "status": "checked" if profile["status"] == "extracted" else profile["status"],
            "reason": profile["reason"],
            "configuration": profile["configuration"],
            "functions": [],
        }
        report["profiles"].append(p_result)
        completed = {}
        ordered = sorted(profile["units"], key=lambda u: bool(u["source_receipt"].get("expanded_calls")))
        for unit in ordered:
            binding = _provenance(bundle, profile, unit, report["tools"], report["verifier"],
                                  report.get("checked_targets"))
            callee_proofs = _local_call_proofs(unit, completed, proof_scope)
            if callee_proofs:
                binding.pop("fingerprint")
                binding["callee_proofs"] = callee_proofs
                binding["fingerprint"] = canonical_digest(binding)
            item = {
                "target_id": unit["target_id"],
                "qualified_name": unit["qualified_name"],
                "language": unit["language"],
                "source": unit["source"]["begin"],
                "annotation_status": unit["contract"]["status"],
                "binding": binding,
                "outcome": "unproved",
                "checks": {},
                "evidence_stages": _stage_summary(unit, {}, proof_scope),
            }
            p_result["functions"].append(item)

            if checked_target_set is not None and (profile["id"], unit["target_id"]) not in checked_target_set:
                item["reason"] = "not selected for proof checking"
                continue
            if tool_error:
                item.update(outcome="tool-error", reason="proof tool unavailable or invalid: " + tool_error)
                continue
            if unit["contract"]["status"] != "ready":
                item["reason"] = "contract is pending"
                continue
            if unit["extraction_status"] != "extracted":
                item.update(
                    outcome="unsupported",
                    reason=unit["unsupported_reason"] or "function body extraction is " + unit["extraction_status"],
                )
                continue
            if unit["closure_status"] != "extracted":
                item.update(outcome="unsupported", reason="dependency closure is " + unit["closure_status"])
                continue

            project = directory / binding["fingerprint"]
            try:
                generate_from_unit(unit, project, tools.rattle_root, tools.antt_root, callee_proofs=callee_proofs)
                (project / "BUILD.bazel").write_text(rattle_build_file(tools.backend))
            except SharedUnsupported as error:
                item.update(outcome="unsupported", reason=str(error))
                continue

            (project / "binding.json").write_text(json.dumps(binding, indent=2) + "\n")
            check_result = tools.check(project, proof_scope=proof_scope)
            item.update(check_result)
            if item["outcome"] == "proved" and binding["external_assumptions"]:
                item["outcome"] = "conditional"

            witness = (counterexamples or {}).get(unit["target_id"])
            if (
                witness is not None
                and item["outcome"] == "unproved"
                and (proof_scope == "source-contracts" or item["checks"]["ir_to_rattle_mir"]["status"] == "checked")
            ):
                evidence_project = generate_counterexample_from_unit(unit, project, witness, tools.antt_root)
                evidence = tools.check_counterexample(evidence_project)
                if item["generated_inputs"] != snapshot(project, proof_scope=proof_scope):
                    raise SharedVerificationError("generated inputs changed during counterexample checking")
                item["counterevidence"] = {"arguments": witness, **evidence}
                if evidence["status"] == "checked":
                    item["outcome"] = "violated"

            item["evidence_stages"] = _stage_summary(unit, item["checks"], proof_scope)
            completed[unit["target_id"]] = item
            item["obligations"] = {
                "source_contract": str(project / "antt/src/Lib.antt"),
                "ir_to_rattle_mir": str(project / "src/main.rt") if (project / "src/main.rt").is_file() else None,
            }
            (project / "result.json").write_text(json.dumps(item, indent=2) + "\n")


def assess_shared_source(*arguments, **options):
    """Run fresh shared source-contract checks without MIR proof verdicts."""
    if "proof_scope" in options:
        raise SharedVerificationError("source-contract assessment has a fixed incomplete proof scope")
    return verify_shared_source(*arguments, proof_scope="source-contracts", **options)
