"""Require real positive and negative source results for every suite obligation.

This module selects results from a fresh invocation of the common verifier. It
never imports historical proof reports, interprets source, or runs proof tools.
"""

from collections import deque
from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification import verify

from .provenance import (
    extract_case_provenance,
    invalidated_cases as _invalidated_cases,
    is_canonical_id,
    is_nonempty_text,
    valid_obligations,
    valid_source_location,
    validate_suite_provenance as _validate_suite_provenance,
)


class SuiteError(ValueError):
    pass


CORE_SEASTAR_AREAS = (
    "gate-closure-accounting",
    "semaphore-accounting",
    "cancellation",
    "future-completion",
    "cleanup",
    "coroutine-lifetimes",
    "shard-ownership",
)

PROGRESS_OBLIGATIONS = (
    "eventual-completion",
    "cancellation-termination",
    "continuation-dispatch",
)

_NON_EXTRACTED_DEPENDENCY_STATUSES = frozenset({
    "incomplete",
    "missing",
    "assumption-required",
    "definition-unavailable",
    "unsupported",
})


@dataclass(frozen=True)
class Case:
    name: str
    target_id: str
    profile_id: str
    areas: tuple[str, ...]
    expected_outcome: str = "proved"
    external_assumptions: tuple[str, ...] = ()


@dataclass(frozen=True)
class Suite:
    name: str
    required_areas: tuple[str, ...]
    cases: tuple[Case, ...]
    progress_premises: tuple[str, ...] = ()
    require_negative_per_area: bool = False

    def validate(self):
        def strings(values):
            return type(values) is tuple and all(is_nonempty_text(value) for value in values)

        if (
            not is_nonempty_text(self.name)
            or not strings(self.required_areas)
            or type(self.cases) is not tuple
            or not strings(self.progress_premises)
            or type(self.require_negative_per_area) is not bool
        ):
            raise SuiteError("suite collections must be immutable tuples of nonempty strings")
        if not self.required_areas or not self.cases:
            raise SuiteError("a suite needs a name, required semantic areas and cases")
        if len(set(self.required_areas)) != len(self.required_areas):
            raise SuiteError("duplicate required semantic area")
        normalized_premises = [premise.strip() for premise in self.progress_premises]
        if len(set(normalized_premises)) != len(normalized_premises):
            raise SuiteError("duplicate progress premise")

        names, targets, positive_areas, negative_areas = set(), set(), set(), set()
        for case in self.cases:
            if (
                type(case) is not Case
                or not all(is_nonempty_text(value) for value in (case.name, case.target_id, case.profile_id))
                or not strings(case.areas)
                or not case.areas
                or not strings(case.external_assumptions)
            ):
                raise SuiteError("each case needs a name, canonical target, profile and semantic areas")
            if not is_canonical_id(case.target_id):
                raise SuiteError("suite case target_id must be a canonical C++ identity (clang:<64-hex>)")
            key = (case.profile_id, case.target_id)
            if case.name in names or key in targets:
                raise SuiteError("duplicate case name or canonical target/profile")
            names.add(case.name)
            targets.add(key)
            if len(set(case.areas)) != len(case.areas) or not set(case.areas) <= set(self.required_areas):
                raise SuiteError("case has duplicate or undeclared semantic areas")
            if case.expected_outcome not in {"proved", "conditional", "violated"}:
                raise SuiteError("cases require a checked positive result or checked counterevidence")
            if case.expected_outcome == "conditional" and not case.external_assumptions:
                raise SuiteError("a conditional case must name its external assumptions")
            if case.expected_outcome == "proved" and case.external_assumptions:
                raise SuiteError("a proved positive case cannot declare external assumptions")
            if len(set(case.external_assumptions)) != len(case.external_assumptions):
                raise SuiteError("duplicate external assumption")
            if case.expected_outcome == "violated":
                negative_areas.update(case.areas)
            else:
                positive_areas.update(case.areas)
        if positive_areas != set(self.required_areas):
            raise SuiteError("every required area needs a positive source proof case")
        if not negative_areas:
            raise SuiteError("a proof suite needs a negative source fixture with checked counterevidence")
        if self.require_negative_per_area and negative_areas != set(self.required_areas):
            missing = sorted(set(self.required_areas) - negative_areas)
            raise SuiteError("every required area needs a negative source fixture: " + ", ".join(missing))


def validate_core_seastar_suite(suite):
    """Validate that a suite covers all seven core Seastar areas with positive and negative fixtures."""
    if type(suite) is not Suite:
        raise SuiteError("a concrete Suite is required")
    suite.validate()
    declared = set(suite.required_areas)
    missing_areas = [area for area in CORE_SEASTAR_AREAS if area not in declared]
    if missing_areas:
        raise SuiteError("core Seastar suite is missing required semantic areas: " + ", ".join(missing_areas))
    positive_areas = set()
    negative_areas = set()
    for case in suite.cases:
        if case.expected_outcome == "violated":
            negative_areas.update(case.areas)
        else:
            positive_areas.update(case.areas)
    missing_pos = [area for area in CORE_SEASTAR_AREAS if area not in positive_areas]
    if missing_pos:
        raise SuiteError("core Seastar suite is missing positive cases for: " + ", ".join(missing_pos))
    missing_neg = [area for area in CORE_SEASTAR_AREAS if area not in negative_areas]
    if missing_neg:
        raise SuiteError("core Seastar suite is missing negative regression fixtures for: " + ", ".join(missing_neg))
    return True


def validate_suite_provenance(report):
    return _validate_suite_provenance(report, error_cls=SuiteError)


def invalidated_cases(previous_report, current_report):
    return _invalidated_cases(previous_report, current_report, error_cls=SuiteError)


def _transitive_dependency_audit(ir_profile, function_id):
    """Audit direct and transitive dependencies for completeness, support, and absence of axioms."""
    by_id = {}
    for collection_name in ("functions", "supporting_definitions", "native_supporting_definitions"):
        for item in ir_profile.get(collection_name, []):
            if isinstance(item, dict) and isinstance(item.get("id"), str):
                by_id[item["id"]] = item
    root = by_id.get(function_id)
    if root is None:
        return {
            "complete": False,
            "axioms_present": False,
            "incomplete": [function_id],
            "unsupported": [],
            "axiom_targets": [],
        }

    incomplete = set()
    unsupported = set()
    axiom_targets = set()
    visited = {function_id}
    queue = deque([function_id])

    if root.get("extraction_status", "extracted") == "unsupported" or root.get("closure_status") == "unsupported":
        unsupported.add(function_id)
    elif root.get("extraction_status", "extracted") != "extracted" or root.get("closure_status") != "extracted":
        incomplete.add(function_id)

    while queue:
        current_id = queue.popleft()
        current = by_id.get(current_id)
        if current is None:
            continue
        dependencies = current.get("dependencies", [])
        if not isinstance(dependencies, list):
            incomplete.add(current_id)
            continue
        for dep in dependencies:
            if not isinstance(dep, dict):
                incomplete.add(current_id)
                continue
            target_id = dep.get("target")
            label = target_id if is_nonempty_text(target_id) else f"<unnamed-dependency-of:{current_id}>"
            if dep.get("used_as_axiom") is True:
                axiom_targets.add(label)
            dep_status = dep.get("status")
            target = by_id.get(target_id) if isinstance(target_id, str) else None
            if (
                dep_status == "unsupported"
                or (
                    target is not None
                    and (
                        target.get("extraction_status", "extracted") == "unsupported"
                        or target.get("closure_status") == "unsupported"
                    )
                )
            ):
                unsupported.add(label)
            elif (
                (dep_status is not None and dep_status != "extracted")
                or (isinstance(target_id, str) and target is None)
                or (
                    target is not None
                    and (
                        target.get("extraction_status", "extracted") != "extracted"
                        or target.get("closure_status") != "extracted"
                    )
                )
            ):
                incomplete.add(label)
            if target is not None and target_id not in visited:
                visited.add(target_id)
                queue.append(target_id)

    complete = not axiom_targets and not incomplete and not unsupported
    return {
        "complete": complete,
        "axioms_present": bool(axiom_targets),
        "incomplete": sorted(incomplete),
        "unsupported": sorted(unsupported),
        "axiom_targets": sorted(axiom_targets),
    }


def _validate_differential_traces(differential_traces):
    """Validate optional supplemental differential traces; they never certify proofs."""
    if differential_traces is None:
        return {
            "status": "not-provided",
            "certifies_correspondence": False,
            "proof_status": "unproved",
            "supplement_count": 0,
            "observation_count": 0,
            "mismatch_count": 0,
            "discrepancies": [],
            "supplements": [],
        }
    if not isinstance(differential_traces, (list, tuple)) or not differential_traces:
        raise SuiteError("differential_traces must be a nonempty list or tuple of trace supplements")

    supplements = []
    discrepancies = []
    total_observations = 0
    total_mismatches = 0
    for artifact in differential_traces:
        if not isinstance(artifact, dict):
            raise SuiteError("each differential trace supplement must be a dict")
        if artifact.get("certifies_correspondence") is not False or artifact.get("proof_status") != "unproved":
            raise SuiteError("differential trace supplements must remain non-certifying and unproved")
        if artifact.get("kind") == "async-compiled-trace-supplement":
            from cpp_contracts.asynchronous.traces import validate_trace_supplement

            try:
                validate_trace_supplement(artifact)
            except ValueError as error:
                raise SuiteError(f"invalid differential trace supplement: {error}") from error
        else:
            if not is_nonempty_text(artifact.get("kind")) or not is_nonempty_text(artifact.get("source_revision")):
                raise SuiteError("differential trace supplement requires kind and source_revision")
            observations = artifact.get("observations")
            if not isinstance(observations, list) or not observations:
                raise SuiteError("differential trace supplement requires nonempty observations")
            expected_fp = digest({k: v for k, v in artifact.items() if k != "fingerprint"})
            if artifact.get("fingerprint") != expected_fp:
                raise SuiteError("differential trace supplement fingerprint mismatch")
            if not isinstance(artifact.get("discrepancies"), list):
                raise SuiteError("differential trace supplement requires a discrepancies list")
            expected_mismatches = [row for row in observations if isinstance(row, dict) and not row.get("matches")]
            if len(expected_mismatches) != len(artifact["discrepancies"]):
                raise SuiteError("differential trace supplement discrepancy count mismatch")

        obs_count = len(artifact["observations"])
        mismatch_count = len(artifact["discrepancies"])
        total_observations += obs_count
        total_mismatches += mismatch_count
        discrepancies.extend(artifact["discrepancies"])
        supplements.append({
            "kind": artifact["kind"],
            "source_revision": artifact["source_revision"],
            "fingerprint": artifact["fingerprint"],
            "observation_count": obs_count,
            "mismatch_count": mismatch_count,
            "all_matched": mismatch_count == 0,
            "certifies_correspondence": False,
            "proof_status": "unproved",
        })

    return {
        "status": "matched" if total_mismatches == 0 else "discrepancies-detected",
        "certifies_correspondence": False,
        "proof_status": "unproved",
        "supplement_count": len(supplements),
        "observation_count": total_observations,
        "mismatch_count": total_mismatches,
        "discrepancies": discrepancies,
        "supplements": supplements,
    }


def _check_positive(checks, witness):
    if not isinstance(checks, dict) or not checks:
        return False, "positive fixture is missing checker receipts"
    if any(not isinstance(check, dict) or check.get("status") == "tool-error" for check in checks.values()):
        return False, "checker reported a tool error"
    if checks.get("ir_to_rattle_mir", {}).get("status") != "checked":
        return False, "positive fixture requires checked IR-to-Rattle MIR correspondence"
    if checks.get("backend_action_graph", {}).get("status") != "checked":
        return False, "positive fixture requires a checked backend verdict action graph"
    if checks.get("source_contract", {}).get("status") != "checked":
        return False, "positive fixture requires checked source contract elaboration"
    if checks.get("source_contract_kernel", {}).get("status") != "checked":
        return False, "positive fixture requires checked source contract kernel verification"
    if not all(check.get("status") == "checked" for check in checks.values()):
        return False, "positive fixture requires all reported source, kernel and MIR checks to succeed"
    if isinstance(witness, dict) and witness.get("status") == "checked":
        return False, "positive fixture cannot simultaneously report checked counterevidence"
    return True, None


def _check_negative(checks, witness):
    if not isinstance(checks, dict) or not checks:
        return False, "negative fixture is missing checker receipts"
    if any(not isinstance(check, dict) or check.get("status") == "tool-error" for check in checks.values()):
        return False, "checker tool error cannot satisfy a negative fixture"
    if checks.get("ir_to_rattle_mir", {}).get("status") != "checked":
        return False, "negative fixture requires checked IR-to-Rattle MIR correspondence"
    if checks.get("backend_action_graph", {}).get("status") != "checked":
        return False, "negative fixture requires a checked backend verdict action graph"
    source_kernel_statuses = [
        value.get("status")
        for key, value in checks.items()
        if key in {"source_contract", "source_contract_kernel"} or key.startswith("kernel:")
    ]
    if not source_kernel_statuses or "unproved" not in source_kernel_statuses:
        if source_kernel_statuses and all(status == "checked" for status in source_kernel_statuses):
            return False, "negative fixture has contradictory proved source contract and kernel checks"
        return False, "negative fixture requires source contract or kernel refusal before counterevidence"
    if not isinstance(witness, dict) or witness.get("status") != "checked":
        return False, "negative fixture requires checked concrete counterevidence"
    if not isinstance(witness.get("arguments"), list):
        return False, "negative fixture counterevidence requires explicit concrete arguments"
    witness_checks = witness.get("checks")
    if (
        not isinstance(witness_checks, dict)
        or witness_checks.get("elaboration", {}).get("status") != "checked"
        or witness_checks.get("kernels", {}).get("status") != "checked"
    ):
        return False, "negative fixture counterevidence requires checked AnTT elaboration and both-kernel receipts"
    return True, None


def _select(suite, verification, ir, *, contracts=None, differential_traces=None):
    """Selection policy only; callers must first perform fresh verification."""
    if type(suite) is not Suite:
        raise SuiteError("a concrete Suite is required")
    suite.validate()
    trace_summary = _validate_differential_traces(differential_traces)

    if contracts is not None:
        expected_inputs = digest({"ir": ir, "contracts": contracts})
        if verification.get("inputs_fingerprint") != expected_inputs:
            raise SuiteError("verification inputs_fingerprint does not match retained IR and contracts")

    verification_profiles = {}
    targets = {}
    for profile in verification["profiles"]:
        profile_id = profile["id"]
        if profile_id in verification_profiles:
            raise SuiteError("verification returned duplicate profile: " + profile_id)
        verification_profiles[profile_id] = profile
        for function in profile["functions"]:
            key = (profile_id, function["target_id"])
            if key in targets:
                raise SuiteError("verification returned duplicate canonical target/profile")
            targets[key] = function

    ir_profiles = {}
    definitions = {}
    for profile in ir["profiles"]:
        profile_id = profile["id"]
        if profile_id in ir_profiles:
            raise SuiteError("IR returned duplicate profile: " + profile_id)
        ir_profiles[profile_id] = profile
        for function in profile["functions"]:
            key = (profile_id, function["id"])
            if key in definitions:
                raise SuiteError("IR returned duplicate canonical target/profile")
            definitions[key] = function

    contract_entries = {}
    if contracts is not None:
        for entry in contracts.get("contracts", []):
            key = (entry["profile_id"], entry["target_id"])
            if key in contract_entries:
                raise SuiteError("contracts returned duplicate canonical target/profile")
            contract_entries[key] = entry

    full = verification.get("kind") == "checked-verification" and verification.get("proof_scope") == "full"

    cases = []
    for case in suite.cases:
        key = (case.profile_id, case.target_id)
        v_profile = verification_profiles.get(case.profile_id)
        i_profile = ir_profiles.get(case.profile_id)
        function, definition = targets.get(key), definitions.get(key)
        result = {"case": asdict(case), "status": "incomplete"}
        cases.append(result)

        if v_profile is None or i_profile is None or function is None or definition is None:
            result["reason"] = "canonical target/profile was not freshly examined"
            continue

        dep_audit = _transitive_dependency_audit(i_profile, case.target_id)
        result.update(
            verification=function,
            source_location=function.get("source"),
            dependencies=definition.get("dependencies", []),
            dependency_audit=dep_audit,
            closure_status=definition.get("closure_status"),
            source_obligations=definition.get("obligations", []),
        )

        if not full:
            result["reason"] = "suite acceptance requires full checked verification (assessments cannot pass)"
            continue
        if v_profile.get("status") != "checked" or i_profile.get("status") != "extracted":
            result["reason"] = "case profile was not freshly extracted and checked"
            continue
        if function.get("annotation_status") != "ready":
            result["reason"] = "case annotation status is not ready"
            continue
        if not valid_source_location(function.get("source")):
            result["reason"] = "case lacks a valid canonical source location"
            continue
        if not valid_obligations(definition.get("obligations")):
            result["reason"] = "case lacks valid source obligation locations"
            continue

        contract_entry = contract_entries.get(key) if contracts is not None else None
        if contracts is not None and contract_entry is None:
            result["reason"] = "case lacks a matching input contract entry"
            continue

        prov, prov_error = extract_case_provenance(
            case, function.get("binding"), definition, verification, ir, contract_entry=contract_entry
        )
        if prov is not None:
            result["provenance"] = prov
        if prov_error is not None:
            result["reason"] = prov_error
            continue

        if definition.get("extraction_status", "extracted") != "extracted" or definition.get("closure_status") != "extracted":
            result["reason"] = "IR body or dependency closure is incomplete or unsupported"
            continue
        if dep_audit["axioms_present"]:
            result["reason"] = "internal or transitive dependency cannot be discharged as an axiom"
            continue
        if not dep_audit["complete"]:
            result["reason"] = "transitive dependency closure contains incomplete or unsupported dependencies"
            continue
        if sorted(prov["external_assumptions"]) != sorted(case.external_assumptions):
            result["reason"] = "actual external assumptions differ from the declared case boundary"
            continue
        if function.get("outcome") != case.expected_outcome:
            result["reason"] = (
                f"recorded outcome {function.get('outcome')!r} does not match expected {case.expected_outcome!r}"
            )
            continue

        checks = function.get("checks")
        witness = function.get("counterevidence")
        if case.expected_outcome == "violated":
            accepted, failure = _check_negative(checks, witness)
        else:
            accepted, failure = _check_positive(checks, witness)

        if accepted:
            result.update(status="passed", reason="fresh checked result matches the declared case")
        else:
            result["reason"] = failure

    area_coverage = {}
    for area in suite.required_areas:
        pos = [c for c in cases if area in c["case"]["areas"] and c["case"]["expected_outcome"] != "violated"]
        neg = [c for c in cases if area in c["case"]["areas"] and c["case"]["expected_outcome"] == "violated"]
        pos_passed = sum(1 for c in pos if c["status"] == "passed")
        neg_passed = sum(1 for c in neg if c["status"] == "passed")
        area_ok = bool(pos) and pos_passed == len(pos) and neg_passed == len(neg) and (
            not suite.require_negative_per_area or bool(neg)
        )
        area_coverage[area] = {
            "positive_passed": pos_passed,
            "positive_total": len(pos),
            "negative_passed": neg_passed,
            "negative_total": len(neg),
            "status": "passed" if area_ok else "incomplete",
        }

    covered_core_areas = []
    missing_core_positive = []
    missing_core_negative = []
    for area in CORE_SEASTAR_AREAS:
        pos_ok = any(
            c["status"] == "passed" and area in c["case"]["areas"] and c["case"]["expected_outcome"] != "violated"
            for c in cases
        )
        neg_ok = any(
            c["status"] == "passed" and area in c["case"]["areas"] and c["case"]["expected_outcome"] == "violated"
            for c in cases
        )
        if not pos_ok:
            missing_core_positive.append(area)
        if not neg_ok:
            missing_core_negative.append(area)
        if pos_ok and neg_ok:
            covered_core_areas.append(area)

    backlog = []
    incomplete_dependencies = []
    total_functions = 0
    ready_count = 0
    pending_count = 0
    unsupported_count = 0
    extracted_closures = 0
    incomplete_closures = 0
    unsupported_closures = 0
    axiom_dependency_count = 0
    all_proved_or_conditional = True

    for profile in verification["profiles"]:
        profile_id = profile["id"]
        i_profile = ir_profiles.get(profile_id, {"functions": []})
        for function in profile["functions"]:
            total_functions += 1
            annotation_status = function.get("annotation_status")
            outcome = function.get("outcome")
            if annotation_status == "ready":
                ready_count += 1
            else:
                pending_count += 1
                backlog.append({
                    "profile_id": profile_id,
                    "target_id": function["target_id"],
                    "source": function.get("source"),
                    "annotation_status": annotation_status,
                    "outcome": outcome,
                    "reason": function.get("reason"),
                })
            if outcome == "unsupported":
                unsupported_count += 1
            if outcome not in {"proved", "conditional"}:
                all_proved_or_conditional = False

            definition = definitions.get((profile_id, function["target_id"]))
            if definition is None:
                incomplete_closures += 1
                incomplete_dependencies.append({
                    "profile_id": profile_id,
                    "target_id": function["target_id"],
                    "source": function.get("source"),
                    "closure_status": "missing",
                    "extraction_status": "missing",
                    "outcome": outcome,
                    "incomplete_dependencies": [function["target_id"]],
                    "unsupported_dependencies": [],
                    "axiom_targets": [],
                })
                continue

            dep_audit = _transitive_dependency_audit(i_profile, function["target_id"])
            closure_status = definition.get("closure_status")
            extraction_status = definition.get("extraction_status", "extracted")
            axiom_dependency_count += len(dep_audit["axiom_targets"])
            if closure_status == "extracted" and dep_audit["complete"]:
                extracted_closures += 1
            elif closure_status == "unsupported" or extraction_status == "unsupported" or dep_audit["unsupported"]:
                unsupported_closures += 1
            else:
                incomplete_closures += 1

            if (
                not dep_audit["complete"]
                or closure_status != "extracted"
                or extraction_status != "extracted"
                or outcome in {"unsupported", "tool-error"}
            ):
                incomplete_dependencies.append({
                    "profile_id": profile_id,
                    "target_id": function["target_id"],
                    "source": function.get("source"),
                    "closure_status": closure_status,
                    "extraction_status": extraction_status,
                    "outcome": outcome,
                    "incomplete_dependencies": dep_audit["incomplete"],
                    "unsupported_dependencies": dep_audit["unsupported"],
                    "axiom_targets": dep_audit["axiom_targets"],
                })

    unexamined_profiles = [p["id"] for p in verification["profiles"] if p.get("status") != "checked"]
    whole_library_complete = (
        full
        and total_functions > 0
        and pending_count == 0
        and unsupported_count == 0
        and not incomplete_dependencies
        and not unexamined_profiles
        and all_proved_or_conditional
    )

    suite_passed = bool(cases) and all(case["status"] == "passed" for case in cases)
    core_seastar_coverage = {
        "required_areas": list(CORE_SEASTAR_AREAS),
        "covered_areas": covered_core_areas,
        "missing_positive_areas": missing_core_positive,
        "missing_negative_areas": missing_core_negative,
        "complete": suite_passed and not missing_core_positive and not missing_core_negative,
    }

    return {
        "schema_version": 1,
        "kind": "source-proof-suite",
        "suite": asdict(suite),
        "status": "passed" if suite_passed else "incomplete",
        "inputs_fingerprint": verification.get("inputs_fingerprint"),
        "cases": cases,
        "area_coverage": area_coverage,
        "core_seastar_coverage": core_seastar_coverage,
        "annotation_backlog": backlog,
        "backlog_summary": {
            "total_functions": total_functions,
            "ready_count": ready_count,
            "pending_count": pending_count,
            "unsupported_count": unsupported_count,
            "unexamined_profiles": unexamined_profiles,
            "whole_library_status": "complete" if whole_library_complete else "incomplete",
        },
        "incomplete_dependencies": incomplete_dependencies,
        "dependency_summary": {
            "total_functions": total_functions,
            "extracted_closures": extracted_closures,
            "incomplete_closures": incomplete_closures,
            "unsupported_closures": unsupported_closures,
            "axiom_dependency_count": axiom_dependency_count,
        },
        "profiles": [
            {"id": p["id"], "status": p["status"], "reason": p.get("reason")}
            for p in verification["profiles"]
        ],
        "trusted_components": verification["trusted_components"],
        "external_assumptions": verification["external_assumptions"],
        "progress": {
            "status": "unproved",
            "discharged_by_safety_suite": False,
            "obligations": list(PROGRESS_OBLIGATIONS),
            "premises": list(suite.progress_premises),
            "reason": "safety suite results do not establish eventual completion, cancellation termination, or continuation dispatch",
        },
        "differential_traces": trace_summary,
    }


def run_suite(
    suite,
    source_root,
    compilation_database,
    profiles,
    toolchain_lock,
    output_directory,
    tools,
    *,
    differential_traces=None,
    **options,
):
    """Run the shared full verifier once, retain its complete report, select cases.

    Strategies are concrete installed objects passed to the common verifier;
    suite inputs cannot load code or replace the checker. No assessment mode or
    supplied proof report can satisfy this API.
    """
    if type(suite) is not Suite:
        raise SuiteError("a concrete Suite is required")
    suite.validate()
    _validate_differential_traces(differential_traces)
    if "proof_scope" in options:
        raise SuiteError("suite acceptance always requires full verification")
    root = Path(source_root).resolve(strict=True)
    output = Path(output_directory).resolve()
    if not output.is_relative_to(root / "build") or output == root / "build":
        raise SuiteError("suite output must be inside the original source build directory")
    if output.exists():
        raise SuiteError("suite output must be fresh")
    output.mkdir(parents=True)
    implementation = {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(Path(__file__).parent.glob("*.py"))
    }
    plan = asdict(suite)
    (output / "suite.json").write_text(json.dumps(plan, indent=2) + "\n")
    verification = verify(
        source_root,
        compilation_database,
        profiles,
        toolchain_lock,
        output / "verification",
        tools,
        **options,
    )
    if (
        implementation
        != {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(Path(__file__).parent.glob("*.py"))
        }
        or digest(plan) != digest(asdict(suite))
    ):
        raise SuiteError("suite implementation or plan changed during verification")
    ir_path = output / "verification/input-ir.json"
    contracts_path = output / "verification/input-contracts.json"
    ir = json.loads(ir_path.read_text())
    contracts = json.loads(contracts_path.read_text())
    report = _select(suite, verification, ir, contracts=contracts, differential_traces=differential_traces)
    report["suite_fingerprint"] = digest(plan)
    report["suite_implementation"] = implementation
    report["verification_artifacts"] = {
        path.relative_to(output).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in (ir_path, contracts_path, output / "verification/report.json")
    }
    validate_suite_provenance(report)
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
