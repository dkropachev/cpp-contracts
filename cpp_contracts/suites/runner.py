"""Require real positive and negative source results for every suite obligation.

This module selects results from a fresh invocation of the common verifier. It
never imports historical proof reports, interprets source, or runs proof tools.
"""

from collections import deque
from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path

from cpp_contracts.asynchronous.progress import PREMISE_CATEGORIES, SchedulingPremise
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.verification import verify

from .provenance import (
    assert_build_directory_path,
    assert_no_stale_reuse as _assert_no_stale_reuse,
    extract_case_provenance,
    invalidated_cases as _invalidated_cases,
    is_canonical_id,
    is_hex64,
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

SAFETY_OUTCOMES = (
    "proved",
    "conditional",
    "violated",
    "unproved",
    "unsupported",
    "tool-error",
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
    expected_failed_obligation: str | None = None


@dataclass(frozen=True)
class Suite:
    name: str
    required_areas: tuple[str, ...]
    cases: tuple[Case, ...]
    progress_premises: tuple[str, ...] = ()
    require_negative_per_area: bool = False
    scheduling_premises: tuple[SchedulingPremise, ...] = ()

    def validate(self, *, language="cpp"):
        def strings(values):
            return type(values) is tuple and all(is_nonempty_text(value) for value in values)

        if (
            not is_nonempty_text(self.name)
            or not strings(self.required_areas)
            or type(self.cases) is not tuple
            or not strings(self.progress_premises)
            or type(self.require_negative_per_area) is not bool
            or type(self.scheduling_premises) is not tuple
            or any(type(item) is not SchedulingPremise for item in self.scheduling_premises)
        ):
            raise SuiteError("suite collections must be immutable tuples of valid entries")
        if not self.required_areas or not self.cases:
            raise SuiteError("a suite needs a name, required semantic areas and cases")
        if len(set(self.required_areas)) != len(self.required_areas):
            raise SuiteError("duplicate required semantic area")
        normalized_premises = [premise.strip() for premise in self.progress_premises]
        if len(set(normalized_premises)) != len(normalized_premises):
            raise SuiteError("duplicate progress premise")
        seen_scheduling = set()
        for premise in self.scheduling_premises:
            key = (premise.category, premise.statement.strip(), premise.scope.strip())
            if key in seen_scheduling:
                raise SuiteError("duplicate scheduling premise")
            seen_scheduling.add(key)

        all_progress_statements = set(normalized_premises) | {
            item.statement.strip() for item in self.scheduling_premises
        }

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
            if case.expected_failed_obligation is not None and not is_nonempty_text(case.expected_failed_obligation):
                raise SuiteError("expected_failed_obligation must be None or a nonempty string")
            if language == "rust":
                if not case.target_id.startswith("rustc:") or not is_hex64(case.target_id[6:]):
                    raise SuiteError("suite case target_id must be a canonical Rust identity (rustc:<64-hex>)")
            elif language != "cpp" or not is_canonical_id(case.target_id):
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
            if case.expected_failed_obligation is not None and case.expected_outcome != "violated":
                raise SuiteError("only negative (violated) cases can declare expected_failed_obligation")
            if len(set(case.external_assumptions)) != len(case.external_assumptions):
                raise SuiteError("duplicate external assumption")
            leaked = all_progress_statements & {item.strip() for item in case.external_assumptions}
            if leaked:
                raise SuiteError(
                    "progress premises cannot leak into case safety external_assumptions: "
                    + ", ".join(sorted(leaked))
                )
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


def assert_no_stale_reuse(previous_report, current_report, *, case_name=None):
    return _assert_no_stale_reuse(
        previous_report, current_report, case_name=case_name, error_cls=SuiteError
    )


def _dependency_index(ir_profile):
    """Include support bodies for traversal while keeping case eligibility functions-only."""
    by_id = {}
    for collection_name in ("functions", "supporting_definitions", "native_supporting_definitions"):
        for item in ir_profile.get(collection_name, []):
            if isinstance(item, dict) and isinstance(item.get("id"), str):
                by_id[item["id"]] = item
    return by_id


def _transitive_dependency_audit(by_id, function_id):
    """Audit direct and transitive dependencies for completeness, support, and absence of axioms."""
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


def _validate_differential_traces(differential_traces, *, cases_by_key=None):
    """Validate optional supplemental differential traces; they never certify proofs."""
    if differential_traces is None:
        return {
            "status": "not-provided",
            "certifies_correspondence": False,
            "proof_status": "unproved",
            "supplement_count": 0,
            "observation_count": 0,
            "positive_observation_count": 0,
            "negative_observation_count": 0,
            "mismatch_count": 0,
            "sanitizer_clean_count": 0,
            "sanitizer_failure_count": 0,
            "observed_cases": [],
            "observed_areas": [],
            "discrepancies": [],
            "supplements": [],
        }
    if not isinstance(differential_traces, (list, tuple)) or not differential_traces:
        raise SuiteError("differential_traces must be a nonempty list or tuple of trace supplements")

    supplements = []
    discrepancies = []
    total_observations = 0
    positive_observations = 0
    negative_observations = 0
    total_mismatches = 0
    sanitizer_clean_count = 0
    sanitizer_failure_count = 0
    observed_cases = set()
    observed_areas = set()
    case_map = cases_by_key or {}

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

        for row in artifact["observations"]:
            if not isinstance(row, dict):
                continue
            if row.get("sanitizer_clean") is True:
                sanitizer_clean_count += 1
            elif row.get("sanitizer_clean") is False:
                sanitizer_failure_count += 1
            key = (row.get("profile_id"), row.get("function_id"))
            case = case_map.get(key)
            if case is not None:
                observed_cases.add(case.name)
                observed_areas.update(case.areas)
                if case.expected_outcome == "violated":
                    negative_observations += 1
                else:
                    positive_observations += 1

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

    if sanitizer_failure_count > 0:
        status = "sanitizer-failure"
    elif total_mismatches > 0:
        status = "discrepancies-detected"
    else:
        status = "matched"

    return {
        "status": status,
        "certifies_correspondence": False,
        "proof_status": "unproved",
        "supplement_count": len(supplements),
        "observation_count": total_observations,
        "positive_observation_count": positive_observations,
        "negative_observation_count": negative_observations,
        "mismatch_count": total_mismatches,
        "sanitizer_clean_count": sanitizer_clean_count,
        "sanitizer_failure_count": sanitizer_failure_count,
        "observed_cases": sorted(observed_cases),
        "observed_areas": sorted(observed_areas),
        "discrepancies": discrepancies,
        "supplements": supplements,
    }


def _validate_async_assessment_binding(async_assessment):
    """Validate optional async assessment artifact(s) and index entries by (profile, function)."""
    if async_assessment is None:
        return None, {}
    from cpp_contracts.asynchronous.assessment import validate_async_assessment

    entries_by_key = {}
    summary_reports = []
    items = (
        list(async_assessment)
        if isinstance(async_assessment, (list, tuple))
        else [async_assessment]
    )
    if not items:
        raise SuiteError("async_assessment must be a validated assessment report or nonempty sequence")
    for report in items:
        try:
            validate_async_assessment(report)
        except IRError as error:
            raise SuiteError(f"invalid async assessment: {error}") from error
        kind = report["kind"]
        if kind == "async-entry-assessment":
            key = (report["profile"], report["function"])
            if key in entries_by_key:
                raise SuiteError(f"duplicate async assessment entry for {key}")
            entries_by_key[key] = report
            summary_reports.append({
                "kind": kind,
                "profile": report["profile"],
                "fingerprint": report["fingerprint"],
                "entry_count": 1,
                "shard_violation_entries": 1 if report["shard_audit"]["has_violations"] else 0,
            })
        else:
            for entry in report["entries"]:
                key = (entry["profile"], entry["function"])
                if key in entries_by_key:
                    raise SuiteError(f"duplicate async assessment entry for {key}")
                entries_by_key[key] = entry
            summary_reports.append({
                "kind": kind,
                "profile": report["profile"],
                "fingerprint": report["fingerprint"],
                "entry_count": len(report["entries"]),
                "shard_violation_entries": report["summary"]["shard_violation_entries"],
            })
    summary = {
        "status": "validated",
        "report_count": len(summary_reports),
        "entry_count": len(entries_by_key),
        "shard_violation_entries": sum(
            1 for entry in entries_by_key.values() if entry["shard_audit"]["has_violations"]
        ),
        "propagated_incomplete_entries": sum(
            1 for entry in entries_by_key.values()
            if entry["dependency_propagation"]["effective_closure_status"] == "incomplete"
        ),
        "propagated_unsupported_entries": sum(
            1 for entry in entries_by_key.values()
            if entry["dependency_propagation"]["effective_closure_status"] == "unsupported"
        ),
        "any_progress_discharged_by_safety": False,
        "reports": summary_reports,
    }
    return summary, entries_by_key


def _check_positive(checks, witness):
    if not isinstance(checks, dict) or not checks:
        return False, "positive fixture is missing checker receipts"
    if any(not isinstance(check, dict) or check.get("status") == "tool-error" for check in checks.values()):
        return False, "checker reported a tool error"
    mir = checks.get("ir_to_rattle_mir", {})
    if mir.get("source") == "compiled-trace-supplement":
        return False, "supplemental differential traces cannot certify IR-to-Rattle MIR correspondence"
    if mir.get("status") != "checked":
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


def _obligation_identifiers(obligations):
    ids = set()
    for item in obligations or ():
        if not isinstance(item, dict):
            continue
        if is_nonempty_text(item.get("id")):
            ids.add(item["id"])
        if is_nonempty_text(item.get("kind")):
            ids.add(item["kind"])
    return ids


def _check_negative(checks, witness, *, expected_failed_obligation=None, obligations=None):
    if not isinstance(checks, dict) or not checks:
        return False, "negative fixture is missing checker receipts"
    if any(not isinstance(check, dict) or check.get("status") == "tool-error" for check in checks.values()):
        return False, "checker tool error cannot satisfy a negative fixture"
    mir = checks.get("ir_to_rattle_mir", {})
    if mir.get("source") == "compiled-trace-supplement":
        return False, "supplemental differential traces cannot certify IR-to-Rattle MIR correspondence"
    if mir.get("status") != "checked":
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

    known_obligations = _obligation_identifiers(obligations)
    reported_obligation = witness.get("violated_obligation") or witness.get("obligation")
    if reported_obligation is not None:
        if not is_nonempty_text(reported_obligation):
            return False, "negative fixture counterevidence has malformed violated_obligation"
        if known_obligations and reported_obligation not in known_obligations:
            return False, (
                f"negative fixture counterevidence references undeclared obligation {reported_obligation!r}"
            )

    if expected_failed_obligation is not None:
        if expected_failed_obligation not in known_obligations:
            return False, (
                f"negative fixture lacks designated obligation {expected_failed_obligation!r} in IR obligations"
            )
        if reported_obligation is not None and reported_obligation != expected_failed_obligation:
            return False, (
                f"negative fixture failed at {reported_obligation!r} instead of designated obligation "
                f"{expected_failed_obligation!r}"
            )
        kernel_key = f"kernel:{expected_failed_obligation}"
        matched_check = (
            checks.get(kernel_key, {}).get("status") == "unproved"
            or checks.get(expected_failed_obligation, {}).get("status") == "unproved"
            or reported_obligation == expected_failed_obligation
        )
        if not matched_check:
            return False, (
                f"negative fixture did not establish failure at designated obligation "
                f"{expected_failed_obligation!r}"
            )
    return True, None


def _select(suite, verification, ir, *, contracts=None, differential_traces=None, async_assessment=None):
    """Selection policy only; callers must first perform fresh verification."""
    if type(suite) is not Suite:
        raise SuiteError("a concrete Suite is required")
    suite.validate()
    cases_by_key = {(case.profile_id, case.target_id): case for case in suite.cases}
    trace_summary = _validate_differential_traces(differential_traces, cases_by_key=cases_by_key)
    async_summary, async_entries = _validate_async_assessment_binding(async_assessment)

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

    dependency_indexes = {}

    def audit_dependencies(profile_id, function_id):
        if profile_id not in dependency_indexes:
            dependency_indexes[profile_id] = _dependency_index(ir_profiles[profile_id])
        return _transitive_dependency_audit(dependency_indexes[profile_id], function_id)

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

        dep_audit = audit_dependencies(case.profile_id, case.target_id)
        result.update(
            verification=function,
            source_location=function.get("source"),
            dependencies=definition.get("dependencies", []),
            dependency_audit=dep_audit,
            closure_status=definition.get("closure_status"),
            source_obligations=definition.get("obligations", []),
        )

        async_entry = async_entries.get(key)
        if async_entry is not None:
            result["async_assessment"] = {
                "fingerprint": async_entry["fingerprint"],
                "safety_status": async_entry["safety"]["status"],
                "progress_status": async_entry["progress"]["status"],
                "effective_closure_status": async_entry["dependency_propagation"]["effective_closure_status"],
                "shard_violations": list(async_entry["shard_audit"]["violation_kinds"]),
            }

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
        if async_entry is not None and case.expected_outcome != "violated":
            if async_entry["shard_audit"]["has_violations"]:
                result["reason"] = (
                    "async shard audit reported ownership/transfer violation; cannot pass as proved"
                )
                continue
            eff_closure = async_entry["dependency_propagation"]["effective_closure_status"]
            if eff_closure in {"incomplete", "unsupported"}:
                result["reason"] = (
                    f"async dependency propagation reported {eff_closure} closure; cannot pass as proved"
                )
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
            accepted, failure = _check_negative(
                checks,
                witness,
                expected_failed_obligation=case.expected_failed_obligation,
                obligations=definition.get("obligations"),
            )
        else:
            accepted, failure = _check_positive(checks, witness)

        if accepted:
            result.update(status="passed", reason="fresh checked result matches the declared case")
        else:
            result["reason"] = failure

    # Post-selection enforcement: ensure no trace supplement ever certified a passed case.
    if differential_traces:
        from cpp_contracts.asynchronous.traces import enforce_supplement_cannot_certify

        effective_profiles = {}
        for entry in cases:
            case_info = entry["case"]
            pid = case_info["profile_id"]
            fn_view = {
                "target_id": case_info["target_id"],
                "outcome": case_info["expected_outcome"] if entry["status"] == "passed" else "unproved",
                "checks": (entry.get("verification") or {}).get("checks", {}),
            }
            effective_profiles.setdefault(pid, []).append(fn_view)
        effective_view = {
            "profiles": [
                {"id": pid, "functions": fns} for pid, fns in effective_profiles.items()
            ]
        }
        for artifact in differential_traces:
            if artifact.get("kind") == "async-compiled-trace-supplement":
                try:
                    enforce_supplement_cannot_certify(artifact, effective_view)
                except IRError as error:
                    raise SuiteError(str(error)) from error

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
    outcome_counts = {outcome: 0 for outcome in SAFETY_OUTCOMES}

    for profile in verification["profiles"]:
        profile_id = profile["id"]
        for function in profile["functions"]:
            total_functions += 1
            annotation_status = function.get("annotation_status")
            outcome = function.get("outcome")
            if outcome in outcome_counts:
                outcome_counts[outcome] += 1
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

            dep_audit = audit_dependencies(profile_id, function["target_id"])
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

    neg_cases = [c for c in cases if c["case"]["expected_outcome"] == "violated"]
    negative_regression_summary = {
        "total": len(neg_cases),
        "passed": sum(1 for c in neg_cases if c["status"] == "passed"),
        "incomplete": sum(1 for c in neg_cases if c["status"] != "passed"),
        "designated_obligations_checked": sum(
            1
            for c in neg_cases
            if c["status"] == "passed" and c["case"].get("expected_failed_obligation") is not None
        ),
        "areas_covered": sorted({
            area
            for c in neg_cases
            if c["status"] == "passed"
            for area in c["case"]["areas"]
        }),
    }

    covered_categories = sorted({item.category for item in suite.scheduling_premises})
    missing_categories = sorted(PREMISE_CATEGORIES - set(covered_categories))
    combined_premises = list(suite.progress_premises)
    for item in suite.scheduling_premises:
        if item.statement not in combined_premises:
            combined_premises.append(item.statement)

    report = {
        "schema_version": 1,
        "kind": "source-proof-suite",
        "suite": asdict(suite),
        "status": "passed" if suite_passed else "incomplete",
        "inputs_fingerprint": verification.get("inputs_fingerprint"),
        "cases": cases,
        "area_coverage": area_coverage,
        "core_seastar_coverage": core_seastar_coverage,
        "negative_regression_summary": negative_regression_summary,
        "safety_summary": {
            "total_functions": total_functions,
            "outcomes": outcome_counts,
        },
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
            "discharged_by_safety": False,
            "discharged_by_safety_suite": False,
            "inferred_from_safety": False,
            "obligations": list(PROGRESS_OBLIGATIONS),
            "premises": combined_premises,
            "scheduling_premises": [item.to_dict() for item in suite.scheduling_premises],
            "covered_premise_categories": covered_categories,
            "missing_premise_categories": missing_categories,
            "reason": "safety suite results do not establish eventual completion, cancellation termination, or continuation dispatch",
        },
        "differential_traces": trace_summary,
    }
    if async_summary is not None:
        report["async_assessment"] = async_summary
    return report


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
    async_assessment=None,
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
    _validate_async_assessment_binding(async_assessment)
    if "proof_scope" in options:
        raise SuiteError("suite acceptance always requires full verification")
    root = Path(source_root).resolve(strict=True)
    output = assert_build_directory_path(
        root, output_directory, require_fresh=True, error_cls=SuiteError
    )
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
    report = _select(
        suite,
        verification,
        ir,
        contracts=contracts,
        differential_traces=differential_traces,
        async_assessment=async_assessment,
    )
    report["suite_fingerprint"] = digest(plan)
    report["suite_implementation"] = implementation
    report["artifact_root"] = output.relative_to(root).as_posix()
    report["verification_artifacts"] = {
        path.relative_to(output).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in (ir_path, contracts_path, output / "verification/report.json")
    }
    validate_suite_provenance(report)
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
