"""Unified async execution, shard ownership, dependency propagation, progress,
and supplemental trace assessment layer for Issue #11.

Wires together:
- source-linked async extraction/coroutine frame plans (``capture.py``, ``frames.py``, ``evidence.py``),
- shard ownership & cross-shard transfer validation (``shards.py``),
- transitive dependency & unsupported scheduling/runtime propagation (``dependencies.py``),
- explicit progress-vs-safety separation (``progress.py``), and
- compiled native trace differential supplements (``traces.py``).
"""

import hashlib
from pathlib import Path
import re

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

from .dependencies import classify_closure_propagation
from .evidence import validate_evidence
from .progress import (
    VALID_SAFETY_STATUSES,
    progress_report,
    validate_safety_progress_separation,
)
from .shards import (
    SHARD_VIOLATION_KINDS,
    audit_shard_violations,
    enforce_shard_transfer_soundness,
)
from .traces import (
    SUPPLEMENTAL_TRACE_ROLE,
    enforce_supplement_cannot_certify,
    validate_trace_supplement,
)

VALID_MIR_STATUSES = frozenset({"checked", "unproved", "incomplete", "unsupported", "violated"})


def inspect_async_sidecar(sidecar_path, *, source_path=None):
    """Parse and fingerprint an adjacent ``.contracts.hpp`` async sidecar.

    Sidecars bind source-linked contract clauses to C++ declarations. Parsing a
    sidecar NEVER discharges or proves any obligation (``proof_status="unproved"``).
    """
    sidecar = Path(sidecar_path)
    if not sidecar.is_file():
        raise IRError(f"async contract sidecar does not exist: {sidecar}")
    if not sidecar.name.endswith(".contracts.hpp"):
        raise IRError(f"async sidecar must end with '.contracts.hpp': {sidecar.name}")
    source_meta = None
    if source_path is not None:
        source = Path(source_path)
        if not source.is_file():
            raise IRError(f"linked async source file does not exist: {source}")
        if sidecar.name != source.name + ".contracts.hpp":
            raise IRError(
                f"sidecar {sidecar.name!r} is not adjacent to source {source.name!r}"
            )
        source_meta = {
            "file": source.name,
            "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        }

    content = sidecar.read_bytes()
    text = content.decode("utf-8")
    targets = []
    annotations = []
    lines = text.splitlines()
    idx = 0
    while idx < len(lines):
        match = re.fullmatch(r"\s*//@(.*)", lines[idx])
        if match:
            body = match.group(1).strip()
            key, _, value = body.partition(" ")
            annotations.append({"key": key, "value": value.strip(), "line": idx + 1})
            idx += 1
            continue
        if annotations and lines[idx].strip():
            decl = lines[idx].strip()
            while ";" not in decl and idx + 1 < len(lines) and not any(c in decl for c in "{}"):
                idx += 1
                decl += " " + lines[idx].strip()
            grouped = {}
            for item in annotations:
                grouped.setdefault(item["key"], []).append(item["value"])
            if "target" in grouped:
                targets.append({
                    "target": grouped["target"][0],
                    "status": grouped.get("status", ["pending"])[0],
                    "requires": grouped.get("requires", []),
                    "ensures": grouped.get("ensures", []),
                    "throws": grouped.get("throws", []),
                    "modifies": grouped.get("modifies", []),
                    "declaration": decl,
                })
            annotations = []
        idx += 1

    if not targets:
        raise IRError(f"async sidecar declares no //@ target entries: {sidecar}")

    payload = {
        "kind": "async-source-sidecar-binding",
        "schema_version": 1,
        "role": "source-linked-sidecar",
        "proof_status": "unproved",
        "sidecar_file": sidecar.name,
        "sidecar_sha256": hashlib.sha256(content).hexdigest(),
        "source": source_meta,
        "target_count": len(targets),
        "targets": targets,
    }
    return {**payload, "fingerprint": digest(payload)}


def _build_entry_trace_audit(trace_supplement, profile_id, function_id):
    if trace_supplement is None:
        return None
    validate_trace_supplement(trace_supplement)
    matching_rows = [
        row for row in trace_supplement["observations"]
        if row["profile_id"] == profile_id and row["function_id"] == function_id
    ]
    discrepancies = [row for row in matching_rows if not row["matches"]]
    return {
        "role": SUPPLEMENTAL_TRACE_ROLE,
        "evidence_role": trace_supplement["evidence_role"],
        "certifies_correspondence": False,
        "proof_status": "unproved",
        "trace_fingerprint": trace_supplement["fingerprint"],
        "observed": bool(matching_rows),
        "observation_count": len(matching_rows),
        "mismatch_count": len(discrepancies),
        "all_matched": not discrepancies,
        "observations": matching_rows,
        "discrepancies": discrepancies,
    }


def _coroutine_summary_for_entry(function_id, propagation, coroutine_evidence):
    relevant_ids = {
        function_id,
        *propagation["unsupported_dependencies"],
        *propagation["incomplete_dependencies"],
    }
    matched = []
    for item in coroutine_evidence:
        if not isinstance(item, dict):
            continue
        if item.get("function") not in relevant_ids:
            continue
        plan = item.get("frame_plan")
        summary = {
            "function": item["function"],
            "status": item.get("status", "unsupported"),
            "fingerprint": item.get("fingerprint"),
            "reason": item.get("reason"),
        }
        if isinstance(plan, dict):
            summary["frame_plan_status"] = plan.get("status")
            summary["await_phases"] = [a.get("phase") for a in plan.get("awaits", [])]
            summary["lexical_record_count"] = len(plan.get("lexical_records", []))
            summary["blocker_count"] = len(plan.get("blockers", []))
        matched.append(summary)
    return matched


def assess_profile_entry(
    profile,
    function_id,
    *,
    source_revision,
    source_artifact,
    coroutine_evidence=(),
    progress_spec=None,
    progress_assumptions=(),
    shard_model=None,
    shard_error_kind=None,
    trace_supplement=None,
    frame_evidence=None,
    frame_evidence_stage=None,
    sidecars=(),
    candidate_safety_status=None,
    mir_correspondence_status="unproved",
    mir_correspondence_source=None,
    counterevidence=None,
    checked_progress=False,
    progress_proof_evidence=None,
):
    """Build and validate a unified async assessment report for one canonical entry.

    Strictly enforces Issue #11 invariants:
    1. Transitive incomplete dependencies and unsupported scheduling/runtime
       constructs propagate to callers and override any candidate proved status.
    2. Shard ownership and cross-shard transfer violations refuse unconditional
       ``proved`` (and ``conditional``) results, downgrading with diagnostics.
    3. Compiled native fixture traces remain strictly ``role="supplemental-trace"``
       and never certify unproved MIR correspondence; mismatches are surfaced.
    4. Progress obligations remain strictly separated from safety
       (``discharged_by_safety=False``, ``inferred_from_safety=False``).
    """
    if not isinstance(profile, dict) or profile.get("status") != "extracted":
        raise IRError("async entry assessment requires an extracted profile")
    profile_id = profile.get("id")
    if type(profile_id) is not str or not profile_id.strip():
        raise IRError("profile requires a nonempty id")
    if type(source_revision) is not str or not source_revision.strip():
        raise IRError("source_revision must be a nonempty string")
    if type(source_artifact) is not str or len(source_artifact) != 64:
        raise IRError("source_artifact must be a 64-character SHA256 hex digest")
    if mir_correspondence_status not in VALID_MIR_STATUSES:
        raise IRError("invalid mir_correspondence_status: " + str(mir_correspondence_status))

    function = next((item for item in profile.get("functions", []) if item.get("id") == function_id), None)
    if function is None:
        raise IRError("unknown canonical function identity: " + str(function_id))

    if candidate_safety_status is not None and candidate_safety_status not in VALID_SAFETY_STATUSES:
        raise IRError("invalid candidate_safety_status: " + str(candidate_safety_status))

    propagation = classify_closure_propagation(
        profile, function_id, coroutine_evidence=coroutine_evidence
    )
    effective_closure = propagation["effective_closure_status"]

    shard_audit = audit_shard_violations(
        candidate_safety_status,
        shard_model=shard_model,
        shard_error_kind=shard_error_kind,
        counterevidence=counterevidence,
    )

    trace_audit = _build_entry_trace_audit(trace_supplement, profile_id, function_id)

    frame_evidence_binding = None
    if frame_evidence is not None:
        validate_evidence(frame_evidence)
        stages = [step["name"] for step in frame_evidence["stages"]]
        if frame_evidence_stage is not None and frame_evidence_stage not in stages:
            raise IRError("requested frame_evidence_stage not found in frame evidence receipt")
        frame_evidence_binding = {
            "kind": frame_evidence["kind"],
            "fingerprint": frame_evidence["fingerprint"],
            "stages": stages,
            "selected_stage": frame_evidence_stage,
            "proof_status": frame_evidence["proof_status"],
        }

    sidecar_bindings = []
    for entry in sidecars:
        if isinstance(entry, dict) and entry.get("kind") == "async-source-sidecar-binding":
            sidecar_bindings.append(entry)
        elif isinstance(entry, (str, Path)):
            sidecar_bindings.append(inspect_async_sidecar(entry))
        elif isinstance(entry, (tuple, list)) and len(entry) == 2:
            sidecar_bindings.append(inspect_async_sidecar(entry[0], source_path=entry[1]))
        else:
            raise IRError("invalid sidecar descriptor")

    diagnostics = []
    downgraded_from = None
    candidate = "unproved" if candidate_safety_status is None else candidate_safety_status
    mir_from_trace = mir_correspondence_source == "compiled-trace-supplement"

    if effective_closure in {"unsupported", "incomplete"}:
        safety_status = effective_closure
        if candidate != effective_closure:
            downgraded_from = candidate
            diagnostics.append({
                "code": f"closure-propagation-{effective_closure}",
                "message": (
                    f"propagated {effective_closure} closure status to {function_id}; "
                    f"refused candidate status {candidate!r}"
                ),
                "downgraded_from": candidate,
                "downgraded_to": effective_closure,
                "propagation_paths": propagation["propagation_paths"][effective_closure],
            })
        if shard_audit["has_violations"]:
            diagnostics.extend(shard_audit["diagnostics"])
    elif shard_audit["has_violations"]:
        safety_status = shard_audit["effective_outcome"]
        downgraded_from = shard_audit["downgraded_from"]
        diagnostics.extend(shard_audit["diagnostics"])
    elif candidate in {"proved", "conditional"} and (mir_correspondence_status != "checked" or mir_from_trace):
        safety_status = "unproved"
        downgraded_from = candidate
        diagnostics.append({
            "code": "supplemental-trace-cannot-certify" if (trace_audit or mir_from_trace) else "unchecked-mir-correspondence",
            "message": (
                f"refused {candidate!r} for {function_id}: ir_to_rattle_mir is "
                f"{mir_correspondence_status!r} (source={mir_correspondence_source!r}); "
                "supplemental traces cannot certify correspondence"
            ),
            "downgraded_from": candidate,
            "downgraded_to": "unproved",
        })
    elif candidate == "violated" and not (
        isinstance(counterevidence, dict) and counterevidence.get("status") == "checked"
    ):
        safety_status = "unproved"
        downgraded_from = "violated"
        diagnostics.append({
            "code": "unchecked-violation-counterevidence",
            "message": "downgraded 'violated' without checked counterevidence to 'unproved'",
            "downgraded_from": "violated",
            "downgraded_to": "unproved",
        })
    else:
        safety_status = candidate

    if trace_audit is not None and trace_audit["mismatch_count"] > 0:
        for discrepancy in trace_audit["discrepancies"]:
            diagnostics.append({
                "code": "supplemental-trace-discrepancy",
                "classification": "differential-discrepancy",
                "message": (
                    f"compiled trace mismatch for {discrepancy['qualified_name']}: "
                    f"compiled={discrepancy['compiled_outcome']} vs "
                    f"reference={discrepancy['reference_outcome']}"
                ),
                "arguments": discrepancy["arguments"],
            })

    mir_check = {"status": mir_correspondence_status}
    if mir_correspondence_source is not None:
        mir_check["source"] = mir_correspondence_source

    progress = progress_report(
        safety_status,
        progress_spec=progress_spec,
        scheduling_assumptions=progress_assumptions,
        checked=checked_progress,
        proof_evidence=progress_proof_evidence,
    )

    safety_section = {
        "status": safety_status,
        "downgraded_from": downgraded_from,
        "obligations": list(function.get("obligations", [])),
        "external_assumptions": list(function.get("assumptions", [])),
        "dependencies": list(function.get("dependencies", [])),
        "checks": {"ir_to_rattle_mir": mir_check},
    }
    if counterevidence is not None:
        safety_section["counterevidence"] = dict(counterevidence)

    payload = {
        "kind": "async-entry-assessment",
        "schema_version": 1,
        "profile": profile_id,
        "function": function_id,
        "qualified_name": function.get("qualified_name", function_id),
        "source_revision": source_revision,
        "source_artifact": source_artifact,
        "ir_fingerprint": function.get("ir_fingerprint"),
        "safety": safety_section,
        "progress": progress,
        "dependency_propagation": propagation,
        "shard_audit": shard_audit,
        "coroutine_frames": _coroutine_summary_for_entry(function_id, propagation, coroutine_evidence),
        "trace_audit": trace_audit,
        "frame_evidence": frame_evidence_binding,
        "sidecars": sidecar_bindings,
        "diagnostics": diagnostics,
    }
    report = {**payload, "fingerprint": digest(payload)}

    # Enforce cross-module invariants using the authoritative module validators.
    validate_async_assessment(report)
    if shard_audit["has_violations"]:
        synthetic_report = {
            "profiles": [{
                "id": profile_id,
                "functions": [{
                    "target_id": function_id,
                    "outcome": safety_status,
                    "counterevidence": counterevidence,
                    "dependencies": list(function.get("dependencies", [])),
                }],
            }]
        }
        enforce_shard_transfer_soundness(
            synthetic_report,
            shard_error_targets={(profile_id, function_id): shard_audit["violation_kinds"][0]},
        )
    if trace_supplement is not None and not mir_from_trace:
        synthetic_trace_report = {
            "profiles": [{
                "id": profile_id,
                "functions": [{
                    "target_id": function_id,
                    "outcome": safety_status,
                    "checks": {"ir_to_rattle_mir": mir_check},
                }],
            }]
        }
        enforce_supplement_cannot_certify(trace_supplement, synthetic_trace_report)
    return report


def assess_async_entry(analysis, profile_id, function_id, **options):
    """Assess a canonical entry from a validated ``extract_async`` artifact."""
    from . import validate
    analysis = validate(analysis)
    profile = next((item for item in analysis["ir"]["profiles"] if item["id"] == profile_id), None)
    if profile is None or profile["status"] != "extracted":
        raise IRError("profile was not extracted: " + str(profile_id))
    return assess_profile_entry(
        profile,
        function_id,
        source_revision=analysis["ir"]["source_revision"],
        source_artifact=analysis["fingerprint"],
        coroutine_evidence=analysis["coroutine_evidence"],
        **options,
    )


def assess_async_suite(
    profile,
    entries,
    *,
    source_revision,
    source_artifact,
    coroutine_evidence=(),
    trace_supplement=None,
    frame_evidence=None,
    frame_evidence_stage=None,
    sidecars=(),
):
    """Assess a suite of async entries and enforce cross-entry soundness gates.

    ``entries`` is a nonempty sequence of dicts, each containing ``function_id``
    and optional per-entry overrides forwarded to ``assess_profile_entry``.
    """
    if not isinstance(entries, (list, tuple)) or not entries:
        raise IRError("assess_async_suite requires at least one entry specification")
    if trace_supplement is not None:
        validate_trace_supplement(trace_supplement)
    if frame_evidence is not None:
        validate_evidence(frame_evidence)

    assessed = []
    shard_error_targets = {}
    for spec in entries:
        if not isinstance(spec, dict) or not spec.get("function_id"):
            raise IRError("each suite entry specification must be a dict with function_id")
        entry_options = {k: v for k, v in spec.items() if k != "function_id"}
        entry_options.setdefault("trace_supplement", trace_supplement)
        entry_options.setdefault("frame_evidence", frame_evidence)
        entry_options.setdefault("frame_evidence_stage", frame_evidence_stage)
        entry_options.setdefault("sidecars", sidecars)
        entry_report = assess_profile_entry(
            profile,
            spec["function_id"],
            source_revision=source_revision,
            source_artifact=source_artifact,
            coroutine_evidence=coroutine_evidence,
            **entry_options,
        )
        assessed.append(entry_report)
        if entry_report["shard_audit"]["has_violations"]:
            shard_error_targets[(profile["id"], entry_report["function"])] = (
                entry_report["shard_audit"]["violation_kinds"][0]
            )

    suite_view = {
        "profiles": [{
            "id": profile["id"],
            "functions": [{
                "target_id": item["function"],
                "outcome": item["safety"]["status"],
                "counterevidence": item["safety"].get("counterevidence"),
                "dependencies": item["safety"]["dependencies"],
                "checks": item["safety"]["checks"],
            } for item in assessed],
        }]
    }
    shard_soundness_audit = None
    if shard_error_targets:
        shard_soundness_audit = enforce_shard_transfer_soundness(
            suite_view, shard_error_targets=shard_error_targets
        )

    trace_correspondence_audit = None
    if trace_supplement is not None:
        trace_correspondence_audit = enforce_supplement_cannot_certify(trace_supplement, suite_view)

    summary = {
        "entry_count": len(assessed),
        "safety_statuses": {
            status: sum(1 for item in assessed if item["safety"]["status"] == status)
            for status in sorted({item["safety"]["status"] for item in assessed})
        },
        "progress_statuses": {
            status: sum(1 for item in assessed if item["progress"]["status"] == status)
            for status in sorted({item["progress"]["status"] for item in assessed})
        },
        "shard_violation_entries": sum(1 for item in assessed if item["shard_audit"]["has_violations"]),
        "propagated_unsupported_entries": sum(
            1 for item in assessed if item["dependency_propagation"]["effective_closure_status"] == "unsupported"
        ),
        "propagated_incomplete_entries": sum(
            1 for item in assessed if item["dependency_propagation"]["effective_closure_status"] == "incomplete"
        ),
        "trace_mismatch_count": 0 if trace_supplement is None else trace_supplement["mismatch_count"],
        "any_progress_inferred_from_safety": any(
            item["progress"]["inferred_from_safety"] or item["progress"]["discharged_by_safety"]
            for item in assessed
        ),
    }

    payload = {
        "kind": "async-suite-assessment",
        "schema_version": 1,
        "profile": profile["id"],
        "source_revision": source_revision,
        "source_artifact": source_artifact,
        "entries": assessed,
        "shard_soundness_audit": shard_soundness_audit,
        "trace_correspondence_audit": trace_correspondence_audit,
        "trace_supplement": (
            None if trace_supplement is None else {
                "role": trace_supplement["role"],
                "evidence_role": trace_supplement["evidence_role"],
                "certifies_correspondence": trace_supplement["certifies_correspondence"],
                "proof_status": trace_supplement["proof_status"],
                "fingerprint": trace_supplement["fingerprint"],
                "observation_count": trace_supplement["observation_count"],
                "mismatch_count": trace_supplement["mismatch_count"],
                "all_matched": trace_supplement["all_matched"],
            }
        ),
        "summary": summary,
    }
    report = {**payload, "fingerprint": digest(payload)}
    return validate_async_assessment(report)


def _validate_entry_report(report):
    required = {
        "kind",
        "schema_version",
        "profile",
        "function",
        "qualified_name",
        "source_revision",
        "source_artifact",
        "ir_fingerprint",
        "safety",
        "progress",
        "dependency_propagation",
        "shard_audit",
        "coroutine_frames",
        "trace_audit",
        "frame_evidence",
        "sidecars",
        "diagnostics",
        "fingerprint",
    }
    if not isinstance(report, dict) or set(report) != required:
        raise IRError("invalid async entry assessment structure")
    if report["kind"] != "async-entry-assessment" or type(report["schema_version"]) is not int or report["schema_version"] != 1:
        raise IRError("invalid async entry assessment header")
    expected_fp = digest({k: v for k, v in report.items() if k != "fingerprint"})
    if report["fingerprint"] != expected_fp:
        raise IRError("async entry assessment fingerprint mismatch")

    validate_safety_progress_separation(report)

    safety = report["safety"]
    safety_status = safety["status"]
    propagation = report["dependency_propagation"]
    if not isinstance(propagation, dict) or propagation.get("axioms_present") is not False:
        raise IRError("async assessment cannot accept axiom dependencies")
    effective_closure = propagation.get("effective_closure_status")
    if effective_closure in {"unsupported", "incomplete"} and safety_status != effective_closure:
        raise IRError(
            f"async assessment failed to propagate {effective_closure} closure status to safety ({safety_status!r})"
        )

    shard_audit = report["shard_audit"]
    if not isinstance(shard_audit, dict) or type(shard_audit.get("has_violations")) is not bool:
        raise IRError("async assessment missing valid shard_audit")
    for kind in shard_audit.get("violation_kinds", []):
        if kind not in SHARD_VIOLATION_KINDS:
            raise IRError("unknown shard violation kind in assessment: " + str(kind))
    if shard_audit["has_violations"]:
        if safety_status in {"proved", "conditional"}:
            raise IRError(
                f"shard/transfer violation cannot receive safety status {safety_status!r}"
            )
        if safety_status == "violated":
            ce = safety.get("counterevidence")
            if not isinstance(ce, dict) or ce.get("status") != "checked":
                raise IRError("violated shard assessment requires checked counterevidence")

    checks = safety.get("checks", {})
    mir_check = checks.get("ir_to_rattle_mir", {}) if isinstance(checks, dict) else {}
    if safety_status in {"proved", "conditional"}:
        if mir_check.get("status") != "checked" or mir_check.get("source") == "compiled-trace-supplement":
            raise IRError(
                "async assessment cannot claim proved/conditional without checked ir_to_rattle_mir correspondence"
            )

    trace_audit = report["trace_audit"]
    if trace_audit is not None:
        if (
            not isinstance(trace_audit, dict)
            or trace_audit.get("role") != SUPPLEMENTAL_TRACE_ROLE
            or trace_audit.get("evidence_role") != "supplemental-differential-only"
            or trace_audit.get("certifies_correspondence") is not False
            or trace_audit.get("proof_status") != "unproved"
        ):
            raise IRError("async assessment trace_audit must stay strictly supplemental-trace and unproved")

    for sidecar in report["sidecars"]:
        if not isinstance(sidecar, dict) or sidecar.get("proof_status") != "unproved":
            raise IRError("async assessment sidecar bindings cannot claim proved status")
    return report


def validate_async_assessment(report):
    """Validate an ``async-entry-assessment`` or ``async-suite-assessment`` artifact."""
    if not isinstance(report, dict):
        raise IRError("async assessment report must be a dict")
    kind = report.get("kind")
    if kind == "async-entry-assessment":
        return _validate_entry_report(report)
    if kind != "async-suite-assessment":
        raise IRError("unknown async assessment report kind: " + str(kind))
    required = {
        "kind",
        "schema_version",
        "profile",
        "source_revision",
        "source_artifact",
        "entries",
        "shard_soundness_audit",
        "trace_correspondence_audit",
        "trace_supplement",
        "summary",
        "fingerprint",
    }
    if set(report) != required or type(report["schema_version"]) is not int or report["schema_version"] != 1:
        raise IRError("invalid async suite assessment structure")
    expected_fp = digest({k: v for k, v in report.items() if k != "fingerprint"})
    if report["fingerprint"] != expected_fp:
        raise IRError("async suite assessment fingerprint mismatch")
    entries = report["entries"]
    if not isinstance(entries, list) or not entries:
        raise IRError("async suite assessment requires nonempty entries")
    for entry in entries:
        _validate_entry_report(entry)
    if report["summary"].get("any_progress_inferred_from_safety") is not False:
        raise IRError("suite assessment cannot infer progress from safety")
    trace_meta = report["trace_supplement"]
    if trace_meta is not None:
        if (
            trace_meta.get("role") != SUPPLEMENTAL_TRACE_ROLE
            or trace_meta.get("evidence_role") != "supplemental-differential-only"
            or trace_meta.get("certifies_correspondence") is not False
            or trace_meta.get("proof_status") != "unproved"
        ):
            raise IRError("suite trace supplement metadata must remain supplemental-trace and unproved")
    return report


__all__ = [
    "VALID_MIR_STATUSES",
    "assess_async_entry",
    "assess_async_suite",
    "assess_profile_entry",
    "inspect_async_sidecar",
    "validate_async_assessment",
]
