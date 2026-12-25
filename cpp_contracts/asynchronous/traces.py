"""Compiled async fixture trace differential evidence supplement.

Directly supports Issue #11 Acceptance Criterion 5:
- Compiled async fixture traces supplement checked correspondence evidence.
- Trace agreement is differential evidence only: it NEVER certifies source-to-IR
  or IR-to-MIR correspondence, and NEVER upgrades an unproved/incomplete target
  to proved.
- Trace discrepancies are classified as differential discrepancies, never as
  confirmed bugs without checked counterevidence.
"""

from dataclasses import dataclass

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

VALID_OUTCOME_KINDS = frozenset({"normal", "exception", "terminate", "incomplete"})


def _validate_outcome(outcome, label):
    if not isinstance(outcome, dict) or outcome.get("kind") not in VALID_OUTCOME_KINDS:
        raise IRError(label + " must be a dict with a valid outcome kind")
    kind = outcome["kind"]
    if kind == "normal":
        if type(outcome.get("value")) is not int:
            raise IRError(label + " normal outcome requires an integer value")
    elif kind == "exception":
        has_value = "value" in outcome and type(outcome["value"]) is int
        has_type = isinstance(outcome.get("exception_type"), dict)
        if not (has_value or has_type):
            raise IRError(label + " exception outcome requires an integer value or exception_type")
    return outcome


@dataclass(frozen=True)
class CompiledTraceObservation:
    """One differential observation comparing compiled binary output to IR trace."""

    profile_id: str
    function_id: str
    qualified_name: str
    arguments: tuple[int, ...]
    compiled_outcome: dict
    reference_outcome: dict
    sanitizer_clean: bool | None = None

    def __post_init__(self):
        for label, value in (
            ("profile_id", self.profile_id),
            ("function_id", self.function_id),
            ("qualified_name", self.qualified_name),
        ):
            if type(value) is not str or not value.strip():
                raise IRError(label + " must be a nonempty string")
        if type(self.arguments) is not tuple or any(type(item) is not int for item in self.arguments):
            raise IRError("arguments must be a tuple of integers")
        _validate_outcome(self.compiled_outcome, "compiled_outcome")
        _validate_outcome(self.reference_outcome, "reference_outcome")
        if self.sanitizer_clean is not None and type(self.sanitizer_clean) is not bool:
            raise IRError("sanitizer_clean must be a bool or None")

    @property
    def matches(self):
        return (
            self.compiled_outcome.get("kind") == self.reference_outcome.get("kind")
            and self.compiled_outcome.get("value") == self.reference_outcome.get("value")
            and self.compiled_outcome.get("exception_type") == self.reference_outcome.get("exception_type")
        )

    def to_dict(self):
        matched = self.matches
        return {
            "profile_id": self.profile_id,
            "function_id": self.function_id,
            "qualified_name": self.qualified_name,
            "arguments": list(self.arguments),
            "compiled_outcome": dict(self.compiled_outcome),
            "reference_outcome": dict(self.reference_outcome),
            "sanitizer_clean": self.sanitizer_clean,
            "matches": matched,
            "classification": "differential-match" if matched else "differential-discrepancy",
        }


def supplemental_trace_evidence(observations, *, source_artifact, source_revision):
    """Build a fingerprinted supplemental differential trace evidence artifact."""
    if not isinstance(observations, (list, tuple)) or not observations:
        raise IRError("supplemental trace evidence requires at least one observation")
    if any(type(item) is not CompiledTraceObservation for item in observations):
        raise IRError("observations must be CompiledTraceObservation instances")
    if type(source_artifact) is not str or len(source_artifact) != 64:
        raise IRError("source_artifact must be a 64-character SHA256 hex digest")
    if type(source_revision) is not str or not source_revision.strip():
        raise IRError("source_revision must be a nonempty string")
    rows = [item.to_dict() for item in observations]
    mismatches = [row for row in rows if not row["matches"]]
    payload = {
        "kind": "async-compiled-trace-supplement",
        "schema_version": 1,
        "evidence_role": "supplemental-differential-only",
        "certifies_correspondence": False,
        "proof_status": "unproved",
        "source_artifact": source_artifact,
        "source_revision": source_revision,
        "observation_count": len(rows),
        "mismatch_count": len(mismatches),
        "all_matched": not mismatches,
        "observations": rows,
        "discrepancies": mismatches,
    }
    return validate_trace_supplement({**payload, "fingerprint": digest(payload)})


def validate_trace_supplement(artifact):
    """Validate structure, fingerprint, and strict non-certification boundaries."""
    required = {
        "kind",
        "schema_version",
        "evidence_role",
        "certifies_correspondence",
        "proof_status",
        "source_artifact",
        "source_revision",
        "observation_count",
        "mismatch_count",
        "all_matched",
        "observations",
        "discrepancies",
        "fingerprint",
    }
    if not isinstance(artifact, dict) or set(artifact) != required:
        raise IRError("invalid async compiled trace supplement artifact")
    if (
        artifact["kind"] != "async-compiled-trace-supplement"
        or type(artifact["schema_version"]) is not int
        or artifact["schema_version"] != 1
        or artifact["evidence_role"] != "supplemental-differential-only"
        or artifact["certifies_correspondence"] is not False
        or artifact["proof_status"] != "unproved"
    ):
        raise IRError("compiled trace supplement must remain strictly supplemental and unproved")
    expected_fingerprint = digest({k: v for k, v in artifact.items() if k != "fingerprint"})
    if artifact["fingerprint"] != expected_fingerprint:
        raise IRError("compiled trace supplement artifact fingerprint mismatch")
    observations = artifact["observations"]
    if not isinstance(observations, list) or not observations:
        raise IRError("compiled trace supplement requires nonempty observations")
    mismatches = []
    for row in observations:
        if not isinstance(row, dict):
            raise IRError("invalid trace observation row")
        _validate_outcome(row.get("compiled_outcome"), "compiled_outcome")
        _validate_outcome(row.get("reference_outcome"), "reference_outcome")
        actual_match = (
            row["compiled_outcome"].get("kind") == row["reference_outcome"].get("kind")
            and row["compiled_outcome"].get("value") == row["reference_outcome"].get("value")
            and row["compiled_outcome"].get("exception_type") == row["reference_outcome"].get("exception_type")
        )
        if row.get("matches") is not actual_match:
            raise IRError("trace observation match flag disagrees with observed outcomes")
        expected_class = "differential-match" if actual_match else "differential-discrepancy"
        if row.get("classification") != expected_class:
            raise IRError("trace observation classification must be differential-match or differential-discrepancy")
        if not actual_match:
            mismatches.append(row)
    if (
        artifact["observation_count"] != len(observations)
        or artifact["mismatch_count"] != len(mismatches)
        or artifact["all_matched"] is not (len(mismatches) == 0)
        or artifact["discrepancies"] != mismatches
    ):
        raise IRError("compiled trace supplement summary disagrees with observations")
    return artifact


def enforce_supplement_cannot_certify(trace_artifact, verification_report):
    """Ensure a compiled trace supplement is never used to certify correspondence.

    Raises ``IRError`` if ``verification_report`` marks a target ``proved`` or
    ``conditional`` while its ``ir_to_rattle_mir`` check is not genuinely
    ``checked`` (e.g. attempting to substitute compiled trace matches for MIR
    correspondence).
    """
    validate_trace_supplement(trace_artifact)
    if not isinstance(verification_report, dict) or not isinstance(verification_report.get("profiles"), list):
        raise IRError("verification report must be a dict with profiles")
    observed = {
        (row["profile_id"], row["function_id"])
        for row in trace_artifact["observations"]
    }
    for profile in verification_report["profiles"]:
        profile_id = profile.get("id")
        for function in profile.get("functions", []):
            target_id = function.get("target_id") or function.get("id")
            if (profile_id, target_id) not in observed:
                continue
            checks = function.get("checks", {})
            mir_status = checks.get("ir_to_rattle_mir", {}).get("status")
            outcome = function.get("outcome")
            if outcome in {"proved", "conditional"} and mir_status != "checked":
                raise IRError(
                    f"compiled trace supplement cannot certify {target_id}: "
                    f"outcome={outcome!r} without checked ir_to_rattle_mir"
                )
            if checks.get("ir_to_rattle_mir", {}).get("source") == "compiled-trace-supplement":
                raise IRError("compiled trace supplement cannot populate ir_to_rattle_mir check")
    return {
        "kind": "trace-supplement-correspondence-audit",
        "schema_version": 1,
        "certifies_correspondence": False,
        "trace_fingerprint": trace_artifact["fingerprint"],
        "observed_targets": len(observed),
    }


__all__ = [
    "CompiledTraceObservation",
    "VALID_OUTCOME_KINDS",
    "enforce_supplement_cannot_certify",
    "supplemental_trace_evidence",
    "validate_trace_supplement",
]
