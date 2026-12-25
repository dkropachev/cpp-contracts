"""Immutable checked-evidence store separated from ordinary build artifacts (#49)."""

import json
from pathlib import Path
import re

from cpp_contracts.shared.schema import canonical_digest

EVIDENCE_STORE_VERSION = 1
KEY_RE = re.compile(r"pik:v1:([0-9a-f]{64})")


class EvidenceStoreError(ValueError):
    """Invalid or unsafe evidence-store path or operation."""


def _record_path(store_dir, proof_input_key):
    match = KEY_RE.fullmatch(proof_input_key)
    if match is None:
        raise EvidenceStoreError(f"invalid versioned proof_input_key: {proof_input_key!r}")
    root = Path(store_dir).resolve()
    return root / f"v{EVIDENCE_STORE_VERSION}" / (match.group(1) + ".json")


def store_checked_evidence(store_dir, key_info, fn_result, *, proof_scope):
    """Persist an immutable checked proof record only when the verdict passed cleanly."""
    outcome = fn_result.get("outcome")
    if outcome not in {"proved", "conditional"}:
        raise EvidenceStoreError(f"cannot store non-passing outcome {outcome!r} as reusable checked evidence")
    stages = fn_result.get("evidence_stages") or {}
    if stages.get("source_contract", {}).get("status") != "checked":
        raise EvidenceStoreError("cannot store evidence without a checked source_contract receipt")
    if proof_scope == "full" and stages.get("ir_to_rattle_mir", {}).get("status") != "checked":
        raise EvidenceStoreError("cannot store full-scope evidence without a checked ir_to_rattle_mir receipt")

    path = _record_path(store_dir, key_info["key"])
    path.parent.mkdir(parents=True, exist_ok=True)
    record = {
        "store_version": EVIDENCE_STORE_VERSION,
        "proof_input_key": key_info["key"],
        "theorem_digest": key_info["theorem_digest"],
        "proof_scope": proof_scope,
        "target_id": fn_result["target_id"],
        "qualified_name": fn_result["qualified_name"],
        "language": fn_result["language"],
        "annotation_status": fn_result["annotation_status"],
        "outcome": outcome,
        "checks": fn_result.get("checks", {}),
        "evidence_stages": stages,
        "obligations": fn_result.get("obligations", {}),
        "binding_fingerprint": fn_result["binding"]["fingerprint"],
    }
    record["record_sha256"] = canonical_digest(record)

    if path.exists():
        # Immutable store: verify existing bytes match rather than overwriting silently.
        if path.is_symlink():
            raise EvidenceStoreError("refusing symlink in immutable evidence store")
        existing = json.loads(path.read_text())
        if existing.get("record_sha256") == record["record_sha256"]:
            return path
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)
    return path


def lookup_checked_evidence(store_dir, key_info, *, required_proof_scope):
    """Validate and return immutable checked evidence or (None, miss_reason).

    Fails closed on any missing, symlinked, corrupt, tampered, stale,
    wrong-scope, wrong-theorem, or non-passing record.
    """
    try:
        path = _record_path(store_dir, key_info["key"])
    except EvidenceStoreError as error:
        return None, str(error)

    if not path.exists():
        return None, "no evidence record for proof_input_key"
    if path.is_symlink() or not path.is_file():
        return None, "evidence entry is not a regular file"
    try:
        record = json.loads(path.read_text())
    except Exception:
        return None, "corrupt JSON in evidence record"
    if type(record) is not dict:
        return None, "evidence record is not a JSON object"

    expected_sha = record.get("record_sha256")
    body = {k: v for k, v in record.items() if k != "record_sha256"}
    if type(expected_sha) is not str or canonical_digest(body) != expected_sha:
        return None, "evidence record integrity digest mismatch (tampered)"

    if record.get("store_version") != EVIDENCE_STORE_VERSION:
        return None, "incompatible evidence store version"
    if record.get("proof_input_key") != key_info["key"]:
        return None, "proof_input_key mismatch"
    if record.get("theorem_digest") != key_info["theorem_digest"]:
        return None, "required theorem digest mismatch"
    if record.get("proof_scope") != required_proof_scope:
        return None, f"proof_scope mismatch: stored {record.get('proof_scope')!r}, need {required_proof_scope!r}"
    if record.get("outcome") not in {"proved", "conditional"}:
        return None, f"stored outcome {record.get('outcome')!r} is not reusable"
    stages = record.get("evidence_stages") or {}
    if stages.get("source_contract", {}).get("status") != "checked":
        return None, "stored evidence lacks checked source_contract receipt"
    if required_proof_scope == "full" and stages.get("ir_to_rattle_mir", {}).get("status") != "checked":
        return None, "stored evidence lacks checked ir_to_rattle_mir receipt"

    return {**record, "evidence_path": str(path)}, None
