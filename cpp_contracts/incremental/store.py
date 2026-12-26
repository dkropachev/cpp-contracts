"""Immutable checked-evidence store separated from ordinary build artifacts (#49)."""

import json
import os
from pathlib import Path
import re
import tempfile

from cpp_contracts.shared.schema import canonical_digest

EVIDENCE_STORE_VERSION = 1
KEY_RE = re.compile(r"pik:v1:([0-9a-f]{64})")
VALID_PROOF_SCOPES = {"full", "source-contracts"}


class EvidenceStoreError(ValueError):
    """Invalid or unsafe evidence-store path or operation."""


def _validate_store_dirs(store_dir):
    raw_root = Path(store_dir)
    if raw_root.is_symlink():
        raise EvidenceStoreError("refusing symlinked evidence store root")
    root = raw_root.resolve()
    version_dir = root / f"v{EVIDENCE_STORE_VERSION}"
    if version_dir.is_symlink():
        raise EvidenceStoreError("refusing symlinked evidence store version directory")
    return root, version_dir


def _record_path(store_dir, proof_input_key):
    if not isinstance(proof_input_key, str):
        raise EvidenceStoreError(f"invalid versioned proof_input_key: {proof_input_key!r}")
    match = KEY_RE.fullmatch(proof_input_key)
    if match is None:
        raise EvidenceStoreError(f"invalid versioned proof_input_key: {proof_input_key!r}")
    _, version_dir = _validate_store_dirs(store_dir)
    return version_dir / (match.group(1) + ".json")


def _validate_storable_result(fn_result, proof_scope):
    if proof_scope not in VALID_PROOF_SCOPES:
        raise EvidenceStoreError(f"unknown proof_scope: {proof_scope!r}")
    outcome = fn_result.get("outcome")
    stages = fn_result.get("evidence_stages") or {}
    if stages.get("source_contract", {}).get("status") != "checked":
        raise EvidenceStoreError("cannot store evidence without a checked source_contract receipt")
    checks = fn_result.get("checks") or {}
    source = stages.get("source_to_model") or {}
    kernel = checks.get("source_contract_kernel") or {}
    if (source.get("status") != "checked" or not source.get("receipt")
            or checks.get("source_contract", {}).get("status") != "checked"
            or kernel.get("status") != "checked"
            or not re.fullmatch("[0-9a-f]{64}", kernel.get("log_sha256") or "")
            or kernel["log_sha256"] != stages["source_contract"].get("kernel_log_sha256")):
        raise EvidenceStoreError("missing source binding or checked kernel receipt")
    if proof_scope == "full":
        if outcome not in {"proved", "conditional"}:
            raise EvidenceStoreError(f"cannot store non-passing outcome {outcome!r} as reusable checked evidence")
        if stages.get("ir_to_rattle_mir", {}).get("status") != "checked":
            raise EvidenceStoreError("cannot store full-scope evidence without a checked ir_to_rattle_mir receipt")
        mir = stages["ir_to_rattle_mir"]
        retained = mir.get("retained_artifacts")
        action = checks.get("backend_action_graph", {})
        proof = checks.get("ir_to_rattle_mir", {})
        if (proof.get("status") != "checked" or action.get("status") != "checked"
                or not mir.get("selected_verdict") or mir["selected_verdict"] != action.get("selected_verdict")
                or not isinstance(retained, dict) or retained != proof.get("retained_artifacts")
                or set(retained) != {"checked-artifacts/checked" + ext for ext in ("", ".verdict", ".theorem")}
                or any(not isinstance(digest, str) or not re.fullmatch("[0-9a-f]{64}", digest)
                       for digest in retained.values())
                or retained["checked-artifacts/checked"] != retained["checked-artifacts/checked.verdict"]):
            raise EvidenceStoreError("missing checked verdict or retained MIR artifacts")
    else:
        # Source-contract-only evidence is strictly scoped to proof_scope="source-contracts"
        # and retains outcome="unproved" so it can never produce a proved verdict or satisfy full scope.
        if outcome != "unproved":
            raise EvidenceStoreError(
                f"source-contracts checked evidence must retain outcome 'unproved', got {outcome!r}"
            )


def store_checked_evidence(store_dir, key_info, fn_result, *, proof_scope):
    """Persist an immutable checked proof record only when the required checks passed cleanly."""
    _validate_storable_result(fn_result, proof_scope)

    path = _record_path(store_dir, key_info["key"])
    if path.is_symlink():
        raise EvidenceStoreError("refusing symlink in immutable evidence store")
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.parent.is_symlink():
        raise EvidenceStoreError("refusing symlinked evidence store version directory")

    stages = fn_result.get("evidence_stages") or {}
    record = {
        "store_version": EVIDENCE_STORE_VERSION,
        "proof_input_key": key_info["key"],
        "theorem_digest": key_info["theorem_digest"],
        "proof_scope": proof_scope,
        "target_id": fn_result["target_id"],
        "qualified_name": fn_result["qualified_name"],
        "language": fn_result["language"],
        "annotation_status": fn_result["annotation_status"],
        "outcome": fn_result["outcome"],
        "checks": fn_result.get("checks", {}),
        "evidence_stages": stages,
        "obligations": fn_result.get("obligations", {}),
        "binding_fingerprint": fn_result["binding"]["fingerprint"],
    }
    record["record_sha256"] = canonical_digest(record)

    if path.exists():
        if not path.is_file():
            raise EvidenceStoreError("evidence entry is not a regular file")
        try:
            existing = json.loads(path.read_text())
        except Exception:
            existing = None
        if isinstance(existing, dict) and existing.get("record_sha256") == record["record_sha256"]:
            return path

    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False, suffix=".tmp") as stream:
            temporary = Path(stream.name)
            json.dump(record, stream, indent=2, sort_keys=True)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    return path


def lookup_checked_evidence(store_dir, key_info, *, required_proof_scope):
    """Validate and return immutable checked evidence or (None, miss_reason).

    Fails closed on any missing, symlinked, corrupt, tampered, stale,
    wrong-scope, wrong-theorem, or non-passing record.
    """
    if required_proof_scope not in VALID_PROOF_SCOPES:
        return None, f"unknown required_proof_scope: {required_proof_scope!r}"
    try:
        path = _record_path(store_dir, key_info["key"])
    except EvidenceStoreError as error:
        return None, str(error)

    if path.is_symlink():
        return None, "evidence entry is a symlink (rejected)"
    if not path.exists():
        return None, "no evidence record for proof_input_key"
    if not path.is_file():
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

    try:
        _validate_storable_result(record, required_proof_scope)
        if any(not record.get(k) for k in ("target_id", "qualified_name", "language", "obligations")):
            return None, "missing stored target or obligations"
    except (EvidenceStoreError, AttributeError, TypeError, KeyError) as error:
        return None, f"incomplete stored evidence: {error}"

    return {**record, "evidence_path": str(path)}, None
