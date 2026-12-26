"""Immutable checked-evidence store separated from ordinary build artifacts (#49, #186)."""

import json
import os
from pathlib import Path
import re
import tempfile

from cpp_contracts.shared.schema import canonical_digest

from .keys import VALID_STRATEGIES

EVIDENCE_STORE_VERSION = 1
KEY_RE = re.compile(r"pik:v1:([0-9a-f]{64})")
HEX64_RE = re.compile(r"[0-9a-f]{64}")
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


def _validate_storable_result(fn_result, proof_scope, *, assumptions=None):
    if proof_scope not in VALID_PROOF_SCOPES:
        raise EvidenceStoreError(f"unknown proof_scope: {proof_scope!r}")
    progress = fn_result.get("progress")
    if isinstance(progress, dict) and progress.get("discharged_by_safety") is True:
        raise EvidenceStoreError("safety verification cannot claim progress discharged_by_safety=True")
    outcome = fn_result.get("outcome")
    effective_assumptions = assumptions
    if effective_assumptions is None:
        if "assumptions" in fn_result and isinstance(fn_result["assumptions"], (list, tuple)):
            effective_assumptions = fn_result["assumptions"]
        elif isinstance(fn_result.get("binding"), dict):
            effective_assumptions = fn_result["binding"].get("external_assumptions", [])
        else:
            effective_assumptions = []
    if proof_scope == "full" and outcome == "proved" and list(effective_assumptions or ()):
        raise EvidenceStoreError("cannot store unconditional 'proved' outcome when external assumptions are non-empty")
    stages = fn_result.get("evidence_stages") or {}
    if stages.get("source_contract", {}).get("status") != "checked":
        raise EvidenceStoreError("cannot store evidence without a checked source_contract receipt")
    checks = fn_result.get("checks") or {}
    source = stages.get("source_to_model") or {}
    kernel = checks.get("source_contract_kernel") or {}
    if (
        source.get("status") != "checked"
        or not source.get("receipt")
        or checks.get("source_contract", {}).get("status") != "checked"
        or kernel.get("status") != "checked"
        or not HEX64_RE.fullmatch(kernel.get("log_sha256") or "")
        or kernel["log_sha256"] != stages["source_contract"].get("kernel_log_sha256")
    ):
        raise EvidenceStoreError("missing source binding or checked kernel receipt")
    # Every additional multi-obligation kernel receipt (e.g., lifetime/async/state-preservation)
    # MUST also be checked with a valid 64-hex log digest.
    for check_name, check_data in checks.items():
        if check_name.startswith("kernel:"):
            if (
                not isinstance(check_data, dict)
                or check_data.get("status") != "checked"
                or not HEX64_RE.fullmatch(check_data.get("log_sha256") or "")
            ):
                raise EvidenceStoreError(f"unchecked or incomplete obligation kernel receipt: {check_name}")
    manifest = fn_result.get("manifest")
    if isinstance(manifest, dict):
        for idx, obligation in enumerate(manifest.get("source_contracts") or ()):
            cname = "source_contract_kernel" if idx == 0 else "kernel:" + obligation
            cdata = checks.get(cname)
            if (
                not isinstance(cdata, dict)
                or cdata.get("status") != "checked"
                or not HEX64_RE.fullmatch(cdata.get("log_sha256") or "")
            ):
                raise EvidenceStoreError(f"missing checked kernel receipt for manifest obligation {obligation!r}")

    if proof_scope == "full":
        if outcome not in {"proved", "conditional"}:
            raise EvidenceStoreError(f"cannot store non-passing outcome {outcome!r} as reusable checked evidence")
        if stages.get("ir_to_rattle_mir", {}).get("status") != "checked":
            raise EvidenceStoreError("cannot store full-scope evidence without a checked ir_to_rattle_mir receipt")
        mir = stages["ir_to_rattle_mir"]
        retained = mir.get("retained_artifacts")
        action = checks.get("backend_action_graph", {})
        proof = checks.get("ir_to_rattle_mir", {})
        if (
            proof.get("status") != "checked"
            or action.get("status") != "checked"
            or not mir.get("selected_verdict")
            or mir["selected_verdict"] != action.get("selected_verdict")
            or not isinstance(retained, dict)
            or retained != proof.get("retained_artifacts")
            or set(retained) != {"checked-artifacts/checked" + ext for ext in ("", ".verdict", ".theorem")}
            or any(not isinstance(digest, str) or not HEX64_RE.fullmatch(digest) for digest in retained.values())
            or retained["checked-artifacts/checked"] != retained["checked-artifacts/checked.verdict"]
        ):
            raise EvidenceStoreError("missing checked verdict or retained MIR artifacts")
    else:
        # Source-contract-only evidence is strictly scoped to proof_scope="source-contracts"
        # and retains outcome="unproved" so it can never produce a proved verdict or satisfy full scope.
        if outcome != "unproved":
            raise EvidenceStoreError(
                f"source-contracts checked evidence must retain outcome 'unproved', got {outcome!r}"
            )


def store_checked_evidence(
    store_dir,
    key_info,
    fn_result,
    *,
    proof_scope,
    strategy=None,
    profile_id=None,
    profile_configuration_fingerprint=None,
    assumptions=None,
    progress_premises=None,
    replay_bundle=None,
):
    """Persist an immutable checked proof record only when the required checks passed cleanly."""
    resolved_strategy = strategy or key_info.get("strategy") or "shared"
    if resolved_strategy not in VALID_STRATEGIES:
        raise EvidenceStoreError(f"unknown strategy: {resolved_strategy!r}")

    binding = fn_result.get("binding") if isinstance(fn_result.get("binding"), dict) else {}
    resolved_profile_id = profile_id if profile_id is not None else binding.get("profile_id")
    if profile_configuration_fingerprint is not None:
        resolved_cfg_fp = profile_configuration_fingerprint
    elif "profile_configuration" in binding:
        resolved_cfg_fp = canonical_digest(binding["profile_configuration"])
    elif "profile_input_fingerprint" in binding:
        resolved_cfg_fp = binding["profile_input_fingerprint"]
    else:
        resolved_cfg_fp = None

    resolved_assumptions = sorted(
        set(assumptions if assumptions is not None else key_info.get("assumptions", binding.get("external_assumptions", [])))
    )
    _validate_storable_result(fn_result, proof_scope, assumptions=resolved_assumptions)
    resolved_premises = sorted(
        set(progress_premises if progress_premises is not None else key_info.get("progress_premises", []))
    )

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
        "strategy": resolved_strategy,
        "profile_id": resolved_profile_id,
        "profile_configuration_fingerprint": resolved_cfg_fp,
        "target_id": fn_result["target_id"],
        "qualified_name": fn_result["qualified_name"],
        "language": fn_result["language"],
        "annotation_status": fn_result["annotation_status"],
        "outcome": fn_result["outcome"],
        "assumptions": resolved_assumptions,
        "progress_premises": resolved_premises,
        "progress": {"status": "unproved", "discharged_by_safety": False, "premises": resolved_premises},
        "checks": fn_result.get("checks", {}),
        "evidence_stages": stages,
        "obligations": fn_result.get("obligations", {}),
        "binding_fingerprint": fn_result["binding"]["fingerprint"],
    }
    if fn_result.get("manifest") is not None:
        record["manifest"] = fn_result["manifest"]
    if replay_bundle is not None:
        record["replay_bundle"] = replay_bundle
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


def lookup_checked_evidence(
    store_dir,
    key_info,
    *,
    required_proof_scope,
    required_strategy=None,
    required_profile_id=None,
    required_profile_config_fp=None,
    required_target_id=None,
    required_qualified_name=None,
    required_assumptions=None,
    required_progress_premises=None,
):
    """Validate and return immutable checked evidence or (None, miss_reason).

    Fails closed on any missing, symlinked, corrupt, tampered, stale,
    wrong-scope, wrong-strategy, cross-profile/configuration, cross-target,
    altered-premise, wrong-theorem, or non-passing record.
    """
    if required_proof_scope not in VALID_PROOF_SCOPES:
        return None, f"unknown required_proof_scope: {required_proof_scope!r}"
    if required_strategy is not None and required_strategy not in VALID_STRATEGIES:
        return None, f"unknown required_strategy: {required_strategy!r}"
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

    if required_strategy is not None and record.get("strategy") != required_strategy:
        return None, f"cross-strategy receipt mismatch: stored {record.get('strategy')!r}, need {required_strategy!r}"
    if required_profile_id is not None and record.get("profile_id") != required_profile_id:
        return None, f"cross-profile receipt mismatch: stored {record.get('profile_id')!r}, need {required_profile_id!r}"
    if required_profile_config_fp is not None and record.get("profile_configuration_fingerprint") != required_profile_config_fp:
        return None, "cross-configuration receipt mismatch: profile configuration digest differs"
    if required_target_id is not None and record.get("target_id") != required_target_id:
        return None, f"cross-target receipt mismatch: stored {record.get('target_id')!r}, need {required_target_id!r}"
    if required_qualified_name is not None and record.get("qualified_name") != required_qualified_name:
        return None, (
            f"cross-target qualified_name mismatch: stored {record.get('qualified_name')!r}, "
            f"need {required_qualified_name!r}"
        )
    if required_assumptions is not None and sorted(record.get("assumptions", [])) != sorted(set(required_assumptions)):
        return None, "stored external assumptions differ from required unit assumptions"
    if required_progress_premises is not None and sorted(record.get("progress_premises", [])) != sorted(set(required_progress_premises)):
        return None, "stored fairness/progress premises differ from required unit premises"

    embedded_replay = record.get("replay_bundle")
    if embedded_replay is not None:
        if not isinstance(embedded_replay, dict):
            return None, "corrupt embedded replay bundle"
        rb_sha = embedded_replay.get("target_replay_sha256")
        rb_body = {k: v for k, v in embedded_replay.items() if k != "target_replay_sha256"}
        if type(rb_sha) is not str or canonical_digest(rb_body) != rb_sha:
            return None, "embedded replay bundle digest mismatch (tampered)"

    try:
        _validate_storable_result(record, required_proof_scope)
        if any(not record.get(k) for k in ("target_id", "qualified_name", "language", "obligations")):
            return None, "missing stored target or obligations"
    except (EvidenceStoreError, AttributeError, TypeError, KeyError) as error:
        return None, f"incomplete stored evidence: {error}"

    return {**record, "evidence_path": str(path)}, None
