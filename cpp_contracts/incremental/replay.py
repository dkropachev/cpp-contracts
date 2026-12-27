"""Complete replay bundle packaging and independent two-phase replay verification (#186).

Source correspondence (source mappings, contracts, configurations, dependencies,
and toolchain/build identity) is checked strictly separately from model/proof
validity (elaboration, dual-kernel receipts, MIR verdicts, counterevidence, and
evidence-store integrity). Incomplete coverage or unverified premises never
produce a whole-driver success verdict.
"""

import json
from pathlib import Path
import re

from cpp_contracts.shared.schema import canonical_digest

from .keys import (
    VALID_STRATEGIES,
    _extract_model_evidence,
    build_dependency_graph,
    compute_theorem_digest,
    extract_unit_progress_premises,
    normalize_progress_premises,
    normalize_strategy_inputs,
)
from .store import VALID_PROOF_SCOPES, lookup_checked_evidence

REPLAY_SCHEMA_VERSION = 1
REPLAY_BUNDLE_KIND = "verification-replay-bundle"
REPLAY_REPORT_KIND = "replay-verification-report"
EQUIVALENCE_REPORT_KIND = "incremental-equivalence-report"
HEX64_RE = re.compile(r"[0-9a-f]{64}")
VALID_OUTCOMES = frozenset({"proved", "conditional", "violated", "unproved", "unsupported", "tool-error"})


class ReplayError(ValueError):
    """Malformed, tampered, missing, or inconsistent replay bundle or input."""


def _is_hex64(value):
    return isinstance(value, str) and HEX64_RE.fullmatch(value) is not None


def _extract_kernel_logs(fn_item):
    checks = fn_item.get("checks") if isinstance(fn_item.get("checks"), dict) else {}
    sc = checks.get("source_contract") if isinstance(checks.get("source_contract"), dict) else {}
    sc_kernel = checks.get("source_contract_kernel") if isinstance(checks.get("source_contract_kernel"), dict) else {}
    mir = checks.get("ir_to_rattle_mir") if isinstance(checks.get("ir_to_rattle_mir"), dict) else {}
    action = checks.get("backend_action_graph") if isinstance(checks.get("backend_action_graph"), dict) else {}
    extra_kernels = {}
    for name, data in sorted(checks.items()):
        if name.startswith("kernel:") and isinstance(data, dict):
            extra_kernels[name] = {
                "status": data.get("status"),
                "log_sha256": data.get("log_sha256"),
                "exit_code": data.get("exit_code"),
            }
    counter = fn_item.get("counterevidence")
    counter_summary = None
    if isinstance(counter, dict):
        c_checks = counter.get("checks") if isinstance(counter.get("checks"), dict) else {}
        counter_summary = {
            "status": counter.get("status"),
            "arguments": counter.get("arguments"),
            "elaboration_status": (c_checks.get("elaboration") or {}).get("status"),
            "elaboration_log_sha256": (c_checks.get("elaboration") or {}).get("log_sha256"),
            "kernels_status": (c_checks.get("kernels") or {}).get("status"),
            "kernels_log_sha256": (c_checks.get("kernels") or {}).get("log_sha256"),
        }
    return {
        "source_contract": {
            "status": sc.get("status"),
            "log_sha256": sc.get("log_sha256"),
        },
        "source_contract_kernel": {
            "status": sc_kernel.get("status"),
            "log_sha256": sc_kernel.get("log_sha256"),
        },
        "extra_kernels": extra_kernels,
        "ir_to_rattle_mir": {
            "status": mir.get("status"),
            "log_sha256": mir.get("log_sha256"),
            "retained_artifacts": mir.get("retained_artifacts"),
        },
        "backend_action_graph": {
            "status": action.get("status"),
            "selected_verdict": action.get("selected_verdict"),
            "log_sha256": action.get("log_sha256"),
        },
        "counterevidence": counter_summary,
    }


def _kernel_logs_match_store(klog, stored_record):
    expected = _extract_kernel_logs(stored_record)
    for section in ("source_contract", "source_contract_kernel", "extra_kernels", "ir_to_rattle_mir", "backend_action_graph"):
        if klog.get(section) != expected.get(section):
            return False, section
    return True, None


def build_target_replay_record(
    *,
    profile_id,
    profile_configuration,
    unit_mapping,
    fn_item,
    key_info,
    strategy,
    proof_scope,
    assumptions,
    progress_premises,
    dependency_edges,
):
    """Build a self-contained, integrity-signed per-target replay record for the evidence store."""
    payload = {
        "schema_version": REPLAY_SCHEMA_VERSION,
        "strategy": strategy,
        "proof_scope": proof_scope,
        "profile_id": profile_id,
        "profile_configuration_fingerprint": canonical_digest(profile_configuration),
        "target_id": fn_item["target_id"],
        "qualified_name": fn_item["qualified_name"],
        "source_mapping": unit_mapping,
        "proof_input_key": key_info["key"],
        "theorem_digest": key_info["theorem_digest"],
        "generated_inputs": fn_item.get("generated_inputs", {}),
        "obligations": fn_item.get("obligations", {}),
        "assumptions": sorted(set(assumptions)),
        "progress": {
            "status": "unproved",
            "discharged_by_safety": False,
            "premises": sorted(set(progress_premises)),
        },
        "kernel_logs": _extract_kernel_logs(fn_item),
        "dependency_edges": list(dependency_edges),
    }
    payload["target_replay_sha256"] = canonical_digest(payload)
    return payload


def build_replay_bundle(
    report,
    *,
    strategy,
    inputs=None,
    dependency_graph=None,
    progress_premises=None,
    selection=None,
):
    """Package a complete, self-contained verification replay bundle for independent checking."""
    if strategy not in VALID_STRATEGIES:
        raise ReplayError(f"unknown verification strategy: {strategy!r}")
    proof_scope = report.get("proof_scope")
    if proof_scope not in VALID_PROOF_SCOPES:
        raise ReplayError(f"unknown proof_scope: {proof_scope!r}")

    language = report.get("language") or (inputs.get("language") if isinstance(inputs, dict) else "cpp")
    global_premises, per_target_premises = normalize_progress_premises(progress_premises)
    if isinstance(report.get("progress"), dict):
        for p in report["progress"].get("premises", ()):
            if isinstance(p, str) and p.strip():
                global_premises = sorted(set(global_premises) | {p.strip()})
        if isinstance(report["progress"].get("per_target_premises"), dict):
            for tid_k, p_list in report["progress"]["per_target_premises"].items():
                if isinstance(p_list, (list, tuple)):
                    per_target_premises[tid_k] = sorted(
                        set(per_target_premises.get(tid_k, ())) | {str(x).strip() for x in p_list if str(x).strip()}
                    )

    units_by_pt = {}
    profiles_input_by_id = {}
    if isinstance(inputs, dict):
        for p in inputs.get("profiles", []):
            pid = p["id"]
            profiles_input_by_id[pid] = p
            for u in p.get("units", []):
                units_by_pt[(pid, u["target_id"])] = u

    dep_graph = dependency_graph
    if dep_graph is None and isinstance(inputs, dict) and "profiles" in inputs:
        dep_graph = build_dependency_graph(inputs)
    if dep_graph is None:
        dep_graph = {"schema_version": 1, "language": language, "profiles": {}}

    source_profiles = {}
    proof_inputs_targets = {}
    assumptions_per_target = {}
    premises_per_target = {}
    kernel_logs = {}
    verdicts = {}

    declared_profiles = []
    examined_profiles = []
    unexamined_profiles = []
    total_targets = 0
    ready_targets = 0
    pending_targets = 0
    incomplete_profiles = []

    for p_rep in report.get("profiles", []):
        pid = p_rep["id"]
        declared_profiles.append(pid)
        if p_rep["status"] in {"checked", "extracted"}:
            examined_profiles.append(pid)
        else:
            unexamined_profiles.append(pid)
        p_in = profiles_input_by_id.get(pid, {})
        p_config = p_rep.get("configuration") if isinstance(p_rep.get("configuration"), dict) else p_in.get("configuration", {})
        p_cfg_fp = canonical_digest(p_config)
        p_graph = dep_graph.get("profiles", {}).get(pid, {})
        if p_rep["status"] == "checked" and p_graph and not p_graph.get("graph_complete", True):
            incomplete_profiles.append(pid)

        target_mappings = {}
        sel_keys = ((selection or {}).get("profiles", {}).get(pid, {})).get("proof_input_keys", {})
        for fn in p_rep.get("functions", []):
            total_targets += 1
            tid = fn["target_id"]
            pt_key = f"{pid}={tid}"
            ann = fn.get("annotation_status", "pending")
            if ann == "ready":
                ready_targets += 1
            else:
                pending_targets += 1

            binding = fn.get("binding") if isinstance(fn.get("binding"), dict) else {}
            unit = units_by_pt.get((pid, tid), {})
            freshness = unit.get("freshness") if isinstance(unit.get("freshness"), dict) else binding.get("freshness", {})
            key_info = sel_keys.get(tid, {})

            fn_assumptions = sorted(
                set(binding.get("external_assumptions", [])) | set(unit.get("assumptions", []))
            )
            fn_premises = sorted(
                set(global_premises)
                | set(per_target_premises.get(tid, ()))
                | set(binding.get("progress_premises", []))
                | set(key_info.get("progress_premises", []))
                | (set(extract_unit_progress_premises(unit)) if unit else set())
            )
            assumptions_per_target[pt_key] = fn_assumptions
            premises_per_target[pt_key] = fn_premises

            source_fp = freshness.get("source_fingerprint") or binding.get("source_fingerprint")
            contract_fp = freshness.get("contract_fingerprint") or binding.get("contract_fingerprint")
            ir_fp = freshness.get("ir_fingerprint") or binding.get("ir_fingerprint")
            dep_fp = freshness.get("dependency_fingerprint") or binding.get("dependency_fingerprint")
            comp_fp = freshness.get("compiler_fingerprint")
            fe_fp = freshness.get("frontend_fingerprint")
            source_receipt = unit.get("source_receipt") or binding.get("source_receipt") or {}

            target_mappings[tid] = {
                "target_id": tid,
                "qualified_name": fn.get("qualified_name"),
                "source": fn.get("source"),
                "source_fingerprint": source_fp,
                "contract_fingerprint": contract_fp,
                "ir_fingerprint": ir_fp,
                "dependency_fingerprint": dep_fp,
                "compiler_fingerprint": comp_fp,
                "frontend_fingerprint": fe_fp,
                "source_receipt": source_receipt,
                "macro_template_fingerprint": key_info.get("macro_template_fingerprint"),
                "model_fingerprint": key_info.get("model_fingerprint"),
            }
            proof_inputs_targets[pt_key] = {
                "proof_input_key": fn.get("proof_input_key") or key_info.get("key") or binding.get("proof_input_key"),
                "theorem_digest": key_info.get("theorem_digest"),
                "binding_fingerprint": binding.get("fingerprint"),
                "obligations": fn.get("obligations", {}),
                "generated_inputs": fn.get("generated_inputs", {}),
                "manifest": fn.get("manifest"),
            }
            kernel_logs[pt_key] = _extract_kernel_logs(fn)
            counter = fn.get("counterevidence") if isinstance(fn.get("counterevidence"), dict) else None
            verdicts[pt_key] = {
                "profile_id": pid,
                "target_id": tid,
                "qualified_name": fn.get("qualified_name"),
                "annotation_status": ann,
                "outcome": fn.get("outcome"),
                "reason": fn.get("reason"),
                "reused": bool(fn.get("reused", False)),
                "cache_status": fn.get("cache_status", "fresh"),
                "proof_input_key": proof_inputs_targets[pt_key]["proof_input_key"],
                "theorem_digest": proof_inputs_targets[pt_key]["theorem_digest"],
                "assumptions": fn_assumptions,
                "progress_premises": fn_premises,
                "counterevidence_arguments": counter.get("arguments") if counter else None,
                "counterevidence_status": counter.get("status") if counter else None,
            }

        source_profiles[pid] = {
            "id": pid,
            "status": p_rep["status"],
            "input_fingerprint": p_in.get("input_fingerprint"),
            "configuration": p_config,
            "configuration_fingerprint": p_cfg_fp,
            "targets": target_mappings,
        }

    all_passing = (
        proof_scope == "full"
        and total_targets > 0
        and pending_targets == 0
        and not unexamined_profiles
        and not incomplete_profiles
        and all(v["outcome"] in {"proved", "conditional"} for v in verdicts.values())
    )

    source_root = (inputs or {}).get("source_root") if isinstance(inputs, dict) else None
    source_rev = report.get("source_revision") or ((inputs or {}).get("source_revision") if isinstance(inputs, dict) else None)
    source_dirty = report.get("source_dirty") if "source_dirty" in report else ((inputs or {}).get("source_dirty") if isinstance(inputs, dict) else None)

    bundle = {
        "schema_version": REPLAY_SCHEMA_VERSION,
        "kind": REPLAY_BUNDLE_KIND,
        "strategy": strategy,
        "language": language,
        "proof_scope": proof_scope,
        "report_kind": report.get("kind"),
        "report_status": report.get("status"),
        "inputs_fingerprint": report.get("inputs_fingerprint"),
        "source_mappings": {
            "source_root": source_root,
            "source_revision": source_rev,
            "source_dirty": source_dirty,
            "profiles": source_profiles,
        },
        "proof_inputs": {
            "targets": proof_inputs_targets,
        },
        "build_identity": {
            "backend": report.get("backend"),
            "toolchain": (inputs or {}).get("toolchain") if isinstance(inputs, dict) else None,
            "frontend": (inputs or {}).get("frontend") if isinstance(inputs, dict) else None,
            "tools": report.get("tools"),
            "verifier": report.get("verifier"),
            "strategy_identity": report.get("strategy"),
        },
        "assumptions": {
            "trusted_components": list(report.get("trusted_components", ())),
            "external_assumptions": sorted(set(report.get("external_assumptions", ()))),
            "per_target": assumptions_per_target,
        },
        "progress": {
            "status": "unproved",
            "discharged_by_safety": False,
            "premises": sorted(set(global_premises)),
            "per_target_premises": premises_per_target,
        },
        "kernel_logs": kernel_logs,
        "dependency_edges": dep_graph,
        "coverage": {
            "declared_profiles": declared_profiles,
            "examined_profiles": examined_profiles,
            "unexamined_profiles": unexamined_profiles,
            "total_targets": total_targets,
            "ready_targets": ready_targets,
            "pending_targets": pending_targets,
            "incomplete_profiles": sorted(set(incomplete_profiles)),
            "complete": all_passing,
        },
        "verdicts": verdicts,
        "cost_telemetry": report.get("incremental"),
    }
    bundle["bundle_sha256"] = canonical_digest(bundle)
    return bundle


def _validate_bundle_integrity(bundle):
    if type(bundle) is not dict:
        raise ReplayError("replay bundle must be a JSON object")
    if bundle.get("schema_version") != REPLAY_SCHEMA_VERSION or bundle.get("kind") != REPLAY_BUNDLE_KIND:
        raise ReplayError("unsupported replay bundle kind or schema_version")
    expected_sha = bundle.get("bundle_sha256")
    body = {k: v for k, v in bundle.items() if k != "bundle_sha256"}
    if not _is_hex64(expected_sha) or canonical_digest(body) != expected_sha:
        raise ReplayError("replay bundle integrity digest mismatch (tampered)")
    return bundle


def load_replay_bundle(path):
    """Load a verification-replay-bundle from a file path or verification run directory."""
    raw = Path(path)
    if raw.is_symlink():
        raise ReplayError("refusing symlinked replay bundle path")
    if not raw.exists():
        raise ReplayError(f"replay bundle path does not exist: {raw}")
    if raw.is_dir():
        candidates = (raw / "replay-bundle.json", raw / "proofs/replay-bundle.json")
        chosen = None
        for cand in candidates:
            if cand.is_symlink():
                raise ReplayError(f"refusing symlinked replay bundle file: {cand}")
            if cand.is_file():
                chosen = cand
                break
        if chosen is None:
            raise ReplayError(f"no replay-bundle.json found in directory: {raw}")
        raw = chosen
    elif not raw.is_file():
        raise ReplayError(f"replay bundle path is not a regular file: {raw}")
    try:
        data = json.loads(raw.read_text())
    except Exception as error:
        raise ReplayError(f"corrupt JSON in replay bundle: {error}") from error
    if type(data) is not dict:
        raise ReplayError("replay bundle must be a JSON object")
    return data


def _check_dependency_graph_consistency(dep_edges):
    errors = []
    incomplete_closures = []
    if not isinstance(dep_edges, dict) or not isinstance(dep_edges.get("profiles"), dict):
        return ["missing or malformed dependency_edges"], []
    for pid, p_graph in sorted(dep_edges["profiles"].items()):
        if not isinstance(p_graph, dict):
            errors.append(f"profile {pid}: malformed dependency graph")
            continue
        if p_graph.get("status") != "extracted":
            continue
        forward = p_graph.get("forward")
        reverse = p_graph.get("reverse")
        if not isinstance(forward, dict) or not isinstance(reverse, dict):
            errors.append(f"profile {pid}: missing forward/reverse dependency maps")
            incomplete_closures.append(pid)
            continue
        for caller, edges in forward.items():
            if not isinstance(edges, list):
                errors.append(f"profile {pid}: malformed edge list for {caller}")
                continue
            for edge in edges:
                callee = edge.get("target_id") if isinstance(edge, dict) else None
                if not callee or caller not in reverse.get(callee, ()):
                    errors.append(f"profile {pid}: forward edge {caller} -> {callee} missing from reverse map")
        if not p_graph.get("graph_complete", False):
            incomplete_closures.append(pid)
        if p_graph.get("unknown_callees") or p_graph.get("missing_dependency_edges") or p_graph.get("incomplete_units"):
            if pid not in incomplete_closures:
                incomplete_closures.append(pid)
    return errors, sorted(set(incomplete_closures))


def _normalize_fresh_inputs(fresh_inputs, *, strategy, strategy_identity=None):
    if fresh_inputs is None:
        return None
    if isinstance(fresh_inputs, dict) and fresh_inputs.get("kind") == "shared-verification-input":
        return fresh_inputs
    if isinstance(fresh_inputs, dict) and "ir" in fresh_inputs and "contracts" in fresh_inputs:
        ir = fresh_inputs["ir"]
        contracts = fresh_inputs["contracts"]
        joined = {(entry["profile_id"], entry["target_id"]): entry for entry in contracts.get("contracts", [])}
        return normalize_strategy_inputs(
            ir, contracts, joined, strategy_name=strategy, strategy_identity=strategy_identity
        )
    if isinstance(fresh_inputs, dict) and "profiles" in fresh_inputs and all("units" in p for p in fresh_inputs["profiles"]):
        return fresh_inputs
    raise ReplayError("fresh_inputs must be a shared-verification-input bundle, normalized bundle, or {'ir', 'contracts'}")


def verify_replay_bundle(
    bundle,
    *,
    fresh_inputs=None,
    fresh_extract_fn=None,
    evidence_store=None,
    expected_strategy=None,
    expected_proof_scope=None,
    expected_profile_configs=None,
    expected_progress_premises=None,
    replay_checker=None,
):
    """Independently check a replay bundle with separate source-correspondence and model/proof-validity phases.

    Fails closed on tampered digests, missing/corrupt store records, cross-configuration,
    cross-strategy, or cross-target swaps, altered fairness/progress premises, source or
    toolchain drift, missing kernel obligations, or overclaimed verdicts on incomplete coverage.
    """
    integrity_errors = []
    if type(bundle) is not dict:
        integrity_errors.append("replay bundle must be a JSON object")
        return {
            "schema_version": REPLAY_SCHEMA_VERSION,
            "kind": REPLAY_REPORT_KIND,
            "status": "failed",
            "integrity": {"status": "failed", "errors": integrity_errors},
            "source_correspondence": {"status": "failed", "checked_targets": 0, "mismatches": [], "incomplete_closures": []},
            "model_proof_validity": {"status": "failed", "checked_targets": 0, "store_verified": 0, "errors": []},
            "progress": {"status": "unproved", "discharged_by_safety": False, "premises": []},
        }

    if bundle.get("schema_version") != REPLAY_SCHEMA_VERSION or bundle.get("kind") != REPLAY_BUNDLE_KIND:
        integrity_errors.append("unsupported replay bundle kind or schema_version")
    expected_sha = bundle.get("bundle_sha256")
    body = {k: v for k, v in bundle.items() if k != "bundle_sha256"}
    if not _is_hex64(expected_sha) or canonical_digest(body) != expected_sha:
        integrity_errors.append("replay bundle integrity digest mismatch (tampered)")

    strategy = bundle.get("strategy")
    proof_scope = bundle.get("proof_scope")
    if strategy not in VALID_STRATEGIES:
        integrity_errors.append(f"invalid strategy in replay bundle: {strategy!r}")
    if proof_scope not in VALID_PROOF_SCOPES:
        integrity_errors.append(f"invalid proof_scope in replay bundle: {proof_scope!r}")

    if integrity_errors:
        return {
            "schema_version": REPLAY_SCHEMA_VERSION,
            "kind": REPLAY_REPORT_KIND,
            "status": "failed",
            "bundle_sha256": expected_sha if isinstance(expected_sha, str) else None,
            "strategy": strategy,
            "language": bundle.get("language"),
            "proof_scope": proof_scope,
            "integrity": {"status": "failed", "errors": integrity_errors},
            "source_correspondence": {"status": "failed", "checked_targets": 0, "mismatches": [], "incomplete_closures": []},
            "model_proof_validity": {"status": "failed", "checked_targets": 0, "store_verified": 0, "errors": []},
            "progress": {"status": "unproved", "discharged_by_safety": False, "premises": []},
        }

    # --- Phase 1: Source correspondence (strictly independent of model/proof checks) ---
    corr_mismatches = []
    if expected_strategy is not None and strategy != expected_strategy:
        corr_mismatches.append(f"strategy mismatch: bundle has {strategy!r}, expected {expected_strategy!r}")
    if expected_proof_scope is not None and proof_scope != expected_proof_scope:
        corr_mismatches.append(f"proof_scope mismatch: bundle has {proof_scope!r}, expected {expected_proof_scope!r}")

    progress = bundle.get("progress")
    if not isinstance(progress, dict) or progress.get("discharged_by_safety") is not False:
        corr_mismatches.append("progress record missing or illegally claims discharged_by_safety=True")

    source_mappings = bundle.get("source_mappings")
    source_profiles = source_mappings.get("profiles") if isinstance(source_mappings, dict) else None
    if not isinstance(source_profiles, dict):
        corr_mismatches.append("missing source_mappings.profiles")
        source_profiles = {}

    verdicts = bundle.get("verdicts") if isinstance(bundle.get("verdicts"), dict) else {}
    proof_inputs = (bundle.get("proof_inputs") or {}).get("targets", {})
    kernel_logs = bundle.get("kernel_logs") if isinstance(bundle.get("kernel_logs"), dict) else {}
    coverage = bundle.get("coverage") if isinstance(bundle.get("coverage"), dict) else {}

    if expected_profile_configs is not None:
        for pid, expected_cfg in expected_profile_configs.items():
            p_map = source_profiles.get(pid)
            if p_map is None:
                corr_mismatches.append(f"expected profile {pid!r} missing from replay bundle")
            else:
                expected_fp = expected_cfg if _is_hex64(expected_cfg) else canonical_digest(expected_cfg)
                if p_map.get("configuration_fingerprint") != expected_fp:
                    corr_mismatches.append(f"cross-configuration mismatch for profile {pid!r}")

    if expected_progress_premises is not None:
        exp_global, exp_per_target = normalize_progress_premises(expected_progress_premises)
        bundle_global = sorted(set((progress or {}).get("premises", ())))
        if bundle_global != exp_global:
            corr_mismatches.append(
                f"global fairness/progress premises mismatch: bundle has {bundle_global!r}, expected {exp_global!r}"
            )
        bundle_pt = (progress or {}).get("per_target_premises", {})
        seen_tids = set()
        for pt_key, v in sorted(verdicts.items()):
            tid = v.get("target_id")
            seen_tids.add(tid)
            expected_for_target = sorted(set(exp_global) | set(exp_per_target.get(tid, ())))
            if sorted(set(bundle_pt.get(pt_key, ()))) != expected_for_target:
                corr_mismatches.append(f"fairness/progress premises mismatch for {pt_key}")
            if sorted(set(v.get("progress_premises", ()))) != expected_for_target:
                corr_mismatches.append(f"verdict fairness/progress premises mismatch for {pt_key}")
        for tid in sorted(exp_per_target):
            if tid not in seen_tids:
                corr_mismatches.append(f"expected progress premises for target {tid!r} missing from replay bundle")

    dep_errors, incomplete_closures = _check_dependency_graph_consistency(bundle.get("dependency_edges"))
    corr_mismatches.extend(dep_errors)

    # Reconcile coverage against source_mappings and verdicts (regardless of fresh_inputs)
    actual_declared = set(source_profiles.keys())
    actual_examined = {
        pid for pid, p in source_profiles.items() if isinstance(p, dict) and p.get("status") in {"checked", "extracted"}
    }
    actual_unexamined = actual_declared - actual_examined
    expected_pt_keys = {
        f"{pid}={tid}"
        for pid, p in source_profiles.items()
        if isinstance(p, dict)
        for tid in (p.get("targets") or {})
    }
    source_target_by_pt = {
        f"{pid}={tid}": (pid, tid, b_t)
        for pid, p in source_profiles.items()
        if isinstance(p, dict)
        for tid, b_t in (p.get("targets") or {}).items()
    }
    if set(coverage.get("declared_profiles", ())) != actual_declared:
        corr_mismatches.append("coverage.declared_profiles does not match source_mappings.profiles")
    if set(coverage.get("examined_profiles", ())) != actual_examined:
        corr_mismatches.append("coverage.examined_profiles does not match source_mappings profile statuses")
    if set(coverage.get("unexamined_profiles", ())) != actual_unexamined:
        corr_mismatches.append("coverage.unexamined_profiles does not match source_mappings profile statuses")
    if set(verdicts.keys()) != expected_pt_keys:
        corr_mismatches.append(
            f"verdict target set does not match source_mappings: "
            f"missing={sorted(expected_pt_keys - set(verdicts))}, extra={sorted(set(verdicts) - expected_pt_keys)}"
        )
    # Reconcile every pt_key against (pid, tid, qualified_name) in source_mappings
    for pt_key, (rec_pid, rec_tid, b_t) in sorted(source_target_by_pt.items()):
        if not isinstance(b_t, dict) or b_t.get("target_id") != rec_tid:
            corr_mismatches.append(f"{pt_key}: source_mappings target_id mismatch")
            continue
        v_row = verdicts.get(pt_key)
        if isinstance(v_row, dict):
            if v_row.get("profile_id") != rec_pid:
                corr_mismatches.append(f"{pt_key}: verdict profile_id differs from source_mappings ({rec_pid!r})")
            if v_row.get("target_id") != rec_tid:
                corr_mismatches.append(f"{pt_key}: verdict target_id differs from source_mappings ({rec_tid!r})")
            if v_row.get("qualified_name") != b_t.get("qualified_name"):
                corr_mismatches.append(f"{pt_key}: verdict qualified_name differs from source_mappings")

    # Unconditionally reconcile progress and assumptions sections against verdicts
    bundle_global_premises = sorted(set((progress or {}).get("premises", ()))) if isinstance(progress, dict) else []
    bundle_pt_premises = (progress or {}).get("per_target_premises") if isinstance(progress, dict) else None
    if not isinstance(bundle_pt_premises, dict) or set(bundle_pt_premises.keys()) != expected_pt_keys:
        corr_mismatches.append("progress.per_target_premises keys do not match source_mappings targets")
    bundle_assumptions = bundle.get("assumptions") if isinstance(bundle.get("assumptions"), dict) else {}
    bundle_pt_assumptions = bundle_assumptions.get("per_target")
    bundle_ext_assumptions = sorted(set(bundle_assumptions.get("external_assumptions", ())))
    if not isinstance(bundle_pt_assumptions, dict) or set(bundle_pt_assumptions.keys()) != expected_pt_keys:
        corr_mismatches.append("assumptions.per_target keys do not match source_mappings targets")
    union_verdict_assumptions = set()
    for pt_key, v_row in sorted(verdicts.items()):
        if not isinstance(v_row, dict):
            continue
        v_premises = sorted(set(v_row.get("progress_premises", ())))
        if not set(bundle_global_premises) <= set(v_premises):
            corr_mismatches.append(f"{pt_key}: verdict progress_premises missing global progress.premises")
        if isinstance(bundle_pt_premises, dict) and pt_key in bundle_pt_premises:
            if sorted(set(bundle_pt_premises[pt_key])) != v_premises:
                corr_mismatches.append(f"{pt_key}: progress.per_target_premises differs from verdict progress_premises")
        v_assumptions = sorted(set(v_row.get("assumptions", ())))
        union_verdict_assumptions.update(v_assumptions)
        if isinstance(bundle_pt_assumptions, dict) and pt_key in bundle_pt_assumptions:
            if sorted(set(bundle_pt_assumptions[pt_key])) != v_assumptions:
                corr_mismatches.append(f"{pt_key}: assumptions.per_target differs from verdict assumptions")
    if verdicts and sorted(union_verdict_assumptions) != bundle_ext_assumptions:
        corr_mismatches.append("assumptions.external_assumptions differs from union of per-target verdict assumptions")

    actual_total = len(verdicts)
    actual_ready = sum(1 for v in verdicts.values() if isinstance(v, dict) and v.get("annotation_status") == "ready")
    actual_pending = actual_total - actual_ready
    if coverage.get("total_targets") != actual_total:
        corr_mismatches.append(f"coverage.total_targets ({coverage.get('total_targets')}) != verdicts ({actual_total})")
    if coverage.get("ready_targets") != actual_ready:
        corr_mismatches.append(f"coverage.ready_targets ({coverage.get('ready_targets')}) != verdicts ({actual_ready})")
    if coverage.get("pending_targets") != actual_pending:
        corr_mismatches.append(f"coverage.pending_targets ({coverage.get('pending_targets')}) != verdicts ({actual_pending})")

    resolved_fresh = None
    bundle_build = bundle.get("build_identity") if isinstance(bundle.get("build_identity"), dict) else {}
    bundle_strat_id = bundle_build.get("strategy_identity")
    if fresh_extract_fn is not None:
        resolved_fresh = _normalize_fresh_inputs(
            fresh_extract_fn(), strategy=strategy, strategy_identity=bundle_strat_id
        )
    elif fresh_inputs is not None:
        resolved_fresh = _normalize_fresh_inputs(
            fresh_inputs, strategy=strategy, strategy_identity=bundle_strat_id
        )

    checked_source_targets = 0
    fresh_expected_theorems = {}
    if resolved_fresh is not None:
        if resolved_fresh.get("toolchain") != bundle_build.get("toolchain"):
            corr_mismatches.append("toolchain identity drifted from fresh source")
        if resolved_fresh.get("frontend") != bundle_build.get("frontend"):
            corr_mismatches.append("frontend/compiler identity drifted from fresh source")

        fresh_graph = build_dependency_graph(resolved_fresh)
        fresh_profiles = {p["id"]: p for p in resolved_fresh["profiles"]}
        if set(fresh_profiles) != set(source_profiles):
            corr_mismatches.append(
                f"profile set drift: bundle={sorted(source_profiles)}, fresh={sorted(fresh_profiles)}"
            )
        for pid, fresh_p in sorted(fresh_profiles.items()):
            b_p = source_profiles.get(pid)
            if b_p is None:
                continue
            fresh_cfg_fp = canonical_digest(fresh_p.get("configuration", {}))
            if b_p.get("configuration_fingerprint") != fresh_cfg_fp:
                corr_mismatches.append(f"profile {pid}: configuration_fingerprint drifted from fresh source")
            if fresh_p.get("input_fingerprint") and b_p.get("input_fingerprint") != fresh_p.get("input_fingerprint"):
                corr_mismatches.append(f"profile {pid}: input_fingerprint drifted from fresh source")
            b_targets = b_p.get("targets", {})
            fresh_units = {u["target_id"]: u for u in fresh_p.get("units", [])}
            if set(fresh_units) != set(b_targets):
                corr_mismatches.append(f"profile {pid}: target set drifted from fresh source")
            for tid, unit in sorted(fresh_units.items()):
                checked_source_targets += 1
                pt_key = f"{pid}={tid}"
                b_t = b_targets.get(tid)
                if b_t is None:
                    continue
                if b_t.get("qualified_name") != unit.get("qualified_name"):
                    corr_mismatches.append(f"{pt_key}: qualified_name drifted from fresh source")
                freshness = unit.get("freshness", {})
                for field in (
                    "source_fingerprint",
                    "contract_fingerprint",
                    "ir_fingerprint",
                    "dependency_fingerprint",
                ):
                    if b_t.get(field) != freshness.get(field):
                        corr_mismatches.append(f"{pt_key}: {field} drifted from fresh source")
                for field in ("compiler_fingerprint", "frontend_fingerprint"):
                    if (b_t.get(field) is not None or freshness.get(field) is not None) and (
                        b_t.get(field) != freshness.get(field)
                    ):
                        corr_mismatches.append(f"{pt_key}: {field} drifted from fresh source")
                if b_t.get("source_receipt") != unit.get("source_receipt"):
                    corr_mismatches.append(f"{pt_key}: source_receipt drifted from fresh source")
                verdict_row = verdicts.get(pt_key, {})
                if sorted(verdict_row.get("assumptions", [])) != sorted(set(unit.get("assumptions", []))):
                    corr_mismatches.append(f"{pt_key}: assumptions drifted from fresh source")
                fresh_premises = extract_unit_progress_premises(unit)
                if fresh_premises and not set(fresh_premises) <= set(verdict_row.get("progress_premises", [])):
                    corr_mismatches.append(f"{pt_key}: fairness/progress premises drifted from fresh source")
                _, model_fp = _extract_model_evidence(unit, strategy_identity=bundle_strat_id)
                fresh_expected_theorems[pt_key] = compute_theorem_digest(
                    target_id=tid,
                    profile_id=pid,
                    strategy=strategy,
                    ir_fingerprint=freshness["ir_fingerprint"],
                    contract_fingerprint=freshness["contract_fingerprint"],
                    semantics=resolved_fresh["semantics"],
                    proof_scope=proof_scope,
                    assumptions=sorted(set(unit.get("assumptions", []))),
                    progress_premises=sorted(set(verdict_row.get("progress_premises", []))),
                    model_fingerprint=model_fp,
                )
            f_pg = fresh_graph["profiles"].get(pid, {})
            b_pg = (bundle.get("dependency_edges") or {}).get("profiles", {}).get(pid, {})
            if f_pg.get("forward") != b_pg.get("forward"):
                corr_mismatches.append(f"profile {pid}: dependency edges drifted from fresh source")
    else:
        for pid, b_p in sorted(source_profiles.items()):
            for tid, b_t in sorted((b_p.get("targets") or {}).items()):
                checked_source_targets += 1
                for field in ("source_fingerprint", "contract_fingerprint", "ir_fingerprint", "dependency_fingerprint"):
                    if not _is_hex64(b_t.get(field)):
                        corr_mismatches.append(f"{pid}={tid}: missing or invalid {field}")

    effective_unexamined = sorted(actual_unexamined | set(coverage.get("unexamined_profiles", ())))
    effective_pending = max(actual_pending, int(coverage.get("pending_targets", 0)))
    if corr_mismatches:
        corr_status = "failed"
    elif incomplete_closures or effective_unexamined or effective_pending > 0:
        corr_status = "incomplete"
    else:
        corr_status = "checked"

    # --- Phase 2: Model & proof validity (strictly independent of source correspondence) ---
    proof_errors = []
    if set(verdicts.keys()) != expected_pt_keys:
        proof_errors.append("verdicts set does not match source_mappings target set")
    checked_proof_targets = 0
    store_verified = 0
    any_non_passing = False
    any_conditional = False
    any_assumptions = bool(bundle_ext_assumptions)

    for pt_key, v in sorted(verdicts.items()):
        checked_proof_targets += 1
        outcome = v.get("outcome")
        ann = v.get("annotation_status")
        if outcome not in VALID_OUTCOMES:
            proof_errors.append(f"{pt_key}: invalid outcome {outcome!r}")
            continue
        if ann not in {"pending", "ready"}:
            proof_errors.append(f"{pt_key}: invalid annotation_status {ann!r}")
            continue
        if ann == "pending" and outcome in {"proved", "conditional"}:
            proof_errors.append(f"{pt_key}: pending annotation cannot claim passing outcome {outcome!r}")
            continue

        mapped = source_target_by_pt.get(pt_key)
        if mapped is None or not isinstance(mapped[2], dict):
            proof_errors.append(f"{pt_key}: missing source_mappings entry for verdict")
            continue
        rec_pid, rec_tid, b_t = mapped
        rec_qname = b_t.get("qualified_name")
        if v.get("profile_id") != rec_pid or v.get("target_id") != rec_tid or v.get("qualified_name") != rec_qname:
            proof_errors.append(f"{pt_key}: verdict target identity differs from source_mappings")

        klog = kernel_logs.get(pt_key) if isinstance(kernel_logs.get(pt_key), dict) else {}
        pinput = proof_inputs.get(pt_key) if isinstance(proof_inputs.get(pt_key), dict) else {}
        fn_assumptions = sorted(set(v.get("assumptions", [])))
        fn_premises = sorted(set(v.get("progress_premises", [])))
        if outcome == "conditional":
            any_conditional = True
        if fn_assumptions:
            any_assumptions = True
        if isinstance(bundle_pt_assumptions, dict) and pt_key in bundle_pt_assumptions:
            if sorted(set(bundle_pt_assumptions[pt_key])) != fn_assumptions:
                proof_errors.append(f"{pt_key}: assumptions.per_target differs from verdict assumptions")
            if bundle_pt_assumptions[pt_key]:
                any_assumptions = True

        if pinput.get("proof_input_key") != v.get("proof_input_key"):
            proof_errors.append(f"{pt_key}: proof_inputs.proof_input_key differs from verdict.proof_input_key")
        if pinput.get("theorem_digest") != v.get("theorem_digest"):
            proof_errors.append(f"{pt_key}: proof_inputs.theorem_digest differs from verdict.theorem_digest")
        if pt_key in fresh_expected_theorems:
            expected_td = fresh_expected_theorems[pt_key]
            if v.get("theorem_digest") != expected_td or pinput.get("theorem_digest") != expected_td:
                proof_errors.append(f"{pt_key}: theorem_digest does not match recomputed digest from fresh inputs")

        if outcome in {"proved", "conditional"}:
            if proof_scope != "full":
                proof_errors.append(f"{pt_key}: non-full proof_scope {proof_scope!r} cannot claim {outcome!r}")
            if fn_assumptions and outcome == "proved":
                proof_errors.append(f"{pt_key}: target with external assumptions must be 'conditional', not 'proved'")
            if (klog.get("source_contract") or {}).get("status") != "checked":
                proof_errors.append(f"{pt_key}: missing checked source_contract elaboration")
            sck = klog.get("source_contract_kernel") or {}
            if sck.get("status") != "checked" or not _is_hex64(sck.get("log_sha256")):
                proof_errors.append(f"{pt_key}: missing checked source_contract_kernel receipt/digest")
            extra_k = klog.get("extra_kernels") if isinstance(klog.get("extra_kernels"), dict) else {}
            for kname, kdata in sorted(extra_k.items()):
                if not isinstance(kdata, dict) or kdata.get("status") != "checked" or not _is_hex64(kdata.get("log_sha256")):
                    proof_errors.append(f"{pt_key}: missing checked extra kernel receipt {kname!r}")
            manifest = pinput.get("manifest")
            if isinstance(manifest, dict):
                for idx, obl in enumerate(manifest.get("source_contracts") or ()):
                    if idx == 0:
                        continue
                    cname = "kernel:" + obl
                    cdata = extra_k.get(cname)
                    if not isinstance(cdata, dict) or cdata.get("status") != "checked" or not _is_hex64(cdata.get("log_sha256")):
                        proof_errors.append(f"{pt_key}: missing checked extra_kernels receipt for manifest obligation {obl!r}")
            mir = klog.get("ir_to_rattle_mir") or {}
            bag = klog.get("backend_action_graph") or {}
            retained = mir.get("retained_artifacts")
            if (
                mir.get("status") != "checked"
                or bag.get("status") != "checked"
                or not bag.get("selected_verdict")
                or not isinstance(retained, dict)
                or set(retained) != {"checked-artifacts/checked" + ext for ext in ("", ".verdict", ".theorem")}
                or any(not _is_hex64(d) for d in retained.values())
                or retained["checked-artifacts/checked"] != retained["checked-artifacts/checked.verdict"]
            ):
                proof_errors.append(f"{pt_key}: missing checked MIR verdict or retained artifacts")
        elif outcome == "violated":
            any_non_passing = True
            ce = klog.get("counterevidence")
            if (
                not isinstance(ce, dict)
                or ce.get("status") != "checked"
                or ce.get("elaboration_status") != "checked"
                or ce.get("kernels_status") != "checked"
                or not _is_hex64(ce.get("elaboration_log_sha256"))
                or not _is_hex64(ce.get("kernels_log_sha256"))
                or type(ce.get("arguments")) is not list
                or v.get("counterevidence_status") != "checked"
                or canonical_digest(ce["arguments"]) != canonical_digest(v.get("counterevidence_arguments"))
            ):
                proof_errors.append(f"{pt_key}: violated outcome lacks checked counterevidence")
        else:
            any_non_passing = True

        # Cross-verify against immutable evidence store when provided (always using reconciled source_mappings identity)
        if evidence_store is not None and (v.get("reused") or outcome in {"proved", "conditional"}):
            p_cfg_fp = (source_profiles.get(rec_pid) or {}).get("configuration_fingerprint")
            pik = pinput.get("proof_input_key")
            td = pinput.get("theorem_digest")
            if not pik or not td:
                proof_errors.append(f"{pt_key}: missing proof_input_key or theorem_digest for store cross-check")
            else:
                hit, miss_reason = lookup_checked_evidence(
                    evidence_store,
                    {"key": pik, "theorem_digest": td},
                    required_proof_scope=proof_scope,
                    required_strategy=strategy,
                    required_profile_id=rec_pid,
                    required_profile_config_fp=p_cfg_fp,
                    required_target_id=rec_tid,
                    required_qualified_name=rec_qname,
                    required_assumptions=fn_assumptions,
                    required_progress_premises=fn_premises,
                )
                if hit is None:
                    proof_errors.append(f"{pt_key}: evidence store verification failed: {miss_reason}")
                else:
                    store_verified += 1
                    if hit.get("target_id") != rec_tid or hit.get("qualified_name") != rec_qname:
                        proof_errors.append(f"{pt_key}: evidence store target identity differs from source_mappings")
                    if hit.get("outcome") != outcome:
                        proof_errors.append(
                            f"{pt_key}: evidence store outcome {hit.get('outcome')!r} differs from bundle outcome {outcome!r}"
                        )
                    logs_ok, diff_section = _kernel_logs_match_store(klog, hit)
                    if not logs_ok:
                        proof_errors.append(
                            f"{pt_key}: kernel_logs.{diff_section} differs from checked evidence store record"
                        )
                    hit_rb = hit.get("replay_bundle")
                    if isinstance(hit_rb, dict) and isinstance(hit_rb.get("source_mapping"), dict):
                        sm = hit_rb["source_mapping"]
                        for sm_field in (
                            "source_fingerprint",
                            "contract_fingerprint",
                            "ir_fingerprint",
                            "dependency_fingerprint",
                            "source_receipt",
                        ):
                            if sm.get(sm_field) != b_t.get(sm_field):
                                proof_errors.append(
                                    f"{pt_key}: evidence store source_mapping.{sm_field} differs from bundle source_mappings"
                                )

        # Optional active independent replay checker callback
        if replay_checker is not None:
            replayed = replay_checker(
                v.get("profile_id"),
                v.get("target_id"),
                {
                    "verdict": v,
                    "proof_input": pinput,
                    "kernel_logs": klog,
                    "source_mapping": (source_profiles.get(v.get("profile_id"), {}).get("targets", {})).get(v.get("target_id")),
                },
            )
            if not isinstance(replayed, dict):
                proof_errors.append(f"{pt_key}: active replay_checker returned non-dict result")
            elif replayed.get("outcome") != outcome:
                proof_errors.append(
                    f"{pt_key}: active replay outcome {replayed.get('outcome')!r} differs from recorded {outcome!r}"
                )

    # Incomplete coverage MUST block a whole-driver passing verdict (proved OR conditional)
    report_status = bundle.get("report_status")
    coverage_incomplete = bool(
        effective_unexamined
        or effective_pending > 0
        or incomplete_closures
        or any_non_passing
        or checked_proof_targets == 0
    )
    if coverage_incomplete and report_status in {"proved", "conditional"}:
        proof_errors.append(
            f"incomplete coverage or non-passing target illegally claimed whole-driver status {report_status!r}"
        )
    if report_status == "proved" and (any_conditional or any_assumptions):
        proof_errors.append(
            "whole-driver report_status 'proved' is invalid when any target is conditional or has external assumptions"
        )
    if coverage_incomplete and coverage.get("complete") is True:
        proof_errors.append("coverage.complete cannot be True when coverage is incomplete or targets failed")
    if proof_scope != "full" and report_status in {"proved", "conditional"}:
        proof_errors.append(f"non-full proof_scope {proof_scope!r} cannot claim report_status {report_status!r}")

    if proof_errors:
        proof_status = "failed"
    elif coverage_incomplete or proof_scope != "full":
        proof_status = "incomplete"
    else:
        proof_status = "checked"

    if corr_status == "failed" or proof_status == "failed":
        overall = "failed"
    elif corr_status == "incomplete" or proof_status == "incomplete":
        overall = "incomplete"
    else:
        overall = "passed"

    return {
        "schema_version": REPLAY_SCHEMA_VERSION,
        "kind": REPLAY_REPORT_KIND,
        "status": overall,
        "bundle_sha256": expected_sha,
        "strategy": strategy,
        "language": bundle.get("language"),
        "proof_scope": proof_scope,
        "report_status": report_status,
        "integrity": {"status": "checked", "errors": []},
        "source_correspondence": {
            "status": corr_status,
            "checked_targets": checked_source_targets,
            "fresh_inputs_compared": resolved_fresh is not None,
            "mismatches": corr_mismatches,
            "incomplete_closures": incomplete_closures,
        },
        "model_proof_validity": {
            "status": proof_status,
            "checked_targets": checked_proof_targets,
            "store_verified": store_verified,
            "errors": proof_errors,
        },
        "coverage": coverage,
        "progress": {
            "status": "unproved",
            "discharged_by_safety": False,
            "premises": sorted(set((progress or {}).get("premises", ()))),
        },
        "limits": [
            "source correspondence and model/proof validity are checked independently",
            "safety verification never discharges progress (discharged_by_safety=False)",
            "incomplete coverage or unexamined profiles block a whole-driver passed verdict",
        ],
    }


def _coerce_bundle(item):
    if isinstance(item, (str, Path)):
        return _validate_bundle_integrity(load_replay_bundle(item))
    if isinstance(item, dict):
        if item.get("kind") == REPLAY_BUNDLE_KIND:
            return _validate_bundle_integrity(item)
        if item.get("kind") in {"shared-verification-report", "checked-verification", "source-contract-assessment"}:
            strategy = (item.get("incremental") or {}).get("strategy") or (
                "shared" if item.get("kind") == "shared-verification-report" else "scalar"
            )
            return build_replay_bundle(item, strategy=strategy)
    raise ReplayError("expected a replay bundle, verification report, or run directory path")


def compare_clean_and_incremental(clean_item, incremental_item):
    """Verify exact equivalence between a clean run and an incremental run.

    Checks bundle integrity, coverage, report status, per-claim verdicts,
    annotation states, theorem digests, proof input keys, assumptions,
    fairness/progress premises, and counterexamples.
    """
    clean = _coerce_bundle(clean_item)
    inc = _coerce_bundle(incremental_item)

    discrepancies = []
    coverage_match = True
    verdicts_match = True
    premises_match = True
    counterexamples_match = True

    for field in ("strategy", "language", "proof_scope", "report_status"):
        if clean.get(field) != inc.get(field):
            discrepancies.append(f"{field} differs: clean={clean.get(field)!r}, incremental={inc.get(field)!r}")
            verdicts_match = False

    if (clean.get("inputs_fingerprint") is not None or inc.get("inputs_fingerprint") is not None) and (
        clean.get("inputs_fingerprint") != inc.get("inputs_fingerprint")
    ):
        discrepancies.append("inputs_fingerprint differs between clean and incremental runs")
        coverage_match = False

    c_cov = clean.get("coverage") or {}
    i_cov = inc.get("coverage") or {}
    for field in (
        "declared_profiles",
        "examined_profiles",
        "unexamined_profiles",
        "total_targets",
        "ready_targets",
        "pending_targets",
        "incomplete_profiles",
        "complete",
    ):
        if c_cov.get(field) != i_cov.get(field):
            discrepancies.append(f"coverage.{field} differs: clean={c_cov.get(field)!r}, incremental={i_cov.get(field)!r}")
            coverage_match = False

    c_prog = clean.get("progress") or {}
    i_prog = inc.get("progress") or {}
    if sorted(c_prog.get("premises", ())) != sorted(i_prog.get("premises", ())):
        discrepancies.append(
            f"global progress premises differ: clean={c_prog.get('premises')!r}, incremental={i_prog.get('premises')!r}"
        )
        premises_match = False

    c_verdicts = clean.get("verdicts") or {}
    i_verdicts = inc.get("verdicts") or {}
    if set(c_verdicts) != set(i_verdicts):
        discrepancies.append(
            f"target verdict keys differ: clean={sorted(c_verdicts)}, incremental={sorted(i_verdicts)}"
        )
        coverage_match = False
        verdicts_match = False

    compared = 0
    for pt_key in sorted(set(c_verdicts) & set(i_verdicts)):
        compared += 1
        cv = c_verdicts[pt_key]
        iv = i_verdicts[pt_key]
        if cv.get("outcome") != iv.get("outcome"):
            discrepancies.append(f"{pt_key}: outcome differs: clean={cv.get('outcome')!r}, incremental={iv.get('outcome')!r}")
            verdicts_match = False
        if cv.get("annotation_status") != iv.get("annotation_status"):
            discrepancies.append(
                f"{pt_key}: annotation_status differs: clean={cv.get('annotation_status')!r}, incremental={iv.get('annotation_status')!r}"
            )
            coverage_match = False
        if (cv.get("theorem_digest") is not None or iv.get("theorem_digest") is not None) and (
            cv.get("theorem_digest") != iv.get("theorem_digest")
        ):
            discrepancies.append(f"{pt_key}: theorem_digest differs between clean and incremental runs")
            verdicts_match = False
        if (cv.get("proof_input_key") is not None or iv.get("proof_input_key") is not None) and (
            cv.get("proof_input_key") != iv.get("proof_input_key")
        ):
            discrepancies.append(f"{pt_key}: proof_input_key differs between clean and incremental runs")
            verdicts_match = False
        if sorted(cv.get("assumptions", ())) != sorted(iv.get("assumptions", ())):
            discrepancies.append(
                f"{pt_key}: assumptions differ: clean={cv.get('assumptions')!r}, incremental={iv.get('assumptions')!r}"
            )
            premises_match = False
        if sorted(cv.get("progress_premises", ())) != sorted(iv.get("progress_premises", ())):
            discrepancies.append(
                f"{pt_key}: progress premises differ: clean={cv.get('progress_premises')!r}, incremental={iv.get('progress_premises')!r}"
            )
            premises_match = False
        if (
            cv.get("counterevidence_arguments") != iv.get("counterevidence_arguments")
            or cv.get("counterevidence_status") != iv.get("counterevidence_status")
        ):
            discrepancies.append(
                f"{pt_key}: counterevidence differs: clean=({cv.get('counterevidence_status')}, {cv.get('counterevidence_arguments')}), "
                f"incremental=({iv.get('counterevidence_status')}, {iv.get('counterevidence_arguments')})"
            )
            counterexamples_match = False

    equivalent = not discrepancies
    return {
        "schema_version": REPLAY_SCHEMA_VERSION,
        "kind": EQUIVALENCE_REPORT_KIND,
        "equivalent": equivalent,
        "status": "equivalent" if equivalent else "mismatch",
        "clean_status": clean.get("report_status"),
        "incremental_status": inc.get("report_status"),
        "compared_targets": compared,
        "coverage_match": coverage_match,
        "verdicts_match": verdicts_match,
        "premises_match": premises_match,
        "counterexamples_match": counterexamples_match,
        "discrepancies": discrepancies,
    }


def render_replay_text(report):
    """Render a concise human-readable summary of a replay verification report."""
    lines = [
        f"Replay verification: {report.get('status')}",
        f"  strategy: {report.get('strategy')}, language: {report.get('language')}, scope: {report.get('proof_scope')}",
        f"  integrity: {(report.get('integrity') or {}).get('status')}",
    ]
    sc = report.get("source_correspondence") or {}
    lines.append(
        f"  source correspondence: {sc.get('status')} "
        f"(targets={sc.get('checked_targets', 0)}, fresh_compared={sc.get('fresh_inputs_compared', False)})"
    )
    for item in sc.get("mismatches", ()):
        lines.append(f"    correspondence mismatch: {item}")
    for pid in sc.get("incomplete_closures", ()):
        lines.append(f"    incomplete dependency closure: {pid}")
    mp = report.get("model_proof_validity") or {}
    lines.append(
        f"  model/proof validity: {mp.get('status')} "
        f"(targets={mp.get('checked_targets', 0)}, store_verified={mp.get('store_verified', 0)})"
    )
    for err in mp.get("errors", ()):
        lines.append(f"    proof validity error: {err}")
    prog = report.get("progress") or {}
    lines.append(
        f"  progress: {prog.get('status', 'unproved')} "
        f"(discharged_by_safety={prog.get('discharged_by_safety')})"
    )
    eq = report.get("equivalence")
    if isinstance(eq, dict):
        lines.append(
            f"  clean-vs-incremental equivalence: {eq.get('status')} "
            f"(compared={eq.get('compared_targets', 0)})"
        )
        for disc in eq.get("discrepancies", ()):
            lines.append(f"    discrepancy: {disc}")
    return "\n".join(lines) + "\n"
