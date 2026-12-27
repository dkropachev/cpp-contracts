"""Bounded concurrent multi-strategy incremental verifier with checked evidence reuse and telemetry (#49, #186)."""

from contextlib import nullcontext
from concurrent.futures import ThreadPoolExecutor, as_completed
import copy
from dataclasses import asdict
import json
from pathlib import Path
import resource
import time

from cpp_contracts.shared.scalar import (
    SharedUnsupported,
    generate_counterexample_from_unit,
    generate_from_unit,
)
from cpp_contracts.shared.schema import (
    REPORT_KIND,
    SCHEMA_VERSION,
    SEMANTICS,
    canonical_digest,
    validate_shared_input,
    validate_shared_report,
)
from cpp_contracts.shared.verify import (
    SharedVerificationError,
    _extract_tool_identity,
    _local_call_proofs,
    _provenance,
    _shared_status,
    _stage_summary,
    shared_verifier_identity,
)

from .keys import (
    VALID_STRATEGIES,
    normalize_progress_premises,
    normalize_strategy_inputs,
    select_affected_contracts,
)
from .replay import build_replay_bundle, build_target_replay_record
from .store import lookup_checked_evidence, store_checked_evidence


def _canonical_source_evidence(stage_ref):
    """Extract path-independent identity and content digests from a source_evidence stage reference."""
    if stage_ref is None:
        return None
    result = {
        "stage": stage_ref.get("stage"),
        "identity": stage_ref.get("identity"),
        "ir_fingerprint": stage_ref.get("ir_fingerprint"),
        "snapshot_sha256": (stage_ref.get("snapshot") or {}).get("sha256"),
    }
    if stage_ref.get("extractor_evidence"):
        result["extractor_evidence"] = {
            kind: ref.get("sha256")
            for kind, ref in sorted(stage_ref["extractor_evidence"].items())
        }
    return result


def _peak_rss_kib():
    self_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    child_rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return max(self_rss, child_rss)


def _load_previous_index(previous_index):
    if isinstance(previous_index, (str, Path)):
        p = Path(previous_index)
        if not p.is_symlink() and p.is_file():
            try:
                loaded = json.loads(p.read_text())
                if (
                    isinstance(loaded, dict)
                    and loaded.get("kind") == "incremental-verification-index"
                    and loaded.get("schema_version") == 1
                ):
                    return loaded
            except Exception:
                return None
    elif isinstance(previous_index, dict):
        if (
            previous_index.get("kind") == "incremental-verification-index"
            and previous_index.get("schema_version") == 1
        ):
            return previous_index
    return None


def _build_index(bundle, selection, report):
    profiles = {}
    outcome_by_pt = {}
    sc_status_by_pt = {}
    for p in report["profiles"]:
        for fn in p["functions"]:
            key = (p["id"], fn["target_id"])
            outcome_by_pt[key] = fn["outcome"]
            sc_status_by_pt[key] = (
                (fn.get("evidence_stages") or {}).get("source_contract", {}).get("status")
            )
    for profile in bundle["profiles"]:
        pid = profile["id"]
        sel = selection["profiles"][pid]
        units_map = {}
        for unit in profile["units"]:
            tid = unit["target_id"]
            key_info = sel["proof_input_keys"].get(tid, {})
            units_map[tid] = {
                "target_id": tid,
                "qualified_name": unit["qualified_name"],
                "proof_input_key": key_info.get("key"),
                "base_key": key_info.get("base_key"),
                "theorem_digest": key_info.get("theorem_digest"),
                "source_fingerprint": unit["freshness"]["source_fingerprint"],
                "contract_fingerprint": unit["freshness"]["contract_fingerprint"],
                "ir_fingerprint": unit["freshness"]["ir_fingerprint"],
                "dependency_fingerprint": unit["freshness"]["dependency_fingerprint"],
                "macro_template_fingerprint": key_info.get("macro_template_fingerprint"),
                "model_fingerprint": key_info.get("model_fingerprint"),
                "assumptions": key_info.get("assumptions", unit["assumptions"]),
                "progress_premises": key_info.get("progress_premises", []),
                "outcome": outcome_by_pt.get((pid, tid), "unproved"),
                "source_contract_status": sc_status_by_pt.get((pid, tid)),
            }
        profiles[pid] = {
            "status": profile["status"],
            "input_fingerprint": profile.get("input_fingerprint"),
            "configuration_fingerprint": canonical_digest(profile["configuration"]),
            "units": units_map,
        }
    return {
        "schema_version": 1,
        "kind": "incremental-verification-index",
        "language": bundle["language"],
        "strategy": selection.get("strategy", "shared"),
        "progress_premises": selection.get("progress_premises", []),
        "global_env_fingerprint": selection["global_env_fingerprint"],
        "dependency_graph": selection["dependency_graph"],
        "profiles": profiles,
    }


def _count_item_obligations(item, proof_scope):
    manifest = item.get("manifest")
    if isinstance(manifest, dict) and isinstance(manifest.get("source_contracts"), (list, tuple)):
        base = max(1, len(manifest["source_contracts"]))
    else:
        base = 1
    return base + (1 if proof_scope == "full" else 0)


def _infer_run_mode(prev_idx, cache_hits, cache_misses):
    if prev_idx is None:
        return "cold"
    if cache_hits > 0 and cache_misses == 0:
        return "warm"
    return "incremental"


def _build_incremental_telemetry(
    *,
    strategy,
    prev_idx,
    selection,
    max_workers,
    cache_hits,
    cache_misses,
    stored_count,
    skipped_non_ready_or_unsupported,
    reused_targets,
    reproved_targets,
    miss_reasons,
    selected_obligations,
    reused_obligations,
    extraction_wall,
    selection_wall,
    proof_wall,
    total_wall,
):
    total_units = sum(
        len(p_sel["selected_targets"]) + len(p_sel["reusable_candidates"])
        for p_sel in selection["profiles"].values()
        if p_sel["status"] == "extracted"
    )
    selected_count = sum(
        len(p_sel["selected_targets"])
        for p_sel in selection["profiles"].values()
        if p_sel["status"] == "extracted"
    )
    widened_by_profile = {
        pid: list(p_sel.get("widened_reasons", ()))
        for pid, p_sel in selection["profiles"].items()
        if p_sel.get("widened_reasons")
    }
    all_widened_reasons = sorted({r for reasons in widened_by_profile.values() for r in reasons})
    peak_kib = _peak_rss_kib()
    run_mode = _infer_run_mode(prev_idx, cache_hits, cache_misses)

    return {
        "strategy": strategy,
        "run_mode": run_mode,
        "max_workers": max_workers,
        "selection_coverage": {
            "total_units": total_units,
            "selected_count": selected_count,
            "reused_count": cache_hits,
            "reproved_count": cache_misses,
            "selected_obligations": selected_obligations,
            "reused_obligations": reused_obligations,
            "skipped_non_ready_or_unsupported": skipped_non_ready_or_unsupported,
            "broadened_profiles": sorted(
                pid for pid, p_sel in selection["profiles"].items() if p_sel["broadened_to_full"]
            ),
            "incomplete_graph_profiles": sorted(
                pid
                for pid, p_sel in selection["profiles"].items()
                if p_sel["status"] == "extracted" and not p_sel["graph_complete"]
            ),
            "widened_reasons": widened_by_profile,
            "all_widened_reasons": all_widened_reasons,
        },
        "selection": {
            pid: {
                "status": p_sel["status"],
                "broadened_to_full": p_sel["broadened_to_full"],
                "broaden_reason": p_sel["broaden_reason"],
                "widened_reasons": list(p_sel.get("widened_reasons", ())),
                "graph_complete": p_sel["graph_complete"],
                "unknown_callees": list(p_sel.get("unknown_callees", ())),
                "missing_dependency_edges": list(p_sel.get("missing_dependency_edges", ())),
                "coverage_status": (
                    "unexamined"
                    if p_sel["status"] != "extracted"
                    else (
                        "complete"
                        if p_sel["graph_complete"]
                        else "broadened-full" if p_sel["broadened_to_full"] else "incomplete"
                    )
                ),
                "total_units": len(p_sel["selected_targets"]) + len(p_sel["reusable_candidates"]),
                "selected_count": len(p_sel["selected_targets"]),
                "reusable_count": len(p_sel["reusable_candidates"]),
                "directly_changed": p_sel["directly_changed"],
                "affected_callers": p_sel["affected_callers"],
                "selected_targets": p_sel["selected_targets"],
                "reusable_candidates": p_sel["reusable_candidates"],
            }
            for pid, p_sel in selection["profiles"].items()
        },
        "cache": {
            "hits": cache_hits,
            "misses": cache_misses,
            "stored": stored_count,
            "reused_targets": reused_targets,
            "reproved_targets": reproved_targets,
            "miss_reasons": miss_reasons,
        },
        "metrics": {
            "extraction_wall_seconds": round(extraction_wall, 4),
            "selection_wall_seconds": round(selection_wall, 4),
            "proof_wall_seconds": round(proof_wall, 4),
            "total_wall_seconds": round(total_wall, 4),
            "peak_rss_kib": peak_kib,
            "peak_rss_mb": round(peak_kib / 1024.0, 2),
            "worker_concurrency": max_workers,
            "selected_obligations": selected_obligations,
            "reused_obligations": reused_obligations,
            "evidence_hits": cache_hits,
            "evidence_misses": cache_misses,
        },
    }


def _strategy_stage_summary(fn, contract, checks, proof_scope, source_receipt):
    extraction_status = fn.get("extraction_status", "extracted")
    closure_status = fn.get("closure_status", "incomplete")
    if extraction_status != "extracted":
        s2m_status = extraction_status
    elif closure_status != "extracted":
        s2m_status = closure_status
    else:
        s2m_status = "checked"

    sc = checks.get("source_contract")
    sc_kernel = checks.get("source_contract_kernel")
    extra_kernels = {k: v for k, v in checks.items() if k.startswith("kernel:")}
    if sc is None:
        sc_status = "not-run"
    elif sc["status"] != "checked":
        sc_status = sc["status"]
    elif sc_kernel is None:
        sc_status = "unproved"
    elif sc_kernel["status"] != "checked":
        sc_status = sc_kernel["status"]
    elif any(not isinstance(v, dict) or v.get("status") != "checked" for v in extra_kernels.values()):
        statuses = {v.get("status") for v in extra_kernels.values() if isinstance(v, dict)}
        sc_status = "tool-error" if "tool-error" in statuses else "unproved"
    else:
        sc_status = "checked"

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
            "language": "cpp",
            "closure_status": closure_status,
            "receipt": source_receipt,
        },
        "source_contract": {
            "status": sc_status,
            "elaboration": sc["status"] if sc else None,
            "kernels": sc_status if sc and sc["status"] == "checked" else (sc_kernel["status"] if sc_kernel else None),
            "contract_fingerprint": contract.get("contract_fingerprint"),
            "kernel_log_sha256": sc_kernel.get("log_sha256") if sc_kernel else None,
            "extra_kernel_digests": {
                k: v.get("log_sha256") for k, v in sorted(extra_kernels.items()) if isinstance(v, dict)
            },
        },
        "ir_to_rattle_mir": {
            "status": mir_status,
            "mir_check": mir["status"] if mir else None,
            "action_graph": graph["status"] if graph else None,
            "retained_artifacts": mir.get("retained_artifacts") if mir else None,
            "selected_verdict": graph.get("selected_verdict") if graph else None,
        },
    }


def verify_incremental(
    extract_fn,
    toolchain_lock,
    output_directory,
    tools,
    *,
    evidence_store,
    previous_index=None,
    max_workers=2,
    proof_scope="full",
    counterexamples=None,
    allow_modular_summary_reuse=False,
    checked_compositions=None,
    strategy="shared",
    progress_premises=None,
):
    """Run conservative affected-contract verification with bounded concurrency and immutable reuse."""
    from cpp_contracts.verification.backend import backend_identity, rattle_build_file
    from cpp_contracts.verification.check import ProofTools, _fresh_dependency_cache, snapshot

    if type(max_workers) is not int or not (1 <= max_workers <= 16):
        raise SharedVerificationError("max_workers must be an integer between 1 and 16")
    if proof_scope not in {"full", "source-contracts"}:
        raise SharedVerificationError("unknown proof_scope: " + str(proof_scope))
    if strategy not in VALID_STRATEGIES:
        raise SharedVerificationError("unknown verification strategy: " + str(strategy))
    if type(tools) is not ProofTools or tools.timeout < 1:
        raise SharedVerificationError("verification requires a concrete ProofTools driver with positive timeout")

    directory = Path(output_directory).resolve()
    if directory.exists():
        raise SharedVerificationError("output directory must be fresh")
    raw_store = Path(evidence_store)
    if raw_store.is_symlink():
        raise SharedVerificationError("evidence_store must not be a symlink")
    store_resolved = raw_store.resolve()
    if store_resolved == directory or store_resolved.is_relative_to(directory) or directory.is_relative_to(store_resolved):
        raise SharedVerificationError("evidence_store must be separate from output_directory")
    directory.mkdir(parents=True)

    global_premises, per_target_premises = normalize_progress_premises(progress_premises)
    t_total_start = time.monotonic()
    verifier_before = shared_verifier_identity()

    t_ext_start = time.monotonic()
    bundle = validate_shared_input(extract_fn())
    extraction_wall = time.monotonic() - t_ext_start
    inputs_fingerprint = canonical_digest(bundle)
    (directory / "shared-input.json").write_text(json.dumps(bundle, indent=2) + "\n")

    lock = json.loads(Path(toolchain_lock).read_text())
    tool_identity, tool_error = _extract_tool_identity(tools, lock, proof_scope)
    backend_cfg = backend_identity(tools.backend)

    prev_idx = _load_previous_index(previous_index)

    t_sel_start = time.monotonic()
    selection = select_affected_contracts(
        bundle,
        prev_idx,
        tool_identity=tool_identity,
        verifier_identity=verifier_before,
        proof_scope=proof_scope,
        strategy=strategy,
        progress_premises={"__global__": global_premises, **per_target_premises},
        allow_modular_summary_reuse=allow_modular_summary_reuse,
        checked_compositions=checked_compositions,
    )
    selection_wall = time.monotonic() - t_sel_start

    cache_hits = 0
    cache_misses = 0
    selected_obligations = 0
    reused_obligations = 0
    skipped_non_ready_or_unsupported = 0
    miss_reasons = {}
    reused_targets = []
    reproved_targets = []
    pending_stores = []
    leaves, callers = [], []
    by_profile = {}
    profile_cfg_fps = {p["id"]: canonical_digest(p["configuration"]) for p in bundle["profiles"]}
    profile_configs = {p["id"]: p["configuration"] for p in bundle["profiles"]}

    progress_record = (
        {
            "status": "unproved",
            "discharged_by_safety": False,
            "premises": list(global_premises),
            **({"per_target_premises": dict(per_target_premises)} if per_target_premises else {}),
        }
        if (global_premises or per_target_premises)
        else "no bounded-safety, termination or eventual-completion claims are inferred"
    )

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
            "reused evidence is immutable and strictly bound to versioned proof_input_key",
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
            "immutable evidence store digest verification",
        ],
        "external_assumptions": sorted({
            assumption
            for profile in bundle["profiles"]
            for unit in profile["units"]
            for assumption in unit["assumptions"]
        }),
        "progress": progress_record,
        "inputs_fingerprint": inputs_fingerprint,
        "verifier": verifier_before,
        "backend": backend_cfg,
        "tools": tool_identity,
        "profiles": [],
    }
    if tool_error:
        report["tool_error"] = tool_error

    for profile in bundle["profiles"]:
        pid = profile["id"]
        p_sel = selection["profiles"][pid]
        p_result = {
            "id": pid,
            "status": "checked" if profile["status"] == "extracted" else profile["status"],
            "reason": profile["reason"],
            "configuration": profile["configuration"],
            "functions": [],
        }
        report["profiles"].append(p_result)
        by_profile[pid] = {}
        reusable_set = set(p_sel["reusable_candidates"])

        for unit in profile["units"]:
            tid = unit["target_id"]
            key_info = p_sel["proof_input_keys"][tid]
            binding = _provenance(bundle, profile, unit, tool_identity, verifier_before)
            binding.pop("fingerprint")
            binding["proof_input_key"] = key_info["key"]
            binding["strategy"] = strategy
            binding["progress_premises"] = key_info["progress_premises"]
            binding["fingerprint"] = canonical_digest(binding)
            item = {
                "target_id": tid,
                "qualified_name": unit["qualified_name"],
                "language": unit["language"],
                "source": unit["source"]["begin"],
                "annotation_status": unit["contract"]["status"],
                "binding": binding,
                "proof_input_key": key_info["key"],
                "cache_status": "miss",
                "reused": False,
                "outcome": "unproved",
                "checks": {},
                "evidence_stages": _stage_summary(unit, {}, proof_scope),
            }
            p_result["functions"].append(item)
            by_profile[pid][tid] = item

            if tool_error:
                item.update(outcome="tool-error", reason="proof tool unavailable or invalid: " + tool_error)
                continue
            if unit["contract"]["status"] != "ready":
                skipped_non_ready_or_unsupported += 1
                item["reason"] = "contract is pending"
                continue
            if unit["extraction_status"] != "extracted":
                skipped_non_ready_or_unsupported += 1
                item.update(
                    outcome="unsupported",
                    reason=unit["unsupported_reason"] or "function body extraction is " + unit["extraction_status"],
                )
                continue
            if unit["closure_status"] != "extracted":
                skipped_non_ready_or_unsupported += 1
                item.update(outcome="unsupported", reason="dependency closure is " + unit["closure_status"])
                continue

            group = callers if unit["source_receipt"].get("expanded_calls") else leaves
            group.append((pid, unit, key_info, binding, item, tid in reusable_set))

    def _prepare(group):
        nonlocal cache_hits, cache_misses, selected_obligations, reused_obligations, skipped_non_ready_or_unsupported
        work_items = []
        for pid, unit, key_info, binding, item, reusable in group:
            tid = unit["target_id"]
            p_sel = selection["profiles"][pid]
            if unit["source_receipt"].get("expanded_calls"):
                proofs = _local_call_proofs(unit, by_profile[pid], proof_scope)
                if not proofs:
                    skipped_non_ready_or_unsupported += 1
                    item.update(outcome="unsupported", reason="callee proof unavailable in this profile")
                    continue
                binding.pop("fingerprint")
                binding["callee_proofs"] = proofs
                binding["fingerprint"] = canonical_digest(binding)
            if reusable:
                cached, miss_reason = lookup_checked_evidence(
                    evidence_store,
                    key_info,
                    required_proof_scope=proof_scope,
                    required_strategy=strategy,
                    required_profile_id=pid,
                    required_profile_config_fp=profile_cfg_fps[pid],
                    required_target_id=tid,
                    required_qualified_name=unit["qualified_name"],
                    required_assumptions=binding["external_assumptions"],
                    required_progress_premises=key_info["progress_premises"],
                )
                if cached is not None and (
                    cached["target_id"] != tid
                    or cached["qualified_name"] != unit["qualified_name"]
                    or cached["language"] != unit["language"]
                    or cached["evidence_stages"]["source_to_model"]["receipt"] != unit["source_receipt"]
                    or (
                        proof_scope == "full"
                        and cached["outcome"] != ("conditional" if binding["external_assumptions"] else "proved")
                    )
                ):
                    cached, miss_reason = None, "stored identity or assumption grade differs from the selected unit"
                if cached is not None:
                    cache_hits += 1
                    reused_targets.append([pid, tid])
                    item.update(
                        outcome=cached["outcome"],
                        checks=cached["checks"],
                        evidence_stages=cached["evidence_stages"],
                        obligations=cached["obligations"],
                        cache_status="hit",
                        reused=True,
                        reused_evidence_path=cached["evidence_path"],
                    )
                    reused_obligations += _count_item_obligations(item, proof_scope)
                    continue
                miss_reasons[f"{pid}={tid}"] = miss_reason
            else:
                miss_reasons[f"{pid}={tid}"] = (
                    p_sel["broaden_reason"] if p_sel["broadened_to_full"] else "selected as changed or affected caller"
                )

            cache_misses += 1
            reproved_targets.append([pid, tid])
            work_items.append((pid, unit, key_info, binding, item))
        return work_items

    def _run_one(pid, unit, key_info, binding, item):
        project = directory / binding["fingerprint"]
        try:
            generate_from_unit(unit, project, tools.rattle_root, tools.antt_root,
                               callee_proofs=binding.get("callee_proofs"))
            (project / "BUILD.bazel").write_text(rattle_build_file(tools.backend))
        except SharedUnsupported as error:
            item.update(outcome="unsupported", reason=str(error))
            return None

        (project / "binding.json").write_text(json.dumps(binding, indent=2) + "\n")
        check_result = tools.check(project, proof_scope=proof_scope)
        item.update(check_result)
        if item["outcome"] == "proved" and binding["external_assumptions"]:
            item["outcome"] = "conditional"

        item["evidence_stages"] = _stage_summary(unit, item["checks"], proof_scope)
        witness = (counterexamples or {}).get(unit["target_id"])
        if (
            witness is not None
            and item["outcome"] == "unproved"
            # A checked source component still has an unproved executable.
            and item["evidence_stages"]["source_contract"]["status"] != "checked"
            and (proof_scope == "source-contracts" or item["checks"]["ir_to_rattle_mir"]["status"] == "checked")
        ):
            evidence_project = generate_counterexample_from_unit(unit, project, witness, tools.antt_root)
            evidence = tools.check_counterexample(evidence_project)
            if item["generated_inputs"] != snapshot(project, proof_scope=proof_scope):
                raise SharedVerificationError("generated inputs changed during counterexample checking")
            item["counterevidence"] = {"arguments": witness, **evidence}
            if evidence["status"] == "checked":
                item["outcome"] = "violated"

        item["obligations"] = {
            "source_contract": str(project / "antt/src/Lib.antt"),
            "ir_to_rattle_mir": str(project / "src/main.rt") if (project / "src/main.rt").is_file() else None,
        }
        (project / "result.json").write_text(json.dumps(item, indent=2) + "\n")
        if proof_scope == "full" and item["outcome"] in {"proved", "conditional"}:
            return (pid, unit, key_info, binding, item)
        if (
            proof_scope == "source-contracts"
            and item["outcome"] == "unproved"
            and item["evidence_stages"]["source_contract"]["status"] == "checked"
        ):
            return (pid, unit, key_info, binding, item)
        return None

    t_proof_start = time.monotonic()
    cache = _fresh_dependency_cache(directory, suite=True) if proof_scope == "full" and max_workers == 1 else nullcontext()
    with cache:
        for group in (leaves, callers):
            work_items = _prepare(group)
            if not work_items:
                continue
            if max_workers == 1 or len(work_items) == 1:
                for args in work_items:
                    res = _run_one(*args)
                    selected_obligations += _count_item_obligations(args[4], proof_scope)
                    if res is not None:
                        pending_stores.append(res)
            else:
                with ThreadPoolExecutor(max_workers=min(max_workers, len(work_items))) as pool:
                    futures = {pool.submit(_run_one, *args): args[4] for args in work_items}
                    for fut in as_completed(futures):
                        res = fut.result()
                        selected_obligations += _count_item_obligations(futures[fut], proof_scope)
                        if res is not None:
                            pending_stores.append(res)
    proof_wall = time.monotonic() - t_proof_start

    # Final freshness check BEFORE persisting any checked evidence to the immutable store!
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
                "source, contract, dependency, profile, compiler, or proof tool changed during incremental verification"
            )

    stored_count = 0
    dep_graph_profiles = selection["dependency_graph"]["profiles"]
    for pid, unit, key_info, binding, item in pending_stores:
        target_replay = build_target_replay_record(
            profile_id=pid,
            profile_configuration=profile_configs[pid],
            unit_mapping={
                "target_id": unit["target_id"],
                "qualified_name": unit["qualified_name"],
                "source": unit["source"]["begin"],
                "source_fingerprint": unit["freshness"]["source_fingerprint"],
                "contract_fingerprint": unit["freshness"]["contract_fingerprint"],
                "ir_fingerprint": unit["freshness"]["ir_fingerprint"],
                "dependency_fingerprint": unit["freshness"]["dependency_fingerprint"],
                "source_receipt": unit["source_receipt"],
            },
            fn_item=item,
            key_info=key_info,
            strategy=strategy,
            proof_scope=proof_scope,
            assumptions=binding["external_assumptions"],
            progress_premises=key_info["progress_premises"],
            dependency_edges=dep_graph_profiles.get(pid, {}).get("forward", {}).get(unit["target_id"], []),
        )
        store_checked_evidence(
            evidence_store,
            key_info,
            item,
            proof_scope=proof_scope,
            strategy=strategy,
            profile_id=pid,
            profile_configuration_fingerprint=profile_cfg_fps[pid],
            assumptions=binding["external_assumptions"],
            progress_premises=key_info["progress_premises"],
            replay_bundle=target_replay,
        )
        stored_count += 1

    total_wall = time.monotonic() - t_total_start
    report["status"] = _shared_status(report, bundle, None, proof_scope)
    report["incremental"] = _build_incremental_telemetry(
        strategy=strategy,
        prev_idx=prev_idx,
        selection=selection,
        max_workers=max_workers,
        cache_hits=cache_hits,
        cache_misses=cache_misses,
        stored_count=stored_count,
        skipped_non_ready_or_unsupported=skipped_non_ready_or_unsupported,
        reused_targets=reused_targets,
        reproved_targets=reproved_targets,
        miss_reasons=miss_reasons,
        selected_obligations=selected_obligations,
        reused_obligations=reused_obligations,
        extraction_wall=extraction_wall,
        selection_wall=selection_wall,
        proof_wall=proof_wall,
        total_wall=total_wall,
    )
    validate_shared_report(report)
    index_data = _build_index(bundle, selection, report)
    replay_bundle = build_replay_bundle(
        report,
        strategy=strategy,
        inputs=bundle,
        dependency_graph=selection["dependency_graph"],
        progress_premises={"__global__": global_premises, **per_target_premises},
        selection=selection,
    )
    (directory / "index.json").write_text(json.dumps(index_data, indent=2, sort_keys=True) + "\n")
    (directory / "replay-bundle.json").write_text(json.dumps(replay_bundle, indent=2, sort_keys=True) + "\n")
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report, index_data


def verify_strategy_incremental(
    source_root,
    compilation_database,
    profiles,
    toolchain_lock,
    output_directory,
    tools,
    *,
    strategy_name,
    strategy=None,
    evidence_store,
    previous_index=None,
    max_workers=2,
    proof_scope="full",
    selected_profiles=None,
    include_prefixes=(".",),
    exclude_prefixes=(),
    library=None,
    counterexamples=None,
    parse_excluded_translation_units=False,
    selected_definitions=None,
    source_evidence=None,
    native_lifecycle_owners=None,
    progress_premises=None,
    allow_modular_summary_reuse=False,
    checked_compositions=None,
    extract_fn=None,
):
    """Run conservative incremental verification for C++ strategies (scalar, lifetime, async, state-preservation)."""
    from cpp_contracts.inventory.extract import digest
    from cpp_contracts.ir import current_implementation
    from cpp_contracts.verification.backend import backend_identity
    from cpp_contracts.verification.check import (
        ProofTools,
        VerificationError,
        _fresh_dependency_cache,
        _verification_status,
        implementation_identity,
        provenance,
        snapshot,
        source_inputs,
    )
    from cpp_contracts.verification.evidence import retain_run_index, stage_reference, validate_history
    from cpp_contracts.verification.generate import Unsupported
    from cpp_contracts.verification.strategy import (
        ScalarStrategy,
        select_backend,
        strategy_identity,
        verification_input_fingerprint,
    )

    if strategy_name not in {"scalar", "lifetime", "async", "state-preservation"}:
        raise VerificationError("unsupported strategy for C++ strategy incremental verification: " + str(strategy_name))
    if type(max_workers) is not int or not (1 <= max_workers <= 16):
        raise VerificationError("max_workers must be an integer between 1 and 16")
    if proof_scope not in {"full", "source-contracts"}:
        raise VerificationError("unknown verification proof scope")
    if type(tools) is not ProofTools or tools.timeout < 1:
        raise VerificationError("verification requires the concrete proof tool driver and a positive timeout")
    if counterexamples is not None and (
        not isinstance(counterexamples, dict)
        or any(not isinstance(k, str) or not isinstance(v, list) for k, v in counterexamples.items())
    ):
        raise VerificationError("counterexamples must map canonical IDs to argument lists")

    directory = Path(output_directory).resolve()
    if directory.exists():
        raise VerificationError("output directory must be fresh")
    raw_store = Path(evidence_store)
    if raw_store.is_symlink():
        raise VerificationError("evidence_store must not be a symlink")
    store_resolved = raw_store.resolve()
    if store_resolved == directory or store_resolved.is_relative_to(directory) or directory.is_relative_to(store_resolved):
        raise VerificationError("evidence_store must be separate from output_directory")

    backend_before = implementation_identity()
    shared_verifier_before = shared_verifier_identity()
    verifier_before = {
        "shared": shared_verifier_before,
        "verification": backend_before,
        "fingerprint": canonical_digest({
            "shared": shared_verifier_before["fingerprint"],
            "verification": backend_before["fingerprint"],
        }),
    }
    strategy = ScalarStrategy() if strategy is None else strategy
    strategy_before = strategy_identity(strategy)
    native_lifecycle_owners = () if native_lifecycle_owners is None else copy.deepcopy(native_lifecycle_owners)
    selected_definitions = None if selected_definitions is None else copy.deepcopy(selected_definitions)
    if extract_fn is None:
        current_implementation(
            extension=getattr(strategy, "extension", None),
            selected_definitions=() if selected_definitions is None else selected_definitions,
            native_lifecycle_owners=native_lifecycle_owners,
        )
        if native_lifecycle_owners and (
            source_evidence is None or not callable(getattr(source_evidence, "ingest_extractor_evidence", None))
        ):
            raise VerificationError("native lifecycle verification requires installed source evidence ingestion")

    global_premises, per_target_premises = normalize_progress_premises(progress_premises)
    directory.mkdir(parents=True)

    options = {
        "selected_profiles": selected_profiles,
        "include_prefixes": include_prefixes,
        "exclude_prefixes": exclude_prefixes,
        "library": library,
        "parse_excluded_translation_units": parse_excluded_translation_units,
        "extension": getattr(strategy, "extension", None),
        "selected_definitions": selected_definitions,
        "native_lifecycle_owners": native_lifecycle_owners,
    }

    t_total_start = time.monotonic()

    def _do_extract(stage_name):
        if extract_fn is not None:
            return extract_fn()
        ev_opts = (
            {
                "source_evidence": source_evidence,
                "evidence_stage": stage_name,
                "evidence_directory": directory / f"source-evidence/{stage_name}",
            }
            if source_evidence is not None
            else {}
        )
        return source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options, **ev_opts)

    try:
        t_ext_start = time.monotonic()
        ir, contracts, joined = _do_extract("initial")
        extraction_wall = time.monotonic() - t_ext_start
        initial_evidence = (
            stage_reference(directory / "source-evidence/initial")
            if source_evidence is not None and extract_fn is None
            else None
        )
        if ir["semantics"] != strategy.semantics or ir["schema_version"] != strategy.schema_version:
            raise VerificationError("verification strategy does not match the extracted IR dialect")

        lock = json.loads(Path(toolchain_lock).read_text())
        tool_identity, tool_error = _extract_tool_identity(tools, lock, proof_scope)
        backend_cfg = backend_identity(tools.backend)
        inputs_fingerprint = digest({"ir": ir, "contracts": contracts})
        (directory / "input-ir.json").write_text(json.dumps(ir, indent=2) + "\n")
        (directory / "input-contracts.json").write_text(json.dumps(contracts, indent=2) + "\n")

        canonical_evidence = _canonical_source_evidence(initial_evidence)
        norm_bundle = normalize_strategy_inputs(
            ir,
            contracts,
            joined,
            strategy_name=strategy_name,
            strategy_identity=strategy_before,
            source_evidence=canonical_evidence,
            progress_premises={"__global__": global_premises, **per_target_premises},
        )
        prev_idx = _load_previous_index(previous_index)

        t_sel_start = time.monotonic()
        selection = select_affected_contracts(
            norm_bundle,
            prev_idx,
            tool_identity=tool_identity,
            verifier_identity=verifier_before,
            proof_scope=proof_scope,
            strategy=strategy_name,
            strategy_identity=strategy_before,
            progress_premises={"__global__": global_premises, **per_target_premises},
            allow_modular_summary_reuse=allow_modular_summary_reuse,
            checked_compositions=checked_compositions,
        )
        selection_wall = time.monotonic() - t_sel_start

        all_assumptions = sorted(
            set(strategy_before["external_assumptions"])
            | {
                assumption
                for profile in ir["profiles"]
                for function in profile["functions"]
                for assumption in function.get("assumptions", [])
            }
        )
        per_target_premises_report = {}
        for profile in norm_bundle["profiles"]:
            for unit in profile["units"]:
                tid = unit["target_id"]
                unit_only = sorted(set(unit.get("progress_premises", [])) - set(global_premises))
                if unit_only:
                    per_target_premises_report[tid] = sorted(
                        set(per_target_premises_report.get(tid, ())) | set(unit_only)
                    )

        report = {
            "schema_version": 1,
            "kind": "checked-verification" if proof_scope == "full" else "source-contract-assessment",
            "language": "cpp",
            "status": "tool-error" if tool_error else "incomplete",
            "proof_scope": proof_scope,
            "trusted_components": [
                *ir.get("trusted_components", []),
                "selected strategy IR reification and declared semantics",
                "Rattle source-to-MIR frontend",
                "AnTT elaborator and both kernels",
                "installed proof binaries and build drivers",
                "immutable evidence store digest verification",
            ],
            "external_assumptions": all_assumptions,
            "progress": {
                "status": "unproved",
                "discharged_by_safety": False,
                "premises": list(global_premises),
                **({"per_target_premises": per_target_premises_report} if per_target_premises_report else {}),
            },
            "inputs_fingerprint": inputs_fingerprint,
            "strategy": strategy_before,
            "verifier": verifier_before,
            "backend": backend_cfg,
            "tools": tool_identity,
            "profiles": [],
        }
        if tool_error:
            report["tool_error"] = tool_error
        if "selected_definitions" in ir:
            report["selected_definitions"] = ir["selected_definitions"]
        if "native_lifecycle_owners" in ir:
            report["native_lifecycle_owners"] = ir["native_lifecycle_owners"]

        cache_hits = 0
        cache_misses = 0
        selected_obligations = 0
        reused_obligations = 0
        skipped_non_ready_or_unsupported = 0
        miss_reasons = {}
        reused_targets = []
        reproved_targets = []
        pending_stores = []
        work_items = []

        norm_profiles_by_id = {p["id"]: p for p in norm_bundle["profiles"]}
        profile_cfg_fps = {p["id"]: canonical_digest(p["configuration"]) for p in norm_bundle["profiles"]}
        profile_configs = {p["id"]: p["configuration"] for p in norm_bundle["profiles"]}

        for profile in ir["profiles"]:
            pid = profile["id"]
            p_sel = selection["profiles"][pid]
            norm_units_by_id = {u["target_id"]: u for u in norm_profiles_by_id[pid]["units"]}
            reusable_set = set(p_sel["reusable_candidates"])

            p_result = {
                "id": pid,
                "status": "checked" if profile["status"] == "extracted" else profile["status"],
                "reason": profile.get("reason"),
                "configuration": profile_configs[pid],
                "functions": [],
            }
            report["profiles"].append(p_result)

            for function in profile["functions"]:
                tid = function["id"]
                contract = joined[(pid, tid)]
                norm_unit = norm_units_by_id[tid]
                key_info = p_sel["proof_input_keys"][tid]
                binding = provenance(
                    ir,
                    profile,
                    function,
                    contract,
                    contracts,
                    tool_identity,
                    strategy=strategy,
                    source_evidence=initial_evidence,
                )
                binding.pop("fingerprint")
                binding["proof_input_key"] = key_info["key"]
                binding["strategy_name"] = strategy_name
                binding["progress_premises"] = key_info["progress_premises"]
                binding["source_receipt"] = norm_unit["source_receipt"]
                binding["fingerprint"] = digest(binding)

                item = {
                    "target_id": tid,
                    "qualified_name": function["qualified_name"],
                    "language": "cpp",
                    "source": function["owner"],
                    "annotation_status": contract["status"],
                    "binding": binding,
                    "proof_input_key": key_info["key"],
                    "cache_status": "miss",
                    "reused": False,
                    "outcome": "unproved",
                    "checks": {},
                    "evidence_stages": _strategy_stage_summary(
                        function, contract, {}, proof_scope, norm_unit["source_receipt"]
                    ),
                }
                p_result["functions"].append(item)

                if tool_error:
                    item.update(outcome="tool-error", reason="proof tool unavailable or invalid: " + tool_error)
                    continue
                if contract["status"] != "ready":
                    skipped_non_ready_or_unsupported += 1
                    item["reason"] = "contract is pending"
                    continue
                if function.get("extraction_status", "extracted") != "extracted":
                    skipped_non_ready_or_unsupported += 1
                    item.update(
                        outcome="unsupported",
                        reason=function.get("unsupported_reason")
                        or "IR extraction is " + str(function.get("extraction_status")),
                    )
                    continue
                if function["closure_status"] != "extracted":
                    skipped_non_ready_or_unsupported += 1
                    item.update(outcome="unsupported", reason="IR dependency closure is " + function["closure_status"])
                    continue
                if any(dependency.get("used_as_axiom") for dependency in function.get("dependencies", [])):
                    raise VerificationError("an internal dependency cannot become an unchecked axiom")
                unknown_assumptions = set(function.get("assumptions", [])) - set(strategy_before["external_assumptions"])
                if unknown_assumptions:
                    skipped_non_ready_or_unsupported += 1
                    item.update(
                        outcome="unsupported",
                        reason="no validated boundary for external assumptions: " + ", ".join(sorted(unknown_assumptions)),
                    )
                    continue

                if tid in reusable_set:
                    cached, miss_reason = lookup_checked_evidence(
                        evidence_store,
                        key_info,
                        required_proof_scope=proof_scope,
                        required_strategy=strategy_name,
                        required_profile_id=pid,
                        required_profile_config_fp=profile_cfg_fps[pid],
                        required_target_id=tid,
                        required_qualified_name=function["qualified_name"],
                        required_assumptions=binding["external_assumptions"],
                        required_progress_premises=key_info["progress_premises"],
                    )
                    if cached is not None and (
                        cached["target_id"] != tid
                        or cached["qualified_name"] != function["qualified_name"]
                        or cached["language"] != "cpp"
                        or cached["evidence_stages"]["source_to_model"]["receipt"] != norm_unit["source_receipt"]
                        or (
                            proof_scope == "full"
                            and cached["outcome"] != ("conditional" if binding["external_assumptions"] else "proved")
                        )
                    ):
                        cached, miss_reason = None, "stored identity or assumption grade differs from the selected unit"
                    if cached is not None:
                        cache_hits += 1
                        reused_targets.append([pid, tid])
                        item.update(
                            outcome=cached["outcome"],
                            checks=cached["checks"],
                            evidence_stages=cached["evidence_stages"],
                            obligations=cached["obligations"],
                            cache_status="hit",
                            reused=True,
                            reused_evidence_path=cached["evidence_path"],
                        )
                        if cached.get("manifest") is not None:
                            item["manifest"] = cached["manifest"]
                        reused_obligations += _count_item_obligations(item, proof_scope)
                        continue
                    miss_reasons[f"{pid}={tid}"] = miss_reason
                else:
                    miss_reasons[f"{pid}={tid}"] = (
                        p_sel["broaden_reason"]
                        if p_sel["broadened_to_full"]
                        else "selected as changed or affected caller"
                    )

                cache_misses += 1
                reproved_targets.append([pid, tid])
                work_items.append((pid, function, contract, norm_unit, key_info, binding, item))

        def _run_strategy_one(pid, function, contract, norm_unit, key_info, binding, item):
            project = directory / binding["fingerprint"]
            try:
                generator = strategy.generate
                if proof_scope == "source-contracts":
                    generator = getattr(strategy, "generate_source_contracts", generator)
                if not callable(generator):
                    raise VerificationError("selected strategy has no generator for this proof scope")
                manifest = generator(
                    ir, pid, function["id"], contract, contracts, project, tools.rattle_root, tools.antt_root
                )
                manifest = select_backend(
                    manifest,
                    backend=tools.backend,
                    semantics=ir["semantics"],
                    project=project,
                    proof_scope=proof_scope,
                    input_fingerprint=verification_input_fingerprint(ir, pid, function["id"], contract, contracts),
                )
                if set(manifest.files) != set(snapshot(project, proof_scope=proof_scope)):
                    raise VerificationError("manifest does not enumerate the generated proof inputs")
                if digest({"ir": ir, "contracts": contracts}) != inputs_fingerprint:
                    raise VerificationError("generator modified its actual source inputs")
            except Unsupported as error:
                item.update(outcome="unsupported", reason=str(error))
                return None

            (project / "binding.json").write_text(json.dumps(binding, indent=2) + "\n")
            (project / "manifest.json").write_text(json.dumps(asdict(manifest), indent=2) + "\n")
            item["manifest"] = asdict(manifest)
            item.update(tools.check(project, manifest=manifest, proof_scope=proof_scope))
            if item["outcome"] == "proved" and binding["external_assumptions"]:
                item["outcome"] = "conditional"

            item["evidence_stages"] = _strategy_stage_summary(
                function, contract, item["checks"], proof_scope, norm_unit["source_receipt"]
            )
            witness = (counterexamples or {}).get(function["id"])
            if (
                witness is not None
                and item["outcome"] == "unproved"
                # A checked source component still has an unproved executable.
                and item["evidence_stages"]["source_contract"]["status"] != "checked"
                and (proof_scope == "source-contracts" or item["checks"]["ir_to_rattle_mir"]["status"] == "checked")
            ):
                counterexample_generator = getattr(strategy, "generate_counterexample", None)
                if not callable(counterexample_generator):
                    item["counterevidence"] = {"status": "unproved", "reason": "strategy has no counterexample generator"}
                else:
                    evidence_project = counterexample_generator(
                        ir, pid, function["id"], contract, contracts, project, witness, tools.antt_root
                    )
                    evidence = tools.check_counterexample(evidence_project)
                    if item["generated_inputs"] != snapshot(project, proof_scope=proof_scope):
                        raise VerificationError("generated IR/program changed during counterexample checking")
                    item["counterevidence"] = {"arguments": witness, **evidence}
                    if evidence["status"] == "checked":
                        item["outcome"] = "violated"

            item["obligations"] = {
                "source_contract": str(project / "antt/src/Lib.antt"),
                "ir_to_rattle_mir": str(project / "src/main.rt") if (project / "src/main.rt").is_file() else None,
            }
            (project / "result.json").write_text(json.dumps(item, indent=2) + "\n")

            if proof_scope == "full" and item["outcome"] in {"proved", "conditional"}:
                return (pid, norm_unit, key_info, binding, item)
            if (
                proof_scope == "source-contracts"
                and item["outcome"] == "unproved"
                and item["evidence_stages"]["source_contract"]["status"] == "checked"
            ):
                return (pid, norm_unit, key_info, binding, item)
            return None

        t_proof_start = time.monotonic()
        cache = (
            _fresh_dependency_cache(directory, suite=True)
            if proof_scope == "full" and max_workers == 1 and not tool_error
            else nullcontext()
        )
        with cache:
            if work_items:
                if max_workers == 1 or len(work_items) == 1:
                    for args in work_items:
                        res = _run_strategy_one(*args)
                        selected_obligations += _count_item_obligations(args[6], proof_scope)
                        if res is not None:
                            pending_stores.append(res)
                else:
                    with ThreadPoolExecutor(max_workers=min(max_workers, len(work_items))) as pool:
                        futures = {pool.submit(_run_strategy_one, *args): args[6] for args in work_items}
                        for fut in as_completed(futures):
                            res = fut.result()
                            selected_obligations += _count_item_obligations(futures[fut], proof_scope)
                            if res is not None:
                                pending_stores.append(res)
        proof_wall = time.monotonic() - t_proof_start

        # Final freshness check BEFORE persisting any checked evidence!
        if not tool_error:
            current_ir, current_contracts, _ = _do_extract("final")
            if initial_evidence is not None:
                final_evidence = stage_reference(directory / "source-evidence/final")
                validate_history(initial_evidence, final_evidence)
                report["source_evidence"] = {
                    "initial": initial_evidence,
                    "final": final_evidence,
                    "manifest": str(directory / "source-evidence/manifest.json"),
                    "proof_status": "unproved",
                }
            current_tool_identity, current_tool_error = _extract_tool_identity(tools, lock, proof_scope)
            if (
                current_tool_error is not None
                or digest({"ir": current_ir, "contracts": current_contracts}) != inputs_fingerprint
                or current_tool_identity != tool_identity
                or implementation_identity() != backend_before
                or strategy_identity(strategy) != strategy_before
                or shared_verifier_identity() != shared_verifier_before
            ):
                raise VerificationError(
                    "source, contract, dependency, profile, model, or proof tool changed during incremental verification"
                )

        stored_count = 0
        dep_graph_profiles = selection["dependency_graph"]["profiles"]
        for pid, norm_unit, key_info, binding, item in pending_stores:
            target_replay = build_target_replay_record(
                profile_id=pid,
                profile_configuration=profile_configs[pid],
                unit_mapping={
                    "target_id": norm_unit["target_id"],
                    "qualified_name": norm_unit["qualified_name"],
                    "source": item["source"],
                    "source_fingerprint": norm_unit["freshness"]["source_fingerprint"],
                    "contract_fingerprint": norm_unit["freshness"]["contract_fingerprint"],
                    "ir_fingerprint": norm_unit["freshness"]["ir_fingerprint"],
                    "dependency_fingerprint": norm_unit["freshness"]["dependency_fingerprint"],
                    "source_receipt": norm_unit["source_receipt"],
                },
                fn_item=item,
                key_info=key_info,
                strategy=strategy_name,
                proof_scope=proof_scope,
                assumptions=binding["external_assumptions"],
                progress_premises=key_info["progress_premises"],
                dependency_edges=dep_graph_profiles.get(pid, {}).get("forward", {}).get(norm_unit["target_id"], []),
            )
            store_checked_evidence(
                evidence_store,
                key_info,
                item,
                proof_scope=proof_scope,
                strategy=strategy_name,
                profile_id=pid,
                profile_configuration_fingerprint=profile_cfg_fps[pid],
                assumptions=binding["external_assumptions"],
                progress_premises=key_info["progress_premises"],
                replay_bundle=target_replay,
            )
            stored_count += 1

        total_wall = time.monotonic() - t_total_start
        if tool_error or any(
            p["status"] == "tool-error" or any(f["outcome"] == "tool-error" for f in p["functions"])
            for p in report["profiles"]
        ):
            report["status"] = "tool-error"
        else:
            report["status"] = _verification_status(report, ir, None, proof_scope)

        report["incremental"] = _build_incremental_telemetry(
            strategy=strategy_name,
            prev_idx=prev_idx,
            selection=selection,
            max_workers=max_workers,
            cache_hits=cache_hits,
            cache_misses=cache_misses,
            stored_count=stored_count,
            skipped_non_ready_or_unsupported=skipped_non_ready_or_unsupported,
            reused_targets=reused_targets,
            reproved_targets=reproved_targets,
            miss_reasons=miss_reasons,
            selected_obligations=selected_obligations,
            reused_obligations=reused_obligations,
            extraction_wall=extraction_wall,
            selection_wall=selection_wall,
            proof_wall=proof_wall,
            total_wall=total_wall,
        )

        index_data = _build_index(norm_bundle, selection, report)
        replay_bundle = build_replay_bundle(
            report,
            strategy=strategy_name,
            inputs=norm_bundle,
            dependency_graph=selection["dependency_graph"],
            progress_premises={"__global__": global_premises, **per_target_premises},
            selection=selection,
        )
        (directory / "index.json").write_text(json.dumps(index_data, indent=2, sort_keys=True) + "\n")
        (directory / "replay-bundle.json").write_text(json.dumps(replay_bundle, indent=2, sort_keys=True) + "\n")
        if source_evidence is not None and extract_fn is None:
            retain_run_index(directory / "source-evidence")
        (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        return report, index_data
    except BaseException as error:
        if source_evidence is not None and extract_fn is None:
            try:
                retain_run_index(directory / "source-evidence", error=error)
            except BaseException as retention_error:
                error.add_note("source evidence index retention failed: " + repr(retention_error))
        raise
