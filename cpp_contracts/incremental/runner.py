"""Bounded concurrent incremental verifier with checked evidence reuse and metrics (#49)."""

from contextlib import nullcontext
from concurrent.futures import ThreadPoolExecutor, as_completed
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

from .keys import select_affected_contracts
from .store import lookup_checked_evidence, store_checked_evidence


def _peak_rss_kib():
    self_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    child_rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return max(self_rss, child_rss)


def _build_index(bundle, selection, report):
    profiles = {}
    outcome_by_pt = {
        (p["id"], fn["target_id"]): fn["outcome"]
        for p in report["profiles"]
        for fn in p["functions"]
    }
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
                "assumptions": unit["assumptions"],
                "outcome": outcome_by_pt.get((pid, tid), "unproved"),
            }
        profiles[pid] = {
            "status": profile["status"],
            "configuration_fingerprint": canonical_digest(profile["configuration"]),
            "units": units_map,
        }
    return {
        "schema_version": 1,
        "kind": "incremental-verification-index",
        "language": bundle["language"],
        "global_env_fingerprint": selection["global_env_fingerprint"],
        "dependency_graph": selection["dependency_graph"],
        "profiles": profiles,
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
):
    """Run conservative affected-contract verification with bounded concurrency and immutable reuse."""
    from cpp_contracts.verification.backend import backend_identity, rattle_build_file
    from cpp_contracts.verification.check import ProofTools, _fresh_dependency_cache, snapshot

    if type(max_workers) is not int or not (1 <= max_workers <= 16):
        raise SharedVerificationError("max_workers must be an integer between 1 and 16")
    if proof_scope not in {"full", "source-contracts"}:
        raise SharedVerificationError("unknown proof_scope: " + str(proof_scope))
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

    prev_idx = None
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
                    prev_idx = loaded
            except Exception:
                prev_idx = None
    elif isinstance(previous_index, dict):
        if (
            previous_index.get("kind") == "incremental-verification-index"
            and previous_index.get("schema_version") == 1
        ):
            prev_idx = previous_index

    selection = select_affected_contracts(
        bundle,
        prev_idx,
        tool_identity=tool_identity,
        verifier_identity=verifier_before,
        proof_scope=proof_scope,
        allow_modular_summary_reuse=allow_modular_summary_reuse,
        checked_compositions=checked_compositions,
    )

    cache_hits = 0
    cache_misses = 0
    skipped_non_ready_or_unsupported = 0
    miss_reasons = {}
    reused_targets = []
    reproved_targets = []
    pending_stores = []
    leaves, callers = [], []
    by_profile = {}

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
        "progress": "no bounded-safety, termination or eventual-completion claims are inferred",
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
        nonlocal cache_hits, cache_misses, skipped_non_ready_or_unsupported
        work_items = []
        for pid, unit, key_info, binding, item, reusable in group:
            tid = unit["target_id"]
            p_sel = selection["profiles"][pid]
            # A cached caller cannot make a failed or missing callee valid.
            # Wait for all leaf cache checks and fresh proofs in this profile.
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
                    evidence_store, key_info, required_proof_scope=proof_scope
                )
                if cached is not None and (
                    cached["target_id"] != tid or cached["qualified_name"] != unit["qualified_name"]
                    or cached["language"] != unit["language"]
                    or cached["evidence_stages"]["source_to_model"]["receipt"] != unit["source_receipt"]
                    or (proof_scope == "full" and cached["outcome"] != (
                        "conditional" if binding["external_assumptions"] else "proved"))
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
        item["obligations"] = {
            "source_contract": str(project / "antt/src/Lib.antt"),
            "ir_to_rattle_mir": str(project / "src/main.rt") if (project / "src/main.rt").is_file() else None,
        }
        (project / "result.json").write_text(json.dumps(item, indent=2) + "\n")
        if proof_scope == "full" and item["outcome"] in {"proved", "conditional"}:
            return (key_info, item)
        if (
            proof_scope == "source-contracts"
            and item["outcome"] == "unproved"
            and item["evidence_stages"]["source_contract"]["status"] == "checked"
        ):
            return (key_info, item)
        return None

    t_proof_start = time.monotonic()
    # A single worker may reuse Bazel dependencies across both passes.
    # Concurrent workers keep independent workspaces and output roots.
    cache = _fresh_dependency_cache(directory, suite=True) if proof_scope == "full" and max_workers == 1 else nullcontext()
    with cache:
        for group in (leaves, callers):
            work_items = _prepare(group)
            if not work_items:
                continue
            if max_workers == 1 or len(work_items) == 1:
                for args in work_items:
                    res = _run_one(*args)
                    if res is not None:
                        pending_stores.append(res)
            else:
                with ThreadPoolExecutor(max_workers=min(max_workers, len(work_items))) as pool:
                    futures = [pool.submit(_run_one, *args) for args in work_items]
                    for fut in as_completed(futures):
                        res = fut.result()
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
    for key_info, item in pending_stores:
        store_checked_evidence(evidence_store, key_info, item, proof_scope=proof_scope)
        stored_count += 1

    total_wall = time.monotonic() - t_total_start
    report["status"] = _shared_status(report, bundle, None, proof_scope)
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
    report["incremental"] = {
        "max_workers": max_workers,
        "selection_coverage": {
            "total_units": total_units,
            "selected_count": selected_count,
            "reused_count": cache_hits,
            "reproved_count": cache_misses,
            "skipped_non_ready_or_unsupported": skipped_non_ready_or_unsupported,
            "broadened_profiles": sorted(
                pid for pid, p_sel in selection["profiles"].items() if p_sel["broadened_to_full"]
            ),
            "incomplete_graph_profiles": sorted(
                pid
                for pid, p_sel in selection["profiles"].items()
                if p_sel["status"] == "extracted" and not p_sel["graph_complete"]
            ),
        },
        "selection": {
            pid: {
                "status": p_sel["status"],
                "broadened_to_full": p_sel["broadened_to_full"],
                "broaden_reason": p_sel["broaden_reason"],
                "graph_complete": p_sel["graph_complete"],
                "coverage_status": (
                    "unexamined"
                    if p_sel["status"] != "extracted"
                    else ("complete" if p_sel["graph_complete"] else "broadened-full" if p_sel["broadened_to_full"] else "incomplete")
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
            "proof_wall_seconds": round(proof_wall, 4),
            "total_wall_seconds": round(total_wall, 4),
            "peak_rss_kib": _peak_rss_kib(),
        },
    }
    validate_shared_report(report)
    index_data = _build_index(bundle, selection, report)
    (directory / "index.json").write_text(json.dumps(index_data, indent=2, sort_keys=True) + "\n")
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report, index_data
