"""Dependency graph, versioned proof input keys, and conservative affected selection (#49)."""

from collections import defaultdict, deque

from cpp_contracts.shared.schema import canonical_digest

PROOF_INPUT_KEY_VERSION = 1


def build_dependency_graph(bundle):
    """Extract directed dependency edges and reverse caller edges per profile."""
    profiles = {}
    for profile in bundle["profiles"]:
        pid = profile["id"]
        forward = {}
        reverse = defaultdict(set)
        known_targets = {u["target_id"] for u in profile["units"]}
        incomplete_units = []

        for unit in profile["units"]:
            tid = unit["target_id"]
            edges = []
            for dep in unit.get("dependencies", []):
                callee_id = dep["target_id"]
                edges.append({
                    "target_id": callee_id,
                    "qualified_name": dep["qualified_name"],
                    "kind": dep["kind"],
                    "status": dep["status"],
                })
                reverse[callee_id].add(tid)
                if dep["kind"] == "unresolved" or dep["status"] == "incomplete":
                    incomplete_units.append(tid)
            if unit["extraction_status"] == "incomplete" or unit["closure_status"] == "incomplete":
                incomplete_units.append(tid)
            forward[tid] = sorted(edges, key=lambda e: (e["target_id"], e["qualified_name"]))

        profiles[pid] = {
            "status": profile["status"],
            "known_targets": sorted(known_targets),
            "forward": forward,
            "reverse": {k: sorted(v) for k, v in sorted(reverse.items())},
            "incomplete_units": sorted(set(incomplete_units)),
            "graph_complete": profile["status"] == "extracted" and not incomplete_units,
        }
    return {
        "schema_version": 1,
        "language": bundle["language"],
        "profiles": profiles,
    }


def _dependency_evidence_for_unit(unit, dep_key_map, *, units_by_id=None, compositions=None, allow_modular_summary_reuse=False, cycle_edges=None):
    items = []
    units_by_id = units_by_id or {}
    compositions = compositions or {}
    cycle_edges = cycle_edges or set()
    for dep in sorted(unit.get("dependencies", []), key=lambda d: (d["target_id"], d["qualified_name"])):
        dep_tid = dep["target_id"]
        comp = compositions.get((unit["target_id"], dep_tid))
        callee_u = units_by_id.get(dep_tid)
        if (
            allow_modular_summary_reuse
            and callee_u is not None
            and isinstance(comp, dict)
            and comp.get("checked_call_composition") is True
            and comp.get("caller_target_id") == unit["target_id"]
            and comp.get("callee_target_id") == dep_tid
            and comp.get("composition_theorem_sha256")
            and comp.get("new_callee_outcome") == "proved"
        ):
            items.append({
                "target_id": dep_tid,
                "qualified_name": dep["qualified_name"],
                "kind": dep["kind"],
                "status": dep["status"],
                "mode": "checked-summary",
                "callee_contract_fingerprint": callee_u["freshness"]["contract_fingerprint"],
                "callee_assumptions": callee_u["assumptions"],
                "composition_theorem_sha256": comp["composition_theorem_sha256"],
            })
        else:
            entry = {
                "target_id": dep_tid,
                "qualified_name": dep["qualified_name"],
                "kind": dep["kind"],
                "status": dep["status"],
                "mode": "full-dependency",
                "dependency_key": dep_key_map.get(dep_tid),
            }
            if (unit["target_id"], dep_tid) in cycle_edges:
                entry["cycle_back_edge"] = True
            items.append(entry)
    return items


def compute_proof_input_key(
    bundle,
    profile,
    unit,
    *,
    tool_identity,
    verifier_identity,
    proof_scope="full",
    dependency_evidence=None,
):
    """Compute a versioned proof input key binding every input a theorem relies on."""
    payload = {
        "key_version": PROOF_INPUT_KEY_VERSION,
        "proof_scope": proof_scope,
        "language": bundle["language"],
        "schema_version": bundle["schema_version"],
        "semantics": bundle["semantics"],
        "profile_id": profile["id"],
        "profile_configuration": profile["configuration"],
        "target_id": unit["target_id"],
        "qualified_name": unit["qualified_name"],
        "extraction_status": unit["extraction_status"],
        "closure_status": unit["closure_status"],
        "parameters": [{"id": p["id"], "name": p["name"], "type": p["type"]} for p in unit["parameters"]],
        "result_type": unit["result_type"],
        "source_fingerprint": unit["freshness"]["source_fingerprint"],
        "contract_fingerprint": unit["freshness"]["contract_fingerprint"],
        "ir_fingerprint": unit["freshness"]["ir_fingerprint"],
        "dependency_fingerprint": unit["freshness"]["dependency_fingerprint"],
        "compiler_fingerprint": unit["freshness"]["compiler_fingerprint"],
        "frontend_fingerprint": unit["freshness"]["frontend_fingerprint"],
        "source_receipt": unit["source_receipt"],
        "frontend": bundle["frontend"],
        "toolchain": bundle["toolchain"],
        "tool_identity": tool_identity,
        "verifier_identity": verifier_identity,
        "assumptions": unit["assumptions"],
        "dependency_evidence": dependency_evidence or [],
    }
    digest = canonical_digest(payload)
    return {
        "version": PROOF_INPUT_KEY_VERSION,
        "key": f"pik:v{PROOF_INPUT_KEY_VERSION}:{digest}",
        "digest": digest,
        "theorem_digest": canonical_digest({
            "target_id": unit["target_id"],
            "profile_id": profile["id"],
            "ir_fingerprint": unit["freshness"]["ir_fingerprint"],
            "contract_fingerprint": unit["freshness"]["contract_fingerprint"],
            "semantics": bundle["semantics"],
            "proof_scope": proof_scope,
        }),
    }


def can_reuse_caller_across_callee_body_change(
    caller_unit,
    callee_before,
    callee_after,
    *,
    checked_call_composition=None,
    allow_modular_summary_reuse=False,
):
    """Strict gate for modular summary reuse across a callee body change.

    Caller reuse is ONLY permitted when:
    1. Modular summary reuse is explicitly opted in,
    2. A checked call-composition receipt attests that the caller relies only
       on the callee's checked summary (not its body),
    3. The callee's contract summary and external assumptions are unchanged, AND
    4. The new callee proof has outcome 'proved' establishing that exact summary.
    """
    if not allow_modular_summary_reuse:
        return False
    if not isinstance(checked_call_composition, dict):
        return False
    if checked_call_composition.get("checked_call_composition") is not True:
        return False
    if checked_call_composition.get("caller_target_id") != caller_unit["target_id"]:
        return False
    if checked_call_composition.get("callee_target_id") != callee_after["target_id"]:
        return False
    if not checked_call_composition.get("composition_theorem_sha256"):
        return False
    if callee_before.get("contract_fingerprint") != callee_after.get("contract_fingerprint"):
        return False
    if callee_before.get("assumptions", []) != callee_after.get("assumptions", []):
        return False
    if callee_after.get("new_outcome") != "proved":
        return False
    return True


def _global_env_fingerprint(bundle, tool_identity, verifier_identity, proof_scope):
    return canonical_digest({
        "key_version": PROOF_INPUT_KEY_VERSION,
        "language": bundle["language"],
        "schema_version": bundle["schema_version"],
        "semantics": bundle["semantics"],
        "frontend": bundle["frontend"],
        "toolchain": bundle["toolchain"],
        "tool_identity": tool_identity,
        "verifier_identity": verifier_identity,
        "proof_scope": proof_scope,
    })


def select_affected_contracts(
    current_bundle,
    previous_index,
    *,
    tool_identity,
    verifier_identity,
    proof_scope="full",
    allow_modular_summary_reuse=False,
    checked_compositions=None,
):
    """Conservatively select changed contracted definitions and transitively affected callers.

    Broadens to full profile scope whenever global semantics, frontend, compiler,
    checker, verifier, or profile configuration changes, or when dependency
    resolution cannot justify narrower reuse.
    """
    current_graph = build_dependency_graph(current_bundle)
    env_fp = _global_env_fingerprint(current_bundle, tool_identity, verifier_identity, proof_scope)
    if not isinstance(previous_index, dict) or (
        previous_index.get("kind") != "incremental-verification-index"
        or previous_index.get("schema_version") != 1
    ):
        previous_index = None
    prev_env_fp = previous_index.get("global_env_fingerprint") if previous_index is not None else None
    global_invalidated = previous_index is None or prev_env_fp != env_fp

    selections = {}
    for profile in current_bundle["profiles"]:
        pid = profile["id"]
        if profile["status"] != "extracted":
            selections[pid] = {
                "status": profile["status"],
                "broadened_to_full": False,
                "broaden_reason": None,
                "graph_complete": False,
                "directly_changed": [],
                "affected_callers": [],
                "selected_targets": [],
                "reusable_candidates": [],
                "proof_input_keys": {},
            }
            continue

        prev_profiles = (previous_index or {}).get("profiles", {})
        prev_profile = prev_profiles.get(pid)
        prev_config_fp = prev_profile.get("configuration_fingerprint") if isinstance(prev_profile, dict) else None
        curr_config_fp = canonical_digest(profile["configuration"])
        p_graph = current_graph["profiles"][pid]
        prev_graph = ((previous_index or {}).get("dependency_graph", {}).get("profiles", {})).get(pid, {})

        # Compute per-unit base keys first, then recursively bind transitive
        # dependency evidence keys (falling back to base_key on cycle back-edges).
        units_by_id = {u["target_id"]: u for u in profile["units"]}
        compositions = checked_compositions or {}
        base_keys = {}
        for unit in profile["units"]:
            base_keys[unit["target_id"]] = compute_proof_input_key(
                current_bundle,
                profile,
                unit,
                tool_identity=tool_identity,
                verifier_identity=verifier_identity,
                proof_scope=proof_scope,
            )["key"]

        proof_input_keys = {}
        visiting = set()

        def _compute_full_key(tid):
            if tid in proof_input_keys:
                return proof_input_keys[tid]
            unit = units_by_id[tid]
            visiting.add(tid)
            dep_key_map = {}
            cycle_edges = set()
            for dep in sorted(unit.get("dependencies", []), key=lambda d: (d["target_id"], d["qualified_name"])):
                dep_tid = dep["target_id"]
                if dep_tid in units_by_id:
                    if dep_tid in visiting:
                        dep_key_map[dep_tid] = base_keys[dep_tid]
                        cycle_edges.add((tid, dep_tid))
                    else:
                        dep_key_map[dep_tid] = _compute_full_key(dep_tid)["key"]
                else:
                    dep_key_map[dep_tid] = None
            dep_ev = _dependency_evidence_for_unit(
                unit,
                dep_key_map,
                units_by_id=units_by_id,
                compositions=compositions,
                allow_modular_summary_reuse=allow_modular_summary_reuse,
                cycle_edges=cycle_edges,
            )
            info = compute_proof_input_key(
                current_bundle,
                profile,
                unit,
                tool_identity=tool_identity,
                verifier_identity=verifier_identity,
                proof_scope=proof_scope,
                dependency_evidence=dep_ev,
            )
            info["base_key"] = base_keys[tid]
            visiting.remove(tid)
            proof_input_keys[tid] = info
            return info

        for unit in profile["units"]:
            _compute_full_key(unit["target_id"])

        all_ids = [u["target_id"] for u in profile["units"]]
        broaden_reason = None
        if previous_index is None:
            broaden_reason = "no previous verification index"
        elif global_invalidated:
            broaden_reason = "shared semantics, compiler, toolchain, checker, or verifier identity changed"
        elif prev_profile is None or prev_config_fp != curr_config_fp:
            broaden_reason = "profile configuration or feature/build settings changed"
        elif not p_graph["graph_complete"] or not prev_graph.get("graph_complete", False):
            broaden_reason = "dependency graph is incomplete; broadening conservatively"

        if broaden_reason is not None:
            selections[pid] = {
                "status": "extracted",
                "broadened_to_full": True,
                "broaden_reason": broaden_reason,
                "graph_complete": p_graph["graph_complete"],
                "directly_changed": sorted(all_ids),
                "affected_callers": [],
                "selected_targets": sorted(all_ids),
                "reusable_candidates": [],
                "proof_input_keys": proof_input_keys,
            }
            continue

        prev_units = prev_profile.get("units", {})
        directly_changed = set()
        body_only_changed = set()

        for tid, unit in units_by_id.items():
            prev = prev_units.get(tid)
            if prev is None:
                directly_changed.add(tid)
                continue
            prev_base = prev.get("base_key") or prev.get("proof_input_key")
            curr_base = proof_input_keys[tid]["base_key"]
            own_changed = (
                prev_base != curr_base
                or prev.get("source_fingerprint") != unit["freshness"]["source_fingerprint"]
                or prev.get("contract_fingerprint") != unit["freshness"]["contract_fingerprint"]
                or prev.get("ir_fingerprint") != unit["freshness"]["ir_fingerprint"]
                or prev.get("assumptions", []) != unit["assumptions"]
            )
            if own_changed:
                directly_changed.add(tid)
                if (
                    prev.get("contract_fingerprint") == unit["freshness"]["contract_fingerprint"]
                    and prev.get("assumptions", []) == unit["assumptions"]
                    and prev.get("ir_fingerprint") != unit["freshness"]["ir_fingerprint"]
                ):
                    body_only_changed.add(tid)

        # Removed functions invalidate any caller that previously depended on them.
        removed_ids = set(prev_units.keys()) - set(units_by_id.keys())

        # Union of previous and current reverse call graphs to conservatively catch all callers.
        combined_reverse = defaultdict(set)
        for src_graph in (prev_graph.get("reverse", {}), p_graph.get("reverse", {})):
            for callee, callers in src_graph.items():
                combined_reverse[callee].update(callers)

        affected_callers = set()
        queue = deque(directly_changed | removed_ids)
        visited = set(directly_changed | removed_ids)
        compositions = checked_compositions or {}

        while queue:
            callee = queue.popleft()
            for caller in combined_reverse.get(callee, ()):
                if caller not in units_by_id or caller in visited:
                    continue
                if callee in body_only_changed:
                    caller_unit = units_by_id[caller]
                    callee_before = prev_units.get(callee, {})
                    callee_after = {
                        "target_id": callee,
                        "contract_fingerprint": units_by_id[callee]["freshness"]["contract_fingerprint"],
                        "assumptions": units_by_id[callee]["assumptions"],
                        "new_outcome": compositions.get((caller, callee), {}).get("new_callee_outcome"),
                    }
                    if can_reuse_caller_across_callee_body_change(
                        caller_unit,
                        callee_before,
                        callee_after,
                        checked_call_composition=compositions.get((caller, callee)),
                        allow_modular_summary_reuse=allow_modular_summary_reuse,
                    ):
                        continue
                visited.add(caller)
                affected_callers.add(caller)
                queue.append(caller)

        selected = directly_changed | affected_callers
        reusable = sorted(set(all_ids) - selected)
        selections[pid] = {
            "status": "extracted",
            "broadened_to_full": False,
            "broaden_reason": None,
            "graph_complete": p_graph["graph_complete"],
            "directly_changed": sorted(directly_changed),
            "affected_callers": sorted(affected_callers),
            "selected_targets": sorted(selected),
            "reusable_candidates": reusable,
            "proof_input_keys": proof_input_keys,
        }

    return {
        "schema_version": 1,
        "global_env_fingerprint": env_fp,
        "dependency_graph": current_graph,
        "profiles": selections,
    }
