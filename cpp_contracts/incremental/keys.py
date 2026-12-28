"""Dependency graph, versioned proof input keys, and conservative affected selection (#49, #186)."""

from collections import defaultdict, deque

from cpp_contracts.shared.schema import canonical_digest

PROOF_INPUT_KEY_VERSION = 1
VALID_STRATEGIES = frozenset({"scalar", "shared", "lifetime", "async", "state-preservation"})


def _normalize_premise_item(item):
    if isinstance(item, str):
        stripped = item.strip()
        if not stripped:
            raise ValueError("progress/fairness premise must be a nonempty string")
        return stripped
    if isinstance(item, dict):
        if "category" in item and "statement" in item:
            scope = str(item.get("scope", "entry")).strip()
            cat = str(item["category"]).strip()
            stmt = str(item["statement"]).strip()
            if not cat or not stmt or not scope:
                raise ValueError("structured progress/fairness premise requires nonempty category, statement, scope")
            return f"{cat}:{scope}:{stmt}"
        return canonical_digest(item)
    raise ValueError(f"unsupported progress/fairness premise: {item!r}")


def normalize_progress_premises(premises):
    """Normalize global and per-target fairness/progress premises deterministically.

    Accepts None, a list/tuple of premise strings (or 'TARGET_ID=premise' pairs
    or SchedulingPremise-like dicts), or a dict mapping target_id / '__global__'
    to lists of premises.
    """
    global_set = set()
    per_target = defaultdict(set)
    if premises is None:
        return [], {}
    if isinstance(premises, dict):
        for key, values in premises.items():
            if not isinstance(key, str) or not key:
                raise ValueError("progress_premises dict keys must be nonempty strings")
            if isinstance(values, (str, dict)):
                items = [values]
            elif isinstance(values, (list, tuple, set)):
                items = list(values)
            else:
                raise ValueError(f"progress_premises for {key!r} must be a sequence of premises")
            for val in items:
                norm = _normalize_premise_item(val)
                if key in {"__global__", "*"}:
                    global_set.add(norm)
                else:
                    per_target[key].add(norm)
    elif isinstance(premises, (list, tuple, set)):
        for item in premises:
            if isinstance(item, str) and "=" in item and (
                item.startswith("clang:") or item.startswith("rustc:")
            ):
                tid, _, raw = item.partition("=")
                per_target[tid].add(_normalize_premise_item(raw))
            else:
                global_set.add(_normalize_premise_item(item))
    else:
        raise ValueError("progress_premises must be None, a sequence, or a dict")
    return sorted(global_set), {k: sorted(v) for k, v in sorted(per_target.items())}


def _extract_macro_template_evidence(unit, profile=None):
    receipt = unit.get("source_receipt") if isinstance(unit.get("source_receipt"), dict) else {}
    freshness = unit.get("freshness") if isinstance(unit.get("freshness"), dict) else {}
    config = profile.get("configuration") if isinstance(profile, dict) and isinstance(profile.get("configuration"), dict) else {}
    unit_evidence = {}
    for key in (
        "observing_contexts",
        "macro_expansions",
        "template_expansions",
        "expanded_macros",
        "macro_fingerprint",
        "template_fingerprint",
        "preprocessor_fingerprint",
        "macro_version",
    ):
        if key in receipt and receipt[key] is not None:
            unit_evidence[key] = receipt[key]
        if key in unit and unit[key] is not None:
            unit_evidence[key] = unit[key]
        if key in freshness and freshness[key] is not None:
            unit_evidence[key] = freshness[key]
    profile_macro_evidence = {}
    for key in ("macros", "defines", "features", "templates", "template_instantiations"):
        if key in config and config[key] is not None:
            profile_macro_evidence[key] = config[key]
    payload = {
        "unit": unit_evidence,
        "profile": profile_macro_evidence,
    }
    return payload, canonical_digest(payload)


def _extract_model_evidence(unit, *, strategy_identity=None, type_contracts=None):
    contract = unit.get("contract") if isinstance(unit.get("contract"), dict) else {}
    models = contract.get("models") if isinstance(contract.get("models"), dict) else {}
    payload = {
        "contract_models": models,
        "strategy_identity": strategy_identity,
        "type_contracts": type_contracts if type_contracts is not None else contract.get("type_contracts"),
    }
    return payload, canonical_digest(payload)


def extract_unit_progress_premises(unit, *, global_premises=(), per_target_premises=None):
    """Collect all normalized fairness/progress premises bound to a unit."""
    collected = set(global_premises)
    tid = unit["target_id"]
    if per_target_premises and tid in per_target_premises:
        collected.update(per_target_premises[tid])
    for container in (
        unit,
        unit.get("source_receipt") if isinstance(unit.get("source_receipt"), dict) else {},
        unit.get("contract") if isinstance(unit.get("contract"), dict) else {},
        (unit.get("contract") or {}).get("models")
        if isinstance((unit.get("contract") or {}).get("models"), dict)
        else {},
    ):
        for field in ("progress_premises", "fairness_premises"):
            raw = container.get(field)
            if isinstance(raw, (list, tuple)):
                for item in raw:
                    collected.add(_normalize_premise_item(item))
            elif isinstance(raw, dict):
                g, pt = normalize_progress_premises(raw)
                collected.update(g)
                collected.update(pt.get(tid, ()))
    return sorted(collected)


def normalize_strategy_inputs(
    ir,
    contracts,
    joined,
    *,
    strategy_name,
    strategy_identity=None,
    source_evidence=None,
    progress_premises=None,
):
    """Normalize C++ IR + typed sidecar contracts into the incremental selection schema.

    Supports scalar, lifetime, async, and state-preservation strategies uniformly
    without substituting handwritten models or dropping dependency metadata.
    """
    if strategy_name not in VALID_STRATEGIES:
        raise ValueError(f"unknown verification strategy: {strategy_name!r}")
    global_premises, per_target_premises = normalize_progress_premises(progress_premises)
    strategy_assumptions = list((strategy_identity or {}).get("external_assumptions", ()))
    toolchain = ir.get("toolchain", {})
    impl = ir.get("implementation", {})
    compiler_fp = canonical_digest(toolchain)
    frontend_fp = canonical_digest(impl)
    type_contracts = contracts.get("types", {})

    norm_profiles = []
    for profile in ir.get("profiles", []):
        pid = profile["id"]
        profile_fp = profile.get("input_fingerprint") or canonical_digest({"profile_id": pid})
        supporting_fp = canonical_digest({
            "supporting_definitions": profile.get("supporting_definitions", []),
            "native_supporting_definitions": profile.get("native_supporting_definitions", []),
            "selected_definitions": ir.get("selected_definitions", []),
            "native_lifecycle_owners": ir.get("native_lifecycle_owners", []),
        })
        configuration = {
            "profile_id": pid,
            "input_fingerprint": profile_fp,
            "definitions": ir.get("profile_definitions", {}),
            "supporting_fingerprint": supporting_fp,
        }
        if isinstance(profile.get("configuration"), dict):
            configuration["profile_configuration"] = profile["configuration"]
            for key in ("macros", "defines", "features", "flags", "templates"):
                if key in profile["configuration"]:
                    configuration[key] = profile["configuration"][key]

        names_by_id = {}
        for group_key in ("functions", "supporting_definitions", "native_supporting_definitions"):
            for entry in profile.get(group_key, ()):
                if isinstance(entry, dict) and entry.get("id"):
                    names_by_id[entry["id"]] = entry.get("qualified_name") or entry["id"]

        units = []
        for fn in profile.get("functions", []):
            tid = fn["id"]
            contract = joined.get((pid, tid), {})
            deps_present = "dependencies" in fn and isinstance(fn.get("dependencies"), list)
            norm_deps = []
            if deps_present:
                for dep in fn["dependencies"]:
                    kind = dep.get("kind", "internal")
                    if kind not in {"internal", "external", "intrinsic", "unresolved"}:
                        kind = "external" if dep.get("external") else "internal"
                    status = dep.get("status", "extracted" if fn.get("closure_status") == "extracted" else "incomplete")
                    dep_tid = dep.get("target_id") or dep.get("target") or dep.get("id") or dep.get("qualified_name") or ""
                    dep_qname = dep.get("qualified_name") or dep.get("name") or names_by_id.get(dep_tid) or dep_tid
                    norm_deps.append({
                        "target_id": dep_tid,
                        "qualified_name": dep_qname,
                        "kind": kind,
                        "status": status,
                        "used_as_axiom": bool(dep.get("used_as_axiom", False)),
                        **(
                            {"dependency_fingerprint": dep["dependency_fingerprint"]}
                            if "dependency_fingerprint" in dep
                            else {}
                        ),
                    })
            params = [
                {"id": p.get("id", f"p{idx}"), "name": p.get("name", ""), "type": p.get("type", {})}
                for idx, p in enumerate(fn.get("parameters", []))
            ]
            assumptions = sorted(set(fn.get("assumptions", [])) | set(strategy_assumptions))
            receipt = {
                "language": "cpp",
                "strategy": strategy_name,
                "canonical_signature": fn.get("canonical_signature") or fn.get("qualified_name", tid),
                "observing_contexts": fn.get("observing_contexts", []),
            }
            for extra_key in (
                "macro_expansions",
                "template_expansions",
                "expanded_macros",
                "macro_fingerprint",
                "template_fingerprint",
                "preprocessor_fingerprint",
                "sidecar_file",
                "usr",
                "noexcept",
            ):
                if extra_key in fn:
                    receipt[extra_key] = fn[extra_key]
            if source_evidence is not None:
                receipt["source_evidence"] = source_evidence

            unit_contract = {
                "status": contract.get("status", "pending"),
                "contract_fingerprint": contract.get("contract_fingerprint") or canonical_digest(contract),
                "models": contract.get("models", {}),
                "type_contracts": type_contracts,
            }
            if "progress_premises" in contract:
                unit_contract["progress_premises"] = contract["progress_premises"]
            if "fairness_premises" in contract:
                unit_contract["fairness_premises"] = contract["fairness_premises"]

            unit = {
                "target_id": tid,
                "qualified_name": fn.get("qualified_name", tid),
                "language": "cpp",
                "profile_id": pid,
                "extraction_status": fn.get("extraction_status", "extracted"),
                "closure_status": fn.get("closure_status", "incomplete"),
                "parameters": params,
                "result_type": fn.get("result_type", {"kind": "void"}),
                "assumptions": assumptions,
                "contract": unit_contract,
                "freshness": {
                    "source_fingerprint": fn["source_fingerprint"],
                    "contract_fingerprint": unit_contract["contract_fingerprint"],
                    "ir_fingerprint": fn["ir_fingerprint"],
                    "dependency_fingerprint": fn["dependency_fingerprint"],
                    "profile_input_fingerprint": profile_fp,
                    "compiler_fingerprint": compiler_fp,
                    "frontend_fingerprint": frontend_fp,
                },
                "source_receipt": receipt,
                "dependency_closure_complete": bool(fn.get("dependency_closure_complete", True)) and deps_present,
            }
            if deps_present:
                unit["dependencies"] = norm_deps
            if "progress_premises" in fn:
                unit["progress_premises"] = fn["progress_premises"]
            if "fairness_premises" in fn:
                unit["fairness_premises"] = fn["fairness_premises"]
            unit["progress_premises"] = extract_unit_progress_premises(
                unit, global_premises=global_premises, per_target_premises=per_target_premises
            )
            units.append(unit)

        norm_profiles.append({
            "id": pid,
            "status": profile["status"],
            "reason": profile.get("reason"),
            "input_fingerprint": profile_fp,
            "bind_profile_input_fingerprint": True,
            "configuration": configuration,
            "units": units,
        })

    return {
        "schema_version": ir.get("schema_version", 1),
        "kind": "normalized-strategy-input",
        "semantics": ir.get("semantics", ""),
        "language": "cpp",
        "strategy": strategy_name,
        "frontend": {
            "name": "cpp-clang-ir",
            "implementation": impl,
            "compiler_identity": toolchain,
        },
        "toolchain": toolchain,
        "profiles": norm_profiles,
        "metadata": {
            "progress_premises": global_premises,
            "per_target_progress_premises": per_target_premises,
        },
    }


def build_dependency_graph(bundle):
    """Extract directed dependency edges, reverse caller edges, and closure completeness per profile."""
    profiles = {}
    for profile in bundle["profiles"]:
        pid = profile["id"]
        forward = {}
        reverse = defaultdict(set)
        known_targets = {u["target_id"] for u in profile["units"]}
        incomplete_units = []
        unknown_callees = []
        missing_dependency_edges = []
        widening_causes = set()

        for unit in profile["units"]:
            tid = unit["target_id"]
            edges = []
            raw_deps = unit.get("dependencies")
            if raw_deps is None or not isinstance(raw_deps, list):
                incomplete_units.append(tid)
                missing_dependency_edges.append(tid)
                widening_causes.add("missing-dependency-edges")
                raw_deps = []
            if unit.get("dependency_closure_complete") is False:
                incomplete_units.append(tid)
                missing_dependency_edges.append(tid)
                widening_causes.add("incomplete-dependency-closure")

            dep_ids = set()
            for dep in raw_deps:
                callee_id = dep.get("target_id") or dep.get("target") or dep.get("id") or ""
                dep_kind = dep.get("kind", "unresolved")
                dep_status = dep.get("status", "incomplete")
                edges.append({
                    "target_id": callee_id,
                    "qualified_name": dep.get("qualified_name", callee_id),
                    "kind": dep_kind,
                    "status": dep_status,
                })
                if callee_id:
                    dep_ids.add(callee_id)
                    reverse[callee_id].add(tid)
                if not callee_id or dep_kind == "unresolved" or dep_status in {"incomplete", "unsupported", "missing"}:
                    incomplete_units.append(tid)
                    unknown_callees.append({
                        "caller": tid,
                        "target_id": callee_id,
                        "qualified_name": dep.get("qualified_name", ""),
                        "kind": dep_kind,
                        "status": dep_status,
                    })
                    widening_causes.add("unknown-callee")
                elif dep_kind == "internal" and callee_id not in known_targets:
                    incomplete_units.append(tid)
                    unknown_callees.append({
                        "caller": tid,
                        "target_id": callee_id,
                        "qualified_name": dep.get("qualified_name", ""),
                        "kind": dep_kind,
                        "status": "missing-target",
                    })
                    widening_causes.add("unknown-callee")
                    widening_causes.add("missing-dependency-edges")

            receipt = unit.get("source_receipt") if isinstance(unit.get("source_receipt"), dict) else {}
            for site in receipt.get("expanded_calls", ()):
                site_tid = site.get("target_id") if isinstance(site, dict) else None
                if not site_tid or site_tid not in dep_ids or site_tid not in known_targets:
                    incomplete_units.append(tid)
                    missing_dependency_edges.append(tid)
                    widening_causes.add("missing-dependency-edges")

            if unit.get("extraction_status") == "incomplete" or unit.get("closure_status") == "incomplete":
                incomplete_units.append(tid)
                widening_causes.add("incomplete-dependency-closure")

            forward[tid] = sorted(edges, key=lambda e: (e["target_id"], e["qualified_name"]))

        profiles[pid] = {
            "status": profile["status"],
            "known_targets": sorted(known_targets),
            "forward": forward,
            "reverse": {k: sorted(v) for k, v in sorted(reverse.items())},
            "incomplete_units": sorted(set(incomplete_units)),
            "unknown_callees": sorted(
                unknown_callees, key=lambda c: (c["caller"], c["target_id"], c["qualified_name"])
            ),
            "missing_dependency_edges": sorted(set(missing_dependency_edges)),
            "widening_causes": sorted(widening_causes),
            "graph_complete": (
                profile["status"] == "extracted"
                and not incomplete_units
                and not unknown_callees
                and not missing_dependency_edges
            ),
        }
    return {
        "schema_version": 1,
        "language": bundle["language"],
        "profiles": profiles,
    }


def _dependency_evidence_for_unit(
    unit,
    dep_key_map,
    *,
    units_by_id=None,
    compositions=None,
    allow_modular_summary_reuse=False,
    cycle_edges=None,
    global_premises=(),
    per_target_premises=None,
):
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
                "callee_assumptions": sorted(callee_u["assumptions"]),
                "callee_progress_premises": extract_unit_progress_premises(
                    callee_u,
                    global_premises=global_premises,
                    per_target_premises=per_target_premises,
                ),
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


def compute_theorem_digest(
    *,
    target_id,
    profile_id,
    strategy,
    ir_fingerprint,
    contract_fingerprint,
    semantics,
    proof_scope,
    assumptions,
    progress_premises,
    model_fingerprint,
):
    """Canonical digest identifying the exact theorem, assumptions, premises, and model."""
    return canonical_digest({
        "target_id": target_id,
        "profile_id": profile_id,
        "strategy": strategy,
        "ir_fingerprint": ir_fingerprint,
        "contract_fingerprint": contract_fingerprint,
        "semantics": semantics,
        "proof_scope": proof_scope,
        "assumptions": sorted(set(assumptions)),
        "progress_premises": sorted(set(progress_premises)),
        "model_fingerprint": model_fingerprint,
    })


def compute_proof_input_key(
    bundle,
    profile,
    unit,
    *,
    tool_identity,
    verifier_identity,
    proof_scope="full",
    dependency_evidence=None,
    strategy=None,
    strategy_identity=None,
    progress_premises=None,
):
    """Compute a versioned proof input key binding every input a theorem relies on."""
    resolved_strategy = strategy or bundle.get("strategy") or "shared"
    if resolved_strategy not in VALID_STRATEGIES:
        raise ValueError(f"unknown verification strategy: {resolved_strategy!r}")

    global_premises, per_target_premises = normalize_progress_premises(progress_premises)
    bundle_meta = bundle.get("metadata") if isinstance(bundle.get("metadata"), dict) else {}
    if bundle_meta.get("progress_premises"):
        bg, bpt = normalize_progress_premises(bundle_meta.get("progress_premises"))
        global_premises = sorted(set(global_premises) | set(bg))
        for k, v in bpt.items():
            per_target_premises[k] = sorted(set(per_target_premises.get(k, ())) | set(v))
    if isinstance(bundle_meta.get("per_target_progress_premises"), dict):
        for k, v in bundle_meta["per_target_progress_premises"].items():
            per_target_premises[k] = sorted(set(per_target_premises.get(k, ())) | set(v))

    unit_premises = extract_unit_progress_premises(
        unit, global_premises=global_premises, per_target_premises=per_target_premises
    )
    macro_template_ev, macro_template_fp = _extract_macro_template_evidence(unit, profile)
    model_ev, model_fp = _extract_model_evidence(unit, strategy_identity=strategy_identity)
    assumptions = sorted(set(unit.get("assumptions", [])))

    bind_input_fp = bool(
        profile.get("bind_profile_input_fingerprint")
        or (bundle.get("kind") != "shared-verification-input" and profile.get("input_fingerprint") is not None)
    )
    payload = {
        "key_version": PROOF_INPUT_KEY_VERSION,
        "proof_scope": proof_scope,
        "strategy": resolved_strategy,
        "strategy_identity": strategy_identity,
        "language": bundle["language"],
        "schema_version": bundle["schema_version"],
        "semantics": bundle["semantics"],
        "profile_id": profile["id"],
        "profile_configuration": profile["configuration"],
        **({"profile_input_fingerprint": profile.get("input_fingerprint")} if bind_input_fp else {}),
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
        "macro_template_evidence": macro_template_ev,
        "model_evidence": model_ev,
        "frontend": bundle["frontend"],
        "toolchain": bundle["toolchain"],
        "tool_identity": tool_identity,
        "verifier_identity": verifier_identity,
        "assumptions": assumptions,
        "progress_premises": unit_premises,
        "dependency_evidence": dependency_evidence or [],
    }
    digest = canonical_digest(payload)
    return {
        "version": PROOF_INPUT_KEY_VERSION,
        "key": f"pik:v{PROOF_INPUT_KEY_VERSION}:{digest}",
        "digest": digest,
        "strategy": resolved_strategy,
        "macro_template_fingerprint": macro_template_fp,
        "model_fingerprint": model_fp,
        "progress_premises": unit_premises,
        "assumptions": assumptions,
        "theorem_digest": compute_theorem_digest(
            target_id=unit["target_id"],
            profile_id=profile["id"],
            strategy=resolved_strategy,
            ir_fingerprint=unit["freshness"]["ir_fingerprint"],
            contract_fingerprint=unit["freshness"]["contract_fingerprint"],
            semantics=bundle["semantics"],
            proof_scope=proof_scope,
            assumptions=assumptions,
            progress_premises=unit_premises,
            model_fingerprint=model_fp,
        ),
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
    3. The callee's contract summary, external assumptions, fairness/progress
       premises, macro/template expansion, and model inputs are unchanged, AND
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
    if sorted(callee_before.get("assumptions", [])) != sorted(callee_after.get("assumptions", [])):
        return False
    if sorted(callee_before.get("progress_premises", [])) != sorted(callee_after.get("progress_premises", [])):
        return False
    if (
        "macro_template_fingerprint" in callee_before
        and "macro_template_fingerprint" in callee_after
        and callee_before["macro_template_fingerprint"] != callee_after["macro_template_fingerprint"]
    ):
        return False
    if (
        "model_fingerprint" in callee_before
        and "model_fingerprint" in callee_after
        and callee_before["model_fingerprint"] != callee_after["model_fingerprint"]
    ):
        return False
    if callee_after.get("new_outcome") != "proved":
        return False
    return True


def _global_env_components(bundle, tool_identity, verifier_identity, proof_scope, *, strategy, strategy_identity, global_premises):
    return {
        "key_version": PROOF_INPUT_KEY_VERSION,
        "language": bundle["language"],
        "schema_version": bundle["schema_version"],
        "semantics": bundle["semantics"],
        "strategy": strategy,
        "strategy_identity": strategy_identity,
        "frontend": bundle["frontend"],
        "toolchain": bundle["toolchain"],
        "tool_identity": tool_identity,
        "verifier_identity": verifier_identity,
        "proof_scope": proof_scope,
        "progress_premises": list(global_premises),
    }


def _global_env_fingerprint(bundle, tool_identity, verifier_identity, proof_scope, *, strategy, strategy_identity, global_premises):
    return canonical_digest(
        _global_env_components(
            bundle,
            tool_identity,
            verifier_identity,
            proof_scope,
            strategy=strategy,
            strategy_identity=strategy_identity,
            global_premises=global_premises,
        )
    )


def _prev_graph_is_consistent(prev_graph, prev_units):
    if not isinstance(prev_graph, dict):
        return False
    forward = prev_graph.get("forward")
    reverse = prev_graph.get("reverse")
    if not isinstance(forward, dict) or not isinstance(reverse, dict):
        return False
    for tid in prev_units:
        if tid not in forward or not isinstance(forward[tid], list):
            return False
        for edge in forward[tid]:
            if not isinstance(edge, dict) or not edge.get("target_id"):
                return False
            callee = edge["target_id"]
            if tid not in reverse.get(callee, ()):
                return False
    return True


def select_affected_contracts(
    current_bundle,
    previous_index,
    *,
    tool_identity,
    verifier_identity,
    proof_scope="full",
    strategy=None,
    strategy_identity=None,
    progress_premises=None,
    allow_modular_summary_reuse=False,
    checked_compositions=None,
):
    """Conservatively select changed contracted definitions and transitively affected callers.

    Broadens to full profile scope whenever global semantics, strategy, model,
    fairness/progress premises, frontend, compiler, checker, verifier, or
    profile/macro/feature configuration changes, or whenever dependency
    closures are incomplete (unknown callees, missing dependency edges).
    """
    resolved_strategy = strategy or current_bundle.get("strategy") or "shared"
    if resolved_strategy not in VALID_STRATEGIES:
        raise ValueError(f"unknown verification strategy: {resolved_strategy!r}")

    global_premises, per_target_premises = normalize_progress_premises(progress_premises)
    bundle_meta = current_bundle.get("metadata") if isinstance(current_bundle.get("metadata"), dict) else {}
    if bundle_meta.get("progress_premises"):
        bg, bpt = normalize_progress_premises(bundle_meta.get("progress_premises"))
        global_premises = sorted(set(global_premises) | set(bg))
        for k, v in bpt.items():
            per_target_premises[k] = sorted(set(per_target_premises.get(k, ())) | set(v))
    if isinstance(bundle_meta.get("per_target_progress_premises"), dict):
        for k, v in bundle_meta["per_target_progress_premises"].items():
            per_target_premises[k] = sorted(set(per_target_premises.get(k, ())) | set(v))

    current_graph = build_dependency_graph(current_bundle)
    env_fp = _global_env_fingerprint(
        current_bundle,
        tool_identity,
        verifier_identity,
        proof_scope,
        strategy=resolved_strategy,
        strategy_identity=strategy_identity,
        global_premises=global_premises,
    )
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
                "widened_reasons": [],
                "graph_complete": False,
                "unknown_callees": [],
                "missing_dependency_edges": [],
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
        bind_input_fp = bool(
            profile.get("bind_profile_input_fingerprint")
            or (current_bundle.get("kind") != "shared-verification-input" and profile.get("input_fingerprint") is not None)
        )
        prev_input_fp = prev_profile.get("input_fingerprint") if isinstance(prev_profile, dict) else None
        curr_input_fp = profile.get("input_fingerprint")
        p_graph = current_graph["profiles"][pid]
        prev_graph = ((previous_index or {}).get("dependency_graph", {}).get("profiles", {})).get(pid, {})

        units_by_id = {u["target_id"]: u for u in profile["units"]}
        compositions = checked_compositions or {}
        base_keys = {}
        leaf_keys = {}
        for unit in profile["units"]:
            tid = unit["target_id"]
            info = compute_proof_input_key(
                current_bundle,
                profile,
                unit,
                tool_identity=tool_identity,
                verifier_identity=verifier_identity,
                proof_scope=proof_scope,
                strategy=resolved_strategy,
                strategy_identity=strategy_identity,
                progress_premises={"__global__": global_premises, **per_target_premises},
            )
            # Leaves have empty evidence in both passes. Publish their complete
            # records only when visited to preserve dependency traversal order.
            if units_by_id[tid].get("dependencies", []) == []:
                info["base_key"] = info["key"]
                leaf_keys[tid] = info
            else:
                base_keys[tid] = info["key"]

        proof_input_keys = {}
        visiting = set()

        def _compute_full_key(tid):
            if tid in proof_input_keys:
                return proof_input_keys[tid]
            if tid in leaf_keys:
                proof_input_keys[tid] = leaf_keys.pop(tid)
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
                global_premises=global_premises,
                per_target_premises=per_target_premises,
            )
            info = compute_proof_input_key(
                current_bundle,
                profile,
                unit,
                tool_identity=tool_identity,
                verifier_identity=verifier_identity,
                proof_scope=proof_scope,
                dependency_evidence=dep_ev,
                strategy=resolved_strategy,
                strategy_identity=strategy_identity,
                progress_premises={"__global__": global_premises, **per_target_premises},
            )
            info["base_key"] = base_keys[tid]
            visiting.remove(tid)
            proof_input_keys[tid] = info
            return info

        for unit in profile["units"]:
            _compute_full_key(unit["target_id"])

        all_ids = [u["target_id"] for u in profile["units"]]
        widened_reasons = []
        broaden_reason = None

        if previous_index is None:
            broaden_reason = "no previous verification index"
            widened_reasons.append("missing-previous-index")
        elif global_invalidated:
            broaden_reason = "shared semantics, strategy, model, progress premise, compiler, toolchain, checker, or verifier identity changed"
            if previous_index.get("strategy") and previous_index.get("strategy") != resolved_strategy:
                widened_reasons.append("strategy-changed")
            if previous_index.get("progress_premises", []) != global_premises:
                widened_reasons.append("fairness-or-progress-premise-changed")
            widened_reasons.append("global-environment-or-toolchain-changed")
        elif (
            prev_profile is None
            or prev_config_fp != curr_config_fp
            or (bind_input_fp and prev_input_fp != curr_input_fp)
        ):
            broaden_reason = "profile configuration, macro/feature settings, or profile input changed"
            if bind_input_fp and prev_profile is not None and prev_input_fp != curr_input_fp:
                widened_reasons.append("profile-input-fingerprint-changed")
            widened_reasons.append("profile-configuration-or-feature-change")

        if not p_graph["graph_complete"]:
            if broaden_reason is None:
                broaden_reason = "dependency graph is incomplete; broadening conservatively"
            for cause in p_graph["widening_causes"]:
                if cause not in widened_reasons:
                    widened_reasons.append(cause)
            if not p_graph["widening_causes"]:
                widened_reasons.append("incomplete-dependency-closure")
        elif previous_index is not None and (
            not prev_graph.get("graph_complete", False)
            or (isinstance(prev_profile, dict) and not _prev_graph_is_consistent(prev_graph, prev_profile.get("units", {})))
        ):
            if broaden_reason is None:
                broaden_reason = "previous dependency graph is incomplete or missing edges; broadening conservatively"
            widened_reasons.append("missing-dependency-edges")

        if broaden_reason is not None:
            selections[pid] = {
                "status": "extracted",
                "broadened_to_full": True,
                "broaden_reason": broaden_reason,
                "widened_reasons": sorted(set(widened_reasons)),
                "graph_complete": p_graph["graph_complete"],
                "unknown_callees": p_graph["unknown_callees"],
                "missing_dependency_edges": p_graph["missing_dependency_edges"],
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
        unit_change_reasons = {}

        for tid, unit in units_by_id.items():
            prev = prev_units.get(tid)
            if prev is None:
                directly_changed.add(tid)
                unit_change_reasons[tid] = ["new-target"]
                continue
            prev_base = prev.get("base_key") or prev.get("proof_input_key")
            key_info = proof_input_keys[tid]
            curr_base = key_info["base_key"]
            reasons = []
            if prev_base != curr_base:
                reasons.append("proof-input-key-changed")
            if prev.get("source_fingerprint") != unit["freshness"]["source_fingerprint"]:
                reasons.append("source-changed")
            if prev.get("contract_fingerprint") != unit["freshness"]["contract_fingerprint"]:
                reasons.append("contract-changed")
            if prev.get("ir_fingerprint") != unit["freshness"]["ir_fingerprint"]:
                reasons.append("ir-body-changed")
            if (
                "dependency_fingerprint" in prev
                and prev.get("dependency_fingerprint") != unit["freshness"]["dependency_fingerprint"]
            ):
                reasons.append("dependency-fingerprint-changed")
            if sorted(prev.get("assumptions", [])) != key_info["assumptions"]:
                reasons.append("assumptions-changed")
            if sorted(prev.get("progress_premises", [])) != key_info["progress_premises"]:
                reasons.append("fairness-or-progress-premise-changed")
            if (
                "macro_template_fingerprint" in prev
                and prev.get("macro_template_fingerprint") != key_info["macro_template_fingerprint"]
            ):
                reasons.append("macro-or-template-expansion-changed")
            if (
                "model_fingerprint" in prev
                and prev.get("model_fingerprint") != key_info["model_fingerprint"]
            ):
                reasons.append("model-changed")
            if proof_scope == "full" and prev.get("outcome") not in {"proved", "conditional"}:
                reasons.append("previous-outcome-not-passing")
            if (
                proof_scope == "source-contracts"
                and "source_contract_status" in prev
                and prev.get("source_contract_status") != "checked"
            ):
                reasons.append("previous-source-contract-not-checked")

            if reasons:
                directly_changed.add(tid)
                unit_change_reasons[tid] = reasons
                if (
                    prev.get("contract_fingerprint") == unit["freshness"]["contract_fingerprint"]
                    and sorted(prev.get("assumptions", [])) == key_info["assumptions"]
                    and sorted(prev.get("progress_premises", [])) == key_info["progress_premises"]
                    and prev.get("ir_fingerprint") != unit["freshness"]["ir_fingerprint"]
                    and "macro-or-template-expansion-changed" not in reasons
                    and "model-changed" not in reasons
                    and "previous-outcome-not-passing" not in reasons
                ):
                    body_only_changed.add(tid)

        removed_ids = set(prev_units.keys()) - set(units_by_id.keys())

        combined_reverse = defaultdict(set)
        for src_graph in (prev_graph.get("reverse", {}), p_graph.get("reverse", {})):
            for callee, callers in src_graph.items():
                combined_reverse[callee].update(callers)

        affected_callers = set()
        queue = deque(directly_changed | removed_ids)
        visited = set(directly_changed | removed_ids)

        while queue:
            callee = queue.popleft()
            for caller in combined_reverse.get(callee, ()):
                if caller not in units_by_id or caller in visited:
                    continue
                if callee in body_only_changed:
                    caller_unit = units_by_id[caller]
                    callee_before = prev_units.get(callee, {})
                    callee_key = proof_input_keys[callee]
                    callee_after = {
                        "target_id": callee,
                        "contract_fingerprint": units_by_id[callee]["freshness"]["contract_fingerprint"],
                        "assumptions": callee_key["assumptions"],
                        "progress_premises": callee_key["progress_premises"],
                        "macro_template_fingerprint": callee_key["macro_template_fingerprint"],
                        "model_fingerprint": callee_key["model_fingerprint"],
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
            "widened_reasons": [],
            "graph_complete": p_graph["graph_complete"],
            "unknown_callees": p_graph["unknown_callees"],
            "missing_dependency_edges": p_graph["missing_dependency_edges"],
            "directly_changed": sorted(directly_changed),
            "affected_callers": sorted(affected_callers),
            "selected_targets": sorted(selected),
            "reusable_candidates": reusable,
            "unit_change_reasons": unit_change_reasons,
            "proof_input_keys": proof_input_keys,
        }

    return {
        "schema_version": 1,
        "strategy": resolved_strategy,
        "progress_premises": global_premises,
        "global_env_fingerprint": env_fp,
        "dependency_graph": current_graph,
        "profiles": selections,
    }
