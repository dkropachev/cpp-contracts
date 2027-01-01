//! Bottom-up SCC / topological workspace call-graph & drop closure (#500 B-2).
//!
//! Promotes `Conditional` functions whose ONLY remaining boundary is
//! `mir-exits-delegated-callees` to unconditional `Proved` iff:
//! 1. The function is NOT part of any recursive call-graph cycle (Tarjan SCC check),
//! 2. Its local MIR CFG is acyclic (`is_acyclic == true`) and has no external/allocator drops,
//! 3. Every non-sysroot callee and every local `Drop::drop` callee in its call graph
//!    is ALREADY unconditionally `Proved` in the verified workspace.
//!
//! Any function calling an external crate, FFI, OS/allocator helper, open-world trait
//! method, `exits(unwind)` callee, or cyclic recursion stays honestly `Conditional`.

use contracts_frontend_rust::RustExtractionReport;
use contracts_schema::ProofStatus;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::model::TargetVerdict;

const DELEGATED_BOUNDARY_ID: &str = "mir-exits-delegated-callees";
const UNWIND_BOUNDARY_ID: &str = "mir-exits-unwind-cleanup-only";

// Interprocedural checks can invalidate a previously accepted local proof.
// Removing all its receipts also removes the independent progress witness.
fn invalidate(v: &mut TargetVerdict) {
    v.proof_status = ProofStatus::Violated;
    v.theorem_names.clear();
    v.antt_receipt = None;
    v.conjunct_receipts.clear();
    v.progress.outcome = ProofStatus::Unproved;
    v.progress.premises.clear();
    v.async_progress = None;
}

#[derive(Debug, Default)]
struct FunctionClosureInfo<'a> {
    is_acyclic: bool,
    has_external_drop: bool,
    unresolved_callees: BTreeSet<&'a str>,
    local_drops: BTreeSet<&'a str>,
    candidates: Vec<usize>,
}

impl<'a> FunctionClosureInfo<'a> {
    fn dependencies(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.unresolved_callees.union(&self.local_drops).copied()
    }
}

fn collect_closure_info<'a>(mir_safety: &'a Value, info: &mut FunctionClosureInfo<'a>) {
    if !mir_safety
        .get("is_acyclic")
        .and_then(Value::as_bool)
        .unwrap_or(false)
    {
        info.is_acyclic = false;
    }
    let verified_sysroot: BTreeSet<&str> = mir_safety
        .get("verified_sysroot_callees")
        .and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();

    if let Some(qnames) = mir_safety
        .get("callee_qualified_names")
        .and_then(Value::as_array)
    {
        for q in qnames.iter().filter_map(Value::as_str) {
            if !q.is_empty() && !verified_sysroot.contains(q) {
                info.unresolved_callees.insert(q);
            }
        }
    } else if let Some(callees) = mir_safety.get("callees").and_then(Value::as_array) {
        for c in callees.iter().filter_map(Value::as_str) {
            if !c.is_empty() && !verified_sysroot.contains(c) {
                info.unresolved_callees.insert(c);
            }
        }
    }

    if let Some(dgi) = mir_safety.get("drop_glue_info").and_then(Value::as_object) {
        if dgi
            .get("has_external_drop")
            .and_then(Value::as_bool)
            .unwrap_or(false)
        {
            info.has_external_drop = true;
        }
        if let Some(lds) = dgi.get("local_drops").and_then(Value::as_array) {
            for ld in lds.iter().filter_map(Value::as_str) {
                if !ld.is_empty() {
                    info.local_drops.insert(ld);
                }
            }
        }
    } else if mir_safety
        .get("normal_drops")
        .and_then(Value::as_array)
        .is_some_and(|a| !a.is_empty())
    {
        info.has_external_drop = true;
    }

    for key in ["closures", "coroutine_bodies"] {
        if let Some(children) = mir_safety.get(key).and_then(Value::as_array) {
            for ch in children {
                if let Some(csum) = ch.get("mir_safety").filter(|v| v.is_object()) {
                    collect_closure_info(csum, info);
                }
            }
        }
    }
}

type Graph<'a> = BTreeMap<&'a str, FunctionClosureInfo<'a>>;

/// Tarjan completes dependencies before callers. Emit only singleton components
/// without self-loops, since recursive functions are never promotion candidates.
fn acyclic_order<'a>(graph: &Graph<'a>) -> Vec<&'a str> {
    #[derive(Default)]
    struct State<'a> {
        indices: BTreeMap<&'a str, usize>,
        lowlink: BTreeMap<&'a str, usize>,
        on_stack: BTreeSet<&'a str>,
        stack: Vec<&'a str>,
        order: Vec<&'a str>,
    }

    fn strongconnect<'a>(v: &'a str, graph: &Graph<'a>, st: &mut State<'a>) {
        let idx = st.indices.len();
        st.indices.insert(v, idx);
        st.lowlink.insert(v, idx);
        st.stack.push(v);
        st.on_stack.insert(v);

        let mut self_loop = false;
        for w in graph[v].dependencies() {
            if w == v {
                self_loop = true;
                continue;
            }
            if !graph.contains_key(w) {
                continue;
            }
            let low_w = if !st.indices.contains_key(w) {
                strongconnect(w, graph, st);
                st.lowlink[w]
            } else if st.on_stack.contains(w) {
                st.indices[w]
            } else {
                continue;
            };
            let low_v = st.lowlink.get_mut(v).unwrap();
            *low_v = (*low_v).min(low_w);
        }

        if st.lowlink[v] == idx {
            if !self_loop && st.stack.last() == Some(&v) {
                st.order.push(v);
            }
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(w);
                if w == v {
                    break;
                }
            }
        }
    }

    let mut st = State::default();
    for &v in graph.keys() {
        if !st.indices.contains_key(v) {
            strongconnect(v, graph, &mut st);
        }
    }
    st.order
}

fn is_candidate(v: &TargetVerdict) -> bool {
    v.proof_status == ProofStatus::Conditional
        && v.active_boundaries.len() == 1
        && v.active_boundaries[0].boundary_id == DELEGATED_BOUNDARY_ID
}

fn is_unwind_verdict(v: &TargetVerdict) -> bool {
    v.active_boundaries
        .iter()
        .any(|b| b.boundary_id == UNWIND_BOUNDARY_ID)
}

/// Inter-procedural `exits(unwind)` propagation across one or more verified Rust crates
/// (and optional `--verify-dep` crates).
///
/// Any workspace function claiming panic-freedom (verified as `Proved` or `Conditional`
/// without `mir-exits-unwind-cleanup-only`) that directly or transitively calls an
/// `exits(unwind)` callee (local, workspace-sibling, or `--verify-dep`) or a panicking
/// local `Drop::drop` fails closed as `ProofStatus::Violated`.
///
/// Dependency functions in `dependency_target_ids` carry no user-declared panic-freedom
/// claim: if a dep function calls an `exits(unwind)` dep function, it is downgraded to
/// `mir-exits-unwind-cleanup-only` (`Conditional`) so its unwind propagates to workspace
/// callers without spuriously marking the upstream dependency crate `Violated`.
///
/// Returns the number of workspace verdicts downgraded to `ProofStatus::Violated`.
pub fn propagate_unwind_exits(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
    dependency_target_ids: &BTreeSet<String>,
) -> usize {
    let mut unwind_set = BTreeSet::new();
    let mut graph = Graph::new();
    for report in extractions {
        for raw in &report.extraction.functions {
            if !raw.mir_safety.is_object() {
                continue;
            }
            // This is a conservative rejection pass. If displays collide,
            // keep every possible unwind edge. Only a compiler target ID
            // can exempt a dependency from a workspace panic-free claim.
            let info = graph.entry(&raw.qualified_name).or_default();
            collect_closure_info(&raw.mir_safety, info);
            // A failed panic-free contract has no unwind boundary. Preserve
            // the explicit external risk when analyzing its callers anyway.
            super::structural::visit_mir_summaries(&raw.mir_safety, &mut |body| {
                if super::structural::external_panic_calls(body)
                    .next()
                    .is_some()
                {
                    unwind_set.insert(raw.qualified_name.clone());
                }
            });
        }
    }

    let mut verdict_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, v) in verdicts.iter().enumerate() {
        verdict_indices
            .entry(v.qualified_name.clone())
            .or_default()
            .push(idx);
        if is_unwind_verdict(v) {
            unwind_set.insert(v.qualified_name.clone());
        }
    }

    if unwind_set.is_empty() {
        return 0;
    }

    let mut violated_count = 0usize;
    loop {
        let mut newly_added: Vec<(String, String)> = Vec::new();
        for (&caller, info) in &graph {
            if unwind_set.contains(caller) {
                continue;
            }
            if let Some(bad_callee) = info.dependencies().find(|dep| unwind_set.contains(*dep)) {
                newly_added.push((caller.to_owned(), bad_callee.to_owned()));
            }
        }
        if newly_added.is_empty() {
            break;
        }
        for (caller, bad_callee) in newly_added {
            unwind_set.insert(caller.clone());
            let Some(indices) = verdict_indices.get(&caller) else {
                continue;
            };
            for &idx in indices {
                let v = &mut verdicts[idx];
                if !matches!(v.proof_status, ProofStatus::Proved | ProofStatus::Conditional)
                    || is_unwind_verdict(v)
                {
                    continue;
                }
                if dependency_target_ids.contains(&v.target_id) {
                    v.proof_status = ProofStatus::Conditional;
                    v.active_boundaries.push(crate::model::ActiveBoundary {
                        boundary_id: UNWIND_BOUNDARY_ID.to_string(),
                        category: "third_party".to_string(),
                        reason: "unwind-safety-not-panic-freedom".to_string(),
                        assumption_text: format!(
                            "--verify-dep function transitively calls potentially unwinding callee `{bad_callee}`; panic-freedom remains unproved"
                        ),
                    });
                } else {
                    invalidate(v);
                    let msg = format!(
                        "inter-procedural unwind violation: panic-free contract calls potentially unwinding callee `{bad_callee}`"
                    );
                    match v.diagnostic {
                        Some(ref mut d) if !d.is_empty() => {
                            d.push_str("; ");
                            d.push_str(&msg);
                        }
                        _ => v.diagnostic = Some(msg),
                    }
                    violated_count += 1;
                }
            }
        }
    }

    violated_count
}

#[derive(Debug, Clone)]
enum RequiresConjunct {
    Unsupported(String),
    ConstCmp {
        raw_expr: String,
        target: String, // e.g. "n" or "self.msb_ignore"
        op: &'static str,
        val: i128,
    },
    ParamCmp {
        raw_expr: String,
        lhs: String,
        op: &'static str,
        rhs: String,
    },
    DomainFact {
        raw_expr: String,
        target: String,
        required_fact: &'static str, // "duration_nonzero" | "duration_secs_ge1" | "float_finite" | "float_pos" | "float_nonneg"
    },
}

fn parse_float_lit(s: &str) -> Option<f64> {
    let stripped = s
        .strip_suffix("f64")
        .or_else(|| s.strip_suffix("f32"))
        .unwrap_or(s)
        .replace('_', "");
    if !(stripped.contains('.') || stripped.contains('e') || stripped.contains('E')) {
        return None;
    }
    stripped.parse::<f64>().ok().filter(|v| v.is_finite())
}

fn strip_matched_parens(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim();
        if !(trimmed.starts_with('(') && trimmed.ends_with(')')) {
            return trimmed;
        }
        let mut depth = 0i32;
        let mut wraps = true;
        for (idx, ch) in trimmed.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && idx + 1 < trimmed.len() {
                        wraps = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps {
            s = &trimmed[1..trimmed.len() - 1];
        } else {
            return trimmed;
        }
    }
}

fn parse_requires_conjuncts(expr: &str, out: &mut Vec<RequiresConjunct>) {
    let inner = strip_matched_parens(expr);
    if inner == "true" {
        return;
    }

    let mut depth = 0i32;
    let bytes = inner.as_bytes();
    let mut start = 0;
    let mut parts = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'&' if depth == 0 && bytes.get(i + 1) == Some(&b'&') => {
                parts.push(&inner[start..i]);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if !parts.is_empty() {
        parts.push(&inner[start..]);
        for p in parts {
            parse_requires_conjuncts(p, out);
        }
        return;
    }

    let inner_trim = strip_matched_parens(inner);
    if let Some(base) = inner_trim.strip_suffix(".is_finite()") {
        let b = strip_matched_parens(base);
        if !b.is_empty() {
            out.push(RequiresConjunct::DomainFact {
                raw_expr: inner_trim.to_string(),
                target: b.to_string(),
                required_fact: "float_finite",
            });
            return;
        }
    }

    for op in ["<=", ">=", "==", "!=", "<", ">"] {
        if let Some((lhs_raw, rhs_raw)) = inner.split_once(op) {
            let lhs = strip_matched_parens(lhs_raw);
            let rhs = strip_matched_parens(rhs_raw);
            if lhs.is_empty() || rhs.is_empty() {
                break;
            }
            if let Ok(v) = rhs.replace('_', "").parse::<i128>() {
                // WS-5: Duration accessor preconditions (`d.as_nanos() > 0`, `d.as_secs() >= 1`).
                let dur_base = lhs
                    .strip_suffix(".as_nanos()")
                    .map(|b| (b, false))
                    .or_else(|| lhs.strip_suffix(".as_secs()").map(|b| (b, true)));
                if let Some((base, is_secs)) = dur_base {
                    let is_pos = (op == ">" && v == 0)
                        || (op == ">=" && v == 1)
                        || (op == "!=" && v == 0);
                    if is_pos {
                        out.push(RequiresConjunct::DomainFact {
                            raw_expr: inner.trim().to_string(),
                            target: base.to_string(),
                            required_fact: if is_secs {
                                "duration_secs_ge1"
                            } else {
                                "duration_nonzero"
                            },
                        });
                        return;
                    }
                }
                out.push(RequiresConjunct::ConstCmp {
                    raw_expr: inner.trim().to_string(),
                    target: lhs.to_string(),
                    op,
                    val: v,
                });
                return;
            }
            if let Some(fv) = parse_float_lit(rhs) {
                let req = match (op, fv) {
                    (">", 0.0) => Some("float_pos"),
                    (">=", 0.0) => Some("float_nonneg"),
                    _ => None,
                };
                if let Some(required_fact) = req {
                    out.push(RequiresConjunct::DomainFact {
                        raw_expr: inner.trim().to_string(),
                        target: lhs.to_string(),
                        required_fact,
                    });
                    return;
                }
            }
            if let Ok(v) = lhs.replace('_', "").parse::<i128>() {
                let flipped = match op {
                    "<" => ">",
                    "<=" => ">=",
                    ">" => "<",
                    ">=" => "<=",
                    "==" => "==",
                    "!=" => "!=",
                    _ => return,
                };
                out.push(RequiresConjunct::ConstCmp {
                    raw_expr: inner.trim().to_string(),
                    target: rhs.to_string(),
                    op: flipped,
                    val: v,
                });
                return;
            }
            if let Some(fv) = parse_float_lit(lhs) {
                let req = match (op, fv) {
                    ("<", 0.0) => Some("float_pos"),
                    ("<=", 0.0) => Some("float_nonneg"),
                    _ => None,
                };
                if let Some(required_fact) = req {
                    out.push(RequiresConjunct::DomainFact {
                        raw_expr: inner.trim().to_string(),
                        target: rhs.to_string(),
                        required_fact,
                    });
                    return;
                }
            }
            out.push(RequiresConjunct::ParamCmp {
                raw_expr: inner.trim().to_string(),
                lhs: lhs.to_string(),
                op,
                rhs: rhs.to_string(),
            });
            return;
        }
    }
    out.push(RequiresConjunct::Unsupported(inner.to_owned()));
}

fn parse_interval_json(v: &Value) -> Option<(i128, i128)> {
    let arr = v.as_array()?;
    if arr.len() != 2 {
        return None;
    }
    let parse_num = |x: &Value| -> Option<i128> {
        x.as_str()
            .and_then(|s| s.parse::<i128>().ok())
            .or_else(|| x.as_i64().map(i128::from))
            .or_else(|| x.as_u64().map(i128::from))
    };
    let bounds = (parse_num(&arr[0])?, parse_num(&arr[1])?);
    (bounds.0 <= bounds.1).then_some(bounds)
}

fn interval_implies_op(lo: i128, hi: i128, op: &str, val: i128) -> bool {
    match op {
        "<" => hi < val,
        "<=" => hi <= val,
        ">" => lo > val,
        ">=" => lo >= val,
        "==" => lo == val && hi == val,
        "!=" => hi < val || lo > val,
        _ => false,
    }
}

fn collect_call_sites_recursive<'a>(mir_safety: &'a Value, out: &mut Vec<&'a Value>) {
    if let Some(sites) = mir_safety.get("call_sites").and_then(Value::as_array) {
        out.extend(sites.iter());
    }
    for key in ["closures", "coroutine_bodies"] {
        if let Some(children) = mir_safety.get(key).and_then(Value::as_array) {
            for ch in children {
                if let Some(csum) = ch.get("mir_safety").filter(|v| v.is_object()) {
                    collect_call_sites_recursive(csum, out);
                }
            }
        }
    }
}

/// WS-3: Verify call-site preconditions (`requires(...)`) across all verified workspace
/// functions. Any caller invoking a callee with non-trivial `requires(P)` without
/// establishing `P` from call-site intervals, struct-field bounds, or relational facts
/// fails closed as `ProofStatus::Violated`.
pub fn verify_call_site_preconditions(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
) -> usize {
    // A display name cannot distinguish duplicate crate versions or impls.
    // DefPathHash identifies the item, and its provider binds the actual build.
    let mut callee_specs = BTreeMap::new();
    let mut ambiguous = BTreeSet::new();
    let mut definitions = BTreeSet::new();
    for (owner, report) in extractions.iter().enumerate() {
        for def in &report.units {
            let Some(raw) = report.extraction.functions.get(def.function_index) else {
                continue;
            };
            let hash = raw.def_hash.as_str();
            if !definitions.insert(hash) {
                ambiguous.insert(hash);
            }
            let Some(meta) = def.annotation.as_ref() else {
                continue;
            };
            let mut conjuncts = Vec::new();
            for req in &meta.requires {
                parse_requires_conjuncts(req, &mut conjuncts);
            }
            if conjuncts.is_empty() {
                continue;
            }
            let param_names: Vec<String> = raw
                .mir_safety
                .get("param_names")
                .and_then(Value::as_array)
                .map(|a| {
                    a.iter()
                        .filter_map(Value::as_str)
                        .map(str::to_string)
                        .collect()
                })
                .filter(|v: &Vec<String>| !v.is_empty())
                .unwrap_or_else(|| raw.parameters.iter().map(|p| p.name.clone()).collect());
            let provider = raw.mir_safety["provider_hash"].as_str();
            callee_specs.insert(hash, (owner, provider, param_names, conjuncts));
        }
    }

    if callee_specs.is_empty() {
        return 0;
    }

    let mut verdict_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, v) in verdicts.iter().enumerate() {
        verdict_indices
            .entry(v.target_id.clone())
            .or_default()
            .push(idx);
    }

    let mut violated_count = 0usize;
    for (owner, report) in extractions.iter().enumerate() {
        for unit in &report.units {
            let Some(raw) = report.extraction.functions.get(unit.function_index) else {
                continue;
            };
            if !verdict_indices.contains_key(&unit.id) || !raw.mir_safety.is_object() {
                continue;
            }
            let mut sites = Vec::new();
            collect_call_sites_recursive(&raw.mir_safety, &mut sites);
            if sites.is_empty() {
                continue;
            }
            let mut site_errors: Vec<String> = Vec::new();
            for site in sites {
                let callee = site["callee"].as_str().unwrap_or("<unknown>");
                let (hash, provider) = match (site.get("callee_def_hash"), site.get("callee_provider")) {
                    // Open dispatch remains an unresolved delegated obligation.
                    (Some(Value::Null), Some(Value::Null)) => continue,
                    (Some(Value::String(h)), Some(Value::String(p))) if !h.is_empty() && !p.is_empty() => {
                        (h.as_str(), p.as_str())
                    }
                    _ => {
                        site_errors.push(format!("missing compiler identity for call to `{callee}`"));
                        continue;
                    }
                };
                let Some((source, expected, param_names, conjuncts)) = callee_specs.get(hash) else {
                    continue;
                };
                if ambiguous.contains(hash)
                    || *expected != Some(provider)
                    || (owner != *source && provider.starts_with("local:"))
                {
                    site_errors.push(format!("ambiguous or mismatched provider for `{callee}`"));
                    continue;
                }
                let bb = site.get("block").and_then(Value::as_u64).unwrap_or(0);
                let args = site
                    .get("args")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let arg_rels = site
                    .get("arg_rels")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);

                let resolve_param_idx = |name: &str| -> Option<usize> {
                    param_names.iter().position(|p| p == name).or_else(|| {
                        if name == "self" && !args.is_empty() {
                            Some(0)
                        } else {
                            None
                        }
                    })
                };

                for conj in conjuncts {
                    match conj {
                        RequiresConjunct::Unsupported(expr) => {
                            site_errors.push(format!("unsupported precondition `{expr}` for `{callee}`"));
                        }
                        RequiresConjunct::ConstCmp {
                            raw_expr,
                            target,
                            op,
                            val,
                        } => {
                            let (base, field_opt) = match target.split_once('.') {
                                Some((b, f)) => (b, Some(f)),
                                None => (target.as_str(), None),
                            };
                            let Some(arg_idx) = resolve_param_idx(base) else {
                                site_errors.push(format!("unresolved argument in `{raw_expr}` for `{callee}`"));
                                continue;
                            };
                            let iv_opt = args.get(arg_idx).and_then(|a| match field_opt {
                                None => a.get("interval").and_then(parse_interval_json),
                                Some(fname) => a
                                    .get("fields")
                                    .and_then(|f| f.get(fname))
                                    .and_then(parse_interval_json),
                            });
                            let satisfied = iv_opt
                                .is_some_and(|(lo, hi)| interval_implies_op(lo, hi, op, *val));
                            if !satisfied {
                                let obs = iv_opt
                                    .map(|(lo, hi)| format!("[{lo}, {hi}]"))
                                    .unwrap_or_else(|| "unknown".into());
                                site_errors.push(format!(
                                    "call-site precondition violation: call to `{callee}` at bb{bb} fails to establish `requires({raw_expr})` (observed `{target}` interval: {obs})"
                                ));
                            }
                        }
                        RequiresConjunct::ParamCmp {
                            raw_expr,
                            lhs,
                            op,
                            rhs,
                        } => {
                            let (Some(li), Some(ri)) =
                                (resolve_param_idx(lhs), resolve_param_idx(rhs))
                            else {
                                site_errors.push(format!("unresolved arguments in `{raw_expr}` for `{callee}`"));
                                continue;
                            };
                            let has_rel = |a: usize, b: usize, min_off: i64| -> bool {
                                arg_rels.iter().any(|r| {
                                    r.as_array().is_some_and(|arr| {
                                        arr.len() == 3
                                            && arr[0].as_u64() == Some(a as u64)
                                            && arr[1].as_u64() == Some(b as u64)
                                            && arr[2].as_i64().is_some_and(|o| o >= min_off)
                                    })
                                })
                            };
                            let iv_l = args
                                .get(li)
                                .and_then(|a| a.get("interval"))
                                .and_then(parse_interval_json);
                            let iv_r = args
                                .get(ri)
                                .and_then(|a| a.get("interval"))
                                .and_then(parse_interval_json);
                            let satisfied = match *op {
                                "<" => {
                                    has_rel(li, ri, 1)
                                        || iv_l.zip(iv_r).is_some_and(|((_, lhi), (rlo, _))| lhi < rlo)
                                }
                                "<=" => {
                                    has_rel(li, ri, 0)
                                        || iv_l.zip(iv_r).is_some_and(|((_, lhi), (rlo, _))| lhi <= rlo)
                                }
                                ">" => {
                                    has_rel(ri, li, 1)
                                        || iv_l.zip(iv_r).is_some_and(|((llo, _), (_, rhi))| llo > rhi)
                                }
                                ">=" => {
                                    has_rel(ri, li, 0)
                                        || iv_l.zip(iv_r).is_some_and(|((llo, _), (_, rhi))| llo >= rhi)
                                }
                                _ => false,
                            };
                            if !satisfied {
                                site_errors.push(format!(
                                    "call-site precondition violation: call to `{callee}` at bb{bb} fails to establish `requires({raw_expr})`"
                                ));
                            }
                        }
                        RequiresConjunct::DomainFact {
                            raw_expr,
                            target,
                            required_fact,
                        } => {
                            let Some(arg_idx) = resolve_param_idx(target) else {
                                site_errors.push(format!("unresolved argument in `{raw_expr}` for `{callee}`"));
                                continue;
                            };
                            let has_fact = args
                                .get(arg_idx)
                                .and_then(|a| a.get("domain_facts"))
                                .and_then(Value::as_array)
                                .is_some_and(|arr| {
                                    arr.iter()
                                        .filter_map(Value::as_str)
                                        .any(|f| f == *required_fact)
                                });
                            if !has_fact {
                                site_errors.push(format!(
                                    "call-site precondition violation: call to `{callee}` at bb{bb} fails to establish `requires({raw_expr})` (missing domain fact `{required_fact}` on `{target}`)"
                                ));
                            }
                        }
                    }
                }
            }

            if !site_errors.is_empty() {
                if let Some(indices) = verdict_indices.get(&unit.id) {
                    let msg = site_errors.join("; ");
                    for &idx in indices {
                        let v = &mut verdicts[idx];
                        if !matches!(v.proof_status, ProofStatus::Proved | ProofStatus::Conditional)
                        {
                            continue;
                        }
                        invalidate(v);
                        match v.diagnostic {
                            Some(ref mut d) if !d.is_empty() => {
                                d.push_str("; ");
                                d.push_str(&msg);
                            }
                            _ => v.diagnostic = Some(msg.clone()),
                        }
                        violated_count += 1;
                    }
                }
            }
        }
    }

    violated_count
}

/// Normalize lifetime tokens inside qualified Rust paths (e.g. `FrameSlice::<'frame>::read`
/// and `FrameSlice::<'_>::read` both become `FrameSlice::<'_>::read`) so caller-side and
/// callee-side MIR paths match regardless of local lifetime parameter names.
fn normalize_path_lifetimes(path: &str) -> String {
    let bytes = path.as_bytes();
    let mut out = String::with_capacity(path.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\''
            && bytes
                .get(i + 1)
                .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        {
            let mut j = i + 1;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            // Don't rewrite char literals like `'a'`
            if bytes.get(j) != Some(&b'\'') {
                out.push_str("'_");
                i = j;
                continue;
            }
        }
        let ch = path[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// WS-5: Inter-procedural `Iterator::next` error-loop progress check.
///
/// When an `Iterator::next` returning `Option<Result<_, _>>` returns `Some(Err(_))`
/// (or `Some(res)`) without directly mutating `self` and delegates solely to `&mut`
/// helper callees whose own extracted MIR reports `any_err_preserves_receiver == true`,
/// the iterator cannot advance on error and loops forever. Fail closed as `Violated`.
pub fn verify_iterator_error_progress(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
) -> usize {
    let mut err_preserving_callees: BTreeSet<String> = BTreeSet::new();
    for report in extractions {
        for raw in &report.extraction.functions {
            if raw
                .mir_safety
                .get("iterator_progress")
                .and_then(|ip| ip.get("any_err_preserves_receiver"))
                .and_then(Value::as_bool)
                .unwrap_or(false)
            {
                err_preserving_callees.insert(normalize_path_lifetimes(&raw.qualified_name));
            }
        }
    }
    if err_preserving_callees.is_empty() {
        return 0;
    }

    let mut verdict_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, v) in verdicts.iter().enumerate() {
        verdict_indices
            .entry(v.qualified_name.clone())
            .or_default()
            .push(idx);
    }

    let mut violated_count = 0usize;
    for report in extractions {
        for raw in &report.extraction.functions {
            let Some(ip) = raw
                .mir_safety
                .get("iterator_progress")
                .and_then(Value::as_object)
            else {
                continue;
            };
            if !ip
                .get("is_result_iterator_next")
                .and_then(Value::as_bool)
                .unwrap_or(false)
            {
                continue;
            }
            let Some(callees) = ip.get("err_path_mut_callees").and_then(Value::as_array) else {
                continue;
            };
            let callee_names: Vec<&str> = callees.iter().filter_map(Value::as_str).collect();
            if callee_names.is_empty() {
                continue;
            }
            if callee_names
                .iter()
                .all(|c| err_preserving_callees.contains(&normalize_path_lifetimes(c)))
            {
                let msg = format!(
                    "non-advancing Iterator::next: Some(Err(_)) path delegates only to receiver-preserving helper(s) [{}], causing infinite error loops",
                    callee_names.join(", ")
                );
                if let Some(indices) = verdict_indices.get(&raw.qualified_name) {
                    for &idx in indices {
                        let v = &mut verdicts[idx];
                        if !matches!(v.proof_status, ProofStatus::Proved | ProofStatus::Conditional)
                        {
                            continue;
                        }
                        invalidate(v);
                        match v.diagnostic {
                            Some(ref mut d) if !d.is_empty() => {
                                d.push_str("; ");
                                d.push_str(&msg);
                            }
                            _ => v.diagnostic = Some(msg.clone()),
                        }
                        violated_count += 1;
                    }
                }
            }
        }
    }

    violated_count
}

/// Apply sound bottom-up SCC/topological call-graph & drop closure across one or more
/// verified Rust crates. Returns the number of `Conditional` verdicts promoted to `Proved`.
pub fn apply_workspace_call_graph_closure(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
) -> usize {
    if !verdicts.iter().any(is_candidate) {
        return 0;
    }

    let mut definitions = BTreeMap::new();
    let mut owners = BTreeMap::new();
    let mut edges = BTreeMap::new();
    let mut ambiguous = BTreeSet::new();
    for (owner, report) in extractions.iter().enumerate() {
        for unit in &report.units {
            let Some(raw) = report.extraction.functions.get(unit.function_index) else {
                return 0;
            };
            if definitions.insert(unit.id.as_str(), raw).is_some() {
                return 0;
            }
            owners.insert(raw.def_hash.as_str(), owner);
            let deps = super::delegations::Delegations::extract(raw);
            if edges.insert(raw.def_hash.as_str(), deps).is_some() {
                ambiguous.insert(raw.def_hash.as_str());
            }
        }
    }
    edges.retain(|hash, _| !ambiguous.contains(hash));

    // DefPathHash alone identifies a definition path across edits. Require
    // the exact crate hash rustc used at the call or drop site too.
    let mut graph = Graph::new();
    for (&hash, entry) in &edges {
        let Some(entry) = entry else { continue };
        let providers_match = entry.edges().all(|(dep, provider)| {
            let Some(Some(actual)) = edges.get(dep.as_str()) else {
                return false;
            };
            actual.provider == *provider
                && (owners[hash] == owners[dep.as_str()] || !provider.starts_with("local:"))
        });
        let mut info = FunctionClosureInfo {
            is_acyclic: entry.acyclic && !entry.open_dispatch && providers_match,
            has_external_drop: entry.unresolved_drop,
            ..Default::default()
        };
        info.unresolved_callees.extend(entry.calls.keys().map(String::as_str));
        info.local_drops.extend(entry.destructors.keys().map(String::as_str));
        graph.insert(hash, info);
    }

    let mut proved = BTreeSet::new();
    for (idx, v) in verdicts.iter().enumerate() {
        let Some(raw) = definitions.get(v.target_id.as_str()) else {
            continue;
        };
        let hash = raw.def_hash.as_str();
        let Some(info) = graph.get_mut(hash) else {
            continue;
        };
        if v.qualified_name != raw.qualified_name || v.source_file != raw.source.begin.file {
            continue;
        }
        if v.proof_status == ProofStatus::Proved && v.active_boundaries.is_empty() {
            proved.insert(hash);
        } else if is_candidate(v) {
            info.candidates.push(idx);
        }
    }

    let mut promoted_count = 0;
    for name in acyclic_order(&graph) {
        let info = &graph[name];
        if info.candidates.is_empty()
            || !info.is_acyclic
            || info.has_external_drop
            || !info.dependencies().all(|dep| proved.contains(dep))
        {
            continue;
        }
        proved.insert(name);
        for &idx in &info.candidates {
            let v = &mut verdicts[idx];
            v.active_boundaries.clear();
            v.proof_status = ProofStatus::Proved;
            // Closure discharges a safety boundary only. Progress needs
            // its own checked control-flow and callee derivation.
            let extra = format!(
                " [B-2 call-graph closure discharged {} callee(s) and {} local drop(s)]",
                info.unresolved_callees.len(),
                info.local_drops.len()
            );
            match v.diagnostic {
                Some(ref mut d) => d.push_str(&extra),
                None => v.diagnostic = Some(extra),
            }
            promoted_count += 1;
        }
    }

    promoted_count
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{ActiveBoundary, DomainFamily, VerificationDomain};
    use contracts_frontend_rust::{
        RawDriverExtraction, RawRustFunction, RustExtractionReport, SourceLocation, SourceSpan,
    };
    use contracts_schema::{AnnotationStatus, ProgressRecord};
    use serde_json::json;

    fn mk_raw_fn(qname: &str, mir_safety: serde_json::Value) -> RawRustFunction {
        let sp = SourceSpan {
            begin: SourceLocation {
                file: "src/lib.rs".into(),
                line: 1,
                column: 1,
                offset: 0,
            },
            end: SourceLocation {
                file: "src/lib.rs".into(),
                line: 5,
                column: 1,
                offset: 50,
            },
        };
        RawRustFunction {
            crate_name: qname.split("::").next().unwrap_or("demo").into(),
            def_path: qname.into(),
            qualified_name: qname.into(),
            def_hash: format!("h_{qname}"),
            source: sp,
            source_text: None,
            contract_docs: Vec::new(),
            parameters: Vec::new(),
            projections: Vec::new(),
            mutable_parameters: Vec::new(),
            atomic_event: serde_json::Value::Null,
            cursor_split: serde_json::Value::Null,
            cleanups: Vec::new(),
            induction: serde_json::Value::Null,
            unrolled_backedges: 0,
            result_type: json!({"kind": "unit"}),
            result_variants: serde_json::Value::Array(Vec::new()),
            synchronization: serde_json::Value::Null,
            constructor: serde_json::Value::Null,
            guarded_take: serde_json::Value::Null,
            reader_paths: serde_json::Value::Null,
            effects: serde_json::Value::Null,
            preservation: serde_json::Value::Null,
            exits: serde_json::Value::Null,
            coroutines: Vec::new(),
            extraction_status: "unsupported".into(),
            unsupported_reason: None,
            body: serde_json::Value::Null,
            dependencies: Vec::new(),
            is_unsafe: false,
            mir_safety,
            is_async: false,
            is_generic: false,
        }
    }

    fn mk_report(crate_name: &str, fns: Vec<RawRustFunction>) -> RustExtractionReport {
        let units = fns
            .iter()
            .enumerate()
            .map(
                |(function_index, raw)| contracts_frontend_rust::RustDefinition {
                    function_index,
                    id: format!("rustc:{}", raw.qualified_name),
                    source_sha256: None,
                    annotation: None,
                    translation: contracts_frontend_rust::Translation::Unsupported {
                        reason: String::new(),
                    },
                },
            )
            .collect();
        RustExtractionReport {
            schema_version: 1,
            kind: "rust-driver-extraction".into(),
            profile: "rust-dev".into(),
            proof_status: ProofStatus::Unproved,
            receipt_sha256: "0".repeat(64),
            extraction: RawDriverExtraction {
                schema_version: 1,
                kind: "rust-mir-extraction".into(),
                driver_version: "0.1.0".into(),
                mir_stage: "elaborated".into(),
                nonce: "n".into(),
                crate_name: crate_name.into(),
                target_triple: "x86_64-unknown-linux-gnu".into(),
                opt_level: "0".into(),
                panic: "unwind".into(),
                cfg: Vec::new(),
                overflow_checks: true,
                debug_assertions: true,
                features: Vec::new(),
                source_files: Vec::new(),
                pointer_width: 64,
                rustc_args: Vec::new(),
                functions: fns,
                events: serde_json::Value::Null,
                proc_macros: Vec::new(),
                mir_inventory: serde_json::Value::Null,
                resolved_providers: Vec::new(),
                instance_ids: None,
                compiler_items: Vec::new(),
                missing_error_sources: Vec::new(),
            },
            units,
        }
    }

    fn mk_verdict(qname: &str, status: ProofStatus, boundary_id: Option<&str>) -> TargetVerdict {
        TargetVerdict {
            target_id: format!("rustc:{qname}"),
            qualified_name: qname.into(),
            source_file: "src/lib.rs".into(),
            domain: VerificationDomain::Exits,
            family: DomainFamily::Verification,
            annotation_status: AnnotationStatus::Ready,
            proof_status: status,
            theorem_names: vec!["obligations.exits_panic_free_ok".into()],
            active_boundaries: boundary_id
                .map(|id| {
                    vec![ActiveBoundary {
                        boundary_id: id.into(),
                        category: "third_party".into(),
                        reason: "delegated".into(),
                        assumption_text: "delegated callee".into(),
                    }]
                })
                .unwrap_or_default(),
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: Vec::new(),
            },
            async_progress: None,
            conjunct_receipts: Vec::new(),
            antt_receipt: None,
            theorem_strength: None,
            unlowered_clause_count: 0,
            counterexamples: Vec::new(),
            diagnostic: Some("ok".into()),
        }
    }

    #[test]
    fn tarjan_detects_direct_and_mutual_recursion_only() {
        let mut graph = Graph::new();
        for (name, dep) in [
            ("leaf", "external"),
            ("caller", "leaf"),
            ("self_rec", "self_rec"),
            ("mut_a", "mut_b"),
            ("mut_b", "mut_a"),
        ] {
            graph.insert(
                name,
                FunctionClosureInfo {
                    unresolved_callees: BTreeSet::from([dep]),
                    ..Default::default()
                },
            );
        }
        assert_eq!(acyclic_order(&graph), ["leaf", "caller"]);
    }

    fn edges(calls: &[&str], drops: &[&str]) -> Value {
        json!({
            "is_acyclic": true,
            "provider_hash": "test-provider",
            "call_providers": calls.iter().map(|id| (*id, "test-provider")).collect::<BTreeMap<_, _>>(),
            "delegated_def_hashes": calls,
            "closures": [],
            "coroutine_bodies": [],
            "drop_glue_info": {
                "has_external_drop": false,
                "local_drops": drops,
                "drop_providers": drops.iter().map(|id| (*id, "test-provider")).collect::<BTreeMap<_, _>>(),
                "local_drop_hashes": drops,
            }
        })
    }

    #[test]
    fn same_display_path_does_not_discharge_another_definition_or_progress() {
        let mut mir = edges(&["other_hash"], &[]);
        mir["callee_qualified_names"] = json!(["leaf"]);
        let mut report = mk_report(
            "demo",
            vec![mk_raw_fn("caller", mir), mk_raw_fn("leaf", edges(&[], &[]))],
        );
        let mut verdicts = vec![
            mk_verdict(
                "caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict("leaf", ProofStatus::Proved, None),
        ];
        assert_eq!(
            apply_workspace_call_graph_closure(&mut verdicts, &[&report]),
            0
        );
        report.extraction.functions[0].mir_safety["delegated_def_hashes"] = Value::Null;
        assert_eq!(
            apply_workspace_call_graph_closure(&mut verdicts, &[&report]),
            0
        );
        report.extraction.functions[0].mir_safety["delegated_def_hashes"] = json!(["h_leaf"]);
        report.extraction.functions[0].mir_safety["call_providers"] = json!({"h_leaf": "stale-provider"});
        assert_eq!(apply_workspace_call_graph_closure(&mut verdicts, &[&report]), 0);
        report.extraction.functions[0].mir_safety["call_providers"] = json!({"h_leaf": "test-provider"});
        assert_eq!(
            apply_workspace_call_graph_closure(&mut verdicts, &[&report]),
            1
        );
        assert_eq!(verdicts[0].progress.outcome, ProofStatus::Unproved);
    }

    #[test]
    fn caller_first_chain_promotes_duplicates_but_never_extra_boundaries_or_cycles() {
        let report = mk_report(
            "demo",
            vec![
                mk_raw_fn("outer", {
                    let mut mir = edges(&[], &[]);
                    mir["closures"] = json!([{"mir_safety": edges(&["h_inner"], &[])}]);
                    mir
                }),
                mk_raw_fn("inner", edges(&[], &["h_drop"])),
                mk_raw_fn("drop", edges(&["h_leaf"], &[])),
                mk_raw_fn("leaf", edges(&[], &[])),
                mk_raw_fn("recursive", edges(&[], &["h_recursive"])),
            ],
        );
        let candidate =
            |name| mk_verdict(name, ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID));
        let mut blocked = candidate("inner");
        blocked
            .active_boundaries
            .push(blocked.active_boundaries[0].clone());
        let mut verdicts = vec![
            candidate("outer"),
            candidate("inner"),
            blocked.clone(),
            candidate("inner"),
            candidate("drop"),
            mk_verdict("leaf", ProofStatus::Proved, None),
            candidate("recursive"),
            mk_verdict("recursive", ProofStatus::Proved, None),
        ];

        verdicts[5].progress.outcome = ProofStatus::Proved;
        assert_eq!(
            apply_workspace_call_graph_closure(&mut verdicts, &[&report]),
            4
        );
        assert_eq!(verdicts[2], blocked);
        assert_eq!(verdicts[6], candidate("recursive"));
        for i in [0, 1, 3, 4] {
            assert_eq!(verdicts[i].proof_status, ProofStatus::Proved);
            assert!(verdicts[i].active_boundaries.is_empty());
            assert_eq!(verdicts[i].progress.outcome, ProofStatus::Unproved);
            assert!(!verdicts[i].progress.discharged_by_safety);
        }
        assert!(verdicts[1]
            .diagnostic
            .as_deref()
            .unwrap()
            .contains("1 local drop(s)"));
        let once = verdicts.clone();
        assert_eq!(
            apply_workspace_call_graph_closure(&mut verdicts, &[&report]),
            0
        );
        assert_eq!(verdicts, once);
        assert!(!verdicts[..6].iter().any(is_candidate));
    }

    #[test]
    fn multi_crate_closure_promotes_pure_chains_and_preserves_open_world_boundaries() {
        // Crate A: proved pure leaf + proved local Drop::drop
        let rep_a = mk_report(
            "crate_a",
            vec![
                mk_raw_fn("crate_a::leaf", edges(&[], &[])),
                mk_raw_fn("crate_a::Handle::drop", edges(&[], &[])),
            ],
        );

        // Crate B:
        // - `caller_pure` calls `crate_a::leaf` + sysroot verified helper + drops `crate_a::Handle` -> PROMOTES to Proved!
        // - `caller_indirect` calls `<indirect-call>` (open-world trait/fn-ptr) -> STAYS Conditional!
        // - `caller_ffi` has non-delegated `ffi/tls` boundary -> STAYS Conditional!
        // - `caller_ext_drop` has `has_external_drop: true` -> STAYS Conditional!
        let rep_b = mk_report(
            "crate_b",
            vec![
                mk_raw_fn(
                    "crate_b::caller_pure",
                    edges(&["h_crate_a::leaf"], &["h_crate_a::Handle::drop"]),
                ),
                mk_raw_fn(
                    "crate_b::caller_indirect",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["<indirect-call>"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "crate_b::caller_ffi",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["crate_a::leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "crate_b::caller_ext_drop",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["crate_a::leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": true}
                    }),
                ),
            ],
        );

        let mut verdicts = vec![
            mk_verdict("crate_a::leaf", ProofStatus::Proved, None),
            mk_verdict("crate_a::Handle::drop", ProofStatus::Proved, None),
            mk_verdict(
                "crate_b::caller_pure",
                ProofStatus::Conditional,
                Some("mir-exits-delegated-callees"),
            ),
            mk_verdict(
                "crate_b::caller_indirect",
                ProofStatus::Conditional,
                Some("mir-exits-delegated-callees"),
            ),
            mk_verdict(
                "crate_b::caller_ffi",
                ProofStatus::Conditional,
                Some("ffi/tls"),
            ),
            mk_verdict(
                "crate_b::caller_ext_drop",
                ProofStatus::Conditional,
                Some("mir-exits-delegated-callees"),
            ),
        ];

        let promoted = apply_workspace_call_graph_closure(&mut verdicts, &[&rep_a, &rep_b]);
        assert_eq!(promoted, 1);
        assert_eq!(verdicts[2].proof_status, ProofStatus::Proved);
        assert!(verdicts[2].active_boundaries.is_empty());
        assert_eq!(verdicts[3].proof_status, ProofStatus::Conditional);
        assert_eq!(verdicts[4].proof_status, ProofStatus::Conditional);
        assert_eq!(verdicts[5].proof_status, ProofStatus::Conditional);
    }

    #[test]
    fn explicit_external_panic_reaches_callers_of_a_failed_body() {
        let report = mk_report(
            "app",
            vec![
                mk_raw_fn(
                    "app::worker",
                    json!({"coroutine_bodies": [{"mir_safety": {
                        "extern_boundaries": {"may_panic_calls": ["runtime::start"]}
                    }}]}),
                ),
                mk_raw_fn(
                    "app::build",
                    json!({"closures": [{"mir_safety": {
                        "callee_qualified_names": ["app::worker"]
                    }}]}),
                ),
            ],
        );
        let mut verdicts = vec![
            mk_verdict("app::worker", ProofStatus::Violated, None),
            mk_verdict("app::build", ProofStatus::Proved, None),
        ];
        assert_eq!(
            propagate_unwind_exits(&mut verdicts, &[&report], &BTreeSet::new()),
            1
        );
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        assert!(verdicts[1]
            .diagnostic
            .as_deref()
            .unwrap()
            .contains("app::worker"));
    }

    #[test]
    fn propagate_unwind_exits_fails_panic_free_callers_across_workspace_and_deps() {
        let rep_ws = mk_report(
            "app",
            vec![
                mk_raw_fn(
                    "app::direct_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["app::panicking_leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "app::transitive_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["app::direct_caller"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "app::honest_unwind_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["app::panicking_leaf"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "app::dep_caller",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["dep::wrapper"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
            ],
        );
        let rep_dep = mk_report(
            "dep",
            vec![
                mk_raw_fn(
                    "dep::wrapper",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": ["dep::panics"],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
                mk_raw_fn(
                    "dep::panics",
                    json!({
                        "is_acyclic": true,
                        "callee_qualified_names": [],
                        "verified_sysroot_callees": [],
                        "drop_glue_info": {"local_drops": [], "has_external_drop": false}
                    }),
                ),
            ],
        );

        let mut verdicts = vec![
            mk_verdict(
                "app::panicking_leaf",
                ProofStatus::Conditional,
                Some(UNWIND_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::direct_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::transitive_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::honest_unwind_caller",
                ProofStatus::Conditional,
                Some(UNWIND_BOUNDARY_ID),
            ),
            mk_verdict(
                "app::dep_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "dep::wrapper",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "dep::panics",
                ProofStatus::Conditional,
                Some(UNWIND_BOUNDARY_ID),
            ),
        ];

        let deps = BTreeSet::from([verdicts[5].target_id.clone(), verdicts[6].target_id.clone()]);
        let violated = propagate_unwind_exits(&mut verdicts, &[&rep_ws, &rep_dep], &deps);
        assert_eq!(violated, 3);
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        assert_eq!(verdicts[2].proof_status, ProofStatus::Violated);
        // Honest exits(unwind) caller remains Conditional
        assert_eq!(verdicts[3].proof_status, ProofStatus::Conditional);
        // Dep wrapper downgraded to unwind-Conditional (not Violated), while workspace caller is Violated
        assert_eq!(verdicts[5].proof_status, ProofStatus::Conditional);
        assert!(is_unwind_verdict(&verdicts[5]));
        assert_eq!(verdicts[4].proof_status, ProofStatus::Violated);
    }

    #[test]
    fn verify_call_site_preconditions_catches_unvalidated_field_and_relational_calls() {
        use contracts_frontend_rust::{ContractMetadata, RustDefinition, Translation};

        fn mk_unit(idx: usize, id: &str, reqs: Vec<&str>) -> RustDefinition {
            RustDefinition {
                id: id.into(),
                function_index: idx,
                source_sha256: None,
                annotation: Some(ContractMetadata {
                    schema_version: 1,
                    macro_version: "0.1.0".into(),
                    requires: reqs.into_iter().map(String::from).collect(),
                    ensures: vec!["true".into()],
                    modifies: Vec::new(),
                    ordering: None,
                    exits: None,
                    decreases: None,
                    progress: None,
                    unsafe_boundary: None,
                    excluded_derives: Vec::new(),
                }),
                translation: Translation::Unsupported {
                    reason: "structural".into(),
                },
            }
        }

        let mut rep = mk_report(
            "routing",
            vec![
                mk_raw_fn(
                    "routing::Sharder::shard_of",
                    json!({
                        "provider_hash": "test-provider",
                        "param_names": ["self", "token"],
                        "call_sites": []
                    }),
                ),
                mk_raw_fn(
                    "routing::unvalidated_caller",
                    json!({
                        "param_names": ["sharder", "token"],
                        "call_sites": [{
                            "block": 2,
                            "callee": "routing::Sharder::shard_of",
                            "callee_def_hash": "h_routing::Sharder::shard_of",
                            "callee_provider": "test-provider",
                            "args": [
                                {"interval": null, "fields": {"msb_ignore": ["0", "255"]}},
                                {"interval": null}
                            ],
                            "arg_rels": []
                        }]
                    }),
                ),
                mk_raw_fn(
                    "routing::validated_caller",
                    json!({
                        "param_names": ["sharder", "token"],
                        "call_sites": [{
                            "block": 3,
                            "callee": "routing::Sharder::shard_of",
                            "callee_def_hash": "h_routing::Sharder::shard_of",
                            "callee_provider": "test-provider",
                            "args": [
                                {"interval": null, "fields": {"msb_ignore": ["0", "63"]}},
                                {"interval": null}
                            ],
                            "arg_rels": []
                        }]
                    }),
                ),
                mk_raw_fn(
                    "routing::first_candidate",
                    json!({
                        "provider_hash": "test-provider",
                        "param_names": ["shard", "count"],
                        "call_sites": []
                    }),
                ),
                mk_raw_fn(
                    "routing::rel_bad_caller",
                    json!({
                        "param_names": ["s", "c"],
                        "call_sites": [{
                            "block": 1,
                            "callee": "routing::first_candidate",
                            "callee_def_hash": "h_routing::first_candidate",
                            "callee_provider": "test-provider",
                            "args": [
                                {"interval": ["0", "65535"]},
                                {"interval": ["1", "65535"]}
                            ],
                            "arg_rels": []
                        }]
                    }),
                ),
                mk_raw_fn(
                    "routing::rel_good_caller",
                    json!({
                        "param_names": ["s", "c"],
                        "call_sites": [{
                            "block": 1,
                            "callee": "routing::first_candidate",
                            "callee_def_hash": "h_routing::first_candidate",
                            "callee_provider": "test-provider",
                            "args": [
                                {"interval": ["0", "65535"]},
                                {"interval": ["1", "65535"]}
                            ],
                            "arg_rels": [[0, 1, 1]]
                        }]
                    }),
                ),
            ],
        );
        rep.units = vec![
            mk_unit(0, "rustc:shard_of", vec!["self.msb_ignore < 64"]),
            mk_unit(1, "rustc:unval", vec![]),
            mk_unit(2, "rustc:val", vec![]),
            mk_unit(3, "rustc:first_cand", vec!["count > 0 && shard < count"]),
            mk_unit(4, "rustc:rel_bad", vec![]),
            mk_unit(5, "rustc:rel_good", vec![]),
        ];

        let mut verdicts = vec![
            mk_verdict("routing::Sharder::shard_of", ProofStatus::Conditional, None),
            mk_verdict("routing::unvalidated_caller", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
            mk_verdict("routing::validated_caller", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
            mk_verdict("routing::first_candidate", ProofStatus::Proved, None),
            mk_verdict("routing::rel_bad_caller", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
            mk_verdict("routing::rel_good_caller", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
        ];

        for (unit, verdict) in rep.units.iter().zip(&mut verdicts) {
            verdict.target_id.clone_from(&unit.id);
        }
        // The same display name on both callers must not conflate their
        // verdicts. Renaming a displayed callee cannot hide its requirement.
        rep.extraction.functions[2].qualified_name = rep.extraction.functions[1].qualified_name.clone();
        rep.extraction.functions[1].mir_safety["call_sites"][0]["callee"] = json!("other");
        let mut changed = rep.clone();
        changed.extraction.functions[2].mir_safety["call_sites"][0]["callee_provider"] = json!("changed");
        let mut valid_caller = [verdicts[2].clone()];
        assert_eq!(verify_call_site_preconditions(&mut valid_caller, &[&changed]), 1);
        assert!(valid_caller[0].diagnostic.as_deref().unwrap().contains("provider"));
        let violated = verify_call_site_preconditions(&mut verdicts, &[&rep]);
        assert_eq!(violated, 2);
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        assert!(verdicts[1]
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("self.msb_ignore < 64"));
        assert_eq!(verdicts[2].proof_status, ProofStatus::Conditional);
        assert_eq!(verdicts[4].proof_status, ProofStatus::Violated);
        assert!(verdicts[4]
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("shard < count"));
        assert_eq!(verdicts[5].proof_status, ProofStatus::Conditional);
    }

    #[test]
    fn interprocedural_iterator_error_progress_catches_receiver_preserving_helper_stall() {
        let rep = mk_report(
            "frame",
            vec![
                mk_raw_fn(
                    "frame::FrameSlice::<'frame>::read_cql_bytes",
                    json!({
                        "iterator_progress": {
                            "is_result_iterator_next": false,
                            "stalls_on_err": false,
                            "err_path_mut_callees": [],
                            "any_err_preserves_receiver": true
                        }
                    }),
                ),
                mk_raw_fn(
                    "frame::FrameSlice::read_cql_bytes_advancing",
                    json!({
                        "iterator_progress": {
                            "is_result_iterator_next": false,
                            "stalls_on_err": false,
                            "err_path_mut_callees": [],
                            "any_err_preserves_receiver": false
                        }
                    }),
                ),
                mk_raw_fn(
                    "frame::BytesSeqIter::next_buggy",
                    json!({
                        "iterator_progress": {
                            "is_result_iterator_next": true,
                            "stalls_on_err": false,
                            "err_path_mut_callees": ["frame::FrameSlice::<'_>::read_cql_bytes"],
                            "any_err_preserves_receiver": false
                        }
                    }),
                ),
                mk_raw_fn(
                    "frame::BytesSeqIter::next_fixed",
                    json!({
                        "iterator_progress": {
                            "is_result_iterator_next": true,
                            "stalls_on_err": false,
                            "err_path_mut_callees": ["frame::FrameSlice::read_cql_bytes_advancing"],
                            "any_err_preserves_receiver": false
                        }
                    }),
                ),
            ],
        );
        let mut verdicts = vec![
            mk_verdict("frame::FrameSlice::<'frame>::read_cql_bytes", ProofStatus::Proved, None),
            mk_verdict("frame::FrameSlice::read_cql_bytes_advancing", ProofStatus::Proved, None),
            mk_verdict("frame::BytesSeqIter::next_buggy", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
            mk_verdict("frame::BytesSeqIter::next_fixed", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
        ];

        let violated = verify_iterator_error_progress(&mut verdicts, &[&rep]);
        assert_eq!(violated, 1);
        assert_eq!(verdicts[2].proof_status, ProofStatus::Violated);
        assert!(verdicts[2]
            .diagnostic
            .as_deref()
            .unwrap_or("")
            .contains("non-advancing Iterator::next"));
        assert_eq!(verdicts[3].proof_status, ProofStatus::Conditional);
    }

    #[test]
    fn coarse_domain_facts_do_not_establish_stronger_bounds() {
        for requirement in [
            "timeout.as_secs() > 1",
            "delay.as_millis() > 0",
            "delay.as_micros() >= 1",
            "factor >= 2.5",
            "1.0 < factor",
            "flag",
        ] {
            let mut parts = Vec::new();
            parse_requires_conjuncts(requirement, &mut parts);
            assert_eq!(parts.len(), 1);
            assert!(!matches!(parts[0], RequiresConjunct::DomainFact { .. }));
        }
        assert_eq!(parse_interval_json(&json!([40, 4])), None);
    }

    #[test]
    fn call_site_preconditions_enforce_duration_and_float_domain_facts() {
        let mk_unit = |idx: usize, id: &str, requires: Vec<&str>| {
            contracts_frontend_rust::RustDefinition {
                id: id.into(),
                function_index: idx,
                source_sha256: Some(format!("sha_{idx}")),
                annotation: Some(contracts_frontend_rust::ContractMetadata {
                    schema_version: 1,
                    macro_version: "0.1.0".into(),
                    requires: requires.into_iter().map(str::to_string).collect(),
                    ensures: vec!["true".into()],
                    modifies: Vec::new(),
                    ordering: None,
                    exits: None,
                    decreases: None,
                    progress: None,
                    unsafe_boundary: None,
                    excluded_derives: Vec::new(),
                }),
                translation: contracts_frontend_rust::Translation::Unsupported {
                    reason: "structural".into(),
                },
            }
        };

        let mut rep = mk_report(
            "policy",
            vec![
                mk_raw_fn(
                    "policy::configure",
                    json!({
                        "provider_hash": "test-provider",
                        "param_names": ["timeout", "factor"],
                        "call_sites": []
                    }),
                ),
                mk_raw_fn(
                    "policy::bad_caller",
                    json!({
                        "param_names": ["t", "f"],
                        "call_sites": [{
                            "block": 2,
                            "callee": "policy::configure",
                            "callee_def_hash": "h_policy::configure",
                            "callee_provider": "test-provider",
                            "args": [
                                {"interval": null},
                                {"interval": null}
                            ],
                            "arg_rels": []
                        }]
                    }),
                ),
                mk_raw_fn(
                    "policy::good_caller",
                    json!({
                        "param_names": [],
                        "call_sites": [{
                            "block": 2,
                            "callee": "policy::configure",
                            "callee_def_hash": "h_policy::configure",
                            "callee_provider": "test-provider",
                            "args": [
                                {"interval": null, "domain_facts": ["duration_nonzero", "duration_secs_ge1"]},
                                {"interval": null, "domain_facts": ["float_finite", "float_pos", "float_nonneg"]}
                            ],
                            "arg_rels": []
                        }]
                    }),
                ),
            ],
        );
        rep.units = vec![
            mk_unit(0, "rustc:cfg", vec!["timeout.as_secs() >= 1 && factor.is_finite() && factor > 0.0"]),
            mk_unit(1, "rustc:bad", vec![]),
            mk_unit(2, "rustc:good", vec![]),
        ];

        let mut verdicts = vec![
            mk_verdict("policy::configure", ProofStatus::Conditional, None),
            mk_verdict("policy::bad_caller", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
            mk_verdict("policy::good_caller", ProofStatus::Conditional, Some(DELEGATED_BOUNDARY_ID)),
        ];

        for (unit, verdict) in rep.units.iter().zip(&mut verdicts) {
            verdict.target_id.clone_from(&unit.id);
        }
        let violated = verify_call_site_preconditions(&mut verdicts, &[&rep]);
        assert_eq!(violated, 1);
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        let diag = verdicts[1].diagnostic.as_deref().unwrap_or("");
        assert!(diag.contains("duration_secs_ge1"), "diag: {diag}");
        assert!(diag.contains("float_finite"), "diag: {diag}");
        assert!(diag.contains("float_pos"), "diag: {diag}");
        assert_eq!(verdicts[2].proof_status, ProofStatus::Conditional);
    }
}
