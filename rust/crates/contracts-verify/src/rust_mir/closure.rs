//! Resolve call, closure and destruction obligations against the same compiler
//! cell. Display names are diagnostics only. The only admissible cycle is one
//! with a checked induction covering every member and every internal edge.
mod preconditions;
use super::delegations::{Delegations, Kind};
use super::functional::{structured_obligation, StructuredObligation};
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use contracts_frontend_rust::{RawRustFunction, RustExtractionReport};
use contracts_schema::ProofStatus;
pub use preconditions::THEOREM as PRECONDITIONS;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::model::{
    ActiveBoundary, TargetVerdict, UnwindHop, UnwindPath, UnwindReason, VerificationDomain,
};

pub const DELEGATED_BOUNDARY_ID: &str = "mir-exits-delegated-callees";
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

struct Node<'a> {
    owner: usize,
    raw: &'a RawRustFunction,
    target: &'a str,
    meta: Option<&'a contracts_frontend_rust::ContractMetadata>,
    deps: Delegations,
    structured: Option<StructuredObligation>,
}

type Graph<'a> = BTreeMap<&'a str, Node<'a>>;

fn graph<'a>(extractions: &[&'a RustExtractionReport]) -> Result<Graph<'a>, VerifyError> {
    let mut graph = Graph::new();
    for (owner, report) in extractions.iter().enumerate() {
        for unit in &report.units {
            let invalid = || {
                VerifyError::IntegrityViolation(format!(
                    "missing or ambiguous call inventory for {}",
                    unit.id
                ))
            };
            let raw = report
                .extraction
                .functions
                .get(unit.function_index)
                .ok_or_else(invalid)?;
            // Scalar-only inputs have no compiler call inventory. They
            // cannot serve as an interprocedural proof.
            if raw.mir_safety.get("provider_hash").is_none()
                && raw.mir_safety.get("interaction_sites").is_none()
                && raw.mir_safety.get("call_providers").is_none()
            {
                continue;
            }
            let deps = Delegations::extract(raw).ok_or_else(invalid)?;
            let node = Node {
                owner,
                raw,
                target: &unit.id,
                meta: unit.annotation.as_ref(),
                structured: structured_obligation(raw, unit)?,
                deps,
            };
            if graph.insert(raw.def_hash.as_str(), node).is_some() {
                return Err(invalid());
            }
        }
    }
    Ok(graph)
}

fn matches_provider(node: &Node<'_>, dep: &Node<'_>, provider: &str) -> bool {
    dep.deps.provider == provider && (node.owner == dep.owner || !provider.starts_with("local:"))
}

/// Tarjan finishes each component after its dependencies.
fn components<'a>(graph: &'a Graph<'a>) -> Vec<BTreeSet<&'a str>> {
    #[derive(Default)]
    struct State<'a> {
        indices: BTreeMap<&'a str, usize>,
        lowlink: BTreeMap<&'a str, usize>,
        on_stack: BTreeSet<&'a str>,
        stack: Vec<&'a str>,
        order: Vec<BTreeSet<&'a str>>,
    }

    fn strongconnect<'a>(v: &'a str, graph: &'a Graph<'a>, st: &mut State<'a>) {
        let idx = st.indices.len();
        st.indices.insert(v, idx);
        st.lowlink.insert(v, idx);
        st.stack.push(v);
        st.on_stack.insert(v);
        for (dep, _) in graph[v].deps.edges() {
            let w = dep.as_str();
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
            let mut members = BTreeSet::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(w);
                members.insert(w);
                if w == v {
                    break;
                }
            }
            st.order.push(members);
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

fn is_unwind_verdict(v: &TargetVerdict) -> bool {
    v.active_boundaries
        .iter()
        .any(|b| b.boundary_id == UNWIND_BOUNDARY_ID)
}

// Keep the same boundary ID (and gate) on a dependency reached by the
// per-crate pass. The workspace pass can then follow the actual edges
// through that dependency instead of mistaking it for a local obligation.
const TRANSITIVE_UNWIND: &str = "transitive-unwind";

#[derive(Clone, Copy)]
enum Unwind<'a> {
    Root(UnwindReason),
    Via(&'a str),
}

// Multi-source breadth-first search. At each distance the compiler hashes
// break ties. A predecessor is set only once, even in recursive components.
fn trace_callers<'a>(
    callers: &BTreeMap<&'a str, Vec<&'a str>>,
    paths: &mut BTreeMap<&'a str, Unwind<'a>>,
    mut frontier: BTreeSet<&'a str>,
) {
    while !frontier.is_empty() {
        let mut next = BTreeSet::new();
        for callee in frontier {
            for &caller in callers.get(callee).into_iter().flatten() {
                if let std::collections::btree_map::Entry::Vacant(slot) = paths.entry(caller) {
                    slot.insert(Unwind::Via(callee));
                    next.insert(caller);
                }
            }
        }
        frontier = next;
    }
}

fn unwind_path(graph: &Graph<'_>, paths: &BTreeMap<&str, Unwind<'_>>, start: &str) -> UnwindPath {
    let mut path = Vec::new();
    let mut hash = start;
    loop {
        let node = &graph[hash];
        path.push(UnwindHop {
            name: node.raw.qualified_name.clone(),
            target_id: node.target.into(),
            definition: hash.into(),
            provider: node.deps.provider.clone(),
            source_file: node.raw.source.begin.file.clone(),
            line: node.raw.source.begin.line,
        });
        match paths[hash] {
            Unwind::Via(callee) => hash = callee,
            Unwind::Root(reason) => return UnwindPath { reason, path },
        }
    }
}

fn propagate_unwind_exits(
    verdicts: &mut [TargetVerdict],
    graph: &Graph<'_>,
    dependency_target_ids: &BTreeSet<String>,
) -> usize {
    let mut verdict_indices: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, v) in verdicts.iter().enumerate() {
        verdict_indices.entry(&v.target_id).or_default().push(idx);
    }
    let mut indices = BTreeMap::new();
    let mut paths = BTreeMap::new();
    let mut inherited = BTreeSet::new();
    for (&hash, node) in graph {
        if let Some(entries) = verdict_indices.get(node.target) {
            for boundary in entries.iter().flat_map(|&i| &verdicts[i].active_boundaries) {
                if boundary.boundary_id == UNWIND_BOUNDARY_ID {
                    if boundary.reason == TRANSITIVE_UNWIND {
                        inherited.insert(hash);
                    } else {
                        paths.insert(hash, Unwind::Root(UnwindReason::CleanupOnly));
                    }
                }
            }
            indices.insert(hash, entries.clone());
        }
        // Preserve explicit risk even when the callee's panic-free proof failed.
        super::structural::visit_mir_summaries(&node.raw.mir_safety, &mut |body| {
            if super::structural::external_panic_calls(body)
                .next()
                .is_some()
            {
                paths.insert(hash, Unwind::Root(UnwindReason::ExternalMayPanic));
            }
        });
    }
    if paths.is_empty() && inherited.is_empty() {
        return 0;
    }
    let mut callers = BTreeMap::<&str, Vec<&str>>::new();
    for (&caller, node) in graph {
        for (dep, provider) in node.deps.edges() {
            if graph
                .get(dep.as_str())
                .is_some_and(|n| matches_provider(node, n, provider))
            {
                callers.entry(dep.as_str()).or_default().push(caller);
            }
        }
    }
    let roots = paths.keys().copied().collect();
    trace_callers(&callers, &mut paths, roots);
    // A filtered inventory can omit the local root. Its existing boundary
    // still blocks callers, but no path through a missing provider is known.
    let mut missing = BTreeSet::new();
    for &hash in &inherited {
        if let std::collections::btree_map::Entry::Vacant(slot) = paths.entry(hash) {
            slot.insert(Unwind::Root(UnwindReason::UnresolvedTransitive));
            missing.insert(hash);
        }
    }
    trace_callers(&callers, &mut paths, missing);

    let mut violated_count = 0usize;
    for (&caller, &link) in &paths {
        let Unwind::Via(dep) = link else { continue };
        if inherited.contains(caller) {
            continue;
        }
        let Some(indices) = indices.get(caller) else {
            continue;
        };
        let bad_callee = &graph[dep].raw.qualified_name;
        for &idx in indices {
            let v = &mut verdicts[idx];
            if !matches!(
                v.proof_status,
                ProofStatus::Proved | ProofStatus::Conditional
            ) || is_unwind_verdict(v)
            {
                continue;
            }
            if dependency_target_ids.contains(&v.target_id) {
                v.proof_status = ProofStatus::Conditional;
                v.active_boundaries.push(crate::model::ActiveBoundary {
                    boundary_id: UNWIND_BOUNDARY_ID.to_string(),
                    category: "third_party".to_string(),
                    reason: TRANSITIVE_UNWIND.into(),
                    assumption_text: format!(
                        "--verify-dep function transitively calls potentially unwinding callee `{bad_callee}`; panic-freedom remains unproved"
                    ),
                });
            } else {
                invalidate(v);
                let trace = unwind_path(graph, &paths, caller);
                let names = trace
                    .path
                    .iter()
                    .map(|hop| hop.name.as_str())
                    .collect::<Vec<_>>()
                    .join(" -> ");
                let msg = format!(
                    "inter-procedural unwind violation: panic-free contract calls potentially unwinding callee `{bad_callee}`; panic freedom unproved along {names}"
                );
                v.unwind_path = Some(trace);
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

// A leading underscore starts an identifier (for example `_1` or `_0e0`).
// Check the first digit before removing any Rust digit separators.
fn numeric_literal(s: &str) -> Option<String> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    digits
        .as_bytes()
        .first()?
        .is_ascii_digit()
        .then(|| s.replace('_', ""))
}

fn parse_float_lit(s: &str) -> Option<f64> {
    let stripped = numeric_literal(
        s.strip_suffix("f64")
            .or_else(|| s.strip_suffix("f32"))
            .unwrap_or(s),
    )?;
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
            if let Some(v) = numeric_literal(rhs).and_then(|s| s.parse::<i128>().ok()) {
                // WS-5: Duration accessor preconditions (`d.as_nanos() > 0`, `d.as_secs() >= 1`).
                let dur_base = lhs
                    .strip_suffix(".as_nanos()")
                    .map(|b| (b, false))
                    .or_else(|| lhs.strip_suffix(".as_secs()").map(|b| (b, true)));
                if let Some((base, is_secs)) = dur_base {
                    let is_pos =
                        (op == ">" && v == 0) || (op == ">=" && v == 1) || (op == "!=" && v == 0);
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
            if let Some(v) = numeric_literal(lhs).and_then(|s| s.parse::<i128>().ok()) {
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
pub(super) fn verify_call_site_preconditions<E: AnTTExecutor>(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
    engine: &VerificationEngine<E>,
) -> Result<(), VerifyError> {
    let (_, obligations) = collect_preconditions(verdicts, extractions)?;
    for (idx, raw, checks) in obligations {
        checks.check(raw, &mut verdicts[idx], engine)?;
    }
    Ok(())
}

type CallProof<'a> = (usize, &'a RawRustFunction, preconditions::Goals);
fn collect_preconditions<'a>(
    verdicts: &mut [TargetVerdict],
    extractions: &[&'a RustExtractionReport],
) -> Result<(usize, Vec<CallProof<'a>>), VerifyError> {
    let mut obligations = Vec::new();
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
            callee_specs.insert(
                hash,
                (owner, provider, param_names, conjuncts, &meta.requires),
            );
        }
    }

    if callee_specs.is_empty() {
        return Ok((0, obligations));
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
            let mut site_errors: Vec<String> = Vec::new();
            let mut goals = preconditions::Goals::default();
            if let Some(deps) = Delegations::extract(raw) {
                for site in deps.sites {
                    if matches!(site.kind, Kind::Call | Kind::Destructor)
                        && site.arguments_sha256.is_none()
                        && site
                            .callee
                            .as_deref()
                            .is_some_and(|hash| callee_specs.contains_key(hash))
                    {
                        site_errors.push(format!(
                            "missing precondition evidence for {:?} {} at {} bb{}",
                            site.kind,
                            site.callee.unwrap(),
                            site.caller,
                            site.block
                        ));
                    }
                }
            }
            for site in sites {
                let callee = site["callee"].as_str().unwrap_or("<unknown>");
                let (hash, provider) =
                    match (site.get("callee_def_hash"), site.get("callee_provider")) {
                        // Open dispatch remains an unresolved delegated obligation.
                        (Some(Value::Null), Some(Value::Null)) => continue,
                        (Some(Value::String(h)), Some(Value::String(p)))
                            if !h.is_empty() && !p.is_empty() =>
                        {
                            (h.as_str(), p.as_str())
                        }
                        _ => {
                            site_errors
                                .push(format!("missing compiler identity for call to `{callee}`"));
                            continue;
                        }
                    };
                let Some((source, expected, param_names, conjuncts, requires)) =
                    callee_specs.get(hash)
                else {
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

                goals.bind(site, requires)?;
                for conj in conjuncts {
                    match conj {
                        RequiresConjunct::Unsupported(expr) => {
                            site_errors
                                .push(format!("unsupported precondition `{expr}` for `{callee}`"));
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
                                site_errors.push(format!(
                                    "unresolved argument in `{raw_expr}` for `{callee}`"
                                ));
                                continue;
                            };
                            let iv_opt = args.get(arg_idx).and_then(|a| match field_opt {
                                None => a.get("interval").and_then(parse_interval_json),
                                Some(fname) => a
                                    .get("fields")
                                    .and_then(|f| f.get(fname))
                                    .and_then(parse_interval_json),
                            });
                            let satisfied =
                                iv_opt.is_some_and(|(lo, hi)| goals.interval(lo, hi, op, *val));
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
                                site_errors.push(format!(
                                    "unresolved arguments in `{raw_expr}` for `{callee}`"
                                ));
                                continue;
                            };
                            let satisfied = match *op {
                                "<" | "<=" => goals.pair(li, ri, *op == "<", args, arg_rels),
                                ">" | ">=" => goals.pair(ri, li, *op == ">", args, arg_rels),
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
                                site_errors.push(format!(
                                    "unresolved argument in `{raw_expr}` for `{callee}`"
                                ));
                                continue;
                            };
                            let has_fact = args
                                .get(arg_idx)
                                .and_then(|a| a.get("domain_facts"))
                                .and_then(Value::as_array)
                                .is_some_and(|arr| goals.membership(required_fact, arr));
                            if !has_fact {
                                site_errors.push(format!(
                                    "call-site precondition violation: call to `{callee}` at bb{bb} fails to establish `requires({raw_expr})` (missing domain fact `{required_fact}` on `{target}`)"
                                ));
                            }
                        }
                    }
                }
            }

            if site_errors.is_empty() {
                if let [idx] = verdict_indices[&unit.id].as_slice() {
                    obligations.push((*idx, raw, goals));
                }
            } else {
                if let Some(indices) = verdict_indices.get(&unit.id) {
                    let msg = site_errors.join("; ");
                    for &idx in indices {
                        let v = &mut verdicts[idx];
                        if !matches!(
                            v.proof_status,
                            ProofStatus::Proved | ProofStatus::Conditional
                        ) {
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

    Ok((violated_count, obligations))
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
                        if !matches!(
                            v.proof_status,
                            ProofStatus::Proved | ProofStatus::Conditional
                        ) {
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

/// The progress derivation must cover precisely this component. Regenerate
/// its input from the current compiler output, including the callee bodies.
/// A receipt for another caller or for a previous build cannot stand in.
fn induction(node: &Node<'_>, report: &RustExtractionReport, v: &TargetVerdict) -> bool {
    let raw = node.raw;
    let step = &raw.mir_safety["loop_progress"]["ranked"]["recursive_call"];
    let [site] = node.deps.sites.as_slice() else {
        return false;
    };
    if site.kind != Kind::Call
        || site.caller != raw.def_hash
        || site.cleanup
        || step["block"] != site.block
        || step["callee"].as_str() != site.callee.as_deref()
        || v.progress.outcome != ProofStatus::Proved
        || v.progress.discharged_by_safety
        || !v.progress.premises.is_empty()
    {
        return false;
    }
    let Some(text) = super::progress::termination::calls(raw, report) else {
        return false;
    };
    node.meta
        .is_some_and(|meta| super::progress::replay(raw, meta, Some(text), v).is_ok())
}

/// These lowerings only establish a library property, or assume the
/// generic law to specialize. They do not relate the extracted body's
/// result or state change to its declared postcondition.
pub fn supporting_lemma(name: &str) -> Option<VerificationDomain> {
    use VerificationDomain::*;
    Some(match name {
        "obligations.stateful_delta_err_rollback_ok"
        | "obligations.stateful_delta_ok_exhausted_ok"
        | "obligations.stateful_delta_err_preserves_field_ok"
        | "obligations.stateful_delta_backoff_growth_ok" => Structured,
        "obligations.specialization_ok" => Specialization,
        "obligations.codec_roundtrip_ok" | "obligations.codec_tagged_roundtrip_ok" => Scalar,
        "obligations.collection_buffer_window_ok"
        | "obligations.map_merge_ok"
        | "obligations.map_put_frame_ok"
        | "obligations.set_union_ok"
        | "obligations.set_insert_frame_ok" => Collections,
        _ => return None,
    })
}

pub fn proves_exits(name: &str) -> bool {
    matches!(
        name,
        "obligations.source_contract"
            | "obligations.exits_panic_free_ok"
            | "obligations.exits_unwind_safe_ok"
            | "obligations.mem_forget_replacement_cleanup_ok"
            | "obligations.u3_unsafe_boundary_ok"
            | "obligations.u2_covariant_erasure_ok"
            | "obligations.u2_hrtb_mut_reborrow_ok"
    )
}

fn delegated(b: &ActiveBoundary) -> bool {
    b.boundary_id == DELEGATED_BOUNDARY_ID
        && b.category == "third_party"
        && matches!(
            b.reason.as_str(),
            "delegated-callee-totality" | "unresolved-mir-dependencies"
        )
}

pub fn is_caller_premise(b: &ActiveBoundary) -> bool {
    b.boundary_id == "public-api-caller-precondition"
        && b.category == "caller_precondition"
        && b.reason == "unverified-external-callers"
}

fn caller_premise(node: &Node<'_>, b: &ActiveBoundary) -> bool {
    is_caller_premise(b)
        && node.raw.mir_safety["is_public_api"] == true
        && node
            .meta
            .is_some_and(|m| m.requires.iter().any(|s| s.trim() != "true"))
}

fn checked(node: &Node<'_>, v: &TargetVerdict) -> bool {
    // Match the primary receipt against the current compiler observations.
    // Sequence plans check all bounds failures. Other structured plans
    // must carry the independent panic-free exit proof.
    let exits = match &node.structured {
        Some(plan) => {
            let (Some(meta), Some(receipt)) = (node.meta, &v.antt_receipt) else {
                return false;
            };
            if plan.checked_domain(node.target, meta, &v.active_boundaries, receipt)
                != Some(v.domain)
            {
                return false;
            }
            plan.checks_exits()
                || v.theorem_names
                    .iter()
                    .any(|n| n == "obligations.exits_panic_free_ok")
        }
        None => v.theorem_names.iter().any(|n| proves_exits(n)),
    };
    matches!(
        v.proof_status,
        ProofStatus::Proved | ProofStatus::Conditional
    ) && (v.proof_status == ProofStatus::Proved) == v.active_boundaries.is_empty()
        && exits
        && !v
            .theorem_names
            .iter()
            .any(|n| supporting_lemma(n).is_some())
        && v.antt_receipt.is_some()
        && v.antt_receipt.iter().chain(&v.conjunct_receipts).all(|r| {
            r.verdict == contracts_antt::DualKernelVerdict::Passed
                && r.dual_kernel.terminal_passed
                && !r.allow_axioms_used
                && !r.allow_holes_used
        })
        && crate::classify::validate_target_verdict(v).is_ok()
}

/// Always recompute after loading the per-definition cache. Even a source
/// proof initially labelled Proved can have a dependency in a cleanup block.
pub(super) fn apply_workspace_call_graph_closure(
    verdicts: &mut [TargetVerdict],
    extractions: &[&RustExtractionReport],
    dependency_target_ids: &BTreeSet<String>,
) -> Result<(), VerifyError> {
    let graph = graph(extractions)?;
    propagate_unwind_exits(verdicts, &graph, dependency_target_ids);
    let mut by_id = BTreeMap::new();
    for (index, v) in verdicts.iter().enumerate() {
        by_id
            .entry(v.target_id.clone())
            .and_modify(|n| *n = None)
            .or_insert(Some(index));
    }
    let index = |node: &Node<'_>| by_id.get(node.target).copied().flatten();
    let mut proved = BTreeSet::new();
    for component in components(&graph) {
        let recursive = component.len() > 1
            || component
                .iter()
                .any(|&hash| graph[hash].deps.edges().any(|(id, _)| id == hash));
        let mut blocked = BTreeSet::new();
        for &hash in &component {
            let node = &graph[hash];
            let deps = &node.deps;
            let Some(i) = index(node) else {
                blocked.insert(format!("missing or ambiguous verdict for {hash}"));
                continue;
            };
            let v = &verdicts[i];
            if v.qualified_name != node.raw.qualified_name
                || v.source_file != node.raw.source.begin.file
                || !checked(node, v)
            {
                blocked.insert(format!("missing local proof for {hash}"));
            }
            if deps.open_dispatch {
                blocked.insert(format!("unresolved dispatch in {hash}"));
            }
            if deps.unresolved_drop {
                blocked.insert(format!("unresolved drop glue in {hash}"));
            }
            if recursive
                && v.active_boundaries
                    .iter()
                    .any(|b| !delegated(b) && !caller_premise(node, b))
            {
                blocked.insert(format!(
                    "recursive member {hash} depends on an external premise"
                ));
            }
            if recursive && !induction(node, extractions[node.owner], v) {
                blocked.insert(format!("missing recursive induction for {hash}"));
            }
            for (dep, provider) in deps.edges() {
                let dep = dep.as_str();
                let Some(callee) = graph.get(dep) else {
                    blocked.insert(format!("missing definition {dep} from provider {provider}"));
                    continue;
                };
                if !matches_provider(node, callee, provider) {
                    blocked.insert(format!("provider mismatch for {dep}"));
                } else if !component.contains(dep) && !proved.contains(dep) {
                    blocked.insert(format!(
                        "missing guarantee for {} ({dep})",
                        callee.raw.qualified_name
                    ));
                }
            }
        }
        let mut trusted = blocked.is_empty();
        for &hash in &component {
            let node = &graph[hash];
            let Some(i) = index(node) else { continue };
            let v = &mut verdicts[i];
            if !matches!(
                v.proof_status,
                ProofStatus::Proved | ProofStatus::Conditional
            ) {
                continue;
            }
            let had_boundary = v.active_boundaries.iter().any(delegated);
            let deps = &node.deps;
            if had_boundary
                || deps.open_dispatch
                || deps.unresolved_drop
                || deps
                    .sites
                    .iter()
                    .any(|site| !matches!(site.kind, Kind::Checked | Kind::Unwind))
            {
                v.active_boundaries.retain(|b| !delegated(b));
                if !blocked.is_empty() {
                    v.active_boundaries.push(ActiveBoundary {
                        boundary_id: DELEGATED_BOUNDARY_ID.into(),
                        category: "third_party".into(),
                        reason: "unresolved-mir-dependencies".into(),
                        assumption_text: blocked.iter().cloned().collect::<Vec<_>>().join("; "),
                    });
                }
                v.proof_status = if v.active_boundaries.is_empty() {
                    ProofStatus::Proved
                } else {
                    ProofStatus::Conditional
                };
            }
            // A proved call-site precondition discharges only the public
            // caller obligation for this invocation, never an external premise.
            trusted &= v.active_boundaries.iter().all(|b| caller_premise(node, b));
        }
        if trusted {
            proved.extend(component);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::DomainFamily;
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
                codegen_outputs: Vec::new(),
                codegen_instances: None,
                definition_ids: None,
                instance_ids: None,
                specializations: None,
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
            unwind_path: None,
        }
    }

    fn extracted_edge<'a>(
        caller: &str,
        dependencies: impl IntoIterator<Item = &'a str>,
    ) -> RawRustFunction {
        let ids = dependencies
            .into_iter()
            .map(|name| format!("h_{name}"))
            .collect::<Vec<_>>();
        mk_raw_fn(
            caller,
            json!({
                "is_acyclic": true,
                "provider_hash": "provider",
                "call_providers": ids.iter().map(|id| (id, "provider")).collect::<BTreeMap<_, _>>(),
                "interaction_sites": ids.iter().enumerate().map(|(index, id)| json!({
                    "caller": format!("h_{caller}"),
                    "block": index + 1, "cleanup": true, "normal": 2, "unwind": "abort",
                    "kind": "call", "callee": id, "provider": "provider",
                })).collect::<Vec<_>>(),
                "call_sites": [],
                "delegated_def_hashes": ids,
                "closures": [],
                "coroutine_bodies": [],
                "drop_glue_info": {
                    "has_external_drop": false, "local_drops": [],
                    "drop_providers": {}, "local_drop_hashes": [],
                }
            }),
        )
    }

    #[test]
    fn tarjan_orders_dependencies_and_retains_all_cycles() {
        let report = mk_report(
            "test",
            vec![
                extracted_edge("leaf", Some("external")),
                extracted_edge("caller", Some("leaf")),
                extracted_edge("self", Some("self")),
                extracted_edge("a", Some("b")),
                extracted_edge("b", Some("a")),
            ],
        );
        let graph = graph(&[&report]).unwrap();
        let ordered = components(&graph);
        assert_eq!(ordered.len(), 4);
        assert!(ordered.contains(&BTreeSet::from(["h_a", "h_b"])));
        assert!(ordered.contains(&BTreeSet::from(["h_self"])));
        let at = |id| ordered.iter().position(|c| c.contains(id)).unwrap();
        assert!(at("h_leaf") < at("h_caller"));
    }

    #[test]
    fn no_promotion_without_kernel_evidence_or_complete_sites() {
        let mut report = mk_report(
            "demo",
            vec![
                extracted_edge("caller", Some("leaf")),
                extracted_edge("leaf", None),
            ],
        );
        let mut verdicts = vec![
            mk_verdict(
                "caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict("leaf", ProofStatus::Proved, None),
        ];
        apply_workspace_call_graph_closure(&mut verdicts, &[&report], &BTreeSet::new()).unwrap();
        assert_eq!(verdicts[0].proof_status, ProofStatus::Conditional);
        let raw = &mut report.extraction.functions[0];
        let valid = raw.mir_safety.clone();
        raw.mir_safety["interaction_sites"] = json!([]);
        assert!(Delegations::extract(raw).is_none());
        raw.mir_safety = valid;
        raw.mir_safety["interaction_sites"][0]["provider"] = json!("changed");
        assert!(Delegations::extract(raw).is_none());
    }

    #[test]
    fn explicit_external_panic_reaches_callers_of_a_failed_body() {
        let mut worker = extracted_edge("app::worker", None);
        worker.mir_safety["extern_boundaries"] = json!({"may_panic_calls": ["runtime::start"]});
        let report = mk_report(
            "app",
            vec![worker, extracted_edge("app::build", Some("app::worker"))],
        );
        let mut verdicts = vec![
            mk_verdict("app::worker", ProofStatus::Violated, None),
            mk_verdict("app::build", ProofStatus::Proved, None),
        ];
        assert_eq!(
            propagate_unwind_exits(&mut verdicts, &graph(&[&report]).unwrap(), &BTreeSet::new()),
            1
        );
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        assert_eq!(
            verdicts[1].unwind_path.as_ref().unwrap().reason,
            UnwindReason::ExternalMayPanic
        );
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
                extracted_edge("app::panicking_leaf", None),
                extracted_edge("app::direct_caller", Some("app::panicking_leaf")),
                extracted_edge("app::transitive_caller", Some("app::direct_caller")),
                extracted_edge("app::honest_unwind_caller", Some("app::panicking_leaf")),
                extracted_edge("app::dep_caller", Some("dep::wrapper")),
            ],
        );
        let rep_dep = mk_report(
            "dep",
            vec![
                extracted_edge("dep::wrapper", Some("dep::panics")),
                extracted_edge("dep::panics", None),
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
        let violated =
            propagate_unwind_exits(&mut verdicts, &graph(&[&rep_ws, &rep_dep]).unwrap(), &deps);
        assert_eq!(violated, 3);
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        assert_eq!(verdicts[2].proof_status, ProofStatus::Violated);
        // Honest exits(unwind) caller remains Conditional
        assert_eq!(verdicts[3].proof_status, ProofStatus::Conditional);
        // Dep wrapper downgraded to unwind-Conditional (not Violated), while workspace caller is Violated
        assert_eq!(verdicts[5].proof_status, ProofStatus::Conditional);
        assert!(is_unwind_verdict(&verdicts[5]));
        assert_eq!(verdicts[4].proof_status, ProofStatus::Violated);
        let single_pass = verdicts[4].unwind_path.clone().unwrap();
        assert_eq!(single_pass.reason, UnwindReason::CleanupOnly);
        let path = &single_pass.path;
        assert_eq!(path.len(), 3);
        assert_eq!(path[0].target_id, "rustc:app::dep_caller");
        assert_eq!(path[1].definition, "h_dep::wrapper");
        assert_eq!(path[2].provider, "provider");
        assert_eq!(path[2].name, "dep::panics");
        assert_eq!(path[2].source_file, "src/lib.rs");
        assert_eq!(path[2].line, 1);

        // Reuse the already closed dependency as in the workspace pass.
        // Neither its display text nor the order of the reports is evidence.
        for boundary in &mut verdicts[5].active_boundaries {
            boundary.assumption_text = "unrelated".into();
        }
        verdicts[4] = mk_verdict("app::dep_caller", ProofStatus::Proved, None);
        let both = graph(&[&rep_dep, &rep_ws]).unwrap();
        assert_eq!(propagate_unwind_exits(&mut verdicts, &both, &deps), 1);
        assert_eq!(verdicts[4].unwind_path.as_ref(), Some(&single_pass));
        assert_eq!(propagate_unwind_exits(&mut verdicts, &both, &deps), 0);

        // A different provider invalidates that edge. A boundary from
        // the first pass still blocks promotion but cannot identify a root.
        let mut changed = rep_dep;
        changed.extraction.functions[1].mir_safety["provider_hash"] = json!("different");
        let mismatched = graph(&[&changed, &rep_ws]).unwrap();
        verdicts[4] = mk_verdict("app::dep_caller", ProofStatus::Proved, None);
        assert_eq!(propagate_unwind_exits(&mut verdicts, &mismatched, &deps), 1);
        let partial = verdicts[4].unwind_path.as_ref().unwrap();
        assert_eq!(partial.reason, UnwindReason::UnresolvedTransitive);
        assert_eq!(partial.path.len(), 2);
        verdicts[4] = mk_verdict("app::dep_caller", ProofStatus::Proved, None);
        verdicts[5] = mk_verdict("dep::wrapper", ProofStatus::Proved, None);
        assert_eq!(propagate_unwind_exits(&mut verdicts, &mismatched, &deps), 0);
        assert_eq!(verdicts[4].proof_status, ProofStatus::Proved);
    }

    #[test]
    fn unwind_paths_end_at_the_nearest_root_even_in_a_cycle() {
        let report = mk_report(
            "app",
            vec![
                extracted_edge("b", ["z", "a", "x", "far"]),
                extracted_edge("a", Some("b")),
                extracted_edge("far", Some("c")),
                extracted_edge("c", None),
                extracted_edge("x", None),
                extracted_edge("z", None),
            ],
        );
        let mut rows: Vec<_> =
            ["a", "b", "far"]
                .into_iter()
                .map(|name| mk_verdict(name, ProofStatus::Proved, None))
                .chain(["z", "c", "x"].into_iter().map(|name| {
                    mk_verdict(name, ProofStatus::Conditional, Some(UNWIND_BOUNDARY_ID))
                }))
                .collect();
        assert_eq!(
            propagate_unwind_exits(&mut rows, &graph(&[&report]).unwrap(), &BTreeSet::new()),
            3
        );
        let trace = rows[0].unwind_path.as_ref().unwrap();
        let ids: Vec<_> = trace
            .path
            .iter()
            .map(|node| node.definition.as_str())
            .collect();
        assert_eq!(ids, ["h_a", "h_b", "h_x"]);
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
            mk_verdict(
                "routing::unvalidated_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "routing::validated_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict("routing::first_candidate", ProofStatus::Proved, None),
            mk_verdict(
                "routing::rel_bad_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "routing::rel_good_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
        ];

        for (unit, verdict) in rep.units.iter().zip(&mut verdicts) {
            verdict.target_id.clone_from(&unit.id);
        }
        // The same display name on both callers must not conflate their
        // verdicts. Renaming a displayed callee cannot hide its requirement.
        rep.extraction.functions[2].qualified_name =
            rep.extraction.functions[1].qualified_name.clone();
        rep.extraction.functions[1].mir_safety["call_sites"][0]["callee"] = json!("other");
        let mut changed = rep.clone();
        changed.extraction.functions[2].mir_safety["call_sites"][0]["callee_provider"] =
            json!("changed");
        let mut valid_caller = [verdicts[2].clone()];
        assert_eq!(
            collect_preconditions(&mut valid_caller, &[&changed])
                .unwrap()
                .0,
            1
        );
        assert!(valid_caller[0]
            .diagnostic
            .as_deref()
            .unwrap()
            .contains("provider"));
        let violated = collect_preconditions(&mut verdicts, &[&rep]).unwrap().0;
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
            mk_verdict(
                "frame::FrameSlice::<'frame>::read_cql_bytes",
                ProofStatus::Proved,
                None,
            ),
            mk_verdict(
                "frame::FrameSlice::read_cql_bytes_advancing",
                ProofStatus::Proved,
                None,
            ),
            mk_verdict(
                "frame::BytesSeqIter::next_buggy",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "frame::BytesSeqIter::next_fixed",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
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
    fn numeric_parameter_names_remain_parameters() {
        for expr in ["n < _1", "_1 > n", "n > _0e0", "_0e0 < n"] {
            let mut parts = Vec::new();
            parse_requires_conjuncts(expr, &mut parts);
            assert!(matches!(
                parts.as_slice(),
                [RequiresConjunct::ParamCmp { .. }]
            ));
        }
        let mut parts = Vec::new();
        parse_requires_conjuncts("n > -1_000", &mut parts);
        assert!(matches!(
            parts.as_slice(),
            [RequiresConjunct::ConstCmp { val: -1000, .. }]
        ));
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
        let mk_unit =
            |idx: usize, id: &str, requires: Vec<&str>| contracts_frontend_rust::RustDefinition {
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
            mk_unit(
                0,
                "rustc:cfg",
                vec!["timeout.as_secs() >= 1 && factor.is_finite() && factor > 0.0"],
            ),
            mk_unit(1, "rustc:bad", vec![]),
            mk_unit(2, "rustc:good", vec![]),
        ];

        let mut verdicts = vec![
            mk_verdict("policy::configure", ProofStatus::Conditional, None),
            mk_verdict(
                "policy::bad_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
            mk_verdict(
                "policy::good_caller",
                ProofStatus::Conditional,
                Some(DELEGATED_BOUNDARY_ID),
            ),
        ];

        for (unit, verdict) in rep.units.iter().zip(&mut verdicts) {
            verdict.target_id.clone_from(&unit.id);
        }
        let violated = collect_preconditions(&mut verdicts, &[&rep]).unwrap().0;
        assert_eq!(violated, 1);
        assert_eq!(verdicts[1].proof_status, ProofStatus::Violated);
        let diag = verdicts[1].diagnostic.as_deref().unwrap_or("");
        assert!(diag.contains("duration_secs_ge1"), "diag: {diag}");
        assert!(diag.contains("float_finite"), "diag: {diag}");
        assert!(diag.contains("float_pos"), "diag: {diag}");
        assert_eq!(verdicts[2].proof_status, ProofStatus::Conditional);
    }
}
