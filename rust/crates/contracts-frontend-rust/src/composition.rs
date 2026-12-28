//! Local pure helper call expansion (`expand_local_calls`) and checked slice/buffer
//! cursor-split lowering (`lower_cursor_split`).
//!
//! Neither transformation introduces unproven axioms:
//! - `expand_local_calls` inlines pure, extracted, ready local helper definitions into
//!   caller IR with strict cycle rejection, call-depth limits, node budgets, signature
//!   matching, and call-site precondition assertions (`failure: "panic"`).
//! - `lower_cursor_split` lowers a rustc-identified slice prefix split (`cursor.rs`) into
//!   checked length comparison, `split_at` panic guard (`requested <= cursor.len`),
//!   mutable cursor length update, and boolean prefix-success return value.

use contracts_schema::{canonical_json_sha256, ProofStatus};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

use crate::driver::{Parameter, RawRustFunction};
use crate::error::RustFrontendError;
use crate::shared_ir::SourceSpan;

/// Default maximum inlining call depth for `expand_local_calls`.
pub const DEFAULT_MAX_INLINE_DEPTH: usize = 16;

/// Default maximum visited AST node budget during a single caller expansion.
pub const DEFAULT_EXPANSION_NODE_BUDGET: usize = 4096;

/// Configuration bounds for `expand_local_calls`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompositionConfig {
    pub max_depth: usize,
    pub node_budget: usize,
}

impl Default for CompositionConfig {
    fn default() -> Self {
        Self {
            max_depth: DEFAULT_MAX_INLINE_DEPTH,
            node_budget: DEFAULT_EXPANSION_NODE_BUDGET,
        }
    }
}

/// Dependency record attached to a `CompositionUnit`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompositionDependency {
    pub target_id: String,
    pub qualified_name: String,
    pub kind: String,
    pub status: String,
    pub used_as_axiom: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dependency_fingerprint: Option<String>,
}

/// Receipt recorded for each expanded local call site.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExpandedCallRecord {
    pub target_id: String,
    pub unit_fingerprint: String,
    pub contract_fingerprint: String,
    pub arguments: String,
    pub source: Value,
}

/// Typed MIR unit participating in local pure helper expansion.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CompositionUnit {
    pub target_id: String,
    pub qualified_name: String,
    pub def_hash: String,
    pub extraction_status: String,
    pub closure_status: String,
    pub unsupported_reason: Option<String>,
    pub parameters: Vec<Parameter>,
    pub result_type: Value,
    pub body: Option<Value>,
    pub dependencies: Vec<CompositionDependency>,
    #[serde(default)]
    pub assumptions: Vec<Value>,
    /// Contract status (`"ready"` or `"pending"`).
    pub contract_status: String,
    /// Typed contract `requires` clauses (JSON AST matching `contracts.py` or `contracts_expr`).
    #[serde(default)]
    pub contract_requires: Vec<Value>,
    #[serde(default)]
    pub contract_models: BTreeMap<String, Value>,
    #[serde(default)]
    pub contract_modifies: Vec<Value>,
    pub contract_fingerprint: String,
    #[serde(default)]
    pub mutable_parameters: Vec<String>,
    #[serde(default)]
    pub parameter_projections: Vec<Value>,
    #[serde(default)]
    pub atomic_event: Option<Value>,
    #[serde(default)]
    pub expanded_calls: Vec<ExpandedCallRecord>,
    pub ir_fingerprint: String,
    pub dependency_fingerprint: String,
    pub unit_fingerprint: String,
    pub proof_status: ProofStatus,
}

fn is_scalar_mir_type(ty: &Value) -> bool {
    matches!(
        ty.get("kind").and_then(Value::as_str),
        Some("integer" | "bool")
    )
}

fn check_pure_callee(unit: &CompositionUnit) -> Result<(), RustFrontendError> {
    if !unit.assumptions.is_empty()
        || unit.extraction_status != "extracted"
        || unit.contract_status != "ready"
        || unit.body.is_none()
    {
        return Err(RustFrontendError::Composition(
            "callee requires an extracted, annotated pure definition".into(),
        ));
    }
    let empty_footprint = unit.contract_modifies.is_empty()
        || unit.contract_modifies == vec![json!({"op": "empty-footprint"})];
    if unit.atomic_event.is_some()
        || !unit.contract_models.is_empty()
        || !unit.mutable_parameters.is_empty()
        || !unit.parameter_projections.is_empty()
        || !empty_footprint
        || unit.parameters.iter().any(|p| !is_scalar_mir_type(&p.ty))
        || !is_scalar_mir_type(&unit.result_type)
    {
        return Err(RustFrontendError::Composition(
            "callee needs a checked effect or projection model".into(),
        ));
    }
    if unit.dependencies.iter().any(|d| d.kind != "internal") {
        return Err(RustFrontendError::Composition(
            "callee has non-internal dependency and cannot be inlined locally".into(),
        ));
    }
    Ok(())
}

fn substitute_parameters(
    node: &Value,
    parameters: &BTreeMap<String, Value>,
) -> Result<Value, RustFrontendError> {
    match node {
        Value::Array(items) => items
            .iter()
            .map(|n| substitute_parameters(n, parameters))
            .collect::<Result<Vec<_>, _>>()
            .map(Value::Array),
        Value::Object(map) => {
            if map.get("op").and_then(Value::as_str) == Some("parameter") {
                let pid = map
                    .get("parameter")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        RustFrontendError::Composition("parameter node missing `parameter`".into())
                    })?;
                return parameters.get(pid).cloned().ok_or_else(|| {
                    RustFrontendError::Composition(format!(
                        "unknown callee parameter `{pid}` during substitution"
                    ))
                });
            }
            let mut out = serde_json::Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), substitute_parameters(v, parameters)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn substitute_results(
    node: &Value,
    results: &BTreeMap<String, Value>,
) -> Result<Value, RustFrontendError> {
    match node {
        Value::Array(items) => items
            .iter()
            .map(|n| substitute_results(n, results))
            .collect::<Result<Vec<_>, _>>()
            .map(Value::Array),
        Value::Object(map) => {
            if map.get("op").and_then(Value::as_str) == Some("call-result") {
                let slot = map.get("slot").and_then(Value::as_str).ok_or_else(|| {
                    RustFrontendError::Composition("call-result node missing `slot`".into())
                })?;
                return results.get(slot).cloned().ok_or_else(|| {
                    RustFrontendError::Composition("call result has no dominating call".into())
                });
            }
            let mut out = serde_json::Map::with_capacity(map.len());
            for (k, v) in map {
                out.insert(k.clone(), substitute_results(v, results)?);
            }
            Ok(Value::Object(out))
        }
        other => Ok(other.clone()),
    }
}

fn precondition_to_guard(
    node: &Value,
    arguments: &BTreeMap<String, Value>,
    source: &Value,
) -> Result<Value, RustFrontendError> {
    fn extract_arg<'a>(expr: &Value, arguments: &'a BTreeMap<String, Value>) -> Option<&'a Value> {
        let mut cur = expr;
        if cur.get("op").and_then(Value::as_str) == Some("to-math") {
            cur = cur.get("value")?;
        }
        if cur.get("op").and_then(Value::as_str) == Some("cast")
            && cur.get("kind").and_then(Value::as_str) == Some("to-math")
        {
            cur = cur.get("expr")?;
        }
        if cur.get("op").and_then(Value::as_str) == Some("symbol") {
            let name = cur.get("name").and_then(Value::as_str)?;
            return arguments.get(name);
        }
        None
    }

    fn lower_operand(
        expr: &Value,
        ty: &Value,
        arguments: &BTreeMap<String, Value>,
        source: &Value,
    ) -> Result<Value, RustFrontendError> {
        if let Some(arg) = extract_arg(expr, arguments) {
            if arg.get("type") == Some(ty) {
                return Ok(arg.clone());
            }
        }
        if expr.get("op").and_then(Value::as_str) == Some("literal")
            && ty.get("kind").and_then(Value::as_str) == Some("integer")
        {
            let bits = ty.get("bits").and_then(Value::as_u64).unwrap_or(0) as u32;
            let signed = ty.get("signed").and_then(Value::as_bool).unwrap_or(false);
            if matches!(bits, 8 | 16 | 32 | 64 | 128) {
                let fits = if signed {
                    expr.get("value")
                        .and_then(Value::as_i64)
                        .map(i128::from)
                        .is_some_and(|v| {
                            bits == 128 || {
                                let lim = 1i128 << (bits - 1);
                                (-lim..lim).contains(&v)
                            }
                        })
                } else {
                    expr.get("value")
                        .and_then(Value::as_u64)
                        .map(u128::from)
                        .is_some_and(|v| bits == 128 || v < (1u128 << bits))
                };
                if fits {
                    return Ok(json!({
                        "id": "",
                        "op": "literal",
                        "source": source,
                        "type": ty,
                        "value": expr["value"],
                    }));
                }
            }
        }
        Err(RustFrontendError::Composition(
            "callee precondition needs a wider call-site comparison".into(),
        ))
    }

    let op = node
        .get("op")
        .and_then(Value::as_str)
        .ok_or_else(|| RustFrontendError::Composition("precondition node missing `op`".into()))?;

    let (left, right) = match op {
        "&&" | "||" => (
            precondition_to_guard(&node["left"], arguments, source)?,
            precondition_to_guard(&node["right"], arguments, source)?,
        ),
        "==" | "!=" | "<" | ">" | "<=" | ">=" => {
            let ref_arg = extract_arg(&node["left"], arguments)
                .or_else(|| extract_arg(&node["right"], arguments))
                .ok_or_else(|| {
                    RustFrontendError::Composition(
                        "callee precondition requires a scalar comparison".into(),
                    )
                })?;
            let ty = ref_arg.get("type").ok_or_else(|| {
                RustFrontendError::Composition("argument missing `type`".into())
            })?;
            (
                lower_operand(&node["left"], ty, arguments, source)?,
                lower_operand(&node["right"], ty, arguments, source)?,
            )
        }
        _ => {
            return Err(RustFrontendError::Composition(format!(
                "unsupported callee precondition operator `{op}` at call site"
            )));
        }
    };

    let bool_ty = json!({"kind": "bool", "bits": 1, "signed": false});
    Ok(json!({
        "id": "",
        "op": "binary",
        "operator": op,
        "source": source,
        "type": bool_ty,
        "left": left,
        "right": right,
        "requires": [],
        "outcomes": ["normal"],
        "domain": {
            "arithmetic": "non-arithmetic",
            "overflow": "not-applicable",
            "type": bool_ty,
        }
    }))
}

fn number_nodes(node: &mut Value, next_id: &mut usize) {
    match node {
        Value::Object(map) => {
            if map.contains_key("op") && map.contains_key("id") {
                map.insert("id".to_string(), Value::String(format!("m{}", *next_id)));
                *next_id += 1;
            }
            // Deterministic lexicographic key iteration via serde_json::Map (BTreeMap by default).
            for v in map.values_mut() {
                number_nodes(v, next_id);
            }
        }
        Value::Array(items) => {
            for v in items {
                number_nodes(v, next_id);
            }
        }
        _ => {}
    }
}

struct Expander<'a> {
    definitions: &'a BTreeMap<String, &'a CompositionUnit>,
    result_type: &'a Value,
    max_depth: usize,
    budget: usize,
    active_stack: BTreeSet<String>,
    calls: Vec<ExpandedCallRecord>,
    referenced_direct: BTreeSet<String>,
}

impl<'a> Expander<'a> {
    fn visit(
        &mut self,
        node: &Value,
        results: &BTreeMap<String, Value>,
        continuation: Option<&Value>,
        depth: usize,
    ) -> Result<Value, RustFrontendError> {
        if self.budget == 0 {
            return Err(RustFrontendError::Composition(
                "call expansion exceeds the scalar statement budget".into(),
            ));
        }
        self.budget -= 1;

        let op = node
            .get("op")
            .and_then(Value::as_str)
            .ok_or_else(|| RustFrontendError::Composition("MIR node missing `op`".into()))?;

        match op {
            "invoke" => {
                let callee_hash = node
                    .get("callee")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        RustFrontendError::Composition("invoke node missing `callee`".into())
                    })?;
                if self.active_stack.contains(callee_hash) {
                    return Err(RustFrontendError::Composition(format!(
                        "recursive call cycle detected involving `{callee_hash}`"
                    )));
                }
                let next_depth = depth + 1;
                if next_depth > self.max_depth {
                    return Err(RustFrontendError::Composition(format!(
                        "call expansion depth {next_depth} exceeds max_depth {}",
                        self.max_depth
                    )));
                }
                let callee = *self.definitions.get(callee_hash).ok_or_else(|| {
                    RustFrontendError::Composition(format!(
                        "missing local helper definition `{callee_hash}`"
                    ))
                })?;
                check_pure_callee(callee)?;

                let raw_args = node
                    .get("arguments")
                    .and_then(Value::as_array)
                    .ok_or_else(|| {
                        RustFrontendError::Composition("invoke node missing `arguments` array".into())
                    })?;
                let mut args = Vec::with_capacity(raw_args.len());
                for a in raw_args {
                    args.push(substitute_results(a, results)?);
                }

                let arg_types_match = args.len() == callee.parameters.len()
                    && args
                        .iter()
                        .zip(&callee.parameters)
                        .all(|(a, p)| a.get("type") == Some(&p.ty));
                if node.get("type") != Some(&callee.result_type) || !arg_types_match {
                    return Err(RustFrontendError::Composition(
                        "callee signature does not match the MIR call".into(),
                    ));
                }

                if depth == 0 {
                    self.referenced_direct.insert(callee.target_id.clone());
                }
                self.calls.push(ExpandedCallRecord {
                    target_id: callee.target_id.clone(),
                    unit_fingerprint: callee.unit_fingerprint.clone(),
                    contract_fingerprint: callee.contract_fingerprint.clone(),
                    arguments: canonical_json_sha256(&args)?,
                    source: node.get("source").cloned().unwrap_or(Value::Null),
                });

                let param_map: BTreeMap<String, Value> = callee
                    .parameters
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| (p.id.clone(), a.clone()))
                    .collect();
                let callee_body = callee.body.as_ref().expect("checked in check_pure_callee");
                let substituted = substitute_parameters(callee_body, &param_map)?;

                // Build nested continuation if an outer continuation already exists.
                let combined_cont = match continuation {
                    None => node.clone(),
                    Some(outer_cont) => {
                        let mut spliced = node.clone();
                        // Evaluate inner `then` under outer continuation when inner returns.
                        // Wrap by replacing inner's `then` recursively during return handling:
                        // disallow ambiguous nested continuations when inner invoke has its own
                        // continuation; instead evaluate inner body with inner invoke as cont,
                        // and handle outer continuation at inner's terminal returns via wrapper!
                        let inner_then = spliced.get("then").cloned().ok_or_else(|| {
                            RustFrontendError::Composition("invoke node missing `then`".into())
                        })?;
                        // Expand inner_then lazily by keeping a chain marker.
                        spliced.as_object_mut().unwrap().insert(
                            "__outer_cont".to_string(),
                            json!({"inner_then": inner_then, "outer": outer_cont}),
                        );
                        spliced
                    }
                };

                self.active_stack.insert(callee_hash.to_string());
                let checked_res = self.visit(&substituted, results, Some(&combined_cont), next_depth);
                self.active_stack.remove(callee_hash);
                let mut checked = checked_res?;

                let named_args: BTreeMap<String, Value> = callee
                    .parameters
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| (p.name.clone(), a.clone()))
                    .collect();
                let call_source = node.get("source").cloned().unwrap_or(Value::Null);
                for req in callee.contract_requires.iter().rev() {
                    if req.get("op").and_then(Value::as_str) == Some("literal")
                        && req.get("value").and_then(Value::as_bool) == Some(true)
                    {
                        continue;
                    }
                    let cond = precondition_to_guard(req, &named_args, &call_source)?;
                    checked = json!({
                        "id": "",
                        "op": "assert",
                        "source": call_source,
                        "type": self.result_type,
                        "condition": cond,
                        "failure": "panic",
                        "then": checked,
                    });
                }
                Ok(checked)
            }
            "return" => {
                let val = substitute_results(&node["value"], results)?;
                if let Some(cont) = continuation {
                    let slot = cont
                        .get("slot")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            RustFrontendError::Composition("continuation invoke missing `slot`".into())
                        })?;
                    let mut nested_results = results.clone();
                    nested_results.insert(slot.to_string(), val);
                    if let Some(chain) = cont.get("__outer_cont") {
                        let inner_then = &chain["inner_then"];
                        let outer = &chain["outer"];
                        self.visit(inner_then, &nested_results, Some(outer), depth.saturating_sub(1))
                    } else {
                        let then_node = cont.get("then").ok_or_else(|| {
                            RustFrontendError::Composition("continuation invoke missing `then`".into())
                        })?;
                        self.visit(then_node, &nested_results, None, depth.saturating_sub(1))
                    }
                } else {
                    substitute_results(node, results)
                }
            }
            "scope" => {
                let stmts = node
                    .get("statements")
                    .and_then(Value::as_array)
                    .ok_or_else(|| {
                        RustFrontendError::Composition("scope node missing `statements`".into())
                    })?;
                if stmts.len() != 1 {
                    return Err(RustFrontendError::Composition(
                        "scope node must have exactly one statement".into(),
                    ));
                }
                let inner = self.visit(&stmts[0], results, continuation, depth)?;
                if continuation.is_some() {
                    Ok(inner)
                } else {
                    let mut out = node.clone();
                    out.as_object_mut()
                        .unwrap()
                        .insert("statements".to_string(), Value::Array(vec![inner]));
                    Ok(out)
                }
            }
            "if" | "assert" => {
                let mut out = node.clone();
                let obj = out.as_object_mut().unwrap();
                obj.insert("type".to_string(), self.result_type.clone());
                let cond = substitute_results(&node["condition"], results)?;
                obj.insert("condition".to_string(), cond);
                for branch_key in ["then", "else"] {
                    if let Some(branch) = node.get(branch_key) {
                        let expanded = self.visit(branch, results, continuation, depth)?;
                        obj.insert(branch_key.to_string(), expanded);
                    }
                }
                Ok(out)
            }
            _ => Err(RustFrontendError::Composition(format!(
                "unsupported control flow `{op}` at call site"
            ))),
        }
    }
}

/// Expand all pure local helper calls in a single caller unit, returning `(expanded_body, call_records)`.
pub fn expand_single_caller(
    caller: &CompositionUnit,
    all_units: &[CompositionUnit],
    config: CompositionConfig,
) -> Result<(Value, Vec<ExpandedCallRecord>), RustFrontendError> {
    let body = caller.body.as_ref().ok_or_else(|| {
        RustFrontendError::Composition("caller has no extracted MIR body".into())
    })?;
    let definitions: BTreeMap<String, &CompositionUnit> = all_units
        .iter()
        .map(|u| (u.def_hash.clone(), u))
        .collect();

    let mut active_stack = BTreeSet::new();
    active_stack.insert(caller.def_hash.clone());
    let mut expander = Expander {
        definitions: &definitions,
        result_type: &caller.result_type,
        max_depth: config.max_depth,
        budget: config.node_budget,
        active_stack,
        calls: Vec::new(),
        referenced_direct: BTreeSet::new(),
    };

    let mut expanded = expander.visit(body, &BTreeMap::new(), None, 0)?;

    let declared_deps: BTreeSet<String> = caller
        .dependencies
        .iter()
        .map(|d| d.target_id.clone())
        .collect();
    if declared_deps != expander.referenced_direct
        || caller.dependencies.iter().any(|d| d.kind != "internal")
    {
        return Err(RustFrontendError::Composition(
            "the compiled call graph does not match the expanded calls".into(),
        ));
    }

    let mut next_id = 0usize;
    number_nodes(&mut expanded, &mut next_id);
    Ok((expanded, expander.calls))
}

/// Expand pure local helper calls across a slice of `CompositionUnit`s in place.
///
/// Any caller whose local expansion fails (missing callee, unannotated/impure callee,
/// cycle, depth exceeded, budget exceeded, signature mismatch, unsupported precondition)
/// fails closed to `extraction_status = "unsupported"`, `closure_status = "unsupported"`,
/// `body = None`, with `unsupported_reason` set.
pub fn expand_local_calls(
    units: &mut [CompositionUnit],
    config: CompositionConfig,
) -> Result<(), RustFrontendError> {
    let snapshot: Vec<CompositionUnit> = units.to_vec();
    for unit in units.iter_mut() {
        if unit.extraction_status != "extracted" || unit.dependencies.is_empty() {
            continue;
        }
        match expand_single_caller(unit, &snapshot, config) {
            Ok((expanded_body, calls)) => {
                unit.body = Some(expanded_body);
                unit.closure_status = "extracted".to_string();
                unit.unsupported_reason = None;
                for dep in &mut unit.dependencies {
                    dep.status = "extracted".to_string();
                    dep.used_as_axiom = false;
                    if let Some(call) = calls.iter().find(|c| c.target_id == dep.target_id) {
                        dep.dependency_fingerprint = Some(call.unit_fingerprint.clone());
                    }
                }
                unit.dependency_fingerprint = canonical_json_sha256(&json!({
                    "dependencies": unit.dependency_fingerprint,
                    "calls": calls,
                }))?;
                unit.expanded_calls = calls;
            }
            Err(error) => {
                unit.extraction_status = "unsupported".to_string();
                unit.closure_status = "unsupported".to_string();
                unit.body = None;
                unit.unsupported_reason = Some(error.to_string());
            }
        }
        unit.ir_fingerprint = canonical_json_sha256(&json!({
            "raw_mir": unit.ir_fingerprint,
            "expanded": unit.body,
        }))?;
        unit.proof_status = ProofStatus::Unproved;
        unit.unit_fingerprint = canonical_json_sha256(&json!({
            "target_id": unit.target_id,
            "qualified_name": unit.qualified_name,
            "extraction_status": unit.extraction_status,
            "closure_status": unit.closure_status,
            "ir_fingerprint": unit.ir_fingerprint,
            "dependency_fingerprint": unit.dependency_fingerprint,
            "contract_fingerprint": unit.contract_fingerprint,
        }))?;
    }
    Ok(())
}

// ============================================================================
// Cursor-Split Lowering (`cursor.py` semantics)
// ============================================================================

/// One branch (`then` or `else`) of a rustc-identified slice prefix split.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CursorBranchSpec {
    pub prefix: bool,
    pub consumed: bool,
    pub split: bool,
    pub source: SourceSpan,
}

/// Rustc-identified slice/buffer prefix split descriptor emitted by `driver/src/cursor.rs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CursorSplitSpec {
    pub comparison: String,
    pub source: SourceSpan,
    #[serde(rename = "then")]
    pub then_branch: CursorBranchSpec,
    #[serde(rename = "else")]
    pub else_branch: CursorBranchSpec,
}

/// Result of lowering a cursor-split function into checked scalar MIR.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LoweredCursorSplit {
    pub parameters: Vec<Parameter>,
    pub result_type: Value,
    pub body: Value,
    pub mutable_parameters: Vec<String>,
}

/// Lower a rustc-identified slice/buffer cursor prefix split (`cursor.py` semantics)
/// into checked length comparison, `split_at` panic guard, cursor length post-state,
/// and boolean prefix-success return value.
pub fn lower_cursor_split(
    split: &CursorSplitSpec,
    parameters: &[Parameter],
    fn_source: &SourceSpan,
) -> Result<LoweredCursorSplit, RustFrontendError> {
    if !matches!(split.comparison.as_str(), "<" | "<=") {
        return Err(RustFrontendError::Composition(format!(
            "unsupported cursor split comparison {:?}; expected `<` or `<=`",
            split.comparison
        )));
    }
    let [requested, cursor_orig] = parameters else {
        return Err(RustFrontendError::Composition(
            "cursor split requires exactly two parameters: (requested, cursor)".into(),
        ));
    };
    if requested.ty.get("kind").and_then(Value::as_str) != Some("integer")
        || requested.ty.get("signed").and_then(Value::as_bool) != Some(false)
    {
        return Err(RustFrontendError::Composition(
            "cursor split `requested` parameter must be an unsigned integer".into(),
        ));
    }
    if cursor_orig.name.trim().is_empty() || requested.name.trim().is_empty() {
        return Err(RustFrontendError::Composition(
            "cursor split parameters must be named".into(),
        ));
    }
    fn_source.validate("cursor_split.fn_source")?;
    split.source.validate("cursor_split.source")?;
    split.then_branch.source.validate("cursor_split.then")?;
    split.else_branch.source.validate("cursor_split.else")?;

    let word = requested.ty.clone();
    let bool_ty = json!({"kind": "bool", "bits": 1, "signed": false});
    let mut cursor = cursor_orig.clone();
    cursor.name = format!("{}.len", cursor.name);
    cursor.ty = word.clone();

    let mut next_id = 0usize;
    let mut alloc_id = || {
        let id = format!("m{next_id}");
        next_id += 1;
        id
    };

    let read_param = |param: &Parameter, alloc: &mut dyn FnMut() -> String| -> Value {
        json!({
            "op": "parameter",
            "id": alloc(),
            "type": word,
            "source": param.source,
            "parameter": param.id,
            "requires": ["object-alive", "initialized"],
        })
    };

    let make_binary = |op: &str,
                       source: &SourceSpan,
                       left: &Parameter,
                       right: &Parameter,
                       alloc: &mut dyn FnMut() -> String|
     -> Value {
        let is_sub = op == "-";
        let ty = if is_sub { word.clone() } else { bool_ty.clone() };
        let domain = json!({
            "type": ty,
            "arithmetic": if is_sub { "machine" } else { "non-arithmetic" },
            "overflow": if is_sub { "modulo-2^bits" } else { "not-applicable" },
        });
        let id = alloc();
        let left_node = read_param(left, alloc);
        let right_node = read_param(right, alloc);
        json!({
            "op": "binary",
            "id": id,
            "type": ty,
            "source": source,
            "operator": op,
            "domain": domain,
            "left": left_node,
            "right": right_node,
            "requires": [],
            "outcomes": ["normal"],
        })
    };

    let make_branch = |path: &CursorBranchSpec, alloc: &mut dyn FnMut() -> String| -> Value {
        let value_id = alloc();
        let value = json!({
            "op": "literal",
            "id": value_id,
            "type": bool_ty,
            "source": path.source,
            "value": path.prefix,
        });
        let remaining = if path.consumed {
            make_binary("-", &path.source, &cursor, requested, alloc)
        } else {
            read_param(&cursor, alloc)
        };
        let mut state = serde_json::Map::new();
        state.insert(cursor.id.clone(), remaining);
        let ret_id = alloc();
        let ret = json!({
            "op": "return",
            "id": ret_id,
            "type": bool_ty,
            "source": path.source,
            "value": value,
            "state": Value::Object(state),
        });
        if path.split {
            // `slice::split_at` panics when `requested > cursor.len` even if both outputs are discarded.
            let cond = make_binary("<=", &path.source, requested, &cursor, alloc);
            let assert_id = alloc();
            json!({
                "op": "assert",
                "id": assert_id,
                "type": bool_ty,
                "source": path.source,
                "condition": cond,
                "failure": "panic",
                "then": ret,
            })
        } else {
            ret
        }
    };

    let test = make_binary(&split.comparison, &split.source, &cursor, requested, &mut alloc_id);
    let then_node = make_branch(&split.then_branch, &mut alloc_id);
    let else_node = make_branch(&split.else_branch, &mut alloc_id);
    let if_id = alloc_id();
    let stmt = json!({
        "op": "if",
        "id": if_id,
        "type": bool_ty,
        "source": split.source,
        "condition": test,
        "then": then_node,
        "else": else_node,
    });
    let scope_id = alloc_id();
    let body = json!({
        "op": "scope",
        "id": scope_id,
        "type": bool_ty,
        "source": fn_source,
        "statements": [stmt],
        "cleanup": {
            "order": "reverse-completed-declarations",
            "transition": "end-scalar-lifetime",
        },
    });

    // Renumber deterministically so `scope` is `m0`.
    let mut final_body = body;
    let mut seq = 0usize;
    number_nodes(&mut final_body, &mut seq);

    Ok(LoweredCursorSplit {
        parameters: vec![requested.clone(), cursor.clone()],
        result_type: bool_ty,
        body: final_body,
        mutable_parameters: vec![cursor.id],
    })
}

/// Lower `raw_fn.cursor_split` in place on a `RawRustFunction`.
pub fn lower_cursor_raw_function(raw_fn: &mut RawRustFunction) -> Result<(), RustFrontendError> {
    if raw_fn.cursor_split.is_null() {
        return Err(RustFrontendError::Composition(
            "function has no cursor_split descriptor to lower".into(),
        ));
    }
    let spec: CursorSplitSpec = serde_json::from_value(raw_fn.cursor_split.clone())?;
    let lowered = lower_cursor_split(&spec, &raw_fn.parameters, &raw_fn.source)?;
    raw_fn.parameters = lowered.parameters;
    raw_fn.result_type = lowered.result_type;
    raw_fn.body = lowered.body;
    raw_fn.mutable_parameters = lowered.mutable_parameters;
    raw_fn.dependencies.clear();
    raw_fn.extraction_status = "extracted".to_string();
    raw_fn.unsupported_reason = None;
    Ok(())
}
