//! Generic Clang AST intraprocedural CFG pointer-bounds and termination auditor
//! for byte-slice `switch`/`goto` finite-state machines (e.g. Ragel parsers
//! taking `(char* p, char* pe, ...)`).
//!
//! Soundness properties checked directly from the Clang AST JSON of a function body:
//! 1. **Pointer-bounds dominance**: Every `*cursor` (or `cursor[i]`) dereference
//!    is dominated along ALL reachable CFG paths by an active `cursor < end` /
//!    `cursor != end` bounds guard (resetting to unguarded on every mutation of
//!    `cursor`). Any unguarded dereference or non-unit stride (`p += k` with
//!    `k != 1`) fails closed (`bounds_verified = false`).
//! 2. **Well-founded termination (`pe - p` ranking measure)**: Within every
//!    reachable non-trivial SCC / directed cycle of the CFG:
//!    - Zero non-monotonic cursor writes (`p -= k`, `--p`, arbitrary `p = ...`)
//!      may occur, AND
//!    - Removing strictly-advancing unit cursor edges (`p += 1`, `++p`, `p++`,
//!      `p = p + 1`) MUST leave the SCC strictly acyclic (zero non-advancing
//!      `goto` cycles).
//!
//! Repository-agnostic: contains no project-specific paths, class names, or
//! hardcoded parser heuristics.

use contracts_schema::canonical_json_sha256;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

use crate::CppFrontendError;

/// Compiler-extracted CFG pointer-bounds and termination audit summary for a
/// byte-slice `switch`/`goto` finite-state machine function.
#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct CppFsmSummary {
    /// Cursor pointer parameter name (e.g. `"p"`).
    pub cursor_param: String,
    /// End-of-slice pointer parameter name (e.g. `"pe"`).
    pub end_param: String,
    /// Reachable CFG node count built from the function body.
    pub cfg_node_count: usize,
    /// Number of `LabelStmt` nodes in the function body.
    pub label_count: usize,
    /// Number of `GotoStmt` nodes in the function body.
    pub goto_count: usize,
    /// Number of `SwitchStmt` nodes in the function body.
    pub switch_count: usize,
    /// Number of `*cursor` dereferences proven dominated by `cursor < end` / `cursor != end`.
    pub guarded_deref_count: usize,
    /// Number of `*cursor` dereferences NOT dominated by a bounds guard (must be 0).
    pub unguarded_deref_count: usize,
    /// Number of strictly-advancing unit cursor steps (`p += 1`, `++p`, `p++`, `p = p + 1`).
    pub monotonic_advance_count: usize,
    /// Number of cursor advances with non-unit stride (e.g. `p += 0`, `p += 2`; must be 0).
    pub unsafe_stride_count: usize,
    /// Number of directed cycles in the CFG that do not strictly advance `cursor` (must be 0).
    pub non_advancing_cycle_count: usize,
    /// Number of non-monotonic cursor mutations occurring inside any CFG cycle (must be 0).
    pub non_monotonic_cycle_write_count: usize,
    /// Number of `GotoStmt` nodes whose target label could not be resolved (must be 0).
    pub unresolved_goto_count: usize,
    /// True iff all `*cursor` dereferences are dominated by a bounds guard with safe strides.
    pub bounds_verified: bool,
    /// True iff every CFG cycle strictly advances `cursor` monotonically (`pe - p` decreases).
    pub termination_verified: bool,
    /// Canonical SHA-256 digest of the extracted CFG topology and audit counters.
    pub fsm_cfg_sha256: String,
}

#[derive(Clone, Debug)]
struct BytePtrParam {
    id: Option<String>,
    name: String,
}

fn is_byte_pointer_type(raw: &str) -> bool {
    let t = raw.trim();
    if !t.ends_with('*') {
        return false;
    }
    let base = t
        .trim_end_matches('*')
        .trim()
        .trim_start_matches("const ")
        .trim_end_matches(" const")
        .trim();
    matches!(
        base,
        "char"
            | "unsigned char"
            | "signed char"
            | "uint8_t"
            | "int8_t"
            | "std::uint8_t"
            | "std::int8_t"
            | "std::byte"
            | "byte"
    )
}

fn collect_byte_ptr_params(fn_node: &Value) -> Vec<BytePtrParam> {
    let mut out = Vec::new();
    let Some(inner) = fn_node.get("inner").and_then(Value::as_array) else {
        return out;
    };
    for child in inner {
        if child["kind"].as_str() == Some("ParmVarDecl") {
            let name = child["name"].as_str().unwrap_or_default();
            let ty = child["type"]["desugaredQualType"]
                .as_str()
                .or_else(|| child["type"]["qualType"].as_str())
                .unwrap_or_default();
            if !name.is_empty() && is_byte_pointer_type(ty) {
                out.push(BytePtrParam {
                    id: child["id"].as_str().map(str::to_string),
                    name: name.to_string(),
                });
            }
        }
    }
    out
}

fn unwrap_parens_and_casts(mut node: &Value) -> &Value {
    while matches!(
        node["kind"].as_str().unwrap_or_default(),
        "ImplicitCastExpr"
            | "ParenExpr"
            | "ExprWithCleanups"
            | "MaterializeTemporaryExpr"
            | "ConstantExpr"
    ) {
        if let Some(next) = node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
        {
            node = next;
        } else {
            break;
        }
    }
    node
}

fn param_matches(node: &Value, param: &BytePtrParam) -> bool {
    let u = unwrap_parens_and_casts(node);
    if u["kind"].as_str() != Some("DeclRefExpr") {
        return false;
    }
    let Some(rd) = u.get("referencedDecl") else {
        return false;
    };
    if let (Some(want_id), Some(got_id)) = (&param.id, rd["id"].as_str()) {
        return want_id == got_id;
    }
    rd["name"].as_str() == Some(param.name.as_str())
}

fn extract_const_int(node: &Value) -> Option<i64> {
    let u = unwrap_parens_and_casts(node);
    match u["kind"].as_str().unwrap_or_default() {
        "IntegerLiteral" => u["value"].as_str()?.parse::<i64>().ok(),
        "UnaryOperator" => {
            let op = u["opcode"].as_str().unwrap_or_default();
            let sub = u
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())?;
            let v = extract_const_int(sub)?;
            match op {
                "+" => Some(v),
                "-" => v.checked_neg(),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Direction of a slice-bounds comparison between `cursor` and `end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BoundsCond {
    /// Condition is true iff `cursor < end` / `cursor != end` (safe to dereference in `then`).
    InBoundsWhenTrue,
    /// Condition is true iff `cursor == end` / `cursor >= end` (safe to dereference in `else`).
    AtEndWhenTrue,
}

fn classify_bounds_cond(
    cond: &Value,
    cursor: &BytePtrParam,
    end: &BytePtrParam,
) -> Option<BoundsCond> {
    let u = unwrap_parens_and_casts(cond);
    match u["kind"].as_str().unwrap_or_default() {
        "UnaryOperator" if u["opcode"].as_str() == Some("!") => {
            let sub = u
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())?;
            classify_bounds_cond(sub, cursor, end).map(|c| match c {
                BoundsCond::InBoundsWhenTrue => BoundsCond::AtEndWhenTrue,
                BoundsCond::AtEndWhenTrue => BoundsCond::InBoundsWhenTrue,
            })
        }
        "BinaryOperator" => {
            let op = u["opcode"].as_str().unwrap_or_default();
            let inner = u.get("inner").and_then(Value::as_array)?;
            if inner.len() != 2 {
                return None;
            }
            let (lhs, rhs) = (&inner[0], &inner[1]);
            if op == "&&" {
                // If either conjunct establishes `cursor < end`, then the whole `&&` being true
                // implies `cursor < end` (sound on the `then` branch).
                if matches!(
                    classify_bounds_cond(lhs, cursor, end),
                    Some(BoundsCond::InBoundsWhenTrue)
                ) || matches!(
                    classify_bounds_cond(rhs, cursor, end),
                    Some(BoundsCond::InBoundsWhenTrue)
                ) {
                    return Some(BoundsCond::InBoundsWhenTrue);
                }
                return None;
            }
            if op == "||" {
                // If either disjunct tests `cursor == end`, then the whole `||` being FALSE
                // implies `cursor != end` (sound on the `else` branch).
                if matches!(
                    classify_bounds_cond(lhs, cursor, end),
                    Some(BoundsCond::AtEndWhenTrue)
                ) || matches!(
                    classify_bounds_cond(rhs, cursor, end),
                    Some(BoundsCond::AtEndWhenTrue)
                ) {
                    return Some(BoundsCond::AtEndWhenTrue);
                }
                return None;
            }
            let cursor_on_left = param_matches(lhs, cursor) && param_matches(rhs, end);
            let cursor_on_right = param_matches(lhs, end) && param_matches(rhs, cursor);
            if cursor_on_left {
                match op {
                    "==" | ">=" => Some(BoundsCond::AtEndWhenTrue),
                    "!=" | "<" => Some(BoundsCond::InBoundsWhenTrue),
                    _ => None,
                }
            } else if cursor_on_right {
                match op {
                    "==" | "<=" => Some(BoundsCond::AtEndWhenTrue),
                    "!=" | ">" => Some(BoundsCond::InBoundsWhenTrue),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CursorWriteKind {
    /// Strictly advancing by exactly 1 byte (`p += 1`, `++p`, `p++`, `p = p + 1`).
    UnitAdvance,
    /// Advancing by a stride != 1 (e.g. `p += 0`, `p += 2`, dynamic `p += n`).
    UnsafeStride,
    /// Decrementing or arbitrary reassignment (`p -= k`, `--p`, `p--`, `p = nullptr`, `p = pe`, `p = q`).
    NonMonotonic,
}

fn classify_cursor_write(node: &Value, cursor: &BytePtrParam) -> Option<CursorWriteKind> {
    match node["kind"].as_str().unwrap_or_default() {
        "UnaryOperator" => {
            let op = node["opcode"].as_str().unwrap_or_default();
            let arg = node
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())?;
            if !param_matches(arg, cursor) {
                return None;
            }
            match op {
                "++" => Some(CursorWriteKind::UnitAdvance),
                "--" => Some(CursorWriteKind::NonMonotonic),
                _ => None,
            }
        }
        "CompoundAssignOperator" => {
            let op = node["opcode"].as_str().unwrap_or_default();
            let inner = node.get("inner").and_then(Value::as_array)?;
            if inner.len() != 2 || !param_matches(&inner[0], cursor) {
                return None;
            }
            match op {
                "+=" => match extract_const_int(&inner[1]) {
                    Some(1) => Some(CursorWriteKind::UnitAdvance),
                    Some(n) if n < 0 => Some(CursorWriteKind::NonMonotonic),
                    _ => Some(CursorWriteKind::UnsafeStride),
                },
                "-=" => match extract_const_int(&inner[1]) {
                    Some(-1) => Some(CursorWriteKind::UnitAdvance),
                    _ => Some(CursorWriteKind::NonMonotonic),
                },
                _ => Some(CursorWriteKind::NonMonotonic),
            }
        }
        "BinaryOperator" if node["opcode"].as_str() == Some("=") => {
            let inner = node.get("inner").and_then(Value::as_array)?;
            if inner.len() != 2 || !param_matches(&inner[0], cursor) {
                return None;
            }
            let rhs = unwrap_parens_and_casts(&inner[1]);
            if rhs["kind"].as_str() == Some("BinaryOperator")
                && rhs["opcode"].as_str() == Some("+")
            {
                if let Some(r_inner) = rhs.get("inner").and_then(Value::as_array) {
                    if r_inner.len() == 2 {
                        let step = if param_matches(&r_inner[0], cursor) {
                            extract_const_int(&r_inner[1])
                        } else if param_matches(&r_inner[1], cursor) {
                            extract_const_int(&r_inner[0])
                        } else {
                            None
                        };
                        return match step {
                            Some(1) => Some(CursorWriteKind::UnitAdvance),
                            Some(n) if n < 0 => Some(CursorWriteKind::NonMonotonic),
                            _ => Some(CursorWriteKind::UnsafeStride),
                        };
                    }
                }
            }
            Some(CursorWriteKind::NonMonotonic)
        }
        _ => None,
    }
}

/// Quick structural probe to find the `(cursor, end)` byte-pointer parameter pair
/// of a `goto`-based byte-slice parser.
struct ParamUsageProbe<'a> {
    params: &'a [BytePtrParam],
    has_goto: bool,
    deref_counts: Vec<usize>,
    advance_counts: Vec<usize>,
    pair_cmp_counts: BTreeMap<(usize, usize), usize>,
}

impl<'a> ParamUsageProbe<'a> {
    fn walk(&mut self, node: &Value) {
        let kind = node["kind"].as_str().unwrap_or_default();
        if matches!(
            kind,
            "LambdaExpr" | "CXXRecordDecl" | "FunctionDecl" | "CXXMethodDecl"
        ) {
            return;
        }
        match kind {
            "GotoStmt" => self.has_goto = true,
            "UnaryOperator" => {
                let op = node["opcode"].as_str().unwrap_or_default();
                if let Some(arg) = node
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                {
                    if op == "*" {
                        for (idx, p) in self.params.iter().enumerate() {
                            if param_matches(arg, p) {
                                self.deref_counts[idx] += 1;
                            }
                        }
                    } else if matches!(op, "++" | "--") {
                        for (idx, p) in self.params.iter().enumerate() {
                            if param_matches(arg, p) {
                                self.advance_counts[idx] += 1;
                            }
                        }
                    }
                }
            }
            "ArraySubscriptExpr" => {
                if let Some(base) = node
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                {
                    for (idx, p) in self.params.iter().enumerate() {
                        if param_matches(base, p) {
                            self.deref_counts[idx] += 1;
                        }
                    }
                }
            }
            "CompoundAssignOperator" => {
                if let Some(lhs) = node
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                {
                    for (idx, p) in self.params.iter().enumerate() {
                        if param_matches(lhs, p) {
                            self.advance_counts[idx] += 1;
                        }
                    }
                }
            }
            "BinaryOperator" => {
                let op = node["opcode"].as_str().unwrap_or_default();
                if let Some(inner) = node.get("inner").and_then(Value::as_array) {
                    if inner.len() == 2 {
                        if op == "=" {
                            for (idx, p) in self.params.iter().enumerate() {
                                if param_matches(&inner[0], p) {
                                    self.advance_counts[idx] += 1;
                                }
                            }
                        } else if matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
                            for i in 0..self.params.len() {
                                for j in 0..self.params.len() {
                                    if i != j
                                        && param_matches(&inner[0], &self.params[i])
                                        && param_matches(&inner[1], &self.params[j])
                                    {
                                        *self.pair_cmp_counts.entry((i, j)).or_default() += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        if let Some(inner) = node.get("inner").and_then(Value::as_array) {
            for c in inner {
                self.walk(c);
            }
        }
    }
}

fn detect_slice_pair(params: &[BytePtrParam], body: &Value) -> Option<(usize, usize)> {
    if params.len() < 2 {
        return None;
    }
    let mut probe = ParamUsageProbe {
        params,
        has_goto: false,
        deref_counts: vec![0; params.len()],
        advance_counts: vec![0; params.len()],
        pair_cmp_counts: BTreeMap::new(),
    };
    probe.walk(body);
    if !probe.has_goto {
        return None;
    }
    // 1. Prefer a pair `(cursor, end)` where `cursor` is explicitly compared against `end`
    //    AND `cursor` is dereferenced or advanced.
    let mut best: Option<(usize, usize, usize)> = None;
    for (&(i, j), &cmp_cnt) in &probe.pair_cmp_counts {
        // Determine which of (i, j) is the cursor (higher deref + advance activity).
        let score_i = probe.deref_counts[i] * 2 + probe.advance_counts[i];
        let score_j = probe.deref_counts[j] * 2 + probe.advance_counts[j];
        let (c, e, act) = if score_i >= score_j {
            (i, j, score_i)
        } else {
            (j, i, score_j)
        };
        if act > 0 {
            let total = cmp_cnt * 10 + act;
            if best.is_none_or(|(_, _, b)| total > b) {
                best = Some((c, e, total));
            }
        }
    }
    if let Some((c, e, _)) = best {
        return Some((c, e));
    }
    // 2. Fallback for mutated FSMs where ALL `p == pe` guards were deleted:
    //    if a byte-pointer param is both dereferenced AND advanced inside a goto FSM,
    //    pair it with the next byte-pointer param so unguarded derefs STILL fail closed!
    for i in 0..params.len() {
        if probe.deref_counts[i] > 0 && probe.advance_counts[i] > 0 {
            let end_idx = (0..params.len()).find(|&j| j != i)?;
            return Some((i, end_idx));
        }
    }
    None
}

/// Edge transfer effect on `in_bounds` and cursor advancement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EdgeBoundsEffect {
    Preserve,
    SetInBounds,
    ClearInBounds,
}

#[derive(Clone, Copy, Debug)]
struct CfgEdge {
    to: usize,
    bounds: EdgeBoundsEffect,
    advances_cursor: bool,
}

#[derive(Clone, Copy, Debug, Default)]
struct ExprAudit {
    guarded_derefs: usize,
    unguarded_derefs: usize,
    unit_advances: usize,
    unsafe_strides: usize,
    non_monotonic_writes: usize,
    mutates_cursor: bool,
}

/// Inspect an expression with incoming `in_bounds` state, handling short-circuit
/// `&&`, `||`, and `?:` guards as well as `*cursor`, `cursor[i]`, and cursor writes.
fn audit_expr_with_bounds(
    node: &Value,
    cursor: &BytePtrParam,
    end: &BytePtrParam,
    in_bounds: bool,
    out: &mut ExprAudit,
) -> bool {
    let kind = node["kind"].as_str().unwrap_or_default();
    if matches!(
        kind,
        "LambdaExpr" | "CXXRecordDecl" | "FunctionDecl" | "CXXMethodDecl"
    ) {
        return in_bounds;
    }

    // Check cursor mutation first.
    if let Some(w) = classify_cursor_write(node, cursor) {
        out.mutates_cursor = true;
        match w {
            CursorWriteKind::UnitAdvance => out.unit_advances += 1,
            CursorWriteKind::UnsafeStride => out.unsafe_strides += 1,
            CursorWriteKind::NonMonotonic => out.non_monotonic_writes += 1,
        }
        // Still inspect subexpressions (e.g. RHS of `p = ...`) with pre-write `in_bounds`,
        // then return `false` (post-write cursor must be re-guarded!).
        if let Some(inner) = node.get("inner").and_then(Value::as_array) {
            for c in inner.iter().skip(1) {
                audit_expr_with_bounds(c, cursor, end, in_bounds, out);
            }
        }
        return false;
    }

    match kind {
        "UnaryOperator" if node["opcode"].as_str() == Some("*") => {
            if let Some(arg) = node
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
            {
                if param_matches(arg, cursor) {
                    if in_bounds {
                        out.guarded_derefs += 1;
                    } else {
                        out.unguarded_derefs += 1;
                    }
                    return in_bounds;
                }
                // Check deref of `cursor + k` (e.g. `*(p + 1)`): unsafe unless k == 0 and in_bounds.
                let u = unwrap_parens_and_casts(arg);
                if u["kind"].as_str() == Some("BinaryOperator")
                    && matches!(u["opcode"].as_str(), Some("+" | "-"))
                {
                    if let Some(sub) = u.get("inner").and_then(Value::as_array) {
                        if sub.len() == 2
                            && (param_matches(&sub[0], cursor) || param_matches(&sub[1], cursor))
                        {
                            let offset = if param_matches(&sub[0], cursor) {
                                extract_const_int(&sub[1])
                            } else {
                                extract_const_int(&sub[0])
                            };
                            if offset == Some(0) && in_bounds {
                                out.guarded_derefs += 1;
                            } else {
                                out.unguarded_derefs += 1;
                            }
                            return in_bounds;
                        }
                    }
                }
            }
        }
        "ArraySubscriptExpr" => {
            if let Some(inner) = node.get("inner").and_then(Value::as_array) {
                if inner.len() == 2 && param_matches(&inner[0], cursor) {
                    if extract_const_int(&inner[1]) == Some(0) && in_bounds {
                        out.guarded_derefs += 1;
                    } else {
                        out.unguarded_derefs += 1;
                    }
                    return in_bounds;
                }
            }
        }
        "BinaryOperator" => {
            let op = node["opcode"].as_str().unwrap_or_default();
            if let Some(inner) = node.get("inner").and_then(Value::as_array) {
                if inner.len() == 2 {
                    if op == "&&" {
                        let after_lhs =
                            audit_expr_with_bounds(&inner[0], cursor, end, in_bounds, out);
                        let rhs_bounds = if matches!(
                            classify_bounds_cond(&inner[0], cursor, end),
                            Some(BoundsCond::InBoundsWhenTrue)
                        ) {
                            true
                        } else {
                            after_lhs
                        };
                        let after_rhs =
                            audit_expr_with_bounds(&inner[1], cursor, end, rhs_bounds, out);
                        return after_lhs && after_rhs;
                    }
                    if op == "||" {
                        let after_lhs =
                            audit_expr_with_bounds(&inner[0], cursor, end, in_bounds, out);
                        let rhs_bounds = if matches!(
                            classify_bounds_cond(&inner[0], cursor, end),
                            Some(BoundsCond::AtEndWhenTrue)
                        ) {
                            true
                        } else {
                            after_lhs
                        };
                        let after_rhs =
                            audit_expr_with_bounds(&inner[1], cursor, end, rhs_bounds, out);
                        return after_lhs && after_rhs;
                    }
                }
            }
        }
        "ConditionalOperator" => {
            if let Some(inner) = node.get("inner").and_then(Value::as_array) {
                if inner.len() == 3 {
                    let after_cond =
                        audit_expr_with_bounds(&inner[0], cursor, end, in_bounds, out);
                    let (t_in, f_in) = match classify_bounds_cond(&inner[0], cursor, end) {
                        Some(BoundsCond::InBoundsWhenTrue) => (true, false),
                        Some(BoundsCond::AtEndWhenTrue) => (false, true),
                        None => (after_cond, after_cond),
                    };
                    let after_t = audit_expr_with_bounds(&inner[1], cursor, end, t_in, out);
                    let after_f = audit_expr_with_bounds(&inner[2], cursor, end, f_in, out);
                    return after_t && after_f;
                }
            }
        }
        _ => {}
    }

    let mut cur_bounds = in_bounds;
    if let Some(inner) = node.get("inner").and_then(Value::as_array) {
        for c in inner {
            cur_bounds = audit_expr_with_bounds(c, cursor, end, cur_bounds, out);
        }
    }
    cur_bounds
}

struct CfgNode<'a> {
    /// Expression AST evaluated at this node (if any).
    expr: Option<&'a Value>,
    /// True if this node is a `LabelStmt` target.
    is_label: bool,
    /// True if this node performs a non-monotonic cursor write.
    has_non_monotonic_write: bool,
    /// Outgoing directed CFG edges.
    edges: Vec<CfgEdge>,
}

struct CfgBuilder<'a> {
    cursor: &'a BytePtrParam,
    end: &'a BytePtrParam,
    nodes: Vec<CfgNode<'a>>,
    label_nodes: BTreeMap<String, usize>,
    pending_gotos: Vec<(usize, String)>,
    label_count: usize,
    goto_count: usize,
    switch_count: usize,
    unresolved_goto_count: usize,
}

impl<'a> CfgBuilder<'a> {
    fn new(cursor: &'a BytePtrParam, end: &'a BytePtrParam) -> Self {
        let mut b = Self {
            cursor,
            end,
            nodes: Vec::new(),
            label_nodes: BTreeMap::new(),
            pending_gotos: Vec::new(),
            label_count: 0,
            goto_count: 0,
            switch_count: 0,
            unresolved_goto_count: 0,
        };
        // Node 0 = entry, Node 1 = exit
        b.new_node(None, false);
        b.new_node(None, false);
        b
    }

    fn new_node(&mut self, expr: Option<&'a Value>, is_label: bool) -> usize {
        let id = self.nodes.len();
        self.nodes.push(CfgNode {
            expr,
            is_label,
            has_non_monotonic_write: false,
            edges: Vec::new(),
        });
        id
    }

    fn add_edge(
        &mut self,
        from: usize,
        to: usize,
        bounds: EdgeBoundsEffect,
        advances_cursor: bool,
    ) {
        self.nodes[from].edges.push(CfgEdge {
            to,
            bounds,
            advances_cursor,
        });
    }

    fn expr_effect(&self, expr: &Value) -> (EdgeBoundsEffect, bool, bool) {
        let mut audit = ExprAudit::default();
        audit_expr_with_bounds(expr, self.cursor, self.end, false, &mut audit);
        let bounds = if audit.mutates_cursor {
            EdgeBoundsEffect::ClearInBounds
        } else {
            EdgeBoundsEffect::Preserve
        };
        let advances =
            audit.unit_advances > 0 && audit.unsafe_strides == 0 && audit.non_monotonic_writes == 0;
        let non_mono = audit.non_monotonic_writes > 0;
        (bounds, advances, non_mono)
    }

    /// Build CFG for `stmt`, returning `(entry_node, falls_through_to_next)`.
    fn build_stmt(
        &mut self,
        stmt: &'a Value,
        next_target: usize,
        break_target: Option<usize>,
        continue_target: Option<usize>,
    ) -> usize {
        let kind = stmt["kind"].as_str().unwrap_or_default();
        match kind {
            "NullStmt" => next_target,
            "CompoundStmt" => {
                let Some(inner) = stmt.get("inner").and_then(Value::as_array) else {
                    return next_target;
                };
                if inner.is_empty() {
                    return next_target;
                }
                let mut cont = next_target;
                for child in inner.iter().rev() {
                    cont = self.build_stmt(child, cont, break_target, continue_target);
                }
                cont
            }
            "LabelStmt" => {
                self.label_count += 1;
                let lbl_node = self.new_node(None, true);
                if let Some(decl_id) = stmt["declId"].as_str() {
                    self.label_nodes.insert(decl_id.to_string(), lbl_node);
                } else if let Some(name) = stmt["name"].as_str() {
                    self.label_nodes.insert(format!("name:{name}"), lbl_node);
                }
                let sub_entry = stmt
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .map(|sub| self.build_stmt(sub, next_target, break_target, continue_target))
                    .unwrap_or(next_target);
                self.add_edge(lbl_node, sub_entry, EdgeBoundsEffect::Preserve, false);
                lbl_node
            }
            "GotoStmt" => {
                self.goto_count += 1;
                let goto_node = self.new_node(None, false);
                if let Some(target_id) = stmt["targetLabelDeclId"].as_str() {
                    self.pending_gotos.push((goto_node, target_id.to_string()));
                } else if let Some(name) = stmt["targetLabel"].as_str() {
                    self.pending_gotos
                        .push((goto_node, format!("name:{name}")));
                } else {
                    self.unresolved_goto_count += 1;
                }
                goto_node
            }
            "ReturnStmt" => {
                let expr = stmt
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.first());
                let ret_node = self.new_node(expr, false);
                if let Some(e) = expr {
                    let (b, adv, non_mono) = self.expr_effect(e);
                    self.nodes[ret_node].has_non_monotonic_write = non_mono;
                    self.add_edge(ret_node, 1, b, adv);
                } else {
                    self.add_edge(ret_node, 1, EdgeBoundsEffect::Preserve, false);
                }
                ret_node
            }
            "BreakStmt" => {
                let n = self.new_node(None, false);
                if let Some(bt) = break_target {
                    self.add_edge(n, bt, EdgeBoundsEffect::Preserve, false);
                } else {
                    self.add_edge(n, next_target, EdgeBoundsEffect::Preserve, false);
                }
                n
            }
            "ContinueStmt" => {
                let n = self.new_node(None, false);
                if let Some(ct) = continue_target {
                    self.add_edge(n, ct, EdgeBoundsEffect::Preserve, false);
                } else {
                    self.add_edge(n, next_target, EdgeBoundsEffect::Preserve, false);
                }
                n
            }
            "IfStmt" => {
                let Some(inner) = stmt.get("inner").and_then(Value::as_array) else {
                    return next_target;
                };
                // Clang AST JSON IfStmt children: optional init/condVar, cond, then, optional else.
                // Determine cond/then/else robustly by `hasInit` / `hasVar` / `hasElse` flags.
                let has_else = stmt["hasElse"] == true;
                let has_init = stmt["hasInit"] == true;
                let has_var = stmt["hasVar"] == true;
                let cond_idx = usize::from(has_init) + usize::from(has_var);
                let Some(cond_expr) = inner.get(cond_idx) else {
                    return next_target;
                };
                let then_stmt = inner.get(cond_idx + 1);
                let else_stmt = if has_else {
                    inner.get(cond_idx + 2)
                } else {
                    None
                };

                let cond_node = self.new_node(Some(cond_expr), false);
                let (cond_mut_bounds, cond_adv, cond_non_mono) = self.expr_effect(cond_expr);
                self.nodes[cond_node].has_non_monotonic_write = cond_non_mono;
                let cond_cls = classify_bounds_cond(cond_expr, self.cursor, self.end);

                let (then_effect, else_effect) = if cond_mut_bounds == EdgeBoundsEffect::ClearInBounds
                {
                    (
                        EdgeBoundsEffect::ClearInBounds,
                        EdgeBoundsEffect::ClearInBounds,
                    )
                } else {
                    match cond_cls {
                        Some(BoundsCond::InBoundsWhenTrue) => (
                            EdgeBoundsEffect::SetInBounds,
                            EdgeBoundsEffect::ClearInBounds,
                        ),
                        Some(BoundsCond::AtEndWhenTrue) => (
                            EdgeBoundsEffect::ClearInBounds,
                            EdgeBoundsEffect::SetInBounds,
                        ),
                        None => (EdgeBoundsEffect::Preserve, EdgeBoundsEffect::Preserve),
                    }
                };

                let then_entry = then_stmt
                    .map(|s| self.build_stmt(s, next_target, break_target, continue_target))
                    .unwrap_or(next_target);
                let else_entry = else_stmt
                    .map(|s| self.build_stmt(s, next_target, break_target, continue_target))
                    .unwrap_or(next_target);

                self.add_edge(cond_node, then_entry, then_effect, cond_adv);
                self.add_edge(cond_node, else_entry, else_effect, cond_adv);
                cond_node
            }
            "SwitchStmt" => {
                self.switch_count += 1;
                let Some(inner) = stmt.get("inner").and_then(Value::as_array) else {
                    return next_target;
                };
                let has_init = stmt["hasInit"] == true;
                let has_var = stmt["hasVar"] == true;
                let cond_idx = usize::from(has_init) + usize::from(has_var);
                let Some(cond_expr) = inner.get(cond_idx) else {
                    return next_target;
                };
                let sw_node = self.new_node(Some(cond_expr), false);
                let (sw_bounds, sw_adv, sw_non_mono) = self.expr_effect(cond_expr);
                self.nodes[sw_node].has_non_monotonic_write = sw_non_mono;

                if let Some(body) = inner.get(cond_idx + 1) {
                    let mut case_entries = Vec::new();
                    let mut has_default = false;
                    self.build_switch_body(
                        body,
                        next_target,
                        continue_target,
                        &mut case_entries,
                        &mut has_default,
                    );
                    for ce in case_entries {
                        self.add_edge(sw_node, ce, sw_bounds, sw_adv);
                    }
                    if !has_default {
                        self.add_edge(sw_node, next_target, sw_bounds, sw_adv);
                    }
                } else {
                    self.add_edge(sw_node, next_target, sw_bounds, sw_adv);
                }
                sw_node
            }
            "WhileStmt" => {
                let Some(inner) = stmt.get("inner").and_then(Value::as_array) else {
                    return next_target;
                };
                let has_var = stmt["hasVar"] == true;
                let cond_idx = usize::from(has_var);
                let Some(cond_expr) = inner.get(cond_idx) else {
                    return next_target;
                };
                let cond_node = self.new_node(Some(cond_expr), false);
                let (cond_mut_bounds, cond_adv, cond_non_mono) = self.expr_effect(cond_expr);
                self.nodes[cond_node].has_non_monotonic_write = cond_non_mono;
                let (then_eff, else_eff) = if cond_mut_bounds == EdgeBoundsEffect::ClearInBounds {
                    (
                        EdgeBoundsEffect::ClearInBounds,
                        EdgeBoundsEffect::ClearInBounds,
                    )
                } else {
                    match classify_bounds_cond(cond_expr, self.cursor, self.end) {
                        Some(BoundsCond::InBoundsWhenTrue) => (
                            EdgeBoundsEffect::SetInBounds,
                            EdgeBoundsEffect::ClearInBounds,
                        ),
                        Some(BoundsCond::AtEndWhenTrue) => (
                            EdgeBoundsEffect::ClearInBounds,
                            EdgeBoundsEffect::SetInBounds,
                        ),
                        None => (EdgeBoundsEffect::Preserve, EdgeBoundsEffect::Preserve),
                    }
                };
                let body_entry = inner
                    .get(cond_idx + 1)
                    .map(|b| self.build_stmt(b, cond_node, Some(next_target), Some(cond_node)))
                    .unwrap_or(cond_node);
                self.add_edge(cond_node, body_entry, then_eff, cond_adv);
                self.add_edge(cond_node, next_target, else_eff, cond_adv);
                cond_node
            }
            "DoStmt" => {
                let Some(inner) = stmt.get("inner").and_then(Value::as_array) else {
                    return next_target;
                };
                if inner.len() < 2 {
                    return next_target;
                }
                let cond_node = self.new_node(Some(&inner[1]), false);
                let (cond_mut_bounds, cond_adv, cond_non_mono) = self.expr_effect(&inner[1]);
                self.nodes[cond_node].has_non_monotonic_write = cond_non_mono;
                let body_entry =
                    self.build_stmt(&inner[0], cond_node, Some(next_target), Some(cond_node));
                let (then_eff, else_eff) = if cond_mut_bounds == EdgeBoundsEffect::ClearInBounds {
                    (
                        EdgeBoundsEffect::ClearInBounds,
                        EdgeBoundsEffect::ClearInBounds,
                    )
                } else {
                    match classify_bounds_cond(&inner[1], self.cursor, self.end) {
                        Some(BoundsCond::InBoundsWhenTrue) => (
                            EdgeBoundsEffect::SetInBounds,
                            EdgeBoundsEffect::ClearInBounds,
                        ),
                        Some(BoundsCond::AtEndWhenTrue) => (
                            EdgeBoundsEffect::ClearInBounds,
                            EdgeBoundsEffect::SetInBounds,
                        ),
                        None => (EdgeBoundsEffect::Preserve, EdgeBoundsEffect::Preserve),
                    }
                };
                self.add_edge(cond_node, body_entry, then_eff, cond_adv);
                self.add_edge(cond_node, next_target, else_eff, cond_adv);
                body_entry
            }
            "ForStmt" => {
                let Some(inner) = stmt.get("inner").and_then(Value::as_array) else {
                    return next_target;
                };
                // Clang ForStmt inner: [init, cond_var, cond, inc, body]
                let cond_expr = inner
                    .get(2)
                    .filter(|v| !v.as_object().is_none_or(|o| o.is_empty()));
                let inc_expr = inner
                    .get(3)
                    .filter(|v| !v.as_object().is_none_or(|o| o.is_empty()));
                let body_stmt = inner.get(4);

                let cond_node = self.new_node(cond_expr, false);
                let inc_node = if let Some(inc) = inc_expr {
                    let n = self.new_node(Some(inc), false);
                    let (b, adv, non_mono) = self.expr_effect(inc);
                    self.nodes[n].has_non_monotonic_write = non_mono;
                    self.add_edge(n, cond_node, b, adv);
                    n
                } else {
                    cond_node
                };
                let body_entry = body_stmt
                    .map(|b| self.build_stmt(b, inc_node, Some(next_target), Some(inc_node)))
                    .unwrap_or(inc_node);

                if let Some(ce) = cond_expr {
                    let (cb, cadv, cnm) = self.expr_effect(ce);
                    self.nodes[cond_node].has_non_monotonic_write = cnm;
                    let (te, ee) = if cb == EdgeBoundsEffect::ClearInBounds {
                        (
                            EdgeBoundsEffect::ClearInBounds,
                            EdgeBoundsEffect::ClearInBounds,
                        )
                    } else {
                        match classify_bounds_cond(ce, self.cursor, self.end) {
                            Some(BoundsCond::InBoundsWhenTrue) => (
                                EdgeBoundsEffect::SetInBounds,
                                EdgeBoundsEffect::ClearInBounds,
                            ),
                            Some(BoundsCond::AtEndWhenTrue) => (
                                EdgeBoundsEffect::ClearInBounds,
                                EdgeBoundsEffect::SetInBounds,
                            ),
                            None => (EdgeBoundsEffect::Preserve, EdgeBoundsEffect::Preserve),
                        }
                    };
                    self.add_edge(cond_node, body_entry, te, cadv);
                    self.add_edge(cond_node, next_target, ee, cadv);
                } else {
                    self.add_edge(cond_node, body_entry, EdgeBoundsEffect::Preserve, false);
                }

                if let Some(init) = inner
                    .first()
                    .filter(|v| !v.as_object().is_none_or(|o| o.is_empty()))
                {
                    self.build_stmt(init, cond_node, break_target, continue_target)
                } else {
                    cond_node
                }
            }
            "CXXTryStmt" => {
                // Model try block sequentially; catch handlers may be entered from try.
                let Some(inner) = stmt.get("inner").and_then(Value::as_array) else {
                    return next_target;
                };
                let Some(try_body) = inner.first() else {
                    return next_target;
                };
                let try_entry =
                    self.build_stmt(try_body, next_target, break_target, continue_target);
                let fork = self.new_node(None, false);
                self.add_edge(fork, try_entry, EdgeBoundsEffect::Preserve, false);
                for catch in inner.iter().skip(1) {
                    if let Some(cb) = catch
                        .get("inner")
                        .and_then(Value::as_array)
                        .and_then(|a| a.last())
                    {
                        let ce = self.build_stmt(cb, next_target, break_target, continue_target);
                        self.add_edge(fork, ce, EdgeBoundsEffect::ClearInBounds, false);
                    }
                }
                fork
            }
            _ => {
                // Expression statement / DeclStmt / etc.
                let n = self.new_node(Some(stmt), false);
                let (b, adv, non_mono) = self.expr_effect(stmt);
                self.nodes[n].has_non_monotonic_write = non_mono;
                self.add_edge(n, next_target, b, adv);
                n
            }
        }
    }

    fn build_switch_body(
        &mut self,
        body: &'a Value,
        after_switch: usize,
        continue_target: Option<usize>,
        case_entries: &mut Vec<usize>,
        has_default: &mut bool,
    ) {
        if body["kind"].as_str() == Some("CompoundStmt") {
            let Some(inner) = body.get("inner").and_then(Value::as_array) else {
                return;
            };
            let mut cont = after_switch;
            for stmt in inner.iter().rev() {
                cont = self.build_switch_item(
                    stmt,
                    cont,
                    after_switch,
                    continue_target,
                    case_entries,
                    has_default,
                );
            }
        } else {
            self.build_switch_item(
                body,
                after_switch,
                after_switch,
                continue_target,
                case_entries,
                has_default,
            );
        }
    }

    fn build_switch_item(
        &mut self,
        stmt: &'a Value,
        next_target: usize,
        after_switch: usize,
        continue_target: Option<usize>,
        case_entries: &mut Vec<usize>,
        has_default: &mut bool,
    ) -> usize {
        match stmt["kind"].as_str().unwrap_or_default() {
            "CaseStmt" => {
                let sub = stmt
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.last());
                let entry = sub
                    .map(|s| {
                        self.build_switch_item(
                            s,
                            next_target,
                            after_switch,
                            continue_target,
                            case_entries,
                            has_default,
                        )
                    })
                    .unwrap_or(next_target);
                case_entries.push(entry);
                entry
            }
            "DefaultStmt" => {
                *has_default = true;
                let sub = stmt
                    .get("inner")
                    .and_then(Value::as_array)
                    .and_then(|a| a.last());
                let entry = sub
                    .map(|s| {
                        self.build_switch_item(
                            s,
                            next_target,
                            after_switch,
                            continue_target,
                            case_entries,
                            has_default,
                        )
                    })
                    .unwrap_or(next_target);
                case_entries.push(entry);
                entry
            }
            _ => self.build_stmt(stmt, next_target, Some(after_switch), continue_target),
        }
    }

    fn resolve_gotos(&mut self) {
        let pending = std::mem::take(&mut self.pending_gotos);
        for (from, key) in pending {
            if let Some(&target) = self.label_nodes.get(&key) {
                self.add_edge(from, target, EdgeBoundsEffect::Preserve, false);
            } else {
                self.unresolved_goto_count += 1;
            }
        }
    }
}

/// Compute all CFG nodes reachable from `entry` (node 0).
fn compute_reachable(nodes: &[CfgNode<'_>], entry: usize) -> Vec<bool> {
    let mut visited = vec![false; nodes.len()];
    let mut stack = vec![entry];
    visited[entry] = true;
    while let Some(u) = stack.pop() {
        for e in &nodes[u].edges {
            if !visited[e.to] {
                visited[e.to] = true;
                stack.push(e.to);
            }
        }
    }
    visited
}

/// Compute Tarjan SCCs over a subset of CFG nodes, optionally skipping edges
/// where `skip_edge(&edge)` is true.
fn tarjan_sccs<F>(
    nodes: &[CfgNode<'_>],
    allowed: &[bool],
    skip_edge: F,
) -> Vec<Vec<usize>>
where
    F: Fn(&CfgEdge) -> bool,
{
    let n = nodes.len();
    let mut index = 0usize;
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut sccs = Vec::new();

    // Iterative Tarjan to avoid stack overflow on very large generated parsers.
    for start in 0..n {
        if !allowed[start] || indices[start].is_some() {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        indices[start] = Some(index);
        lowlink[start] = index;
        index += 1;
        stack.push(start);
        on_stack[start] = true;

        while let Some((v, ei)) = call_stack.last_mut() {
            let v_val = *v;
            let mut descended = false;
            while *ei < nodes[v_val].edges.len() {
                let edge = nodes[v_val].edges[*ei];
                *ei += 1;
                if !allowed[edge.to] || skip_edge(&edge) {
                    continue;
                }
                let w = edge.to;
                if indices[w].is_none() {
                    indices[w] = Some(index);
                    lowlink[w] = index;
                    index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                    descended = true;
                    break;
                } else if on_stack[w] {
                    lowlink[v_val] = lowlink[v_val].min(indices[w].unwrap());
                }
            }
            if !descended {
                let popped = call_stack.pop().unwrap().0;
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[popped]);
                }
                if lowlink[popped] == indices[popped].unwrap() {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == popped {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

fn is_non_trivial_scc<F>(nodes: &[CfgNode<'_>], comp: &[usize], skip_edge: &F) -> bool
where
    F: Fn(&CfgEdge) -> bool,
{
    if comp.len() > 1 {
        return true;
    }
    let u = comp[0];
    nodes[u]
        .edges
        .iter()
        .any(|e| !skip_edge(e) && e.to == u)
}

/// Analyze a C++ function AST node (`FunctionDecl` / `CXXMethodDecl`) if it is a
/// byte-slice `switch`/`goto` finite-state machine, returning `Ok(None)` for
/// non-FSM functions and `Ok(Some(CppFsmSummary))` for detected FSMs.
pub fn analyze_fsm_function(fn_node: &Value) -> Result<Option<CppFsmSummary>, CppFrontendError> {
    let params = collect_byte_ptr_params(fn_node);
    if params.len() < 2 {
        return Ok(None);
    }
    let body = fn_node
        .get("inner")
        .and_then(Value::as_array)
        .and_then(|arr| arr.iter().find(|c| c["kind"].as_str() == Some("CompoundStmt")));
    let Some(body) = body else {
        return Ok(None);
    };
    let Some((cursor_idx, end_idx)) = detect_slice_pair(&params, body) else {
        return Ok(None);
    };
    let cursor = &params[cursor_idx];
    let end = &params[end_idx];

    let mut builder = CfgBuilder::new(cursor, end);
    let body_entry = builder.build_stmt(body, 1, None, None);
    builder.add_edge(0, body_entry, EdgeBoundsEffect::ClearInBounds, false);
    builder.resolve_gotos();

    let n = builder.nodes.len();
    let reachable = compute_reachable(&builder.nodes, 0);
    let reachable_count = reachable.iter().filter(|&&r| r).count();

    // 1. Forward must-dataflow analysis (greatest fixpoint) for `in_bounds` (`cursor < end`).
    //    `in_bounds[0] = false`; for every other reachable node, initialize to `true`
    //    and intersect all incoming edge transfer outputs until convergence.
    let mut in_bounds = vec![true; n];
    in_bounds[0] = false;
    let mut preds: Vec<Vec<(usize, EdgeBoundsEffect)>> = vec![Vec::new(); n];
    for (u, node) in builder.nodes.iter().enumerate() {
        if !reachable[u] {
            continue;
        }
        for e in &node.edges {
            if reachable[e.to] {
                preds[e.to].push((u, e.bounds));
            }
        }
    }
    loop {
        let mut changed = false;
        for v in 1..n {
            if !reachable[v] {
                continue;
            }
            let new_val = if preds[v].is_empty() {
                false
            } else {
                preds[v].iter().all(|&(u, eff)| match eff {
                    EdgeBoundsEffect::Preserve => in_bounds[u],
                    EdgeBoundsEffect::SetInBounds => true,
                    EdgeBoundsEffect::ClearInBounds => false,
                })
            };
            if new_val != in_bounds[v] {
                in_bounds[v] = new_val;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // 2. Audit every reachable node's expression against its converged `in_bounds[u]`.
    let mut guarded_deref_count = 0usize;
    let mut unguarded_deref_count = 0usize;
    let mut monotonic_advance_count = 0usize;
    let mut unsafe_stride_count = 0usize;
    for (u, node) in builder.nodes.iter().enumerate() {
        if !reachable[u] {
            continue;
        }
        if let Some(expr) = node.expr {
            let mut ea = ExprAudit::default();
            audit_expr_with_bounds(expr, cursor, end, in_bounds[u], &mut ea);
            guarded_deref_count += ea.guarded_derefs;
            unguarded_deref_count += ea.unguarded_derefs;
            monotonic_advance_count += ea.unit_advances;
            unsafe_stride_count += ea.unsafe_strides;
        }
    }

    // 3. Cycle termination audit:
    //    (a) Find all non-trivial SCCs in the full reachable CFG -> fail if any node
    //        inside a cycle performs a non-monotonic cursor write.
    let all_sccs = tarjan_sccs(&builder.nodes, &reachable, |_| false);
    let mut in_any_cycle = vec![false; n];
    for comp in &all_sccs {
        if is_non_trivial_scc(&builder.nodes, comp, &|_| false) {
            for &u in comp {
                in_any_cycle[u] = true;
            }
        }
    }
    let non_monotonic_cycle_write_count = (0..n)
        .filter(|&u| in_any_cycle[u] && builder.nodes[u].has_non_monotonic_write)
        .count();

    //    (b) Remove strictly-advancing unit cursor edges and check if ANY cycle remains!
    //        If the 0-advance subgraph still has a non-trivial SCC, there exists a
    //        non-advancing `goto` cycle -> fails closed!
    let zero_adv_sccs = tarjan_sccs(&builder.nodes, &reachable, |e| e.advances_cursor);
    let non_advancing_cycle_count = zero_adv_sccs
        .iter()
        .filter(|comp| is_non_trivial_scc(&builder.nodes, comp, &|e| e.advances_cursor))
        .count();

    let bounds_verified = unguarded_deref_count == 0
        && unsafe_stride_count == 0
        && builder.unresolved_goto_count == 0;
    let termination_verified = non_advancing_cycle_count == 0
        && non_monotonic_cycle_write_count == 0
        && unsafe_stride_count == 0
        && builder.unresolved_goto_count == 0;

    let mut edge_digest_rows: Vec<(usize, usize, bool)> = Vec::new();
    for (u, node) in builder.nodes.iter().enumerate() {
        if !reachable[u] {
            continue;
        }
        for e in &node.edges {
            if reachable[e.to] {
                edge_digest_rows.push((u, e.to, e.advances_cursor));
            }
        }
    }
    let label_nodes_count = builder
        .nodes
        .iter()
        .enumerate()
        .filter(|&(u, node)| reachable[u] && node.is_label)
        .count();

    let digest_payload = serde_json::json!({
        "cursor_param": cursor.name,
        "end_param": end.name,
        "cfg_node_count": reachable_count,
        "label_count": builder.label_count,
        "reachable_label_count": label_nodes_count,
        "goto_count": builder.goto_count,
        "switch_count": builder.switch_count,
        "guarded_deref_count": guarded_deref_count,
        "unguarded_deref_count": unguarded_deref_count,
        "monotonic_advance_count": monotonic_advance_count,
        "unsafe_stride_count": unsafe_stride_count,
        "non_advancing_cycle_count": non_advancing_cycle_count,
        "non_monotonic_cycle_write_count": non_monotonic_cycle_write_count,
        "unresolved_goto_count": builder.unresolved_goto_count,
        "bounds_verified": bounds_verified,
        "termination_verified": termination_verified,
        "edges": edge_digest_rows,
    });
    let fsm_cfg_sha256 = canonical_json_sha256(&digest_payload)
        .map_err(|e| CppFrontendError::NativeReplay(format!("fsm cfg digest failed: {e}")))?;

    Ok(Some(CppFsmSummary {
        cursor_param: cursor.name.clone(),
        end_param: end.name.clone(),
        cfg_node_count: reachable_count,
        label_count: builder.label_count,
        goto_count: builder.goto_count,
        switch_count: builder.switch_count,
        guarded_deref_count,
        unguarded_deref_count,
        monotonic_advance_count,
        unsafe_stride_count,
        non_advancing_cycle_count,
        non_monotonic_cycle_write_count,
        unresolved_goto_count: builder.unresolved_goto_count,
        bounds_verified,
        termination_verified,
        fsm_cfg_sha256,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn decl_ref(id: &str, name: &str) -> Value {
        json!({
            "kind": "DeclRefExpr",
            "referencedDecl": { "id": id, "name": name }
        })
    }

    fn deref_param(id: &str, name: &str) -> Value {
        json!({
            "kind": "UnaryOperator",
            "opcode": "*",
            "inner": [{ "kind": "ImplicitCastExpr", "inner": [decl_ref(id, name)] }]
        })
    }

    fn cmp_p_eq_pe() -> Value {
        json!({
            "kind": "BinaryOperator",
            "opcode": "==",
            "inner": [
                { "kind": "ImplicitCastExpr", "inner": [decl_ref("p_id", "p")] },
                { "kind": "ImplicitCastExpr", "inner": [decl_ref("pe_id", "pe")] }
            ]
        })
    }

    fn advance_p(step: i64) -> Value {
        json!({
            "kind": "CompoundAssignOperator",
            "opcode": "+=",
            "inner": [
                decl_ref("p_id", "p"),
                { "kind": "IntegerLiteral", "value": step.to_string() }
            ]
        })
    }

    fn make_fsm_fn(body_stmts: Vec<Value>) -> Value {
        json!({
            "kind": "CXXMethodDecl",
            "name": "parse",
            "inner": [
                { "kind": "ParmVarDecl", "id": "p_id", "name": "p", "type": { "qualType": "char *" } },
                { "kind": "ParmVarDecl", "id": "pe_id", "name": "pe", "type": { "qualType": "char *" } },
                { "kind": "CompoundStmt", "inner": body_stmts }
            ]
        })
    }

    #[test]
    fn sound_ragel_style_fsm_passes_bounds_and_termination() {
        let fn_node = make_fsm_fn(vec![
            json!({
                "kind": "SwitchStmt",
                "inner": [
                    decl_ref("cs_id", "_fsm_cs"),
                    {
                        "kind": "CompoundStmt",
                        "inner": [
                            { "kind": "CaseStmt", "inner": [{ "kind": "ConstantExpr" }, { "kind": "GotoStmt", "targetLabelDeclId": "lbl_st1" }] },
                            { "kind": "CaseStmt", "inner": [{ "kind": "ConstantExpr" }, { "kind": "GotoStmt", "targetLabelDeclId": "lbl_st2" }] }
                        ]
                    }
                ]
            }),
            json!({
                "kind": "LabelStmt",
                "name": "st_case_1",
                "declId": "lbl_st1",
                "inner": [{
                    "kind": "IfStmt",
                    "inner": [
                        cmp_p_eq_pe(),
                        { "kind": "GotoStmt", "targetLabelDeclId": "lbl_out" }
                    ]
                }]
            }),
            json!({
                "kind": "IfStmt",
                "inner": [
                    { "kind": "BinaryOperator", "opcode": "==", "inner": [deref_param("p_id", "p"), { "kind": "IntegerLiteral", "value": "65" }] },
                    { "kind": "GotoStmt", "targetLabelDeclId": "lbl_adv2" }
                ]
            }),
            json!({ "kind": "GotoStmt", "targetLabelDeclId": "lbl_out" }),
            json!({
                "kind": "LabelStmt",
                "name": "_st2",
                "declId": "lbl_adv2",
                "inner": [advance_p(1)]
            }),
            json!({
                "kind": "LabelStmt",
                "name": "st_case_2",
                "declId": "lbl_st2",
                "inner": [{
                    "kind": "IfStmt",
                    "inner": [
                        cmp_p_eq_pe(),
                        { "kind": "GotoStmt", "targetLabelDeclId": "lbl_out" }
                    ]
                }]
            }),
            json!({
                "kind": "IfStmt",
                "inner": [
                    { "kind": "BinaryOperator", "opcode": "==", "inner": [deref_param("p_id", "p"), { "kind": "IntegerLiteral", "value": "66" }] },
                    { "kind": "GotoStmt", "targetLabelDeclId": "lbl_adv2" }
                ]
            }),
            json!({
                "kind": "LabelStmt",
                "name": "_out",
                "declId": "lbl_out",
                "inner": [{ "kind": "ReturnStmt", "inner": [decl_ref("p_id", "p")] }]
            }),
        ]);

        let fsm = analyze_fsm_function(&fn_node).unwrap().unwrap();
        assert_eq!(fsm.cursor_param, "p");
        assert_eq!(fsm.end_param, "pe");
        assert_eq!(fsm.guarded_deref_count, 2);
        assert_eq!(fsm.unguarded_deref_count, 0);
        assert_eq!(fsm.monotonic_advance_count, 1);
        assert_eq!(fsm.unsafe_stride_count, 0);
        assert_eq!(fsm.non_advancing_cycle_count, 0);
        assert_eq!(fsm.non_monotonic_cycle_write_count, 0);
        assert!(fsm.bounds_verified);
        assert!(fsm.termination_verified);
    }

    #[test]
    fn mutated_fsm_with_unguarded_deref_fails_closed() {
        // Missing `if (p == pe) goto _out;` before `*p`!
        let fn_node = make_fsm_fn(vec![
            json!({
                "kind": "LabelStmt",
                "name": "st_case_1",
                "declId": "lbl_st1",
                "inner": [{
                    "kind": "IfStmt",
                    "inner": [
                        { "kind": "BinaryOperator", "opcode": "==", "inner": [deref_param("p_id", "p"), { "kind": "IntegerLiteral", "value": "65" }] },
                        { "kind": "GotoStmt", "targetLabelDeclId": "lbl_adv" }
                    ]
                }]
            }),
            json!({ "kind": "GotoStmt", "targetLabelDeclId": "lbl_out" }),
            json!({
                "kind": "LabelStmt",
                "name": "_adv",
                "declId": "lbl_adv",
                "inner": [advance_p(1)]
            }),
            json!({ "kind": "GotoStmt", "targetLabelDeclId": "lbl_st1" }),
            json!({
                "kind": "LabelStmt",
                "name": "_out",
                "declId": "lbl_out",
                "inner": [{ "kind": "ReturnStmt", "inner": [decl_ref("p_id", "p")] }]
            }),
        ]);

        let fsm = analyze_fsm_function(&fn_node).unwrap().unwrap();
        assert_eq!(fsm.unguarded_deref_count, 1);
        assert!(!fsm.bounds_verified);
    }

    #[test]
    fn mutated_fsm_with_non_advancing_goto_cycle_fails_closed() {
        // `st_case_1` jumps back to `st_case_1` WITHOUT advancing `p`!
        let fn_node = make_fsm_fn(vec![
            json!({
                "kind": "LabelStmt",
                "name": "st_case_1",
                "declId": "lbl_st1",
                "inner": [{
                    "kind": "IfStmt",
                    "inner": [
                        cmp_p_eq_pe(),
                        { "kind": "GotoStmt", "targetLabelDeclId": "lbl_out" }
                    ]
                }]
            }),
            json!({
                "kind": "IfStmt",
                "inner": [
                    { "kind": "BinaryOperator", "opcode": "==", "inner": [deref_param("p_id", "p"), { "kind": "IntegerLiteral", "value": "65" }] },
                    { "kind": "GotoStmt", "targetLabelDeclId": "lbl_st1" }
                ]
            }),
            json!({
                "kind": "LabelStmt",
                "name": "_out",
                "declId": "lbl_out",
                "inner": [{ "kind": "ReturnStmt", "inner": [decl_ref("p_id", "p")] }]
            }),
        ]);

        let fsm = analyze_fsm_function(&fn_node).unwrap().unwrap();
        assert!(fsm.bounds_verified);
        assert!(fsm.non_advancing_cycle_count >= 1);
        assert!(!fsm.termination_verified);
    }

    #[test]
    fn mutated_fsm_with_unsafe_stride_or_backward_cursor_fails_closed() {
        // `p += 2` can skip past `pe`!
        let fn_node = make_fsm_fn(vec![
            json!({
                "kind": "LabelStmt",
                "name": "st_case_1",
                "declId": "lbl_st1",
                "inner": [{
                    "kind": "IfStmt",
                    "inner": [
                        cmp_p_eq_pe(),
                        { "kind": "GotoStmt", "targetLabelDeclId": "lbl_out" }
                    ]
                }]
            }),
            json!({
                "kind": "IfStmt",
                "inner": [
                    { "kind": "BinaryOperator", "opcode": "==", "inner": [deref_param("p_id", "p"), { "kind": "IntegerLiteral", "value": "65" }] },
                    { "kind": "GotoStmt", "targetLabelDeclId": "lbl_adv" }
                ]
            }),
            json!({ "kind": "GotoStmt", "targetLabelDeclId": "lbl_out" }),
            json!({
                "kind": "LabelStmt",
                "name": "_adv",
                "declId": "lbl_adv",
                "inner": [advance_p(2)]
            }),
            json!({ "kind": "GotoStmt", "targetLabelDeclId": "lbl_st1" }),
            json!({
                "kind": "LabelStmt",
                "name": "_out",
                "declId": "lbl_out",
                "inner": [{ "kind": "ReturnStmt", "inner": [decl_ref("p_id", "p")] }]
            }),
        ]);
        let fsm = analyze_fsm_function(&fn_node).unwrap().unwrap();
        assert_eq!(fsm.unsafe_stride_count, 1);
        assert!(!fsm.bounds_verified);
        assert!(!fsm.termination_verified);
    }
}
