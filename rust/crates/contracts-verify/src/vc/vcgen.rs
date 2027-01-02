//! Weakest-precondition / path-sensitive symbolic Verification Condition (VC) generator
//! operating directly on validated [`contracts_ir::CfgFunction`] graphs.
//!
//! Generates VCs for all 5 obligation categories:
//! 1. Normal exits (`VcKind::Postcondition` & `VcKind::ModifiesFrame`)
//! 2. Exception / unwind exits (`VcKind::ExceptionalPostcondition` & `VcKind::ModifiesFrame`)
//! 3. Modular call sites (`VcKind::CallPrecondition` + callee `ensures`/`modifies` framing)
//! 4. Loops (`VcKind::LoopInvariantEntry`, `VcKind::LoopInvariantPreservation`, `VcKind::LoopDecreases`,
//!    plus exact constant-bound loop unrolling and fail-closed rejection of unannotated symbolic loops)
//! 5. Inline assertions (`VcKind::Assertion`, including VC-3 overflow/narrowing/div-by-zero checks)
//!
//! Strictly fail-closed on any reachable `CfgStmt::UnsupportedIrConstruct`.

use contracts_ir::{
    ArithmeticDomain, BasicBlock, BlockId, CfgContract, CfgFunction, CfgStmt, CfgTerminator,
    LoopHeader, ModifiesTarget, OverflowMode, SharedExpr, SharedType, SourceSpan,
};
use contracts_sidecar::{
    parse_contract_expr, parse_modifies_clause, ClausePhase, ContractEnv, RecordInfo, TargetBlock,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::error::VerifyError;
use crate::vc::expr::{int_bounds, ArithOp, CmpOp, VcExpr, VcType};
use crate::vc::safety_vcs::{
    build_slice_copy_bounds_vc, check_aliasing_cast_site, check_call_safety,
    check_enum_switch_safety, check_field_load_safety, check_field_store_safety,
    check_known_index_bounds, check_loop_safety, check_normal_exit_safety,
    check_pointer_field_access, check_unwind_exit_safety, collect_expr_safety_vcs,
    ImplicitSafetyCategory, ImplicitSafetyOptions, PendingSafetyVc, SafetyCfgMeta, SafetyPathState,
};

/// Classification of a generated verification condition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum VcKind {
    Postcondition,
    ExceptionalPostcondition,
    ModifiesFrame,
    CallPrecondition,
    LoopInvariantEntry,
    LoopInvariantPreservation,
    LoopDecreases,
    Assertion,
}

impl VcKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Postcondition => "postcondition",
            Self::ExceptionalPostcondition => "exceptional-postcondition",
            Self::ModifiesFrame => "modifies-frame",
            Self::CallPrecondition => "call-precondition",
            Self::LoopInvariantEntry => "loop-invariant-entry",
            Self::LoopInvariantPreservation => "loop-invariant-preservation",
            Self::LoopDecreases => "loop-decreases",
            Self::Assertion => "assertion",
        }
    }
}

/// One self-contained symbolic verification condition (`premises => goal`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerificationCondition {
    pub id: String,
    pub kind: VcKind,
    pub description: String,
    pub clause_text: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_span: Option<SourceSpan>,
    pub cfg_path: Vec<BlockId>,
    pub free_vars: BTreeMap<String, VcType>,
    pub premises: Vec<VcExpr>,
    pub goal: VcExpr,
    /// Snapshot of observable post-state expressions (e.g. `result`, `self.x`)
    /// so counterexamples can report exact intermediate/post values.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub observed_exprs: BTreeMap<String, VcExpr>,
}

/// Fail-closed diagnostic emitted whenever VC generation encounters an unsupported
/// construct (e.g. `CfgStmt::UnsupportedIrConstruct`, unannotated symbolic loop, or
/// exceeded symbolic path budget).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnsupportedVcDiagnostic {
    pub block: BlockId,
    pub construct: String,
    pub reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Tuning knobs for symbolic VC generation.
#[derive(Debug, Clone)]
pub struct VcGenOptions {
    /// Maximum symbolic CFG paths explored before failing closed.
    pub max_paths: usize,
    /// Cumulative expression nodes in symbolic bindings across all CFG paths.
    pub max_binding_nodes: usize,
    /// Maximum constant-guard iterations for exact unrolling of an unannotated loop.
    pub max_loop_unroll: usize,
    /// Whether to emit explicit `ModifiesFrame` VCs when `cfg.contract.modifies` is non-empty.
    pub check_modifies_frame: bool,
    /// Automatic VC-5 implicit C++ language-safety & async-lifecycle VC configuration
    /// (enabled by default).
    pub implicit_safety: ImplicitSafetyOptions,
}

impl Default for VcGenOptions {
    fn default() -> Self {
        Self {
            max_paths: 256,
            max_binding_nodes: 65_536,
            max_loop_unroll: 32,
            check_modifies_frame: true,
            implicit_safety: ImplicitSafetyOptions::default(),
        }
    }
}

/// Complete output of `generate_vcs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VcGenerationResult {
    pub function_id: String,
    pub symbol: String,
    pub cfg_fingerprint: String,
    pub vcs: Vec<VerificationCondition>,
    pub unsupported: Vec<UnsupportedVcDiagnostic>,
}

impl VcGenerationResult {
    pub fn has_unsupported(&self) -> bool {
        !self.unsupported.is_empty()
    }
}

/// Symbolic program state along a single CFG path.
#[derive(Debug, Clone)]
struct SymState {
    /// Exact SSA variable bindings (`x_0`, `call_res_1`, parameter names).
    ssa_env: BTreeMap<String, VcExpr>,
    /// Latest binding for each source variable name (`x`, `acc`, `i`, `this`).
    latest_var: BTreeMap<String, VcExpr>,
    /// Current symbolic field map `(canonical_base, field) -> expr`.
    fields: BTreeMap<(String, String), VcExpr>,
    /// Fields written along this path (for `modifies` frame checking).
    written_fields: BTreeSet<(String, String)>,
    /// Current symbolic array map `canonical_base -> array_expr`.
    arrays: BTreeMap<String, VcExpr>,
    /// Arrays written along this path.
    written_arrays: BTreeSet<String>,
    /// Symbolic slice/array lengths `canonical_base -> len_expr`.
    array_lens: BTreeMap<String, VcExpr>,
    /// Accumulated path conditions (`requires`, branch guards, assumes, callee ensures).
    premises: Vec<VcExpr>,
    /// Visited basic blocks along this path.
    cfg_path: Vec<BlockId>,
    /// Loop unroll iteration counters per loop header block.
    loop_iters: BTreeMap<BlockId, usize>,
    /// Active loop headers currently being verified inductively (back-edge stops here).
    active_inductive_loops: BTreeMap<BlockId, ActiveLoopInfo>,
    /// Path-sensitive VC-5 implicit safety tracking state.
    safety: SafetyPathState,
}

#[derive(Debug, Clone)]
struct ActiveLoopInfo {
    header: BlockId,
    invariants: Vec<SharedExpr>,
    decreases_expr: Option<SharedExpr>,
    decreases_at_header: Option<VcExpr>,
}

struct VcGenContext<'a> {
    cfg: &'a CfgFunction,
    block_map: BTreeMap<BlockId, &'a BasicBlock>,
    options: &'a VcGenOptions,
    safety_meta: SafetyCfgMeta,
    free_vars: BTreeMap<String, VcType>,
    /// Initial pre-state bindings (`old(...)` evaluates against this).
    entry_ssa: BTreeMap<String, VcExpr>,
    entry_fields: BTreeMap<(String, String), VcExpr>,
    entry_arrays: BTreeMap<String, VcExpr>,
    entry_array_lens: BTreeMap<String, VcExpr>,
    /// Type-range premises generated for all symbolic variables introduced during VCGen.
    var_domain_premises: BTreeMap<String, Vec<VcExpr>>,
    vcs: Vec<VerificationCondition>,
    unsupported: Vec<UnsupportedVcDiagnostic>,
    next_vc_idx: usize,
    next_fresh_idx: usize,
    paths_explored: usize,
    remaining_binding_nodes: Option<usize>,
}

impl<'a> VcGenContext<'a> {
    fn new(cfg: &'a CfgFunction, options: &'a VcGenOptions) -> Self {
        let block_map = cfg.blocks.iter().map(|bb| (bb.id, bb)).collect();
        let safety_meta = SafetyCfgMeta::from_cfg(cfg);
        Self {
            cfg,
            block_map,
            options,
            safety_meta,
            free_vars: BTreeMap::new(),
            entry_ssa: BTreeMap::new(),
            entry_fields: BTreeMap::new(),
            entry_arrays: BTreeMap::new(),
            entry_array_lens: BTreeMap::new(),
            var_domain_premises: BTreeMap::new(),
            vcs: Vec::new(),
            unsupported: Vec::new(),
            next_vc_idx: 0,
            next_fresh_idx: 0,
            paths_explored: 0,
            remaining_binding_nodes: Some(options.max_binding_nodes),
        }
    }

    fn declare_var(&mut self, name: String, ty: VcType) -> VcExpr {
        if !self.free_vars.contains_key(&name) {
            self.free_vars.insert(name.clone(), ty.clone());
            let mut dom = Vec::new();
            if let VcType::Int {
                bits: Some(b),
                signed,
            } = ty
            {
                let (lo, hi) = int_bounds(b, signed);
                let v = VcExpr::var(name.clone(), ty.clone());
                dom.push(VcExpr::cmp(CmpOp::Ge, v.clone(), VcExpr::int_lit(lo)));
                dom.push(VcExpr::cmp(CmpOp::Le, v, VcExpr::int_lit(hi)));
            } else if matches!(ty, VcType::Pointer) {
                let v = VcExpr::var(name.clone(), ty.clone());
                dom.push(VcExpr::cmp(CmpOp::Ge, v, VcExpr::int_lit(0)));
            }
            if !dom.is_empty() {
                self.var_domain_premises.insert(name.clone(), dom);
            }
        }
        VcExpr::var(name, ty)
    }

    fn fresh_var(&mut self, prefix: &str, ty: VcType) -> VcExpr {
        let idx = self.next_fresh_idx;
        self.next_fresh_idx += 1;
        let name = format!("{prefix}__v{idx}");
        self.declare_var(name, ty)
    }

    fn initial_field_var(&mut self, canon_base: &str, field: &str, ty: VcType) -> VcExpr {
        let key = (canon_base.to_string(), field.to_string());
        if let Some(existing) = self.entry_fields.get(&key) {
            return existing.clone();
        }
        let name = format!("field::{canon_base}::{field}");
        let v = self.declare_var(name, ty);
        self.entry_fields.insert(key, v.clone());
        v
    }

    fn initial_array_var(&mut self, canon_base: &str, elem_ty: VcType) -> VcExpr {
        if let Some(existing) = self.entry_arrays.get(canon_base) {
            return existing.clone();
        }
        let name = format!("arr::{canon_base}");
        let v = self.declare_var(
            name,
            VcType::Array {
                elem: Box::new(elem_ty),
            },
        );
        self.entry_arrays.insert(canon_base.to_string(), v.clone());
        v
    }

    fn initial_array_len_var(&mut self, canon_base: &str) -> VcExpr {
        if let Some(existing) = self.entry_array_lens.get(canon_base) {
            return existing.clone();
        }
        let name = format!("len::{canon_base}");
        let v = self.declare_var(name, VcType::machine_int(64, false));
        self.entry_array_lens
            .insert(canon_base.to_string(), v.clone());
        v
    }

    fn read_field(&mut self, state: &mut SymState, canon_base: &str, field: &str, ty: VcType) -> VcExpr {
        let key = (canon_base.to_string(), field.to_string());
        if let Some(expr) = state.fields.get(&key) {
            return expr.clone();
        }
        let init = self.initial_field_var(canon_base, field, ty);
        state.fields.insert(key, init.clone());
        init
    }

    fn read_array(&mut self, state: &mut SymState, canon_base: &str, elem_ty: VcType) -> VcExpr {
        if let Some(expr) = state.arrays.get(canon_base) {
            return expr.clone();
        }
        let init = self.initial_array_var(canon_base, elem_ty);
        state.arrays.insert(canon_base.to_string(), init.clone());
        init
    }

    fn read_array_len(&mut self, state: &mut SymState, canon_base: &str) -> VcExpr {
        if let Some(expr) = state.array_lens.get(canon_base) {
            return expr.clone();
        }
        let init = self.initial_array_len_var(canon_base);
        state
            .array_lens
            .insert(canon_base.to_string(), init.clone());
        init
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_vc(
        &mut self,
        kind: VcKind,
        description: String,
        clause_text: String,
        source_span: Option<SourceSpan>,
        state: &SymState,
        extra_premises: &[VcExpr],
        goal: VcExpr,
        result_expr: Option<&VcExpr>,
    ) {
        if self.remaining_binding_nodes.is_none() {
            return;
        }
        if !VcExpr::quantifier_budget_ok(
            state.premises.iter().chain(extra_premises).chain([&goal]),
        ) {
            self.unsupported.push(UnsupportedVcDiagnostic {
                block: state.cfg_path.last().copied().unwrap_or(self.cfg.entry_block),
                construct: "quantifier_budget_exceeded".into(),
                reason: "quantifier expansion exceeds the symbolic expression budget".into(),
                span: source_span,
            });
            return;
        }
        let idx = self.next_vc_idx;
        self.next_vc_idx += 1;

        let simplified_goal = goal.simplify();
        let mut premises = Vec::new();
        for p in &state.premises {
            let sp = p.simplify();
            if sp != VcExpr::BoolLit(true) {
                premises.push(sp);
            }
        }
        for p in extra_premises {
            let sp = p.simplify();
            if sp != VcExpr::BoolLit(true) {
                premises.push(sp);
            }
        }

        // Collect all free variables referenced in premises or goal, and attach
        // their exact machine-type domain bounds.
        let mut used_vars: BTreeMap<String, VcType> = BTreeMap::new();
        for p in &premises {
            p.collect_free_vars(&mut used_vars);
        }
        simplified_goal.collect_free_vars(&mut used_vars);

        let mut domain_premises = Vec::new();
        for name in used_vars.keys() {
            if let Some(dom) = self.var_domain_premises.get(name) {
                for d in dom {
                    if !premises.contains(d) {
                        domain_premises.push(d.clone());
                    }
                }
            }
        }
        // Keep domain bounds at the front of premises so solvers tighten intervals immediately.
        domain_premises.extend(premises);

        // Build exact free_vars map preferring declared types.
        let mut free_vars = BTreeMap::new();
        for (name, inferred_ty) in used_vars {
            let ty = self
                .free_vars
                .get(&name)
                .cloned()
                .unwrap_or(inferred_ty);
            free_vars.insert(name, ty);
        }

        // Record observable post-state expressions for rich counterexamples.
        let mut observed_exprs = BTreeMap::new();
        if let Some(r) = result_expr {
            observed_exprs.insert("result".to_string(), r.simplify());
        }
        for ((base, field), expr) in &state.fields {
            if state.written_fields.contains(&(base.clone(), field.clone())) {
                observed_exprs.insert(format!("{base}.{field}"), expr.simplify());
            }
        }

        self.vcs.push(VerificationCondition {
            id: format!("vc_{idx}"),
            kind,
            description,
            clause_text,
            source_span,
            cfg_path: state.cfg_path.clone(),
            free_vars,
            premises: domain_premises,
            goal: simplified_goal,
            observed_exprs,
        });
    }

    fn emit_pending_safety_vcs(
        &mut self,
        state: &SymState,
        pending: Vec<PendingSafetyVc>,
        result_expr: Option<&VcExpr>,
    ) {
        for p in pending {
            self.emit_vc(
                p.kind,
                p.description,
                p.clause_text,
                p.source_span,
                state,
                &p.extra_premises,
                p.goal,
                result_expr,
            );
        }
    }

    fn check_expr_safety(
        &mut self,
        expr: &SharedExpr,
        span: Option<&SourceSpan>,
        block_id: BlockId,
        state: &mut SymState,
    ) {
        if !self.options.implicit_safety.enabled {
            return;
        }
        let safety_opts = self.options.implicit_safety.clone();
        let meta = self.safety_meta.clone();
        let safety_snap = state.safety.clone();
        let existing_premises = state.premises.clone();
        let mut pending = Vec::new();
        collect_expr_safety_vcs(
            expr,
            span,
            block_id,
            &safety_opts,
            &meta,
            &safety_snap,
            &existing_premises,
            &mut |e| self.lower_expr(e, state, false, false, None),
            &mut pending,
        );
        self.emit_pending_safety_vcs(state, pending, None);
    }

    /// Lower a `SharedExpr` from a function body (SSA-first lookup) or a contract clause
    /// (`latest_var`-first lookup, with `old(...)` using entry snapshot and `result` using `ret_val`).
    fn lower_expr(
        &mut self,
        expr: &SharedExpr,
        state: &mut SymState,
        is_contract: bool,
        in_old: bool,
        result_val: Option<&VcExpr>,
    ) -> VcExpr {
        match expr {
            SharedExpr::Literal { value, ty } => lower_literal(value, ty),
            SharedExpr::Parameter { name, ty } => {
                let vc_ty = VcType::from_shared(ty);
                if name == "result" {
                    if let Some(r) = result_val {
                        return r.clone();
                    }
                }
                let lookup_name = if name == "self" && self.entry_ssa.contains_key("this") {
                    "this"
                } else {
                    name.as_str()
                };
                if in_old {
                    if let Some(v) = self.entry_ssa.get(lookup_name) {
                        return v.clone();
                    }
                    return self.declare_var(name.clone(), vc_ty);
                }
                if is_contract {
                    if let Some(v) = state.latest_var.get(lookup_name) {
                        return v.clone();
                    }
                    if let Some(v) = state.ssa_env.get(lookup_name) {
                        return v.clone();
                    }
                    if let Some(v) = self.entry_ssa.get(lookup_name) {
                        return v.clone();
                    }
                } else {
                    if let Some(v) = state.ssa_env.get(lookup_name) {
                        return v.clone();
                    }
                    if let Some(v) = state.latest_var.get(lookup_name) {
                        return v.clone();
                    }
                    if let Some(v) = self.entry_ssa.get(lookup_name) {
                        return v.clone();
                    }
                }
                self.declare_var(name.clone(), vc_ty)
            }
            SharedExpr::Result { ty } => {
                if let Some(r) = result_val {
                    r.clone()
                } else {
                    self.declare_var("result".to_string(), VcType::from_shared(ty))
                }
            }
            SharedExpr::Old { expr: inner, .. } => {
                self.lower_expr(inner, state, true, true, result_val)
            }
            SharedExpr::Unary {
                operator,
                operand,
                ty,
            } => {
                let sub = self.lower_expr(operand, state, is_contract, in_old, result_val);
                let vc_ty = VcType::from_shared(ty);
                match operator.as_str() {
                    "!" => VcExpr::not(coerce_to_bool(sub)),
                    "+" => sub,
                    "-" => {
                        let (bits, signed) = match vc_ty {
                            VcType::Int { bits, signed } => (bits, signed),
                            _ => (None, true),
                        };
                        let overflow = if bits.is_some() && !signed {
                            OverflowMode::Modulo2Bits
                        } else {
                            OverflowMode::Undefined
                        };
                        VcExpr::Neg {
                            expr: Box::new(sub),
                            bits,
                            signed,
                            overflow,
                        }
                    }
                    "~" => {
                        let (bits, signed) = match vc_ty {
                            VcType::Int {
                                bits: Some(b),
                                signed,
                            } => (b, signed),
                            _ => (64, false),
                        };
                        VcExpr::BitNot {
                            expr: Box::new(sub),
                            bits,
                            signed,
                        }
                    }
                    _ => VcExpr::UninterpretedCall {
                        name: format!("unary_{operator}"),
                        args: vec![sub],
                        ty: vc_ty,
                    },
                }
            }
            SharedExpr::Binary {
                operator,
                left,
                right,
                ty,
                domain,
                ..
            } => {
                let l = self.lower_expr(left, state, is_contract, in_old, result_val);
                let r = self.lower_expr(right, state, is_contract, in_old, result_val);
                match operator.as_str() {
                    "&&" => VcExpr::and(vec![coerce_to_bool(l), coerce_to_bool(r)]),
                    "||" => VcExpr::or(vec![coerce_to_bool(l), coerce_to_bool(r)]),
                    "==>" => VcExpr::implies(coerce_to_bool(l), coerce_to_bool(r)),
                    "==" => VcExpr::cmp(CmpOp::Eq, l, r),
                    "!=" => VcExpr::cmp(CmpOp::Ne, l, r),
                    "<" => VcExpr::cmp(CmpOp::Lt, l, r),
                    "<=" => VcExpr::cmp(CmpOp::Le, l, r),
                    ">" => VcExpr::cmp(CmpOp::Gt, l, r),
                    ">=" => VcExpr::cmp(CmpOp::Ge, l, r),
                    other => {
                        if let Some(op) = ArithOp::parse(other) {
                            let (bits, signed, overflow) =
                                if domain.arithmetic == ArithmeticDomain::Mathematical {
                                    (None, true, OverflowMode::NotApplicable)
                                } else {
                                    match &domain.ty {
                                        SharedType::Integer { bits, signed, .. } => {
                                            (Some(*bits), *signed, domain.overflow)
                                        }
                                        _ => match ty {
                                            SharedType::Integer { bits, signed, .. } => {
                                                (Some(*bits), *signed, domain.overflow)
                                            }
                                            _ => (None, true, OverflowMode::NotApplicable),
                                        },
                                    }
                                };
                            VcExpr::Arith {
                                op,
                                lhs: Box::new(l),
                                rhs: Box::new(r),
                                bits,
                                signed,
                                overflow,
                            }
                        } else {
                            VcExpr::UninterpretedCall {
                                name: format!("bin_{other}"),
                                args: vec![l, r],
                                ty: VcType::from_shared(ty),
                            }
                        }
                    }
                }
            }
            SharedExpr::Implies {
                antecedent,
                consequent,
                ..
            } => {
                let a = self.lower_expr(antecedent, state, is_contract, in_old, result_val);
                let b = self.lower_expr(consequent, state, is_contract, in_old, result_val);
                VcExpr::implies(coerce_to_bool(a), coerce_to_bool(b))
            }
            SharedExpr::Convert { rule, operand, ty } => {
                let sub = self.lower_expr(operand, state, is_contract, in_old, result_val);
                if rule == "nonzero" || matches!(ty, SharedType::Bool { .. }) {
                    return coerce_to_bool(sub);
                }
                if let SharedType::Integer { bits, signed, .. } = ty {
                    VcExpr::Cast {
                        expr: Box::new(sub),
                        target_bits: *bits,
                        target_signed: *signed,
                        rule: rule.clone(),
                    }
                } else {
                    sub
                }
            }
            SharedExpr::Conditional {
                condition,
                then_expr,
                else_expr,
                ty,
            } => {
                let c = self.lower_expr(condition, state, is_contract, in_old, result_val);
                let t = self.lower_expr(then_expr, state, is_contract, in_old, result_val);
                let e = self.lower_expr(else_expr, state, is_contract, in_old, result_val);
                VcExpr::Ite {
                    cond: Box::new(coerce_to_bool(c)),
                    then_e: Box::new(t),
                    else_e: Box::new(e),
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::Fits {
                value, target_type, ..
            } => {
                let v = self.lower_expr(value, state, is_contract, in_old, result_val);
                if let SharedType::Integer { bits, signed, .. } = target_type {
                    VcExpr::Fits {
                        expr: Box::new(v),
                        target_bits: *bits,
                        target_signed: *signed,
                    }
                } else {
                    VcExpr::BoolLit(true)
                }
            }
            SharedExpr::BinaryFits {
                operator,
                left,
                right,
                machine_type,
                ..
            } => {
                let l = self.lower_expr(left, state, is_contract, in_old, result_val);
                let r = self.lower_expr(right, state, is_contract, in_old, result_val);
                if let (Some(op), SharedType::Integer { bits, signed, .. }) =
                    (ArithOp::parse(operator), machine_type)
                {
                    VcExpr::BinaryFits {
                        op,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                        bits: *bits,
                        signed: *signed,
                    }
                } else {
                    VcExpr::BoolLit(true)
                }
            }
            SharedExpr::Guard {
                condition, body, ..
            } => {
                let c = self.lower_expr(condition, state, is_contract, in_old, result_val);
                let b = self.lower_expr(body, state, is_contract, in_old, result_val);
                VcExpr::implies(coerce_to_bool(c), b)
            }
            SharedExpr::FieldProject {
                receiver,
                field,
                ty,
                ..
            } => {
                let canon_base = canonical_base_name(receiver);
                let vc_ty = VcType::from_shared(ty);
                if in_old {
                    self.initial_field_var(&canon_base, field, vc_ty)
                } else {
                    self.read_field(state, &canon_base, field, vc_ty)
                }
            }
            SharedExpr::StructUpdate {
                base,
                field,
                value,
                ty,
                ..
            } => {
                let b = self.lower_expr(base, state, is_contract, in_old, result_val);
                let v = self.lower_expr(value, state, is_contract, in_old, result_val);
                VcExpr::UninterpretedCall {
                    name: format!("struct_update::{field}"),
                    args: vec![b, v],
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::Deref { pointer, ty } => {
                let canon = canonical_base_name(pointer);
                let vc_ty = VcType::from_shared(ty);
                if in_old {
                    self.initial_field_var(&canon, "*deref", vc_ty)
                } else {
                    self.read_field(state, &canon, "*deref", vc_ty)
                }
            }
            SharedExpr::Index { base, index, ty } => {
                let canon = canonical_base_name(base);
                let elem_ty = VcType::from_shared(ty);
                let arr = if in_old {
                    self.initial_array_var(&canon, elem_ty.clone())
                } else {
                    self.read_array(state, &canon, elem_ty.clone())
                };
                let idx = self.lower_expr(index, state, is_contract, in_old, result_val);
                VcExpr::Select {
                    array: Box::new(arr),
                    index: Box::new(idx),
                    elem_ty,
                }
            }
            SharedExpr::SliceLen { expr: inner, .. } => {
                let canon = canonical_base_name(inner);
                if in_old {
                    self.initial_array_len_var(&canon)
                } else {
                    self.read_array_len(state, &canon)
                }
            }
            SharedExpr::SizeOf { target_type, .. } => {
                let bytes = sizeof_shared_type(target_type);
                VcExpr::machine_lit(i128::from(bytes), 64, false)
            }
            SharedExpr::Forall {
                var,
                lower,
                upper,
                inclusive,
                body,
                ..
            } => {
                let lo = self.lower_expr(lower, state, is_contract, in_old, result_val);
                let hi = self.lower_expr(upper, state, is_contract, in_old, result_val);
                let saved_ssa = state.ssa_env.remove(var);
                let saved_latest = state.latest_var.remove(var);
                let qvar = VcExpr::var(var.clone(), VcType::math_int());
                state.ssa_env.insert(var.clone(), qvar.clone());
                state.latest_var.insert(var.clone(), qvar);
                let b = self.lower_expr(body, state, is_contract, in_old, result_val);
                state.ssa_env.remove(var);
                state.latest_var.remove(var);
                if let Some(prev) = saved_ssa {
                    state.ssa_env.insert(var.clone(), prev);
                }
                if let Some(prev) = saved_latest {
                    state.latest_var.insert(var.clone(), prev);
                }
                VcExpr::Forall {
                    var: var.clone(),
                    lower: Box::new(lo),
                    upper: Box::new(hi),
                    inclusive: *inclusive,
                    body: Box::new(coerce_to_bool(b)),
                }
            }
            SharedExpr::Exists {
                var,
                lower,
                upper,
                inclusive,
                body,
                ..
            } => {
                let lo = self.lower_expr(lower, state, is_contract, in_old, result_val);
                let hi = self.lower_expr(upper, state, is_contract, in_old, result_val);
                let saved_ssa = state.ssa_env.remove(var);
                let saved_latest = state.latest_var.remove(var);
                let qvar = VcExpr::var(var.clone(), VcType::math_int());
                state.ssa_env.insert(var.clone(), qvar.clone());
                state.latest_var.insert(var.clone(), qvar);
                let b = self.lower_expr(body, state, is_contract, in_old, result_val);
                state.ssa_env.remove(var);
                state.latest_var.remove(var);
                if let Some(prev) = saved_ssa {
                    state.ssa_env.insert(var.clone(), prev);
                }
                if let Some(prev) = saved_latest {
                    state.latest_var.insert(var.clone(), prev);
                }
                VcExpr::Exists {
                    var: var.clone(),
                    lower: Box::new(lo),
                    upper: Box::new(hi),
                    inclusive: *inclusive,
                    body: Box::new(coerce_to_bool(b)),
                }
            }
            SharedExpr::Call {
                target_id,
                args,
                ty,
                ..
            } => {
                let lowered_args: Vec<VcExpr> = args
                    .iter()
                    .map(|a| self.lower_expr(a, state, is_contract, in_old, result_val))
                    .collect();
                VcExpr::UninterpretedCall {
                    name: target_id.clone(),
                    args: lowered_args,
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::CollectionOp {
                op_name,
                receiver,
                args,
                ty,
            } => {
                if op_name == "len" && args.is_empty() {
                    let canon = canonical_base_name(receiver);
                    return if in_old {
                        self.initial_array_len_var(&canon)
                    } else {
                        self.read_array_len(state, &canon)
                    };
                }
                if op_name == "is_empty" && args.is_empty() {
                    let canon = canonical_base_name(receiver);
                    let len = if in_old {
                        self.initial_array_len_var(&canon)
                    } else {
                        self.read_array_len(state, &canon)
                    };
                    return VcExpr::cmp(CmpOp::Eq, len, VcExpr::int_lit(0));
                }
                let mut lowered = vec![self.lower_expr(receiver, state, is_contract, in_old, result_val)];
                for a in args {
                    lowered.push(self.lower_expr(a, state, is_contract, in_old, result_val));
                }
                VcExpr::UninterpretedCall {
                    name: format!("coll::{op_name}"),
                    args: lowered,
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::CursorSplit { buffer, offset, ty } => {
                let b = self.lower_expr(buffer, state, is_contract, in_old, result_val);
                let o = self.lower_expr(offset, state, is_contract, in_old, result_val);
                VcExpr::UninterpretedCall {
                    name: "cursor_split".to_string(),
                    args: vec![b, o],
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::AsyncTransition {
                from_state,
                to_state,
                guard,
                ty,
            } => {
                let args = guard
                    .as_ref()
                    .map(|g| vec![self.lower_expr(g, state, is_contract, in_old, result_val)])
                    .unwrap_or_default();
                VcExpr::UninterpretedCall {
                    name: format!("async::{from_state}->{to_state}"),
                    args,
                    ty: VcType::from_shared(ty),
                }
            }
        }
    }

    // SSA substitution turns a small DAG into a tree. Charge each binding
    // before retaining or duplicating it, including values carried by phis
    // and memory. Count occurrences, not distinct variable names.
    fn reserve_binding(&mut self, block: BlockId, value: &VcExpr) -> bool {
        let Some(remaining) = &mut self.remaining_binding_nodes else {
            return false;
        };
        let mut pending = vec![value];
        while let Some(node) = pending.pop() {
            if *remaining == 0 {
                self.remaining_binding_nodes = None;
                self.vcs.clear();
                self.unsupported.push(UnsupportedVcDiagnostic {
                    block,
                    construct: "symbolic_binding_budget_exceeded".into(),
                    reason: format!(
                        "symbolic bindings exceed {} expression nodes in `{}`",
                        self.options.max_binding_nodes, self.cfg.symbol
                    ),
                    span: None,
                });
                return false;
            }
            *remaining -= 1;
            use VcExpr::*;
            match node {
                BoolLit(_) | IntLit { .. } | NullLit | Var { .. } => {}
                Not(e)
                | Neg { expr: e, .. }
                | BitNot { expr: e, .. }
                | Cast { expr: e, .. }
                | Fits { expr: e, .. }
                | ArrayLen { array: e } => pending.push(e),
                And(items) | Or(items) | UninterpretedCall { args: items, .. } => {
                    pending.extend(items);
                }
                Implies(a, b)
                | Cmp { lhs: a, rhs: b, .. }
                | Arith { lhs: a, rhs: b, .. }
                | BinaryFits { lhs: a, rhs: b, .. }
                | Select {
                    array: a, index: b, ..
                } => pending.extend([&**a, &**b]),
                Ite {
                    cond: a,
                    then_e: b,
                    else_e: c,
                    ..
                }
                | Store {
                    array: a,
                    index: b,
                    value: c,
                }
                | Forall {
                    lower: a,
                    upper: b,
                    body: c,
                    ..
                }
                | Exists {
                    lower: a,
                    upper: b,
                    body: c,
                    ..
                } => {
                    pending.extend([&**a, &**b, &**c]);
                }
            }
        }
        true
    }

    fn apply_phis(
        &mut self,
        bb: &BasicBlock,
        prev_block: Option<BlockId>,
        state: &mut SymState,
    ) -> bool {
        let Some(pred) = prev_block else {
            return true;
        };
        let mut updates = Vec::new();
        for phi in &bb.phis {
            if let Some(inc) = phi.incoming.iter().find(|i| i.predecessor == pred) {
                let incoming_uninit = match &inc.value {
                    SharedExpr::Parameter { name, .. } => {
                        state.safety.uninit_ssa_names.contains(name)
                            || state.safety.uninit_vars.contains(name)
                    }
                    _ => false,
                };
                let incoming_invalid_ref = match &inc.value {
                    SharedExpr::Parameter { name, .. } => {
                        state.safety.invalidated_refs.get(name).cloned()
                    }
                    _ => None,
                };
                let val = self.lower_expr(&inc.value, state, false, false, None);
                if !self.reserve_binding(bb.id, &val) {
                    return false;
                }
                updates.push((
                    phi.target.ssa_name(),
                    phi.target.name.clone(),
                    val,
                    incoming_uninit,
                    incoming_invalid_ref,
                ));
            }
        }
        for (ssa_name, base_name, val, is_uninit, invalid_ref) in updates {
            state.ssa_env.insert(ssa_name.clone(), val.clone());
            state.latest_var.insert(base_name.clone(), val);
            if is_uninit {
                state.safety.uninit_ssa_names.insert(ssa_name.clone());
                state.safety.uninit_vars.insert(base_name);
            } else {
                state.safety.uninit_vars.remove(&base_name);
            }
            if let Some(reason) = invalid_ref {
                state.safety.invalidated_refs.insert(ssa_name, reason);
            }
        }
        true
    }

    fn explore_block(&mut self, block_id: BlockId, prev_block: Option<BlockId>, mut state: SymState) {
        if self.remaining_binding_nodes.is_none() {
            return;
        }
        if self.paths_explored >= self.options.max_paths {
            self.unsupported.push(UnsupportedVcDiagnostic {
                block: block_id,
                construct: "path_budget_exceeded".to_string(),
                reason: format!(
                    "symbolic path budget ({}) exceeded while exploring `{}`",
                    self.options.max_paths, self.cfg.symbol
                ),
                span: None,
            });
            return;
        }

        let Some(bb) = self.block_map.get(&block_id).copied() else {
            return;
        };

        // Check if we arrived via a back-edge to an active inductive loop header.
        if let Some(active) = state.active_inductive_loops.get(&block_id).cloned() {
            if !self.apply_phis(bb, prev_block, &mut state) {
                return;
            }
            state.cfg_path.push(block_id);
            for (idx, inv) in active.invariants.iter().enumerate() {
                let inv_post = self.lower_expr(inv, &mut state, true, false, None);
                let text = format!("{inv_post}");
                self.emit_vc(
                    VcKind::LoopInvariantPreservation,
                    format!(
                        "loop invariant #{idx} preserved across back-edge {:?} -> {}",
                        prev_block, active.header
                    ),
                    text,
                    None,
                    &state,
                    &[],
                    coerce_to_bool(inv_post),
                    None,
                );
            }
            if let (Some(dec_shared), Some(dec_before)) =
                (&active.decreases_expr, &active.decreases_at_header)
            {
                let dec_after = self.lower_expr(dec_shared, &mut state, true, false, None);
                let strict_decrease = VcExpr::cmp(CmpOp::Lt, dec_after.clone(), dec_before.clone());
                self.emit_vc(
                    VcKind::LoopDecreases,
                    format!(
                        "loop decreases ranking term strictly decreases across back-edge {:?} -> {}",
                        prev_block, active.header
                    ),
                    format!("{dec_after} < {dec_before}"),
                    None,
                    &state,
                    &[],
                    strict_decrease,
                    None,
                );
            }
            self.paths_explored += 1;
            return;
        }

        // Check if this block is a loop header being entered from outside (or unrolled).
        if let Some(lh) = &bb.loop_header {
            self.handle_loop_header(bb, lh, prev_block, state);
            return;
        }

        // Ordinary basic block: apply phi nodes, execute statements, follow terminator.
        if !self.apply_phis(bb, prev_block, &mut state) {
            return;
        }
        state.cfg_path.push(block_id);
        self.execute_block_body_and_terminator(bb, state);
    }

    fn handle_loop_header(
        &mut self,
        bb: &BasicBlock,
        lh: &LoopHeader,
        prev_block: Option<BlockId>,
        mut state: SymState,
    ) {
        let is_back_edge = prev_block.is_some_and(|p| lh.back_edges.contains(&p));

        // Case A: Loop has explicit invariants -> sound Hoare-logic inductive decomposition.
        if !lh.invariants.is_empty() && !is_back_edge {
            // 1. Entry check: apply header phis from pre-header, prove invariants hold on entry.
            let mut entry_check_state = state.clone();
            if !self.apply_phis(bb, prev_block, &mut entry_check_state) {
                return;
            }
            entry_check_state.cfg_path.push(bb.id);

            for (idx, inv) in lh.invariants.iter().enumerate() {
                let inv_entry = self.lower_expr(inv, &mut entry_check_state, true, false, None);
                let text = format!("{inv_entry}");
                self.emit_vc(
                    VcKind::LoopInvariantEntry,
                    format!("loop invariant #{idx} holds on entry to {}", bb.id),
                    text,
                    None,
                    &entry_check_state,
                    &[],
                    coerce_to_bool(inv_entry),
                    None,
                );
            }

            // 2. Construct inductive havoc state at the loop header.
            let mut loop_state = state;
            loop_state.cfg_path.push(bb.id);

            // Havoc every phi target at the loop header (with its exact type bounds).
            for phi in &bb.phis {
                let ty = VcType::from_shared(&phi.target.ty);
                let havoc = self.fresh_var(&format!("loop_{}", phi.target.name), ty);
                loop_state
                    .ssa_env
                    .insert(phi.target.ssa_name(), havoc.clone());
                loop_state.latest_var.insert(phi.target.name.clone(), havoc);
            }

            // Havoc every field and array modified inside `lh.body_blocks`.
            let (mod_fields, mod_arrays) = self.collect_loop_memory_writes(lh);
            for ((base, field), ty) in mod_fields {
                let havoc = self.fresh_var(&format!("loop_field_{base}_{field}"), ty);
                loop_state
                    .fields
                    .insert((base.clone(), field.clone()), havoc);
                loop_state.written_fields.insert((base, field));
            }
            for (arr_base, elem_ty) in mod_arrays {
                let havoc = self.fresh_var(
                    &format!("loop_arr_{arr_base}"),
                    VcType::Array {
                        elem: Box::new(elem_ty),
                    },
                );
                loop_state.arrays.insert(arr_base.clone(), havoc);
                loop_state.written_arrays.insert(arr_base);
            }

            // Assume all loop invariants hold at the start of an arbitrary iteration.
            for inv in &lh.invariants {
                let inv_expr = self.lower_expr(inv, &mut loop_state, true, false, None);
                loop_state.premises.push(coerce_to_bool(inv_expr));
            }

            // Evaluate decreases expression at loop header before entering body.
            let decreases_at_header = lh
                .decreases
                .as_ref()
                .map(|d| self.lower_expr(d, &mut loop_state, true, false, None));

            // Execute header statements (e.g. loop condition computation & assertions).
            if !self.execute_statements(bb, &mut loop_state) {
                return;
            }

            // Mark this loop header active for back-edge preservation & termination checks.
            loop_state.active_inductive_loops.insert(
                bb.id,
                ActiveLoopInfo {
                    header: bb.id,
                    invariants: lh.invariants.clone(),
                    decreases_expr: lh.decreases.clone(),
                    decreases_at_header: decreases_at_header.clone(),
                },
            );

            // Handle header terminator: emit `decreases >= 0` on the body-entering branch
            // and exit cleanly on the loop-exit branch (removing active loop marker on exit).
            let body_set: BTreeSet<BlockId> = lh.body_blocks.iter().copied().collect();
            match &bb.terminator {
                CfgTerminator::Branch {
                    condition,
                    then_block,
                    else_block,
                    span,
                } => {
                    let cond = coerce_to_bool(
                        self.lower_expr(condition, &mut loop_state, false, false, None),
                    )
                    .simplify();

                    // Then branch.
                    if cond != VcExpr::BoolLit(false) {
                        let mut then_st = loop_state.clone();
                        if cond != VcExpr::BoolLit(true) {
                            then_st.premises.push(cond.clone());
                        }
                        if body_set.contains(then_block) {
                            if let Some(ref dec_expr) = decreases_at_header {
                                self.emit_vc(
                                    VcKind::LoopDecreases,
                                    format!("loop decreases term is non-negative in {}", bb.id),
                                    format!("{dec_expr} >= 0"),
                                    span.clone(),
                                    &then_st,
                                    &[],
                                    VcExpr::cmp(CmpOp::Ge, dec_expr.clone(), VcExpr::int_lit(0)),
                                    None,
                                );
                            }
                            self.emit_loop_safety_vcs(bb, lh, &mut then_st);
                        } else {
                            then_st.active_inductive_loops.remove(&bb.id);
                        }
                        self.explore_block(*then_block, Some(bb.id), then_st);
                    }

                    // Else branch.
                    if cond != VcExpr::BoolLit(true) {
                        let mut else_st = loop_state;
                        if cond != VcExpr::BoolLit(false) {
                            else_st.premises.push(VcExpr::not(cond).simplify());
                        }
                        if body_set.contains(else_block) {
                            if let Some(ref dec_expr) = decreases_at_header {
                                self.emit_vc(
                                    VcKind::LoopDecreases,
                                    format!("loop decreases term is non-negative in {}", bb.id),
                                    format!("{dec_expr} >= 0"),
                                    span.clone(),
                                    &else_st,
                                    &[],
                                    VcExpr::cmp(CmpOp::Ge, dec_expr.clone(), VcExpr::int_lit(0)),
                                    None,
                                );
                            }
                            self.emit_loop_safety_vcs(bb, lh, &mut else_st);
                        } else {
                            else_st.active_inductive_loops.remove(&bb.id);
                        }
                        self.explore_block(*else_block, Some(bb.id), else_st);
                    }
                }
                _ => {
                    if let Some(ref dec_expr) = decreases_at_header {
                        self.emit_vc(
                            VcKind::LoopDecreases,
                            format!("loop decreases term is non-negative in {}", bb.id),
                            format!("{dec_expr} >= 0"),
                            None,
                            &loop_state,
                            &[],
                            VcExpr::cmp(CmpOp::Ge, dec_expr.clone(), VcExpr::int_lit(0)),
                            None,
                        );
                    }
                    self.execute_terminator(bb, loop_state);
                }
            }
            return;
        }

        // Case B: Unannotated loop (no explicit invariants) -> exact constant-guard bounded unrolling,
        // failing closed if the loop guard is symbolic or exceeds `max_loop_unroll`.
        let iter_count = state.loop_iters.get(&bb.id).copied().unwrap_or(0);
        if iter_count > self.options.max_loop_unroll {
            self.unsupported.push(UnsupportedVcDiagnostic {
                block: bb.id,
                construct: "unannotated_loop".to_string(),
                reason: format!(
                    "loop at {} has no explicit invariant and exceeded exact constant unroll bound ({})",
                    bb.id, self.options.max_loop_unroll
                ),
                span: None,
            });
            return;
        }
        state.loop_iters.insert(bb.id, iter_count + 1);
        if !self.apply_phis(bb, prev_block, &mut state) {
            return;
        }
        state.cfg_path.push(bb.id);

        if !self.execute_statements(bb, &mut state) {
            return;
        }

        // Require exact concrete loop guard when unrolling an unannotated loop!
        if let CfgTerminator::Branch {
            condition,
            then_block,
            else_block,
            span,
        } = &bb.terminator
        {
            let cond =
                coerce_to_bool(self.lower_expr(condition, &mut state, false, false, None))
                    .simplify();
            match cond {
                VcExpr::BoolLit(true) => {
                    self.explore_block(*then_block, Some(bb.id), state);
                }
                VcExpr::BoolLit(false) => {
                    state.loop_iters.remove(&bb.id);
                    self.explore_block(*else_block, Some(bb.id), state);
                }
                _ => {
                    self.unsupported.push(UnsupportedVcDiagnostic {
                        block: bb.id,
                        construct: "unannotated_loop".to_string(),
                        reason: format!(
                            "loop at {} has symbolic condition `{cond}` and no explicit loop invariant",
                            bb.id
                        ),
                        span: span.clone(),
                    });
                }
            }
        } else {
            self.unsupported.push(UnsupportedVcDiagnostic {
                block: bb.id,
                construct: "unannotated_loop".to_string(),
                reason: format!(
                    "loop at {} has non-branch header terminator and no explicit loop invariant",
                    bb.id
                ),
                span: None,
            });
        }
    }

    fn collect_loop_memory_writes(
        &self,
        lh: &LoopHeader,
    ) -> (BTreeMap<(String, String), VcType>, BTreeMap<String, VcType>) {
        let mut fields = BTreeMap::new();
        let mut arrays = BTreeMap::new();
        for &bid in &lh.body_blocks {
            let Some(bb) = self.block_map.get(&bid) else {
                continue;
            };
            for stmt in &bb.statements {
                match stmt {
                    CfgStmt::FieldStore {
                        base, field, value, ..
                    } => {
                        let cb = canonical_base_name(base);
                        fields
                            .entry((cb, field.clone()))
                            .or_insert_with(|| VcType::from_shared(value.ty()));
                    }
                    CfgStmt::IndexStore { base, value, .. } => {
                        let cb = canonical_base_name(base);
                        arrays
                            .entry(cb)
                            .or_insert_with(|| VcType::from_shared(value.ty()));
                    }
                    CfgStmt::SliceCopy { dst, .. } => {
                        let cb = canonical_base_name(dst);
                        arrays
                            .entry(cb)
                            .or_insert_with(|| VcType::machine_int(8, false));
                    }
                    _ => {}
                }
            }
        }
        (fields, arrays)
    }

    fn emit_loop_safety_vcs(
        &mut self,
        header_bb: &BasicBlock,
        lh: &LoopHeader,
        state: &mut SymState,
    ) {
        if !self.options.implicit_safety.enabled {
            return;
        }
        let safety_opts = self.options.implicit_safety.clone();
        let meta = self.safety_meta.clone();
        let block_map = self.block_map.clone();
        let mut pending = Vec::new();
        check_loop_safety(
            header_bb,
            lh,
            &block_map,
            &safety_opts,
            &meta,
            &mut |e| self.lower_expr(e, state, false, false, None),
            &mut pending,
        );
        self.emit_pending_safety_vcs(state, pending, None);
    }

    fn execute_block_body_and_terminator(&mut self, bb: &BasicBlock, mut state: SymState) {
        if !self.execute_statements(bb, &mut state) {
            return;
        }
        self.execute_terminator(bb, state);
    }

    /// Execute all statements in `bb`. Returns `false` if execution aborted (e.g. unsupported construct).
    fn execute_statements(&mut self, bb: &BasicBlock, state: &mut SymState) -> bool {
        let safety_opts = self.options.implicit_safety.clone();
        let meta = self.safety_meta.clone();
        for (stmt_idx, stmt) in bb.statements.iter().enumerate() {
            if safety_opts.enabled {
                let mut alias_pending = Vec::new();
                check_aliasing_cast_site(
                    bb.id,
                    stmt_idx,
                    &safety_opts,
                    &meta,
                    &mut state.safety,
                    &mut alias_pending,
                );
                self.emit_pending_safety_vcs(state, alias_pending, None);
            }
            match stmt {
                CfgStmt::Assign {
                    target,
                    value,
                    span,
                } => {
                    let ssa_name = target.ssa_name();
                    if let Some(uninit_var) = meta.uninit_ssa_to_var.get(&ssa_name) {
                        let v = self.lower_expr(value, state, false, false, None).simplify();
                        if !self.reserve_binding(bb.id, &v) {
                            return false;
                        }
                        state.ssa_env.insert(ssa_name.clone(), v.clone());
                        state.latest_var.insert(target.name.clone(), v);
                        state.safety.uninit_vars.insert(uninit_var.clone());
                        state.safety.uninit_ssa_names.insert(ssa_name);
                        continue;
                    }
                    self.check_expr_safety(value, span.as_ref(), bb.id, state);
                    let v = self.lower_expr(value, state, false, false, None).simplify();
                    if !self.reserve_binding(bb.id, &v) {
                        return false;
                    }
                    state.ssa_env.insert(ssa_name.clone(), v.clone());
                    state.latest_var.insert(target.name.clone(), v);
                    state.safety.uninit_vars.remove(&target.name);
                    state
                        .safety
                        .uninit_ssa_names
                        .retain(|s| strip_ssa_suffix_vcgen(s) != target.name);
                    if let Some(rb) = meta.ref_bindings_by_site.get(&(bb.id, stmt_idx)) {
                        state
                            .safety
                            .active_container_refs
                            .insert(rb.ref_var.clone(), rb.container.clone());
                        state
                            .safety
                            .active_container_refs
                            .insert(ssa_name, rb.container.clone());
                        state.safety.invalidated_refs.remove(&rb.ref_var);
                    }
                    if matches!(
                        value.as_ref(),
                        SharedExpr::Literal {
                            value: serde_json::Value::String(_),
                            ..
                        }
                    ) {
                        state.safety.nul_terminated_bufs.insert(target.name.clone());
                    }
                }
                CfgStmt::FieldLoad {
                    target,
                    base,
                    field,
                    span,
                } => {
                    self.check_expr_safety(base, span.as_ref(), bb.id, state);
                    let canon = canonical_base_name(base);
                    if safety_opts.enabled {
                        let base_val = self.lower_expr(base, state, false, false, None).simplify();
                        let mut pending = Vec::new();
                        check_pointer_field_access(
                            base,
                            &canon,
                            field,
                            bb.id,
                            span.as_ref(),
                            &safety_opts,
                            &meta,
                            base_val,
                            &state.premises,
                            &mut pending,
                        );
                        check_field_load_safety(
                            &canon,
                            field,
                            bb.id,
                            span.as_ref(),
                            &safety_opts,
                            &meta,
                            &mut state.safety,
                            &mut pending,
                        );
                        self.emit_pending_safety_vcs(state, pending, None);
                    }
                    let ty = VcType::from_shared(&target.ty);
                    let v = self.read_field(state, &canon, field, ty);
                    if !self.reserve_binding(bb.id, &v) {
                        return false;
                    }
                    state.ssa_env.insert(target.ssa_name(), v.clone());
                    state.latest_var.insert(target.name.clone(), v);
                    state.safety.uninit_vars.remove(&target.name);
                    state
                        .safety
                        .uninit_ssa_names
                        .retain(|s| strip_ssa_suffix_vcgen(s) != target.name);
                }
                CfgStmt::FieldStore {
                    base,
                    field,
                    value,
                    span,
                } => {
                    self.check_expr_safety(base, span.as_ref(), bb.id, state);
                    self.check_expr_safety(value, span.as_ref(), bb.id, state);
                    let canon = canonical_base_name(base);
                    let v = self.lower_expr(value, state, false, false, None).simplify();
                    let val_ty = VcType::from_shared(value.ty());
                    // Ensure initial field var is registered for `old(...)`, `modifies`, and exclusivity checks.
                    let cur_val = self.read_field(state, &canon, field, val_ty);
                    if safety_opts.enabled {
                        let base_val = self.lower_expr(base, state, false, false, None).simplify();
                        let mut pending = Vec::new();
                        check_pointer_field_access(
                            base,
                            &canon,
                            field,
                            bb.id,
                            span.as_ref(),
                            &safety_opts,
                            &meta,
                            base_val,
                            &state.premises,
                            &mut pending,
                        );
                        check_field_store_safety(
                            &canon,
                            field,
                            &v,
                            Some(cur_val),
                            bb.id,
                            span.as_ref(),
                            &safety_opts,
                            &meta,
                            &mut state.safety,
                            &mut pending,
                        );
                        self.emit_pending_safety_vcs(state, pending, None);
                    }
                    if !self.reserve_binding(bb.id, &v) {
                        return false;
                    }
                    state.fields.insert((canon.clone(), field.clone()), v);
                    state.written_fields.insert((canon, field.clone()));
                }
                CfgStmt::IndexLoad {
                    target,
                    base,
                    index,
                    span,
                } => {
                    self.check_expr_safety(base, span.as_ref(), bb.id, state);
                    self.check_expr_safety(index, span.as_ref(), bb.id, state);
                    let canon = canonical_base_name(base);
                    let elem_ty = VcType::from_shared(&target.ty);
                    let arr = self.read_array(state, &canon, elem_ty.clone());
                    let idx = self.lower_expr(index, state, false, false, None).simplify();
                    if safety_opts.enabled {
                        let len_opt = meta
                            .has_known_array_len(&canon)
                            .then(|| self.read_array_len(state, &canon));
                        let mut pending = Vec::new();
                        check_known_index_bounds(
                            &canon,
                            &idx,
                            len_opt,
                            bb.id,
                            span.as_ref(),
                            &safety_opts,
                            &meta,
                            &mut pending,
                        );
                        if safety_opts.assert_enum_atomic_active() {
                            if let Some((ord, load_span)) = state.safety.pending_relaxed_load.take()
                            {
                                pending.push(PendingSafetyVc::new(
                                    VcKind::Assertion,
                                    ImplicitSafetyCategory::AtomicOrdering,
                                    format!(
                                        "non-atomic read `{canon}[{idx}]` follows `{ord}` atomic load without acquire ordering/fence in {}",
                                        bb.id
                                    ),
                                    format!("atomic_consume_ordering({ord}) >= acquire"),
                                    span.clone().or(load_span),
                                    VcExpr::BoolLit(false),
                                ));
                            }
                        }
                        self.emit_pending_safety_vcs(state, pending, None);
                    }
                    let sel = VcExpr::Select {
                        array: Box::new(arr),
                        index: Box::new(idx),
                        elem_ty,
                    }
                    .simplify();
                    if !self.reserve_binding(bb.id, &sel) {
                        return false;
                    }
                    state.ssa_env.insert(target.ssa_name(), sel.clone());
                    state.latest_var.insert(target.name.clone(), sel);
                    state.safety.uninit_vars.remove(&target.name);
                    state
                        .safety
                        .uninit_ssa_names
                        .retain(|s| strip_ssa_suffix_vcgen(s) != target.name);
                }
                CfgStmt::IndexStore {
                    base,
                    index,
                    value,
                    span,
                } => {
                    self.check_expr_safety(index, span.as_ref(), bb.id, state);
                    self.check_expr_safety(value, span.as_ref(), bb.id, state);
                    let canon = canonical_base_name(base);
                    let elem_ty = VcType::from_shared(value.ty());
                    let arr = self.read_array(state, &canon, elem_ty);
                    let idx = self.lower_expr(index, state, false, false, None).simplify();
                    let val = self.lower_expr(value, state, false, false, None).simplify();
                    if safety_opts.enabled {
                        let len_opt = meta
                            .has_known_array_len(&canon)
                            .then(|| self.read_array_len(state, &canon));
                        let mut pending = Vec::new();
                        check_known_index_bounds(
                            &canon,
                            &idx,
                            len_opt,
                            bb.id,
                            span.as_ref(),
                            &safety_opts,
                            &meta,
                            &mut pending,
                        );
                        self.emit_pending_safety_vcs(state, pending, None);
                        state.safety.nonatomic_write_since_fence = true;
                        if val.as_int_lit() == Some(0) && meta.known_array_lens.contains_key(&canon)
                        {
                            state.safety.nul_terminated_bufs.insert(canon.clone());
                            state.safety.uninit_vars.remove(&canon);
                            state
                                .safety
                                .uninit_ssa_names
                                .retain(|s| strip_ssa_suffix_vcgen(s) != canon);
                        }
                    }
                    let updated = VcExpr::Store {
                        array: Box::new(arr),
                        index: Box::new(idx),
                        value: Box::new(val),
                    };
                    if !self.reserve_binding(bb.id, &updated) {
                        return false;
                    }
                    state.arrays.insert(canon.clone(), updated);
                    state.written_arrays.insert(canon);
                }
                CfgStmt::SliceCopy {
                    dst,
                    dst_offset,
                    src,
                    src_offset,
                    len,
                    span,
                } => {
                    self.check_expr_safety(dst_offset, span.as_ref(), bb.id, state);
                    self.check_expr_safety(src, span.as_ref(), bb.id, state);
                    self.check_expr_safety(src_offset, span.as_ref(), bb.id, state);
                    self.check_expr_safety(len, span.as_ref(), bb.id, state);

                    let dst_name = canonical_base_name(dst);
                    let src_name = canonical_base_name(src);
                    let d_off = self
                        .lower_expr(dst_offset, state, false, false, None)
                        .simplify();
                    let s_off = self
                        .lower_expr(src_offset, state, false, false, None)
                        .simplify();
                    let n = self.lower_expr(len, state, false, false, None).simplify();

                    // If `dst` is `&local_scalar` (e.g. `memcpy(&out, p, sizeof(out))`),
                    // its destination byte capacity is exactly `sizeof(typeof(local_scalar))`!
                    let dst_addr_sizeof = match dst.as_ref() {
                        SharedExpr::Call {
                            target_id, args, ..
                        } if target_id == "cpp::addr_of" && !args.is_empty() => {
                            let sz = sizeof_shared_type(args[0].ty());
                            (sz > 0).then_some(sz)
                        }
                        _ => None,
                    };
                    let mut effective_meta = meta.clone();
                    if let Some(sz) = dst_addr_sizeof {
                        effective_meta
                            .known_array_lens
                            .entry(dst_name.clone())
                            .or_insert(sz);
                        state
                            .array_lens
                            .entry(dst_name.clone())
                            .or_insert_with(|| VcExpr::machine_lit(i128::from(sz), 64, false));
                    }

                    let dst_len = self.read_array_len(state, &dst_name);
                    let src_len = self.read_array_len(state, &src_name);

                    // Emit VC-5 / VC-4 bounds safety assertion for SliceCopy
                    // (checks `dst_size`, and `src_size` when known).
                    let bounds_vc = build_slice_copy_bounds_vc(
                        &dst_name,
                        &src_name,
                        &d_off,
                        &s_off,
                        &n,
                        dst_len,
                        src_len,
                        bb.id,
                        span.as_ref(),
                        &effective_meta,
                    );
                    self.emit_pending_safety_vcs(state, vec![bounds_vc], None);

                    state.safety.uninit_vars.remove(&dst_name);
                    state
                        .safety
                        .uninit_ssa_names
                        .retain(|s| strip_ssa_suffix_vcgen(s) != dst_name);
                    state.safety.nonatomic_write_since_fence = true;
                    if self.entry_ssa.contains_key(&dst_name) {
                        state
                            .safety
                            .written_slice_lens
                            .insert(dst_name.clone(), n.clone());
                    }

                    let elem_ty = VcType::machine_int(8, false);
                    let src_arr = self.read_array(state, &src_name, elem_ty.clone());
                    let dst_arr = self.read_array(state, &dst_name, elem_ty.clone());

                    if let Some(const_n) = n.as_int_lit() {
                        if (0..=16).contains(&const_n) {
                            let mut cur = dst_arr;
                            for k in 0..const_n {
                                let k_expr = VcExpr::int_lit(k);
                                let val = VcExpr::Select {
                                    array: Box::new(src_arr.clone()),
                                    index: Box::new(
                                        VcExpr::add_math(s_off.clone(), k_expr.clone()).simplify(),
                                    ),
                                    elem_ty: elem_ty.clone(),
                                }
                                .simplify();
                                cur = VcExpr::Store {
                                    array: Box::new(cur),
                                    index: Box::new(
                                        VcExpr::add_math(d_off.clone(), k_expr).simplify(),
                                    ),
                                    value: Box::new(val),
                                };
                            }
                            if !self.reserve_binding(bb.id, &cur) {
                                return false;
                            }
                            state.arrays.insert(dst_name.clone(), cur);
                            state.written_arrays.insert(dst_name);
                            continue;
                        }
                    }

                    // Symbolic length copy: havoc destination array with quantified content & frame axioms.
                    let dst_next = self.fresh_var(
                        &format!("copy_{dst_name}"),
                        VcType::Array {
                            elem: Box::new(elem_ty.clone()),
                        },
                    );
                    let k_var = VcExpr::var("__k", VcType::math_int());
                    let copy_axiom = VcExpr::Forall {
                        var: "__k".to_string(),
                        lower: Box::new(VcExpr::int_lit(0)),
                        upper: Box::new(n),
                        inclusive: false,
                        body: Box::new(VcExpr::cmp(
                            CmpOp::Eq,
                            VcExpr::Select {
                                array: Box::new(dst_next.clone()),
                                index: Box::new(VcExpr::add_math(d_off, k_var.clone())),
                                elem_ty: elem_ty.clone(),
                            },
                            VcExpr::Select {
                                array: Box::new(src_arr),
                                index: Box::new(VcExpr::add_math(s_off, k_var)),
                                elem_ty,
                            },
                        )),
                    };
                    state.premises.push(copy_axiom);
                    state.arrays.insert(dst_name.clone(), dst_next);
                    state.written_arrays.insert(dst_name);
                }
                CfgStmt::Assert {
                    condition,
                    message,
                    span,
                } => {
                    self.check_expr_safety(condition, span.as_ref(), bb.id, state);
                    let cond = coerce_to_bool(
                        self.lower_expr(condition, state, false, false, None),
                    )
                    .simplify();
                    let clause_text = if message.trim().is_empty() {
                        format!("{cond}")
                    } else {
                        format!("{message}: {cond}")
                    };
                    self.emit_vc(
                        VcKind::Assertion,
                        format!("assertion in {}: {message}", bb.id),
                        clause_text,
                        span.clone(),
                        state,
                        &[],
                        cond.clone(),
                        None,
                    );
                    // Subsequent statements/VCs may assume earlier checked assertions held.
                    if cond != VcExpr::BoolLit(true) {
                        state.premises.push(cond);
                    }
                }
                CfgStmt::Assume { condition, .. } => {
                    let cond = coerce_to_bool(
                        self.lower_expr(condition, state, false, false, None),
                    )
                    .simplify();
                    if cond != VcExpr::BoolLit(true) {
                        state.premises.push(cond);
                    }
                }
                CfgStmt::Call {
                    callee_symbol,
                    args,
                    result_binding,
                    callee_requires,
                    callee_ensures,
                    callee_modifies,
                    unwind,
                    span,
                    ..
                } => {
                    let is_memset = matches!(
                        callee_symbol.rsplit("::").next().unwrap_or(callee_symbol),
                        "memset" | "__builtin_memset"
                    );
                    for (ai, a) in args.iter().enumerate() {
                        if let SharedExpr::Call {
                            target_id,
                            args: addr_args,
                            ..
                        } = a
                        {
                            if target_id == "cpp::addr_of" {
                                // Taking `&local` to pass as an out-param may initialize `local`.
                                if let Some(SharedExpr::Parameter { name, .. }) = addr_args.first()
                                {
                                    state.safety.uninit_vars.remove(name);
                                }
                                continue;
                            }
                        }
                        if is_memset && ai == 0 {
                            continue;
                        }
                        self.check_expr_safety(a, span.as_ref(), bb.id, state);
                    }
                    if safety_opts.enabled {
                        let mut pending = Vec::new();
                        check_call_safety(
                            callee_symbol,
                            args,
                            result_binding.as_ref().map(|rb| rb.name.as_str()),
                            bb.id,
                            stmt_idx,
                            span.as_ref(),
                            &safety_opts,
                            &meta,
                            &mut state.safety,
                            &mut pending,
                        );
                        self.emit_pending_safety_vcs(state, pending, None);
                    }
                    let lowered_args: Vec<VcExpr> = args
                        .iter()
                        .map(|a| self.lower_expr(a, state, false, false, None).simplify())
                        .collect();

                    // 1. Check every callee `requires` obligation at the call site.
                    for (ri, req) in callee_requires.iter().enumerate() {
                        let req_expr =
                            self.lower_callee_clause(req, state, &lowered_args, None, None);
                        let req_bool = coerce_to_bool(req_expr).simplify();
                        self.emit_vc(
                            VcKind::CallPrecondition,
                            format!(
                                "precondition #{ri} of call `{callee_symbol}` in {}",
                                bb.id
                            ),
                            format!("{callee_symbol} requires {req_bool}"),
                            span.clone(),
                            state,
                            &[],
                            req_bool,
                            None,
                        );
                    }

                    // Snapshot pre-call state for `old(...)` in callee `ensures` / `ensures_on_throw`.
                    let pre_call_fields = state.fields.clone();

                    // 2. Fork exception unwind edge if the call may throw.
                    if let Some(edge) = unwind {
                        let mut unwind_state = state.clone();
                        self.apply_callee_modifies(
                            &mut unwind_state,
                            callee_symbol,
                            callee_modifies,
                        );
                        for eot in &edge.ensures_on_throw {
                            let eot_expr = self.lower_callee_clause(
                                eot,
                                &mut unwind_state,
                                &lowered_args,
                                None,
                                Some(&pre_call_fields),
                            );
                            unwind_state
                                .premises
                                .push(coerce_to_bool(eot_expr).simplify());
                        }
                        self.explore_block(edge.target, Some(bb.id), unwind_state);
                    }

                    // 3. Apply `callee_modifies` framing on the normal return path.
                    self.apply_callee_modifies(state, callee_symbol, callee_modifies);

                    // 4. Bind fresh symbolic return value.
                    let call_result_expr = result_binding.as_ref().map(|rb| {
                        let ty = VcType::from_shared(&rb.ty);
                        let fresh = self.fresh_var(&format!("call_{}", rb.ssa_name()), ty);
                        state.ssa_env.insert(rb.ssa_name(), fresh.clone());
                        state.latest_var.insert(rb.name.clone(), fresh.clone());
                        state.safety.uninit_vars.remove(&rb.name);
                        fresh
                    });

                    // 5. Assume callee `ensures` postconditions.
                    for ens in callee_ensures {
                        let ens_expr = self.lower_callee_clause(
                            ens,
                            state,
                            &lowered_args,
                            call_result_expr.as_ref(),
                            Some(&pre_call_fields),
                        );
                        let ens_bool = coerce_to_bool(ens_expr).simplify();
                        if ens_bool != VcExpr::BoolLit(true) {
                            state.premises.push(ens_bool);
                        }
                    }
                }
                CfgStmt::UnsupportedIrConstruct {
                    construct,
                    reason,
                    span,
                } => {
                    self.unsupported.push(UnsupportedVcDiagnostic {
                        block: bb.id,
                        construct: construct.clone(),
                        reason: reason.clone(),
                        span: span.clone(),
                    });
                    return false;
                }
            }
        }
        true
    }

    fn lower_callee_clause(
        &mut self,
        clause: &SharedExpr,
        state: &mut SymState,
        args: &[VcExpr],
        result_val: Option<&VcExpr>,
        pre_call_fields: Option<&BTreeMap<(String, String), VcExpr>>,
    ) -> VcExpr {
        // Collect unbound identifier names appearing in `clause` that are NOT in caller scope
        // so positional formal parameter names (e.g. `x` in `callee(val)`) bind cleanly to `args`.
        let mut clause_idents = Vec::new();
        collect_shared_ident_order(clause, &mut clause_idents);
        let mut unbound_formals = Vec::new();
        for ident in clause_idents {
            if matches!(ident.as_str(), "result" | "self" | "this") {
                continue;
            }
            if ident.starts_with("arg")
                && ident[3..].parse::<usize>().is_ok()
            {
                continue;
            }
            if !state.latest_var.contains_key(&ident)
                && !state.ssa_env.contains_key(&ident)
                && !self.entry_ssa.contains_key(&ident)
                && !unbound_formals.contains(&ident)
            {
                unbound_formals.push(ident);
            }
        }

        // Build temporary overlay state for evaluating the callee clause.
        let mut tmp_state = state.clone();
        for (i, arg) in args.iter().enumerate() {
            tmp_state.latest_var.insert(format!("arg{i}"), arg.clone());
            tmp_state.ssa_env.insert(format!("arg{i}"), arg.clone());
        }
        if unbound_formals.len() == args.len() {
            for (formal, arg) in unbound_formals.iter().zip(args.iter()) {
                tmp_state.latest_var.insert(formal.clone(), arg.clone());
                tmp_state.ssa_env.insert(formal.clone(), arg.clone());
            }
        } else if args.len() == unbound_formals.len() + 1 {
            // Method call where `args[0]` is receiver (`this`) and remaining args are formals.
            for (formal, arg) in unbound_formals.iter().zip(args.iter().skip(1)) {
                tmp_state.latest_var.insert(formal.clone(), arg.clone());
                tmp_state.ssa_env.insert(formal.clone(), arg.clone());
            }
        }

        // Temporarily swap `entry_fields` with `pre_call_fields` so `old(...)` in callee ensures
        // resolves against pre-call memory!
        let saved_entry_fields = pre_call_fields.map(|pcf| {
            let mut merged = self.entry_fields.clone();
            for (k, v) in pcf {
                merged.insert(k.clone(), v.clone());
            }
            std::mem::replace(&mut self.entry_fields, merged)
        });

        let expr = self.lower_expr(clause, &mut tmp_state, true, false, result_val);

        if let Some(orig) = saved_entry_fields {
            self.entry_fields = orig;
        }
        // Propagate any newly discovered initial field/array vars back to caller state.
        for (k, v) in tmp_state.fields {
            state.fields.entry(k).or_insert(v);
        }
        for (k, v) in tmp_state.arrays {
            state.arrays.entry(k).or_insert(v);
        }
        expr
    }

    fn apply_callee_modifies(
        &mut self,
        state: &mut SymState,
        callee_symbol: &str,
        modifies: &[ModifiesTarget],
    ) {
        if modifies.is_empty()
            || modifies
                .iter()
                .all(|m| matches!(m, ModifiesTarget::Nothing))
        {
            return;
        }
        for target in modifies {
            match target {
                ModifiesTarget::Nothing => {}
                ModifiesTarget::Variable { name } => {
                    let canon = if name == "this" { "self" } else { name.as_str() };
                    // Havoc the variable itself and any fields rooted at it.
                    if let Some(prev) = state.latest_var.get(canon).cloned() {
                        let fresh = self.fresh_var(&format!("mod_{callee_symbol}_{canon}"), prev.ty());
                        state.latest_var.insert(canon.to_string(), fresh.clone());
                        state.ssa_env.insert(canon.to_string(), fresh);
                    }
                    let matching_fields: Vec<(String, String, VcType)> = state
                        .fields
                        .iter()
                        .filter(|((b, _), _)| b == canon)
                        .map(|((b, f), e)| (b.clone(), f.clone(), e.ty()))
                        .collect();
                    for (b, f, ty) in matching_fields {
                        let fresh = self.fresh_var(&format!("mod_{b}_{f}"), ty);
                        state.fields.insert((b.clone(), f.clone()), fresh);
                        state.written_fields.insert((b, f));
                    }
                }
                ModifiesTarget::Field { base, field } => {
                    let canon = canonical_base_name(base);
                    let ty = state
                        .fields
                        .get(&(canon.clone(), field.clone()))
                        .map(VcExpr::ty)
                        .unwrap_or_else(VcType::math_int);
                    let _ = self.initial_field_var(&canon, field, ty.clone());
                    let fresh = self.fresh_var(&format!("mod_{canon}_{field}"), ty);
                    state.fields.insert((canon.clone(), field.clone()), fresh);
                    state.written_fields.insert((canon, field.clone()));
                }
                ModifiesTarget::Index { base, index } => {
                    let canon = canonical_base_name(base);
                    let elem_ty = state
                        .arrays
                        .get(&canon)
                        .and_then(|e| match e.ty() {
                            VcType::Array { elem } => Some(*elem),
                            _ => None,
                        })
                        .unwrap_or_else(VcType::math_int);
                    let arr = self.read_array(state, &canon, elem_ty.clone());
                    let idx = self.lower_expr(index, state, true, false, None).simplify();
                    let fresh = self.fresh_var(&format!("mod_elem_{canon}"), elem_ty);
                    let updated = VcExpr::Store {
                        array: Box::new(arr),
                        index: Box::new(idx),
                        value: Box::new(fresh),
                    };
                    state.arrays.insert(canon.clone(), updated);
                    state.written_arrays.insert(canon);
                }
                ModifiesTarget::SliceRange { base, .. } => {
                    let canon = canonical_base_name(base);
                    let elem_ty = state
                        .arrays
                        .get(&canon)
                        .and_then(|e| match e.ty() {
                            VcType::Array { elem } => Some(*elem),
                            _ => None,
                        })
                        .unwrap_or_else(VcType::math_int);
                    let fresh = self.fresh_var(
                        &format!("mod_slice_{canon}"),
                        VcType::Array {
                            elem: Box::new(elem_ty),
                        },
                    );
                    state.arrays.insert(canon.clone(), fresh);
                    state.written_arrays.insert(canon);
                }
                ModifiesTarget::Deref { pointer } => {
                    let canon = canonical_base_name(pointer);
                    let ty = state
                        .fields
                        .get(&(canon.clone(), "*deref".to_string()))
                        .map(VcExpr::ty)
                        .unwrap_or_else(VcType::math_int);
                    let fresh = self.fresh_var(&format!("mod_deref_{canon}"), ty);
                    state
                        .fields
                        .insert((canon.clone(), "*deref".to_string()), fresh);
                    state.written_fields.insert((canon, "*deref".to_string()));
                }
            }
        }
    }

    fn execute_terminator(&mut self, bb: &BasicBlock, mut state: SymState) {
        match &bb.terminator {
            CfgTerminator::Return { value, span } => {
                if let Some(v) = value.as_ref() {
                    self.check_expr_safety(v, span.as_ref(), bb.id, &mut state);
                }
                let ret_val = value
                    .as_ref()
                    .map(|v| self.lower_expr(v, &mut state, false, false, None).simplify());

                if self.options.implicit_safety.enabled {
                    let safety_opts = self.options.implicit_safety.clone();
                    let meta = self.safety_meta.clone();
                    let safety_snap = state.safety.clone();
                    let mut pending = Vec::new();
                    check_normal_exit_safety(
                        bb.id,
                        span.as_ref(),
                        ret_val.as_ref(),
                        &safety_opts,
                        &meta,
                        &safety_snap,
                        |fname, ty| self.read_field(&mut state, "self", fname, ty),
                        &mut pending,
                    );
                    self.emit_pending_safety_vcs(&state, pending, ret_val.as_ref());
                }

                for (ei, ens) in self.cfg.contract.ensures.iter().enumerate() {
                    let ens_expr =
                        self.lower_expr(ens, &mut state, true, false, ret_val.as_ref());
                    let ens_bool = coerce_to_bool(ens_expr).simplify();
                    self.emit_vc(
                        VcKind::Postcondition,
                        format!("postcondition #{ei} at normal return in {}", bb.id),
                        format!("{ens_bool}"),
                        span.clone(),
                        &state,
                        &[],
                        ens_bool,
                        ret_val.as_ref(),
                    );
                }

                for (ii, inv) in self.cfg.contract.invariants.iter().enumerate() {
                    let inv_expr =
                        self.lower_expr(inv, &mut state, true, false, ret_val.as_ref());
                    let inv_bool = coerce_to_bool(inv_expr).simplify();
                    self.emit_vc(
                        VcKind::Postcondition,
                        format!("class/object invariant #{ii} at normal return in {}", bb.id),
                        format!("{inv_bool}"),
                        span.clone(),
                        &state,
                        &[],
                        inv_bool,
                        ret_val.as_ref(),
                    );
                }

                if self.options.check_modifies_frame && !self.cfg.contract.modifies.is_empty() {
                    self.emit_modifies_frame_vcs(
                        bb.id,
                        "normal return",
                        span.clone(),
                        &state,
                        ret_val.as_ref(),
                    );
                }

                self.paths_explored += 1;
            }
            CfgTerminator::Goto { target, .. } => {
                self.explore_block(*target, Some(bb.id), state);
            }
            CfgTerminator::Branch {
                condition,
                then_block,
                else_block,
                span,
            } => {
                self.check_expr_safety(condition, span.as_ref(), bb.id, &mut state);
                let cond =
                    coerce_to_bool(self.lower_expr(condition, &mut state, false, false, None))
                        .simplify();
                match cond {
                    VcExpr::BoolLit(true) => {
                        self.explore_block(*then_block, Some(bb.id), state);
                    }
                    VcExpr::BoolLit(false) => {
                        self.explore_block(*else_block, Some(bb.id), state);
                    }
                    _ => {
                        let mut then_state = state.clone();
                        then_state.premises.push(cond.clone());
                        self.explore_block(*then_block, Some(bb.id), then_state);

                        let mut else_state = state;
                        else_state.premises.push(VcExpr::not(cond).simplify());
                        self.explore_block(*else_block, Some(bb.id), else_state);
                    }
                }
            }
            CfgTerminator::Switch {
                scrutinee,
                cases,
                default_block,
                span,
            } => {
                self.check_expr_safety(scrutinee, span.as_ref(), bb.id, &mut state);
                let scrut = self
                    .lower_expr(scrutinee, &mut state, false, false, None)
                    .simplify();

                if self.options.implicit_safety.enabled {
                    let safety_opts = self.options.implicit_safety.clone();
                    let meta = self.safety_meta.clone();
                    let mut pending = Vec::new();
                    check_enum_switch_safety(bb.id, &scrut, &safety_opts, &meta, &mut pending);
                    self.emit_pending_safety_vcs(&state, pending, None);
                }

                // Group cases sharing a target block into a single disjunction.
                let mut target_values: BTreeMap<BlockId, Vec<i128>> = BTreeMap::new();
                let mut all_vals = Vec::new();
                for case in cases {
                    target_values
                        .entry(case.target)
                        .or_default()
                        .push(case.value);
                    all_vals.push(case.value);
                }

                if let Some(const_scrut) = scrut.as_int_lit() {
                    let chosen = cases
                        .iter()
                        .find(|c| c.value == const_scrut)
                        .map(|c| c.target)
                        .unwrap_or(*default_block);
                    self.explore_block(chosen, Some(bb.id), state);
                    return;
                }

                for (target, vals) in target_values {
                    let cond = VcExpr::or(
                        vals.into_iter()
                            .map(|v| VcExpr::cmp(CmpOp::Eq, scrut.clone(), VcExpr::int_lit(v)))
                            .collect(),
                    )
                    .simplify();
                    let mut case_state = state.clone();
                    case_state.premises.push(cond);
                    self.explore_block(target, Some(bb.id), case_state);
                }

                let mut def_state = state;
                for v in all_vals {
                    def_state
                        .premises
                        .push(VcExpr::cmp(CmpOp::Ne, scrut.clone(), VcExpr::int_lit(v)));
                }
                self.explore_block(*default_block, Some(bb.id), def_state);
            }
            CfgTerminator::Throw { unwind, span, .. } => {
                if let Some(edge) = unwind {
                    self.explore_block(edge.target, Some(bb.id), state);
                } else {
                    self.emit_unwind_exit_vcs(bb.id, span.clone(), &mut state);
                }
            }
            CfgTerminator::Unwind { span, .. } => {
                self.emit_unwind_exit_vcs(bb.id, span.clone(), &mut state);
            }
            CfgTerminator::Unreachable { .. } => {
                self.paths_explored += 1;
            }
        }
    }

    fn emit_unwind_exit_vcs(
        &mut self,
        block_id: BlockId,
        span: Option<SourceSpan>,
        state: &mut SymState,
    ) {
        for (ei, eot) in self.cfg.contract.ensures_on_throw.iter().enumerate() {
            let eot_expr = self.lower_expr(eot, state, true, false, None);
            let eot_bool = coerce_to_bool(eot_expr).simplify();
            self.emit_vc(
                VcKind::ExceptionalPostcondition,
                format!("ensures_on_throw #{ei} at unwind exit in {block_id}"),
                format!("{eot_bool}"),
                span.clone(),
                state,
                &[],
                eot_bool,
                None,
            );
        }

        // VC-5: Check class/object invariants on BOTH normal AND exception-throw exits!
        if self.options.implicit_safety.exception_and_invariants_active() {
            for (ii, inv) in self.cfg.contract.invariants.iter().enumerate() {
                let inv_expr = self.lower_expr(inv, state, true, false, None);
                let inv_bool = coerce_to_bool(inv_expr).simplify();
                let tag = ImplicitSafetyCategory::ClassInvariantOnThrow.tag();
                self.emit_vc(
                    VcKind::ExceptionalPostcondition,
                    format!(
                        "{tag} class/object invariant #{ii} preserved at unwind exit in {block_id}"
                    ),
                    format!("{tag} {inv_bool}"),
                    span.clone(),
                    state,
                    &[],
                    inv_bool,
                    None,
                );
            }
        }

        if self.options.implicit_safety.enabled {
            let safety_opts = self.options.implicit_safety.clone();
            let meta = self.safety_meta.clone();
            let mut pending = Vec::new();
            check_unwind_exit_safety(
                block_id,
                span.as_ref(),
                &safety_opts,
                &meta,
                &mut state.safety,
                &mut pending,
            );
            self.emit_pending_safety_vcs(state, pending, None);
        }

        if self.options.check_modifies_frame && !self.cfg.contract.modifies.is_empty() {
            self.emit_modifies_frame_vcs(block_id, "unwind exit", span, state, None);
        }

        self.paths_explored += 1;
    }

    fn emit_modifies_frame_vcs(
        &mut self,
        block_id: BlockId,
        exit_kind: &str,
        span: Option<SourceSpan>,
        state: &SymState,
        ret_val: Option<&VcExpr>,
    ) {
        for (base, field) in &state.written_fields {
            if field_allowed_by_modifies(base, field, &self.cfg.contract.modifies) {
                continue;
            }
            let Some(cur_expr) = state.fields.get(&(base.clone(), field.clone())) else {
                continue;
            };
            let Some(old_expr) = self.entry_fields.get(&(base.clone(), field.clone())) else {
                continue;
            };
            let eq = VcExpr::cmp(CmpOp::Eq, cur_expr.clone(), old_expr.clone()).simplify();
            self.emit_vc(
                VcKind::ModifiesFrame,
                format!(
                    "unmodified field `{base}.{field}` preserved at {exit_kind} in {block_id}"
                ),
                format!("{base}.{field} == old({base}.{field})"),
                span.clone(),
                state,
                &[],
                eq,
                ret_val,
            );
        }
    }
}

/// Generate all symbolic verification conditions for a validated [`CfgFunction`].
pub fn generate_vcs(
    cfg: &CfgFunction,
    options: &VcGenOptions,
) -> Result<VcGenerationResult, VerifyError> {
    cfg.validate()?;
    let cfg_fingerprint = cfg.compute_fingerprint()?;

    let mut ctx = VcGenContext::new(cfg, options);

    // 1. Compute reachable blocks from `entry_block` and fail-closed on any
    //    `CfgStmt::UnsupportedIrConstruct` in reachable blocks.
    let reachable = compute_reachable_blocks(cfg);
    for bb in &cfg.blocks {
        if !reachable.contains(&bb.id) {
            continue;
        }
        for stmt in &bb.statements {
            if let CfgStmt::UnsupportedIrConstruct {
                construct,
                reason,
                span,
            } = stmt
            {
                ctx.unsupported.push(UnsupportedVcDiagnostic {
                    block: bb.id,
                    construct: construct.clone(),
                    reason: reason.clone(),
                    span: span.clone(),
                });
            }
        }
    }

    if !ctx.unsupported.is_empty() {
        return Ok(VcGenerationResult {
            function_id: cfg.id.clone(),
            symbol: cfg.symbol.clone(),
            cfg_fingerprint,
            vcs: Vec::new(),
            unsupported: ctx.unsupported,
        });
    }

    // 2. Initialize entry symbolic state from parameters and `requires` clauses.
    let mut entry_state = SymState {
        ssa_env: BTreeMap::new(),
        latest_var: BTreeMap::new(),
        fields: BTreeMap::new(),
        written_fields: BTreeSet::new(),
        arrays: BTreeMap::new(),
        written_arrays: BTreeSet::new(),
        array_lens: BTreeMap::new(),
        premises: Vec::new(),
        cfg_path: Vec::new(),
        loop_iters: BTreeMap::new(),
        active_inductive_loops: BTreeMap::new(),
        safety: SafetyPathState {
            has_this_lifetime_guard: ctx.safety_meta.has_lifetime_guard_param,
            ..Default::default()
        },
    };

    // Seed exact static fixed-size array lengths (`T[N]` / `std::array<T, N>`) from VC-3 metadata.
    for (arr_name, &arr_len) in &ctx.safety_meta.known_array_lens {
        let len_lit = VcExpr::machine_lit(i128::from(arr_len), 64, false);
        entry_state.array_lens.insert(arr_name.clone(), len_lit.clone());
        ctx.entry_array_lens.insert(arr_name.clone(), len_lit);
    }

    for param in &cfg.params {
        let vc_ty = VcType::from_shared(&param.ty);
        let var_expr = ctx.declare_var(param.name.clone(), vc_ty);
        entry_state
            .ssa_env
            .insert(param.name.clone(), var_expr.clone());
        entry_state
            .latest_var
            .insert(param.name.clone(), var_expr.clone());
        ctx.entry_ssa.insert(param.name.clone(), var_expr.clone());

        // C++ implicit `this` pointer is guaranteed non-null on entry, and aliases `self`.
        if param.name == "this" {
            entry_state
                .premises
                .push(VcExpr::cmp(CmpOp::Gt, var_expr.clone(), VcExpr::int_lit(0)));
            entry_state.latest_var.insert("self".to_string(), var_expr.clone());
            ctx.entry_ssa.insert("self".to_string(), var_expr);
        }
    }

    // Assume `cfg.contract.requires` on function entry.
    for req in &cfg.contract.requires {
        let req_expr = ctx.lower_expr(req, &mut entry_state, true, false, None);
        let req_bool = coerce_to_bool(req_expr).simplify();
        if req_bool != VcExpr::BoolLit(true) {
            entry_state.premises.push(req_bool);
        }
    }

    // Assume function/class `invariants` on entry for non-constructor methods.
    let is_ctor = is_likely_constructor(cfg);
    if !is_ctor {
        for inv in &cfg.contract.invariants {
            let inv_expr = ctx.lower_expr(inv, &mut entry_state, true, false, None);
            let inv_bool = coerce_to_bool(inv_expr).simplify();
            if inv_bool != VcExpr::BoolLit(true) {
                entry_state.premises.push(inv_bool);
            }
        }
    }

    // 3. Explore CFG symbolically starting from `entry_block`.
    ctx.explore_block(cfg.entry_block, None, entry_state);

    Ok(VcGenerationResult {
        function_id: cfg.id.clone(),
        symbol: cfg.symbol.clone(),
        cfg_fingerprint,
        vcs: ctx.vcs,
        unsupported: ctx.unsupported,
    })
}

/// Build a [`contracts_sidecar::ContractEnv`] directly from a lowered [`CfgFunction`],
/// populating all parameters, return type, implicit `self` record (with all fields
/// observed in CFG `FieldLoad`/`FieldStore`/`FieldProject` nodes), and record types.
pub fn build_contract_env_from_cfg(cfg: &CfgFunction) -> ContractEnv {
    let mut env = ContractEnv::new().with_return_type(cfg.return_type.clone());
    let mut self_fields: BTreeMap<String, SharedType> = BTreeMap::new();

    for bb in &cfg.blocks {
        for stmt in &bb.statements {
            match stmt {
                CfgStmt::FieldLoad {
                    target,
                    base,
                    field,
                    ..
                } if canonical_base_name(base) == "self" => {
                    self_fields
                        .entry(field.clone())
                        .or_insert_with(|| target.ty.clone());
                }
                CfgStmt::FieldStore {
                    base, field, value, ..
                } if canonical_base_name(base) == "self" => {
                    self_fields
                        .entry(field.clone())
                        .or_insert_with(|| value.ty().clone());
                }
                _ => {}
            }
        }
    }

    for param in &cfg.params {
        env = env.with_var(param.name.clone(), param.ty.clone());
        if param.name == "this" {
            let rec_ty = match &param.ty {
                SharedType::Pointer {
                    pointee: Some(inner),
                    ..
                }
                | SharedType::Reference {
                    referent: Some(inner),
                    ..
                } => (**inner).clone(),
                other => other.clone(),
            };
            if let SharedType::Record { id, name, .. } = &rec_ty {
                env = env.with_record(RecordInfo {
                    id: id.clone(),
                    name: name.clone(),
                    fields: self_fields.clone(),
                    methods: BTreeMap::new(),
                });
            }
            env = env.with_var("self", rec_ty);
        }
    }

    env
}

/// Parse a sidecar [`TargetBlock`] using VC-2's general contract expression parser
/// (`contracts_sidecar::contract_expr`) and attach the resulting typed [`CfgContract`]
/// to `cfg`. Returns exact parse diagnostics if any clause fails to parse/typecheck.
pub fn parse_sidecar_contract_for_cfg(
    cfg: &CfgFunction,
    target: &TargetBlock,
    extra_env: Option<ContractEnv>,
) -> Result<CfgContract, Vec<String>> {
    let mut env = extra_env.unwrap_or_else(|| build_contract_env_from_cfg(cfg));
    env.file = Some(cfg.source.begin.file.clone());

    let mut errors = Vec::new();
    let mut contract = CfgContract::default();

    for req in target.requires() {
        let local_env = env.clone().with_location(env.file.clone(), req.line, 1);
        match parse_contract_expr(&req.text, ClausePhase::Requires, &local_env) {
            Ok(expr) => contract.requires.push(expr),
            Err(e) => errors.push(format!("//@ requires (line {}): {e}", req.line)),
        }
    }
    for ens in target.ensures() {
        let local_env = env.clone().with_location(env.file.clone(), ens.line, 1);
        match parse_contract_expr(&ens.text, ClausePhase::Ensures, &local_env) {
            Ok(expr) => contract.ensures.push(expr),
            Err(e) => errors.push(format!("//@ ensures (line {}): {e}", ens.line)),
        }
    }
    for eot in target.ensures_on_throw() {
        let local_env = env.clone().with_location(env.file.clone(), eot.line, 1);
        match parse_contract_expr(&eot.text, ClausePhase::EnsuresOnThrow, &local_env) {
            Ok(expr) => contract.ensures_on_throw.push(expr),
            Err(e) => errors.push(format!("//@ ensures_on_throw (line {}): {e}", eot.line)),
        }
    }
    for inv in target.invariants() {
        let local_env = env.clone().with_location(env.file.clone(), inv.line, 1);
        match parse_contract_expr(&inv.text, ClausePhase::Invariant, &local_env) {
            Ok(expr) => contract.invariants.push(expr),
            Err(e) => errors.push(format!("//@ invariant (line {}): {e}", inv.line)),
        }
    }
    for modif in target.modifies() {
        let local_env = env.clone().with_location(env.file.clone(), modif.line, 1);
        match parse_modifies_clause(&modif.text, &local_env) {
            Ok(targets) => contract.modifies.extend(targets),
            Err(e) => errors.push(format!("//@ modifies (line {}): {e}", modif.line)),
        }
    }

    contract.allows_wrap = target.allows_wrap;

    if errors.is_empty() {
        Ok(contract)
    } else {
        Err(errors)
    }
}

fn compute_reachable_blocks(cfg: &CfgFunction) -> BTreeSet<BlockId> {
    let block_map: BTreeMap<BlockId, &BasicBlock> = cfg.blocks.iter().map(|b| (b.id, b)).collect();
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(cfg.entry_block);
    queue.push_back(cfg.entry_block);
    while let Some(id) = queue.pop_front() {
        if let Some(bb) = block_map.get(&id) {
            for succ in bb.successors() {
                if visited.insert(succ) {
                    queue.push_back(succ);
                }
            }
        }
    }
    visited
}

fn is_likely_constructor(cfg: &CfgFunction) -> bool {
    if !matches!(cfg.return_type, SharedType::Void { .. }) {
        return false;
    }
    if let Some((prefix, last)) = cfg.symbol.rsplit_once("::") {
        let owner = prefix.rsplit("::").next().unwrap_or(prefix);
        return owner == last;
    }
    false
}

fn strip_ssa_suffix_vcgen(name: &str) -> String {
    if let Some((base, suffix)) = name.rsplit_once('_') {
        if !base.is_empty() && !suffix.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
            return base.to_string();
        }
    }
    name.to_string()
}

fn canonical_base_name(expr: &SharedExpr) -> String {
    match expr {
        SharedExpr::Parameter { name, .. } => {
            if name == "this" || name == "self" {
                "self".to_string()
            } else {
                strip_ssa_suffix_vcgen(name)
            }
        }
        SharedExpr::Deref { pointer, .. } => canonical_base_name(pointer),
        SharedExpr::FieldProject {
            receiver, field, ..
        } => format!("{}.{field}", canonical_base_name(receiver)),
        SharedExpr::Convert { operand, .. } => canonical_base_name(operand),
        SharedExpr::Old { expr, .. } => canonical_base_name(expr),
        SharedExpr::Call {
            target_id, args, ..
        } if target_id == "cpp::addr_of" && !args.is_empty() => canonical_base_name(&args[0]),
        _ => "obj".to_string(),
    }
}

fn field_allowed_by_modifies(base: &str, field: &str, modifies: &[ModifiesTarget]) -> bool {
    for m in modifies {
        match m {
            ModifiesTarget::Nothing => {}
            ModifiesTarget::Variable { name } => {
                let canon = if name == "this" { "self" } else { name.as_str() };
                if canon == base {
                    return true;
                }
            }
            ModifiesTarget::Field {
                base: m_base,
                field: m_field,
            } => {
                if canonical_base_name(m_base) == base && m_field == field {
                    return true;
                }
            }
            ModifiesTarget::Deref { pointer } => {
                if canonical_base_name(pointer) == base && field == "*deref" {
                    return true;
                }
            }
            ModifiesTarget::Index { .. } | ModifiesTarget::SliceRange { .. } => {}
        }
    }
    false
}

pub(crate) fn lower_literal(value: &Value, ty: &SharedType) -> VcExpr {
    match value {
        Value::Bool(b) => VcExpr::BoolLit(*b),
        Value::Null => VcExpr::NullLit,
        Value::Number(n) => {
            let v = n
                .as_i64()
                .map(i128::from)
                .or_else(|| n.as_u64().map(i128::from))
                .or_else(|| n.to_string().parse::<i128>().ok())
                .unwrap_or(0);
            match ty {
                SharedType::Bool { .. } => VcExpr::BoolLit(v != 0),
                SharedType::Integer { bits, signed, .. } => VcExpr::machine_lit(v, *bits, *signed),
                SharedType::Pointer { .. } => {
                    if v == 0 {
                        VcExpr::NullLit
                    } else {
                        VcExpr::int_lit(v)
                    }
                }
                _ => VcExpr::int_lit(v),
            }
        }
        Value::String(s) => {
            if let Ok(v) = s.parse::<i128>() {
                match ty {
                    SharedType::Integer { bits, signed, .. } => {
                        VcExpr::machine_lit(v, *bits, *signed)
                    }
                    _ => VcExpr::int_lit(v),
                }
            } else {
                VcExpr::UninterpretedCall {
                    name: format!("lit_str:{s}"),
                    args: Vec::new(),
                    ty: VcType::from_shared(ty),
                }
            }
        }
        _ => VcExpr::int_lit(0),
    }
}

fn coerce_to_bool(expr: VcExpr) -> VcExpr {
    if expr.ty().is_bool() {
        return expr;
    }
    if let Some(v) = expr.as_int_lit() {
        return VcExpr::BoolLit(v != 0);
    }
    VcExpr::cmp(CmpOp::Ne, expr, VcExpr::int_lit(0))
}

fn sizeof_shared_type(ty: &SharedType) -> u64 {
    match ty {
        SharedType::Bool { .. } => 1,
        SharedType::Integer { bits, .. } => u64::from(*bits) / 8,
        SharedType::Pointer { .. } | SharedType::Reference { .. } => 8,
        SharedType::AsyncState { .. } => 4,
        _ => 8,
    }
}

fn collect_shared_ident_order(expr: &SharedExpr, out: &mut Vec<String>) {
    match expr {
        SharedExpr::Parameter { name, .. } => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        SharedExpr::Literal { .. } | SharedExpr::Result { .. } | SharedExpr::SizeOf { .. } => {}
        SharedExpr::Unary { operand, .. }
        | SharedExpr::Convert { operand, .. }
        | SharedExpr::Fits { value: operand, .. }
        | SharedExpr::Old { expr: operand, .. }
        | SharedExpr::Deref {
            pointer: operand, ..
        }
        | SharedExpr::SliceLen { expr: operand, .. } => {
            collect_shared_ident_order(operand, out);
        }
        SharedExpr::Binary { left, right, .. }
        | SharedExpr::BinaryFits { left, right, .. }
        | SharedExpr::Implies {
            antecedent: left,
            consequent: right,
            ..
        }
        | SharedExpr::Guard {
            condition: left,
            body: right,
            ..
        }
        | SharedExpr::Index {
            base: left,
            index: right,
            ..
        }
        | SharedExpr::CursorSplit {
            buffer: left,
            offset: right,
            ..
        } => {
            collect_shared_ident_order(left, out);
            collect_shared_ident_order(right, out);
        }
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => {
            collect_shared_ident_order(condition, out);
            collect_shared_ident_order(then_expr, out);
            collect_shared_ident_order(else_expr, out);
        }
        SharedExpr::FieldProject { receiver, .. } => {
            collect_shared_ident_order(receiver, out);
        }
        SharedExpr::StructUpdate { base, value, .. } => {
            collect_shared_ident_order(base, out);
            collect_shared_ident_order(value, out);
        }
        SharedExpr::Call { args, .. } => {
            for a in args {
                collect_shared_ident_order(a, out);
            }
        }
        SharedExpr::CollectionOp { receiver, args, .. } => {
            collect_shared_ident_order(receiver, out);
            for a in args {
                collect_shared_ident_order(a, out);
            }
        }
        SharedExpr::AsyncTransition { guard, .. } => {
            if let Some(g) = guard {
                collect_shared_ident_order(g, out);
            }
        }
        SharedExpr::Forall {
            lower, upper, body, ..
        }
        | SharedExpr::Exists {
            lower, upper, body, ..
        } => {
            collect_shared_ident_order(lower, out);
            collect_shared_ident_order(upper, out);
            collect_shared_ident_order(body, out);
        }
    }
}

#[derive(Debug, Clone, Copy, Ord, PartialOrd, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
pub(crate) enum ExpectationRole {
    Reachable,
    NonVacuous,
    Consistent,
    Domain,
    Implication,
}

impl ExpectationRole {
    pub(crate) fn is_witness(self) -> bool {
        matches!(self, Self::Reachable | Self::NonVacuous | Self::Consistent)
    }
}

/// Lower the specification in a fresh symbolic state. In particular, no facts
/// about the implementation or its return expression enter the implication.
pub(crate) fn expectation_conditions(
    cfg: &CfgFunction,
    e: &contracts_schema::expectations::Expectation,
) -> Result<Vec<(ExpectationRole, VerificationCondition)>, crate::expectations::ScalarError> {
    use crate::expectations::ScalarError;
    let scalar = |ty: &SharedType| {
        matches!(
            ty,
            SharedType::Bool { .. } | SharedType::Integer { bits: 1..=64, .. }
        )
    };
    if cfg.contract.ensures.is_empty()
        || !cfg.contract.invariants.is_empty()
        || !cfg.contract.ensures_on_throw.is_empty()
        || !matches!(cfg.contract.modifies.as_slice(), [] | [ModifiesTarget::Nothing])
        || !scalar(&cfg.return_type)
        || !cfg.params.iter().all(|p| scalar(&p.ty))
    {
        return Err(ScalarError::Unsupported(
            "requires a scalar contract with a normal result".into(),
        ));
    }
    let env = build_contract_env_from_cfg(cfg);
    let parse = |text: &str, phase| {
        let expr = parse_contract_expr(text, phase, &env).map_err(|err| err.to_string())?;
        if !matches!(expr.ty(), SharedType::Bool { .. }) {
            return Err("predicate must be boolean".to_string());
        }
        Ok(expr)
    };
    let options = VcGenOptions::default();
    let mut ctx = VcGenContext::new(cfg, &options);
    let mut state = SymState {
        ssa_env: Default::default(),
        latest_var: Default::default(),
        fields: Default::default(),
        written_fields: Default::default(),
        arrays: Default::default(),
        written_arrays: Default::default(),
        array_lens: Default::default(),
        premises: vec![],
        cfg_path: vec![cfg.entry_block],
        loop_iters: Default::default(),
        active_inductive_loops: Default::default(),
        safety: Default::default(),
    };
    for p in &cfg.params {
        let v = ctx.declare_var(p.name.clone(), VcType::from_shared(&p.ty));
        ctx.entry_ssa.insert(p.name.clone(), v);
    }
    let result = ctx.declare_var("result".into(), VcType::from_shared(&cfg.return_type));
    for a in e.assumptions.iter().chain([&e.trigger]) {
        let expr = parse(a, ClausePhase::Requires)?;
        let v = ctx.lower_expr(&expr, &mut state, true, false, None);
        state.premises.push(v);
    }
    let requires = VcExpr::and(
        cfg.contract
            .requires
            .iter()
            .map(|x| ctx.lower_expr(x, &mut state, true, false, None))
            .collect(),
    );
    let ensures = VcExpr::and(
        cfg.contract
            .ensures
            .iter()
            .map(|x| ctx.lower_expr(x, &mut state, true, false, Some(&result)))
            .collect(),
    );
    let property = parse(&e.property, ClausePhase::Ensures)?;
    let goal = ctx.lower_expr(&property, &mut state, true, false, Some(&result));
    if !ctx.unsupported.is_empty() {
        return Err(ScalarError::Unsupported(
            "unsupported specification expression".into(),
        ));
    }
    // A model refuting false witnesses a feasible trigger. A model refuting
    // the property without the postcondition rules out tautological goals.
    use ExpectationRole::*;
    let mut conditions = Vec::new();
    let mut emit = |role, state: &SymState, goal| -> Result<(), ScalarError> {
        let (kind, label) = match role {
            Reachable => (VcKind::Assertion, "reachable"),
            NonVacuous => (VcKind::Assertion, "non-vacuous"),
            Consistent => (VcKind::Assertion, "consistent"),
            Domain => (VcKind::Assertion, "domain"),
            Implication => (VcKind::Postcondition, "implication"),
        };
        let clause = if role == Implication {
            e.property.clone()
        } else {
            label.into()
        };
        ctx.emit_vc(kind, label.into(), clause, None, state, &[], goal, None);
        if let Some(issue) = ctx.unsupported.first() {
            return Err(ScalarError::Unsupported(issue.reason.clone()));
        }
        let vc = ctx
            .vcs
            .pop()
            .ok_or_else(|| ScalarError::Invalid("missing expectation condition".into()))?;
        conditions.push((role, vc));
        Ok(())
    };
    emit(Reachable, &state, VcExpr::BoolLit(false))?;
    emit(NonVacuous, &state, goal.clone())?;
    emit(Domain, &state, requires.clone())?;
    state.premises.extend([requires, ensures]);
    emit(Consistent, &state, VcExpr::BoolLit(false))?;
    emit(Implication, &state, goal)?;
    if !ctx.vcs.is_empty() {
        return Err(ScalarError::Unsupported(
            "additional specification obligations".into(),
        ));
    }
    Ok(conditions)
}
