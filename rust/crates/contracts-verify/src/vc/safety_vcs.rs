//! Automatic implicit C++ language-safety & async-lifecycle Verification Condition (VC)
//! generation directly inside the VC engine (Issue #634 / VC-5).
//!
//! Strictly generic and repository-agnostic: operates solely on validated
//! [`contracts_ir::CfgFunction`] graphs and Clang-extracted CFG metadata attributes
//! emitted by VC-3 (`contracts-frontend-cpp`).
//!
//! Covers all 5 implicit safety obligation families:
//! 1. **Arithmetic safety**: unsigned subtraction underflow (unless `//@ allows_wrap`),
//!    signed integer overflow UB (`+`, `-`, `*`, `/`, `%`, unary `-`, shifts),
//!    allocation multiplication & `align_up` overflow, unguarded narrowing conversions,
//!    loop-progress rounding termination, wrap-safe unsigned loops, and retry error exits.
//! 2. **Memory, buffer & initialization safety**: `SliceCopy` (`memcpy`/`memmove`) bounds
//!    against known `dst`/`src` lengths, `IndexLoad`/`IndexStore` bounds when length is
//!    known, non-null pointer dereference (`Deref` / `ptr->field`), path-sensitive definite
//!    initialization of locals, C-string NUL-termination, and returned byte-slice init.
//! 3. **Exception-safety framing & invariants**: class invariants on BOTH normal and
//!    exception-unwind exits, zero escaping exceptions from `noexcept` / `extern "C"` /
//!    async-error-callback functions, non-RAII holder leak detection on error/unwind paths,
//!    and moved-from / throwing-move invariant preservation.
//! 4. **Async object-lifecycle, move-stability & exclusivity**: dangling `[&]` / movable
//!    `this` captures escaping into continuations or surviving across `co_await`, container
//!    reallocation invalidating held references/iterators, destructor pending-op / active
//!    subscriber preconditions, and non-overlapping async operation exclusivity.
//! 5. **Fail-closed assertions, enums & atomics**: mandatory `assert(cond)` verification,
//!    exhaustive fail-closed enum switch handling, `std::atomic` acquire/release pairing,
//!    and strict-aliasing pointer type-punning checks.

use contracts_frontend_cpp::{
    AliasingCastRecord, AtomicOpRecord, CoawaitSiteRecord, ContainerMutationRecord,
    LambdaCaptureRecord, RefBindingRecord, SwitchEnumRecord, UninitLocalRecord,
};
use contracts_ir::{
    ArithmeticDomain, BasicBlock, BlockId, CfgFunction, CfgStmt, CfgTerminator, LoopHeader,
    OverflowMode, SharedExpr, SharedType, SourceSpan,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::vc::expr::{int_bounds, ArithOp, CmpOp, VcExpr, VcType};
use crate::vc::vcgen::{VcKind, VerificationCondition};

/// Granular configuration for automatic VC-5 implicit C++ safety & async-lifecycle VCs.
///
/// Enabled by default for all C++ CFG verifications.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplicitSafetyOptions {
    /// Master switch for automatic implicit safety VC emission (default: `true`).
    pub enabled: bool,
    /// Category 1: unsigned underflow, signed overflow/neg/shift/div-min, allocation
    /// multiply/add overflow, narrowing casts, rounding progress, wrap-safe loops, retry exits.
    pub check_arithmetic: bool,
    /// Category 2: buffer copy bounds, known-length indexing bounds, pointer non-null
    /// dereference, path-sensitive definite initialization, NUL-termination, slice init.
    pub check_memory_and_init: bool,
    /// Category 3: class invariants on unwind exits, `noexcept`/`extern "C"` containment,
    /// RAII/holder leak checks, moved-from / throwing-move invariants.
    pub check_exception_and_invariants: bool,
    /// Category 4: dangling `[&]` / movable-`this` escape & cross-`co_await` survival,
    /// container reallocation invalidation, destructor pending-op checks, async exclusivity.
    pub check_async_lifecycle: bool,
    /// Category 5: exhaustive fail-closed enum switches, `std::atomic` acquire/release
    /// pairing, and strict-aliasing pointer cast checks.
    pub check_assert_enum_atomic: bool,
}

impl Default for ImplicitSafetyOptions {
    fn default() -> Self {
        Self {
            enabled: true,
            check_arithmetic: true,
            check_memory_and_init: true,
            check_exception_and_invariants: true,
            check_async_lifecycle: true,
            check_assert_enum_atomic: true,
        }
    }
}

impl ImplicitSafetyOptions {
    /// Disable all automatic VC-5 implicit safety checks (retains only explicit contract VCs).
    pub fn disabled() -> Self {
        Self {
            enabled: false,
            check_arithmetic: false,
            check_memory_and_init: false,
            check_exception_and_invariants: false,
            check_async_lifecycle: false,
            check_assert_enum_atomic: false,
        }
    }

    pub fn arithmetic_active(&self) -> bool {
        self.enabled && self.check_arithmetic
    }

    pub fn memory_and_init_active(&self) -> bool {
        self.enabled && self.check_memory_and_init
    }

    pub fn exception_and_invariants_active(&self) -> bool {
        self.enabled && self.check_exception_and_invariants
    }

    pub fn async_lifecycle_active(&self) -> bool {
        self.enabled && self.check_async_lifecycle
    }

    pub fn assert_enum_atomic_active(&self) -> bool {
        self.enabled && self.check_assert_enum_atomic
    }
}

/// Fine-grained taxonomy of automatic VC-5 implicit safety obligations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ImplicitSafetyCategory {
    UnsignedUnderflow,
    SignedOverflow,
    AllocMulOverflow,
    NarrowingConversion,
    RoundingProgress,
    WrapSafeLoop,
    RetryErrorExit,
    BufferBounds,
    NullDereference,
    DefiniteInit,
    NulTermination,
    SliceInit,
    NoexceptContainment,
    RaiiLeak,
    ClassInvariantOnThrow,
    MovedFromInvariant,
    AsyncCaptureEscape,
    ContainerInvalidation,
    DestructorPendingOp,
    AsyncExclusivity,
    EnumExhaustive,
    AtomicOrdering,
    StrictAliasing,
}

impl ImplicitSafetyCategory {
    pub const fn tag(self) -> &'static str {
        match self {
            Self::UnsignedUnderflow => "[vc5:unsigned-underflow]",
            Self::SignedOverflow => "[vc5:signed-overflow]",
            Self::AllocMulOverflow => "[vc5:alloc-mul-overflow]",
            Self::NarrowingConversion => "[vc5:narrowing-conversion]",
            Self::RoundingProgress => "[vc5:rounding-progress]",
            Self::WrapSafeLoop => "[vc5:wrap-safe-loop]",
            Self::RetryErrorExit => "[vc5:retry-error-exit]",
            Self::BufferBounds => "[vc5:buffer-bounds]",
            Self::NullDereference => "[vc5:null-deref]",
            Self::DefiniteInit => "[vc5:definite-init]",
            Self::NulTermination => "[vc5:nul-termination]",
            Self::SliceInit => "[vc5:slice-init]",
            Self::NoexceptContainment => "[vc5:noexcept-containment]",
            Self::RaiiLeak => "[vc5:raii-leak]",
            Self::ClassInvariantOnThrow => "[vc5:class-invariant-throw]",
            Self::MovedFromInvariant => "[vc5:moved-from-invariant]",
            Self::AsyncCaptureEscape => "[vc5:async-capture-escape]",
            Self::ContainerInvalidation => "[vc5:container-invalidation]",
            Self::DestructorPendingOp => "[vc5:dtor-pending-op]",
            Self::AsyncExclusivity => "[vc5:async-exclusivity]",
            Self::EnumExhaustive => "[vc5:enum-exhaustive]",
            Self::AtomicOrdering => "[vc5:atomic-ordering]",
            Self::StrictAliasing => "[vc5:strict-aliasing]",
        }
    }

    pub const ALL: &'static [Self] = &[
        Self::UnsignedUnderflow,
        Self::SignedOverflow,
        Self::AllocMulOverflow,
        Self::NarrowingConversion,
        Self::RoundingProgress,
        Self::WrapSafeLoop,
        Self::RetryErrorExit,
        Self::BufferBounds,
        Self::NullDereference,
        Self::DefiniteInit,
        Self::NulTermination,
        Self::SliceInit,
        Self::NoexceptContainment,
        Self::RaiiLeak,
        Self::ClassInvariantOnThrow,
        Self::MovedFromInvariant,
        Self::AsyncCaptureEscape,
        Self::ContainerInvalidation,
        Self::DestructorPendingOp,
        Self::AsyncExclusivity,
        Self::EnumExhaustive,
        Self::AtomicOrdering,
        Self::StrictAliasing,
    ];
}

/// Identify the VC-5 [`ImplicitSafetyCategory`] of a generated [`VerificationCondition`], if any.
pub fn classify_safety_vc(vc: &VerificationCondition) -> Option<ImplicitSafetyCategory> {
    ImplicitSafetyCategory::ALL
        .iter()
        .find(|&&cat| vc.description.contains(cat.tag()) || vc.clause_text.contains(cat.tag()))
        .copied()
}

/// Structured VC-5 metadata extracted once per [`CfgFunction`] from VC-3 attributes
/// and function signatures.
#[derive(Debug, Clone, Default)]
pub(crate) struct SafetyCfgMeta {
    pub is_noexcept: bool,
    pub is_extern_c: bool,
    pub is_async_error_callback: bool,
    pub function_kind: String,
    pub allows_wrap: bool,
    pub record_fields: BTreeMap<String, String>,
    pub uninit_ssa_to_var: BTreeMap<String, String>,
    pub known_array_lens: BTreeMap<String, u64>,
    pub contract_bounded_arrays: BTreeSet<String>,
    pub enum_switches: BTreeMap<BlockId, SwitchEnumRecord>,
    pub atomic_ops_by_site: BTreeMap<(BlockId, usize), AtomicOpRecord>,
    pub lambda_captures_by_site: BTreeMap<(BlockId, usize), LambdaCaptureRecord>,
    pub coawait_sites_by_site: BTreeMap<(BlockId, usize), CoawaitSiteRecord>,
    pub ref_bindings_by_site: BTreeMap<(BlockId, usize), RefBindingRecord>,
    pub container_mutations_by_site: BTreeMap<(BlockId, usize), ContainerMutationRecord>,
    pub aliasing_casts_by_site: BTreeMap<(BlockId, usize), AliasingCastRecord>,
    pub raii_locals: BTreeSet<String>,
    pub pointer_params: BTreeSet<String>,
    pub rvalue_ref_param: Option<String>,
    pub has_lifetime_guard_param: bool,
}

impl SafetyCfgMeta {
    pub fn from_cfg(cfg: &CfgFunction) -> Self {
        let attrs = &cfg.metadata.attributes;
        let is_noexcept = attrs.get("cpp.noexcept").is_some_and(|v| v == "true");
        let is_extern_c = attrs.get("cpp.extern_c").is_some_and(|v| v == "true");
        let is_async_error_callback = attrs
            .get("cpp.async_error_callback")
            .is_some_and(|v| v == "true");
        let function_kind = attrs
            .get("cpp.function_kind")
            .cloned()
            .unwrap_or_else(|| "function".to_string());
        let allows_wrap = cfg.contract.allows_wrap;

        let record_fields: BTreeMap<String, String> = attrs
            .get("cpp.record_fields")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();

        let uninit_locals: Vec<UninitLocalRecord> = attrs
            .get("cpp.uninit_locals")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut uninit_ssa_to_var = BTreeMap::new();
        for rec in uninit_locals {
            uninit_ssa_to_var.insert(rec.ssa_name, rec.var_name);
        }

        let known_array_lens: BTreeMap<String, u64> = attrs
            .get("cpp.known_array_lens")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();

        let mut contract_bounded_arrays = BTreeSet::new();
        for p in &cfg.params {
            if matches!(p.ty, SharedType::Collection { .. }) {
                contract_bounded_arrays.insert(p.name.clone());
            }
        }
        for req in &cfg.contract.requires {
            collect_slice_len_bases(req, &mut contract_bounded_arrays);
        }

        let enum_list: Vec<SwitchEnumRecord> = attrs
            .get("cpp.enum_switches")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut enum_switches = BTreeMap::new();
        for rec in enum_list {
            enum_switches.insert(rec.block, rec);
        }

        let atomic_list: Vec<AtomicOpRecord> = attrs
            .get("cpp.atomic_ops")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut atomic_ops_by_site = BTreeMap::new();
        for rec in atomic_list {
            atomic_ops_by_site.insert((rec.block, rec.stmt_index), rec);
        }

        let lambda_list: Vec<LambdaCaptureRecord> = attrs
            .get("cpp.lambda_captures")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut lambda_captures_by_site = BTreeMap::new();
        for rec in lambda_list {
            lambda_captures_by_site.insert((rec.block, rec.stmt_index), rec);
        }

        let coawait_list: Vec<CoawaitSiteRecord> = attrs
            .get("cpp.coawait_sites")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut coawait_sites_by_site = BTreeMap::new();
        for rec in coawait_list {
            coawait_sites_by_site.insert((rec.block, rec.stmt_index), rec);
        }

        let ref_list: Vec<RefBindingRecord> = attrs
            .get("cpp.ref_bindings")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut ref_bindings_by_site = BTreeMap::new();
        for rec in ref_list {
            ref_bindings_by_site.insert((rec.block, rec.stmt_index), rec);
        }

        let mut_list: Vec<ContainerMutationRecord> = attrs
            .get("cpp.container_mutations")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut container_mutations_by_site = BTreeMap::new();
        for rec in mut_list {
            container_mutations_by_site.insert((rec.block, rec.stmt_index), rec);
        }

        let alias_list: Vec<AliasingCastRecord> = attrs
            .get("cpp.aliasing_casts")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let mut aliasing_casts_by_site = BTreeMap::new();
        for rec in alias_list {
            aliasing_casts_by_site.insert((rec.block, rec.stmt_index), rec);
        }

        let raii_list: Vec<String> = attrs
            .get("cpp.raii_locals")
            .and_then(|s| serde_json::from_str(s).ok())
            .unwrap_or_default();
        let raii_locals: BTreeSet<String> = raii_list.into_iter().collect();

        let mut pointer_params = BTreeSet::new();
        let mut rvalue_ref_param = None;
        let mut has_lifetime_guard_param = false;
        for p in &cfg.params {
            if p.name != "this" && matches!(p.ty, SharedType::Pointer { .. }) {
                pointer_params.insert(p.name.clone());
            }
            if p.source_type.trim().ends_with("&&") && rvalue_ref_param.is_none() {
                rvalue_ref_param = Some(p.name.clone());
            }
            let lower_n = p.name.to_ascii_lowercase();
            let lower_t = p.source_type.to_ascii_lowercase();
            if lower_n.contains("guard")
                || lower_n.contains("keep")
                || lower_n.contains("hold")
                || lower_n.contains("alive")
                || lower_n.contains("pin")
                || lower_t.contains("shared_ptr")
                || lower_t.contains("holder")
                || lower_t.contains("keep_alive")
            {
                has_lifetime_guard_param = true;
            }
        }

        Self {
            is_noexcept,
            is_extern_c,
            is_async_error_callback,
            function_kind,
            allows_wrap,
            record_fields,
            uninit_ssa_to_var,
            known_array_lens,
            contract_bounded_arrays,
            enum_switches,
            atomic_ops_by_site,
            lambda_captures_by_site,
            coawait_sites_by_site,
            ref_bindings_by_site,
            container_mutations_by_site,
            aliasing_casts_by_site,
            raii_locals,
            pointer_params,
            rvalue_ref_param,
            has_lifetime_guard_param,
        }
    }

    pub fn requires_no_escaping_exceptions(&self) -> bool {
        self.is_noexcept || self.is_extern_c || self.is_async_error_callback
    }

    pub fn is_dtor(&self) -> bool {
        self.function_kind == "dtor"
    }

    pub fn is_move_op(&self) -> bool {
        matches!(self.function_kind.as_str(), "move_ctor" | "move_assign")
    }

    pub fn has_known_array_len(&self, canon_name: &str) -> bool {
        self.known_array_lens.contains_key(canon_name)
            || self.contract_bounded_arrays.contains(canon_name)
    }
}

/// Path-sensitive VC-5 safety state carried inside `SymState` along each CFG path.
#[derive(Debug, Clone, Default)]
pub(crate) struct SafetyPathState {
    /// Source local variable names currently uninitialized along this CFG path.
    pub uninit_vars: BTreeSet<String>,
    /// SSA variable names carrying an uninitialized value along this CFG path.
    pub uninit_ssa_names: BTreeSet<String>,
    /// Fixed buffers with a proved NUL terminator (`'\0'`) written along this path.
    pub nul_terminated_bufs: BTreeSet<String>,
    /// Bytes written to an output buffer via `SliceCopy` along this path.
    pub written_slice_lens: BTreeMap<String, VcExpr>,
    /// Non-RAII resource/holder handles acquired and not yet released along this path.
    pub acquired_holders: BTreeMap<String, (String, Option<SourceSpan>)>,
    /// Active container element references/iterators (`var_or_ssa -> container_name`).
    pub active_container_refs: BTreeMap<String, String>,
    /// References/iterators invalidated by container reallocation or `co_await`.
    pub invalidated_refs: BTreeMap<String, String>,
    /// Whether this path has already passed a `co_await` suspension point.
    pub saw_coawait: bool,
    /// Whether `this` is explicitly protected by an ownership/lifetime guard on this path.
    pub has_this_lifetime_guard: bool,
    /// Whether a non-atomic memory write occurred since entry or last release fence.
    pub nonatomic_write_since_fence: bool,
    /// Pending `memory_order_relaxed` atomic load without an intervening acquire fence.
    pub pending_relaxed_load: Option<(String, Option<SourceSpan>)>,
    /// Resource fields copied from the rvalue source in a move ctor / move assignment.
    pub moved_from_copied_fields: BTreeSet<String>,
    /// Resource fields cleared/reset on the rvalue source in a move ctor / move assignment.
    pub moved_from_reset_fields: BTreeSet<String>,
    /// Unchecked `StrictAliasing` pointer cast SSA targets waiting for dereference.
    pub saw_aliasing_cast: bool,
    /// Whether any `noexcept` containment path reached an unwind exit.
    pub saw_unwind_exit: bool,
}

/// Pending VC produced by a VC-5 safety check hook, emitted by `VcGenContext`.
#[derive(Debug, Clone)]
pub(crate) struct PendingSafetyVc {
    pub kind: VcKind,
    pub description: String,
    pub clause_text: String,
    pub source_span: Option<SourceSpan>,
    pub goal: VcExpr,
    pub extra_premises: Vec<VcExpr>,
}

impl PendingSafetyVc {
    pub fn new(
        kind: VcKind,
        category: ImplicitSafetyCategory,
        detail: impl Into<String>,
        clause: impl Into<String>,
        source_span: Option<SourceSpan>,
        goal: VcExpr,
    ) -> Self {
        let tag = category.tag();
        Self {
            kind,
            description: format!("{tag} {}", detail.into()),
            clause_text: format!("{tag} {}", clause.into()),
            source_span,
            goal,
            extra_premises: Vec::new(),
        }
    }
}

/// Collect implicit arithmetic, narrowing, null-deref, uninitialized-read, and
/// invalidated-reference VCs for a single [`SharedExpr`] prior to statement execution.
#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_expr_safety_vcs<F>(
    expr: &SharedExpr,
    span: Option<&SourceSpan>,
    block_id: BlockId,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    safety: &SafetyPathState,
    existing_premises: &[VcExpr],
    lower: &mut F,
    out: &mut Vec<PendingSafetyVc>,
) where
    F: FnMut(&SharedExpr) -> VcExpr,
{
    if !options.enabled {
        return;
    }

    match expr {
        SharedExpr::Parameter { name, .. } => {
            if options.memory_and_init_active()
                && (safety.uninit_ssa_names.contains(name) || safety.uninit_vars.contains(name))
            {
                let base_name = if safety.uninit_ssa_names.contains(name) {
                    strip_ssa_suffix(name)
                } else {
                    name.clone()
                };
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::DefiniteInit,
                    format!("read of potentially uninitialized local `{base_name}` in {block_id}"),
                    format!("definitely_initialized({base_name})"),
                    span.cloned(),
                    VcExpr::BoolLit(false),
                ));
            }
            if options.async_lifecycle_active() {
                if let Some(reason) = safety
                    .invalidated_refs
                    .get(name)
                    .or_else(|| safety.invalidated_refs.get(&strip_ssa_suffix(name)))
                {
                    out.push(PendingSafetyVc::new(
                        VcKind::Assertion,
                        ImplicitSafetyCategory::ContainerInvalidation,
                        format!("use of invalidated reference/iterator in {block_id}: {reason}"),
                        format!("reference_valid({name})"),
                        span.cloned(),
                        VcExpr::BoolLit(false),
                    ));
                }
            }
        }
        SharedExpr::Unary {
            operator,
            operand,
            ty,
        } => {
            collect_expr_safety_vcs(
                operand,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            if options.arithmetic_active() && operator == "-" {
                if let SharedType::Integer {
                    bits,
                    signed: true,
                    ..
                } = ty
                {
                    let (min_val, _) = int_bounds(*bits, true);
                    let sub = lower(operand).simplify();
                    let goal = VcExpr::cmp(CmpOp::Gt, sub.clone(), VcExpr::int_lit(min_val));
                    if !existing_premises.contains(&goal) {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::SignedOverflow,
                            format!("signed unary negation overflow check in {block_id}"),
                            format!("{sub} > {min_val}"),
                            span.cloned(),
                            goal,
                        ));
                    }
                }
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
            collect_expr_safety_vcs(
                left,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                right,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );

            if !options.arithmetic_active() || domain.arithmetic == ArithmeticDomain::Mathematical {
                return;
            }

            let op_ty = match &domain.ty {
                SharedType::Integer { .. } => &domain.ty,
                _ => ty,
            };
            let SharedType::Integer { bits, signed, .. } = *op_ty else {
                return;
            };
            let Some(arith_op) = ArithOp::parse(operator) else {
                return;
            };
            let l = lower(left).simplify();
            let r = lower(right).simplify();

            match (arith_op, signed) {
                // 1a. Unsigned subtraction underflow (`a - b` requires `a >= b` unless `//@ allows_wrap`).
                (ArithOp::Sub, false) if !meta.allows_wrap => {
                    let goal = VcExpr::BinaryFits {
                        op: ArithOp::Sub,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(r.clone()),
                        bits,
                        signed: false,
                    }
                    .simplify();
                    if !existing_premises.contains(&goal) {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::UnsignedUnderflow,
                            format!("unsigned subtraction `{l} - {r}` must not underflow in {block_id}"),
                            format!("{l} >= {r}"),
                            span.cloned(),
                            goal,
                        ));
                    }
                }
                // 1b. Unsigned multiplication overflow (`count * elem_size <= UMAX` unless `//@ allows_wrap`).
                (ArithOp::Mul, false) if !meta.allows_wrap => {
                    let goal = VcExpr::BinaryFits {
                        op: ArithOp::Mul,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(r.clone()),
                        bits,
                        signed: false,
                    }
                    .simplify();
                    if !existing_premises.contains(&goal) {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::AllocMulOverflow,
                            format!("unsigned multiplication `{l} * {r}` must not overflow u{bits} in {block_id}"),
                            format!("binary_fits_u{bits}(*, {l}, {r})"),
                            span.cloned(),
                            goal,
                        ));
                    }
                }
                // 1c. Unsigned addition overflow (`align_up` / allocation / length addition unless `//@ allows_wrap`).
                (ArithOp::Add, false) if !meta.allows_wrap => {
                    let goal = VcExpr::BinaryFits {
                        op: ArithOp::Add,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(r.clone()),
                        bits,
                        signed: false,
                    }
                    .simplify();
                    if !existing_premises.contains(&goal) {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::AllocMulOverflow,
                            format!("unsigned addition `{l} + {r}` must not overflow u{bits} in {block_id}"),
                            format!("binary_fits_u{bits}(+, {l}, {r})"),
                            span.cloned(),
                            goal,
                        ));
                    }
                }
                // 1d. Signed `+`, `-`, `*` UB (deduplicated against VC-3's `Assert(BinaryFits)`).
                (ArithOp::Add | ArithOp::Sub | ArithOp::Mul, true)
                    if domain.overflow != OverflowMode::Modulo2Bits =>
                {
                    let goal = VcExpr::BinaryFits {
                        op: arith_op,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(r.clone()),
                        bits,
                        signed: true,
                    }
                    .simplify();
                    if !existing_premises.contains(&goal) {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::SignedOverflow,
                            format!("signed `{operator}` overflow check in {block_id}"),
                            format!("binary_fits_i{bits}({operator}, {l}, {r})"),
                            span.cloned(),
                            goal,
                        ));
                    }
                }
                // 1e. Signed `/` and `%` UB: `INT_MIN / -1` (in addition to `rhs != 0`).
                (ArithOp::Div | ArithOp::Mod, true) => {
                    let goal = VcExpr::BinaryFits {
                        op: arith_op,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(r.clone()),
                        bits,
                        signed: true,
                    }
                    .simplify();
                    if !existing_premises.contains(&goal) {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::SignedOverflow,
                            format!("signed `{operator}` non-zero & non-INT_MIN/-1 check in {block_id}"),
                            format!("binary_fits_i{bits}({operator}, {l}, {r})"),
                            span.cloned(),
                            goal,
                        ));
                    }
                }
                // 1f. Shifts (`<<`, `>>`): shift count must be in `[0, bits)` (and signed `<<` non-overflow).
                (ArithOp::Shl | ArithOp::Shr, is_signed) => {
                    let goal = VcExpr::BinaryFits {
                        op: arith_op,
                        lhs: Box::new(l.clone()),
                        rhs: Box::new(r.clone()),
                        bits,
                        signed: is_signed,
                    }
                    .simplify();
                    if !existing_premises.contains(&goal) {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::SignedOverflow,
                            format!("shift `{l} {operator} {r}` range/overflow check in {block_id}"),
                            format!("shift_fits({l} {operator} {r})"),
                            span.cloned(),
                            goal,
                        ));
                    }
                }
                _ => {}
            }
        }
        SharedExpr::Convert { rule, operand, ty } => {
            collect_expr_safety_vcs(
                operand,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            if options.arithmetic_active() && !meta.allows_wrap && rule != "nonzero" {
                if let (
                    SharedType::Integer {
                        bits: src_bits,
                        signed: src_signed,
                        ..
                    },
                    SharedType::Integer {
                        bits: dst_bits,
                        signed: dst_signed,
                        ..
                    },
                ) = (operand.ty(), ty)
                {
                    let narrowing = *dst_bits < *src_bits
                        || (*dst_bits == *src_bits && *src_signed != *dst_signed)
                        || (*src_signed && !*dst_signed);
                    if narrowing {
                        let sub = lower(operand).simplify();
                        let goal = VcExpr::Fits {
                            expr: Box::new(sub.clone()),
                            target_bits: *dst_bits,
                            target_signed: *dst_signed,
                        }
                        .simplify();
                        if !existing_premises.contains(&goal) {
                            let tag_ty = if *dst_signed { "i" } else { "u" };
                            out.push(PendingSafetyVc::new(
                                VcKind::Assertion,
                                ImplicitSafetyCategory::NarrowingConversion,
                                format!(
                                    "narrowing conversion `{sub}` to {tag_ty}{dst_bits} in {block_id}"
                                ),
                                format!("fits_{tag_ty}{dst_bits}({sub})"),
                                span.cloned(),
                                goal,
                            ));
                        }
                    }
                }
            }
        }
        SharedExpr::Deref { pointer, .. } => {
            collect_expr_safety_vcs(
                pointer,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            if options.memory_and_init_active() {
                let ptr_val = lower(pointer).simplify();
                let goal = VcExpr::cmp(CmpOp::Ne, ptr_val.clone(), VcExpr::int_lit(0)).simplify();
                if goal != VcExpr::BoolLit(true) && !existing_premises.contains(&goal) {
                    out.push(PendingSafetyVc::new(
                        VcKind::Assertion,
                        ImplicitSafetyCategory::NullDereference,
                        format!("pointer `{ptr_val}` must be non-null before dereference in {block_id}"),
                        format!("{ptr_val} != nullptr"),
                        span.cloned(),
                        goal,
                    ));
                }
            }
        }
        SharedExpr::Index { base, index, .. } => {
            collect_expr_safety_vcs(
                base,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                index,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::FieldProject { receiver, .. } => {
            collect_expr_safety_vcs(
                receiver,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_safety_vcs(
                condition,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                then_expr,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                else_expr,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::Call { args, .. } => {
            for a in args {
                collect_expr_safety_vcs(
                    a,
                    span,
                    block_id,
                    options,
                    meta,
                    safety,
                    existing_premises,
                    lower,
                    out,
                );
            }
        }
        SharedExpr::CollectionOp { receiver, args, .. } => {
            collect_expr_safety_vcs(
                receiver,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            for a in args {
                collect_expr_safety_vcs(
                    a,
                    span,
                    block_id,
                    options,
                    meta,
                    safety,
                    existing_premises,
                    lower,
                    out,
                );
            }
        }
        SharedExpr::StructUpdate { base, value, .. } => {
            collect_expr_safety_vcs(
                base,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                value,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::CursorSplit { buffer, offset, .. } => {
            collect_expr_safety_vcs(
                buffer,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                offset,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::Implies {
            antecedent,
            consequent,
            ..
        }
        | SharedExpr::Guard {
            condition: antecedent,
            body: consequent,
            ..
        } => {
            collect_expr_safety_vcs(
                antecedent,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                consequent,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::Fits { value, .. }
        | SharedExpr::Old { expr: value, .. }
        | SharedExpr::SliceLen { expr: value, .. } => {
            collect_expr_safety_vcs(
                value,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::BinaryFits { left, right, .. } => {
            collect_expr_safety_vcs(
                left,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
            collect_expr_safety_vcs(
                right,
                span,
                block_id,
                options,
                meta,
                safety,
                existing_premises,
                lower,
                out,
            );
        }
        SharedExpr::Literal { .. }
        | SharedExpr::Result { .. }
        | SharedExpr::SizeOf { .. }
        | SharedExpr::Forall { .. }
        | SharedExpr::Exists { .. }
        | SharedExpr::AsyncTransition { .. } => {}
    }
}

/// Check non-null pointer dereference on `ptr->field` (`FieldLoad` / `FieldStore`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_pointer_field_access(
    base: &SharedExpr,
    canon_base: &str,
    field: &str,
    block_id: BlockId,
    span: Option<&SourceSpan>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    base_val: VcExpr,
    existing_premises: &[VcExpr],
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.memory_and_init_active() {
        return;
    }
    if canon_base == "self" || canon_base == "this" {
        return;
    }
    let is_ptr = matches!(base.ty(), SharedType::Pointer { .. })
        || meta.pointer_params.contains(canon_base);
    if !is_ptr {
        return;
    }
    let goal = VcExpr::cmp(CmpOp::Ne, base_val.clone(), VcExpr::int_lit(0)).simplify();
    if goal != VcExpr::BoolLit(true) && !existing_premises.contains(&goal) {
        out.push(PendingSafetyVc::new(
            VcKind::Assertion,
            ImplicitSafetyCategory::NullDereference,
            format!("pointer `{canon_base}` must be non-null before accessing `->{field}` in {block_id}"),
            format!("{canon_base} != nullptr"),
            span.cloned(),
            goal,
        ));
    }
}

/// Check `0 <= index < len` before `IndexLoad` / `IndexStore` when array/slice length is known.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_known_index_bounds(
    canon_base: &str,
    idx_expr: &VcExpr,
    len_expr: Option<VcExpr>,
    block_id: BlockId,
    span: Option<&SourceSpan>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.memory_and_init_active() {
        return;
    }
    if !meta.has_known_array_len(canon_base) {
        return;
    }
    let Some(len) = len_expr else {
        return;
    };
    let goal = VcExpr::and(vec![
        VcExpr::cmp(CmpOp::Ge, idx_expr.clone(), VcExpr::int_lit(0)),
        VcExpr::cmp(CmpOp::Lt, idx_expr.clone(), len.clone()),
    ])
    .simplify();
    out.push(PendingSafetyVc::new(
        VcKind::Assertion,
        ImplicitSafetyCategory::BufferBounds,
        format!("index `{idx_expr}` into `{canon_base}` stays within `[0, {len})` in {block_id}"),
        format!("0 <= {idx_expr} && {idx_expr} < {len}"),
        span.cloned(),
        goal,
    ));
}

/// Build the `SliceCopy` bounds obligation checking `dst_size` and (when known) `src_size`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_slice_copy_bounds_vc(
    dst_name: &str,
    src_name: &str,
    d_off: &VcExpr,
    s_off: &VcExpr,
    len: &VcExpr,
    dst_len: VcExpr,
    src_len: VcExpr,
    block_id: BlockId,
    span: Option<&SourceSpan>,
    meta: &SafetyCfgMeta,
) -> PendingSafetyVc {
    let dst_known = meta.has_known_array_len(dst_name);
    let src_known = meta.has_known_array_len(src_name);

    let mut checks = vec![
        VcExpr::cmp(CmpOp::Ge, len.clone(), VcExpr::int_lit(0)),
        VcExpr::cmp(CmpOp::Ge, d_off.clone(), VcExpr::int_lit(0)),
        VcExpr::cmp(CmpOp::Ge, s_off.clone(), VcExpr::int_lit(0)),
    ];

    // Always check dst bounds (or both when both are known / neither is known).
    if dst_known || !src_known {
        checks.push(VcExpr::cmp(
            CmpOp::Le,
            VcExpr::add_math(d_off.clone(), len.clone()),
            dst_len.clone(),
        ));
    }
    if src_known {
        checks.push(VcExpr::cmp(
            CmpOp::Le,
            VcExpr::add_math(s_off.clone(), len.clone()),
            src_len.clone(),
        ));
    }

    let goal = VcExpr::and(checks).simplify();
    PendingSafetyVc::new(
        VcKind::Assertion,
        ImplicitSafetyCategory::BufferBounds,
        format!("slice copy `{dst_name}` <- `{src_name}` stays within buffer bounds in {block_id}"),
        format!("{goal}"),
        span.cloned(),
        goal,
    )
}

/// Check VC-5 safety rules at a `CfgStmt::Call` site:
/// - Lambda capture escape (`[&]` / movable `this`)
/// - `co_await` suspension with active ref/`this` captures & container ref invalidation
/// - Container reallocation mutation invalidating held references/iterators
/// - `std::atomic` acquire/release pairing & fences
/// - C-string `strlen`/`strcpy`/`strcmp` NUL-termination check
/// - Non-RAII resource acquire/release tracking
/// - Lifetime-guard recognition (`keep_alive`/`shared_from_this`)
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_call_safety(
    callee_symbol: &str,
    args: &[SharedExpr],
    result_var_name: Option<&str>,
    block_id: BlockId,
    stmt_idx: usize,
    span: Option<&SourceSpan>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    safety: &mut SafetyPathState,
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.enabled {
        return;
    }
    let short_callee = callee_symbol.rsplit("::").next().unwrap_or(callee_symbol);

    // Track explicit lifetime-guard acquisition (`keep_alive`, `shared_from_this`, `hold_gate`, etc.).
    let lower_callee = short_callee.to_ascii_lowercase();
    if lower_callee.contains("shared_from_this")
        || lower_callee.contains("keep_alive")
        || lower_callee.contains("pin_self")
        || lower_callee.contains("retain_self")
    {
        safety.has_this_lifetime_guard = true;
    }

    // 1. Lambda capture escape check (`[&]` or raw `this` escaping scope without ownership guard).
    if options.async_lifecycle_active() {
        if let Some(lc) = meta.lambda_captures_by_site.get(&(block_id, stmt_idx)) {
            let has_raw_this = lc.captures.iter().any(|c| c.mode == "this-pointer");
            let unsafe_capture = lc.captures_by_ref || has_raw_this;
            if unsafe_capture && lc.escapes_scope && !lc.has_ownership_guard {
                let target_desc = lc.target_call.as_deref().unwrap_or("escaping context");
                let cap_names: Vec<String> = lc
                    .captures
                    .iter()
                    .filter(|c| c.mode == "by-ref" || c.mode == "this-pointer")
                    .map(|c| format!("{} ({})", c.name, c.mode))
                    .collect();
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::AsyncCaptureEscape,
                    format!(
                        "dangling lambda capture [{}] escapes into `{target_desc}` without ownership guard in {block_id}",
                        cap_names.join(", ")
                    ),
                    format!("safe_async_capture({})", cap_names.join(", ")),
                    lc.span.clone().or_else(|| span.cloned()),
                    VcExpr::BoolLit(false),
                ));
            } else if lc.escapes_scope {
                // Positive witness VC: escaping lambda uses safe by-value / *this / guarded capture.
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::AsyncCaptureEscape,
                    format!(
                        "escaping lambda capture in {block_id} is value-safe or ownership-guarded"
                    ),
                    "safe_async_capture == true".to_string(),
                    lc.span.clone().or_else(|| span.cloned()),
                    VcExpr::BoolLit(true),
                ));
            }
        }
    }

    // 2. `co_await` suspension point check.
    if options.async_lifecycle_active() {
        if let Some(cw) = meta.coawait_sites_by_site.get(&(block_id, stmt_idx)) {
            safety.saw_coawait = true;
            // Invalidate all currently held container references/iterators across suspension.
            for (ref_var, container) in &safety.active_container_refs {
                safety.invalidated_refs.insert(
                    ref_var.clone(),
                    format!("reference `{ref_var}` into `{container}` held across `co_await`"),
                );
            }
            if !cw.active_ref_captures.is_empty() && !safety.has_this_lifetime_guard {
                // Check whether all active lambdas had ownership guards.
                let unguarded = meta.lambda_captures_by_site.values().any(|lc| {
                    (lc.captures_by_ref || lc.captures.iter().any(|c| c.mode == "this-pointer"))
                        && !lc.has_ownership_guard
                });
                if unguarded {
                    out.push(PendingSafetyVc::new(
                        VcKind::Assertion,
                        ImplicitSafetyCategory::AsyncCaptureEscape,
                        format!(
                            "lambda reference/`this` capture [{}] survives across `co_await` in {block_id}",
                            cw.active_ref_captures.join(", ")
                        ),
                        format!("coawait_capture_safe({})", cw.active_ref_captures.join(", ")),
                        cw.span.clone().or_else(|| span.cloned()),
                        VcExpr::BoolLit(false),
                    ));
                }
            }
        }
    }

    // 3. Container reallocation mutation invalidating held references/iterators.
    if options.async_lifecycle_active() {
        if let Some(cm) = meta.container_mutations_by_site.get(&(block_id, stmt_idx)) {
            let affected: Vec<String> = safety
                .active_container_refs
                .iter()
                .filter(|(_, c)| *c == &cm.container)
                .map(|(r, _)| r.clone())
                .collect();
            for r in affected {
                safety.invalidated_refs.insert(
                    r,
                    format!(
                        "container `{}.{}()` may reallocate and invalidate held reference",
                        cm.container, cm.method
                    ),
                );
            }
        }
    }

    // 4. `std::atomic` acquire/release pairing & fence checks.
    if options.assert_enum_atomic_active() {
        if let Some(aop) = meta.atomic_ops_by_site.get(&(block_id, stmt_idx)) {
            match aop.op.as_str() {
                "fence" => {
                    if matches!(
                        aop.ordering.as_str(),
                        "memory_order_release" | "memory_order_acq_rel" | "memory_order_seq_cst"
                    ) {
                        safety.nonatomic_write_since_fence = false;
                    }
                    if matches!(
                        aop.ordering.as_str(),
                        "memory_order_acquire" | "memory_order_acq_rel" | "memory_order_seq_cst"
                    ) {
                        safety.pending_relaxed_load = None;
                    }
                }
                "store" => {
                    let is_release = matches!(
                        aop.ordering.as_str(),
                        "memory_order_release" | "memory_order_acq_rel" | "memory_order_seq_cst"
                    );
                    if !is_release && safety.nonatomic_write_since_fence {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::AtomicOrdering,
                            format!(
                                "atomic store with `{}` publishes prior non-atomic write without release ordering in {block_id}",
                                aop.ordering
                            ),
                            format!("atomic_publish_ordering({}) >= release", aop.ordering),
                            aop.span.clone().or_else(|| span.cloned()),
                            VcExpr::BoolLit(false),
                        ));
                    } else if is_release && safety.nonatomic_write_since_fence {
                        safety.nonatomic_write_since_fence = false;
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::AtomicOrdering,
                            format!(
                                "atomic store with `{}` properly publishes prior writes in {block_id}",
                                aop.ordering
                            ),
                            format!("atomic_publish_ordering({}) >= release", aop.ordering),
                            aop.span.clone().or_else(|| span.cloned()),
                            VcExpr::BoolLit(true),
                        ));
                    }
                }
                "load" => {
                    let is_acquire = matches!(
                        aop.ordering.as_str(),
                        "memory_order_acquire" | "memory_order_acq_rel" | "memory_order_seq_cst"
                    );
                    if !is_acquire {
                        safety.pending_relaxed_load =
                            Some((aop.ordering.clone(), aop.span.clone().or_else(|| span.cloned())));
                    } else {
                        safety.pending_relaxed_load = None;
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::AtomicOrdering,
                            format!(
                                "atomic load with `{}` establishes acquire synchronization in {block_id}",
                                aop.ordering
                            ),
                            format!("atomic_consume_ordering({}) >= acquire", aop.ordering),
                            aop.span.clone().or_else(|| span.cloned()),
                            VcExpr::BoolLit(true),
                        ));
                    }
                }
                "compare_exchange_weak" | "compare_exchange_strong" => {
                    let is_strong = matches!(
                        aop.ordering.as_str(),
                        "memory_order_acquire"
                            | "memory_order_release"
                            | "memory_order_acq_rel"
                            | "memory_order_seq_cst"
                    );
                    if !is_strong && safety.nonatomic_write_since_fence {
                        out.push(PendingSafetyVc::new(
                            VcKind::Assertion,
                            ImplicitSafetyCategory::AtomicOrdering,
                            format!(
                                "atomic `{}` with `{}` publishes prior non-atomic write without release/acq_rel ordering in {block_id}",
                                aop.op, aop.ordering
                            ),
                            format!("atomic_cas_ordering({}) >= release", aop.ordering),
                            aop.span.clone().or_else(|| span.cloned()),
                            VcExpr::BoolLit(false),
                        ));
                    }
                }
                _ => {}
            }
        }
    }

    // 5. C-string NUL-termination check (`strlen`, `strcpy`, `strcmp`, `strnlen`).
    if options.memory_and_init_active() {
        if matches!(
            short_callee,
            "strlen" | "strcpy" | "strcmp" | "strcat" | "__builtin_strlen"
        ) {
            let check_arg_idx = if matches!(short_callee, "strcpy" | "strcat") {
                1
            } else {
                0
            };
            if let Some(arg) = args.get(check_arg_idx) {
                let buf_name = extract_canonical_arg_name(arg);
                if meta.known_array_lens.contains_key(&buf_name)
                    && !safety.nul_terminated_bufs.contains(&buf_name)
                {
                    out.push(PendingSafetyVc::new(
                        VcKind::Assertion,
                        ImplicitSafetyCategory::NulTermination,
                        format!(
                            "`{short_callee}({buf_name})` requires a proved NUL terminator within `[0, len({buf_name}))` in {block_id}"
                        ),
                        format!("nul_terminated({buf_name})"),
                        span.cloned(),
                        VcExpr::BoolLit(false),
                    ));
                } else if meta.known_array_lens.contains_key(&buf_name) {
                    out.push(PendingSafetyVc::new(
                        VcKind::Assertion,
                        ImplicitSafetyCategory::NulTermination,
                        format!(
                            "`{short_callee}({buf_name})` has proved NUL terminator in {block_id}"
                        ),
                        format!("nul_terminated({buf_name}) == true"),
                        span.cloned(),
                        VcExpr::BoolLit(true),
                    ));
                }
            }
        }
        // `memset(buf, 0, n)` establishes NUL-termination on `buf` when fill byte is 0.
        if matches!(short_callee, "memset" | "__builtin_memset") && args.len() >= 3 {
            let buf_name = extract_canonical_arg_name(&args[0]);
            if is_zero_literal(&args[1]) {
                safety.nul_terminated_bufs.insert(buf_name.clone());
                safety.uninit_vars.remove(&buf_name);
            }
        }
    }

    // 6. Non-RAII resource / gate / lock holder acquire & release tracking.
    if options.exception_and_invariants_active() {
        let is_acquire = is_resource_acquire_call(short_callee);
        let is_release = is_resource_release_call(short_callee);
        if is_acquire {
            let handle_key = args
                .first()
                .map(extract_canonical_arg_name)
                .or_else(|| result_var_name.map(ToString::to_string))
                .unwrap_or_else(|| format!("res_{block_id}_{stmt_idx}"));
            let is_raii_managed = result_var_name.is_some_and(|rv| meta.raii_locals.contains(rv));
            if !is_raii_managed {
                safety
                    .acquired_holders
                    .insert(handle_key, (callee_symbol.to_string(), span.cloned()));
            }
        } else if is_release {
            if let Some(arg0) = args.first() {
                let key = extract_canonical_arg_name(arg0);
                safety.acquired_holders.remove(&key);
            } else if safety.acquired_holders.len() == 1 {
                safety.acquired_holders.clear();
            }
        }
    }
}

/// Check non-atomic memory read following a relaxed atomic load (Category 5: atomic ordering)
/// and `this` field access across `co_await` without lifetime guard (Category 4).
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_field_load_safety(
    canon_base: &str,
    field: &str,
    block_id: BlockId,
    span: Option<&SourceSpan>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    safety: &mut SafetyPathState,
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.enabled {
        return;
    }

    // Relaxed atomic load followed by dependent non-atomic payload read!
    if options.assert_enum_atomic_active() {
        if let Some((ord, load_span)) = safety.pending_relaxed_load.take() {
            out.push(PendingSafetyVc::new(
                VcKind::Assertion,
                ImplicitSafetyCategory::AtomicOrdering,
                format!(
                    "non-atomic read `{canon_base}.{field}` follows `{ord}` atomic load without acquire ordering/fence in {block_id}"
                ),
                format!("atomic_consume_ordering({ord}) >= acquire"),
                span.cloned().or(load_span),
                VcExpr::BoolLit(false),
            ));
        }
    }

    // Movable `this` dereference after `co_await` suspension without explicit ownership guard!
    if options.async_lifecycle_active()
        && canon_base == "self"
        && safety.saw_coawait
        && !safety.has_this_lifetime_guard
        && !meta.has_lifetime_guard_param
    {
        out.push(PendingSafetyVc::new(
            VcKind::Assertion,
            ImplicitSafetyCategory::AsyncCaptureEscape,
            format!(
                "coroutine accesses movable `this->{field}` across `co_await` without explicit ownership/lifetime guard in {block_id}"
            ),
            format!("this_alive_across_coawait({field})"),
            span.cloned(),
            VcExpr::BoolLit(false),
        ));
    }

    // Moved-from tracking: remember resource fields copied out of rvalue parameter `other`.
    if options.exception_and_invariants_active() && meta.is_move_op() {
        if let Some(ref rv_param) = meta.rvalue_ref_param {
            if canon_base == rv_param && is_resource_ownership_field(field) {
                safety.moved_from_copied_fields.insert(field.to_string());
            }
        }
    }
}

/// Check non-overlapping async operation exclusivity and track non-atomic writes / moved-from resets
/// on `CfgStmt::FieldStore`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_field_store_safety(
    canon_base: &str,
    field: &str,
    new_val: &VcExpr,
    current_val: Option<VcExpr>,
    block_id: BlockId,
    span: Option<&SourceSpan>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    safety: &mut SafetyPathState,
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.enabled {
        return;
    }

    // Track non-atomic writes for release-store pairing.
    safety.nonatomic_write_since_fence = true;

    // Async exclusivity: setting an in-flight/pending async operation flag to true (`!= 0`)
    // requires that no prior operation is already in flight (`current_val == 0`).
    if options.async_lifecycle_active()
        && canon_base == "self"
        && !matches!(meta.function_kind.as_str(), "ctor" | "dtor")
        && is_async_in_flight_flag_field(field)
        && is_truthy_vc_expr(new_val)
    {
        if let Some(cur) = current_val {
            let goal = if cur.ty().is_bool() {
                VcExpr::not(cur).simplify()
            } else {
                VcExpr::cmp(CmpOp::Eq, cur, VcExpr::int_lit(0)).simplify()
            };
            out.push(PendingSafetyVc::new(
                VcKind::Assertion,
                ImplicitSafetyCategory::AsyncExclusivity,
                format!(
                    "non-overlapping async op exclusivity: `self.{field}` must be idle before starting new async op in {block_id}"
                ),
                format!("!self.{field}"),
                span.cloned(),
                goal,
            ));
        }
    }

    // Moved-from tracking: setting a resource field on rvalue `other` to false/0/null clears ownership.
    if options.exception_and_invariants_active() && meta.is_move_op() {
        if let Some(ref rv_param) = meta.rvalue_ref_param {
            if canon_base == rv_param
                && is_resource_ownership_field(field)
                && is_falsy_or_null_vc_expr(new_val)
            {
                safety.moved_from_reset_fields.insert(field.to_string());
            }
        }
    }
}

/// Emit strict-aliasing VC if statement `(block_id, stmt_idx)` performed an illegal pointer cast.
pub(crate) fn check_aliasing_cast_site(
    block_id: BlockId,
    stmt_idx: usize,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    safety: &mut SafetyPathState,
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.assert_enum_atomic_active() {
        return;
    }
    if let Some(ac) = meta.aliasing_casts_by_site.get(&(block_id, stmt_idx)) {
        safety.saw_aliasing_cast = true;
        out.push(PendingSafetyVc::new(
            VcKind::Assertion,
            ImplicitSafetyCategory::StrictAliasing,
            format!(
                "strict-aliasing pointer punning cast `{}` -> `{}` violates C++ TBAA in {block_id}",
                ac.src_type, ac.dst_type
            ),
            format!("strict_aliasing_safe({} -> {})", ac.src_type, ac.dst_type),
            ac.span.clone(),
            VcExpr::BoolLit(false),
        ));
    }
}

/// Emit exhaustive fail-closed enum switch VC at `CfgTerminator::Switch`.
pub(crate) fn check_enum_switch_safety(
    block_id: BlockId,
    scrut: &VcExpr,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.assert_enum_atomic_active() {
        return;
    }
    let Some(sw) = meta.enum_switches.get(&block_id) else {
        return;
    };

    if sw.has_default && sw.default_is_fail_closed {
        // Properly handled fail-closed default branch!
        out.push(PendingSafetyVc::new(
            VcKind::Assertion,
            ImplicitSafetyCategory::EnumExhaustive,
            format!(
                "switch on enum `{}` in {block_id} has fail-closed default handler",
                sw.enum_name
            ),
            format!("enum_switch_exhaustive({}) == true", sw.enum_name),
            sw.span.clone(),
            VcExpr::BoolLit(true),
        ));
        return;
    }

    // Missing fail-closed default: require the scrutinee to match one of the handled cases!
    // If any enumerator value (or unknown wire value) can reach the switch unhandled, the
    // solver refutes this VC with a concrete unhandled status value!
    let handled_disj = if sw.handled_values.is_empty() {
        VcExpr::BoolLit(false)
    } else {
        VcExpr::or(
            sw.handled_values
                .iter()
                .map(|&v| VcExpr::cmp(CmpOp::Eq, scrut.clone(), VcExpr::int_lit(v)))
                .collect(),
        )
        .simplify()
    };

    // Restrict domain to declared enum values when some declared enumerators are missing
    // so counterexamples pinpoint an actual unhandled enumerator value cleanly!
    let missing: Vec<i128> = sw
        .all_values
        .iter()
        .copied()
        .filter(|v| !sw.handled_values.contains(v))
        .collect();
    let mut vc = PendingSafetyVc::new(
        VcKind::Assertion,
        ImplicitSafetyCategory::EnumExhaustive,
        format!(
            "switch on enum `{}` in {block_id} lacks fail-closed default (missing {:?})",
            sw.enum_name, missing
        ),
        format!(
            "scrutinee in {:?} (missing fail-closed default for enum `{}`)",
            sw.handled_values, sw.enum_name
        ),
        sw.span.clone(),
        handled_disj,
    );
    if !missing.is_empty() && !sw.all_values.is_empty() {
        let in_enum = VcExpr::or(
            sw.all_values
                .iter()
                .map(|&v| VcExpr::cmp(CmpOp::Eq, scrut.clone(), VcExpr::int_lit(v)))
                .collect(),
        )
        .simplify();
        vc.extra_premises.push(in_enum);
    }
    out.push(vc);
}

/// Check normal-return exit VCs:
/// - Non-RAII acquired holder leak check
/// - Destructor pending-op / active-subscriber precondition check
/// - Moved-from resource-field reset check in move ctor / move assignment
/// - Returned byte-slice initialization check
/// - Positive `noexcept`/`extern "C"` containment witness when no unwind occurred
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_normal_exit_safety<F>(
    block_id: BlockId,
    span: Option<&SourceSpan>,
    ret_val: Option<&VcExpr>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    safety: &SafetyPathState,
    mut read_self_field: F,
    out: &mut Vec<PendingSafetyVc>,
) where
    F: FnMut(&str, VcType) -> VcExpr,
{
    if !options.enabled {
        return;
    }

    // 1. Non-RAII holder leak check on return paths.
    if options.exception_and_invariants_active() {
        for (handle, (acq_callee, acq_span)) in &safety.acquired_holders {
            // If returning the handle itself, ownership transfers to caller (not a leak).
            let returned_handle = ret_val.is_some_and(|rv| match rv {
                VcExpr::Var { name, .. } => name == handle || strip_ssa_suffix(name) == *handle,
                _ => false,
            });
            if !returned_handle {
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::RaiiLeak,
                    format!(
                        "resource holder `{handle}` acquired via `{acq_callee}` leaked on return in {block_id}"
                    ),
                    format!("holder_released({handle})"),
                    span.cloned().or_else(|| acq_span.clone()),
                    VcExpr::BoolLit(false),
                ));
            }
        }
    }

    // 2. Destructor preconditions: no pending async op or active back-pointer/subscriber on destruction.
    if options.async_lifecycle_active() && meta.is_dtor() {
        for (fname, fty_str) in &meta.record_fields {
            if is_dtor_must_be_idle_field(fname) {
                let vc_ty = if fty_str.contains("bool") {
                    VcType::Bool
                } else if fty_str.contains('*') {
                    VcType::Pointer
                } else {
                    VcType::machine_int(64, true)
                };
                let cur = read_self_field(fname, vc_ty.clone());
                let goal = if vc_ty.is_bool() {
                    VcExpr::not(cur).simplify()
                } else {
                    VcExpr::cmp(CmpOp::Eq, cur, VcExpr::int_lit(0)).simplify()
                };
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::DestructorPendingOp,
                    format!(
                        "destructor must not finish with active/pending `{fname}` in {block_id}"
                    ),
                    format!("!self.{fname}"),
                    span.cloned(),
                    goal,
                ));
            }
        }
    }

    // 3. Moved-from invariants: move ctor / move assignment must clear resource fields on `other`.
    if options.exception_and_invariants_active() && meta.is_move_op() {
        for field in &safety.moved_from_copied_fields {
            if !safety.moved_from_reset_fields.contains(field) {
                let other_name = meta.rvalue_ref_param.as_deref().unwrap_or("other");
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::MovedFromInvariant,
                    format!(
                        "move operation copies `{other_name}.{field}` without clearing moved-from source (double-close/double-free risk on `~T()`) in {block_id}"
                    ),
                    format!("moved_from_cleared({other_name}.{field})"),
                    span.cloned(),
                    VcExpr::BoolLit(false),
                ));
            } else {
                let other_name = meta.rvalue_ref_param.as_deref().unwrap_or("other");
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::MovedFromInvariant,
                    format!(
                        "move operation properly clears moved-from `{other_name}.{field}` in {block_id}"
                    ),
                    format!("moved_from_cleared({other_name}.{field}) == true"),
                    span.cloned(),
                    VcExpr::BoolLit(true),
                ));
            }
        }
    }

    // 4. Returned byte-slice initialization check: when a single output slice received `written`
    //    bytes and the function returns an unsigned length, require `result <= written`.
    if options.memory_and_init_active() && safety.written_slice_lens.len() == 1 {
        if let Some(rv) = ret_val {
            if matches!(rv.ty(), VcType::Int { signed: false, .. }) {
                let (buf_name, written) = safety.written_slice_lens.iter().next().unwrap();
                let goal = VcExpr::cmp(CmpOp::Le, rv.clone(), written.clone()).simplify();
                out.push(PendingSafetyVc::new(
                    VcKind::Assertion,
                    ImplicitSafetyCategory::SliceInit,
                    format!(
                        "returned byte count `{rv}` must not exceed initialized bytes written to `{buf_name}` (`{written}`) in {block_id}"
                    ),
                    format!("{rv} <= written_len({buf_name})"),
                    span.cloned(),
                    goal,
                ));
            }
        }
    }

    // 5. Positive witness VC for `noexcept`/`extern "C"` normal exit when no unwind path fired.
    if options.exception_and_invariants_active() && meta.requires_no_escaping_exceptions() {
        out.push(PendingSafetyVc::new(
            VcKind::Assertion,
            ImplicitSafetyCategory::NoexceptContainment,
            format!("normal return in {block_id} respects noexcept / extern \"C\" boundary"),
            "no_escaping_exception == true".to_string(),
            span.cloned(),
            VcExpr::BoolLit(true),
        ));
    }
}

/// Check exception/unwind exit VCs:
/// - Zero escaping exceptions from `noexcept` / `extern "C"` / async-error-callback functions
/// - Non-RAII acquired holder leak check on unwind paths
pub(crate) fn check_unwind_exit_safety(
    block_id: BlockId,
    span: Option<&SourceSpan>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    safety: &mut SafetyPathState,
    out: &mut Vec<PendingSafetyVc>,
) {
    if !options.exception_and_invariants_active() {
        return;
    }
    safety.saw_unwind_exit = true;

    // 1. Automatic no-escaping-exception VC for `noexcept` / `extern "C"` / async callbacks!
    if meta.requires_no_escaping_exceptions() {
        let boundary = if meta.is_extern_c {
            "extern \"C\""
        } else if meta.is_async_error_callback {
            "async error callback"
        } else {
            "noexcept"
        };
        out.push(PendingSafetyVc::new(
            VcKind::ExceptionalPostcondition,
            ImplicitSafetyCategory::NoexceptContainment,
            format!(
                "exception escapes `{boundary}` function boundary at unwind exit in {block_id}"
            ),
            format!("no_escaping_exception({boundary})"),
            span.cloned(),
            VcExpr::BoolLit(false),
        ));
    }

    // 2. Non-RAII acquired holder leak check on exception unwind paths!
    for (handle, (acq_callee, acq_span)) in &safety.acquired_holders {
        out.push(PendingSafetyVc::new(
            VcKind::ExceptionalPostcondition,
            ImplicitSafetyCategory::RaiiLeak,
            format!(
                "resource holder `{handle}` acquired via `{acq_callee}` leaked on exception unwind path in {block_id}"
            ),
            format!("holder_released_on_unwind({handle})"),
            span.cloned().or_else(|| acq_span.clone()),
            VcExpr::BoolLit(false),
        ));
    }
}

/// Check loop-level implicit safety VCs inside a loop header/body:
/// 1. Rounding-progress arithmetic termination (`step = num / den; rem -= step` must prove `step > 0`).
/// 2. Wrap-safe unsigned loop condition when `//@ allows_wrap` is active (must use `!=`, not `<`/`<=`).
/// 3. Retry loop fatal-error exit check (looping on fallible call return code must exit on fatal error).
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_loop_safety<F>(
    header_bb: &BasicBlock,
    lh: &LoopHeader,
    block_map: &BTreeMap<BlockId, &BasicBlock>,
    options: &ImplicitSafetyOptions,
    meta: &SafetyCfgMeta,
    lower: &mut F,
    out: &mut Vec<PendingSafetyVc>,
) where
    F: FnMut(&SharedExpr) -> VcExpr,
{
    if !options.arithmetic_active() {
        return;
    }

    // 1. Wrap-safe loop termination when `//@ allows_wrap` is set on an unsigned loop.
    if meta.allows_wrap {
        if let CfgTerminator::Branch {
            condition, span, ..
        } = &header_bb.terminator
        {
            if is_unsigned_ordered_comparison(condition) {
                out.push(PendingSafetyVc::new(
                    VcKind::LoopDecreases,
                    ImplicitSafetyCategory::WrapSafeLoop,
                    format!(
                        "unsigned wrapping loop at {} uses ordered `<`/`<=` comparison instead of wrap-safe `!=`",
                        header_bb.id
                    ),
                    "wrap_safe_loop_guard(uses != instead of < or <=)".to_string(),
                    span.clone(),
                    VcExpr::BoolLit(false),
                ));
            }
        }
    }

    // 2. Rounding-progress arithmetic termination: detect division/shift step computation
    //    feeding a loop-counter subtraction (`step = num / den; rem = rem - step` or `n = n / d`).
    //    Emit VC requiring `step > 0` (or `new_val < old_val`) under the loop body guard!
    let mut div_step_vars: BTreeMap<String, (SharedExpr, Option<SourceSpan>)> = BTreeMap::new();
    let mut fallible_rc_vars: BTreeMap<String, (String, Option<SourceSpan>)> = BTreeMap::new();
    let mut body_exit_guards: Vec<SharedExpr> = Vec::new();
    let body_set: BTreeSet<BlockId> = lh.body_blocks.iter().copied().collect();

    for &bid in &lh.body_blocks {
        let Some(bb) = block_map.get(&bid) else {
            continue;
        };
        for stmt in &bb.statements {
            match stmt {
                CfgStmt::Assign {
                    target,
                    value,
                    span,
                } => {
                    if contains_div_or_shr(value) {
                        div_step_vars
                            .insert(target.ssa_name(), ((**value).clone(), span.clone()));
                        div_step_vars
                            .insert(target.name.clone(), ((**value).clone(), span.clone()));
                    }
                    // Detect `rem = rem - step` where `step` came from integer division/shift!
                    if let SharedExpr::Binary {
                        operator,
                        right,
                        ..
                    } = value.as_ref()
                    {
                        if operator == "-" {
                            if let Some((step_expr, step_span)) =
                                lookup_div_step(right, &div_step_vars)
                            {
                                let step_vc = lower(&step_expr).simplify();
                                let goal =
                                    VcExpr::cmp(CmpOp::Gt, step_vc.clone(), VcExpr::int_lit(0));
                                out.push(PendingSafetyVc::new(
                                    VcKind::LoopDecreases,
                                    ImplicitSafetyCategory::RoundingProgress,
                                    format!(
                                        "loop progress step `{step_vc}` from integer division/shift must be > 0 in {bid}"
                                    ),
                                    format!("{step_vc} > 0"),
                                    step_span.or_else(|| span.clone()),
                                    goal,
                                ));
                            }
                        }
                    }
                }
                CfgStmt::Call {
                    callee_symbol,
                    result_binding: Some(rb),
                    span,
                    ..
                } => {
                    let lc = callee_symbol.to_ascii_lowercase();
                    if matches!(rb.ty, SharedType::Integer { signed: true, .. })
                        && (lc.contains("submit")
                            || lc.contains("retry")
                            || lc.contains("poll")
                            || lc.contains("try_")
                            || lc.contains("recv")
                            || lc.contains("send")
                            || lc.contains("read")
                            || lc.contains("write"))
                    {
                        fallible_rc_vars
                            .insert(rb.name.clone(), (callee_symbol.clone(), span.clone()));
                        fallible_rc_vars
                            .insert(rb.ssa_name(), (callee_symbol.clone(), span.clone()));
                    }
                }
                _ => {}
            }
        }
        // Track branch conditions that exit the loop body.
        if let CfgTerminator::Branch {
            condition,
            then_block,
            else_block,
            ..
        } = &bb.terminator
        {
            if !body_set.contains(then_block) || !body_set.contains(else_block) {
                body_exit_guards.push((**condition).clone());
            }
        }
    }

    // 3. Retry-loop fatal-error exit check: if a retry loop calls a fallible signed-rc function
    //    and its loop-continue condition only checks `rc < 0` or `rc == -11` without any exit
    //    branch distinguishing fatal errors (`rc < 0 && rc != -EAGAIN`), emit a fatal-error exit VC!
    if !fallible_rc_vars.is_empty() && body_exit_guards.len() <= 1 {
        if let CfgTerminator::Branch {
            condition, span, ..
        } = &header_bb.terminator
        {
            if is_unconditional_negative_retry(condition, &fallible_rc_vars) {
                let (callee, cspan) = fallible_rc_vars.values().next().unwrap();
                out.push(PendingSafetyVc::new(
                    VcKind::LoopDecreases,
                    ImplicitSafetyCategory::RetryErrorExit,
                    format!(
                        "retry loop on `{callee}` spins unconditionally on negative error codes without fatal-error exit in {}",
                        header_bb.id
                    ),
                    format!("retry_loop_exits_on_fatal_error({callee})"),
                    span.clone().or_else(|| cspan.clone()),
                    VcExpr::BoolLit(false),
                ));
            }
        }
    }
}

// ============================================================================
// Pure helper predicates
// ============================================================================

fn strip_ssa_suffix(name: &str) -> String {
    if let Some((base, suffix)) = name.rsplit_once('_') {
        if !base.is_empty() && !suffix.is_empty() && suffix.chars().all(|c| c.is_ascii_digit()) {
            return base.to_string();
        }
    }
    name.to_string()
}

fn collect_slice_len_bases(expr: &SharedExpr, out: &mut BTreeSet<String>) {
    match expr {
        SharedExpr::SliceLen { expr: inner, .. } => {
            out.insert(extract_canonical_arg_name(inner));
        }
        SharedExpr::CollectionOp {
            op_name, receiver, ..
        } if matches!(op_name.as_str(), "len" | "size" | "is_empty") => {
            out.insert(extract_canonical_arg_name(receiver));
        }
        SharedExpr::Unary { operand, .. }
        | SharedExpr::Convert { operand, .. }
        | SharedExpr::Fits { value: operand, .. }
        | SharedExpr::Old { expr: operand, .. }
        | SharedExpr::Deref {
            pointer: operand, ..
        } => collect_slice_len_bases(operand, out),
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
        } => {
            collect_slice_len_bases(left, out);
            collect_slice_len_bases(right, out);
        }
        SharedExpr::Conditional {
            condition,
            then_expr,
            else_expr,
            ..
        } => {
            collect_slice_len_bases(condition, out);
            collect_slice_len_bases(then_expr, out);
            collect_slice_len_bases(else_expr, out);
        }
        SharedExpr::Forall {
            lower, upper, body, ..
        }
        | SharedExpr::Exists {
            lower, upper, body, ..
        } => {
            collect_slice_len_bases(lower, out);
            collect_slice_len_bases(upper, out);
            collect_slice_len_bases(body, out);
        }
        SharedExpr::Call { args, .. } => {
            for a in args {
                collect_slice_len_bases(a, out);
            }
        }
        _ => {}
    }
}

fn extract_canonical_arg_name(expr: &SharedExpr) -> String {
    match expr {
        SharedExpr::Parameter { name, .. } => {
            if name == "this" || name == "self" {
                "self".to_string()
            } else {
                strip_ssa_suffix(name)
            }
        }
        SharedExpr::FieldProject {
            receiver, field, ..
        } => format!("{}.{field}", extract_canonical_arg_name(receiver)),
        SharedExpr::Convert { operand, .. } | SharedExpr::Deref { pointer: operand, .. } => {
            extract_canonical_arg_name(operand)
        }
        SharedExpr::Call {
            target_id, args, ..
        } if target_id == "cpp::addr_of" && !args.is_empty() => extract_canonical_arg_name(&args[0]),
        _ => "obj".to_string(),
    }
}

fn is_zero_literal(expr: &SharedExpr) -> bool {
    match expr {
        SharedExpr::Literal { value, .. } => {
            value.as_i64() == Some(0)
                || value.as_u64() == Some(0)
                || value.as_bool() == Some(false)
                || value.is_null()
        }
        SharedExpr::Convert { operand, .. } => is_zero_literal(operand),
        _ => false,
    }
}

fn is_truthy_vc_expr(expr: &VcExpr) -> bool {
    match expr {
        VcExpr::BoolLit(true) => true,
        VcExpr::IntLit { value, .. } => *value != 0,
        _ => false,
    }
}

fn is_falsy_or_null_vc_expr(expr: &VcExpr) -> bool {
    match expr {
        VcExpr::BoolLit(false) | VcExpr::NullLit => true,
        VcExpr::IntLit { value, .. } => *value <= 0,
        _ => false,
    }
}

fn is_resource_acquire_call(short: &str) -> bool {
    let s = short.to_ascii_lowercase();
    matches!(
        s.as_str(),
        "acquire"
            | "acquire_holder"
            | "enter"
            | "gate_enter"
            | "lock"
            | "open_handle"
            | "retain"
            | "ref_inc"
            | "hold"
    ) || s.starts_with("acquire_")
        || s.starts_with("enter_gate")
}

fn is_resource_release_call(short: &str) -> bool {
    let s = short.to_ascii_lowercase();
    matches!(
        s.as_str(),
        "release"
            | "release_holder"
            | "leave"
            | "gate_leave"
            | "unlock"
            | "close_handle"
            | "unref"
            | "ref_dec"
            | "unhold"
    ) || s.starts_with("release_")
        || s.starts_with("leave_gate")
}

fn is_dtor_must_be_idle_field(field: &str) -> bool {
    let f = field.to_ascii_lowercase();
    let trimmed = f.trim_start_matches('_');
    trimmed.contains("pending")
        || trimmed.contains("in_flight")
        || trimmed.contains("inflight")
        || trimmed.contains("subscriber")
        || trimmed.contains("back_ptr")
        || trimmed.contains("backptr")
        || trimmed.contains("active_op")
        || trimmed.contains("write_in_progress")
        || trimmed.contains("read_in_progress")
        || trimmed.contains("op_in_progress")
}

fn is_async_in_flight_flag_field(field: &str) -> bool {
    let f = field.to_ascii_lowercase();
    let trimmed = f.trim_start_matches('_');
    trimmed.contains("in_progress")
        || trimmed.contains("in_flight")
        || trimmed.contains("inflight")
        || trimmed.contains("output_pending")
        || trimmed.contains("write_pending")
        || trimmed.contains("read_pending")
        || trimmed.contains("op_pending")
        || trimmed.contains("op_active")
        || trimmed.contains("write_active")
        || trimmed == "pending_op"
        || trimmed == "pending"
}

fn is_resource_ownership_field(field: &str) -> bool {
    let f = field.to_ascii_lowercase();
    let trimmed = f.trim_start_matches('_');
    matches!(
        trimmed,
        "is_open"
            | "open"
            | "fd"
            | "handle"
            | "data"
            | "ptr"
            | "owned"
            | "locked"
            | "active"
            | "registered"
            | "connected"
    ) || trimmed.ends_with("_fd")
        || trimmed.ends_with("_handle")
        || trimmed.ends_with("_ptr")
        || trimmed.starts_with("is_open")
}

fn is_unsigned_ordered_comparison(expr: &SharedExpr) -> bool {
    match expr {
        SharedExpr::Binary {
            operator,
            left,
            right,
            ..
        } if matches!(operator.as_str(), "<" | "<=" | ">" | ">=") => {
            matches!(
                left.ty(),
                SharedType::Integer { signed: false, .. }
            ) && matches!(
                right.ty(),
                SharedType::Integer { signed: false, .. }
            )
        }
        SharedExpr::Convert { operand, .. } | SharedExpr::Unary { operand, .. } => {
            is_unsigned_ordered_comparison(operand)
        }
        _ => false,
    }
}

fn contains_div_or_shr(expr: &SharedExpr) -> bool {
    match expr {
        SharedExpr::Binary {
            operator,
            left,
            right,
            ..
        } => {
            matches!(operator.as_str(), "/" | ">>")
                || contains_div_or_shr(left)
                || contains_div_or_shr(right)
        }
        SharedExpr::Convert { operand, .. } | SharedExpr::Unary { operand, .. } => {
            contains_div_or_shr(operand)
        }
        _ => false,
    }
}

fn lookup_div_step(
    rhs: &SharedExpr,
    div_steps: &BTreeMap<String, (SharedExpr, Option<SourceSpan>)>,
) -> Option<(SharedExpr, Option<SourceSpan>)> {
    match rhs {
        SharedExpr::Parameter { name, .. } => div_steps
            .get(name)
            .or_else(|| div_steps.get(&strip_ssa_suffix(name)))
            .cloned(),
        SharedExpr::Convert { operand, .. } => lookup_div_step(operand, div_steps),
        _ if contains_div_or_shr(rhs) => Some((rhs.clone(), None)),
        _ => None,
    }
}

fn is_unconditional_negative_retry(
    cond: &SharedExpr,
    rc_vars: &BTreeMap<String, (String, Option<SourceSpan>)>,
) -> bool {
    match cond {
        SharedExpr::Binary {
            operator,
            left,
            right,
            ..
        } if operator == "<" && is_zero_literal(right) => {
            if let SharedExpr::Parameter { name, .. } = left.as_ref() {
                return rc_vars.contains_key(name) || rc_vars.contains_key(&strip_ssa_suffix(name));
            }
            false
        }
        SharedExpr::Convert { operand, .. } => is_unconditional_negative_retry(operand, rc_vars),
        _ => false,
    }
}
