//! Untrusted-input taint propagation & resource-bound / filesystem / FD security
//! Verification Conditions (Issue #637 / VC-7).
//!
//! Operates directly on validated [`contracts_ir::CfgFunction`] CFG/SSA graphs:
//! 1. Path-sensitive SSA taint propagation from `//@ untrusted` parameters/fields
//!    through `Assign`, arithmetic/bitvector ops, casts, `PhiNode`s, `FieldLoad`/`FieldStore`,
//!    `IndexLoad`/`IndexStore`, `SliceCopy`, and taint-preserving calls; clears taint on
//!    explicit sanitizer contracts and tracks dominating validation guards symbolically.
//! 2. Automatic semantic VCs across 8 security classes:
//!    - [`TaintVcKind::BoundedAllocation`]: tainted sizing reaching `malloc`/`calloc`/`realloc`/
//!      `operator new`/`resize`/`reserve`/`allocate` must satisfy `0 <= size <= max_alloc`.
//!    - [`TaintVcKind::BoundedTaintedIndex`]: tainted indices reaching `IndexLoad`/`IndexStore`/
//!      `at`/`dispatch` must satisfy `0 <= idx < count`.
//!    - [`TaintVcKind::NoTaintedAbort`]: `assert()` / `abort()` / `std::terminate()` /
//!      `__assert_fail` must be unreachable/infeasible under all untrusted inputs.
//!    - [`TaintVcKind::BoundedCollectionGrowth`]: tainted-driven loops or branches invoking
//!      `push_back`/`emplace_back`/`emplace`/`insert`/`append` must enforce `size < max_entries`.
//!    - [`TaintVcKind::FramedBodyLimit`]: framed/chunked payload accumulation must enforce
//!      overflow-free `total_bytes + chunk_len <= max_body_size` and reject conflicting
//!      `Content-Length` + `Transfer-Encoding` framing headers.
//!    - [`TaintVcKind::NoTaintedRegex`]: tainted patterns cannot construct regexes and tainted
//!      inputs flowing to `std::regex_match`/`regex_search`/`regexec` must be length-capped.
//!    - [`TaintVcKind::PathTraversal`]: tainted paths reaching FS sinks require separator-safe
//!      containment (`has_prefix && (root_ends_with_slash || path_len == root_len || path[root_len] == '/')`).
//!    - [`TaintVcKind::FdSecurityFlags`]: FD/FS creation calls (`open`/`openat`/`pipe`/`pipe2`/
//!      `socket`/`mkstemp`/`mkostemp`/`mkdir`) enforce `O_CLOEXEC`, `O_NOFOLLOW`, and `O_EXCL`.
//! 3. Every emitted VC is discharged by VC-4's decision procedure ([`solve_vc`]) with
//!    zero-false-positive concrete counterexamples and constructive dual-kernel AnTT proofs
//!    (`0/0` axioms/holes).

use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_ir::{
    ArithmeticDomain, BasicBlock, BlockId, CfgFunction, CfgStmt, CfgTerminator, LoopHeader,
    OverflowMode, SharedExpr, SharedType, SourceSpan, TaintPolicy,
};
use contracts_schema::{AnnotationStatus, ProgressRecord, ProofStatus, TheoremStrength};
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::error::VerifyError;
use crate::model::{DomainFamily, TargetVerdict, VerificationDomain};
use crate::vc::antt_discharge::{build_vc_antt_project, AnTTDischargeTier};
use crate::vc::expr::{int_bounds, ArithOp, CmpOp, VcExpr, VcType};
use crate::vc::solver::{solve_vc, ConcreteCounterexample, SolverOptions, VcOutcome};
use crate::vc::vcgen::{UnsupportedVcDiagnostic, VcKind, VerificationCondition};
use crate::vc::VcResult;

/// Security & resource-bound VC category emitted by VC-7 (#637).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TaintVcKind {
    BoundedAllocation,
    BoundedTaintedIndex,
    NoTaintedAbort,
    BoundedCollectionGrowth,
    FramedBodyLimit,
    NoTaintedRegex,
    PathTraversal,
    FdSecurityFlags,
}

impl TaintVcKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BoundedAllocation => "bounded-allocation",
            Self::BoundedTaintedIndex => "bounded-tainted-index",
            Self::NoTaintedAbort => "no-tainted-abort",
            Self::BoundedCollectionGrowth => "bounded-collection-growth",
            Self::FramedBodyLimit => "framed-body-limit",
            Self::NoTaintedRegex => "no-tainted-regex",
            Self::PathTraversal => "path-traversal",
            Self::FdSecurityFlags => "fd-security-flags",
        }
    }
}

/// Platform POSIX flag bit definitions used by [`TaintVcKind::FdSecurityFlags`].
/// Defaults match Linux x86_64 `<fcntl.h>` / `<sys/socket.h>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct FdFlagBits {
    pub o_creat: i128,
    pub o_excl: i128,
    pub o_trunc: i128,
    pub o_nofollow: i128,
    pub o_cloexec: i128,
    pub sock_cloexec: i128,
}

impl Default for FdFlagBits {
    fn default() -> Self {
        Self {
            o_creat: 0x0000_0040,
            o_excl: 0x0000_0080,
            o_trunc: 0x0000_0200,
            o_nofollow: 0x0002_0000,
            o_cloexec: 0x0008_0000,
            sock_cloexec: 0x0008_0000,
        }
    }
}

/// Configuration for VC-7 taint & resource-bound verification.
#[derive(Debug, Clone)]
pub struct TaintVcOptions {
    /// Maximum symbolic CFG paths explored before failing closed.
    pub max_paths: usize,
    /// Maximum constant-guard iterations for exact unrolling of unannotated loops.
    pub max_loop_unroll: usize,
    /// Default allocation upper bound (bytes/elements) when `policy.max_alloc` is unset.
    pub default_max_alloc: i128,
    /// Default collection / wire-cache entry cap when `policy.max_entries` is unset.
    pub default_max_entries: i128,
    /// Default cumulative framed/chunked body-size cap when `policy.max_body_size` is unset.
    pub default_max_body_size: i128,
    /// Default max untrusted input length for regex sinks when `policy.max_regex_input` is unset.
    pub default_max_regex_input: i128,
    /// Optional policy override merged on top of `cfg.taint_policy()`.
    pub policy_override: Option<TaintPolicy>,
    /// POSIX flag bit values for FD security checks.
    pub fd_flags: FdFlagBits,
    /// VC-4 solver options.
    pub solver: SolverOptions,
    /// AnTT project name used when emitting constructive dual-kernel proofs.
    pub antt_project_name: String,
}

impl Default for TaintVcOptions {
    fn default() -> Self {
        Self {
            max_paths: 256,
            max_loop_unroll: 16,
            default_max_alloc: 16 * 1024 * 1024,
            default_max_entries: 4096,
            default_max_body_size: 16 * 1024 * 1024,
            default_max_regex_input: 4096,
            policy_override: None,
            fd_flags: FdFlagBits::default(),
            solver: SolverOptions::default(),
            antt_project_name: "vc7_taint_proof".to_string(),
        }
    }
}

/// Auditable taint propagation / sanitization step recorded along a CFG path.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaintFlowEdge {
    pub block: BlockId,
    pub target: String,
    pub origins: BTreeSet<String>,
    pub kind: String,
}

/// Generated VC-7 obligation paired with its security classification and taint provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaintVcObligation {
    pub taint_kind: TaintVcKind,
    pub taint_origins: BTreeSet<String>,
    pub sink_symbol: String,
    pub vc: VerificationCondition,
}

/// Output of VC-7 taint VC generation prior to solving.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaintVcGenerationResult {
    pub function_id: String,
    pub symbol: String,
    pub cfg_fingerprint: String,
    pub policy: TaintPolicy,
    pub taint_flows: Vec<TaintFlowEdge>,
    pub obligations: Vec<TaintVcObligation>,
    pub unsupported: Vec<UnsupportedVcDiagnostic>,
}

/// Paired VC-7 obligation and VC-4 decision-procedure outcome.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaintVcResult {
    pub taint_kind: TaintVcKind,
    pub taint_origins: BTreeSet<String>,
    pub sink_symbol: String,
    pub vc: VerificationCondition,
    pub outcome: VcOutcome,
}

/// Complete VC-7 taint & resource-bound verification report for one [`CfgFunction`].
#[derive(Debug, Clone)]
pub struct TaintVcReport {
    pub function_id: String,
    pub symbol: String,
    pub source_file: String,
    pub cfg_fingerprint: String,
    pub policy: TaintPolicy,
    pub taint_flows: Vec<TaintFlowEdge>,
    pub overall_status: ProofStatus,
    pub vc_results: Vec<TaintVcResult>,
    pub counterexamples: Vec<ConcreteCounterexample>,
    pub unsupported_constructs: Vec<UnsupportedVcDiagnostic>,
    pub unknown_reasons: Vec<String>,
    pub theorem_strength: Option<TheoremStrength>,
    pub antt_project: Option<AnTTProjectInput>,
    pub antt_theorem_tiers: BTreeMap<String, AnTTDischargeTier>,
    pub antt_receipt: Option<AnTTReceipt>,
    pub diagnostic: Option<String>,
}

impl TaintVcReport {
    pub fn all_vcs_proved(&self) -> bool {
        !self.vc_results.is_empty()
            && self.unsupported_constructs.is_empty()
            && self.counterexamples.is_empty()
            && self.unknown_reasons.is_empty()
            && self.vc_results.iter().all(|r| r.outcome.is_proved())
    }

    pub fn refuted_kinds(&self) -> BTreeSet<TaintVcKind> {
        self.vc_results
            .iter()
            .filter(|r| r.outcome.is_refuted())
            .map(|r| r.taint_kind)
            .collect()
    }

    pub fn proved_kinds(&self) -> BTreeSet<TaintVcKind> {
        self.vc_results
            .iter()
            .filter(|r| r.outcome.is_proved())
            .map(|r| r.taint_kind)
            .collect()
    }

    pub fn to_vc_results(&self) -> Vec<VcResult> {
        self.vc_results
            .iter()
            .map(|r| VcResult {
                vc: r.vc.clone(),
                outcome: r.outcome.clone(),
            })
            .collect()
    }

    pub fn to_target_verdict(&self) -> TargetVerdict {
        let theorem_names = self
            .antt_project
            .as_ref()
            .map(|p| p.shown_theorems.clone())
            .unwrap_or_default();

        let (proof_status, theorem_strength) = match (self.overall_status, &self.antt_receipt) {
            (ProofStatus::Proved, Some(r))
                if super::receipt_matches_vcs(
                    self.antt_project.as_ref(),
                    &self.cfg_fingerprint,
                    &self.to_vc_results(),
                    r,
                ) =>
            {
                (ProofStatus::Proved, Some(TheoremStrength::SemanticVcProved))
            }
            (ProofStatus::Proved, _) => (ProofStatus::Unproved, None),
            (other, _) => (other, None),
        };

        TargetVerdict {
            unwind_path: None,
            target_id: self.function_id.clone(),
            qualified_name: self.symbol.clone(),
            source_file: self.source_file.clone(),
            domain: VerificationDomain::Structured,
            family: DomainFamily::Verification,
            annotation_status: AnnotationStatus::Ready,
            proof_status,
            theorem_names,
            active_boundaries: Vec::new(),
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: Vec::new(),
            },
            async_progress: None,
            conjunct_receipts: Vec::new(),
            antt_receipt: self
                .antt_receipt
                .clone()
                .filter(|_| proof_status == ProofStatus::Proved),
            theorem_strength,
            unlowered_clause_count: 0,
            counterexamples: self.counterexamples.clone(),
            diagnostic: self.diagnostic.clone(),
        }
    }
}

/// Extract `//@ untrusted`, `//@ max_alloc`, `//@ max_entries`, and `//@ max_body_size`
/// directives from a parsed sidecar [`TargetBlock`], attach the resulting [`TaintPolicy`]
/// onto `cfg`, and re-seal `cfg`'s canonical fingerprint.
pub fn attach_sidecar_taint_policy(
    cfg: &mut CfgFunction,
    target: &TargetBlock,
) -> Result<TaintPolicy, VerifyError> {
    let mut policy = cfg.taint_policy()?;
    let untrusted = target
        .parsed_untrusted_params()
        .map_err(|e| VerifyError::IntegrityViolation(format!("invalid //@ untrusted: {e}")))?;
    for u in untrusted {
        policy.untrusted_params.insert(u);
    }
    if let Some(c) = target.max_alloc_clauses().last() {
        let val = c.text.trim().parse::<i128>().map_err(|e| {
            VerifyError::IntegrityViolation(format!(
                "//@ max_alloc `{}` must be an integer literal: {e}",
                c.text
            ))
        })?;
        policy.max_alloc = Some(val);
    }
    if let Some(c) = target.max_entries_clauses().last() {
        let val = c.text.trim().parse::<i128>().map_err(|e| {
            VerifyError::IntegrityViolation(format!(
                "//@ max_entries `{}` must be an integer literal: {e}",
                c.text
            ))
        })?;
        policy.max_entries = Some(val);
    }
    if let Some(c) = target.max_body_size_clauses().last() {
        let val = c.text.trim().parse::<i128>().map_err(|e| {
            VerifyError::IntegrityViolation(format!(
                "//@ max_body_size `{}` must be an integer literal: {e}",
                c.text
            ))
        })?;
        policy.max_body_size = Some(val);
    }
    cfg.set_taint_policy(&policy)?;
    *cfg = cfg.clone().seal()?;
    Ok(policy)
}

#[derive(Debug, Clone)]
enum PathPredicateInfo {
    PrefixMatch {
        path_base: String,
        root_base: String,
        root_ends_with_slash: bool,
        safe_separator_included: bool,
    },
    RootEndsWithSlash {
        root_base: String,
    },
}

#[derive(Debug, Clone, Default)]
struct LoopMemorySummary {
    fields: BTreeMap<(String, String), VcType>,
    arrays: BTreeMap<String, VcType>,
    grown_colls: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
struct PathContainmentRecord {
    root_base: String,
    prefix_checked: bool,
    root_ends_with_slash_var: Option<VcExpr>,
    root_ends_with_slash_const: bool,
    safe_separator_included: bool,
    path_len_expr: Option<VcExpr>,
    root_len_expr: Option<VcExpr>,
    boundary_char_expr: Option<VcExpr>,
}

#[derive(Debug, Clone)]
struct SymTaintState {
    ssa_env: BTreeMap<String, VcExpr>,
    latest_var: BTreeMap<String, VcExpr>,
    fields: BTreeMap<(String, String), VcExpr>,
    arrays: BTreeMap<String, VcExpr>,
    array_lens: BTreeMap<String, VcExpr>,
    /// Symbolic collection sizes (entries count) keyed by canonical receiver name.
    coll_sizes: BTreeMap<String, VcExpr>,
    /// Track SSA variable -> taint origin set.
    tainted_ssa: BTreeMap<String, BTreeSet<String>>,
    /// Track base source variable -> taint origin set.
    tainted_vars: BTreeMap<String, BTreeSet<String>>,
    /// Track `(base, field)` -> taint origin set.
    tainted_fields: BTreeMap<(String, String), BTreeSet<String>>,
    /// Track `array_base` -> taint origin set.
    tainted_arrays: BTreeMap<String, BTreeSet<String>>,
    /// Taint origins of any enclosing branch/loop condition dominating this path.
    control_taint: BTreeSet<String>,
    /// Active loop depth driven by tainted input.
    tainted_loop_depth: usize,
    /// Track regex objects constructed from tainted patterns (`var_name -> origins`).
    tainted_regex_objs: BTreeMap<String, BTreeSet<String>>,
    /// Track boolean SSA vars representing path prefix / trailing-slash checks.
    path_pred_vars: BTreeMap<String, PathPredicateInfo>,
    /// Active path-containment facts per tainted path base variable.
    path_containment: BTreeMap<String, PathContainmentRecord>,
    /// Track string literals bound to SSA/base vars (unquoted content).
    string_literals: BTreeMap<String, String>,
    /// Accumulated path conditions.
    premises: Vec<VcExpr>,
    /// Visited basic blocks along this path.
    cfg_path: Vec<BlockId>,
    /// Loop unroll iteration counters per loop header block.
    loop_iters: BTreeMap<BlockId, usize>,
    /// Active loop headers already entered abstractly/inductively (stop on back-edge).
    active_loops: BTreeSet<BlockId>,
}

struct TaintVcGenContext<'a> {
    cfg: &'a CfgFunction,
    block_map: BTreeMap<BlockId, &'a BasicBlock>,
    /// Pre-scanned `(canon_base -> (len_field_name, ty))` for structs that have a `.len`/`.length`/`.size` field.
    observed_len_fields: BTreeMap<String, (String, VcType)>,
    policy: TaintPolicy,
    options: &'a TaintVcOptions,
    free_vars: BTreeMap<String, VcType>,
    entry_ssa: BTreeMap<String, VcExpr>,
    entry_fields: BTreeMap<(String, String), VcExpr>,
    entry_arrays: BTreeMap<String, VcExpr>,
    entry_array_lens: BTreeMap<String, VcExpr>,
    var_domain_premises: BTreeMap<String, Vec<VcExpr>>,
    taint_flows: Vec<TaintFlowEdge>,
    obligations: Vec<TaintVcObligation>,
    unsupported: Vec<UnsupportedVcDiagnostic>,
    next_vc_idx: usize,
    next_fresh_idx: usize,
    paths_explored: usize,
    completed_clean_paths: Vec<Vec<BlockId>>,
}

impl<'a> TaintVcGenContext<'a> {
    fn new(cfg: &'a CfgFunction, policy: TaintPolicy, options: &'a TaintVcOptions) -> Self {
        let block_map = cfg.blocks.iter().map(|bb| (bb.id, bb)).collect();
        let mut observed_len_fields = BTreeMap::new();
        for bb in &cfg.blocks {
            for stmt in &bb.statements {
                if let CfgStmt::FieldLoad {
                    target,
                    base,
                    field,
                    ..
                } = stmt
                {
                    if matches!(field.as_str(), "len" | "length" | "size") {
                        let cb = canonical_base_name(base);
                        observed_len_fields
                            .entry(cb)
                            .or_insert_with(|| (field.clone(), VcType::from_shared(&target.ty)));
                    }
                }
            }
        }
        Self {
            cfg,
            block_map,
            observed_len_fields,
            policy,
            options,
            free_vars: BTreeMap::new(),
            entry_ssa: BTreeMap::new(),
            entry_fields: BTreeMap::new(),
            entry_arrays: BTreeMap::new(),
            entry_array_lens: BTreeMap::new(),
            var_domain_premises: BTreeMap::new(),
            taint_flows: Vec::new(),
            obligations: Vec::new(),
            unsupported: Vec::new(),
            next_vc_idx: 0,
            next_fresh_idx: 0,
            paths_explored: 0,
            completed_clean_paths: Vec::new(),
        }
    }

    fn effective_max_alloc(&self) -> i128 {
        self.policy
            .max_alloc
            .unwrap_or(self.options.default_max_alloc)
    }

    fn effective_max_entries(&self) -> i128 {
        self.policy
            .max_entries
            .unwrap_or(self.options.default_max_entries)
    }

    fn effective_max_body_size(&self) -> i128 {
        self.policy
            .max_body_size
            .unwrap_or(self.options.default_max_body_size)
    }

    fn effective_max_regex_input(&self) -> i128 {
        self.policy
            .max_regex_input
            .unwrap_or(self.options.default_max_regex_input)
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
        let name = format!("{prefix}__t{idx}");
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

    fn read_field(
        &mut self,
        state: &mut SymTaintState,
        canon_base: &str,
        field: &str,
        ty: VcType,
    ) -> VcExpr {
        let key = (canon_base.to_string(), field.to_string());
        if let Some(expr) = state.fields.get(&key) {
            return expr.clone();
        }
        let init = self.initial_field_var(canon_base, field, ty);
        state.fields.insert(key, init.clone());
        init
    }

    fn read_array(
        &mut self,
        state: &mut SymTaintState,
        canon_base: &str,
        elem_ty: VcType,
    ) -> VcExpr {
        if let Some(expr) = state.arrays.get(canon_base) {
            return expr.clone();
        }
        let init = self.initial_array_var(canon_base, elem_ty);
        state.arrays.insert(canon_base.to_string(), init.clone());
        init
    }

    fn read_array_len(&mut self, state: &mut SymTaintState, canon_base: &str) -> VcExpr {
        if let Some(expr) = state.array_lens.get(canon_base) {
            return expr.clone();
        }
        let init = self.initial_array_len_var(canon_base);
        state
            .array_lens
            .insert(canon_base.to_string(), init.clone());
        init
    }

    fn read_coll_size(&mut self, state: &mut SymTaintState, canon_base: &str) -> VcExpr {
        if let Some(expr) = state.coll_sizes.get(canon_base) {
            return expr.clone();
        }
        // Prefer an observed `count`/`size`/`entries`/`len` field if already tracked on `canon_base`.
        for fname in ["count", "size", "entries", "len", "length", "num_entries"] {
            if let Some(fexpr) = state.fields.get(&(canon_base.to_string(), fname.to_string())) {
                let cloned = fexpr.clone();
                state
                    .coll_sizes
                    .insert(canon_base.to_string(), cloned.clone());
                return cloned;
            }
        }
        let init = self.read_array_len(state, canon_base);
        state
            .coll_sizes
            .insert(canon_base.to_string(), init.clone());
        init
    }

    fn record_flow(
        &mut self,
        block: BlockId,
        target: impl Into<String>,
        origins: &BTreeSet<String>,
        kind: &str,
    ) {
        self.taint_flows.push(TaintFlowEdge {
            block,
            target: target.into(),
            origins: origins.clone(),
            kind: kind.to_string(),
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_taint_vc(
        &mut self,
        taint_kind: TaintVcKind,
        taint_origins: BTreeSet<String>,
        sink_symbol: String,
        description: String,
        clause_text: String,
        source_span: Option<SourceSpan>,
        state: &SymTaintState,
        extra_premises: &[VcExpr],
        goal: VcExpr,
        observed_exprs: BTreeMap<String, VcExpr>,
    ) {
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

        let mut used_vars: BTreeMap<String, VcType> = BTreeMap::new();
        for p in &premises {
            p.collect_free_vars(&mut used_vars);
        }
        simplified_goal.collect_free_vars(&mut used_vars);
        for obs in observed_exprs.values() {
            obs.collect_free_vars(&mut used_vars);
        }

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
        domain_premises.extend(premises);

        let mut free_vars = BTreeMap::new();
        for (name, inferred_ty) in used_vars {
            let ty = self.free_vars.get(&name).cloned().unwrap_or(inferred_ty);
            free_vars.insert(name, ty);
        }

        let vc = VerificationCondition {
            id: format!("taint_vc_{idx}_{}", taint_kind.as_str().replace('-', "_")),
            kind: VcKind::Assertion,
            description,
            clause_text,
            source_span,
            cfg_path: state.cfg_path.clone(),
            free_vars,
            premises: domain_premises,
            goal: simplified_goal,
            observed_exprs,
        };

        self.obligations.push(TaintVcObligation {
            taint_kind,
            taint_origins,
            sink_symbol,
            vc,
        });
    }

    fn lower_expr(
        &mut self,
        expr: &SharedExpr,
        state: &mut SymTaintState,
        is_contract: bool,
        in_old: bool,
    ) -> VcExpr {
        match expr {
            SharedExpr::Literal { value, ty } => lower_literal(value, ty),
            SharedExpr::Parameter { name, ty } => {
                let vc_ty = VcType::from_shared(ty);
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
                self.declare_var("result".to_string(), VcType::from_shared(ty))
            }
            SharedExpr::Old { expr: inner, .. } => self.lower_expr(inner, state, true, true),
            SharedExpr::Unary {
                operator,
                operand,
                ty,
            } => {
                let sub = self.lower_expr(operand, state, is_contract, in_old);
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
                let l = self.lower_expr(left, state, is_contract, in_old);
                let r = self.lower_expr(right, state, is_contract, in_old);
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
                let a = self.lower_expr(antecedent, state, is_contract, in_old);
                let b = self.lower_expr(consequent, state, is_contract, in_old);
                VcExpr::implies(coerce_to_bool(a), coerce_to_bool(b))
            }
            SharedExpr::Convert { rule, operand, ty } => {
                let sub = self.lower_expr(operand, state, is_contract, in_old);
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
                let c = self.lower_expr(condition, state, is_contract, in_old);
                let t = self.lower_expr(then_expr, state, is_contract, in_old);
                let e = self.lower_expr(else_expr, state, is_contract, in_old);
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
                let v = self.lower_expr(value, state, is_contract, in_old);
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
                let l = self.lower_expr(left, state, is_contract, in_old);
                let r = self.lower_expr(right, state, is_contract, in_old);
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
                let c = self.lower_expr(condition, state, is_contract, in_old);
                let b = self.lower_expr(body, state, is_contract, in_old);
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
                let idx = self.lower_expr(index, state, is_contract, in_old);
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
                VcExpr::machine_lit(i128::from(sizeof_shared_type(target_type)), 64, false)
            }
            SharedExpr::Call {
                target_id,
                args,
                ty,
                ..
            } => {
                if target_id == "cpp::addr_of" && args.len() == 1 {
                    return self.lower_expr(&args[0], state, is_contract, in_old);
                }
                let lowered_args: Vec<VcExpr> = args
                    .iter()
                    .map(|a| self.lower_expr(a, state, is_contract, in_old))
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
                let mut lowered = vec![self.lower_expr(receiver, state, is_contract, in_old)];
                for a in args {
                    lowered.push(self.lower_expr(a, state, is_contract, in_old));
                }
                VcExpr::UninterpretedCall {
                    name: format!("coll::{op_name}"),
                    args: lowered,
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::StructUpdate {
                base,
                field,
                value,
                ty,
                ..
            } => {
                let b = self.lower_expr(base, state, is_contract, in_old);
                let v = self.lower_expr(value, state, is_contract, in_old);
                VcExpr::UninterpretedCall {
                    name: format!("struct_update::{field}"),
                    args: vec![b, v],
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::CursorSplit { buffer, offset, ty } => {
                let b = self.lower_expr(buffer, state, is_contract, in_old);
                let o = self.lower_expr(offset, state, is_contract, in_old);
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
                    .map(|g| vec![self.lower_expr(g, state, is_contract, in_old)])
                    .unwrap_or_default();
                VcExpr::UninterpretedCall {
                    name: format!("async::{from_state}->{to_state}"),
                    args,
                    ty: VcType::from_shared(ty),
                }
            }
            SharedExpr::Forall {
                var,
                lower,
                upper,
                inclusive,
                body,
                ..
            } => {
                let lo = self.lower_expr(lower, state, is_contract, in_old);
                let hi = self.lower_expr(upper, state, is_contract, in_old);
                let b = self.lower_expr(body, state, is_contract, in_old);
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
                let lo = self.lower_expr(lower, state, is_contract, in_old);
                let hi = self.lower_expr(upper, state, is_contract, in_old);
                let b = self.lower_expr(body, state, is_contract, in_old);
                VcExpr::Exists {
                    var: var.clone(),
                    lower: Box::new(lo),
                    upper: Box::new(hi),
                    inclusive: *inclusive,
                    body: Box::new(coerce_to_bool(b)),
                }
            }
        }
    }

    /// Compute the exact set of untrusted taint origins flowing into `expr` under `state`.
    fn expr_taint(&self, expr: &SharedExpr, state: &SymTaintState) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.collect_expr_taint(expr, state, &mut out);
        out
    }

    fn collect_expr_taint(
        &self,
        expr: &SharedExpr,
        state: &SymTaintState,
        out: &mut BTreeSet<String>,
    ) {
        match expr {
            SharedExpr::Literal { .. } | SharedExpr::Result { .. } | SharedExpr::SizeOf { .. } => {}
            SharedExpr::Parameter { name, .. } => {
                if let Some(t) = state.tainted_ssa.get(name) {
                    out.extend(t.iter().cloned());
                } else if let Some(t) = state.tainted_vars.get(name) {
                    out.extend(t.iter().cloned());
                } else if name == "self" {
                    if let Some(t) = state.tainted_vars.get("this") {
                        out.extend(t.iter().cloned());
                    }
                }
                // If this parameter is an array whose elements became tainted:
                if let Some(t) = state.tainted_arrays.get(name) {
                    out.extend(t.iter().cloned());
                }
            }
            SharedExpr::Unary { operand, .. }
            | SharedExpr::Convert { operand, .. }
            | SharedExpr::Fits { value: operand, .. }
            | SharedExpr::Old { expr: operand, .. }
            | SharedExpr::Deref {
                pointer: operand, ..
            }
            | SharedExpr::SliceLen { expr: operand, .. } => {
                self.collect_expr_taint(operand, state, out);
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
            | SharedExpr::CursorSplit {
                buffer: left,
                offset: right,
                ..
            } => {
                self.collect_expr_taint(left, state, out);
                self.collect_expr_taint(right, state, out);
            }
            SharedExpr::Conditional {
                condition,
                then_expr,
                else_expr,
                ..
            } => {
                self.collect_expr_taint(condition, state, out);
                self.collect_expr_taint(then_expr, state, out);
                self.collect_expr_taint(else_expr, state, out);
            }
            SharedExpr::FieldProject {
                receiver, field, ..
            } => {
                let base = canonical_base_name(receiver);
                if let Some(t) = state.tainted_fields.get(&(base, field.clone())) {
                    out.extend(t.iter().cloned());
                }
                self.collect_expr_taint(receiver, state, out);
            }
            SharedExpr::StructUpdate { base, value, .. } => {
                self.collect_expr_taint(base, state, out);
                self.collect_expr_taint(value, state, out);
            }
            SharedExpr::Index { base, index, .. } => {
                let canon = canonical_base_name(base);
                if let Some(t) = state.tainted_arrays.get(&canon) {
                    out.extend(t.iter().cloned());
                }
                self.collect_expr_taint(base, state, out);
                self.collect_expr_taint(index, state, out);
            }
            SharedExpr::Call {
                target_id, args, ..
            } => {
                if self.is_sanitizer(target_id) {
                    return;
                }
                for a in args {
                    self.collect_expr_taint(a, state, out);
                }
            }
            SharedExpr::CollectionOp { receiver, args, .. } => {
                self.collect_expr_taint(receiver, state, out);
                for a in args {
                    self.collect_expr_taint(a, state, out);
                }
            }
            SharedExpr::AsyncTransition { guard, .. } => {
                if let Some(g) = guard {
                    self.collect_expr_taint(g, state, out);
                }
            }
            SharedExpr::Forall {
                lower, upper, body, ..
            }
            | SharedExpr::Exists {
                lower, upper, body, ..
            } => {
                self.collect_expr_taint(lower, state, out);
                self.collect_expr_taint(upper, state, out);
                self.collect_expr_taint(body, state, out);
            }
        }
    }

    fn is_sanitizer(&self, symbol: &str) -> bool {
        let short = short_symbol(symbol);
        self.policy.sanitizers.contains(symbol) || self.policy.sanitizers.contains(short)
    }

    fn apply_phis(
        &mut self,
        bb: &BasicBlock,
        prev_block: Option<BlockId>,
        state: &mut SymTaintState,
    ) {
        let Some(pred) = prev_block else {
            return;
        };
        let mut updates = Vec::new();
        for phi in &bb.phis {
            if let Some(inc) = phi.incoming.iter().find(|i| i.predecessor == pred) {
                let val = self.lower_expr(&inc.value, state, false, false);
                let taint = self.expr_taint(&inc.value, state);
                updates.push((phi.target.ssa_name(), phi.target.name.clone(), val, taint));
            }
        }
        for (ssa_name, base_name, val, taint) in updates {
            state.ssa_env.insert(ssa_name.clone(), val.clone());
            state.latest_var.insert(base_name.clone(), val);
            if taint.is_empty() {
                state.tainted_ssa.remove(&ssa_name);
                state.tainted_vars.remove(&base_name);
            } else {
                self.record_flow(bb.id, &ssa_name, &taint, "phi");
                state.tainted_ssa.insert(ssa_name, taint.clone());
                state.tainted_vars.insert(base_name, taint);
            }
        }
    }

    fn explore_block(
        &mut self,
        block_id: BlockId,
        prev_block: Option<BlockId>,
        mut state: SymTaintState,
    ) {
        if self.paths_explored >= self.options.max_paths {
            self.unsupported.push(UnsupportedVcDiagnostic {
                block: block_id,
                construct: "path_budget_exceeded".to_string(),
                reason: format!(
                    "VC-7 taint symbolic path budget ({}) exceeded while exploring `{}`",
                    self.options.max_paths, self.cfg.symbol
                ),
                span: None,
            });
            return;
        }

        let Some(bb) = self.block_map.get(&block_id).copied() else {
            return;
        };

        // Stop cleanly if we returned to an already-active loop header via back-edge.
        if state.active_loops.contains(&block_id) {
            self.paths_explored += 1;
            return;
        }

        if let Some(lh) = &bb.loop_header {
            self.handle_loop_header(bb, lh, prev_block, state);
            return;
        }

        self.apply_phis(bb, prev_block, &mut state);
        state.cfg_path.push(block_id);
        self.execute_block_body_and_terminator(bb, state);
    }

    fn handle_loop_header(
        &mut self,
        bb: &BasicBlock,
        lh: &LoopHeader,
        prev_block: Option<BlockId>,
        mut state: SymTaintState,
    ) {
        let is_back_edge = prev_block.is_some_and(|p| lh.back_edges.contains(&p));

        // 1. Try exact constant-guard unrolling when there are no explicit invariants and
        //    the condition simplifies to a concrete boolean literal.
        if lh.invariants.is_empty() {
            let iter_count = state.loop_iters.get(&bb.id).copied().unwrap_or(0);
            if iter_count <= self.options.max_loop_unroll {
                let mut probe = state.clone();
                self.apply_phis(bb, prev_block, &mut probe);
                if let CfgTerminator::Branch { condition, .. } = &bb.terminator {
                    // Check if header statements are side-effect-free assignments and condition is concrete.
                    let header_simple = bb.statements.iter().all(|s| {
                        matches!(s, CfgStmt::Assign { .. } | CfgStmt::Assume { .. })
                    });
                    if header_simple {
                        for s in &bb.statements {
                            if let CfgStmt::Assign { target, value, .. } = s {
                                let v = self.lower_expr(value, &mut probe, false, false).simplify();
                                probe.ssa_env.insert(target.ssa_name(), v.clone());
                                probe.latest_var.insert(target.name.clone(), v);
                            }
                        }
                        let c = coerce_to_bool(self.lower_expr(condition, &mut probe, false, false))
                            .simplify();
                        if matches!(c, VcExpr::BoolLit(_)) {
                            state.loop_iters.insert(bb.id, iter_count + 1);
                            self.apply_phis(bb, prev_block, &mut state);
                            state.cfg_path.push(bb.id);
                            if !self.execute_statements(bb, &mut state) {
                                return;
                            }
                            if let CfgTerminator::Branch {
                                then_block,
                                else_block,
                                ..
                            } = &bb.terminator
                            {
                                if c == VcExpr::BoolLit(true) {
                                    self.explore_block(*then_block, Some(bb.id), state);
                                } else {
                                    state.loop_iters.remove(&bb.id);
                                    self.explore_block(*else_block, Some(bb.id), state);
                                }
                                return;
                            }
                        }
                    }
                }
            }
        }

        if is_back_edge {
            self.paths_explored += 1;
            return;
        }

        // 2. Sound over-approximating loop abstraction (with explicit invariants if provided,
        //    or havoced symbolic iteration + taint fixed-point over `lh.body_blocks`).
        let mut loop_state = state;
        self.apply_phis(bb, prev_block, &mut loop_state);
        loop_state.cfg_path.push(bb.id);

        // Compute loop-body taint fixed-point so loop-carried taint is sound.
        self.propagate_loop_taint_fixpoint(bb, lh, &mut loop_state);

        // Havoc all header phi targets with fresh symbolic vars preserving type bounds and taint.
        for phi in &bb.phis {
            let ty = VcType::from_shared(&phi.target.ty);
            let havoc = self.fresh_var(&format!("loop_{}", phi.target.name), ty);
            loop_state
                .ssa_env
                .insert(phi.target.ssa_name(), havoc.clone());
            loop_state
                .latest_var
                .insert(phi.target.name.clone(), havoc);
        }

        // Havoc loop-modified fields, arrays, and collection sizes so unbounded loops
        // cannot hide growth or overflow behind initial-iteration values.
        let summary = self.collect_loop_writes_and_growth(lh);
        for ((base, field), ty) in summary.fields {
            let havoc = self.fresh_var(&format!("loop_field_{base}_{field}"), ty);
            loop_state
                .fields
                .insert((base.clone(), field.clone()), havoc);
        }
        for (arr_base, elem_ty) in summary.arrays {
            let havoc = self.fresh_var(
                &format!("loop_arr_{arr_base}"),
                VcType::Array {
                    elem: Box::new(elem_ty),
                },
            );
            loop_state.arrays.insert(arr_base, havoc);
        }
        for coll_base in summary.grown_colls {
            let havoc_len = self.fresh_var(
                &format!("loop_len_{coll_base}"),
                VcType::machine_int(64, false),
            );
            loop_state
                .array_lens
                .insert(coll_base.clone(), havoc_len.clone());
            loop_state.coll_sizes.insert(coll_base, havoc_len);
        }

        // Assume explicit loop invariants if provided.
        for inv in &lh.invariants {
            let inv_expr = self.lower_expr(inv, &mut loop_state, true, false);
            loop_state.premises.push(coerce_to_bool(inv_expr).simplify());
        }

        if !self.execute_statements(bb, &mut loop_state) {
            return;
        }

        loop_state.active_loops.insert(bb.id);

        let body_set: BTreeSet<BlockId> = lh.body_blocks.iter().copied().collect();
        match &bb.terminator {
            CfgTerminator::Branch {
                condition,
                then_block,
                else_block,
                ..
            } => {
                let cond_taint = self.expr_taint(condition, &loop_state);
                let cond =
                    coerce_to_bool(self.lower_expr(condition, &mut loop_state, false, false))
                        .simplify();

                // Then branch.
                if cond != VcExpr::BoolLit(false) {
                    let mut then_st = loop_state.clone();
                    if cond != VcExpr::BoolLit(true) {
                        then_st.premises.push(cond.clone());
                    }
                    if body_set.contains(then_block) {
                        if !cond_taint.is_empty() {
                            then_st.control_taint.extend(cond_taint.iter().cloned());
                            then_st.tainted_loop_depth += 1;
                        }
                    } else {
                        then_st.active_loops.remove(&bb.id);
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
                        if !cond_taint.is_empty() {
                            else_st.control_taint.extend(cond_taint);
                            else_st.tainted_loop_depth += 1;
                        }
                    } else {
                        else_st.active_loops.remove(&bb.id);
                    }
                    self.explore_block(*else_block, Some(bb.id), else_st);
                }
            }
            _ => {
                self.execute_terminator(bb, loop_state);
            }
        }
    }

    fn propagate_loop_taint_fixpoint(
        &self,
        header_bb: &BasicBlock,
        lh: &LoopHeader,
        state: &mut SymTaintState,
    ) {
        let mut all_blocks: Vec<BlockId> = vec![header_bb.id];
        for &bid in &lh.body_blocks {
            if !all_blocks.contains(&bid) {
                all_blocks.push(bid);
            }
        }
        // Bounded monotonic fixed-point over loop body statements & phis.
        for _ in 0..8 {
            let mut changed = false;
            for &bid in &all_blocks {
                let Some(bb) = self.block_map.get(&bid) else {
                    continue;
                };
                for phi in &bb.phis {
                    let mut merged = BTreeSet::new();
                    for inc in &phi.incoming {
                        merged.extend(self.expr_taint(&inc.value, state));
                    }
                    if !merged.is_empty() {
                        let entry = state.tainted_ssa.entry(phi.target.ssa_name()).or_default();
                        let prev = entry.len();
                        entry.extend(merged.iter().cloned());
                        if entry.len() > prev {
                            changed = true;
                        }
                        let ventry = state.tainted_vars.entry(phi.target.name.clone()).or_default();
                        let vprev = ventry.len();
                        ventry.extend(merged);
                        if ventry.len() > vprev {
                            changed = true;
                        }
                    }
                }
                for stmt in &bb.statements {
                    match stmt {
                        CfgStmt::Assign { target, value, .. } => {
                            let t = self.expr_taint(value, state);
                            if !t.is_empty() {
                                let e = state.tainted_ssa.entry(target.ssa_name()).or_default();
                                let p = e.len();
                                e.extend(t.iter().cloned());
                                if e.len() > p {
                                    changed = true;
                                }
                                let ve = state.tainted_vars.entry(target.name.clone()).or_default();
                                let vp = ve.len();
                                ve.extend(t);
                                if ve.len() > vp {
                                    changed = true;
                                }
                            }
                        }
                        CfgStmt::FieldLoad {
                            target,
                            base,
                            field,
                            ..
                        } => {
                            let mut t = self.expr_taint(base, state);
                            let cb = canonical_base_name(base);
                            if let Some(ft) = state.tainted_fields.get(&(cb, field.clone())) {
                                t.extend(ft.iter().cloned());
                            }
                            if !t.is_empty() {
                                let e = state.tainted_ssa.entry(target.ssa_name()).or_default();
                                let p = e.len();
                                e.extend(t.iter().cloned());
                                if e.len() > p {
                                    changed = true;
                                }
                                let ve = state.tainted_vars.entry(target.name.clone()).or_default();
                                let vp = ve.len();
                                ve.extend(t);
                                if ve.len() > vp {
                                    changed = true;
                                }
                            }
                        }
                        CfgStmt::FieldStore {
                            base, field, value, ..
                        } => {
                            let t = self.expr_taint(value, state);
                            if !t.is_empty() {
                                let cb = canonical_base_name(base);
                                let e = state.tainted_fields.entry((cb, field.clone())).or_default();
                                let p = e.len();
                                e.extend(t);
                                if e.len() > p {
                                    changed = true;
                                }
                            }
                        }
                        CfgStmt::Call {
                            callee_symbol,
                            args,
                            result_binding: Some(rb),
                            ..
                        } if !self.is_sanitizer(callee_symbol) => {
                            let mut t = BTreeSet::new();
                            for a in args {
                                t.extend(self.expr_taint(a, state));
                            }
                            if !t.is_empty() {
                                let e = state.tainted_ssa.entry(rb.ssa_name()).or_default();
                                let p = e.len();
                                e.extend(t.iter().cloned());
                                if e.len() > p {
                                    changed = true;
                                }
                                let ve = state.tainted_vars.entry(rb.name.clone()).or_default();
                                let vp = ve.len();
                                ve.extend(t);
                                if ve.len() > vp {
                                    changed = true;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn collect_loop_writes_and_growth(&self, lh: &LoopHeader) -> LoopMemorySummary {
        let mut fields = BTreeMap::new();
        let mut arrays = BTreeMap::new();
        let mut grown_colls = BTreeSet::new();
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
                    CfgStmt::Call {
                        callee_symbol,
                        args,
                        ..
                    } if is_collection_growth_sink(callee_symbol) => {
                        if let Some(recv) = args.first() {
                            grown_colls.insert(canonical_base_name(recv));
                        }
                    }
                    _ => {}
                }
            }
        }
        LoopMemorySummary {
            fields,
            arrays,
            grown_colls,
        }
    }

    fn execute_block_body_and_terminator(&mut self, bb: &BasicBlock, mut state: SymTaintState) {
        if !self.execute_statements(bb, &mut state) {
            return;
        }
        self.execute_terminator(bb, state);
    }

    fn execute_statements(&mut self, bb: &BasicBlock, state: &mut SymTaintState) -> bool {
        for stmt in &bb.statements {
            match stmt {
                CfgStmt::Assign { target, value, .. } => {
                    if let Some(lit) = extract_string_literal(value) {
                        state.string_literals.insert(target.ssa_name(), lit.clone());
                        state.string_literals.insert(target.name.clone(), lit);
                    }
                    let v = self.lower_expr(value, state, false, false).simplify();
                    let taint = self.expr_taint(value, state);
                    state.ssa_env.insert(target.ssa_name(), v.clone());
                    state.latest_var.insert(target.name.clone(), v);
                    if taint.is_empty() {
                        state.tainted_ssa.remove(&target.ssa_name());
                        state.tainted_vars.remove(&target.name);
                    } else {
                        self.record_flow(bb.id, target.ssa_name(), &taint, "assign");
                        state.tainted_ssa.insert(target.ssa_name(), taint.clone());
                        state.tainted_vars.insert(target.name.clone(), taint);
                    }
                }
                CfgStmt::FieldLoad {
                    target,
                    base,
                    field,
                    ..
                } => {
                    let canon = canonical_base_name(base);
                    let ty = VcType::from_shared(&target.ty);
                    let v = self.read_field(state, &canon, field, ty);
                    let mut taint = self.expr_taint(base, state);
                    if let Some(ft) = state.tainted_fields.get(&(canon.clone(), field.clone())) {
                        taint.extend(ft.iter().cloned());
                    }
                    state.ssa_env.insert(target.ssa_name(), v.clone());
                    state.latest_var.insert(target.name.clone(), v.clone());
                    if matches!(field.as_str(), "len" | "length" | "size") {
                        state.array_lens.entry(canon.clone()).or_insert_with(|| v.clone());
                    }
                    if matches!(field.as_str(), "count" | "size" | "entries" | "len" | "num_entries") {
                        state.coll_sizes.entry(canon).or_insert(v);
                    }
                    if taint.is_empty() {
                        state.tainted_ssa.remove(&target.ssa_name());
                        state.tainted_vars.remove(&target.name);
                    } else {
                        self.record_flow(bb.id, target.ssa_name(), &taint, "field-load");
                        state.tainted_ssa.insert(target.ssa_name(), taint.clone());
                        state.tainted_vars.insert(target.name.clone(), taint);
                    }
                }
                CfgStmt::FieldStore {
                    base,
                    field,
                    value,
                    span,
                } => {
                    let canon = canonical_base_name(base);
                    let v = self.lower_expr(value, state, false, false).simplify();
                    let taint = self.expr_taint(value, state);
                    let _ = self.initial_field_var(&canon, field, VcType::from_shared(value.ty()));

                    // Check framed/chunked body-size accumulation written directly to a body-total field.
                    if is_body_total_field(field) && !taint.is_empty() {
                        self.check_framed_body_expr(
                            &format!("{canon}.{field}"),
                            &v,
                            &taint,
                            span.clone(),
                            state,
                        );
                    }

                    state.fields.insert((canon.clone(), field.clone()), v.clone());
                    if matches!(field.as_str(), "count" | "size" | "entries" | "len" | "num_entries") {
                        state.coll_sizes.insert(canon.clone(), v);
                    }
                    if taint.is_empty() {
                        state.tainted_fields.remove(&(canon, field.clone()));
                    } else {
                        self.record_flow(bb.id, format!("{canon}.{field}"), &taint, "field-store");
                        state.tainted_fields.insert((canon, field.clone()), taint);
                    }
                }
                CfgStmt::IndexLoad {
                    target,
                    base,
                    index,
                    span,
                } => {
                    let canon = canonical_base_name(base);
                    let elem_ty = VcType::from_shared(&target.ty);
                    let idx_expr = self.lower_expr(index, state, false, false).simplify();
                    let idx_taint = self.expr_taint(index, state);

                    // Check if this is a path boundary character read `path[root.len]`.
                    let bound_as_path_char =
                        self.try_bind_path_boundary_char(&canon, &idx_expr, &target.ssa_name(), &target.name, state);

                    if !bound_as_path_char {
                        if !idx_taint.is_empty() {
                            self.check_tainted_index(
                                &canon,
                                &idx_expr,
                                &idx_taint,
                                &format!("{canon}[idx]"),
                                span.clone(),
                                state,
                            );
                        }
                        let arr = self.read_array(state, &canon, elem_ty.clone());
                        let sel = VcExpr::Select {
                            array: Box::new(arr),
                            index: Box::new(idx_expr),
                            elem_ty,
                        }
                        .simplify();
                        state.ssa_env.insert(target.ssa_name(), sel.clone());
                        state.latest_var.insert(target.name.clone(), sel);
                    }

                    let mut taint = self.expr_taint(base, state);
                    if let Some(at) = state.tainted_arrays.get(&canon) {
                        taint.extend(at.iter().cloned());
                    }
                    taint.extend(idx_taint);
                    if taint.is_empty() {
                        state.tainted_ssa.remove(&target.ssa_name());
                        state.tainted_vars.remove(&target.name);
                    } else {
                        self.record_flow(bb.id, target.ssa_name(), &taint, "index-load");
                        state.tainted_ssa.insert(target.ssa_name(), taint.clone());
                        state.tainted_vars.insert(target.name.clone(), taint);
                    }
                }
                CfgStmt::IndexStore {
                    base,
                    index,
                    value,
                    span,
                } => {
                    let canon = canonical_base_name(base);
                    let elem_ty = VcType::from_shared(value.ty());
                    let idx_expr = self.lower_expr(index, state, false, false).simplify();
                    let idx_taint = self.expr_taint(index, state);
                    if !idx_taint.is_empty() {
                        self.check_tainted_index(
                            &canon,
                            &idx_expr,
                            &idx_taint,
                            &format!("{canon}[idx]="),
                            span.clone(),
                            state,
                        );
                    }
                    let arr = self.read_array(state, &canon, elem_ty);
                    let val = self.lower_expr(value, state, false, false).simplify();
                    let val_taint = self.expr_taint(value, state);
                    let updated = VcExpr::Store {
                        array: Box::new(arr),
                        index: Box::new(idx_expr),
                        value: Box::new(val),
                    };
                    state.arrays.insert(canon.clone(), updated);
                    if !val_taint.is_empty() {
                        self.record_flow(bb.id, format!("{canon}[*]"), &val_taint, "index-store");
                        state
                            .tainted_arrays
                            .entry(canon)
                            .or_default()
                            .extend(val_taint);
                    }
                }
                CfgStmt::SliceCopy {
                    dst,
                    dst_offset,
                    src,
                    src_offset,
                    len,
                    span,
                } => {
                    let dst_name = canonical_base_name(dst);
                    let src_name = canonical_base_name(src);
                    let mut src_taint = self.expr_taint(src, state);
                    if let Some(st) = state.tainted_arrays.get(&src_name) {
                        src_taint.extend(st.iter().cloned());
                    }
                    if !src_taint.is_empty() {
                        self.record_flow(bb.id, format!("{dst_name}[..]"), &src_taint, "slice-copy");
                        state
                            .tainted_arrays
                            .entry(dst_name.clone())
                            .or_default()
                            .extend(src_taint);
                    }
                    let len_taint = self.expr_taint(len, state);
                    if !len_taint.is_empty() {
                        let n = self.lower_expr(len, state, false, false).simplify();
                        let d_off = self.lower_expr(dst_offset, state, false, false).simplify();
                        let _s_off = self.lower_expr(src_offset, state, false, false).simplify();
                        let max_alloc = self.effective_max_alloc();
                        let goal = VcExpr::and(vec![
                            VcExpr::cmp(CmpOp::Ge, n.clone(), VcExpr::int_lit(0)),
                            VcExpr::cmp(CmpOp::Le, n.clone(), VcExpr::int_lit(max_alloc)),
                            VcExpr::cmp(CmpOp::Ge, d_off, VcExpr::int_lit(0)),
                        ]);
                        let mut obs = BTreeMap::new();
                        obs.insert("copy_len".to_string(), n);
                        self.emit_taint_vc(
                            TaintVcKind::BoundedAllocation,
                            len_taint,
                            "memcpy".to_string(),
                            format!("tainted slice copy length into `{dst_name}` <= {max_alloc}"),
                            format!("0 <= copy_len <= {max_alloc}"),
                            span.clone(),
                            state,
                            &[],
                            goal,
                            obs,
                        );
                    }
                }
                CfgStmt::Assert {
                    condition,
                    message,
                    span,
                } => {
                    let cond =
                        coerce_to_bool(self.lower_expr(condition, state, false, false)).simplify();
                    // Check explicit C/C++ `assert(...)` statements (not internal VC-3 overflow checks)
                    // when condition or path depends on untrusted input.
                    if is_explicit_user_assert(message) {
                        let mut origins = self.expr_taint(condition, state);
                        origins.extend(state.control_taint.iter().cloned());
                        if !origins.is_empty() || !self.policy.untrusted_params.is_empty() {
                            if origins.is_empty() {
                                origins.extend(self.policy.untrusted_params.iter().cloned());
                            }
                            let mut obs = BTreeMap::new();
                            obs.insert("assert_condition".to_string(), cond.clone());
                            self.emit_taint_vc(
                                TaintVcKind::NoTaintedAbort,
                                origins,
                                "assert".to_string(),
                                format!(
                                    "remote-reachable assert in {} must be infeasible under untrusted inputs: {message}",
                                    bb.id
                                ),
                                format!("no_tainted_abort({message}): {cond}"),
                                span.clone(),
                                state,
                                &[],
                                cond.clone(),
                                obs,
                            );
                        }
                    }
                    if cond != VcExpr::BoolLit(true) {
                        state.premises.push(cond);
                    }
                }
                CfgStmt::Assume { condition, .. } => {
                    let cond =
                        coerce_to_bool(self.lower_expr(condition, state, false, false)).simplify();
                    if cond != VcExpr::BoolLit(true) {
                        state.premises.push(cond);
                    }
                }
                CfgStmt::Call {
                    callee_symbol,
                    args,
                    result_binding,
                    callee_ensures,
                    unwind,
                    span,
                    ..
                } => {
                    self.handle_call_stmt(
                        bb.id,
                        callee_symbol,
                        args,
                        result_binding.as_ref(),
                        callee_ensures,
                        unwind.as_ref(),
                        span.clone(),
                        state,
                    );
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

    #[allow(clippy::too_many_arguments)]
    fn handle_call_stmt(
        &mut self,
        block_id: BlockId,
        callee_symbol: &str,
        args: &[SharedExpr],
        result_binding: Option<&contracts_ir::SsaVar>,
        callee_ensures: &[SharedExpr],
        unwind: Option<&contracts_ir::UnwindEdge>,
        span: Option<SourceSpan>,
        state: &mut SymTaintState,
    ) {
        let short = short_symbol(callee_symbol);
        let lowered_args: Vec<VcExpr> = args
            .iter()
            .map(|a| self.lower_expr(a, state, false, false).simplify())
            .collect();
        let arg_taints: Vec<BTreeSet<String>> =
            args.iter().map(|a| self.expr_taint(a, state)).collect();

        // 1. Check remote-triggered abort sinks (`abort`, `std::terminate`, `__assert_fail`, ...).
        if is_abort_sink(callee_symbol, short) {
            let mut origins = state.control_taint.clone();
            for t in &arg_taints {
                origins.extend(t.iter().cloned());
            }
            if origins.is_empty() {
                origins.extend(self.policy.untrusted_params.iter().cloned());
            }
            if !origins.is_empty() {
                self.emit_taint_vc(
                    TaintVcKind::NoTaintedAbort,
                    origins,
                    callee_symbol.to_string(),
                    format!(
                        "abort sink `{callee_symbol}` in {block_id} must be unreachable under untrusted inputs"
                    ),
                    format!("unreachable({callee_symbol})"),
                    span.clone(),
                    state,
                    &[],
                    VcExpr::BoolLit(false),
                    BTreeMap::new(),
                );
            }
        }

        // 2. Check allocation / sizing sinks (`malloc`, `calloc`, `realloc`, `operator new`, `resize`, `reserve`, `allocate`).
        if let Some((size_expr, size_taint)) =
            self.extract_allocation_size_and_taint(callee_symbol, short, args, &lowered_args, &arg_taints)
        {
            if !size_taint.is_empty() {
                let max_alloc = self.effective_max_alloc();
                let goal = VcExpr::and(vec![
                    VcExpr::cmp(CmpOp::Ge, size_expr.clone(), VcExpr::int_lit(0)),
                    VcExpr::cmp(CmpOp::Le, size_expr.clone(), VcExpr::int_lit(max_alloc)),
                ]);
                let mut obs = BTreeMap::new();
                obs.insert("alloc_size".to_string(), size_expr);
                obs.insert("max_alloc".to_string(), VcExpr::int_lit(max_alloc));
                self.emit_taint_vc(
                    TaintVcKind::BoundedAllocation,
                    size_taint,
                    callee_symbol.to_string(),
                    format!(
                        "tainted allocation size at `{callee_symbol}` in {block_id} must satisfy 0 <= size <= {max_alloc}"
                    ),
                    format!("0 <= alloc_size && alloc_size <= {max_alloc}"),
                    span.clone(),
                    state,
                    &[],
                    goal,
                    obs,
                );
            }
        }

        // 3. Check index & shard/table dispatch sinks (`at`, `dispatch`, `get_shard`, ...).
        if is_index_dispatch_sink(callee_symbol, short) {
            // Receiver + idx (method call `table.at(idx)`) OR free call `dispatch(shard_id, ...)`.
            let (base_name, idx_pos) = if args.len() >= 2 && matches!(short, "at" | "get" | "slot") {
                (canonical_base_name(&args[0]), 1usize)
            } else if !args.is_empty() {
                // Free dispatch function: find first tainted integer argument.
                let pos = arg_taints
                    .iter()
                    .enumerate()
                    .find(|(_, t)| !t.is_empty())
                    .map(|(i, _)| i)
                    .unwrap_or(0);
                (short.to_string(), pos)
            } else {
                (short.to_string(), 0usize)
            };
            if let Some(taint) = arg_taints.get(idx_pos) {
                if !taint.is_empty() {
                    let idx_expr = lowered_args[idx_pos].clone();
                    // Check if this is actually `path.char_at(root.len)` (handled below).
                    if short != "char_at" {
                        self.check_tainted_index(
                            &base_name,
                            &idx_expr,
                            taint,
                            callee_symbol,
                            span.clone(),
                            state,
                        );
                    }
                }
            }
        }

        // 4. Check collection growth / wire-cache insertion sinks (`push_back`, `emplace`, `insert`, ...).
        if is_collection_growth_sink(callee_symbol) {
            let mut origins = state.control_taint.clone();
            // Collect taint from inserted arguments (skip receiver args[0] unless receiver is untrusted).
            for t in arg_taints.iter().skip(1) {
                origins.extend(t.iter().cloned());
            }
            if state.tainted_loop_depth > 0 && origins.is_empty() {
                origins.extend(self.policy.untrusted_params.iter().cloned());
            }
            if !origins.is_empty() || state.tainted_loop_depth > 0 {
                let coll_base = args
                    .first()
                    .map(canonical_base_name)
                    .unwrap_or_else(|| "collection".to_string());
                let size_expr = self.read_coll_size(state, &coll_base);
                let max_entries = self.effective_max_entries();
                let goal = VcExpr::and(vec![
                    VcExpr::cmp(CmpOp::Ge, size_expr.clone(), VcExpr::int_lit(0)),
                    VcExpr::cmp(CmpOp::Lt, size_expr.clone(), VcExpr::int_lit(max_entries)),
                ]);
                let mut obs = BTreeMap::new();
                obs.insert("collection_size".to_string(), size_expr.clone());
                obs.insert("max_entries".to_string(), VcExpr::int_lit(max_entries));
                self.emit_taint_vc(
                    TaintVcKind::BoundedCollectionGrowth,
                    origins,
                    callee_symbol.to_string(),
                    format!(
                        "tainted-driven collection growth `{callee_symbol}` on `{coll_base}` in {block_id} must enforce size < {max_entries}"
                    ),
                    format!("0 <= {coll_base}.size && {coll_base}.size < {max_entries}"),
                    span.clone(),
                    state,
                    &[],
                    goal,
                    obs,
                );
                // Advance symbolic collection size by 1 after insertion.
                let next_size = VcExpr::add_math(size_expr, VcExpr::int_lit(1)).simplify();
                state.coll_sizes.insert(coll_base.clone(), next_size.clone());
                state.array_lens.insert(coll_base, next_size);
            }
        }

        // 5. Check framed/chunked body-limit & request-smuggling sinks.
        if is_framed_body_sink(callee_symbol, short) {
            self.check_framed_body_call(
                block_id,
                callee_symbol,
                args,
                &lowered_args,
                &arg_taints,
                span.clone(),
                state,
            );
        }

        // 6. Check ReDoS / `std::regex` construction & matching sinks.
        if is_regex_construct_sink(callee_symbol, short) {
            let mut pat_taint = BTreeSet::new();
            for t in &arg_taints {
                pat_taint.extend(t.iter().cloned());
            }
            if !pat_taint.is_empty() {
                let mut obs = BTreeMap::new();
                obs.insert("pattern_is_static".to_string(), VcExpr::int_lit(0));
                self.emit_taint_vc(
                    TaintVcKind::NoTaintedRegex,
                    pat_taint.clone(),
                    callee_symbol.to_string(),
                    format!(
                        "tainted pattern flowing into regex construction `{callee_symbol}` in {block_id} risks ReDoS"
                    ),
                    "regex_pattern_is_static_or_sanitized".to_string(),
                    span.clone(),
                    state,
                    &[],
                    VcExpr::BoolLit(false),
                    obs,
                );
                if let Some(rb) = result_binding {
                    state.tainted_regex_objs.insert(rb.ssa_name(), pat_taint.clone());
                    state.tainted_regex_objs.insert(rb.name.clone(), pat_taint);
                }
            }
        } else if is_regex_match_sink(callee_symbol, short) {
            self.check_regex_match_call(
                block_id,
                callee_symbol,
                args,
                &lowered_args,
                &arg_taints,
                span.clone(),
                state,
            );
        }

        // 7. Check path-containment predicates (`starts_with`, `ends_with`, `char_at`) and FS path sinks.
        if self.try_handle_path_helper_call(
            callee_symbol,
            short,
            args,
            &lowered_args,
            result_binding,
            state,
        ) {
            return;
        }

        if is_filesystem_path_sink(callee_symbol, short) {
            self.check_path_traversal_call(
                block_id,
                callee_symbol,
                short,
                args,
                &arg_taints,
                span.clone(),
                state,
            );
        }

        // 8. Check FS/FD creation security flags (`open`, `openat`, `pipe`, `pipe2`, `socket`, `mkstemp`, `mkostemp`, `mkdir`).
        if is_fd_security_sink(callee_symbol, short) {
            self.check_fd_security_call(
                block_id,
                callee_symbol,
                short,
                args,
                &lowered_args,
                span.clone(),
                state,
            );
        }

        // 9. Handle `.size()` / `.length()` / `.count()` queries so symbolic collection/path lengths stay connected!
        if matches!(short, "size" | "length" | "count" | "num_entries") && args.len() == 1 {
            if let Some(rb) = result_binding {
                let recv_base = canonical_base_name(&args[0]);
                let size_v = self.read_coll_size(state, &recv_base);
                state.ssa_env.insert(rb.ssa_name(), size_v.clone());
                state.latest_var.insert(rb.name.clone(), size_v);
                let recv_taint = self.expr_taint(&args[0], state);
                if recv_taint.is_empty() {
                    state.tainted_ssa.remove(&rb.ssa_name());
                    state.tainted_vars.remove(&rb.name);
                } else {
                    self.record_flow(block_id, rb.ssa_name(), &recv_taint, "size-query");
                    state.tainted_ssa.insert(rb.ssa_name(), recv_taint.clone());
                    state.tainted_vars.insert(rb.name.clone(), recv_taint);
                }
                return;
            }
        }

        // Fork unwind edge if present.
        if let Some(edge) = unwind {
            let unwind_state = state.clone();
            self.explore_block(edge.target, Some(block_id), unwind_state);
        }

        // Bind fresh symbolic return value and propagate taint (clearing on explicit sanitizer).
        if let Some(rb) = result_binding {
            let ty = VcType::from_shared(&rb.ty);
            let fresh = self.fresh_var(&format!("call_{}", rb.ssa_name()), ty);
            state.ssa_env.insert(rb.ssa_name(), fresh.clone());
            state.latest_var.insert(rb.name.clone(), fresh);

            if self.is_sanitizer(callee_symbol) {
                state.tainted_ssa.remove(&rb.ssa_name());
                state.tainted_vars.remove(&rb.name);
                self.record_flow(block_id, rb.ssa_name(), &BTreeSet::new(), "sanitized");
            } else {
                let mut combined = BTreeSet::new();
                for t in &arg_taints {
                    combined.extend(t.iter().cloned());
                }
                if combined.is_empty() {
                    state.tainted_ssa.remove(&rb.ssa_name());
                    state.tainted_vars.remove(&rb.name);
                } else {
                    self.record_flow(block_id, rb.ssa_name(), &combined, "call-propagate");
                    state.tainted_ssa.insert(rb.ssa_name(), combined.clone());
                    state.tainted_vars.insert(rb.name.clone(), combined);
                }
            }
        }

        // Assume any explicit callee ensures.
        for ens in callee_ensures {
            let e = coerce_to_bool(self.lower_expr(ens, state, true, false)).simplify();
            if e != VcExpr::BoolLit(true) {
                state.premises.push(e);
            }
        }
    }

    fn extract_allocation_size_and_taint(
        &self,
        callee_symbol: &str,
        short: &str,
        args: &[SharedExpr],
        lowered_args: &[VcExpr],
        arg_taints: &[BTreeSet<String>],
    ) -> Option<(VcExpr, BTreeSet<String>)> {
        let lower_sym = callee_symbol.to_ascii_lowercase();
        let lower_short = short.to_ascii_lowercase();
        match lower_short.as_str() {
            "malloc" | "alloca" | "__builtin_alloca" | "valloc" | "pvalloc" => {
                if !lowered_args.is_empty() {
                    return Some((lowered_args[0].clone(), arg_taints[0].clone()));
                }
            }
            "calloc" => {
                if lowered_args.len() >= 2 {
                    let mut taint = arg_taints[0].clone();
                    taint.extend(arg_taints[1].iter().cloned());
                    let prod = VcExpr::Arith {
                        op: ArithOp::Mul,
                        lhs: Box::new(lowered_args[0].clone()),
                        rhs: Box::new(lowered_args[1].clone()),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    }
                    .simplify();
                    return Some((prod, taint));
                }
            }
            "realloc" | "aligned_alloc" => {
                if lowered_args.len() >= 2 {
                    return Some((lowered_args[1].clone(), arg_taints[1].clone()));
                }
            }
            "resize" | "reserve" | "allocate" | "allocate_bytes" | "grow" | "rehash" => {
                // Member call: `args[0]` is receiver, `args[1]` is size; free call: `args[0]` is size.
                if lowered_args.len() >= 2 && is_receiver_arg(&args[0]) {
                    return Some((lowered_args[1].clone(), arg_taints[1].clone()));
                } else if !lowered_args.is_empty() {
                    return Some((lowered_args[0].clone(), arg_taints[0].clone()));
                }
            }
            _ => {
                if (lower_sym.contains("operator new") || lower_short == "operator new")
                    && !lowered_args.is_empty()
                {
                    return Some((lowered_args[0].clone(), arg_taints[0].clone()));
                }
            }
        }
        None
    }

    fn resolve_index_bound_expr(
        &mut self,
        base_name: &str,
        state: &mut SymTaintState,
    ) -> VcExpr {
        // 1. Explicit policy mapping (`policy.index_bounds`).
        if let Some(bound_spec) = self.policy.index_bounds.get(base_name).cloned() {
            if let Ok(c) = bound_spec.trim().parse::<i128>() {
                return VcExpr::int_lit(c);
            }
            if let Some(v) = state.latest_var.get(&bound_spec) {
                return v.clone();
            }
            if let Some(v) = self.entry_ssa.get(&bound_spec) {
                return v.clone();
            }
            if let Some((b, f)) = bound_spec.split_once('.') {
                let canon = if b == "this" { "self" } else { b };
                return self.read_field(state, canon, f, VcType::machine_int(64, false));
            }
        }

        // 2. Fixed-size C++ array parameter/type (e.g. `int32_t table[16]`).
        if let Some(param) = self.cfg.params.iter().find(|p| p.name == base_name) {
            if let Some(static_len) = extract_static_array_len(&param.ty, &param.source_type) {
                return VcExpr::int_lit(static_len);
            }
        }

        // 3. Previously tracked `len::<base_name>` (e.g. from `base.size()` or `requires`).
        if let Some(existing_len) = state.array_lens.get(base_name) {
            return existing_len.clone();
        }

        // 4. Untainted count/capacity parameter (e.g. `num_shards`, `count`, `len`, `capacity`, `table_size`).
        for p in &self.cfg.params {
            if p.name == base_name || self.policy.untrusted_params.contains(&p.name) {
                continue;
            }
            if !matches!(p.ty, SharedType::Integer { .. }) {
                continue;
            }
            let lower = p.name.to_ascii_lowercase();
            if matches!(
                lower.as_str(),
                "num_shards"
                    | "shard_count"
                    | "count"
                    | "table_size"
                    | "table_len"
                    | "array_len"
                    | "len"
                    | "length"
                    | "size"
                    | "capacity"
                    | "cap"
                    | "num_slots"
                    | "n"
            ) {
                if let Some(v) = state.latest_var.get(&p.name) {
                    return v.clone();
                }
            }
        }

        // 5. Untainted `self` count field if present.
        for fname in ["num_shards", "shard_count", "count", "size", "capacity", "len"] {
            if let Some(v) = state.fields.get(&("self".to_string(), fname.to_string())) {
                return v.clone();
            }
        }

        // 6. Fallback: symbolic `len::<base_name>` (fail-closed: unconstrained unless bounded!).
        self.read_array_len(state, base_name)
    }

    fn check_tainted_index(
        &mut self,
        base_name: &str,
        idx_expr: &VcExpr,
        idx_taint: &BTreeSet<String>,
        sink_symbol: &str,
        span: Option<SourceSpan>,
        state: &mut SymTaintState,
    ) {
        let bound_expr = self.resolve_index_bound_expr(base_name, state);
        let goal = VcExpr::and(vec![
            VcExpr::cmp(CmpOp::Ge, idx_expr.clone(), VcExpr::int_lit(0)),
            VcExpr::cmp(CmpOp::Lt, idx_expr.clone(), bound_expr.clone()),
        ]);
        let mut obs = BTreeMap::new();
        obs.insert("index".to_string(), idx_expr.clone());
        obs.insert("bound".to_string(), bound_expr.clone());
        self.emit_taint_vc(
            TaintVcKind::BoundedTaintedIndex,
            idx_taint.clone(),
            sink_symbol.to_string(),
            format!("tainted index at `{sink_symbol}` must satisfy 0 <= {idx_expr} < {bound_expr}"),
            format!("0 <= {idx_expr} && {idx_expr} < {bound_expr}"),
            span,
            state,
            &[],
            goal,
            obs,
        );
    }

    fn check_framed_body_expr(
        &mut self,
        sink_label: &str,
        expr: &VcExpr,
        taint: &BTreeSet<String>,
        span: Option<SourceSpan>,
        state: &SymTaintState,
    ) {
        let max_body = self.effective_max_body_size();
        // If `expr` is a wrapping/machine addition `lhs + rhs`, verify the TRUE mathematical sum
        // `lhs +_math rhs <= max_body` so unsigned integer wrap-around bypasses are caught!
        let math_total = unwrap_add_to_math(expr);
        let goal = VcExpr::and(vec![
            VcExpr::cmp(CmpOp::Ge, math_total.clone(), VcExpr::int_lit(0)),
            VcExpr::cmp(CmpOp::Le, math_total.clone(), VcExpr::int_lit(max_body)),
        ]);
        let mut obs = BTreeMap::new();
        obs.insert("math_total_bytes".to_string(), math_total.clone());
        obs.insert("max_body_size".to_string(), VcExpr::int_lit(max_body));
        self.emit_taint_vc(
            TaintVcKind::FramedBodyLimit,
            taint.clone(),
            sink_label.to_string(),
            format!(
                "cumulative framed body size at `{sink_label}` must satisfy {math_total} <= {max_body} without integer wrap-around"
            ),
            format!("0 <= {math_total} && {math_total} <= {max_body}"),
            span,
            state,
            &[],
            goal,
            obs,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn check_framed_body_call(
        &mut self,
        block_id: BlockId,
        callee_symbol: &str,
        args: &[SharedExpr],
        lowered_args: &[VcExpr],
        arg_taints: &[BTreeSet<String>],
        span: Option<SourceSpan>,
        state: &SymTaintState,
    ) {
        let max_body = self.effective_max_body_size();

        // 1. Cumulative body size check (supporting `sink(total + chunk_len)` or `sink(total, chunk_len)`).
        let mut all_taint = state.control_taint.clone();
        for t in arg_taints {
            all_taint.extend(t.iter().cloned());
        }
        let numeric_args: Vec<(usize, &VcExpr)> = lowered_args
            .iter()
            .enumerate()
            .filter(|(i, e)| e.ty().is_int() && !is_receiver_arg(&args[*i]))
            .collect();

        if !all_taint.is_empty() || !self.policy.untrusted_params.is_empty() {
            if all_taint.is_empty() {
                all_taint.extend(self.policy.untrusted_params.iter().cloned());
            }
            if let Some((_, first_num)) = numeric_args.first() {
                let math_total = if numeric_args.len() >= 2 && !matches!(first_num, VcExpr::Arith { op: ArithOp::Add, .. }) {
                    VcExpr::add_math(
                        unwrap_add_to_math(numeric_args[0].1),
                        unwrap_add_to_math(numeric_args[1].1),
                    )
                } else {
                    unwrap_add_to_math(first_num)
                };
                let goal = VcExpr::and(vec![
                    VcExpr::cmp(CmpOp::Ge, math_total.clone(), VcExpr::int_lit(0)),
                    VcExpr::cmp(CmpOp::Le, math_total.clone(), VcExpr::int_lit(max_body)),
                ]);
                let mut obs = BTreeMap::new();
                obs.insert("math_total_bytes".to_string(), math_total.clone());
                obs.insert("max_body_size".to_string(), VcExpr::int_lit(max_body));
                self.emit_taint_vc(
                    TaintVcKind::FramedBodyLimit,
                    all_taint.clone(),
                    callee_symbol.to_string(),
                    format!(
                        "framed/chunked body accumulation at `{callee_symbol}` in {block_id} must enforce overflow-free {math_total} <= {max_body}"
                    ),
                    format!("0 <= {math_total} && {math_total} <= {max_body}"),
                    span.clone(),
                    state,
                    &[],
                    goal,
                    obs,
                );
            }

            // 2. Request-smuggling mutual exclusion: if both Content-Length and Transfer-Encoding
            //    indicators exist in function parameters/fields, both MUST NOT be simultaneously active!
            if let (Some(cl_expr), Some(te_expr)) = (
                find_framing_flag(state, &self.cfg.params, &["has_content_length", "content_length_present", "use_content_length"]),
                find_framing_flag(state, &self.cfg.params, &["has_transfer_encoding", "transfer_encoding_present", "is_chunked", "chunked"]),
            ) {
                let mutual_excl = VcExpr::Ite {
                    cond: Box::new(coerce_to_bool(cl_expr.clone())),
                    then_e: Box::new(VcExpr::not(coerce_to_bool(te_expr.clone()))),
                    else_e: Box::new(VcExpr::BoolLit(true)),
                    ty: VcType::Bool,
                }
                .simplify();
                let mut obs = BTreeMap::new();
                obs.insert("has_content_length".to_string(), cl_expr);
                obs.insert("has_transfer_encoding".to_string(), te_expr);
                self.emit_taint_vc(
                    TaintVcKind::FramedBodyLimit,
                    all_taint,
                    callee_symbol.to_string(),
                    format!(
                        "request-smuggling guard at `{callee_symbol}` in {block_id}: Content-Length and Transfer-Encoding are mutually exclusive"
                    ),
                    "!(has_content_length && has_transfer_encoding)".to_string(),
                    span,
                    state,
                    &[],
                    mutual_excl,
                    obs,
                );
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_regex_match_call(
        &mut self,
        block_id: BlockId,
        callee_symbol: &str,
        args: &[SharedExpr],
        lowered_args: &[VcExpr],
        arg_taints: &[BTreeSet<String>],
        span: Option<SourceSpan>,
        state: &mut SymTaintState,
    ) {
        // 1. Reject if any argument is a regex object constructed from a tainted pattern.
        for a in args {
            let base = canonical_base_name(a);
            if let Some(pat_origins) = state.tainted_regex_objs.get(&base).cloned() {
                self.emit_taint_vc(
                    TaintVcKind::NoTaintedRegex,
                    pat_origins,
                    callee_symbol.to_string(),
                    format!(
                        "regex object `{base}` constructed from untrusted pattern used at `{callee_symbol}` in {block_id}"
                    ),
                    "regex_pattern_is_static_or_sanitized".to_string(),
                    span.clone(),
                    state,
                    &[],
                    VcExpr::BoolLit(false),
                    BTreeMap::new(),
                );
                return;
            }
        }

        // 2. If any input argument is tainted, verify its length is bounded by `max_regex_input`.
        let mut input_taint = BTreeSet::new();
        let mut tainted_input_base: Option<String> = None;
        let mut explicit_len_expr: Option<VcExpr> = None;
        for (i, t) in arg_taints.iter().enumerate() {
            if !t.is_empty() {
                input_taint.extend(t.iter().cloned());
                if lowered_args[i].ty().is_int() {
                    explicit_len_expr = Some(lowered_args[i].clone());
                } else if tainted_input_base.is_none() {
                    tainted_input_base = Some(canonical_base_name(&args[i]));
                }
            }
        }
        if input_taint.is_empty() {
            return;
        }

        let len_expr = if let Some(e) = explicit_len_expr {
            e
        } else if let Some(base) = tainted_input_base {
            // Look for sibling `input_len` / `len` parameter or `base.len` / `len::base`.
            if let Some(f) = state.fields.get(&(base.clone(), "len".to_string())) {
                f.clone()
            } else if let Some(p_len) = find_named_int_var(
                state,
                &self.cfg.params,
                &[
                    &format!("{base}_len"),
                    "input_len",
                    "text_len",
                    "str_len",
                    "label_len",
                    "len",
                ],
            ) {
                p_len
            } else {
                self.read_coll_size(state, &base)
            }
        } else {
            self.fresh_var("regex_input_len", VcType::machine_int(64, false))
        };

        let max_len = self.effective_max_regex_input();
        let goal = VcExpr::and(vec![
            VcExpr::cmp(CmpOp::Ge, len_expr.clone(), VcExpr::int_lit(0)),
            VcExpr::cmp(CmpOp::Le, len_expr.clone(), VcExpr::int_lit(max_len)),
        ]);
        let mut obs = BTreeMap::new();
        obs.insert("regex_input_len".to_string(), len_expr.clone());
        obs.insert("max_regex_input".to_string(), VcExpr::int_lit(max_len));
        self.emit_taint_vc(
            TaintVcKind::NoTaintedRegex,
            input_taint,
            callee_symbol.to_string(),
            format!(
                "tainted input to `{callee_symbol}` in {block_id} must be length-capped (<= {max_len}) to prevent ReDoS"
            ),
            format!("0 <= {len_expr} && {len_expr} <= {max_len}"),
            span,
            state,
            &[],
            goal,
            obs,
        );
    }

    fn try_bind_path_boundary_char(
        &mut self,
        path_base: &str,
        idx_expr: &VcExpr,
        target_ssa: &str,
        target_name: &str,
        state: &mut SymTaintState,
    ) -> bool {
        let Some(rec) = state.path_containment.get(path_base).cloned() else {
            return false;
        };
        let root_len = rec
            .root_len_expr
            .clone()
            .unwrap_or_else(|| self.path_len_for(&rec.root_base, state));
        if idx_expr.simplify() != root_len.simplify() {
            return false;
        }
        let bchar = rec.boundary_char_expr.clone().unwrap_or_else(|| {
            self.declare_var(
                format!("path_bchar::{path_base}::{}", rec.root_base),
                VcType::machine_int(8, true),
            )
        });
        if let Some(entry) = state.path_containment.get_mut(path_base) {
            entry.boundary_char_expr = Some(bchar.clone());
        }
        state.ssa_env.insert(target_ssa.to_string(), bchar.clone());
        state.latest_var.insert(target_name.to_string(), bchar);
        true
    }

    fn path_len_for(&mut self, base: &str, state: &mut SymTaintState) -> VcExpr {
        for fname in ["len", "length", "size"] {
            if let Some(v) = state.fields.get(&(base.to_string(), fname.to_string())) {
                return v.clone();
            }
        }
        if let Some((fname, ty)) = self.observed_len_fields.get(base).cloned() {
            return self.read_field(state, base, &fname, ty);
        }
        if let Some(v) = state.array_lens.get(base) {
            return v.clone();
        }
        if let Some(lit) = state.string_literals.get(base) {
            return VcExpr::int_lit(lit.len() as i128);
        }
        self.read_array_len(state, base)
    }

    fn try_handle_path_helper_call(
        &mut self,
        _callee_symbol: &str,
        short: &str,
        args: &[SharedExpr],
        lowered_args: &[VcExpr],
        result_binding: Option<&contracts_ir::SsaVar>,
        state: &mut SymTaintState,
    ) -> bool {
        // 1. `path.starts_with(root)` / `starts_with(path, root)` / `starts_with_dir(path, root)`.
        if matches!(
            short,
            "starts_with" | "starts_with_dir" | "is_within_dir" | "is_subpath_of" | "canonical_contains"
        ) && args.len() >= 2
        {
            let Some(rb) = result_binding else {
                return false;
            };
            let path_base = canonical_base_name(&args[0]);
            let (root_base, root_ends_slash) = if let Some(lit) = extract_string_literal(&args[1]) {
                let ends = lit.ends_with('/');
                let name = format!("lit_{}", lit.replace('/', "_"));
                state.string_literals.insert(name.clone(), lit);
                (name, ends)
            } else {
                let rb_name = canonical_base_name(&args[1]);
                let ends = state
                    .string_literals
                    .get(&rb_name)
                    .is_some_and(|s| s.ends_with('/'));
                (rb_name, ends)
            };
            let safe_sep = matches!(
                short,
                "starts_with_dir" | "is_within_dir" | "is_subpath_of" | "canonical_contains"
            );
            let pred_var = self.fresh_var(&format!("prefix_{path_base}"), VcType::Bool);
            state.ssa_env.insert(rb.ssa_name(), pred_var.clone());
            state.latest_var.insert(rb.name.clone(), pred_var.clone());
            if let VcExpr::Var { name, .. } = &pred_var {
                state.path_pred_vars.insert(
                    name.clone(),
                    PathPredicateInfo::PrefixMatch {
                        path_base: path_base.clone(),
                        root_base: root_base.clone(),
                        root_ends_with_slash: root_ends_slash,
                        safe_separator_included: safe_sep,
                    },
                );
            }
            // Ensure path_containment entry exists with linked lengths.
            let p_len = self.path_len_for(&path_base, state);
            let r_len = self.path_len_for(&root_base, state);
            let bchar = self.declare_var(
                format!("path_bchar::{path_base}::{root_base}"),
                VcType::machine_int(8, true),
            );
            let root_slash_var = self.declare_var(
                format!("root_ends_slash::{root_base}"),
                VcType::Bool,
            );
            state.path_containment.entry(path_base).or_insert(PathContainmentRecord {
                root_base,
                prefix_checked: false,
                root_ends_with_slash_var: Some(root_slash_var),
                root_ends_with_slash_const: root_ends_slash,
                safe_separator_included: safe_sep,
                path_len_expr: Some(p_len),
                root_len_expr: Some(r_len),
                boundary_char_expr: Some(bchar),
            });
            return true;
        }

        // 2. `root.ends_with('/')` / `root.ends_with_slash()`.
        if matches!(short, "ends_with" | "ends_with_slash") && !args.is_empty() {
            let is_slash_check = short == "ends_with_slash"
                || lowered_args
                    .get(1)
                    .and_then(VcExpr::as_int_lit)
                    .is_some_and(|c| c == i128::from(b'/'))
                || args
                    .get(1)
                    .and_then(extract_string_literal)
                    .is_some_and(|s| s == "/");
            if is_slash_check {
                if let Some(rb) = result_binding {
                    let root_base = canonical_base_name(&args[0]);
                    let slash_var = self.declare_var(
                        format!("root_ends_slash::{root_base}"),
                        VcType::Bool,
                    );
                    state.ssa_env.insert(rb.ssa_name(), slash_var.clone());
                    state.latest_var.insert(rb.name.clone(), slash_var.clone());
                    if let VcExpr::Var { name, .. } = &slash_var {
                        state.path_pred_vars.insert(
                            name.clone(),
                            PathPredicateInfo::RootEndsWithSlash { root_base },
                        );
                    }
                    return true;
                }
            }
        }

        // 3. `path.char_at(idx)` where `idx == root.len`.
        if short == "char_at" && args.len() >= 2 {
            if let Some(rb) = result_binding {
                let path_base = canonical_base_name(&args[0]);
                if self.try_bind_path_boundary_char(
                    &path_base,
                    &lowered_args[1],
                    &rb.ssa_name(),
                    &rb.name,
                    state,
                ) {
                    return true;
                }
            }
        }

        false
    }

    #[allow(clippy::too_many_arguments)]
    fn check_path_traversal_call(
        &mut self,
        block_id: BlockId,
        callee_symbol: &str,
        short: &str,
        args: &[SharedExpr],
        arg_taints: &[BTreeSet<String>],
        span: Option<SourceSpan>,
        state: &mut SymTaintState,
    ) {
        // Identify path argument: `openat`/`mkdirat` have path at args[1]; `open`/`open_readonly`/etc. at args[0].
        let path_idx = if matches!(short, "openat" | "mkdirat" | "fstatat" | "unlinkat") {
            1usize
        } else {
            0usize
        };
        let Some(path_arg) = args.get(path_idx) else {
            return;
        };
        let taint = arg_taints.get(path_idx).cloned().unwrap_or_default();
        if taint.is_empty() {
            return;
        }
        let path_base = canonical_base_name(path_arg);

        let rec = state.path_containment.get(&path_base).cloned();
        let mut obs = BTreeMap::new();
        match rec {
            Some(r) if r.prefix_checked => {
                let p_len = r
                    .path_len_expr
                    .unwrap_or_else(|| self.path_len_for(&path_base, state));
                let r_len = r
                    .root_len_expr
                    .unwrap_or_else(|| self.path_len_for(&r.root_base, state));
                let bchar = r.boundary_char_expr.unwrap_or_else(|| {
                    self.declare_var(
                        format!("path_bchar::{path_base}::{}", r.root_base),
                        VcType::machine_int(8, true),
                    )
                });
                let root_slash = if r.root_ends_with_slash_const || r.safe_separator_included {
                    VcExpr::BoolLit(true)
                } else {
                    r.root_ends_with_slash_var.unwrap_or_else(|| {
                        self.declare_var(
                            format!("root_ends_slash::{}", r.root_base),
                            VcType::Bool,
                        )
                    })
                };

                // Separator-safe path containment theorem:
                // `if (!root_ends_with_slash && path_len > root_len) then path[root_len] == '/' (47) else true`
                // (combined with `path_len >= root_len` from `starts_with`, equivalent to
                // `root_ends_with_slash || path_len == root_len || path[root_len] == '/'`,
                // and lifts directly to arrow goals `((!slash × rlen < plen) → bchar ≡ 47)` in AnTT `omega linear`!).
                let goal = VcExpr::Ite {
                    cond: Box::new(VcExpr::and(vec![
                        VcExpr::not(root_slash.clone()),
                        VcExpr::cmp(CmpOp::Gt, p_len.clone(), r_len.clone()),
                    ])),
                    then_e: Box::new(VcExpr::cmp(
                        CmpOp::Eq,
                        bchar.clone(),
                        VcExpr::int_lit(i128::from(b'/')),
                    )),
                    else_e: Box::new(VcExpr::BoolLit(true)),
                    ty: VcType::Bool,
                }
                .simplify();

                obs.insert("path_len".to_string(), p_len);
                obs.insert("root_len".to_string(), r_len);
                obs.insert("boundary_char_ascii".to_string(), bchar);
                obs.insert("root_ends_with_slash".to_string(), root_slash);

                // Ensure boundary char is constrained to printable ASCII range in premises for clean counterexamples.
                let mut extra = Vec::new();
                if let Some(bc) = obs.get("boundary_char_ascii") {
                    if !matches!(bc, VcExpr::IntLit { .. }) {
                        extra.push(VcExpr::cmp(CmpOp::Ge, bc.clone(), VcExpr::int_lit(33)));
                        extra.push(VcExpr::cmp(CmpOp::Le, bc.clone(), VcExpr::int_lit(126)));
                    }
                }
                self.emit_taint_vc(
                    TaintVcKind::PathTraversal,
                    taint,
                    callee_symbol.to_string(),
                    format!(
                        "separator-safe path containment for `{path_base}` at `{callee_symbol}` in {block_id} (prevents `/root-evil` sibling traversal)"
                    ),
                    "root_ends_with_slash || path.len == root.len || path[root.len] == '/'".to_string(),
                    span,
                    state,
                    &extra,
                    goal,
                    obs,
                );
            }
            _ => {
                // No prefix containment check at all!
                obs.insert("has_prefix_check".to_string(), VcExpr::BoolLit(false));
                self.emit_taint_vc(
                    TaintVcKind::PathTraversal,
                    taint,
                    callee_symbol.to_string(),
                    format!(
                        "tainted path `{path_base}` reaches filesystem sink `{callee_symbol}` in {block_id} without separator-safe root containment check"
                    ),
                    "has_separator_safe_root_containment".to_string(),
                    span,
                    state,
                    &[],
                    VcExpr::BoolLit(false),
                    obs,
                );
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_fd_security_call(
        &mut self,
        block_id: BlockId,
        callee_symbol: &str,
        short: &str,
        args: &[SharedExpr],
        lowered_args: &[VcExpr],
        span: Option<SourceSpan>,
        state: &SymTaintState,
    ) {
        let fb = self.options.fd_flags;
        let origins: BTreeSet<String> = if self.policy.untrusted_params.is_empty() {
            BTreeSet::from(["fd_security".to_string()])
        } else {
            self.policy.untrusted_params.clone()
        };

        match short {
            "pipe" => {
                if self.policy.require_fd_cloexec {
                    let mut obs = BTreeMap::new();
                    obs.insert("flags".to_string(), VcExpr::int_lit(0));
                    obs.insert("required_cloexec".to_string(), VcExpr::int_lit(fb.o_cloexec));
                    self.emit_taint_vc(
                        TaintVcKind::FdSecurityFlags,
                        origins,
                        callee_symbol.to_string(),
                        format!(
                            "`pipe()` in {block_id} cannot atomically set O_CLOEXEC (0x{:x}); use `pipe2(fds, O_CLOEXEC)`",
                            fb.o_cloexec
                        ),
                        format!("(flags & 0x{:x}) == 0x{:x} /* O_CLOEXEC */", fb.o_cloexec, fb.o_cloexec),
                        span,
                        state,
                        &[],
                        VcExpr::BoolLit(false),
                        obs,
                    );
                }
            }
            "pipe2" => {
                if self.policy.require_fd_cloexec && lowered_args.len() >= 2 {
                    let flags_expr = lowered_args[1].clone();
                    let goal = has_flag_bit(&flags_expr, fb.o_cloexec);
                    let mut obs = BTreeMap::new();
                    obs.insert("flags".to_string(), flags_expr.clone());
                    obs.insert("required_cloexec".to_string(), VcExpr::int_lit(fb.o_cloexec));
                    let missing_desc = describe_missing_flags(&flags_expr, &[("O_CLOEXEC", fb.o_cloexec)]);
                    self.emit_taint_vc(
                        TaintVcKind::FdSecurityFlags,
                        origins,
                        callee_symbol.to_string(),
                        format!("`pipe2` in {block_id} requires O_CLOEXEC{missing_desc}"),
                        format!("(flags & 0x{:x}) == 0x{:x} /* O_CLOEXEC */", fb.o_cloexec, fb.o_cloexec),
                        span,
                        state,
                        &[],
                        goal,
                        obs,
                    );
                }
            }
            "open" | "openat" => {
                let flags_idx = if short == "openat" { 2usize } else { 1usize };
                if let Some(flags_expr) = lowered_args.get(flags_idx).cloned() {
                    let mut checks = Vec::new();
                    let mut required_names: Vec<(&str, i128)> = Vec::new();
                    if self.policy.require_fd_cloexec {
                        checks.push(has_flag_bit(&flags_expr, fb.o_cloexec));
                        required_names.push(("O_CLOEXEC", fb.o_cloexec));
                    }
                    if self.policy.require_fd_nofollow {
                        checks.push(has_flag_bit(&flags_expr, fb.o_nofollow));
                        required_names.push(("O_NOFOLLOW", fb.o_nofollow));
                    }
                    if self.policy.require_fd_excl_for_create {
                        let has_creat = has_flag_bit(&flags_expr, fb.o_creat);
                        let has_excl = has_flag_bit(&flags_expr, fb.o_excl);
                        checks.push(VcExpr::implies(has_creat, has_excl).simplify());
                        if matches!(has_flag_bit(&flags_expr, fb.o_creat), VcExpr::BoolLit(true)) {
                            required_names.push(("O_EXCL", fb.o_excl));
                        }
                    }
                    let goal = VcExpr::and(checks).simplify();
                    let mut obs = BTreeMap::new();
                    obs.insert("flags".to_string(), flags_expr.clone());
                    let required_mask: i128 = required_names.iter().fold(0, |acc, (_, b)| acc | b);
                    obs.insert("required_flags_mask".to_string(), VcExpr::int_lit(required_mask));
                    if let Some(c) = eval_const_bitwise(&flags_expr) {
                        obs.insert("flags_concrete".to_string(), VcExpr::int_lit(c));
                        obs.insert(
                            "missing_flags_mask".to_string(),
                            VcExpr::int_lit(required_mask & !c),
                        );
                    }
                    let missing_desc = describe_missing_flags(&flags_expr, &required_names);
                    let flag_names: Vec<&str> = required_names.iter().map(|(n, _)| *n).collect();
                    self.emit_taint_vc(
                        TaintVcKind::FdSecurityFlags,
                        origins,
                        callee_symbol.to_string(),
                        format!(
                            "`{short}` in {block_id} requires [{}]{missing_desc}",
                            flag_names.join(", ")
                        ),
                        format!("fd_flags_satisfy({})", flag_names.join(" | ")),
                        span,
                        state,
                        &[],
                        goal,
                        obs,
                    );
                }
            }
            "socket" => {
                if self.policy.require_fd_cloexec && lowered_args.len() >= 2 {
                    let type_expr = lowered_args[1].clone();
                    let goal = has_flag_bit(&type_expr, fb.sock_cloexec);
                    let mut obs = BTreeMap::new();
                    obs.insert("socket_type".to_string(), type_expr.clone());
                    obs.insert(
                        "required_sock_cloexec".to_string(),
                        VcExpr::int_lit(fb.sock_cloexec),
                    );
                    let missing_desc =
                        describe_missing_flags(&type_expr, &[("SOCK_CLOEXEC", fb.sock_cloexec)]);
                    self.emit_taint_vc(
                        TaintVcKind::FdSecurityFlags,
                        origins,
                        callee_symbol.to_string(),
                        format!("`socket` in {block_id} requires SOCK_CLOEXEC{missing_desc}"),
                        format!("(type & 0x{:x}) == 0x{:x} /* SOCK_CLOEXEC */", fb.sock_cloexec, fb.sock_cloexec),
                        span,
                        state,
                        &[],
                        goal,
                        obs,
                    );
                }
            }
            "mkstemp" => {
                if self.policy.require_fd_cloexec {
                    let mut obs = BTreeMap::new();
                    obs.insert("flags".to_string(), VcExpr::int_lit(0));
                    obs.insert("required_cloexec".to_string(), VcExpr::int_lit(fb.o_cloexec));
                    self.emit_taint_vc(
                        TaintVcKind::FdSecurityFlags,
                        origins,
                        callee_symbol.to_string(),
                        format!(
                            "`mkstemp` in {block_id} omits O_CLOEXEC; use `mkostemp(tmpl, O_CLOEXEC)`"
                        ),
                        "mkostemp_with_O_CLOEXEC".to_string(),
                        span,
                        state,
                        &[],
                        VcExpr::BoolLit(false),
                        obs,
                    );
                }
            }
            "mkostemp" => {
                if self.policy.require_fd_cloexec && lowered_args.len() >= 2 {
                    let flags_expr = lowered_args[1].clone();
                    let goal = has_flag_bit(&flags_expr, fb.o_cloexec);
                    let mut obs = BTreeMap::new();
                    obs.insert("flags".to_string(), flags_expr);
                    self.emit_taint_vc(
                        TaintVcKind::FdSecurityFlags,
                        origins,
                        callee_symbol.to_string(),
                        format!("`mkostemp` in {block_id} requires O_CLOEXEC"),
                        format!("(flags & 0x{:x}) == 0x{:x} /* O_CLOEXEC */", fb.o_cloexec, fb.o_cloexec),
                        span,
                        state,
                        &[],
                        goal,
                        obs,
                    );
                }
            }
            "mkdir" | "mkdirat" => {
                let mode_idx = if short == "mkdirat" { 2usize } else { 1usize };
                if let Some(mode_expr) = lowered_args.get(mode_idx).cloned() {
                    // Reject world-writable directory creation (`mode & 0o002 == 0`).
                    let world_writable = has_flag_bit(&mode_expr, 0o002);
                    let goal = VcExpr::not(world_writable).simplify();
                    let mut obs = BTreeMap::new();
                    obs.insert("mode".to_string(), mode_expr);
                    let _ = args;
                    self.emit_taint_vc(
                        TaintVcKind::FdSecurityFlags,
                        origins,
                        callee_symbol.to_string(),
                        format!("`{short}` in {block_id} must not create world-writable directory (mode & 0o002 == 0)"),
                        "(mode & 0o002) == 0".to_string(),
                        span,
                        state,
                        &[],
                        goal,
                        obs,
                    );
                }
            }
            _ => {}
        }
    }

    fn apply_path_branch_facts(&mut self, cond: &VcExpr, branch_is_true: bool, state: &mut SymTaintState) {
        // Recognize `pred_var` or `!pred_var` referring to a tracked path predicate.
        let (var_name, effective_truth) = match cond {
            VcExpr::Var { name, .. } => (name.as_str(), branch_is_true),
            VcExpr::Not(inner) => match inner.as_ref() {
                VcExpr::Var { name, .. } => (name.as_str(), !branch_is_true),
                _ => return,
            },
            _ => return,
        };
        let Some(info) = state.path_pred_vars.get(var_name).cloned() else {
            return;
        };
        match info {
            PathPredicateInfo::PrefixMatch {
                path_base,
                root_base,
                root_ends_with_slash,
                safe_separator_included,
            } => {
                if effective_truth {
                    let p_len = self.path_len_for(&path_base, state);
                    let r_len = self.path_len_for(&root_base, state);
                    // `path.starts_with(root)` implies `path.len >= root.len`!
                    state
                        .premises
                        .push(VcExpr::cmp(CmpOp::Ge, p_len.clone(), r_len.clone()));
                    let entry = state
                        .path_containment
                        .entry(path_base)
                        .or_insert_with(|| PathContainmentRecord {
                            root_base: root_base.clone(),
                            ..Default::default()
                        });
                    entry.prefix_checked = true;
                    entry.path_len_expr = Some(p_len);
                    entry.root_len_expr = Some(r_len);
                    if root_ends_with_slash {
                        entry.root_ends_with_slash_const = true;
                    }
                    if safe_separator_included {
                        entry.safe_separator_included = true;
                    }
                }
            }
            PathPredicateInfo::RootEndsWithSlash { root_base } => {
                for rec in state.path_containment.values_mut() {
                    if rec.root_base == root_base && effective_truth {
                        rec.root_ends_with_slash_const = true;
                    }
                }
            }
        }
    }

    fn execute_terminator(&mut self, bb: &BasicBlock, mut state: SymTaintState) {
        match &bb.terminator {
            CfgTerminator::Return { .. }
            | CfgTerminator::Unwind { .. }
            | CfgTerminator::Unreachable { .. } => {
                self.completed_clean_paths.push(state.cfg_path.clone());
                self.paths_explored += 1;
            }
            CfgTerminator::Goto { target, .. } => {
                self.explore_block(*target, Some(bb.id), state);
            }
            CfgTerminator::Branch {
                condition,
                then_block,
                else_block,
                ..
            } => {
                let cond_taint = self.expr_taint(condition, &state);
                let cond =
                    coerce_to_bool(self.lower_expr(condition, &mut state, false, false)).simplify();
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
                        then_state.control_taint.extend(cond_taint.iter().cloned());
                        self.apply_path_branch_facts(&cond, true, &mut then_state);
                        self.explore_block(*then_block, Some(bb.id), then_state);

                        let mut else_state = state;
                        let neg_cond = VcExpr::not(cond.clone()).simplify();
                        else_state.premises.push(neg_cond);
                        else_state.control_taint.extend(cond_taint);
                        self.apply_path_branch_facts(&cond, false, &mut else_state);
                        self.explore_block(*else_block, Some(bb.id), else_state);
                    }
                }
            }
            CfgTerminator::Switch {
                scrutinee,
                cases,
                default_block,
                ..
            } => {
                let scrut_taint = self.expr_taint(scrutinee, &state);
                let scrut = self.lower_expr(scrutinee, &mut state, false, false).simplify();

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
                    case_state.control_taint.extend(scrut_taint.iter().cloned());
                    self.explore_block(target, Some(bb.id), case_state);
                }

                let mut def_state = state;
                for v in all_vals {
                    def_state
                        .premises
                        .push(VcExpr::cmp(CmpOp::Ne, scrut.clone(), VcExpr::int_lit(v)));
                }
                def_state.control_taint.extend(scrut_taint);
                self.explore_block(*default_block, Some(bb.id), def_state);
            }
            CfgTerminator::Throw { unwind, .. } => {
                if let Some(edge) = unwind {
                    self.explore_block(edge.target, Some(bb.id), state);
                } else {
                    self.completed_clean_paths.push(state.cfg_path.clone());
                    self.paths_explored += 1;
                }
            }
        }
    }
}

/// Generate all VC-7 taint, resource-bound, path-traversal, and FD-security VCs
/// directly from a validated [`CfgFunction`].
pub fn generate_taint_vcs(
    cfg: &CfgFunction,
    options: &TaintVcOptions,
) -> Result<TaintVcGenerationResult, VerifyError> {
    cfg.validate()?;
    let cfg_fingerprint = cfg.compute_fingerprint()?;

    let mut policy = cfg.taint_policy()?;
    if let Some(ref over) = options.policy_override {
        policy.untrusted_params.extend(over.untrusted_params.iter().cloned());
        if over.max_alloc.is_some() {
            policy.max_alloc = over.max_alloc;
        }
        if over.max_entries.is_some() {
            policy.max_entries = over.max_entries;
        }
        if over.max_body_size.is_some() {
            policy.max_body_size = over.max_body_size;
        }
        if over.max_regex_input.is_some() {
            policy.max_regex_input = over.max_regex_input;
        }
        policy.sanitizers.extend(over.sanitizers.iter().cloned());
        for (k, v) in &over.index_bounds {
            policy.index_bounds.insert(k.clone(), v.clone());
        }
        policy.require_fd_cloexec = over.require_fd_cloexec;
        policy.require_fd_nofollow = over.require_fd_nofollow;
        policy.require_fd_excl_for_create = over.require_fd_excl_for_create;
    }

    let mut ctx = TaintVcGenContext::new(cfg, policy.clone(), options);

    // Fail-closed on reachable UnsupportedIrConstruct nodes.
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
        return Ok(TaintVcGenerationResult {
            function_id: cfg.id.clone(),
            symbol: cfg.symbol.clone(),
            cfg_fingerprint,
            policy,
            taint_flows: Vec::new(),
            obligations: Vec::new(),
            unsupported: ctx.unsupported,
        });
    }

    let mut entry_state = SymTaintState {
        ssa_env: BTreeMap::new(),
        latest_var: BTreeMap::new(),
        fields: BTreeMap::new(),
        arrays: BTreeMap::new(),
        array_lens: BTreeMap::new(),
        coll_sizes: BTreeMap::new(),
        tainted_ssa: BTreeMap::new(),
        tainted_vars: BTreeMap::new(),
        tainted_fields: BTreeMap::new(),
        tainted_arrays: BTreeMap::new(),
        control_taint: BTreeSet::new(),
        tainted_loop_depth: 0,
        tainted_regex_objs: BTreeMap::new(),
        path_pred_vars: BTreeMap::new(),
        path_containment: BTreeMap::new(),
        string_literals: BTreeMap::new(),
        premises: Vec::new(),
        cfg_path: Vec::new(),
        loop_iters: BTreeMap::new(),
        active_loops: BTreeSet::new(),
    };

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

        if param.name == "this" {
            entry_state
                .premises
                .push(VcExpr::cmp(CmpOp::Gt, var_expr.clone(), VcExpr::int_lit(0)));
            entry_state
                .latest_var
                .insert("self".to_string(), var_expr.clone());
            ctx.entry_ssa.insert("self".to_string(), var_expr);
        }

        if ctx.policy.untrusted_params.contains(&param.name) {
            let origins = BTreeSet::from([param.name.clone()]);
            ctx.record_flow(cfg.entry_block, &param.name, &origins, "untrusted-source");
            entry_state
                .tainted_ssa
                .insert(param.name.clone(), origins.clone());
            entry_state
                .tainted_vars
                .insert(param.name.clone(), origins);
        }
    }

    // Seed member-path untrusted sources (e.g. `self.wire_len` or `pkt.len`).
    let member_sources: Vec<String> = ctx
        .policy
        .untrusted_params
        .iter()
        .filter(|s| s.contains('.'))
        .cloned()
        .collect();
    for ms in member_sources {
        if let Some((base, field)) = ms.split_once('.') {
            let canon = if base == "this" { "self" } else { base };
            let origins = BTreeSet::from([ms.clone()]);
            ctx.record_flow(cfg.entry_block, &ms, &origins, "untrusted-field-source");
            entry_state
                .tainted_fields
                .insert((canon.to_string(), field.to_string()), origins);
        }
    }

    // Assume function `requires` preconditions on entry.
    for req in &cfg.contract.requires {
        let req_expr = ctx.lower_expr(req, &mut entry_state, true, false);
        let req_bool = coerce_to_bool(req_expr).simplify();
        if req_bool != VcExpr::BoolLit(true) {
            entry_state.premises.push(req_bool);
        }
    }

    ctx.explore_block(cfg.entry_block, None, entry_state);

    // If the function has untrusted inputs and completed cleanly with ZERO unsafe sink VCs
    // (e.g. a fixed function that removed `abort()`/`assert()` or sanitized every sink),
    // emit a clean witnessing VC so dual-kernel AnTT can discharge a real theorem for the function.
    if ctx.obligations.is_empty() && ctx.unsupported.is_empty() && !ctx.policy.untrusted_params.is_empty() {
        let witness_path = ctx
            .completed_clean_paths
            .first()
            .cloned()
            .unwrap_or_else(|| vec![cfg.entry_block]);
        ctx.obligations.push(TaintVcObligation {
            taint_kind: TaintVcKind::NoTaintedAbort,
            taint_origins: ctx.policy.untrusted_params.clone(),
            sink_symbol: "clean_exit".to_string(),
            vc: VerificationCondition {
                id: "taint_vc_0_clean_exit".to_string(),
                kind: VcKind::Assertion,
                description: format!(
                    "all {} explored CFG path(s) of `{}` exit cleanly with no unsafe taint sink or abort",
                    ctx.completed_clean_paths.len().max(1),
                    cfg.symbol
                ),
                clause_text: "no_unsafe_taint_sink_reachable".to_string(),
                source_span: Some(cfg.source.clone()),
                cfg_path: witness_path,
                free_vars: BTreeMap::new(),
                premises: Vec::new(),
                goal: VcExpr::BoolLit(true),
                observed_exprs: BTreeMap::new(),
            },
        });
    }

    Ok(TaintVcGenerationResult {
        function_id: cfg.id.clone(),
        symbol: cfg.symbol.clone(),
        cfg_fingerprint,
        policy,
        taint_flows: ctx.taint_flows,
        obligations: ctx.obligations,
        unsupported: ctx.unsupported,
    })
}

/// Generate and solve all VC-7 taint, resource-bound, path-traversal, and FD-security VCs
/// using VC-4's decision procedure and concrete counterexample verifier.
pub fn verify_taint_vcs(
    cfg: &CfgFunction,
    options: &TaintVcOptions,
) -> Result<TaintVcReport, VerifyError> {
    let gen = generate_taint_vcs(cfg, options)?;
    let source_file = cfg.source.begin.file.clone();

    if !gen.unsupported.is_empty() {
        let diag = gen
            .unsupported
            .iter()
            .map(|u| format!("{} in {}: {}", u.construct, u.block, u.reason))
            .collect::<Vec<_>>()
            .join("; ");
        return Ok(TaintVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            policy: gen.policy,
            taint_flows: gen.taint_flows,
            overall_status: ProofStatus::Unsupported,
            vc_results: Vec::new(),
            counterexamples: Vec::new(),
            unsupported_constructs: gen.unsupported,
            unknown_reasons: Vec::new(),
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(format!("fail-closed unsupported IR construct(s): {diag}")),
        });
    }

    if gen.obligations.is_empty() {
        return Ok(TaintVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            policy: gen.policy,
            taint_flows: gen.taint_flows,
            overall_status: ProofStatus::Unproved,
            vc_results: Vec::new(),
            counterexamples: Vec::new(),
            unsupported_constructs: Vec::new(),
            unknown_reasons: vec![
                "function produced zero taint/resource/FS/FD VCs (declare //@ untrusted or FD/FS calls)"
                    .to_string(),
            ],
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(
                "function produced zero VC-7 taint/resource obligations".to_string(),
            ),
        });
    }

    let mut vc_results = Vec::with_capacity(gen.obligations.len());
    let mut counterexamples = Vec::new();
    let mut unknown_reasons = Vec::new();

    for obl in gen.obligations {
        let mut outcome = solve_vc(&obl.vc, &options.solver);
        if let VcOutcome::Refuted(ref mut cex) = outcome {
            enrich_taint_counterexample(&obl, cex);
            counterexamples.push(cex.clone());
        } else if let VcOutcome::Unknown { ref reason } = outcome {
            unknown_reasons.push(format!("{} ({}): {reason}", obl.vc.id, obl.taint_kind.as_str()));
        }
        vc_results.push(TaintVcResult {
            taint_kind: obl.taint_kind,
            taint_origins: obl.taint_origins,
            sink_symbol: obl.sink_symbol,
            vc: obl.vc,
            outcome,
        });
    }

    if !counterexamples.is_empty() {
        let diag = counterexamples
            .iter()
            .map(|c| c.explanation.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        return Ok(TaintVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            policy: gen.policy,
            taint_flows: gen.taint_flows,
            overall_status: ProofStatus::Violated,
            vc_results,
            counterexamples,
            unsupported_constructs: Vec::new(),
            unknown_reasons,
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(diag),
        });
    }

    let plain_results: Vec<VcResult> = vc_results
        .iter()
        .map(|r| VcResult {
            vc: r.vc.clone(),
            outcome: r.outcome.clone(),
        })
        .collect();
    let antt = build_vc_antt_project(&options.antt_project_name, cfg, &plain_results);
    if let Err(VerifyError::Unsupported { reason, .. }) = &antt {
        unknown_reasons.push(reason.clone());
    }
    if !unknown_reasons.is_empty() {
        let diag = unknown_reasons.join("; ");
        return Ok(TaintVcReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            policy: gen.policy,
            taint_flows: gen.taint_flows,
            overall_status: ProofStatus::Unproved,
            vc_results,
            counterexamples: Vec::new(),
            unsupported_constructs: Vec::new(),
            unknown_reasons,
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(format!("fail-closed unproved VC-7 obligation(s): {diag}")),
        });
    }

    let antt = antt?;

    Ok(TaintVcReport {
        function_id: gen.function_id,
        symbol: gen.symbol,
        source_file,
        cfg_fingerprint: gen.cfg_fingerprint,
        policy: gen.policy,
        taint_flows: gen.taint_flows,
        overall_status: ProofStatus::Proved,
        vc_results,
        counterexamples: Vec::new(),
        unsupported_constructs: Vec::new(),
        unknown_reasons: Vec::new(),
        theorem_strength: None,
        antt_project: Some(antt.project),
        antt_theorem_tiers: antt.theorem_tiers,
        antt_receipt: None,
        diagnostic: None,
    })
}

/// End-to-end VC-7 verification WITH real dual-kernel AnTT discharge (`0/0` axioms/holes).
pub fn verify_taint_vcs_with_antt(
    cfg: &CfgFunction,
    options: &TaintVcOptions,
    runner: &AnTTRunner,
) -> Result<TaintVcReport, VerifyError> {
    let mut report = verify_taint_vcs(cfg, options)?;
    if report.overall_status != ProofStatus::Proved {
        return Ok(report);
    }

    let Some(ref project) = report.antt_project else {
        report.overall_status = ProofStatus::ToolError;
        report.theorem_strength = None;
        report.diagnostic = Some("missing constructive AnTT project for proved VC-7 VCs".to_string());
        return Ok(report);
    };

    let receipt = runner.verify_project(project)?;
    receipt.verify_integrity()?;

    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != project.shown_theorems.len()
    {
        report.overall_status = ProofStatus::ToolError;
        report.theorem_strength = None;
        report.diagnostic = Some(format!(
            "dual-kernel AnTT discharge failed fail-closed check (verdict={:?}, axioms_none={}/{}, allow_axioms={}, allow_holes={})",
            receipt.verdict,
            receipt.dual_kernel.axioms_none_count,
            project.shown_theorems.len(),
            receipt.allow_axioms_used,
            receipt.allow_holes_used
        ));
        report.antt_receipt = Some(receipt);
        return Ok(report);
    }

    report.antt_receipt = Some(receipt);
    report.theorem_strength = Some(TheoremStrength::SemanticVcProved);
    Ok(report)
}

fn enrich_taint_counterexample(obl: &TaintVcObligation, cex: &mut ConcreteCounterexample) {
    let origins: Vec<&str> = obl.taint_origins.iter().map(String::as_str).collect();
    let tag = format!(
        "[VC-7 {} | sink={} | untrusted={}]",
        obl.taint_kind.as_str(),
        obl.sink_symbol,
        origins.join(",")
    );
    if obl.taint_kind == TaintVcKind::PathTraversal {
        let ch_ascii = cex
            .intermediate_bindings
            .get("boundary_char_ascii")
            .and_then(|v| v.as_int())
            .and_then(|n| u8::try_from(n).ok())
            .filter(|b| b.is_ascii_graphic())
            .map(|b| b as char)
            .unwrap_or('-');
        cex.explanation = format!(
            "{tag} {} (witness: root=\"/srv/www\", path=\"/srv/www{ch_ascii}secret/key\" where path[root.len]=='{ch_ascii}' != '/')",
            cex.explanation
        );
    } else {
        cex.explanation = format!("{tag} {}", cex.explanation);
    }
}

// ============================================================================
// Sink Classifiers & Pure Symbolic Helpers
// ============================================================================

fn short_symbol(sym: &str) -> &str {
    // Strip template arguments on final segment (`std::vector<int>::resize` -> `resize`).
    let after_ns = sym.rsplit("::").next().unwrap_or(sym);
    after_ns.split('<').next().unwrap_or(after_ns).trim()
}

fn is_explicit_user_assert(message: &str) -> bool {
    let lower = message.to_ascii_lowercase();
    !(lower.contains("signed arithmetic")
        || lower.contains("implicit narrowing")
        || lower.contains("divisor is non-zero")
        || lower.contains("shift count"))
}

fn is_abort_sink(callee_symbol: &str, short: &str) -> bool {
    matches!(
        short,
        "abort"
            | "terminate"
            | "__assert_fail"
            | "__assert_rtn"
            | "_wassert"
            | "__assert_func"
            | "__builtin_trap"
            | "quick_exit"
            | "_Exit"
    ) || callee_symbol.ends_with("::abort")
        || callee_symbol.ends_with("::terminate")
}

fn is_index_dispatch_sink(callee_symbol: &str, short: &str) -> bool {
    matches!(
        short,
        "at" | "dispatch"
            | "dispatch_to"
            | "dispatch_shard"
            | "get_shard"
            | "select_shard"
            | "route"
            | "route_shard"
            | "lookup_slot"
    ) || callee_symbol.contains("::dispatch")
}

fn is_collection_growth_sink(callee_symbol: &str) -> bool {
    let short = short_symbol(callee_symbol);
    matches!(
        short,
        "push_back"
            | "emplace_back"
            | "emplace"
            | "insert"
            | "insert_or_assign"
            | "try_emplace"
            | "append"
            | "push"
            | "push_front"
            | "emplace_front"
            | "add_entry"
            | "put_entry"
            | "cache_insert"
    )
}

fn is_framed_body_sink(callee_symbol: &str, short: &str) -> bool {
    let lower = short.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "append_body"
            | "consume_body"
            | "consume_body_chunk"
            | "accumulate_body"
            | "deliver_body"
            | "write_body"
            | "forward_request"
            | "accept_chunk"
            | "process_chunk"
            | "decompress_chunk"
            | "accept_frame"
    ) || callee_symbol.to_ascii_lowercase().contains("append_body")
}

fn is_body_total_field(field: &str) -> bool {
    let lower = field.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "total_bytes" | "body_bytes" | "body_size" | "accumulated_bytes" | "received_bytes"
    )
}

fn is_regex_construct_sink(callee_symbol: &str, short: &str) -> bool {
    let lower_sym = callee_symbol.to_ascii_lowercase();
    let lower_short = short.to_ascii_lowercase();
    lower_sym.contains("basic_regex::basic_regex")
        || lower_sym.ends_with("regex::regex")
        || matches!(lower_short.as_str(), "regcomp" | "compile_regex" | "make_regex")
}

fn is_regex_match_sink(callee_symbol: &str, short: &str) -> bool {
    let lower_short = short.to_ascii_lowercase();
    matches!(
        lower_short.as_str(),
        "regex_match" | "regex_search" | "regex_replace" | "regexec"
    ) || callee_symbol.contains("::regex_match")
        || callee_symbol.contains("::regex_search")
        || callee_symbol.contains("::regex_replace")
}

fn is_filesystem_path_sink(_callee_symbol: &str, short: &str) -> bool {
    matches!(
        short,
        "open"
            | "openat"
            | "open_readonly"
            | "open_file"
            | "fopen"
            | "stat"
            | "lstat"
            | "fstatat"
            | "unlink"
            | "unlinkat"
            | "rename"
            | "mkdir"
            | "mkdirat"
            | "serve_file"
            | "read_file"
            | "access"
            | "chmod"
            | "chown"
    )
}

fn is_fd_security_sink(_callee_symbol: &str, short: &str) -> bool {
    matches!(
        short,
        "open" | "openat" | "pipe" | "pipe2" | "socket" | "mkstemp" | "mkostemp" | "mkdir" | "mkdirat"
    )
}

fn is_receiver_arg(expr: &SharedExpr) -> bool {
    matches!(
        expr.ty(),
        SharedType::Pointer { .. }
            | SharedType::Reference { .. }
            | SharedType::Record { .. }
            | SharedType::Collection { .. }
            | SharedType::Map { .. }
            | SharedType::Set { .. }
            | SharedType::Opaque { .. }
    )
}

fn extract_static_array_len(ty: &SharedType, source_type: &str) -> Option<i128> {
    if let SharedType::Collection { .. } = ty {
        // Check `T[N]` syntax in source_type.
        if let (Some(l), Some(r)) = (source_type.find('['), source_type.find(']')) {
            if l + 1 < r {
                if let Ok(n) = source_type[l + 1..r].trim().parse::<i128>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    if let (Some(l), Some(r)) = (source_type.find('['), source_type.find(']')) {
        if l + 1 < r {
            if let Ok(n) = source_type[l + 1..r].trim().parse::<i128>() {
                if n > 0 {
                    return Some(n);
                }
            }
        }
    }
    None
}

fn unwrap_add_to_math(expr: &VcExpr) -> VcExpr {
    match expr {
        VcExpr::Arith {
            op: ArithOp::Add,
            lhs,
            rhs,
            ..
        } => VcExpr::add_math(unwrap_add_to_math(lhs), unwrap_add_to_math(rhs)),
        VcExpr::Cast { expr: inner, .. } => unwrap_add_to_math(inner),
        other => other.clone(),
    }
}

fn find_framing_flag(
    state: &SymTaintState,
    params: &[contracts_ir::SharedParameter],
    candidates: &[&str],
) -> Option<VcExpr> {
    for cand in candidates {
        if let Some(p) = params
            .iter()
            .find(|p| p.name.eq_ignore_ascii_case(cand))
        {
            if let Some(v) = state.latest_var.get(&p.name) {
                return Some(v.clone());
            }
        }
        for ((_, f), v) in &state.fields {
            if f.eq_ignore_ascii_case(cand) {
                return Some(v.clone());
            }
        }
    }
    None
}

fn find_named_int_var(
    state: &SymTaintState,
    params: &[contracts_ir::SharedParameter],
    candidates: &[&str],
) -> Option<VcExpr> {
    for cand in candidates {
        if let Some(p) = params
            .iter()
            .find(|p| p.name == *cand && matches!(p.ty, SharedType::Integer { .. }))
        {
            if let Some(v) = state.latest_var.get(&p.name) {
                return Some(v.clone());
            }
        }
    }
    None
}

fn extract_string_literal(expr: &SharedExpr) -> Option<String> {
    match expr {
        SharedExpr::Literal {
            value: Value::String(s),
            ..
        } => {
            // Clang JSON `StringLiteral` values often include surrounding quotes `"..."`.
            let unquoted = s
                .strip_prefix('"')
                .and_then(|t| t.strip_suffix('"'))
                .unwrap_or(s);
            Some(unquoted.to_string())
        }
        SharedExpr::Convert { operand, .. } => extract_string_literal(operand),
        _ => None,
    }
}

/// Evaluate a constant bitwise expression (e.g. `O_WRONLY | O_CREAT | O_CLOEXEC`) if fully concrete.
fn eval_const_bitwise(expr: &VcExpr) -> Option<i128> {
    match expr {
        VcExpr::IntLit { value, .. } => Some(*value),
        VcExpr::Cast { expr: inner, .. } => eval_const_bitwise(inner),
        VcExpr::Arith {
            op, lhs, rhs, ..
        } => {
            let l = eval_const_bitwise(lhs)?;
            let r = eval_const_bitwise(rhs)?;
            match op {
                ArithOp::BitOr => Some(l | r),
                ArithOp::BitAnd => Some(l & r),
                ArithOp::BitXor => Some(l ^ r),
                ArithOp::Add => l.checked_add(r),
                ArithOp::Sub => l.checked_sub(r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Soundly check whether single bit `bit` is guaranteed set in `expr`.
fn has_flag_bit(expr: &VcExpr, bit: i128) -> VcExpr {
    if let Some(c) = eval_const_bitwise(expr) {
        return VcExpr::BoolLit((c & bit) == bit);
    }
    match expr {
        VcExpr::Cast { expr: inner, .. } => has_flag_bit(inner, bit),
        VcExpr::Arith {
            op: ArithOp::BitOr,
            lhs,
            rhs,
            ..
        } => VcExpr::or(vec![has_flag_bit(lhs, bit), has_flag_bit(rhs, bit)]).simplify(),
        VcExpr::Arith {
            op: ArithOp::BitAnd,
            lhs,
            rhs,
            ..
        } => VcExpr::and(vec![has_flag_bit(lhs, bit), has_flag_bit(rhs, bit)]).simplify(),
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ..
        } => VcExpr::Ite {
            cond: cond.clone(),
            then_e: Box::new(has_flag_bit(then_e, bit)),
            else_e: Box::new(has_flag_bit(else_e, bit)),
            ty: VcType::Bool,
        }
        .simplify(),
        other => VcExpr::cmp(
            CmpOp::Eq,
            VcExpr::Arith {
                op: ArithOp::BitAnd,
                lhs: Box::new(other.clone()),
                rhs: Box::new(VcExpr::int_lit(bit)),
                bits: Some(64),
                signed: false,
                overflow: OverflowMode::NotApplicable,
            },
            VcExpr::int_lit(bit),
        ),
    }
}

fn describe_missing_flags(expr: &VcExpr, required: &[(&str, i128)]) -> String {
    if let Some(c) = eval_const_bitwise(expr) {
        let missing: Vec<&str> = required
            .iter()
            .filter(|(_, bit)| (c & *bit) != *bit)
            .map(|(name, _)| *name)
            .collect();
        if !missing.is_empty() {
            return format!(" (flags=0x{:x}, missing: {})", c, missing.join(", "));
        }
    }
    String::new()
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

fn canonical_base_name(expr: &SharedExpr) -> String {
    match expr {
        SharedExpr::Parameter { name, .. } => {
            if name == "this" || name == "self" {
                "self".to_string()
            } else {
                name.clone()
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
        } if target_id == "cpp::addr_of" && args.len() == 1 => canonical_base_name(&args[0]),
        _ => "obj".to_string(),
    }
}

fn lower_literal(value: &Value, ty: &SharedType) -> VcExpr {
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
