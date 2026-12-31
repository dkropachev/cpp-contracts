//! Concurrency, execution-domain safety, and cancellation/close-queue liveness VCs
//! (Issue #638 / VC-8).
//!
//! Operates directly on real source-extracted [`contracts_ir::CfgFunction`] graphs:
//! 1. **Execution-Domain Safety VCs** (discharged via VC-4's symbolic solver +
//!    constructive dual-kernel AnTT with `0/0` axioms/holes and verified concrete
//!    counterexamples on failure):
//!    - [`ConcurrencyVcKind::CrossShardDataRace`]: rejects non-atomic writes
//!      (`FieldStore` / `IndexStore` / `SliceCopy`) to `cross_shard_atomic`,
//!      `immutable_after_publish` (post-publish), or foreign `shard_local` objects
//!      without atomic synchronization (`std::atomic` / mutex / lock guard) or
//!      explicit cross-shard message passing (`submit_to` / `invoke_on`).
//!    - [`ConcurrencyVcKind::TeardownBarrier`]: requires a dominating cross-shard
//!      synchronization barrier (`invoke_on_all` / `barrier_wait` / `join_all` /
//!      `all_shards_destroyed == true`) before freeing, destroying, or recycling a
//!      shared ID, slot, or handle.
//!    - [`ConcurrencyVcKind::NonBlockingDomain`]: rejects reachable calls to
//!      blocking syscalls, blocking OS synchronization primitives, or blocking
//!      descriptors (opened without `O_NONBLOCK`) inside `non_blocking_reactor`
//!      functions.
//! 2. **Cancellation, Throttle-Release & Close-Queue Liveness VCs** (extending
//!    Tier 2 `Temporal.antt` / `crate::temporal` with `progress.discharged_by_safety == false`
//!    and `0/0` dual-kernel AnTT discharge):
//!    - [`ConcurrencyLivenessKind::AbortWakesWaiters`]: verifies every abort/cancel
//!      path wakes or fails every blocked/backpressured waiter.
//!    - [`ConcurrencyLivenessKind::DestroyReleasesThrottles`]: verifies destroy
//!      paths release all held throttles/permits/gates so parent supergroups cannot
//!      remain permanently throttled/starved.
//!    - [`ConcurrencyLivenessKind::ClosePreservesEof`]: verifies closing a bounded
//!      queue (even when `len == capacity`) preserves the terminal EOF/error marker
//!      so consumers eventually observe EOF/error.

use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_ir::{
    ArithmeticDomain, BasicBlock, BlockId, CfgFunction, CfgStmt, CfgTerminator, ExecutionDomain,
    OverflowMode, SharedExpr, SharedType, SourceSpan,
};
use contracts_schema::{canonical_json_sha256, ProgressRecord, ProofStatus, TheoremStrength};
use contracts_sidecar::{TargetBlock, TypeBlock};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::classify::build_progress_record;
use crate::error::VerifyError;
use crate::temporal::{
    build_protocol_progress_antt_project, check_fair_leads_to, enforce_non_promotion_guard,
    verify_protocol_fair_progress, FairLeadsToReport, FairnessPremise, FiniteModel, LassoWitness,
    ProtocolProgressSpec, ProtocolProgressVerification, StateId,
};
use crate::vc::antt_discharge::{build_vc_antt_project, AnTTDischargeTier};
use crate::vc::expr::{int_bounds, ArithOp, CmpOp, VcExpr, VcType};
use crate::vc::solver::{solve_vc, ConcreteCounterexample, SolverOptions, VcOutcome};
use crate::vc::vcgen::{UnsupportedVcDiagnostic, VcKind, VerificationCondition};
use crate::vc::VcResult;

/// Linux `O_NONBLOCK` file status flag (`04000` octal = `0x800` = `2048`).
pub const POSIX_O_NONBLOCK: i128 = 0x800;

/// Linux `fcntl` blocking lock command `F_SETLKW` (`7`) and OFD variant (`38`).
pub const POSIX_F_SETLKW: i128 = 7;
pub const POSIX_F_OFD_SETLKW: i128 = 38;
/// Linux `fcntl` file status flag setter `F_SETFL` (`4`).
pub const POSIX_F_SETFL: i128 = 4;

/// Classification of VC-8 execution-domain safety obligations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ConcurrencyVcKind {
    CrossShardDataRace,
    TeardownBarrier,
    NonBlockingDomain,
}

impl ConcurrencyVcKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::CrossShardDataRace => "cross-shard-data-race",
            Self::TeardownBarrier => "teardown-barrier",
            Self::NonBlockingDomain => "non-blocking-domain",
        }
    }
}

/// Classification of VC-8 cancellation, throttle-release, and close-queue liveness obligations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ConcurrencyLivenessKind {
    AbortWakesWaiters,
    DestroyReleasesThrottles,
    ClosePreservesEof,
}

impl ConcurrencyLivenessKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AbortWakesWaiters => "abort-wakes-waiters",
            Self::DestroyReleasesThrottles => "destroy-releases-throttles",
            Self::ClosePreservesEof => "close-preserves-eof",
        }
    }
}

/// Configuration for VC-8 concurrency safety & liveness verification.
#[derive(Debug, Clone)]
pub struct ConcurrencyVcOptions {
    /// Maximum CFG paths explored before failing closed.
    pub max_paths: usize,
    /// Maximum visits per basic block along a single path (bounded loop/cycle guard).
    pub max_block_visits: usize,
    /// Solver options forwarded to VC-4's pure-Rust decision procedure.
    pub solver: SolverOptions,
    /// Project name for constructive dual-kernel AnTT discharge.
    pub antt_project_name: String,
    /// Enable cross-shard / thread-affinity data-race VCs.
    pub check_data_race: bool,
    /// Enable cross-shard teardown-barrier VCs.
    pub check_teardown_barrier: bool,
    /// Enable non-blocking reactor domain VCs (when function carries `NonBlockingReactor`
    /// or `force_non_blocking_domain == true`).
    pub check_non_blocking_domain: bool,
    /// Force non-blocking reactor checking even if `NonBlockingReactor` is not in metadata.
    pub force_non_blocking_domain: bool,
}

impl Default for ConcurrencyVcOptions {
    fn default() -> Self {
        Self {
            max_paths: 256,
            max_block_visits: 4,
            solver: SolverOptions::default(),
            antt_project_name: "vc8_concurrency".to_string(),
            check_data_race: true,
            check_teardown_barrier: true,
            check_non_blocking_domain: true,
            force_non_blocking_domain: false,
        }
    }
}

/// One concurrency safety VC paired with its VC-4 decision outcome.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConcurrencyVcEntry {
    pub concurrency_kind: ConcurrencyVcKind,
    pub result: VcResult,
}

/// Generated concurrency safety VCs prior to solving.
#[derive(Debug, Clone)]
pub struct ConcurrencyVcGeneration {
    pub function_id: String,
    pub symbol: String,
    pub cfg_fingerprint: String,
    pub vcs: Vec<(ConcurrencyVcKind, VerificationCondition)>,
    pub unsupported: Vec<UnsupportedVcDiagnostic>,
}

/// End-to-end verification report for VC-8 execution-domain safety obligations.
#[derive(Debug, Clone)]
pub struct ConcurrencySafetyReport {
    pub function_id: String,
    pub symbol: String,
    pub source_file: String,
    pub cfg_fingerprint: String,
    pub overall_status: ProofStatus,
    pub entries: Vec<ConcurrencyVcEntry>,
    pub counterexamples: Vec<ConcreteCounterexample>,
    pub unsupported_constructs: Vec<UnsupportedVcDiagnostic>,
    pub unknown_reasons: Vec<String>,
    pub theorem_strength: Option<TheoremStrength>,
    pub antt_project: Option<AnTTProjectInput>,
    pub antt_theorem_tiers: BTreeMap<String, AnTTDischargeTier>,
    pub antt_receipt: Option<AnTTReceipt>,
    pub diagnostic: Option<String>,
}

impl ConcurrencySafetyReport {
    pub fn all_vcs_proved(&self) -> bool {
        !self.entries.is_empty()
            && self.unsupported_constructs.is_empty()
            && self.counterexamples.is_empty()
            && self.unknown_reasons.is_empty()
            && self.entries.iter().all(|e| e.result.outcome.is_proved())
    }
}

/// End-to-end verification report for VC-8 cancellation, throttle-release, and
/// close-queue liveness obligations (`progress.discharged_by_safety == false`).
#[derive(Debug, Clone)]
pub struct ConcurrencyLivenessReport {
    pub kind: ConcurrencyLivenessKind,
    pub function_id: String,
    pub symbol: String,
    pub source_file: String,
    pub cfg_fingerprint: String,
    pub status: ProofStatus,
    /// Strictly enforces `progress.discharged_by_safety == false`.
    pub progress: ProgressRecord,
    pub model: FiniteModel,
    pub fair_report: FairLeadsToReport,
    pub protocol_verification: Option<ProtocolProgressVerification>,
    pub lasso_witness: Option<LassoWitness>,
    /// Underlying CFG transition-step VCs (used to derive the transition system;
    /// NEVER discharge liveness on their own!).
    pub transition_vc_results: Vec<VcResult>,
    pub counterexamples: Vec<ConcreteCounterexample>,
    pub unsupported_constructs: Vec<UnsupportedVcDiagnostic>,
    pub antt_project: Option<AnTTProjectInput>,
    pub antt_receipt: Option<AnTTReceipt>,
    pub diagnostic: Option<String>,
}

/// Attach parsed sidecar `//@ domain` annotations from a [`TargetBlock`] and
/// matching [`TypeBlock`]s onto `cfg.metadata`, and re-seal `cfg`'s cryptographic
/// fingerprint.
pub fn attach_sidecar_domains_to_cfg(
    cfg: &mut CfgFunction,
    target: &TargetBlock,
    type_blocks: &[TypeBlock],
) -> Result<(), VerifyError> {
    for &dom in &target.domains {
        cfg.add_execution_domain(dom);
    }
    for (obj, &dom) in &target.object_domains {
        cfg.add_object_domain(obj.clone(), dom);
    }

    // Propagate type-level `//@ domain` annotations onto matching parameters (`this`/`self`, etc.).
    if !type_blocks.is_empty() {
        let mut type_domains: BTreeMap<String, ExecutionDomain> = BTreeMap::new();
        for tb in type_blocks {
            if let Some(&dom) = tb.domains.first() {
                let raw_name = tb.type_payload.cpp.trim();
                let short = raw_name.rsplit("::").next().unwrap_or(raw_name).trim();
                type_domains.insert(raw_name.to_string(), dom);
                type_domains.insert(short.to_string(), dom);
            }
        }
        let mut to_add = Vec::new();
        for param in &cfg.params {
            let param_key = if param.name == "this" {
                "self".to_string()
            } else {
                param.name.clone()
            };
            if cfg.metadata.object_domains.contains_key(&param_key) {
                continue;
            }
            if let Some(rec_name) = extract_record_name(&param.ty, &param.source_type) {
                let short = rec_name.rsplit("::").next().unwrap_or(&rec_name);
                if let Some(&dom) = type_domains
                    .get(&rec_name)
                    .or_else(|| type_domains.get(short))
                {
                    to_add.push((param_key, dom));
                }
            }
        }
        for (param_key, dom) in to_add {
            cfg.add_object_domain(param_key, dom);
        }
    }

    *cfg = cfg.clone().seal()?;
    Ok(())
}

fn extract_record_name(ty: &SharedType, source_type: &str) -> Option<String> {
    match ty {
        SharedType::Record { name, .. } => Some(name.clone()),
        SharedType::Pointer {
            pointee: Some(inner),
            ..
        }
        | SharedType::Reference {
            referent: Some(inner),
            ..
        } => extract_record_name(inner, source_type),
        _ => {
            let cleaned = source_type
                .replace("const ", "")
                .replace("struct ", "")
                .replace("class ", "")
                .replace(['*', '&'], " ");
            let tok = cleaned.split_whitespace().next()?.trim();
            if tok.is_empty() {
                None
            } else {
                Some(tok.to_string())
            }
        }
    }
}

// ============================================================================
// Callee / symbol classification helpers (strictly generic, repo-agnostic)
// ============================================================================

fn last_symbol_segment(sym: &str) -> &str {
    let without_tpl = sym.split('<').next().unwrap_or(sym);
    without_tpl
        .rsplit("::")
        .next()
        .unwrap_or(without_tpl)
        .trim()
}

fn normalized_symbol(sym: &str) -> String {
    sym.trim().to_ascii_lowercase()
}

fn is_atomic_call(callee_symbol: &str, callee_id: Option<&str>) -> bool {
    callee_symbol.starts_with("std::atomic::")
        || callee_id.is_some_and(|id| id.starts_with("cpp:atomic:"))
        || normalized_symbol(callee_symbol).contains("atomic_")
}

fn is_cross_shard_dispatch_call(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol).to_ascii_lowercase();
    matches!(
        seg.as_str(),
        "submit_to"
            | "invoke_on"
            | "invoke_on_all"
            | "invoke_on_others"
            | "post_to_shard"
            | "dispatch_to_shard"
            | "send_to_shard"
    ) || seg.starts_with("submit_to_")
        || seg.starts_with("invoke_on_")
}

fn is_lock_acquire_call(callee_symbol: &str) -> bool {
    let low = normalized_symbol(callee_symbol);
    let seg = last_symbol_segment(&low);
    if seg == "try_lock" || seg == "unlock" || seg.starts_with('~') {
        return false;
    }
    if matches!(
        seg,
        "lock"
            | "lock_shared"
            | "pthread_mutex_lock"
            | "pthread_rwlock_wrlock"
            | "pthread_rwlock_rdlock"
            | "acquire_lock"
            | "spin_lock"
    ) {
        return true;
    }
    // RAII lock guard constructors (`std::lock_guard`, `std::scoped_lock`, `std::unique_lock`).
    (low.contains("lock_guard::lock_guard")
        || low.contains("scoped_lock::scoped_lock")
        || low.contains("unique_lock::unique_lock"))
        && !low.contains('~')
}

fn is_lock_release_call(callee_symbol: &str) -> bool {
    let low = normalized_symbol(callee_symbol);
    let seg = last_symbol_segment(&low);
    matches!(
        seg,
        "unlock"
            | "unlock_shared"
            | "pthread_mutex_unlock"
            | "pthread_rwlock_unlock"
            | "release_lock"
            | "spin_unlock"
    ) || low.contains("~lock_guard")
        || low.contains("~scoped_lock")
        || low.contains("~unique_lock")
}

fn is_publish_call(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol).to_ascii_lowercase();
    matches!(
        seg.as_str(),
        "publish" | "mark_published" | "publish_immutable" | "freeze" | "seal"
    ) || seg.starts_with("publish_")
}

fn is_teardown_barrier_call(callee_symbol: &str) -> bool {
    let low = normalized_symbol(callee_symbol);
    let seg = last_symbol_segment(&low);
    matches!(
        seg,
        "invoke_on_all"
            | "barrier_wait"
            | "join_all"
            | "wait_all_shards"
            | "sync_all_shards"
            | "quiesce_all"
            | "quiesce_all_shards"
            | "drain_all_shards"
            | "teardown_barrier"
            | "cross_shard_barrier"
            | "shard_barrier"
            | "all_shards_barrier"
            | "arrive_and_wait"
    ) || seg.starts_with("invoke_on_all_")
        || seg.starts_with("barrier_wait_")
        || seg.starts_with("wait_all_shards")
        || seg.contains("teardown_barrier")
}

fn is_shared_id_reclamation_call(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol).to_ascii_lowercase();
    matches!(
        seg.as_str(),
        "release_id"
            | "free_id"
            | "recycle_id"
            | "reclaim_id"
            | "deallocate_id"
            | "return_id"
            | "reuse_id"
            | "put_back_id"
            | "push_free_id"
            | "release_slot"
            | "free_slot"
            | "recycle_slot"
            | "reclaim_slot"
            | "deallocate_slot"
            | "release_handle"
            | "free_handle"
            | "recycle_handle"
            | "reclaim_handle"
            | "deallocate_handle"
            | "free_shared"
            | "deallocate_shared"
            | "destroy_shared_slot"
            | "recycle_shared_id"
    )
}

fn is_reclamation_field_name(field: &str) -> bool {
    let low = field.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "free_slots"
            | "free_ids"
            | "reusable_ids"
            | "slot_in_use"
            | "id_in_use"
            | "id_reusable"
            | "slot_reusable"
            | "freelist"
            | "free_list"
            | "id_pool"
    )
}

fn is_barrier_state_var(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "all_shards_destroyed"
            | "barrier_complete"
            | "barrier_completed"
            | "teardown_complete"
            | "teardown_barrier_done"
            | "shards_quiesced"
            | "all_shards_quiesced"
    )
}

fn is_open_syscall(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol);
    matches!(seg, "open" | "open64" | "openat" | "openat64" | "__open")
}

fn is_fcntl_syscall(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol);
    matches!(seg, "fcntl" | "fcntl64")
}

fn is_reactor_fd_io_call(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol).to_ascii_lowercase();
    matches!(
        seg.as_str(),
        "reactor_read"
            | "reactor_write"
            | "reactor_poll_fd"
            | "register_fd"
            | "async_read_fd"
            | "async_write_fd"
            | "io_read_fd"
            | "io_write_fd"
            | "read"
            | "write"
            | "readv"
            | "writev"
            | "recv"
            | "send"
            | "recvfrom"
            | "sendto"
            | "recvmsg"
            | "sendmsg"
    )
}

/// Returns `Some(reason)` if `callee_symbol` is an unconditionally blocking
/// syscall or blocking synchronization primitive forbidden inside
/// `non_blocking_reactor`.
pub fn classify_blocking_reactor_callee(callee_symbol: &str) -> Option<&'static str> {
    let low = normalized_symbol(callee_symbol);
    let seg = last_symbol_segment(&low);

    // Explicitly non-blocking / offloaded operations are permitted.
    if seg == "try_lock"
        || seg == "try_lock_shared"
        || seg.starts_with("nonblocking_")
        || seg.starts_with("non_blocking_")
        || seg.starts_with("async_")
        || seg.starts_with("offload_")
        || seg.starts_with("io_pool_")
        || seg.starts_with("submit_")
    {
        return None;
    }

    match seg {
        "pread" | "pwrite" | "preadv" | "pwritev" | "pread64" | "pwrite64" => {
            Some("blocking positional file I/O syscall")
        }
        "fsync" | "fdatasync" | "sync" | "syncfs" => Some("blocking filesystem sync syscall"),
        "flock" | "lockf" => Some("blocking file lock syscall"),
        "sleep" | "usleep" | "nanosleep" | "clock_nanosleep" | "pause" | "sleep_for"
        | "sleep_until" => Some("blocking thread sleep call"),
        "pthread_mutex_lock"
        | "pthread_rwlock_rdlock"
        | "pthread_rwlock_wrlock"
        | "pthread_cond_wait"
        | "pthread_cond_timedwait"
        | "pthread_join"
        | "sem_wait"
        | "futex_wait" => Some("blocking POSIX thread synchronization call"),
        "waitpid" | "wait4" | "epoll_wait" | "poll" | "ppoll" | "select" | "pselect"
        | "getaddrinfo" | "gethostbyname" => Some("blocking OS wait/network syscall"),
        "blocking_read" | "blocking_write" | "blocking_lock" | "blocking_wait" => {
            Some("explicitly blocking helper call")
        }
        _ => {
            // C++ standard library blocking synchronization primitives.
            if (low.contains("mutex") && (seg == "lock" || seg == "lock_shared"))
                || low.contains("lock_guard::lock_guard")
                || low.contains("scoped_lock::scoped_lock")
                || low.contains("unique_lock::unique_lock")
                || (low.contains("condition_variable")
                    && matches!(seg, "wait" | "wait_for" | "wait_until"))
                || (low.contains("thread") && seg == "join")
                || (low.contains("future") && matches!(seg, "get" | "wait"))
                || (low.contains("semaphore") && seg == "acquire")
                || (low.contains("barrier") && seg == "arrive_and_wait")
                || (low.contains("latch") && seg == "wait")
            {
                Some("blocking C++ synchronization primitive")
            } else if matches!(seg, "read" | "write" | "readv" | "writev" | "accept" | "connect")
                && !low.contains("::")
            {
                Some("blocking POSIX I/O syscall")
            } else {
                None
            }
        }
    }
}

fn is_wake_waiter_call(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol).to_ascii_lowercase();
    seg.contains("wake")
        || seg.contains("notify")
        || seg.contains("unblock")
        || seg.contains("signal_waiter")
        || seg.contains("fail_waiter")
        || seg.contains("cancel_waiter")
        || seg.contains("resume_waiter")
        || seg.contains("break_waiter")
        || seg.contains("set_exception")
        || seg == "signal"
        || seg == "broadcast"
}

fn is_release_throttle_call(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol).to_ascii_lowercase();
    seg.contains("release_throttle")
        || seg.contains("release_permit")
        || seg.contains("unthrottle")
        || seg.contains("release_gate")
        || seg.contains("put_permit")
        || seg.contains("return_permit")
        || seg.contains("signal_permit")
        || seg.contains("drop_throttle")
        || seg.contains("clear_throttle")
        || seg.contains("signal_gate")
        || seg.contains("release_units")
}

fn is_set_eof_call(callee_symbol: &str) -> bool {
    let seg = last_symbol_segment(callee_symbol).to_ascii_lowercase();
    seg.contains("set_eof")
        || seg.contains("mark_eof")
        || seg.contains("signal_eof")
        || seg.contains("deliver_eof")
        || seg.contains("sticky_eof")
        || seg.contains("notify_eof")
        || seg.contains("push_unbounded_eof")
        || seg.contains("set_error_eof")
}

// ============================================================================
// Symbolic CFG Path Walker shared by Safety & Liveness VC-8 engines
// ============================================================================

#[derive(Debug, Clone)]
struct ConcurrencyPathState {
    ssa_env: BTreeMap<String, VcExpr>,
    latest_var: BTreeMap<String, VcExpr>,
    fields: BTreeMap<(String, String), VcExpr>,
    premises: Vec<VcExpr>,
    cfg_path: Vec<BlockId>,
    visit_counts: BTreeMap<BlockId, usize>,
    // Execution-domain safety tracking
    lock_depth: usize,
    published_flags: BTreeMap<String, bool>,
    teardown_barrier_done: bool,
    fd_nonblock: BTreeMap<String, VcExpr>,
    fd_opened_flags: BTreeMap<String, VcExpr>,
    blocking_calls_seen: usize,
    sync_writes_seen: usize,
    reclamation_sites_seen: usize,
    // Liveness transition tracking
    waiters_woken_by_call: bool,
    throttles_released_by_call: bool,
    eof_marked_by_call: bool,
}

impl ConcurrencyPathState {
    fn new() -> Self {
        Self {
            ssa_env: BTreeMap::new(),
            latest_var: BTreeMap::new(),
            fields: BTreeMap::new(),
            premises: Vec::new(),
            cfg_path: Vec::new(),
            visit_counts: BTreeMap::new(),
            lock_depth: 0,
            published_flags: BTreeMap::new(),
            teardown_barrier_done: false,
            fd_nonblock: BTreeMap::new(),
            fd_opened_flags: BTreeMap::new(),
            blocking_calls_seen: 0,
            sync_writes_seen: 0,
            reclamation_sites_seen: 0,
            waiters_woken_by_call: false,
            throttles_released_by_call: false,
            eof_marked_by_call: false,
        }
    }
}

struct ConcurrencyWalker<'a> {
    cfg: &'a CfgFunction,
    block_map: BTreeMap<BlockId, &'a BasicBlock>,
    options: &'a ConcurrencyVcOptions,
    free_vars: BTreeMap<String, VcType>,
    var_domain_premises: BTreeMap<String, Vec<VcExpr>>,
    entry_ssa: BTreeMap<String, VcExpr>,
    entry_fields: BTreeMap<(String, String), VcExpr>,
    param_names: BTreeSet<String>,
    vcs: Vec<(ConcurrencyVcKind, VerificationCondition)>,
    unsupported: Vec<UnsupportedVcDiagnostic>,
    terminal_states: Vec<ConcurrencyPathState>,
    next_vc_idx: usize,
    next_fresh_idx: usize,
    paths_explored: usize,
    emit_safety_vcs: bool,
}

impl<'a> ConcurrencyWalker<'a> {
    fn new(
        cfg: &'a CfgFunction,
        options: &'a ConcurrencyVcOptions,
        emit_safety_vcs: bool,
    ) -> Self {
        let block_map = cfg.blocks.iter().map(|bb| (bb.id, bb)).collect();
        let param_names = cfg
            .params
            .iter()
            .map(|p| {
                if p.name == "this" {
                    "self".to_string()
                } else {
                    p.name.clone()
                }
            })
            .collect();
        Self {
            cfg,
            block_map,
            options,
            free_vars: BTreeMap::new(),
            var_domain_premises: BTreeMap::new(),
            entry_ssa: BTreeMap::new(),
            entry_fields: BTreeMap::new(),
            param_names,
            vcs: Vec::new(),
            unsupported: Vec::new(),
            terminal_states: Vec::new(),
            next_vc_idx: 0,
            next_fresh_idx: 0,
            paths_explored: 0,
            emit_safety_vcs,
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

    fn read_field(
        &mut self,
        state: &mut ConcurrencyPathState,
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

    fn is_constructor(&self) -> bool {
        if !matches!(self.cfg.return_type, SharedType::Void { .. }) {
            return false;
        }
        if let Some((prefix, last)) = self.cfg.symbol.rsplit_once("::") {
            let owner = prefix.rsplit("::").next().unwrap_or(prefix);
            return owner == last;
        }
        false
    }

    fn effective_object_domain(&self, canon_base: &str) -> Option<ExecutionDomain> {
        if let Some(&dom) = self.cfg.metadata.object_domains.get(canon_base) {
            return Some(dom);
        }
        let root = canon_base.split('.').next().unwrap_or(canon_base);
        if let Some(&dom) = self.cfg.metadata.object_domains.get(root) {
            return Some(dom);
        }
        // Only apply function-level ownership domains to non-local parameters (`self` or ptr/ref params).
        if !self.param_names.contains(root) {
            return None;
        }
        for dom in &self.cfg.metadata.execution_domains {
            if matches!(
                dom,
                ExecutionDomain::CrossShardAtomic
                    | ExecutionDomain::ImmutableAfterPublish
                    | ExecutionDomain::ShardLocal
            ) {
                return Some(*dom);
            }
        }
        None
    }

    fn is_non_blocking_reactor(&self) -> bool {
        self.options.check_non_blocking_domain
            && (self.options.force_non_blocking_domain
                || self
                    .cfg
                    .has_execution_domain(ExecutionDomain::NonBlockingReactor))
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_vc(
        &mut self,
        ckind: ConcurrencyVcKind,
        id_prefix: &str,
        description: String,
        clause_text: String,
        source_span: Option<SourceSpan>,
        state: &ConcurrencyPathState,
        extra_premises: &[VcExpr],
        goal: VcExpr,
        observed_extra: BTreeMap<String, VcExpr>,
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
        for e in observed_extra.values() {
            e.collect_free_vars(&mut used_vars);
        }

        let mut domain_premises = Vec::new();
        for name in used_vars.keys() {
            if let Some(dom) = self.var_domain_premises.get(name) {
                for d in dom {
                    if !premises.contains(d) && !domain_premises.contains(d) {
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

        self.vcs.push((
            ckind,
            VerificationCondition {
                id: format!("{id_prefix}_{idx}"),
                kind: VcKind::Assertion,
                description,
                clause_text,
                source_span,
                cfg_path: state.cfg_path.clone(),
                free_vars,
                premises: domain_premises,
                goal: simplified_goal,
                observed_exprs: observed_extra,
            },
        ));
    }

    fn lower_expr(
        &mut self,
        expr: &SharedExpr,
        state: &mut ConcurrencyPathState,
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
                match operator.as_str() {
                    "!" => VcExpr::not(coerce_to_bool(sub)),
                    "+" => sub,
                    "-" => VcExpr::Neg {
                        expr: Box::new(sub),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    },
                    _ => VcExpr::UninterpretedCall {
                        name: format!("unary_{operator}"),
                        args: vec![sub],
                        ty: VcType::from_shared(ty),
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
                            // Constant fold bitwise OR/AND/XOR directly for flags like `O_RDONLY | O_NONBLOCK`.
                            if let (Some(lv), Some(rv)) = (l.as_int_lit(), r.as_int_lit()) {
                                match op {
                                    ArithOp::BitOr => return VcExpr::int_lit(lv | rv),
                                    ArithOp::BitAnd => return VcExpr::int_lit(lv & rv),
                                    ArithOp::BitXor => return VcExpr::int_lit(lv ^ rv),
                                    _ => {}
                                }
                            }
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
            SharedExpr::Call {
                target_id,
                args,
                ty,
                ..
            } => {
                let lowered_args = args
                    .iter()
                    .map(|a| self.lower_expr(a, state, is_contract, in_old))
                    .collect();
                VcExpr::UninterpretedCall {
                    name: target_id.clone(),
                    args: lowered_args,
                    ty: VcType::from_shared(ty),
                }
            }
            _ => self.fresh_var("opaque_expr", VcType::from_shared(expr.ty())),
        }
    }

    fn run(&mut self, initial_extra_premises: &[VcExpr]) {
        let mut init_state = ConcurrencyPathState::new();
        for param in &self.cfg.params {
            let vc_ty = VcType::from_shared(&param.ty);
            let v = self.declare_var(param.name.clone(), vc_ty);
            self.entry_ssa.insert(param.name.clone(), v.clone());
            init_state.ssa_env.insert(param.name.clone(), v.clone());
            init_state.latest_var.insert(param.name.clone(), v);
        }
        // Lower function `requires` clauses into entry premises.
        for req in &self.cfg.contract.requires {
            let p = coerce_to_bool(self.lower_expr(req, &mut init_state, true, false));
            init_state.premises.push(p);
        }
        for ep in initial_extra_premises {
            init_state.premises.push(ep.clone());
        }

        self.explore_block(self.cfg.entry_block, None, init_state);
    }

    fn explore_block(
        &mut self,
        bb_id: BlockId,
        pred_id: Option<BlockId>,
        mut state: ConcurrencyPathState,
    ) {
        self.paths_explored += 1;
        if self.paths_explored > self.options.max_paths {
            self.unsupported.push(UnsupportedVcDiagnostic {
                block: bb_id,
                construct: "concurrency_path_budget".to_string(),
                reason: format!(
                    "concurrency CFG exploration exceeded path budget ({})",
                    self.options.max_paths
                ),
                span: None,
            });
            return;
        }

        let visits = state.visit_counts.entry(bb_id).or_insert(0);
        *visits += 1;
        if *visits > self.options.max_block_visits {
            return;
        }

        let Some(&bb) = self.block_map.get(&bb_id) else {
            return;
        };
        state.cfg_path.push(bb_id);

        // Apply SSA phi nodes for incoming edge.
        if let Some(pred) = pred_id {
            let mut phi_updates = Vec::new();
            for phi in &bb.phis {
                if let Some(inc) = phi.incoming.iter().find(|i| i.predecessor == pred) {
                    let val = self.lower_expr(&inc.value, &mut state, false, false);
                    phi_updates.push((phi.target.ssa_name(), phi.target.name.clone(), val));
                }
            }
            for (ssa_name, src_name, val) in phi_updates {
                state.ssa_env.insert(ssa_name, val.clone());
                state.latest_var.insert(src_name, val);
            }
        }

        // Execute statements in order.
        for stmt in &bb.statements {
            match stmt {
                CfgStmt::UnsupportedIrConstruct {
                    construct,
                    reason,
                    span,
                } => {
                    self.unsupported.push(UnsupportedVcDiagnostic {
                        block: bb_id,
                        construct: construct.clone(),
                        reason: reason.clone(),
                        span: span.clone(),
                    });
                    return;
                }
                CfgStmt::Assign { target, value, .. } => {
                    let val = self.lower_expr(value, &mut state, false, false);
                    let ssa_name = target.ssa_name();
                    // Propagate descriptor O_NONBLOCK tracking across assignments.
                    if let Some(src_var) = extract_var_name(value) {
                        if let Some(nb) = state.fd_nonblock.get(&src_var).cloned() {
                            state.fd_nonblock.insert(ssa_name.clone(), nb.clone());
                            state.fd_nonblock.insert(target.name.clone(), nb);
                        }
                        if let Some(fl) = state.fd_opened_flags.get(&src_var).cloned() {
                            state.fd_opened_flags.insert(ssa_name.clone(), fl.clone());
                            state.fd_opened_flags.insert(target.name.clone(), fl);
                        }
                    }
                    if is_barrier_state_var(&target.name)
                        && matches!(val.simplify(), VcExpr::BoolLit(true))
                    {
                        state.teardown_barrier_done = true;
                    }
                    state.ssa_env.insert(ssa_name, val.clone());
                    state.latest_var.insert(target.name.clone(), val);
                }
                CfgStmt::FieldLoad {
                    target,
                    base,
                    field,
                    ..
                } => {
                    let canon = canonical_base_name(base);
                    let val =
                        self.read_field(&mut state, &canon, field, VcType::from_shared(&target.ty));
                    state.ssa_env.insert(target.ssa_name(), val.clone());
                    state.latest_var.insert(target.name.clone(), val);
                }
                CfgStmt::FieldStore {
                    base,
                    field,
                    value,
                    span,
                } => {
                    let canon = canonical_base_name(base);
                    let val = self.lower_expr(value, &mut state, false, false);
                    if self.emit_safety_vcs {
                        if self.options.check_data_race {
                            self.check_non_atomic_write(&state, &canon, field, span.clone());
                        }
                        if self.options.check_teardown_barrier && is_reclamation_field_name(field)
                        {
                            state.reclamation_sites_seen += 1;
                            self.emit_teardown_barrier_vc(
                                &state,
                                &format!("{canon}.{field} = {val}"),
                                span.clone(),
                            );
                        }
                    }
                    // Track explicit publication & barrier field stores after checking the write.
                    let field_low = field.to_ascii_lowercase();
                    if matches!(
                        field_low.as_str(),
                        "published" | "is_published" | "frozen" | "sealed"
                    ) && is_truthy_expr(&val)
                    {
                        state.published_flags.insert(canon.clone(), true);
                    }
                    if is_barrier_state_var(field) && is_truthy_expr(&val) {
                        state.teardown_barrier_done = true;
                    }
                    state.fields.insert((canon, field.clone()), val);
                }
                CfgStmt::IndexLoad {
                    target,
                    base,
                    index,
                    ..
                } => {
                    let _ = self.lower_expr(base, &mut state, false, false);
                    let _ = self.lower_expr(index, &mut state, false, false);
                    let val = self.fresh_var(&target.name, VcType::from_shared(&target.ty));
                    state.ssa_env.insert(target.ssa_name(), val.clone());
                    state.latest_var.insert(target.name.clone(), val);
                }
                CfgStmt::IndexStore {
                    base,
                    index,
                    value,
                    span,
                } => {
                    let canon = canonical_base_name(base);
                    let _idx = self.lower_expr(index, &mut state, false, false);
                    let _val = self.lower_expr(value, &mut state, false, false);
                    if self.emit_safety_vcs {
                        if self.options.check_data_race {
                            self.check_non_atomic_write(&state, &canon, "[index]", span.clone());
                        }
                        let field_part = canon.rsplit('.').next().unwrap_or(&canon);
                        if self.options.check_teardown_barrier
                            && is_reclamation_field_name(field_part)
                        {
                            state.reclamation_sites_seen += 1;
                            self.emit_teardown_barrier_vc(
                                &state,
                                &format!("{canon}[index] write (slot/ID reclamation)"),
                                span.clone(),
                            );
                        }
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
                    let canon = canonical_base_name(dst);
                    let _ = self.lower_expr(dst_offset, &mut state, false, false);
                    let _ = self.lower_expr(src, &mut state, false, false);
                    let _ = self.lower_expr(src_offset, &mut state, false, false);
                    let _ = self.lower_expr(len, &mut state, false, false);
                    if self.emit_safety_vcs && self.options.check_data_race {
                        self.check_non_atomic_write(&state, &canon, "[slice_copy]", span.clone());
                    }
                }
                CfgStmt::Assert { condition, .. } | CfgStmt::Assume { condition, .. } => {
                    let c = coerce_to_bool(self.lower_expr(condition, &mut state, true, false));
                    state.premises.push(c);
                }
                CfgStmt::Call {
                    callee_symbol,
                    callee_id,
                    args,
                    result_binding,
                    callee_ensures,
                    span,
                    ..
                } => {
                    let lowered_args: Vec<VcExpr> = args
                        .iter()
                        .map(|a| self.lower_expr(a, &mut state, false, false))
                        .collect();

                    self.handle_call_stmt(
                        &mut state,
                        callee_symbol,
                        callee_id.as_deref(),
                        args,
                        &lowered_args,
                        result_binding.as_ref(),
                        callee_ensures,
                        span.clone(),
                    );
                }
            }
        }

        // Follow terminator.
        match &bb.terminator {
            CfgTerminator::Return { value, span } => {
                if self.emit_safety_vcs {
                    self.emit_return_safety_vcs(&state, value.as_deref(), span.clone());
                }
                self.terminal_states.push(state);
            }
            CfgTerminator::Unwind { .. } | CfgTerminator::Throw { unwind: None, .. } => {
                self.terminal_states.push(state);
            }
            CfgTerminator::Throw {
                unwind: Some(edge), ..
            } => {
                self.explore_block(edge.target, Some(bb_id), state);
            }
            CfgTerminator::Goto { target, .. } => {
                self.explore_block(*target, Some(bb_id), state);
            }
            CfgTerminator::Branch {
                condition,
                then_block,
                else_block,
                ..
            } => {
                let cond = coerce_to_bool(self.lower_expr(condition, &mut state, false, false));
                let mut then_state = state.clone();
                then_state.premises.push(cond.clone());
                self.explore_block(*then_block, Some(bb_id), then_state);

                let mut else_state = state;
                else_state.premises.push(VcExpr::not(cond).simplify());
                self.explore_block(*else_block, Some(bb_id), else_state);
            }
            CfgTerminator::Switch {
                scrutinee,
                cases,
                default_block,
                ..
            } => {
                let scrut = self.lower_expr(scrutinee, &mut state, false, false);
                let mut default_guards = Vec::new();
                for c in cases {
                    let eq = VcExpr::cmp(CmpOp::Eq, scrut.clone(), VcExpr::int_lit(c.value));
                    default_guards.push(VcExpr::cmp(
                        CmpOp::Ne,
                        scrut.clone(),
                        VcExpr::int_lit(c.value),
                    ));
                    let mut case_state = state.clone();
                    case_state.premises.push(eq);
                    self.explore_block(c.target, Some(bb_id), case_state);
                }
                let mut def_state = state;
                def_state.premises.extend(default_guards);
                self.explore_block(*default_block, Some(bb_id), def_state);
            }
            CfgTerminator::Unreachable { .. } => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn handle_call_stmt(
        &mut self,
        state: &mut ConcurrencyPathState,
        callee_symbol: &str,
        callee_id: Option<&str>,
        raw_args: &[SharedExpr],
        lowered_args: &[VcExpr],
        result_binding: Option<&contracts_ir::SsaVar>,
        callee_ensures: &[SharedExpr],
        span: Option<SourceSpan>,
    ) {
        // 1. Atomic operations and cross-shard message passing (`submit_to`, `invoke_on`).
        if is_atomic_call(callee_symbol, callee_id) || is_cross_shard_dispatch_call(callee_symbol) {
            state.sync_writes_seen += 1;
        }

        // 2. Teardown barriers (`invoke_on_all`, `barrier_wait`, `join_all`, ...).
        if is_teardown_barrier_call(callee_symbol) {
            state.teardown_barrier_done = true;
        }

        // 3. Publication boundaries (`publish`, `freeze`, `seal`).
        if is_publish_call(callee_symbol) {
            if let Some(first_arg) = raw_args.first() {
                state
                    .published_flags
                    .insert(canonical_base_name(first_arg), true);
            }
            state.published_flags.insert("self".to_string(), true);
        }

        // 4. Liveness transition markers (wake waiters, release throttles, sticky EOF).
        if is_wake_waiter_call(callee_symbol) {
            state.waiters_woken_by_call = true;
        }
        if is_release_throttle_call(callee_symbol) {
            state.throttles_released_by_call = true;
        }
        if is_set_eof_call(callee_symbol) {
            state.eof_marked_by_call = true;
        }

        // 5. Non-blocking reactor domain checks (blocking syscalls, blocking sync, O_NONBLOCK).
        if self.emit_safety_vcs && self.is_non_blocking_reactor() {
            if is_open_syscall(callee_symbol) {
                // `open(path, flags, ...)` or `openat(dirfd, path, flags, ...)`
                let seg = last_symbol_segment(callee_symbol);
                let flag_idx = if seg.starts_with("openat") { 2 } else { 1 };
                let flags_expr = lowered_args
                    .get(flag_idx)
                    .cloned()
                    .unwrap_or_else(|| VcExpr::int_lit(0));
                let has_nonblock = eval_has_nonblock_flag(&flags_expr);
                if let Some(rb) = result_binding {
                    state
                        .fd_nonblock
                        .insert(rb.ssa_name(), has_nonblock.clone());
                    state
                        .fd_nonblock
                        .insert(rb.name.clone(), has_nonblock.clone());
                    state
                        .fd_opened_flags
                        .insert(rb.ssa_name(), flags_expr.clone());
                    state.fd_opened_flags.insert(rb.name.clone(), flags_expr);
                } else {
                    // `open(...)` whose fd isn't bound: check O_NONBLOCK immediately.
                    self.emit_nonblock_fd_vc(
                        state,
                        callee_symbol,
                        &flags_expr,
                        &has_nonblock,
                        span.clone(),
                    );
                }
            } else if is_fcntl_syscall(callee_symbol) {
                // `fcntl(fd, cmd, arg)`
                let cmd_expr = lowered_args.get(1);
                let arg_expr = lowered_args.get(2);
                if let Some(cmd_val) = cmd_expr.and_then(VcExpr::as_int_lit) {
                    if cmd_val == POSIX_F_SETLKW || cmd_val == POSIX_F_OFD_SETLKW {
                        state.blocking_calls_seen += 1;
                        self.emit_blocking_call_vc(
                            state,
                            &format!("{callee_symbol}(F_SETLKW)"),
                            "blocking POSIX file-lock wait (`fcntl(F_SETLKW)`)",
                            span.clone(),
                        );
                    } else if cmd_val == POSIX_F_SETFL {
                        if let (Some(fd_raw), Some(arg)) = (raw_args.first(), arg_expr) {
                            if let Some(fd_name) = extract_var_name(fd_raw) {
                                let nb = eval_has_nonblock_flag(arg);
                                state.fd_nonblock.insert(fd_name, nb);
                            }
                        }
                    }
                }
            } else if is_reactor_fd_io_call(callee_symbol) {
                // If operating on an fd opened in this function, verify `O_NONBLOCK`!
                let fd_tracked = raw_args
                    .first()
                    .and_then(extract_var_name)
                    .and_then(|name| {
                        state
                            .fd_nonblock
                            .get(&name)
                            .cloned()
                            .map(|nb| (name, nb))
                    });
                if let Some((fd_name, nb_expr)) = fd_tracked {
                    let flags_expr = state
                        .fd_opened_flags
                        .get(&fd_name)
                        .cloned()
                        .unwrap_or_else(|| VcExpr::int_lit(0));
                    if !matches!(nb_expr.simplify(), VcExpr::BoolLit(true)) {
                        state.blocking_calls_seen += 1;
                    }
                    self.emit_nonblock_fd_vc(
                        state,
                        callee_symbol,
                        &flags_expr,
                        &nb_expr,
                        span.clone(),
                    );
                } else if let Some(reason) = classify_blocking_reactor_callee(callee_symbol) {
                    state.blocking_calls_seen += 1;
                    self.emit_blocking_call_vc(state, callee_symbol, reason, span.clone());
                }
            } else if let Some(reason) = classify_blocking_reactor_callee(callee_symbol) {
                state.blocking_calls_seen += 1;
                self.emit_blocking_call_vc(state, callee_symbol, reason, span.clone());
            }
        }

        // 6. Teardown-barrier reclamation calls (`release_id`, `free_slot`, `recycle_handle`, ...).
        if self.emit_safety_vcs
            && self.options.check_teardown_barrier
            && is_shared_id_reclamation_call(callee_symbol)
        {
            state.reclamation_sites_seen += 1;
            self.emit_teardown_barrier_vc(state, callee_symbol, span.clone());
        }

        // 7. Lock acquire / release tracking (after non-blocking check so `std::mutex::lock`
        //    in a reactor function is still rejected by `NonBlockingDomain`!).
        if is_lock_acquire_call(callee_symbol) {
            state.lock_depth += 1;
        } else if is_lock_release_call(callee_symbol) {
            state.lock_depth = state.lock_depth.saturating_sub(1);
        }

        // Bind call result SSA variable if present.
        if let Some(rb) = result_binding {
            let res_var = self.fresh_var(&rb.name, VcType::from_shared(&rb.ty));
            state.ssa_env.insert(rb.ssa_name(), res_var.clone());
            state.latest_var.insert(rb.name.clone(), res_var);
        }

        // Assume modular callee postconditions.
        for ens in callee_ensures {
            let p = coerce_to_bool(self.lower_expr(ens, state, true, false));
            state.premises.push(p);
        }
    }

    /// Emit `CrossShardDataRace` VC for a non-atomic `FieldStore` / `IndexStore` / `SliceCopy`.
    fn check_non_atomic_write(
        &mut self,
        state: &ConcurrencyPathState,
        canon_base: &str,
        field: &str,
        span: Option<SourceSpan>,
    ) {
        let Some(domain) = self.effective_object_domain(canon_base) else {
            return;
        };
        match domain {
            ExecutionDomain::CrossShardAtomic => {
                let writer_shard =
                    self.declare_var("writer_shard".to_string(), VcType::machine_int(32, false));
                let reader_shard =
                    self.declare_var("reader_shard".to_string(), VcType::machine_int(32, false));
                let lock_held = self.declare_var("lock_held".to_string(), VcType::Bool);
                let is_atomic_write = self.declare_var("is_atomic_write".to_string(), VcType::Bool);

                let extra = vec![
                    VcExpr::cmp(CmpOp::Le, writer_shard.clone(), VcExpr::int_lit(63)),
                    VcExpr::cmp(CmpOp::Le, reader_shard.clone(), VcExpr::int_lit(63)),
                    VcExpr::cmp(
                        CmpOp::Eq,
                        lock_held.clone(),
                        VcExpr::BoolLit(state.lock_depth > 0),
                    ),
                    VcExpr::cmp(CmpOp::Eq, is_atomic_write.clone(), VcExpr::BoolLit(false)),
                ];
                let goal = VcExpr::cmp(
                    CmpOp::Eq,
                    VcExpr::Ite {
                        cond: Box::new(lock_held),
                        then_e: Box::new(writer_shard.clone()),
                        else_e: Box::new(reader_shard),
                        ty: VcType::machine_int(32, false),
                    },
                    writer_shard,
                );
                let mut obs = BTreeMap::new();
                obs.insert(
                    "write_target".to_string(),
                    VcExpr::int_lit(if state.lock_depth > 0 { 1 } else { 0 }),
                );
                self.emit_vc(
                    ConcurrencyVcKind::CrossShardDataRace,
                    "vc8_data_race",
                    format!(
                        "non-atomic write to `cross_shard_atomic` target `{canon_base}.{field}` requires synchronization"
                    ),
                    format!(
                        "cross_shard_atomic({canon_base}.{field}): writer_shard == reader_shard || lock_held || is_atomic_write"
                    ),
                    span,
                    state,
                    &extra,
                    goal,
                    obs,
                );
            }
            ExecutionDomain::ImmutableAfterPublish => {
                let published_var = self.declare_var("published".to_string(), VcType::Bool);
                let is_atomic_write = self.declare_var("is_atomic_write".to_string(), VcType::Bool);

                let mut extra = vec![VcExpr::cmp(
                    CmpOp::Eq,
                    is_atomic_write.clone(),
                    VcExpr::BoolLit(false),
                )];

                // Determine publication status along this CFG path.
                let explicit_published = state
                    .published_flags
                    .get(canon_base)
                    .or_else(|| state.published_flags.get("self"))
                    .copied();
                if let Some(true) = explicit_published {
                    extra.push(VcExpr::cmp(
                        CmpOp::Eq,
                        published_var.clone(),
                        VcExpr::BoolLit(true),
                    ));
                } else if let Some(field_pub) = lookup_named_field(
                    state,
                    canon_base,
                    &["published", "is_published", "frozen", "sealed"],
                ) {
                    extra.push(VcExpr::cmp(
                        CmpOp::Eq,
                        published_var.clone(),
                        coerce_to_bool(field_pub),
                    ));
                } else if self.is_constructor() {
                    extra.push(VcExpr::cmp(
                        CmpOp::Eq,
                        published_var.clone(),
                        VcExpr::BoolLit(false),
                    ));
                }
                // Otherwise `published_var` remains unconstrained in `{false, true}` so an
                // unguarded post-publish mutation is soundly refuted with `published = true`!

                let goal = VcExpr::not(published_var);
                self.emit_vc(
                    ConcurrencyVcKind::CrossShardDataRace,
                    "vc8_immutable_after_publish",
                    format!(
                        "write to `immutable_after_publish` target `{canon_base}.{field}` must occur before publication"
                    ),
                    format!(
                        "immutable_after_publish({canon_base}.{field}): !published || is_atomic_write"
                    ),
                    span,
                    state,
                    &extra,
                    goal,
                    BTreeMap::new(),
                );
            }
            ExecutionDomain::ShardLocal => {
                // If the function is NOT confined to the same shard OR accesses an explicit
                // `owner_shard` / `target_shard`, prove `current_shard == owner_shard`!
                let cur_shard = lookup_named_var_or_field(
                    state,
                    canon_base,
                    &["current_shard", "this_shard", "caller_shard"],
                );
                let owner_shard = lookup_named_var_or_field(
                    state,
                    canon_base,
                    &["owner_shard", "target_shard", "home_shard", "shard_id"],
                );

                let (cur_e, owner_e, extra) = match (cur_shard, owner_shard) {
                    (Some(c), Some(o)) => (c, o, Vec::new()),
                    (None, Some(o)) => {
                        let cs = self.declare_var(
                            "current_shard".to_string(),
                            VcType::machine_int(32, false),
                        );
                        (
                            cs.clone(),
                            o,
                            vec![VcExpr::cmp(CmpOp::Le, cs, VcExpr::int_lit(63))],
                        )
                    }
                    (Some(c), None) => {
                        let os = self.declare_var(
                            "owner_shard".to_string(),
                            VcType::machine_int(32, false),
                        );
                        (
                            c,
                            os.clone(),
                            vec![VcExpr::cmp(CmpOp::Le, os, VcExpr::int_lit(63))],
                        )
                    }
                    (None, None) => {
                        // Function itself is shard_local with no foreign shard reference:
                        // owning shard matches caller shard unless a foreign shard was passed.
                        let cs = self.declare_var(
                            "current_shard".to_string(),
                            VcType::machine_int(32, false),
                        );
                        let os = self.declare_var(
                            "owner_shard".to_string(),
                            VcType::machine_int(32, false),
                        );
                        let mut ex = vec![
                            VcExpr::cmp(CmpOp::Le, cs.clone(), VcExpr::int_lit(63)),
                            VcExpr::cmp(CmpOp::Le, os.clone(), VcExpr::int_lit(63)),
                        ];
                        if self.cfg.has_execution_domain(ExecutionDomain::ShardLocal)
                            && !self.cfg.metadata.object_domains.contains_key(canon_base)
                        {
                            ex.push(VcExpr::cmp(CmpOp::Eq, cs.clone(), os.clone()));
                        }
                        (cs, os, ex)
                    }
                };
                let goal = VcExpr::cmp(CmpOp::Eq, cur_e, owner_e);
                self.emit_vc(
                    ConcurrencyVcKind::CrossShardDataRace,
                    "vc8_shard_affinity",
                    format!(
                        "direct mutation of `shard_local` target `{canon_base}.{field}` requires `current_shard == owner_shard`"
                    ),
                    format!("shard_local({canon_base}.{field}): current_shard == owner_shard"),
                    span,
                    state,
                    &extra,
                    goal,
                    BTreeMap::new(),
                );
            }
            ExecutionDomain::NonBlockingReactor => {}
        }
    }

    /// Emit `TeardownBarrier` VC requiring a dominating cross-shard barrier before
    /// shared ID / slot / handle reclamation.
    fn emit_teardown_barrier_vc(
        &mut self,
        state: &ConcurrencyPathState,
        reclaim_site: &str,
        span: Option<SourceSpan>,
    ) {
        let barrier_done_var =
            self.declare_var("teardown_barrier_done".to_string(), VcType::Bool);
        let active_remote = self.declare_var(
            "active_remote_shards".to_string(),
            VcType::machine_int(32, false),
        );

        let mut extra = vec![VcExpr::cmp(
            CmpOp::Le,
            active_remote.clone(),
            VcExpr::int_lit(63),
        )];

        if state.teardown_barrier_done {
            extra.push(VcExpr::cmp(
                CmpOp::Eq,
                barrier_done_var.clone(),
                VcExpr::BoolLit(true),
            ));
            extra.push(VcExpr::cmp(
                CmpOp::Eq,
                active_remote.clone(),
                VcExpr::int_lit(0),
            ));
        } else if let Some(sym_barrier) = lookup_named_var_or_field(
            state,
            "self",
            &[
                "all_shards_destroyed",
                "barrier_complete",
                "barrier_completed",
                "teardown_complete",
                "teardown_barrier_done",
                "shards_quiesced",
            ],
        ) {
            let b = coerce_to_bool(sym_barrier);
            extra.push(VcExpr::cmp(CmpOp::Eq, barrier_done_var.clone(), b.clone()));
            // If `all_shards_destroyed == true`, remote shards have drained (`active_remote == 0`).
            extra.push(VcExpr::implies(
                b,
                VcExpr::cmp(CmpOp::Eq, active_remote.clone(), VcExpr::int_lit(0)),
            ));
        } else if let Some(rem) = lookup_named_var_or_field(
            state,
            "self",
            &["active_remote_shards", "pending_shards", "remaining_shards"],
        ) {
            extra.push(VcExpr::cmp(CmpOp::Eq, active_remote.clone(), rem.clone()));
            extra.push(VcExpr::cmp(
                CmpOp::Eq,
                barrier_done_var.clone(),
                VcExpr::cmp(CmpOp::Eq, rem, VcExpr::int_lit(0)),
            ));
        } else {
            // No barrier call executed on this path and no symbolic barrier witness in scope:
            // barrier has NOT completed (`teardown_barrier_done == false`) and remote shards
            // may still hold references (`active_remote_shards` free in `0..=63`).
            extra.push(VcExpr::cmp(
                CmpOp::Eq,
                barrier_done_var.clone(),
                VcExpr::BoolLit(false),
            ));
        }

        let goal = VcExpr::and(vec![
            barrier_done_var,
            VcExpr::cmp(CmpOp::Eq, active_remote, VcExpr::int_lit(0)),
        ]);

        self.emit_vc(
            ConcurrencyVcKind::TeardownBarrier,
            "vc8_teardown_barrier",
            format!(
                "shared ID/slot reclamation `{reclaim_site}` requires dominating cross-shard teardown barrier"
            ),
            format!(
                "teardown_barrier({reclaim_site}): teardown_barrier_done && active_remote_shards == 0"
            ),
            span,
            state,
            &extra,
            goal,
            BTreeMap::new(),
        );
    }

    fn emit_blocking_call_vc(
        &mut self,
        state: &ConcurrencyPathState,
        callee: &str,
        reason: &str,
        span: Option<SourceSpan>,
    ) {
        let in_reactor = self.declare_var("non_blocking_reactor".to_string(), VcType::Bool);
        let blocking_invoked = self.declare_var("blocking_call_invoked".to_string(), VcType::Bool);
        let extra = vec![
            VcExpr::cmp(CmpOp::Eq, in_reactor.clone(), VcExpr::BoolLit(true)),
            VcExpr::cmp(CmpOp::Eq, blocking_invoked.clone(), VcExpr::BoolLit(true)),
        ];
        let goal = VcExpr::not(blocking_invoked);
        self.emit_vc(
            ConcurrencyVcKind::NonBlockingDomain,
            "vc8_non_blocking_call",
            format!(
                "reachable {reason} `{callee}` is forbidden inside `non_blocking_reactor` domain"
            ),
            format!("non_blocking_reactor({callee}): !blocking_call_invoked"),
            span,
            state,
            &extra,
            goal,
            BTreeMap::new(),
        );
    }

    fn emit_nonblock_fd_vc(
        &mut self,
        state: &ConcurrencyPathState,
        callee: &str,
        flags_expr: &VcExpr,
        has_nonblock_expr: &VcExpr,
        span: Option<SourceSpan>,
    ) {
        let fd_nonblock = self.declare_var("fd_has_o_nonblock".to_string(), VcType::Bool);
        let open_flags =
            self.declare_var("open_flags".to_string(), VcType::machine_int(32, true));
        let extra = vec![
            VcExpr::cmp(CmpOp::Eq, open_flags, flags_expr.clone()),
            VcExpr::cmp(CmpOp::Eq, fd_nonblock.clone(), has_nonblock_expr.clone()),
        ];
        let goal = fd_nonblock;
        self.emit_vc(
            ConcurrencyVcKind::NonBlockingDomain,
            "vc8_non_blocking_fd",
            format!(
                "reactor I/O `{callee}` requires file descriptor opened with `O_NONBLOCK` (0x800)"
            ),
            format!("non_blocking_reactor({callee}): fd_has_o_nonblock"),
            span,
            state,
            &extra,
            goal,
            BTreeMap::new(),
        );
    }

    fn emit_return_safety_vcs(
        &mut self,
        state: &ConcurrencyPathState,
        ret_val: Option<&SharedExpr>,
        span: Option<SourceSpan>,
    ) {
        // 1. If a `non_blocking_reactor` function opened a descriptor without `O_NONBLOCK`
        //    and returns it (or never upgraded it via `fcntl(F_SETFL, O_NONBLOCK)`), check it!
        if self.is_non_blocking_reactor() {
            if let Some(rv) = ret_val.and_then(extract_var_name) {
                if let Some(nb) = state.fd_nonblock.get(&rv).cloned() {
                    let flags = state
                        .fd_opened_flags
                        .get(&rv)
                        .cloned()
                        .unwrap_or_else(|| VcExpr::int_lit(0));
                    self.emit_nonblock_fd_vc(state, "return_fd", &flags, &nb, span.clone());
                }
            }
            if state.blocking_calls_seen == 0
                && !self
                    .vcs
                    .iter()
                    .any(|(k, _)| *k == ConcurrencyVcKind::NonBlockingDomain)
            {
                let blocking_count = self.declare_var(
                    "blocking_calls_on_path".to_string(),
                    VcType::machine_int(32, false),
                );
                let extra = vec![VcExpr::cmp(
                    CmpOp::Eq,
                    blocking_count.clone(),
                    VcExpr::int_lit(0),
                )];
                let goal = VcExpr::cmp(CmpOp::Eq, blocking_count, VcExpr::int_lit(0));
                self.emit_vc(
                    ConcurrencyVcKind::NonBlockingDomain,
                    "vc8_non_blocking_clean",
                    "non-blocking reactor path invokes zero blocking syscalls or locks".to_string(),
                    "non_blocking_reactor: blocking_calls_on_path == 0".to_string(),
                    span.clone(),
                    state,
                    &extra,
                    goal,
                    BTreeMap::new(),
                );
            }
        }

        // 2. If the function is governed by a data-race domain and performed synchronized
        //    atomic / cross-shard-dispatch writes (with zero unguarded non-atomic stores),
        //    emit a constructive discharge VC confirming every mutation was synchronized!
        let has_data_race_domain = self.options.check_data_race
            && (!self.cfg.metadata.object_domains.is_empty()
                || self.cfg.metadata.execution_domains.iter().any(|d| {
                    matches!(
                        d,
                        ExecutionDomain::CrossShardAtomic
                            | ExecutionDomain::ImmutableAfterPublish
                            | ExecutionDomain::ShardLocal
                    )
                }));
        if has_data_race_domain
            && !self
                .vcs
                .iter()
                .any(|(k, _)| *k == ConcurrencyVcKind::CrossShardDataRace)
        {
            let unsync_writes = self.declare_var(
                "unsynchronized_writes".to_string(),
                VcType::machine_int(32, false),
            );
            let sync_ops = self.declare_var(
                "synchronized_cross_shard_ops".to_string(),
                VcType::machine_int(32, false),
            );
            let extra = vec![
                VcExpr::cmp(CmpOp::Eq, unsync_writes.clone(), VcExpr::int_lit(0)),
                VcExpr::cmp(
                    CmpOp::Eq,
                    sync_ops,
                    VcExpr::int_lit(state.sync_writes_seen as i128),
                ),
            ];
            let goal = VcExpr::cmp(CmpOp::Eq, unsync_writes, VcExpr::int_lit(0));
            self.emit_vc(
                ConcurrencyVcKind::CrossShardDataRace,
                "vc8_data_race_clean",
                "all mutations on cross-shard/domain-governed objects are atomic or message-passed"
                    .to_string(),
                "cross_shard_data_race_free: unsynchronized_writes == 0".to_string(),
                span,
                state,
                &extra,
                goal,
                BTreeMap::new(),
            );
        }
    }
}

// ============================================================================
// Public Safety VC-8 API (`generate`, `verify`, `verify_with_antt`)
// ============================================================================

/// Generate all VC-8 execution-domain safety VCs directly from a validated [`CfgFunction`].
pub fn generate_concurrency_safety_vcs(
    cfg: &CfgFunction,
    options: &ConcurrencyVcOptions,
) -> Result<ConcurrencyVcGeneration, VerifyError> {
    let cfg_fingerprint = cfg.compute_fingerprint()?;
    let mut walker = ConcurrencyWalker::new(cfg, options, true);
    walker.run(&[]);
    Ok(ConcurrencyVcGeneration {
        function_id: cfg.id.clone(),
        symbol: cfg.symbol.clone(),
        cfg_fingerprint,
        vcs: walker.vcs,
        unsupported: walker.unsupported,
    })
}

/// Generate and solve all VC-8 execution-domain safety VCs using VC-4's symbolic
/// decision procedure and verified concrete counterexample extractor.
///
/// Builds the constructive dual-kernel `AnTTProjectInput` when all VCs are proved.
pub fn verify_concurrency_safety(
    cfg: &CfgFunction,
    options: &ConcurrencyVcOptions,
) -> Result<ConcurrencySafetyReport, VerifyError> {
    let gen = generate_concurrency_safety_vcs(cfg, options)?;
    let source_file = cfg.source.begin.file.clone();

    if !gen.unsupported.is_empty() {
        let diag = gen
            .unsupported
            .iter()
            .map(|u| format!("{} in {}: {}", u.construct, u.block, u.reason))
            .collect::<Vec<_>>()
            .join("; ");
        return Ok(ConcurrencySafetyReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Unsupported,
            entries: Vec::new(),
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

    if gen.vcs.is_empty() {
        return Ok(ConcurrencySafetyReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Unproved,
            entries: Vec::new(),
            counterexamples: Vec::new(),
            unsupported_constructs: Vec::new(),
            unknown_reasons: vec![
                "function produced zero concurrency safety VCs (attach //@ domain or teardown reclamation)"
                    .to_string(),
            ],
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(
                "function produced zero concurrency safety VCs (attach //@ domain)".to_string(),
            ),
        });
    }

    let mut entries = Vec::with_capacity(gen.vcs.len());
    let mut vc_results = Vec::with_capacity(gen.vcs.len());
    let mut counterexamples = Vec::new();
    let mut unknown_reasons = Vec::new();

    for (ckind, vc) in gen.vcs {
        let outcome = solve_vc(&vc, &options.solver);
        match &outcome {
            VcOutcome::Refuted(cex) => counterexamples.push(cex.clone()),
            VcOutcome::Unknown { reason } => {
                unknown_reasons.push(format!("{} ({}): {reason}", vc.id, ckind.as_str()));
            }
            VcOutcome::Unsupported { reason, .. } => unknown_reasons.push(reason.clone()),
            VcOutcome::Proved(_) => {}
        }
        let res = VcResult { vc, outcome };
        vc_results.push(res.clone());
        entries.push(ConcurrencyVcEntry {
            concurrency_kind: ckind,
            result: res,
        });
    }

    if !counterexamples.is_empty() {
        let diag = counterexamples
            .iter()
            .map(|c| c.explanation.as_str())
            .collect::<Vec<_>>()
            .join(" | ");
        return Ok(ConcurrencySafetyReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Violated,
            entries,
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

    let antt = build_vc_antt_project(&options.antt_project_name, cfg, &vc_results);
    if let Err(VerifyError::Unsupported { reason, .. }) = &antt {
        unknown_reasons.push(reason.clone());
    }
    if !unknown_reasons.is_empty() {
        let diag = unknown_reasons.join("; ");
        return Ok(ConcurrencySafetyReport {
            function_id: gen.function_id,
            symbol: gen.symbol,
            source_file,
            cfg_fingerprint: gen.cfg_fingerprint,
            overall_status: ProofStatus::Unproved,
            entries,
            counterexamples: Vec::new(),
            unsupported_constructs: Vec::new(),
            unknown_reasons,
            theorem_strength: None,
            antt_project: None,
            antt_theorem_tiers: BTreeMap::new(),
            antt_receipt: None,
            diagnostic: Some(format!("fail-closed unproved concurrency VC(s): {diag}")),
        });
    }

    let antt = antt?;
    Ok(ConcurrencySafetyReport {
        function_id: gen.function_id,
        symbol: gen.symbol,
        source_file,
        cfg_fingerprint: gen.cfg_fingerprint,
        overall_status: ProofStatus::Proved,
        entries,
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

/// End-to-end VC-8 execution-domain safety verification WITH real dual-kernel
/// AnTT discharge (`0/0` axioms/holes).
pub fn verify_concurrency_safety_with_antt(
    cfg: &CfgFunction,
    options: &ConcurrencyVcOptions,
    runner: &AnTTRunner,
) -> Result<ConcurrencySafetyReport, VerifyError> {
    let mut report = verify_concurrency_safety(cfg, options)?;
    if report.overall_status != ProofStatus::Proved {
        return Ok(report);
    }

    let Some(ref project) = report.antt_project else {
        report.overall_status = ProofStatus::ToolError;
        report.theorem_strength = None;
        report.diagnostic =
            Some("missing constructive AnTT project for proved concurrency VCs".to_string());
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

// ============================================================================
// Public Liveness VC-8 API (`Temporal.antt` + `progress.discharged_by_safety == false`)
// ============================================================================

/// Verify one VC-8 cancellation, throttle-release, or close-queue liveness obligation
/// directly from a real source-extracted [`CfgFunction`]:
/// 1. Symbolically explores all reachable CFG paths of `cfg` and discharges the
///    transition-step obligations via VC-4 (`solve_vc`) to determine whether EVERY
///    source path enters the live target progression or whether a concrete path drops
///    wakeup / throttle-release / EOF.
/// 2. Constructs the source-linked [`FiniteModel`] transition system reflecting the
///    actual CFG semantics.
/// 3. Runs `crate::temporal`'s fair Büchi lasso checker + `verify_protocol_fair_progress`
///    (requiring non-vacuous fairness premises with mandatory omission lassos).
/// 4. Strictly enforces `progress.discharged_by_safety == false` and max status
///    `ProofStatus::Conditional` (NEVER unconditional `Proved` for fair liveness!).
pub fn verify_concurrency_liveness(
    cfg: &CfgFunction,
    kind: ConcurrencyLivenessKind,
    options: &ConcurrencyVcOptions,
) -> Result<ConcurrencyLivenessReport, VerifyError> {
    let cfg_fingerprint = cfg.compute_fingerprint()?;
    let source_file = cfg.source.begin.file.clone();

    let mut walker = ConcurrencyWalker::new(cfg, options, false);
    walker.run(&[]);

    if !walker.unsupported.is_empty() {
        let diag = walker
            .unsupported
            .iter()
            .map(|u| format!("{} in {}: {}", u.construct, u.block, u.reason))
            .collect::<Vec<_>>()
            .join("; ");
        let progress = build_progress_record(ProofStatus::Unsupported, Vec::new())?;
        let mut model = FiniteModel::new(format!("{}:unsupported", cfg.symbol), StateId(0));
        model.mark_terminal(StateId(0));
        let fair_report = FairLeadsToReport {
            status: ProofStatus::Unsupported,
            progress: progress.clone(),
            active_premises: Vec::new(),
            omitted_premises: Vec::new(),
            trigger_count: 0,
            pending_count: 0,
            lasso: None,
            diagnostic: Some(diag.clone()),
        };
        return Ok(ConcurrencyLivenessReport {
            kind,
            function_id: cfg.id.clone(),
            symbol: cfg.symbol.clone(),
            source_file,
            cfg_fingerprint,
            status: ProofStatus::Unsupported,
            progress,
            model,
            fair_report,
            protocol_verification: None,
            lasso_witness: None,
            transition_vc_results: Vec::new(),
            counterexamples: Vec::new(),
            unsupported_constructs: walker.unsupported,
            antt_project: None,
            antt_receipt: None,
            diagnostic: Some(format!("fail-closed unsupported IR construct(s): {diag}")),
        });
    }

    // Build path-level transition-step VCs from the real terminal CFG states.
    let transition_vcs = build_liveness_transition_vcs(cfg, kind, &walker);
    let mut transition_vc_results = Vec::with_capacity(transition_vcs.len());
    let mut counterexamples = Vec::new();
    let mut any_unknown = false;
    let mut any_proved = false;

    for vc in transition_vcs {
        let outcome = solve_vc(&vc, &options.solver);
        match &outcome {
            VcOutcome::Proved(_) => any_proved = true,
            VcOutcome::Refuted(cex) => counterexamples.push(cex.clone()),
            VcOutcome::Unknown { .. } | VcOutcome::Unsupported { .. } => any_unknown = true,
        }
        transition_vc_results.push(VcResult { vc, outcome });
    }

    let all_paths_live = counterexamples.is_empty() && !any_unknown && any_proved;

    // Construct the source-linked FiniteModel + ProtocolProgressSpec from the CFG analysis.
    let spec = build_liveness_protocol_spec(cfg, &cfg_fingerprint, kind, all_paths_live);

    if all_paths_live {
        let verified = verify_protocol_fair_progress(&spec)?;
        // Enforce ironclad safety/progress separation!
        enforce_non_promotion_guard("fair-liveness", verified.status, &verified.progress)?;
        if verified.progress.discharged_by_safety {
            return Err(VerifyError::SafetyCannotDischargeProgress);
        }

        // The generic temporal composition lemmas do not prove any transition
        // predicate. Require a direct theorem for every CFG path as well.
        let mut antt_project = build_protocol_progress_antt_project(
            &options.antt_project_name,
            std::slice::from_ref(&verified),
        )?;
        let transitions = build_vc_antt_project(
            &format!("{}.Transitions", options.antt_project_name),
            cfg,
            &transition_vc_results,
        );
        let (status, progress, project, diagnostic) = match transitions {
            Ok(input) => {
                antt_project.add_file("src/Transitions.antt", input.project.files["src/Lib.antt"].clone());
                antt_project.files.get_mut("src/Lib.antt")
                    .ok_or_else(|| VerifyError::IntegrityViolation("missing temporal module".into()))?
                    .insert_str(0, "pub mod Transitions\n");
                for name in input.project.shown_theorems {
                    antt_project.show_theorem(name);
                }
                (verified.status, verified.progress.clone(), Some(antt_project), None)
            }
            Err(error @ VerifyError::Unsupported { .. }) => (
                ProofStatus::Unproved,
                build_progress_record(ProofStatus::Unproved, Vec::new())?,
                None,
                Some(error.to_string()),
            ),
            Err(error) => return Err(error),
        };

        Ok(ConcurrencyLivenessReport {
            kind,
            function_id: cfg.id.clone(),
            symbol: cfg.symbol.clone(),
            source_file,
            cfg_fingerprint,
            status,
            progress,
            model: spec.model,
            fair_report: verified.positive_report.clone(),
            protocol_verification: Some(verified),
            lasso_witness: None,
            transition_vc_results,
            counterexamples: Vec::new(),
            unsupported_constructs: Vec::new(),
            antt_project: project,
            antt_receipt: None,
            diagnostic,
        })
    } else {
        // Buggy (or unknown): run fair leads-to checker on the extracted model to obtain
        // an explicit fair Büchi lasso / deadlock witness!
        let fair_report = check_fair_leads_to(
            &spec.model,
            |s| spec.trigger_states.contains(&s),
            |s| spec.target_states.contains(&s),
            &[],
        )?;
        if fair_report.progress.discharged_by_safety {
            return Err(VerifyError::SafetyCannotDischargeProgress);
        }
        let status = if !counterexamples.is_empty() || fair_report.status == ProofStatus::Violated {
            ProofStatus::Violated
        } else {
            ProofStatus::Unproved
        };
        let lasso_witness = fair_report.lasso.clone();
        let diag = build_liveness_violation_diag(kind, &counterexamples, lasso_witness.as_ref());
        let progress = build_progress_record(status, fair_report.progress.premises.clone())?;
        Ok(ConcurrencyLivenessReport {
            kind,
            function_id: cfg.id.clone(),
            symbol: cfg.symbol.clone(),
            source_file,
            cfg_fingerprint,
            status,
            progress,
            model: spec.model,
            fair_report,
            protocol_verification: None,
            lasso_witness,
            transition_vc_results,
            counterexamples,
            unsupported_constructs: Vec::new(),
            antt_project: None,
            antt_receipt: None,
            diagnostic: Some(diag),
        })
    }
}

/// End-to-end VC-8 liveness verification WITH real dual-kernel `Temporal.antt` AnTT
/// discharge (`0/0` axioms/holes, strictly enforcing `progress.discharged_by_safety == false`
/// and `status == ProofStatus::Conditional` when verified!).
pub fn verify_concurrency_liveness_with_antt(
    cfg: &CfgFunction,
    kind: ConcurrencyLivenessKind,
    options: &ConcurrencyVcOptions,
    runner: &AnTTRunner,
) -> Result<ConcurrencyLivenessReport, VerifyError> {
    let mut report = verify_concurrency_liveness(cfg, kind, options)?;
    if report.progress.discharged_by_safety {
        return Err(VerifyError::SafetyCannotDischargeProgress);
    }
    if report.status != ProofStatus::Conditional {
        return Ok(report);
    }

    let Some(ref project) = report.antt_project else {
        report.status = ProofStatus::ToolError;
        report.progress = build_progress_record(ProofStatus::ToolError, Vec::new())?;
        report.diagnostic =
            Some("missing Temporal.antt project for verified concurrency liveness".to_string());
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
        report.status = ProofStatus::ToolError;
        report.progress = build_progress_record(ProofStatus::ToolError, Vec::new())?;
        report.diagnostic = Some(format!(
            "dual-kernel Temporal.antt discharge failed fail-closed check (verdict={:?}, axioms_none={}/{}, allow_axioms={}, allow_holes={})",
            receipt.verdict,
            receipt.dual_kernel.axioms_none_count,
            project.shown_theorems.len(),
            receipt.allow_axioms_used,
            receipt.allow_holes_used
        ));
        report.antt_receipt = Some(receipt);
        return Ok(report);
    }

    // Re-enforce ironclad non-promotion & safety/progress separation guard.
    enforce_non_promotion_guard("fair-liveness", report.status, &report.progress)?;
    report.antt_receipt = Some(receipt);
    Ok(report)
}

fn build_liveness_transition_vcs(
    cfg: &CfgFunction,
    kind: ConcurrencyLivenessKind,
    walker: &ConcurrencyWalker<'_>,
) -> Vec<VerificationCondition> {
    let mut out = Vec::new();
    let base_name = detect_primary_object_name(cfg);

    for (path_idx, st) in walker.terminal_states.iter().enumerate() {
        let mut extra_premises = Vec::new();
        let mut free_vars = walker.free_vars.clone();
        let mut obs = BTreeMap::new();

        let (vc_id, desc, clause_text, goal) = match kind {
            ConcurrencyLivenessKind::AbortWakesWaiters => {
                // Pre-state: channel/stream is backpressured (`pending == capacity > 0` if present)
                // with at least one blocked waiter (`has_blocked_waiter == true` / `blocked_waiters > 0`).
                if let Some(entry_has_waiter) = lookup_entry_field(
                    walker,
                    &base_name,
                    &["has_blocked_waiter", "waiter_blocked", "has_waiter", "waiting"],
                ) {
                    extra_premises.push(coerce_to_bool(entry_has_waiter));
                }
                if let Some(entry_waiters) = lookup_entry_field(
                    walker,
                    &base_name,
                    &["blocked_waiters", "waiter_count", "waiting_tasks"],
                ) {
                    extra_premises.push(VcExpr::cmp(CmpOp::Gt, entry_waiters, VcExpr::int_lit(0)));
                }
                if let Some(entry_woken) = lookup_entry_field(
                    walker,
                    &base_name,
                    &["waiter_woken", "woken", "waiters_woken", "waiters_failed"],
                ) {
                    extra_premises.push(VcExpr::not(coerce_to_bool(entry_woken)));
                }
                if let (Some(entry_pending), Some(entry_cap)) = (
                    lookup_entry_field(
                        walker,
                        &base_name,
                        &["pending_items", "queued_items", "len", "size", "buffered"],
                    ),
                    lookup_entry_field(walker, &base_name, &["capacity", "max_items", "limit"]),
                ) {
                    extra_premises.push(VcExpr::cmp(CmpOp::Gt, entry_cap.clone(), VcExpr::int_lit(0)));
                    extra_premises.push(VcExpr::cmp(CmpOp::Eq, entry_pending, entry_cap));
                }

                // Post-state wakeup condition: explicit wake call OR waiter_woken == true OR
                // blocked_waiters cleared to 0 / has_blocked_waiter cleared to false!
                let mut wake_disjuncts = Vec::new();
                if st.waiters_woken_by_call {
                    let woken_call = VcExpr::var("wake_waiters_called", VcType::Bool);
                    free_vars.insert("wake_waiters_called".to_string(), VcType::Bool);
                    extra_premises.push(VcExpr::cmp(
                        CmpOp::Eq,
                        woken_call.clone(),
                        VcExpr::BoolLit(true),
                    ));
                    wake_disjuncts.push(woken_call);
                }
                if let Some(post_woken) = lookup_named_field(
                    st,
                    &base_name,
                    &["waiter_woken", "woken", "waiters_woken", "waiters_failed"],
                ) {
                    obs.insert("waiter_woken".to_string(), post_woken.clone());
                    wake_disjuncts.push(coerce_to_bool(post_woken));
                }
                if let Some(post_has_waiter) = lookup_named_field(
                    st,
                    &base_name,
                    &["has_blocked_waiter", "waiter_blocked", "has_waiter", "waiting"],
                ) {
                    obs.insert("has_blocked_waiter".to_string(), post_has_waiter.clone());
                    wake_disjuncts.push(VcExpr::not(coerce_to_bool(post_has_waiter)));
                }
                if let Some(post_waiters) = lookup_named_field(
                    st,
                    &base_name,
                    &["blocked_waiters", "waiter_count", "waiting_tasks"],
                ) {
                    obs.insert("blocked_waiters".to_string(), post_waiters.clone());
                    wake_disjuncts.push(VcExpr::cmp(CmpOp::Eq, post_waiters, VcExpr::int_lit(0)));
                }

                let goal = if wake_disjuncts.is_empty() {
                    let woke = VcExpr::var("waiter_woken", VcType::Bool);
                    free_vars.insert("waiter_woken".to_string(), VcType::Bool);
                    extra_premises.push(VcExpr::cmp(
                        CmpOp::Eq,
                        woke.clone(),
                        VcExpr::BoolLit(false),
                    ));
                    woke
                } else {
                    VcExpr::or(wake_disjuncts)
                };

                (
                    format!("vc8_abort_wakes_waiters_{path_idx}"),
                    "abort/cancel path while backpressured must wake/fail every blocked waiter"
                        .to_string(),
                    "abort_wakes_waiters: backpressured && has_blocked_waiter ==> waiter_woken || blocked_waiters == 0"
                        .to_string(),
                    goal,
                )
            }
            ConcurrencyLivenessKind::DestroyReleasesThrottles => {
                // Pre-state: resource/class holds positive throttle permits (`held_permits > 0`),
                // and parent supergroup's throttled count includes them.
                let entry_permits = lookup_entry_field(
                    walker,
                    &base_name,
                    &[
                        "held_permits",
                        "permits",
                        "throttle_permits",
                        "held_tokens",
                        "active_throttles",
                        "gate_units",
                    ],
                );
                let entry_super = lookup_entry_field(
                    walker,
                    &base_name,
                    &[
                        "supergroup_throttled",
                        "parent_throttled",
                        "throttled_permits",
                        "throttled_count",
                    ],
                );
                let entry_super_bool = lookup_entry_field(
                    walker,
                    &base_name,
                    &["is_throttled", "supergroup_blocked", "throttled"],
                );

                if let Some(ref ep) = entry_permits {
                    extra_premises.push(VcExpr::cmp(CmpOp::Gt, ep.clone(), VcExpr::int_lit(0)));
                    extra_premises.push(VcExpr::cmp(CmpOp::Le, ep.clone(), VcExpr::int_lit(1024)));
                    if let Some(ref es) = entry_super {
                        extra_premises.push(VcExpr::cmp(CmpOp::Ge, es.clone(), ep.clone()));
                        extra_premises.push(VcExpr::cmp(CmpOp::Le, es.clone(), VcExpr::int_lit(4096)));
                    }
                } else if let Some(ref es) = entry_super {
                    extra_premises.push(VcExpr::cmp(CmpOp::Gt, es.clone(), VcExpr::int_lit(0)));
                    extra_premises.push(VcExpr::cmp(CmpOp::Le, es.clone(), VcExpr::int_lit(4096)));
                }
                if let Some(ref esb) = entry_super_bool {
                    extra_premises.push(coerce_to_bool(esb.clone()));
                }

                // Post-state: all held permits released (`held_permits == 0`) AND parent supergroup
                // unthrottled (reduced by `old(held_permits)` or cleared to `0`/`false`), OR explicit release call!
                let mut release_checks = Vec::new();
                if st.throttles_released_by_call {
                    let released = VcExpr::var("throttle_release_called", VcType::Bool);
                    free_vars.insert("throttle_release_called".to_string(), VcType::Bool);
                    extra_premises.push(VcExpr::cmp(
                        CmpOp::Eq,
                        released.clone(),
                        VcExpr::BoolLit(true),
                    ));
                    release_checks.push(released);
                }
                if let Some(post_permits) = lookup_named_field(
                    st,
                    &base_name,
                    &[
                        "held_permits",
                        "permits",
                        "throttle_permits",
                        "held_tokens",
                        "active_throttles",
                        "gate_units",
                    ],
                ) {
                    obs.insert("held_permits".to_string(), post_permits.clone());
                    let permits_zero =
                        VcExpr::cmp(CmpOp::Eq, post_permits, VcExpr::int_lit(0));
                    if let (Some(post_super), Some(ref ent_super), Some(ref ent_p)) = (
                        lookup_named_field(
                            st,
                            &base_name,
                            &[
                                "supergroup_throttled",
                                "parent_throttled",
                                "throttled_permits",
                                "throttled_count",
                            ],
                        ),
                        &entry_super,
                        &entry_permits,
                    ) {
                        obs.insert("supergroup_throttled".to_string(), post_super.clone());
                        let expected = VcExpr::sub_math(ent_super.clone(), ent_p.clone());
                        let super_unthrottled = VcExpr::or(vec![
                            VcExpr::cmp(CmpOp::Eq, post_super.clone(), expected),
                            VcExpr::cmp(CmpOp::Eq, post_super, VcExpr::int_lit(0)),
                        ]);
                        release_checks.push(VcExpr::and(vec![permits_zero, super_unthrottled]));
                    } else if let Some(post_bool) = lookup_named_field(
                        st,
                        &base_name,
                        &["is_throttled", "supergroup_blocked", "throttled"],
                    ) {
                        obs.insert("is_throttled".to_string(), post_bool.clone());
                        release_checks.push(VcExpr::and(vec![
                            permits_zero,
                            VcExpr::not(coerce_to_bool(post_bool)),
                        ]));
                    } else {
                        release_checks.push(permits_zero);
                    }
                } else if let Some(post_bool) = lookup_named_field(
                    st,
                    &base_name,
                    &["is_throttled", "supergroup_blocked", "throttled"],
                ) {
                    obs.insert("is_throttled".to_string(), post_bool.clone());
                    release_checks.push(VcExpr::not(coerce_to_bool(post_bool)));
                }

                let goal = if release_checks.is_empty() {
                    let released = VcExpr::var("throttles_released", VcType::Bool);
                    free_vars.insert("throttles_released".to_string(), VcType::Bool);
                    extra_premises.push(VcExpr::cmp(
                        CmpOp::Eq,
                        released.clone(),
                        VcExpr::BoolLit(false),
                    ));
                    released
                } else {
                    VcExpr::or(release_checks)
                };

                (
                    format!("vc8_destroy_releases_throttles_{path_idx}"),
                    "destroy path must release all held throttle permits/gates so parent supergroup is unthrottled"
                        .to_string(),
                    "destroy_releases_throttles: old(held_permits) > 0 ==> held_permits == 0 && parent_unthrottled"
                        .to_string(),
                    goal,
                )
            }
            ConcurrencyLivenessKind::ClosePreservesEof => {
                // Pre-state: valid bounded queue `0 <= len <= capacity && capacity > 0`
                // (specifically includes the full-queue case `len == capacity`!), EOF initially false.
                if let (Some(entry_len), Some(entry_cap)) = (
                    lookup_entry_field(
                        walker,
                        &base_name,
                        &["len", "size", "count", "queued", "items"],
                    ),
                    lookup_entry_field(
                        walker,
                        &base_name,
                        &["capacity", "cap", "max_len", "max_size", "limit"],
                    ),
                ) {
                    extra_premises.push(VcExpr::cmp(CmpOp::Gt, entry_cap.clone(), VcExpr::int_lit(0)));
                    extra_premises.push(VcExpr::cmp(CmpOp::Le, entry_cap.clone(), VcExpr::int_lit(1024)));
                    extra_premises.push(VcExpr::cmp(CmpOp::Ge, entry_len.clone(), VcExpr::int_lit(0)));
                    extra_premises.push(VcExpr::cmp(CmpOp::Le, entry_len, entry_cap));
                }
                let eof_field_names = [
                    "eof_flag",
                    "eof_enqueued",
                    "eof_marker",
                    "eof_pending",
                    "has_eof",
                    "eof",
                    "terminal_eof",
                    "error_flag",
                    "error_pending",
                    "eof_or_error",
                ];
                if let Some(entry_eof) = lookup_entry_field(walker, &base_name, &eof_field_names) {
                    extra_premises.push(VcExpr::not(coerce_to_bool(entry_eof)));
                }

                // Post-state: EOF/error marker MUST be preserved even when `len == capacity`!
                let mut eof_disjuncts = Vec::new();
                if st.eof_marked_by_call {
                    let called = VcExpr::var("eof_marker_set_by_call", VcType::Bool);
                    free_vars.insert("eof_marker_set_by_call".to_string(), VcType::Bool);
                    extra_premises.push(VcExpr::cmp(
                        CmpOp::Eq,
                        called.clone(),
                        VcExpr::BoolLit(true),
                    ));
                    eof_disjuncts.push(called);
                }
                if let Some(post_eof) = lookup_named_field(st, &base_name, &eof_field_names) {
                    obs.insert("eof_preserved".to_string(), post_eof.clone());
                    eof_disjuncts.push(coerce_to_bool(post_eof));
                }

                let goal = if eof_disjuncts.is_empty() {
                    let eof_var = VcExpr::var("eof_preserved", VcType::Bool);
                    free_vars.insert("eof_preserved".to_string(), VcType::Bool);
                    extra_premises.push(VcExpr::cmp(
                        CmpOp::Eq,
                        eof_var.clone(),
                        VcExpr::BoolLit(false),
                    ));
                    eof_var
                } else {
                    VcExpr::or(eof_disjuncts)
                };

                (
                    format!("vc8_close_preserves_eof_{path_idx}"),
                    "closing a bounded queue must preserve terminal EOF/error even when `len == capacity`"
                        .to_string(),
                    "close_preserves_eof: 0 <= len <= capacity && capacity > 0 ==> eof_preserved"
                        .to_string(),
                    goal,
                )
            }
        };

        let simplified_goal = goal.simplify();
        let mut premises = Vec::new();
        for p in &st.premises {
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

        let mut used_vars = BTreeMap::new();
        for p in &premises {
            p.collect_free_vars(&mut used_vars);
        }
        simplified_goal.collect_free_vars(&mut used_vars);
        for e in obs.values() {
            e.collect_free_vars(&mut used_vars);
        }

        let mut dom_premises = Vec::new();
        for name in used_vars.keys() {
            if let Some(dom) = walker.var_domain_premises.get(name) {
                for d in dom {
                    if !premises.contains(d) && !dom_premises.contains(d) {
                        dom_premises.push(d.clone());
                    }
                }
            }
        }
        dom_premises.extend(premises);

        let mut final_vars = BTreeMap::new();
        for (name, inferred) in used_vars {
            let ty = free_vars.get(&name).cloned().unwrap_or(inferred);
            final_vars.insert(name, ty);
        }

        out.push(VerificationCondition {
            id: vc_id,
            kind: VcKind::Assertion,
            description: desc,
            clause_text,
            source_span: Some(cfg.source.clone()),
            cfg_path: st.cfg_path.clone(),
            free_vars: final_vars,
            premises: dom_premises,
            goal: simplified_goal,
            observed_exprs: obs,
        });
    }

    if out.is_empty() {
        // Function had no reachable normal/unwind return paths -> fail closed.
        let mut fv = BTreeMap::new();
        fv.insert("reachable_liveness_exit".to_string(), VcType::Bool);
        out.push(VerificationCondition {
            id: format!("vc8_{}_no_exit", kind.as_str()),
            kind: VcKind::Assertion,
            description: "no reachable return path observed for liveness transition".to_string(),
            clause_text: "reachable_liveness_exit == true".to_string(),
            source_span: Some(cfg.source.clone()),
            cfg_path: vec![cfg.entry_block],
            free_vars: fv,
            premises: vec![VcExpr::cmp(
                CmpOp::Eq,
                VcExpr::var("reachable_liveness_exit", VcType::Bool),
                VcExpr::BoolLit(false),
            )],
            goal: VcExpr::var("reachable_liveness_exit", VcType::Bool),
            observed_exprs: BTreeMap::new(),
        });
    }

    out
}

fn build_liveness_protocol_spec(
    cfg: &CfgFunction,
    cfg_fingerprint: &str,
    kind: ConcurrencyLivenessKind,
    all_paths_live: bool,
) -> ProtocolProgressSpec {
    let short_fp = &cfg_fingerprint[..cfg_fingerprint.len().min(12)];
    let protocol_id = format!("{}::{}::{}", cfg.symbol, kind.as_str(), short_fp);

    match kind {
        ConcurrencyLivenessKind::AbortWakesWaiters => {
            let mut model = FiniteModel::new(protocol_id.clone(), StateId(0));
            model.add_state(StateId(0), "backpressured_waiting");
            if all_paths_live {
                model.add_state(StateId(1), "aborted_waiter_woken");
                model.add_state(StateId(2), "waiter_completed");
                model.add_transition(StateId(0), "abort_and_wake_waiters", StateId(1));
                model.add_transition(StateId(1), "scheduler_busy", StateId(1));
                model.add_transition(StateId(1), "deliver_wakeup", StateId(2));
                model.mark_terminal(StateId(2));
                model.add_fairness(FairnessPremise::new(
                    "wake_eventually_delivered",
                    "Every woken waiter is eventually scheduled and observes abort/completion.",
                    ["deliver_wakeup"],
                ));
                ProtocolProgressSpec {
                    protocol_id,
                    model,
                    trigger_states: BTreeSet::from([StateId(1)]),
                    target_states: BTreeSet::from([StateId(2)]),
                    required_fairness_premises: vec!["wake_eventually_delivered".to_string()],
                }
            } else {
                model.add_state(StateId(1), "aborted_waiter_permanently_suspended");
                model.add_state(StateId(2), "waiter_completed");
                model.add_transition(StateId(0), "abort_without_wakeup", StateId(1));
                model.add_transition(StateId(1), "waiter_suspended_forever", StateId(1));
                model.add_fairness(FairnessPremise::new(
                    "wake_eventually_delivered",
                    "Every woken waiter is eventually scheduled and observes abort/completion.",
                    ["deliver_wakeup"],
                ));
                ProtocolProgressSpec {
                    protocol_id,
                    model,
                    trigger_states: BTreeSet::from([StateId(1)]),
                    target_states: BTreeSet::from([StateId(2)]),
                    required_fairness_premises: vec!["wake_eventually_delivered".to_string()],
                }
            }
        }
        ConcurrencyLivenessKind::DestroyReleasesThrottles => {
            let mut model = FiniteModel::new(protocol_id.clone(), StateId(0));
            model.add_state(StateId(0), "group_holding_throttle_permits");
            if all_paths_live {
                model.add_state(StateId(1), "parent_supergroup_unthrottled");
                model.add_state(StateId(2), "parent_supergroup_serviced");
                model.add_transition(StateId(0), "destroy_and_release_permits", StateId(1));
                model.add_transition(StateId(1), "scheduler_busy", StateId(1));
                model.add_transition(StateId(1), "poll_parent_supergroup", StateId(2));
                model.mark_terminal(StateId(2));
                model.add_fairness(FairnessPremise::new(
                    "runnable_eventually_polled",
                    "Every unthrottled runnable supergroup is eventually polled by the scheduler.",
                    ["poll_parent_supergroup"],
                ));
                ProtocolProgressSpec {
                    protocol_id,
                    model,
                    trigger_states: BTreeSet::from([StateId(1)]),
                    target_states: BTreeSet::from([StateId(2)]),
                    required_fairness_premises: vec!["runnable_eventually_polled".to_string()],
                }
            } else {
                model.add_state(StateId(1), "parent_supergroup_permanently_throttled");
                model.add_state(StateId(2), "parent_supergroup_serviced");
                model.add_transition(StateId(0), "destroy_leaking_permits", StateId(1));
                model.add_transition(StateId(1), "supergroup_throttled_forever", StateId(1));
                model.add_fairness(FairnessPremise::new(
                    "runnable_eventually_polled",
                    "Every unthrottled runnable supergroup is eventually polled by the scheduler.",
                    ["poll_parent_supergroup"],
                ));
                ProtocolProgressSpec {
                    protocol_id,
                    model,
                    trigger_states: BTreeSet::from([StateId(1)]),
                    target_states: BTreeSet::from([StateId(2)]),
                    required_fairness_premises: vec!["runnable_eventually_polled".to_string()],
                }
            }
        }
        ConcurrencyLivenessKind::ClosePreservesEof => {
            let mut model = FiniteModel::new(protocol_id.clone(), StateId(0));
            model.add_state(StateId(0), "bounded_queue_full_closing");
            if all_paths_live {
                model.add_state(StateId(1), "closed_with_sticky_eof");
                model.add_state(StateId(2), "consumer_observed_eof");
                model.add_transition(StateId(0), "close_sets_sticky_eof", StateId(1));
                model.add_transition(StateId(1), "consumer_draining_items", StateId(1));
                model.add_transition(StateId(1), "consumer_observes_eof", StateId(2));
                model.mark_terminal(StateId(2));
                model.add_fairness(FairnessPremise::new(
                    "runnable_eventually_polled",
                    "Consumer task is eventually polled to drain bounded slots and observe sticky EOF.",
                    ["consumer_observes_eof"],
                ));
                ProtocolProgressSpec {
                    protocol_id,
                    model,
                    trigger_states: BTreeSet::from([StateId(1)]),
                    target_states: BTreeSet::from([StateId(2)]),
                    required_fairness_premises: vec!["runnable_eventually_polled".to_string()],
                }
            } else {
                model.add_state(StateId(1), "closed_full_queue_dropped_eof");
                model.add_state(StateId(2), "consumer_observed_eof");
                model.add_transition(StateId(0), "close_dropped_eof_when_full", StateId(1));
                model.add_transition(StateId(1), "consumer_blocks_forever_without_eof", StateId(1));
                model.add_fairness(FairnessPremise::new(
                    "runnable_eventually_polled",
                    "Consumer task is eventually polled to drain bounded slots and observe sticky EOF.",
                    ["consumer_observes_eof"],
                ));
                ProtocolProgressSpec {
                    protocol_id,
                    model,
                    trigger_states: BTreeSet::from([StateId(1)]),
                    target_states: BTreeSet::from([StateId(2)]),
                    required_fairness_premises: vec!["runnable_eventually_polled".to_string()],
                }
            }
        }
    }
}

fn build_liveness_violation_diag(
    kind: ConcurrencyLivenessKind,
    counterexamples: &[ConcreteCounterexample],
    lasso: Option<&LassoWitness>,
) -> String {
    let mut parts = Vec::new();
    if let Some(cex) = counterexamples.first() {
        parts.push(format!(
            "{} transition-step counterexample: {}",
            kind.as_str(),
            cex.explanation
        ));
    }
    if let Some(w) = lasso {
        let cycle_events: Vec<&str> = w.cycle.iter().map(|t| t.event.as_str()).collect();
        parts.push(format!(
            "fair Büchi deadlock/livelock cycle from s{}: [{}]",
            w.trigger.0,
            cycle_events.join(" -> ")
        ));
    }
    if parts.is_empty() {
        format!("{} liveness obligation failed closed", kind.as_str())
    } else {
        parts.join(" | ")
    }
}

/// Compute a deterministic SHA-256 summary digest over a [`ConcurrencySafetyReport`]
/// or [`ConcurrencyLivenessReport`] metadata tuple.
pub fn concurrency_liveness_digest(report: &ConcurrencyLivenessReport) -> Result<String, VerifyError> {
    Ok(canonical_json_sha256(&(
        &report.function_id,
        &report.symbol,
        &report.cfg_fingerprint,
        report.kind,
        report.status,
        &report.progress,
        &report.lasso_witness,
    ))?)
}

// ============================================================================
// Private symbolic utility helpers
// ============================================================================

fn detect_primary_object_name(cfg: &CfgFunction) -> String {
    if cfg.params.iter().any(|p| p.name == "this" || p.name == "self") {
        return "self".to_string();
    }
    for p in &cfg.params {
        if matches!(
            p.ty,
            SharedType::Pointer { .. } | SharedType::Reference { .. } | SharedType::Record { .. }
        ) {
            return p.name.clone();
        }
    }
    "self".to_string()
}

fn lookup_named_field(
    state: &ConcurrencyPathState,
    canon_base: &str,
    candidates: &[&str],
) -> Option<VcExpr> {
    for &name in candidates {
        if let Some(v) = state.fields.get(&(canon_base.to_string(), name.to_string())) {
            return Some(v.clone());
        }
    }
    for ((_, fname), expr) in &state.fields {
        let low = fname.to_ascii_lowercase();
        if candidates.iter().any(|c| *c == low) {
            return Some(expr.clone());
        }
    }
    None
}

fn lookup_entry_field(
    walker: &ConcurrencyWalker<'_>,
    canon_base: &str,
    candidates: &[&str],
) -> Option<VcExpr> {
    for &name in candidates {
        if let Some(v) = walker
            .entry_fields
            .get(&(canon_base.to_string(), name.to_string()))
        {
            return Some(v.clone());
        }
    }
    for ((_, fname), expr) in &walker.entry_fields {
        let low = fname.to_ascii_lowercase();
        if candidates.iter().any(|c| *c == low) {
            return Some(expr.clone());
        }
    }
    None
}

fn lookup_named_var_or_field(
    state: &ConcurrencyPathState,
    canon_base: &str,
    candidates: &[&str],
) -> Option<VcExpr> {
    for &name in candidates {
        if let Some(v) = state.latest_var.get(name) {
            return Some(v.clone());
        }
    }
    lookup_named_field(state, canon_base, candidates)
}

fn eval_has_nonblock_flag(flags_expr: &VcExpr) -> VcExpr {
    if let Some(v) = flags_expr.simplify().as_int_lit() {
        return VcExpr::BoolLit((v & POSIX_O_NONBLOCK) != 0);
    }
    let masked = VcExpr::Arith {
        op: ArithOp::BitAnd,
        lhs: Box::new(flags_expr.clone()),
        rhs: Box::new(VcExpr::int_lit(POSIX_O_NONBLOCK)),
        bits: Some(32),
        signed: false,
        overflow: OverflowMode::NotApplicable,
    };
    VcExpr::cmp(CmpOp::Ne, masked, VcExpr::int_lit(0))
}

fn is_truthy_expr(expr: &VcExpr) -> bool {
    match expr.simplify() {
        VcExpr::BoolLit(true) => true,
        VcExpr::IntLit { value, .. } => value != 0,
        _ => false,
    }
}

fn extract_var_name(expr: &SharedExpr) -> Option<String> {
    match expr {
        SharedExpr::Parameter { name, .. } => Some(name.clone()),
        SharedExpr::Convert { operand, .. } | SharedExpr::Old { expr: operand, .. } => {
            extract_var_name(operand)
        }
        _ => None,
    }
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
