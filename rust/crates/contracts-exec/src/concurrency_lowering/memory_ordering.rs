//! x86-64 TSO memory-ordering & synchronization lowering verifier (#205).
//!
//! Extracts real LLVM IR atomic operations (`load atomic`, `store atomic`,
//! `atomicrmw`, `cmpxchg`, `fence`, barrier calls) AND raw x86-64 machine-code
//! synchronization events directly from ELF64 `.o` bytes (`xchg`, `lock` RMW,
//! `mfence`, `lock orl $0, offset(%rsp)`, `sfence`, `lfence`, `mov` loads/stores,
//! relocated `systemwide_memory_barrier`).
//!
//! Enforces the true partial order on memory orderings (`Acquire` and `Release`
//! are incomparable!) and rejects downgraded atomics, non-system `syncscope`,
//! and `SeqCst` stores lowered to bare `mov` without `xchg` or trailing full barrier.

use serde::{Deserialize, Serialize};

use crate::error::ExecError;
use crate::llvm_ir::{InstOperands, LlvmModule};
use crate::target_x86_64::{decode_x86_64_function, ElfObjectArtifact, Operand};

/// Atomic memory ordering partial order:
/// `NonAtomic < Relaxed < {Acquire, Release} < AcqRel < SeqCst`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MemOrder {
    NonAtomic,
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl MemOrder {
    pub fn from_llvm(raw: &str) -> Option<Self> {
        match raw {
            "unordered" | "monotonic" | "relaxed" => Some(Self::Relaxed),
            "acquire" => Some(Self::Acquire),
            "release" => Some(Self::Release),
            "acq_rel" => Some(Self::AcqRel),
            "seq_cst" => Some(Self::SeqCst),
            "nonatomic" => Some(Self::NonAtomic),
            _ => None,
        }
    }

    pub const fn to_antt_ctor(self) -> &'static str {
        match self {
            Self::NonAtomic => "mo_nonatomic",
            Self::Relaxed => "mo_relaxed",
            Self::Acquire => "mo_acquire",
            Self::Release => "mo_release",
            Self::AcqRel => "mo_acq_rel",
            Self::SeqCst => "mo_seq_cst",
        }
    }

    /// Exact partial order: `self >= required` (`Acquire` and `Release` are incomparable!).
    pub const fn ge(self, required: Self) -> bool {
        match (self, required) {
            (_, Self::NonAtomic) => true,
            (Self::NonAtomic, _) => false,
            (_, Self::Relaxed) => true,
            (Self::Relaxed, _) => false,
            (Self::SeqCst, _) => true,
            (_, Self::SeqCst) => false,
            (Self::AcqRel, Self::Acquire | Self::Release | Self::AcqRel) => true,
            (Self::Acquire, Self::Acquire) => true,
            (Self::Release, Self::Release) => true,
            _ => false,
        }
    }
}

/// Target x86-64 TSO memory & synchronization machine events (matches `ConcurrencyLowering.antt`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum X86MemEventKind {
    X86None,
    X86MovLoad,
    X86MovStore,
    X86Xchg,
    X86LockRmw,
    X86Mfence,
    X86LockOrFence,
    X86Sfence,
    X86Lfence,
    X86CompilerBarrier,
    X86SysBarrier,
}

impl X86MemEventKind {
    pub const fn to_antt_ctor(self) -> &'static str {
        match self {
            Self::X86None => "x86_none",
            Self::X86MovLoad => "x86_mov_load",
            Self::X86MovStore => "x86_mov_store",
            Self::X86Xchg => "x86_xchg",
            Self::X86LockRmw => "x86_lock_rmw",
            Self::X86Mfence => "x86_mfence",
            Self::X86LockOrFence => "x86_lock_or_fence",
            Self::X86Sfence => "x86_sfence",
            Self::X86Lfence => "x86_lfence",
            Self::X86CompilerBarrier => "x86_compiler_barrier",
            Self::X86SysBarrier => "x86_sys_barrier",
        }
    }

    pub const fn is_full_barrier(self) -> bool {
        matches!(
            self,
            Self::X86Mfence
                | Self::X86LockOrFence
                | Self::X86SysBarrier
                | Self::X86Xchg
                | Self::X86LockRmw
        )
    }

    pub const fn is_locked_rmw(self) -> bool {
        matches!(self, Self::X86Xchg | Self::X86LockRmw)
    }
}

/// x86-64 TSO load lowering soundness (matches `tso_load_ok` in `ConcurrencyLowering.antt`).
pub const fn tso_load_ok(ordering: MemOrder, ev: X86MemEventKind) -> bool {
    if matches!(ordering, MemOrder::Release | MemOrder::AcqRel) {
        return false;
    }
    matches!(
        ev,
        X86MemEventKind::X86MovLoad | X86MemEventKind::X86Xchg | X86MemEventKind::X86LockRmw
    )
}

/// x86-64 TSO standalone store lowering soundness (matches `tso_store_ok`).
pub const fn tso_store_ok(ordering: MemOrder, ev: X86MemEventKind) -> bool {
    if matches!(ordering, MemOrder::Acquire | MemOrder::AcqRel) {
        return false;
    }
    if matches!(ordering, MemOrder::SeqCst) {
        return ev.is_locked_rmw();
    }
    matches!(
        ev,
        X86MemEventKind::X86MovStore | X86MemEventKind::X86Xchg | X86MemEventKind::X86LockRmw
    )
}

/// x86-64 TSO store lowering with optional trailing full barrier (matches `tso_store_with_fence_ok`).
pub const fn tso_store_with_fence_ok(
    ordering: MemOrder,
    store_ev: X86MemEventKind,
    fence_ev: X86MemEventKind,
) -> bool {
    if matches!(ordering, MemOrder::SeqCst) {
        tso_store_ok(MemOrder::SeqCst, store_ev)
            || (matches!(store_ev, X86MemEventKind::X86MovStore) && fence_ev.is_full_barrier())
    } else {
        tso_store_ok(ordering, store_ev)
    }
}

/// x86-64 atomic RMW / `cmpxchg` lowering MUST emit a locked instruction.
pub const fn tso_rmw_ok(ordering: MemOrder, ev: X86MemEventKind) -> bool {
    if matches!(ordering, MemOrder::NonAtomic) {
        return false;
    }
    ev.is_locked_rmw()
}

/// x86-64 fence lowering soundness (matches `tso_fence_ok`).
pub const fn tso_fence_ok(ordering: MemOrder, ev: X86MemEventKind) -> bool {
    match ordering {
        MemOrder::NonAtomic => false,
        MemOrder::Relaxed => true,
        MemOrder::Acquire => {
            matches!(
                ev,
                X86MemEventKind::X86CompilerBarrier | X86MemEventKind::X86Lfence
            ) || ev.is_full_barrier()
        }
        MemOrder::Release => {
            matches!(
                ev,
                X86MemEventKind::X86CompilerBarrier | X86MemEventKind::X86Sfence
            ) || ev.is_full_barrier()
        }
        MemOrder::AcqRel => {
            matches!(ev, X86MemEventKind::X86CompilerBarrier) || ev.is_full_barrier()
        }
        MemOrder::SeqCst => ev.is_full_barrier(),
    }
}

/// Extracted LLVM IR memory/synchronization event.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmMemEvent {
    pub index: usize,
    pub kind: String, // "plain_store" | "plain_load" | "atomic_store" | "atomic_load" | "atomic_rmw" | "cmpxchg" | "fence" | "sys_barrier"
    pub ordering: MemOrder,
    pub failure_ordering: Option<MemOrder>,
    pub syncscope: Option<String>,
    pub symbol: Option<String>,
}

/// Extracted raw x86-64 machine-code memory/synchronization event.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct X86MemEvent {
    pub index: usize,
    pub offset: usize,
    pub event: X86MemEventKind,
    pub mnemonic: String,
    pub symbol: Option<String>,
}

const BARRIER_SYMBOLS: &[&str] = &[
    "seastar_systemwide_memory_barrier",
    "systemwide_memory_barrier",
];

/// Extract LLVM IR atomic/memory/barrier events in program order, failing closed on
/// non-system `syncscope` (e.g., `singlethread`) or unmodeled inline asm.
pub fn extract_llvm_memory_events(
    module: &LlvmModule,
    function_name: &str,
) -> Result<(Vec<LlvmMemEvent>, Vec<String>), ExecError> {
    let fn_ir = module.functions.get(function_name).ok_or_else(|| {
        ExecError::Concurrency(format!(
            "LLVM IR function `@{function_name}` not found for concurrency check"
        ))
    })?;

    let mut events = Vec::new();
    let mut violations = Vec::new();
    let mut stack_allocas = std::collections::BTreeSet::new();

    let check_scope = |scope: &Option<String>, kind: &str, v: &mut Vec<String>| {
        if let Some(sc) = scope.as_deref() {
            if sc != "system" {
                v.push(format!(
                    "non-system syncscope(\"{sc}\") on {kind} in `@{function_name}` cannot establish cross-thread hardware synchronization"
                ));
            }
        }
    };

    for inst in fn_ir.all_instructions() {
        match &inst.operands {
            InstOperands::Alloca { .. } => {
                if let Some(ref d) = inst.dest {
                    stack_allocas.insert(d.clone());
                }
            }
            InstOperands::Store {
                ptr,
                ordering,
                syncscope,
                ..
            } => {
                if inst.has_flag("atomic") {
                    let ord = ordering
                        .as_deref()
                        .and_then(MemOrder::from_llvm)
                        .ok_or_else(|| {
                            ExecError::Concurrency(format!(
                                "missing/invalid atomic store ordering in `@{function_name}`"
                            ))
                        })?;
                    check_scope(syncscope, "store atomic", &mut violations);
                    events.push(LlvmMemEvent {
                        index: events.len(),
                        kind: "atomic_store".to_string(),
                        ordering: ord,
                        failure_ordering: None,
                        syncscope: syncscope.clone(),
                        symbol: None,
                    });
                } else if !stack_allocas.contains(ptr) {
                    events.push(LlvmMemEvent {
                        index: events.len(),
                        kind: "plain_store".to_string(),
                        ordering: MemOrder::NonAtomic,
                        failure_ordering: None,
                        syncscope: None,
                        symbol: None,
                    });
                }
            }
            InstOperands::Load {
                ptr,
                ordering,
                syncscope,
                ..
            } => {
                if inst.has_flag("atomic") {
                    let ord = ordering
                        .as_deref()
                        .and_then(MemOrder::from_llvm)
                        .ok_or_else(|| {
                            ExecError::Concurrency(format!(
                                "missing/invalid atomic load ordering in `@{function_name}`"
                            ))
                        })?;
                    check_scope(syncscope, "load atomic", &mut violations);
                    events.push(LlvmMemEvent {
                        index: events.len(),
                        kind: "atomic_load".to_string(),
                        ordering: ord,
                        failure_ordering: None,
                        syncscope: syncscope.clone(),
                        symbol: None,
                    });
                } else if !stack_allocas.contains(ptr) {
                    events.push(LlvmMemEvent {
                        index: events.len(),
                        kind: "plain_load".to_string(),
                        ordering: MemOrder::NonAtomic,
                        failure_ordering: None,
                        syncscope: None,
                        symbol: None,
                    });
                }
            }
            InstOperands::AtomicRmw {
                ordering,
                syncscope,
                ..
            } => {
                let ord = MemOrder::from_llvm(ordering).ok_or_else(|| {
                    ExecError::Concurrency(format!("invalid atomicrmw ordering `{ordering}`"))
                })?;
                check_scope(syncscope, "atomicrmw", &mut violations);
                events.push(LlvmMemEvent {
                    index: events.len(),
                    kind: "atomic_rmw".to_string(),
                    ordering: ord,
                    failure_ordering: None,
                    syncscope: syncscope.clone(),
                    symbol: None,
                });
            }
            InstOperands::CmpXchg {
                success_ordering,
                failure_ordering,
                syncscope,
                ..
            } => {
                let s_ord = MemOrder::from_llvm(success_ordering).ok_or_else(|| {
                    ExecError::Concurrency(format!(
                        "invalid cmpxchg success ordering `{success_ordering}`"
                    ))
                })?;
                let f_ord = MemOrder::from_llvm(failure_ordering).ok_or_else(|| {
                    ExecError::Concurrency(format!(
                        "invalid cmpxchg failure ordering `{failure_ordering}`"
                    ))
                })?;
                check_scope(syncscope, "cmpxchg", &mut violations);
                events.push(LlvmMemEvent {
                    index: events.len(),
                    kind: "cmpxchg".to_string(),
                    ordering: s_ord,
                    failure_ordering: Some(f_ord),
                    syncscope: syncscope.clone(),
                    symbol: None,
                });
            }
            InstOperands::Fence {
                ordering,
                syncscope,
            } => {
                let ord = MemOrder::from_llvm(ordering).ok_or_else(|| {
                    ExecError::Concurrency(format!("invalid fence ordering `{ordering}`"))
                })?;
                check_scope(syncscope, "fence", &mut violations);
                events.push(LlvmMemEvent {
                    index: events.len(),
                    kind: "fence".to_string(),
                    ordering: ord,
                    failure_ordering: None,
                    syncscope: syncscope.clone(),
                    symbol: None,
                });
            }
            InstOperands::Call {
                callee,
                is_inline_asm,
                ..
            } => {
                if *is_inline_asm {
                    violations.push(format!(
                        "unmodeled inline asm in `@{function_name}`"
                    ));
                } else if BARRIER_SYMBOLS.contains(&callee.as_str()) {
                    events.push(LlvmMemEvent {
                        index: events.len(),
                        kind: "sys_barrier".to_string(),
                        ordering: MemOrder::SeqCst,
                        failure_ordering: None,
                        syncscope: Some("system".to_string()),
                        symbol: Some(callee.clone()),
                    });
                }
            }
            _ => {}
        }
    }

    Ok((events, violations))
}

fn is_stack_mem(op: &Operand) -> bool {
    matches!(
        op,
        Operand::Mem {
            base: Some(b),
            ..
        } if b == "rsp" || b == "rbp"
    )
}

/// Extract x86-64 memory/synchronization events directly from raw ELF64 `.o` bytes!
pub fn extract_x86_memory_events(
    object: &ElfObjectArtifact,
    function_name: &str,
) -> Result<Vec<X86MemEvent>, ExecError> {
    let sym = object.get_function(function_name)?;
    let declared = vec![
        "x86-64".to_string(),
        "cmov".to_string(),
        "ibt".to_string(),
        "sse2".to_string(),
    ];
    let decoded = decode_x86_64_function(&sym.raw_bytes, &sym.relocations, &declared, true)?;
    let mut events = Vec::new();

    for insn in &decoded.instructions {
        let kind = match insn.mnemonic.as_str() {
            "mfence" => Some(X86MemEventKind::X86Mfence),
            "sfence" => Some(X86MemEventKind::X86Sfence),
            "lfence" => Some(X86MemEventKind::X86Lfence),
            "xchg" => {
                // `xchg` with a memory operand has an implicit hardware LOCK!
                if insn.operands.iter().any(|o| matches!(o, Operand::Mem { .. })) {
                    Some(X86MemEventKind::X86Xchg)
                } else {
                    None
                }
            }
            "or" if insn.lock_prefix => {
                // `lock orl $0, offset(%rsp)` is LLVM's canonical x86-64 SeqCst fence!
                let is_stack_or_zero = insn.operands.first().is_some_and(is_stack_mem)
                    && matches!(insn.operands.get(1), Some(Operand::Imm { value: 0, .. }));
                if is_stack_or_zero {
                    Some(X86MemEventKind::X86LockOrFence)
                } else {
                    Some(X86MemEventKind::X86LockRmw)
                }
            }
            "cmpxchg" | "xadd" | "add" | "sub" | "and" | "xor" | "inc" | "dec"
                if insn.lock_prefix =>
            {
                Some(X86MemEventKind::X86LockRmw)
            }
            "call" => {
                if let Some(ref reloc) = insn.relocation {
                    if BARRIER_SYMBOLS.contains(&reloc.symbol_name.as_str()) {
                        Some(X86MemEventKind::X86SysBarrier)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            "mov" | "movzx" | "movsx" | "movsxd" => {
                if let Some(dst) = insn.operands.first() {
                    if matches!(dst, Operand::Mem { .. }) && !is_stack_mem(dst) {
                        Some(X86MemEventKind::X86MovStore)
                    } else if let Some(src) = insn.operands.get(1) {
                        if matches!(src, Operand::Mem { .. }) && !is_stack_mem(src) {
                            Some(X86MemEventKind::X86MovLoad)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };

        if let Some(ev) = kind {
            events.push(X86MemEvent {
                index: events.len(),
                offset: insn.offset,
                event: ev,
                mnemonic: if insn.lock_prefix {
                    format!("lock {}", insn.mnemonic)
                } else {
                    insn.mnemonic.clone()
                },
                symbol: insn.relocation.as_ref().map(|r| r.symbol_name.clone()),
            });
        }
    }

    Ok(events)
}

/// Requirement for one atomic operation in a TSO lowering check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AtomicLoweringRequirement {
    pub operation: String, // "load" | "store" | "rmw" | "fence"
    pub required_ordering: MemOrder,
}

/// Result of checking LLVM IR + x86-64 TSO memory-ordering lowering for a function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MemoryOrderingCheckResult {
    pub function_name: String,
    pub required_ordering: MemOrder,
    pub observed_ir_ordering: Option<MemOrder>,
    pub observed_x86_event: X86MemEventKind,
    pub observed_x86_fence: X86MemEventKind,
    pub passed: bool,
    pub violations: Vec<String>,
}

/// Verify that a function's atomic operation preserves `req.required_ordering` across
/// BOTH LLVM IR and x86-64 TSO machine code (rejecting downgraded atomics and bare
/// `mov` stores for `SeqCst` without `xchg` or trailing full barrier).
pub fn verify_tso_memory_ordering(
    llvm_events: &[LlvmMemEvent],
    x86_events: &[X86MemEvent],
    function_name: &str,
    req: &AtomicLoweringRequirement,
) -> MemoryOrderingCheckResult {
    let mut violations = Vec::new();
    let mut observed_ir_ordering = None;
    let mut observed_x86_event = X86MemEventKind::X86None;
    let mut observed_x86_fence = X86MemEventKind::X86None;

    match req.operation.as_str() {
        "store" => {
            if let Some(ev) = llvm_events.iter().find(|e| e.kind == "atomic_store") {
                observed_ir_ordering = Some(ev.ordering);
                if !ev.ordering.ge(req.required_ordering) {
                    violations.push(format!(
                        "LLVM IR atomic store downgraded in `{function_name}`: observed {:?} < required {:?}",
                        ev.ordering, req.required_ordering
                    ));
                }
            } else {
                violations.push(format!(
                    "expected LLVM IR `store atomic` in `{function_name}`, none found"
                ));
            }
            // Locate primary x86 store or locked RMW (`xchg` / `mov`) and any trailing full barrier
            if let Some((idx, ev)) = x86_events.iter().enumerate().find(|(_, e)| {
                matches!(
                    e.event,
                    X86MemEventKind::X86Xchg
                        | X86MemEventKind::X86LockRmw
                        | X86MemEventKind::X86MovStore
                )
            }) {
                observed_x86_event = ev.event;
                if let Some(fence) = x86_events[idx + 1..]
                    .iter()
                    .find(|e| e.event.is_full_barrier())
                {
                    observed_x86_fence = fence.event;
                }
            }
            if !tso_store_with_fence_ok(
                req.required_ordering,
                observed_x86_event,
                observed_x86_fence,
            ) {
                violations.push(format!(
                    "x86-64 TSO store violation in `{function_name}`: required {:?}, observed event={:?}, trailing_fence={:?} (SeqCst store requires xchg/lock-rmw or mov+mfence/lock-or)",
                    req.required_ordering, observed_x86_event, observed_x86_fence
                ));
            }
        }
        "load" => {
            if let Some(ev) = llvm_events.iter().find(|e| e.kind == "atomic_load") {
                observed_ir_ordering = Some(ev.ordering);
                if !ev.ordering.ge(req.required_ordering) {
                    violations.push(format!(
                        "LLVM IR atomic load downgraded in `{function_name}`: observed {:?} < required {:?}",
                        ev.ordering, req.required_ordering
                    ));
                }
            } else {
                violations.push(format!(
                    "expected LLVM IR `load atomic` in `{function_name}`, none found"
                ));
            }
            if let Some(ev) = x86_events.iter().find(|e| {
                matches!(
                    e.event,
                    X86MemEventKind::X86MovLoad
                        | X86MemEventKind::X86Xchg
                        | X86MemEventKind::X86LockRmw
                )
            }) {
                observed_x86_event = ev.event;
            }
            if !tso_load_ok(req.required_ordering, observed_x86_event) {
                violations.push(format!(
                    "x86-64 TSO load violation in `{function_name}`: required {:?}, observed {:?}",
                    req.required_ordering, observed_x86_event
                ));
            }
        }
        "rmw" => {
            if let Some(ev) = llvm_events
                .iter()
                .find(|e| e.kind == "atomic_rmw" || e.kind == "cmpxchg")
            {
                observed_ir_ordering = Some(ev.ordering);
                if !ev.ordering.ge(req.required_ordering) {
                    violations.push(format!(
                        "LLVM IR atomic RMW/cmpxchg downgraded in `{function_name}`: observed {:?} < required {:?}",
                        ev.ordering, req.required_ordering
                    ));
                }
            } else {
                violations.push(format!(
                    "expected LLVM IR `atomicrmw`/`cmpxchg` in `{function_name}`, none found"
                ));
            }
            if let Some(ev) = x86_events.iter().find(|e| e.event.is_locked_rmw()) {
                observed_x86_event = ev.event;
            }
            if !tso_rmw_ok(req.required_ordering, observed_x86_event) {
                violations.push(format!(
                    "x86-64 TSO RMW violation in `{function_name}`: required {:?}, observed {:?} (must be locked RMW/xchg)",
                    req.required_ordering, observed_x86_event
                ));
            }
        }
        "fence" => {
            if let Some(ev) = llvm_events
                .iter()
                .find(|e| e.kind == "fence" || e.kind == "sys_barrier")
            {
                observed_ir_ordering = Some(ev.ordering);
                if !ev.ordering.ge(req.required_ordering) {
                    violations.push(format!(
                        "LLVM IR fence downgraded in `{function_name}`: observed {:?} < required {:?}",
                        ev.ordering, req.required_ordering
                    ));
                }
            } else {
                violations.push(format!(
                    "expected LLVM IR `fence`/barrier in `{function_name}`, none found"
                ));
            }
            if let Some(ev) = x86_events.iter().find(|e| {
                e.event.is_full_barrier()
                    || matches!(e.event, X86MemEventKind::X86Lfence | X86MemEventKind::X86Sfence)
            }) {
                observed_x86_event = ev.event;
            } else if matches!(
                req.required_ordering,
                MemOrder::Acquire | MemOrder::Release | MemOrder::AcqRel
            ) {
                observed_x86_event = X86MemEventKind::X86CompilerBarrier;
            }
            if !tso_fence_ok(req.required_ordering, observed_x86_event) {
                violations.push(format!(
                    "x86-64 TSO fence violation in `{function_name}`: required {:?}, observed {:?}",
                    req.required_ordering, observed_x86_event
                ));
            }
        }
        other => {
            violations.push(format!("unsupported atomic operation kind `{other}`"));
        }
    }

    MemoryOrderingCheckResult {
        function_name: function_name.to_string(),
        required_ordering: req.required_ordering,
        observed_ir_ordering,
        observed_x86_event,
        observed_x86_fence,
        passed: violations.is_empty(),
        violations,
    }
}
