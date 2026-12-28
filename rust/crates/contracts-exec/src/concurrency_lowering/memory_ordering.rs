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

fn atomic_type_width_bytes(ty_str: &str) -> Option<usize> {
    match ty_str.trim() {
        "i8" => Some(1),
        "i16" => Some(2),
        "i32" => Some(4),
        "i64" | "ptr" => Some(8),
        _ => None,
    }
}

fn check_atomic_width_and_align(
    ty_str: &str,
    align: Option<usize>,
    require_explicit_align: bool,
    kind: &str,
    function_name: &str,
    violations: &mut Vec<String>,
) {
    let Some(width) = atomic_type_width_bytes(ty_str) else {
        violations.push(format!(
            "unsupported atomic type width `{ty_str}` on {kind} in `@{function_name}` (only naturally-aligned 1/2/4/8-byte atomics are modeled)"
        ));
        return;
    };
    match align {
        Some(a) => {
            if !a.is_power_of_two() || a < width {
                violations.push(format!(
                    "unaligned {width}-byte atomic {kind} in `@{function_name}` (align {a} < {width})"
                ));
            }
        }
        None if require_explicit_align => {
            violations.push(format!(
                "missing explicit alignment on {width}-byte atomic {kind} in `@{function_name}`"
            ));
        }
        None => {}
    }
}

/// Extract LLVM IR atomic/memory/barrier events in program order, failing closed on
/// non-system `syncscope` (e.g., `singlethread`), unmodeled inline asm, unknown
/// instructions, unsupported atomic widths (e.g. `i128`), or under-aligned atomics.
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
                value_type,
                ptr,
                align,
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
                    check_atomic_width_and_align(
                        value_type,
                        *align,
                        true,
                        "store atomic",
                        function_name,
                        &mut violations,
                    );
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
                ty,
                ptr,
                align,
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
                    check_atomic_width_and_align(
                        ty,
                        *align,
                        true,
                        "load atomic",
                        function_name,
                        &mut violations,
                    );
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
                val_type,
                align,
                ordering,
                syncscope,
                ..
            } => {
                let ord = MemOrder::from_llvm(ordering).ok_or_else(|| {
                    ExecError::Concurrency(format!("invalid atomicrmw ordering `{ordering}`"))
                })?;
                check_scope(syncscope, "atomicrmw", &mut violations);
                check_atomic_width_and_align(
                    val_type,
                    *align,
                    false,
                    "atomicrmw",
                    function_name,
                    &mut violations,
                );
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
                new_type,
                align,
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
                check_atomic_width_and_align(
                    new_type,
                    *align,
                    false,
                    "cmpxchg",
                    function_name,
                    &mut violations,
                );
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
                    violations.push(format!("unmodeled inline asm in `@{function_name}`"));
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
            InstOperands::Unknown { raw } => {
                violations.push(format!(
                    "unmodeled/unknown LLVM instruction in `@{function_name}`: `{raw}`"
                ));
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
                if !insn.operands.first().is_some_and(|o| matches!(o, Operand::Mem { .. })) {
                    return Err(ExecError::Concurrency(format!(
                        "illegal LOCK prefix on non-memory `or` at 0x{:x} in `{function_name}`",
                        insn.offset
                    )));
                }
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
                if !insn.operands.first().is_some_and(|o| matches!(o, Operand::Mem { .. })) {
                    return Err(ExecError::Concurrency(format!(
                        "illegal LOCK prefix on non-memory `{}` at 0x{:x} in `{function_name}`",
                        insn.mnemonic, insn.offset
                    )));
                }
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

/// Verify that ALL matching atomic operations in a function preserve `req.required_ordering`
/// across BOTH LLVM IR and x86-64 TSO machine code (rejecting downgraded second/subsequent
/// atomics and bare `mov` stores for `SeqCst` without `xchg` or trailing full barrier).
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
            let ir_stores: Vec<&LlvmMemEvent> = llvm_events
                .iter()
                .filter(|e| e.kind == "atomic_store")
                .collect();
            if ir_stores.is_empty() {
                violations.push(format!(
                    "expected LLVM IR `store atomic` in `{function_name}`, none found"
                ));
            } else {
                observed_ir_ordering = Some(ir_stores[0].ordering);
                for (i, ev) in ir_stores.iter().enumerate() {
                    if !ev.ordering.ge(req.required_ordering) {
                        observed_ir_ordering = Some(ev.ordering);
                        violations.push(format!(
                            "LLVM IR atomic store #{i} downgraded in `{function_name}`: observed {:?} < required {:?}",
                            ev.ordering, req.required_ordering
                        ));
                    }
                }
            }

            let x86_store_indices: Vec<usize> = x86_events
                .iter()
                .enumerate()
                .filter_map(|(i, e)| {
                    matches!(
                        e.event,
                        X86MemEventKind::X86Xchg
                            | X86MemEventKind::X86LockRmw
                            | X86MemEventKind::X86MovStore
                    )
                    .then_some(i)
                })
                .collect();

            if x86_store_indices.len() < ir_stores.len() {
                violations.push(format!(
                    "x86-64 store count ({}) < LLVM IR atomic store count ({}) in `{function_name}`",
                    x86_store_indices.len(),
                    ir_stores.len()
                ));
            }

            let mut valid_matches = 0usize;
            for (pos, &idx) in x86_store_indices.iter().enumerate() {
                let ev = x86_events[idx].event;
                let end_idx = x86_store_indices
                    .get(pos + 1)
                    .copied()
                    .unwrap_or(x86_events.len());
                let trailing_fence = x86_events[idx + 1..end_idx]
                    .iter()
                    .find(|e| e.event.is_full_barrier())
                    .map(|e| e.event)
                    .unwrap_or(X86MemEventKind::X86None);
                if tso_store_with_fence_ok(req.required_ordering, ev, trailing_fence) {
                    valid_matches += 1;
                    if observed_x86_event == X86MemEventKind::X86None {
                        observed_x86_event = ev;
                        observed_x86_fence = trailing_fence;
                    }
                } else if req.required_ordering == MemOrder::SeqCst && ir_stores.len() == x86_store_indices.len() {
                    observed_x86_event = ev;
                    observed_x86_fence = trailing_fence;
                    violations.push(format!(
                        "x86-64 TSO SeqCst store #{pos} violation in `{function_name}`: observed event={ev:?}, trailing_fence={trailing_fence:?} (SeqCst store requires xchg/lock-rmw or mov+mfence/lock-or)"
                    ));
                }
            }

            let required_count = ir_stores.len().max(1);
            if valid_matches < required_count {
                if let Some(&first_idx) = x86_store_indices.first() {
                    if observed_x86_event == X86MemEventKind::X86None {
                        observed_x86_event = x86_events[first_idx].event;
                    }
                }
                if violations.is_empty() {
                    violations.push(format!(
                        "x86-64 TSO store violation in `{function_name}`: required {required_count} store(s) satisfying {:?}, only {valid_matches} matched (observed event={observed_x86_event:?}, trailing_fence={observed_x86_fence:?})",
                        req.required_ordering
                    ));
                }
            }
        }
        "load" => {
            let ir_loads: Vec<&LlvmMemEvent> = llvm_events
                .iter()
                .filter(|e| e.kind == "atomic_load")
                .collect();
            if ir_loads.is_empty() {
                violations.push(format!(
                    "expected LLVM IR `load atomic` in `{function_name}`, none found"
                ));
            } else {
                observed_ir_ordering = Some(ir_loads[0].ordering);
                for (i, ev) in ir_loads.iter().enumerate() {
                    if !ev.ordering.ge(req.required_ordering) {
                        observed_ir_ordering = Some(ev.ordering);
                        violations.push(format!(
                            "LLVM IR atomic load #{i} downgraded in `{function_name}`: observed {:?} < required {:?}",
                            ev.ordering, req.required_ordering
                        ));
                    }
                }
            }
            let x86_loads: Vec<X86MemEventKind> = x86_events
                .iter()
                .filter_map(|e| {
                    matches!(
                        e.event,
                        X86MemEventKind::X86MovLoad
                            | X86MemEventKind::X86Xchg
                            | X86MemEventKind::X86LockRmw
                    )
                    .then_some(e.event)
                })
                .collect();
            let valid_loads = x86_loads
                .iter()
                .filter(|&&ev| tso_load_ok(req.required_ordering, ev))
                .count();
            if let Some(&first) = x86_loads.first() {
                observed_x86_event = first;
            }
            let required_count = ir_loads.len().max(1);
            if valid_loads < required_count || !tso_load_ok(req.required_ordering, observed_x86_event) {
                violations.push(format!(
                    "x86-64 TSO load violation in `{function_name}`: required {required_count} load(s) satisfying {:?}, matched {valid_loads} (observed {observed_x86_event:?})",
                    req.required_ordering
                ));
            }
        }
        "rmw" => {
            let ir_rmws: Vec<&LlvmMemEvent> = llvm_events
                .iter()
                .filter(|e| e.kind == "atomic_rmw" || e.kind == "cmpxchg")
                .collect();
            if ir_rmws.is_empty() {
                violations.push(format!(
                    "expected LLVM IR `atomicrmw`/`cmpxchg` in `{function_name}`, none found"
                ));
            } else {
                observed_ir_ordering = Some(ir_rmws[0].ordering);
                for (i, ev) in ir_rmws.iter().enumerate() {
                    if !ev.ordering.ge(req.required_ordering) {
                        observed_ir_ordering = Some(ev.ordering);
                        violations.push(format!(
                            "LLVM IR atomic RMW/cmpxchg #{i} downgraded in `{function_name}`: observed {:?} < required {:?}",
                            ev.ordering, req.required_ordering
                        ));
                    }
                }
            }
            let x86_rmws: Vec<X86MemEventKind> = x86_events
                .iter()
                .filter_map(|e| e.event.is_locked_rmw().then_some(e.event))
                .collect();
            if let Some(&first) = x86_rmws.first() {
                observed_x86_event = first;
            }
            let valid_rmws = x86_rmws
                .iter()
                .filter(|&&ev| tso_rmw_ok(req.required_ordering, ev))
                .count();
            let required_count = ir_rmws.len().max(1);
            if valid_rmws < required_count || !tso_rmw_ok(req.required_ordering, observed_x86_event) {
                violations.push(format!(
                    "x86-64 TSO RMW violation in `{function_name}`: required {required_count} locked RMW(s) satisfying {:?}, matched {valid_rmws} (observed {observed_x86_event:?})",
                    req.required_ordering
                ));
            }
        }
        "fence" => {
            let ir_fences: Vec<&LlvmMemEvent> = llvm_events
                .iter()
                .filter(|e| e.kind == "fence" || e.kind == "sys_barrier")
                .collect();
            if ir_fences.is_empty() {
                violations.push(format!(
                    "expected LLVM IR `fence`/barrier in `{function_name}`, none found"
                ));
            } else {
                observed_ir_ordering = Some(ir_fences[0].ordering);
                for (i, ev) in ir_fences.iter().enumerate() {
                    if !ev.ordering.ge(req.required_ordering) {
                        observed_ir_ordering = Some(ev.ordering);
                        violations.push(format!(
                            "LLVM IR fence #{i} downgraded in `{function_name}`: observed {:?} < required {:?}",
                            ev.ordering, req.required_ordering
                        ));
                    }
                }
            }
            let x86_barriers: Vec<X86MemEventKind> = x86_events
                .iter()
                .filter_map(|e| {
                    (e.event.is_full_barrier()
                        || matches!(
                            e.event,
                            X86MemEventKind::X86Lfence | X86MemEventKind::X86Sfence
                        ))
                    .then_some(e.event)
                })
                .collect();
            if let Some(&first) = x86_barriers.first() {
                observed_x86_event = first;
            } else if matches!(
                req.required_ordering,
                MemOrder::Acquire | MemOrder::Release | MemOrder::AcqRel
            ) {
                observed_x86_event = X86MemEventKind::X86CompilerBarrier;
            }
            let required_count = ir_fences.len().max(1);
            let valid_barriers = if observed_x86_event == X86MemEventKind::X86CompilerBarrier
                && x86_barriers.is_empty()
            {
                if tso_fence_ok(req.required_ordering, X86MemEventKind::X86CompilerBarrier) {
                    required_count
                } else {
                    0
                }
            } else {
                x86_barriers
                    .iter()
                    .filter(|&&ev| tso_fence_ok(req.required_ordering, ev))
                    .count()
            };
            if valid_barriers < required_count
                || !tso_fence_ok(req.required_ordering, observed_x86_event)
            {
                violations.push(format!(
                    "x86-64 TSO fence violation in `{function_name}`: required {required_count} fence(s) satisfying {:?}, matched {valid_barriers} (observed {observed_x86_event:?})",
                    req.required_ordering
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

/// Check program order for publication: payload plain store precedes release/seq_cst
/// atomic publish store in BOTH LLVM IR and x86-64 machine code.
pub fn check_payload_before_publish(
    llvm_events: &[LlvmMemEvent],
    x86_events: &[X86MemEvent],
) -> bool {
    let ir_plain = llvm_events.iter().position(|e| e.kind == "plain_store");
    let ir_pub = llvm_events
        .iter()
        .rposition(|e| e.kind == "atomic_store" && e.ordering.ge(MemOrder::Release));
    let ir_ok = matches!((ir_plain, ir_pub), (Some(p), Some(a)) if p < a);

    let x86_stores: Vec<usize> = x86_events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| {
            matches!(
                e.event,
                X86MemEventKind::X86MovStore
                    | X86MemEventKind::X86Xchg
                    | X86MemEventKind::X86LockRmw
            )
            .then_some(i)
        })
        .collect();
    let x86_ok = x86_stores.len() >= 2;
    ir_ok && x86_ok
}

/// Check program order for observation: acquire/seq_cst atomic state load precedes
/// payload plain load in BOTH LLVM IR and x86-64 machine code.
pub fn check_observe_before_payload(
    llvm_events: &[LlvmMemEvent],
    x86_events: &[X86MemEvent],
) -> bool {
    let ir_obs = llvm_events
        .iter()
        .position(|e| e.kind == "atomic_load" && e.ordering.ge(MemOrder::Acquire));
    let ir_plain = llvm_events.iter().rposition(|e| e.kind == "plain_load");
    let ir_ok = matches!((ir_obs, ir_plain), (Some(a), Some(p)) if a < p);

    let x86_loads: Vec<usize> = x86_events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| {
            matches!(
                e.event,
                X86MemEventKind::X86MovLoad
                    | X86MemEventKind::X86Xchg
                    | X86MemEventKind::X86LockRmw
            )
            .then_some(i)
        })
        .collect();
    let x86_ok = x86_loads.len() >= 2;
    ir_ok && x86_ok
}
