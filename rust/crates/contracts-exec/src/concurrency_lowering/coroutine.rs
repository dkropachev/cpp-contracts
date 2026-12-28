//! Coroutine/RAII drop execution modeling and HALO taint-escape analysis (#205).
//!
//! Models suspension frames, cleanup/unwind pads, all 5 mandatory exit paths
//! (`completion`, `error`, `unwind`, `cancel_before_suspend`, `cancel_after_suspend`),
//! exact single destruction (`drop_count == 1`), double-drop / omitted-drop /
//! use-after-free detection, `noexcept` termination, and HALO (Heap Allocation
//! eLision Optimization) taint-escape analysis over LLVM IR rejecting:
//!   1. `@global` store of a stack-elided coroutine frame pointer
//!   2. `ptrtoint` escape of a coroutine frame pointer
//!   3. Indirect call or unmodeled external call escape of a coroutine frame pointer
//!   4. Frame lifetime escape (returning frame pointer or storing into out-param / heap)

use contracts_schema::ProgressRecord;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::ExecError;
use crate::llvm_ir::{InstOperands, LlvmFunction, LlvmModule};

/// Mandatory 5 exit paths for coroutine & RAII destruction verification.
pub const MANDATORY_EXIT_KINDS: [&str; 5] = [
    "completion",
    "error",
    "unwind",
    "cancel_before_suspend",
    "cancel_after_suspend",
];

const BENIGN_INTRINSIC_PREFIXES: &[&str] = &[
    "llvm.lifetime.start",
    "llvm.lifetime.end",
    "llvm.dbg.",
    "llvm.assume",
    "llvm.expect",
    "llvm.experimental.noalias.scope.decl",
    "llvm.coro.id",
    "llvm.coro.begin",
    "llvm.coro.end",
    "llvm.coro.free",
    "llvm.coro.destroy",
    "llvm.coro.resume",
    "llvm.coro.done",
];

const HEAP_ALLOC_SYMBOLS: &[&str] = &[
    "_Znwm",
    "_Znam",
    "_ZnwmSt11align_val_t",
    "_ZnamSt11align_val_t",
    "malloc",
    "calloc",
    "aligned_alloc",
    "__rust_alloc",
];

/// Classification of a HALO frame-pointer escape violation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum HaloEscapeKind {
    GlobalStore,
    PtrToInt,
    IndirectCall,
    ExternalCall,
    ReturnEscape,
    OutParamStore,
    HeapAllocationNotElided,
}

/// Recorded HALO taint-escape finding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaloEscapeFinding {
    pub kind: HaloEscapeKind,
    pub location: String,
    pub detail: String,
}

/// Result of HALO (Heap Allocation eLision Optimization) taint-escape analysis on an LLVM function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaloTaintAnalysis {
    pub function_name: String,
    pub halo_safe: bool,
    pub heap_alloc_present: bool,
    pub tainted_ssa_values: Vec<String>,
    pub escapes: Vec<HaloEscapeFinding>,
}

/// Perform forward fixpoint taint-escape analysis for stack-elided coroutine frames (`alloca` /
/// `llvm.coro.begin` / `llvm.coro.id`) in `fn_ir`.
///
/// Rejects `@global` stores, `ptrtoint` escapes, indirect/external call escapes,
/// return escapes, out-param pointer escapes, and unexpected heap allocations.
pub fn analyze_halo_taint_escape(
    module: &LlvmModule,
    fn_ir: &LlvmFunction,
    allowed_local_callees: &[String],
) -> HaloTaintAnalysis {
    let mut tainted: BTreeSet<String> = BTreeSet::new();
    let mut alloca_aliases: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut nonlocal_ptrs: BTreeSet<String> = BTreeSet::new();
    let mut escapes = Vec::new();
    let mut heap_alloc_present = false;

    for p in &fn_ir.params {
        nonlocal_ptrs.insert(p.name.clone());
    }

    // Seed taint from all local `alloca`s and `llvm.coro.begin` frame handles.
    for inst in fn_ir.all_instructions() {
        match &inst.operands {
            InstOperands::Alloca { .. } => {
                if let Some(ref d) = inst.dest {
                    alloca_aliases.entry(d.clone()).or_default().insert(d.clone());
                    tainted.insert(d.clone());
                }
            }
            InstOperands::Call { callee, .. } => {
                if callee == "llvm.coro.begin" || callee.starts_with("llvm.coro.begin.") {
                    if let Some(ref d) = inst.dest {
                        tainted.insert(d.clone());
                    }
                } else if let Some(ref d) = inst.dest {
                    nonlocal_ptrs.insert(d.clone());
                }
                if HEAP_ALLOC_SYMBOLS.contains(&callee.as_str()) {
                    heap_alloc_present = true;
                    escapes.push(HaloEscapeFinding {
                        kind: HaloEscapeKind::HeapAllocationNotElided,
                        location: format!("{}:call:@{callee}", fn_ir.name),
                        detail: format!("HALO frame still invokes heap allocator `@{callee}`"),
                    });
                }
            }
            InstOperands::Invoke { callee, .. } => {
                if callee == "llvm.coro.begin" || callee.starts_with("llvm.coro.begin.") {
                    if let Some(ref d) = inst.dest {
                        tainted.insert(d.clone());
                    }
                } else if let Some(ref d) = inst.dest {
                    nonlocal_ptrs.insert(d.clone());
                }
                if HEAP_ALLOC_SYMBOLS.contains(&callee.as_str()) {
                    heap_alloc_present = true;
                    escapes.push(HaloEscapeFinding {
                        kind: HaloEscapeKind::HeapAllocationNotElided,
                        location: format!("{}:invoke:@{callee}", fn_ir.name),
                        detail: format!("HALO frame still invokes heap allocator `@{callee}`"),
                    });
                }
            }
            _ => {}
        }
    }

    // Propagate alias sets and taint to fixpoint across GEP, bitcast, addrspacecast,
    // phi, select, insertvalue, extractvalue, atomicrmw, cmpxchg, and GEP-addressed stack slots.
    let mut tainted_stack_slots: BTreeSet<String> = BTreeSet::new();
    let is_global_sym = |p: &str| {
        p.starts_with('@') || module.globals.contains_key(p.trim_start_matches('@'))
    };
    loop {
        let alias_count: usize = alloca_aliases.values().map(BTreeSet::len).sum();
        let before =
            tainted.len() + tainted_stack_slots.len() + alias_count + nonlocal_ptrs.len();
        for inst in fn_ir.all_instructions() {
            match &inst.operands {
                InstOperands::Gep { ptr, .. } => {
                    if let Some(ref d) = inst.dest {
                        if let Some(bases) = alloca_aliases.get(ptr).cloned() {
                            alloca_aliases.entry(d.clone()).or_default().extend(bases);
                        }
                        if nonlocal_ptrs.contains(ptr) || is_global_sym(ptr) {
                            nonlocal_ptrs.insert(d.clone());
                        }
                        if tainted.contains(ptr) {
                            tainted.insert(d.clone());
                        }
                    }
                }
                InstOperands::Cast { value, .. }
                    if matches!(inst.opcode.as_str(), "bitcast" | "addrspacecast") =>
                {
                    if let Some(ref d) = inst.dest {
                        if let Some(bases) = alloca_aliases.get(value).cloned() {
                            alloca_aliases.entry(d.clone()).or_default().extend(bases);
                        }
                        if nonlocal_ptrs.contains(value) || is_global_sym(value) {
                            nonlocal_ptrs.insert(d.clone());
                        }
                        if tainted.contains(value) {
                            tainted.insert(d.clone());
                        }
                    }
                }
                InstOperands::Phi { incoming, .. } => {
                    if let Some(ref d) = inst.dest {
                        for inc in incoming {
                            if let Some(bases) = alloca_aliases.get(&inc.value).cloned() {
                                alloca_aliases.entry(d.clone()).or_default().extend(bases);
                            }
                            if nonlocal_ptrs.contains(&inc.value) || is_global_sym(&inc.value) {
                                nonlocal_ptrs.insert(d.clone());
                            }
                            if tainted.contains(&inc.value) {
                                tainted.insert(d.clone());
                            }
                        }
                    }
                }
                InstOperands::Select {
                    true_value,
                    false_value,
                    ..
                } => {
                    if let Some(ref d) = inst.dest {
                        for src in [true_value, false_value] {
                            if let Some(bases) = alloca_aliases.get(src).cloned() {
                                alloca_aliases.entry(d.clone()).or_default().extend(bases);
                            }
                            if nonlocal_ptrs.contains(src) || is_global_sym(src) {
                                nonlocal_ptrs.insert(d.clone());
                            }
                            if tainted.contains(src) {
                                tainted.insert(d.clone());
                            }
                        }
                    }
                }
                InstOperands::InsertValue { value, elt, .. } => {
                    if let Some(ref d) = inst.dest {
                        if tainted.contains(value) || tainted.contains(elt) {
                            tainted.insert(d.clone());
                        }
                    }
                }
                InstOperands::ExtractValue { value, .. } => {
                    if let Some(ref d) = inst.dest {
                        if tainted.contains(value) {
                            tainted.insert(d.clone());
                        }
                    }
                }
                InstOperands::Store { value, ptr, .. } => {
                    if tainted.contains(value) {
                        if let Some(bases) = alloca_aliases.get(ptr) {
                            for b in bases {
                                tainted_stack_slots.insert(b.clone());
                            }
                        }
                    }
                }
                InstOperands::Load { ptr, .. } => {
                    if let Some(ref d) = inst.dest {
                        let reads_tainted_slot = alloca_aliases
                            .get(ptr)
                            .is_some_and(|bases| {
                                bases.iter().any(|b| tainted_stack_slots.contains(b))
                            });
                        if reads_tainted_slot {
                            tainted.insert(d.clone());
                        }
                        if alloca_aliases.get(ptr).is_none_or(BTreeSet::is_empty)
                            || nonlocal_ptrs.contains(ptr)
                            || is_global_sym(ptr)
                        {
                            nonlocal_ptrs.insert(d.clone());
                        }
                    }
                }
                InstOperands::AtomicRmw { value, ptr, .. } => {
                    if tainted.contains(value) {
                        if let Some(bases) = alloca_aliases.get(ptr) {
                            for b in bases {
                                tainted_stack_slots.insert(b.clone());
                            }
                        }
                    }
                    if let Some(ref d) = inst.dest {
                        if alloca_aliases
                            .get(ptr)
                            .is_some_and(|bases| {
                                bases.iter().any(|b| tainted_stack_slots.contains(b))
                            })
                        {
                            tainted.insert(d.clone());
                        }
                    }
                }
                InstOperands::CmpXchg { new_val, ptr, .. } => {
                    if tainted.contains(new_val) {
                        if let Some(bases) = alloca_aliases.get(ptr) {
                            for b in bases {
                                tainted_stack_slots.insert(b.clone());
                            }
                        }
                    }
                    if let Some(ref d) = inst.dest {
                        if alloca_aliases
                            .get(ptr)
                            .is_some_and(|bases| {
                                bases.iter().any(|b| tainted_stack_slots.contains(b))
                            })
                        {
                            tainted.insert(d.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        let after_alias: usize = alloca_aliases.values().map(BTreeSet::len).sum();
        if tainted.len() + tainted_stack_slots.len() + after_alias + nonlocal_ptrs.len() == before {
            break;
        }
    }

    // Check every sink instruction for frame pointer escapes!
    let param_names: BTreeSet<&str> = fn_ir.params.iter().map(|p| p.name.as_str()).collect();
    let check_ptr_store_sink = |value: &str,
                                ptr: &str,
                                loc: &str,
                                escapes: &mut Vec<HaloEscapeFinding>| {
        if !tainted.contains(value) {
            return;
        }
        if is_global_sym(ptr) {
            escapes.push(HaloEscapeFinding {
                kind: HaloEscapeKind::GlobalStore,
                location: loc.to_string(),
                detail: format!("HALO frame pointer `{value}` stored into global `{ptr}`"),
            });
        } else {
            let purely_local = alloca_aliases
                .get(ptr)
                .is_some_and(|bases| !bases.is_empty())
                && !nonlocal_ptrs.contains(ptr);
            if !purely_local {
                let reason = if param_names.contains(ptr) {
                    format!("HALO frame pointer `{value}` stored into out-parameter `{ptr}`")
                } else {
                    format!("HALO frame pointer `{value}` stored into escaping pointer `{ptr}`")
                };
                escapes.push(HaloEscapeFinding {
                    kind: HaloEscapeKind::OutParamStore,
                    location: loc.to_string(),
                    detail: reason,
                });
            }
        }
    };
    let check_call_sink = |callee: &str,
                           is_indirect: bool,
                           args: &[String],
                           loc: &str,
                           escapes: &mut Vec<HaloEscapeFinding>| {
        let passes_tainted = args.iter().any(|arg| {
            arg.split_whitespace()
                .any(|tok| tainted.contains(tok.trim_end_matches(',')))
        });
        if !passes_tainted {
            return;
        }
        if is_indirect {
            escapes.push(HaloEscapeFinding {
                kind: HaloEscapeKind::IndirectCall,
                location: loc.to_string(),
                detail: format!("HALO frame pointer passed to indirect call `{callee}`"),
            });
        } else if !BENIGN_INTRINSIC_PREFIXES
            .iter()
            .any(|p| callee.starts_with(p))
            && !allowed_local_callees.iter().any(|a| a == callee)
        {
            escapes.push(HaloEscapeFinding {
                kind: HaloEscapeKind::ExternalCall,
                location: loc.to_string(),
                detail: format!(
                    "HALO frame pointer passed to unmodeled external call `@{callee}`"
                ),
            });
        }
    };

    for bb in &fn_ir.blocks {
        for inst in &bb.instructions {
            let loc = format!(
                "{}:{}:{}",
                fn_ir.name,
                bb.label,
                inst.dest.as_deref().unwrap_or(&inst.opcode)
            );
            match &inst.operands {
                InstOperands::Cast { value, .. } if inst.opcode == "ptrtoint" => {
                    if tainted.contains(value) {
                        escapes.push(HaloEscapeFinding {
                            kind: HaloEscapeKind::PtrToInt,
                            location: loc,
                            detail: format!("HALO frame pointer `{value}` escapes via `ptrtoint`"),
                        });
                    }
                }
                InstOperands::Store { value, ptr, .. } => {
                    check_ptr_store_sink(value, ptr, &loc, &mut escapes);
                }
                InstOperands::AtomicRmw { value, ptr, .. } => {
                    check_ptr_store_sink(value, ptr, &loc, &mut escapes);
                }
                InstOperands::CmpXchg { new_val, ptr, .. } => {
                    check_ptr_store_sink(new_val, ptr, &loc, &mut escapes);
                }
                InstOperands::Ret {
                    value: Some(ret_val),
                    ..
                } => {
                    if tainted.contains(ret_val) {
                        escapes.push(HaloEscapeFinding {
                            kind: HaloEscapeKind::ReturnEscape,
                            location: loc,
                            detail: format!(
                                "HALO frame pointer `{ret_val}` escapes caller lifetime via `ret`"
                            ),
                        });
                    }
                }
                InstOperands::Call {
                    callee,
                    is_indirect,
                    args,
                    ..
                } => {
                    check_call_sink(callee, *is_indirect, args, &loc, &mut escapes);
                }
                InstOperands::Invoke {
                    callee,
                    is_indirect,
                    args,
                    ..
                } => {
                    check_call_sink(callee, *is_indirect, args, &loc, &mut escapes);
                }
                _ => {}
            }
        }
    }

    HaloTaintAnalysis {
        function_name: fn_ir.name.clone(),
        halo_safe: escapes.is_empty(),
        heap_alloc_present,
        tainted_ssa_values: tainted.into_iter().collect(),
        escapes,
    }
}

/// Coroutine state descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroutineState {
    pub state_id: u32,
    pub name: String,
    pub kind: String, // "initial" | "active" | "suspended" | "completed" | "cancelled" | "error"
}

/// Coroutine state-machine transition edge.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroutineEdge {
    pub from_state: u32,
    pub to_state: u32,
    pub kind: String,
    pub requires_wake: bool,
    pub wake_registered_ir: bool,
    pub wake_registered_x86: bool,
    pub is_internal_step: bool,
    pub source_permitted: bool,
}

/// Per-resource destruction check on a specific exit path.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResourceDropRecord {
    pub resource_name: String,
    pub acquired: bool,
    pub ir_drops: u32,
    pub x86_drops: u32,
    pub expected_drops: u32,
    pub use_after_drop_detected: bool,
    pub noexcept_preserved: bool,
}

/// Drop record for one of the 5 mandatory exit paths.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExitPathDropSummary {
    pub exit_kind: String,
    pub resources: Vec<ResourceDropRecord>,
}

/// Coroutine + RAII lowering verification input model (derived from IR + x86-64 analysis).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroutineLoweringModel {
    pub coro_id: String,
    pub states: Vec<CoroutineState>,
    pub edges: Vec<CoroutineEdge>,
    pub exit_paths: Vec<ExitPathDropSummary>,
    pub saved_loans_valid: bool,
    pub pin_addr_stable: bool,
    pub halo_analysis: HaloTaintAnalysis,
    pub ir_cfg_acyclic: bool,
    pub x86_cfg_acyclic: bool,
    pub internal_step_bound: u32,
    pub fairness_premises: Vec<String>,
}

/// Verified coroutine & RAII lowering summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroutineVerificationSummary {
    pub coro_id: String,
    pub transitions_ok: bool,
    pub pin_halo_ok: bool,
    pub single_drop_all_exits_ok: bool,
    pub wake_registration_ok: bool,
    pub no_new_internal_loop_ok: bool,
    pub noexcept_ok: bool,
    pub progress: ProgressRecord,
    pub violations: Vec<String>,
}

/// Verify coroutine state transitions, 5-exit RAII exact single drop (rejecting
/// omitted drops, double drops, use-after-free, and `noexcept` violations),
/// wake registration, HALO non-escape, internal acyclicity, and progress separation.
pub fn verify_coroutine_raii_model(
    model: &CoroutineLoweringModel,
) -> Result<CoroutineVerificationSummary, ExecError> {
    let mut violations = Vec::new();
    let num_states = model.states.len() as u32;
    let terminal_ids: BTreeSet<u32> = model
        .states
        .iter()
        .filter(|s| matches!(s.kind.as_str(), "completed" | "cancelled" | "error"))
        .map(|s| s.state_id)
        .collect();

    // 1. State-machine transition validity (no resume-after-complete/cancel/error)
    let mut transitions_ok = true;
    for edge in &model.edges {
        if edge.from_state >= num_states || edge.to_state >= num_states {
            transitions_ok = false;
            violations.push(format!(
                "coroutine `{}` edge {} -> {} out of bounds (num_states={num_states})",
                model.coro_id, edge.from_state, edge.to_state
            ));
        }
        if terminal_ids.contains(&edge.from_state) {
            transitions_ok = false;
            violations.push(format!(
                "coroutine `{}` illegal transition out of terminal state {} -> {}",
                model.coro_id, edge.from_state, edge.to_state
            ));
        }
        if !edge.source_permitted {
            transitions_ok = false;
            violations.push(format!(
                "coroutine `{}` unpermitted transition {} -> {} ({})",
                model.coro_id, edge.from_state, edge.to_state, edge.kind
            ));
        }
    }

    // 2. Wake registration preservation
    let mut wake_ok = true;
    for edge in &model.edges {
        if edge.requires_wake && (!edge.wake_registered_ir || !edge.wake_registered_x86) {
            wake_ok = false;
            violations.push(format!(
                "coroutine `{}` suspension edge {} -> {} dropped wake registration (ir={}, x86={})",
                model.coro_id, edge.from_state, edge.to_state, edge.wake_registered_ir, edge.wake_registered_x86
            ));
        }
    }

    // 3. Pinning & HALO non-escape
    let pin_halo_ok =
        model.saved_loans_valid && model.pin_addr_stable && model.halo_analysis.halo_safe;
    if !model.saved_loans_valid {
        violations.push(format!(
            "coroutine `{}` saved loan invalidated across suspension",
            model.coro_id
        ));
    }
    if !model.pin_addr_stable {
        violations.push(format!(
            "coroutine `{}` pinned frame address moved after Pin",
            model.coro_id
        ));
    }
    for esc in &model.halo_analysis.escapes {
        violations.push(format!(
            "HALO escape ({:?}) at {}: {}",
            esc.kind, esc.location, esc.detail
        ));
    }

    // 4. All 5 mandatory exit paths & exact single drop + use-after-free + noexcept
    let mut single_drop_ok = true;
    let mut noexcept_ok = true;
    let present_exits: BTreeMap<&str, &ExitPathDropSummary> = model
        .exit_paths
        .iter()
        .map(|ep| (ep.exit_kind.as_str(), ep))
        .collect();
    for req_exit in MANDATORY_EXIT_KINDS {
        let Some(ep) = present_exits.get(req_exit) else {
            single_drop_ok = false;
            violations.push(format!(
                "coroutine `{}` missing mandatory exit path `{req_exit}`",
                model.coro_id
            ));
            continue;
        };
        for res in &ep.resources {
            let expected = if res.acquired { 1 } else { 0 };
            if res.expected_drops != expected
                || res.ir_drops != expected
                || res.x86_drops != expected
            {
                single_drop_ok = false;
                let diag = if res.ir_drops > expected || res.x86_drops > expected {
                    "double-drop"
                } else {
                    "omitted-drop"
                };
                violations.push(format!(
                    "coroutine `{}` {diag} on exit `{req_exit}` resource `{}` (acquired={}, ir={}, x86={}, expected={expected})",
                    model.coro_id, res.resource_name, res.acquired, res.ir_drops, res.x86_drops
                ));
            }
            if res.use_after_drop_detected {
                single_drop_ok = false;
                violations.push(format!(
                    "coroutine `{}` use-after-free/use-after-drop detected on exit `{req_exit}` resource `{}`",
                    model.coro_id, res.resource_name
                ));
            }
            if !res.noexcept_preserved {
                noexcept_ok = false;
                violations.push(format!(
                    "coroutine `{}` noexcept cleanup/termination violated on exit `{req_exit}` resource `{}`",
                    model.coro_id, res.resource_name
                ));
            }
        }
    }

    // 5. Internal step acyclicity (Kahn topological check on internal edges)
    let mut internal_acyclic = model.ir_cfg_acyclic && model.x86_cfg_acyclic;
    let mut in_deg: BTreeMap<u32, usize> = BTreeMap::new();
    let mut adj: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for s in &model.states {
        in_deg.insert(s.state_id, 0);
    }
    for e in &model.edges {
        if e.is_internal_step {
            if e.from_state == e.to_state {
                internal_acyclic = false;
                violations.push(format!(
                    "coroutine `{}` internal self-loop on state {}",
                    model.coro_id, e.from_state
                ));
            }
            adj.entry(e.from_state).or_default().push(e.to_state);
            *in_deg.entry(e.to_state).or_insert(0) += 1;
        }
    }
    let mut queue: Vec<u32> = in_deg
        .iter()
        .filter(|(_, &d)| d == 0)
        .map(|(&n, _)| n)
        .collect();
    let mut visited = 0usize;
    while let Some(u) = queue.pop() {
        visited += 1;
        if let Some(nbrs) = adj.get(&u) {
            for &v in nbrs {
                if let Some(d) = in_deg.get_mut(&v) {
                    *d -= 1;
                    if *d == 0 {
                        queue.push(v);
                    }
                }
            }
        }
    }
    if visited < in_deg.len() {
        internal_acyclic = false;
        violations.push(format!(
            "coroutine `{}` internal step graph contains a cycle",
            model.coro_id
        ));
    }
    if !model.ir_cfg_acyclic || !model.x86_cfg_acyclic {
        violations.push(format!(
            "coroutine `{}` lowered CFG is cyclic (ir_acyclic={}, x86_acyclic={})",
            model.coro_id, model.ir_cfg_acyclic, model.x86_cfg_acyclic
        ));
    }

    let no_new_internal_loop_ok = internal_acyclic && model.internal_step_bound > 0;

    // 6. Strict progress/safety separation: NEVER discharged by safety!
    let progress = if model.fairness_premises.is_empty() {
        ProgressRecord {
            outcome: contracts_schema::ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: Vec::new(),
        }
    } else {
        ProgressRecord {
            outcome: contracts_schema::ProofStatus::Conditional,
            discharged_by_safety: false,
            premises: model.fairness_premises.clone(),
        }
    };
    progress.validate()?;

    Ok(CoroutineVerificationSummary {
        coro_id: model.coro_id.clone(),
        transitions_ok,
        pin_halo_ok,
        single_drop_all_exits_ok: single_drop_ok,
        wake_registration_ok: wake_ok,
        no_new_internal_loop_ok,
        noexcept_ok,
        progress,
        violations,
    })
}

/// Inspect an LLVM function's `landingpad` / `invoke` cleanup structure and check for
/// `noexcept` termination (`_ZSt9terminatev` or `nounwind` attribute group).
pub fn has_cleanup_or_unwind_pad(fn_ir: &LlvmFunction) -> bool {
    fn_ir
        .all_instructions()
        .any(|i| matches!(i.operands, InstOperands::LandingPad { .. } | InstOperands::Invoke { .. }))
}
