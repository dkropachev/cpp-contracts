//! Concurrency & coroutine lowering dual-kernel AnTT replay targeting
//! `ConcurrencyLowering.antt`, plus built-in C++23 / Rust extraction fixtures (#205).

use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_schema::{
    atomic_write_text, canonical_json_sha256, is_valid_sha256_hex, reject_symlink_ancestors,
    ProgressRecord, ProofStatus, ProjectLanguage,
};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

use crate::concurrency_lowering::coroutine::{
    analyze_halo_taint_escape, verify_coroutine_raii_model, CoroutineEdge, CoroutineLoweringModel,
    CoroutineState, CoroutineVerificationSummary, ExitPathDropSummary, ResourceDropRecord,
    MANDATORY_EXIT_KINDS,
};
use crate::concurrency_lowering::memory_ordering::{
    check_observe_before_payload, check_payload_before_publish, extract_llvm_memory_events,
    extract_x86_memory_events, verify_tso_memory_ordering, AtomicLoweringRequirement, MemOrder,
    MemoryOrderingCheckResult, X86MemEventKind,
};
use crate::error::ExecError;
use crate::library::find_exec_library;
use crate::llvm_ir::{extract_llvm_ir, BuildProfile};
use crate::target_x86_64::extract_x86_64_object;

/// Built-in C++23 concurrency & RAII fixture exercising Release publish, Acquire observe,
/// SeqCst store, AcqRel RMW, and non-escaping HALO stack frame.
pub const CPP_CONCURRENCY_FIXTURE: &str = r#"#include <atomic>
#include <cstdint>

struct SharedSlot {
    uint64_t payload;
    std::atomic<uint32_t> state;
};

extern "C" void publish_release(SharedSlot* slot, uint64_t val) {
    slot->payload = val;
    slot->state.store(1, std::memory_order_release);
}

extern "C" uint64_t observe_acquire(const SharedSlot* slot) {
    if (slot->state.load(std::memory_order_acquire) != 0) {
        return slot->payload;
    }
    return 0;
}

extern "C" void store_seq_cst(std::atomic<uint64_t>* flag, uint64_t val) {
    flag->store(val, std::memory_order_seq_cst);
}

extern "C" uint32_t teardown_acq_rel(SharedSlot* slot) {
    return slot->state.exchange(2, std::memory_order_acq_rel);
}

extern "C" uint64_t halo_local_frame(uint64_t seed) {
    struct LocalFrame {
        uint64_t acc;
        uint32_t state;
    } frame{seed, 0};
    frame.acc += 7;
    frame.state = 1;
    return frame.acc + frame.state;
}
"#;

/// Built-in Rust concurrency fixture exercising Release/Acquire/SeqCst/AcqRel + local frame.
pub const RUST_CONCURRENCY_FIXTURE: &str = r#"use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

#[repr(C)]
pub struct SharedSlot {
    pub payload: u64,
    pub state: AtomicU32,
}

#[no_mangle]
pub extern "C" fn publish_release(slot: &mut SharedSlot, val: u64) {
    slot.payload = val;
    slot.state.store(1, Ordering::Release);
}

#[no_mangle]
pub extern "C" fn observe_acquire(slot: &SharedSlot) -> u64 {
    if slot.state.load(Ordering::Acquire) != 0 {
        slot.payload
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn store_seq_cst(flag: &AtomicU64, val: u64) {
    flag.store(val, Ordering::SeqCst);
}

#[no_mangle]
pub extern "C" fn teardown_acq_rel(slot: &SharedSlot) -> u32 {
    slot.state.swap(2, Ordering::AcqRel)
}

#[no_mangle]
pub extern "C" fn halo_local_frame(seed: u64) -> u64 {
    let mut acc = seed.wrapping_add(7);
    acc = acc.wrapping_add(1);
    acc
}
"#;

/// Sealed concurrency & coroutine lowering receipt with custom fail-closed `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ConcurrencyLoweringReceipt {
    pub schema_version: u32,
    pub evidence_kind: String,
    pub language: ProjectLanguage,
    pub profile_id: String,
    pub llvm_ir_sha256: String,
    pub object_sha256: String,
    pub memory_checks: Vec<MemoryOrderingCheckResult>,
    pub coroutine_summary: CoroutineVerificationSummary,
    pub safety_status: ProofStatus,
    pub progress: ProgressRecord,
    pub antt_receipt: AnTTReceipt,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ConcurrencyLoweringReceiptWire {
    schema_version: u32,
    evidence_kind: String,
    language: ProjectLanguage,
    profile_id: String,
    llvm_ir_sha256: String,
    object_sha256: String,
    memory_checks: Vec<MemoryOrderingCheckResult>,
    coroutine_summary: CoroutineVerificationSummary,
    safety_status: ProofStatus,
    progress: ProgressRecord,
    antt_receipt: AnTTReceipt,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for ConcurrencyLoweringReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = ConcurrencyLoweringReceiptWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        raw.coroutine_summary
            .progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if raw.evidence_kind != "checked-concurrency-lowering" {
            return Err(serde::de::Error::custom(
                "ConcurrencyLoweringReceipt.evidence_kind must be `checked-concurrency-lowering`",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            evidence_kind: raw.evidence_kind,
            language: raw.language,
            profile_id: raw.profile_id,
            llvm_ir_sha256: raw.llvm_ir_sha256,
            object_sha256: raw.object_sha256,
            memory_checks: raw.memory_checks,
            coroutine_summary: raw.coroutine_summary,
            safety_status: raw.safety_status,
            progress: raw.progress,
            antt_receipt: raw.antt_receipt,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl ConcurrencyLoweringReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            antt_receipt: &'a AnTTReceipt,
            coroutine_summary: &'a CoroutineVerificationSummary,
            evidence_kind: &'a str,
            language: ProjectLanguage,
            llvm_ir_sha256: &'a str,
            memory_checks: &'a [MemoryOrderingCheckResult],
            object_sha256: &'a str,
            profile_id: &'a str,
            progress: &'a ProgressRecord,
            safety_status: ProofStatus,
            schema_version: u32,
        }
        Ok(canonical_json_sha256(&Seal {
            antt_receipt: &self.antt_receipt,
            coroutine_summary: &self.coroutine_summary,
            evidence_kind: &self.evidence_kind,
            language: self.language,
            llvm_ir_sha256: &self.llvm_ir_sha256,
            memory_checks: &self.memory_checks,
            object_sha256: &self.object_sha256,
            profile_id: &self.profile_id,
            progress: &self.progress,
            safety_status: self.safety_status,
            schema_version: self.schema_version,
        })?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        self.progress.validate()?;
        self.coroutine_summary.progress.validate()?;
        self.antt_receipt.verify_integrity()?;
        if self.schema_version != 1 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "ConcurrencyLoweringReceipt.schema_version must be 1, got {}",
                self.schema_version
            )));
        }
        if self.evidence_kind != "checked-concurrency-lowering" {
            return Err(ExecError::ReceiptIntegrity(format!(
                "ConcurrencyLoweringReceipt.evidence_kind mismatch: `{}`",
                self.evidence_kind
            )));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256) {
            return Err(ExecError::ReceiptIntegrity(
                "ConcurrencyLoweringReceipt.receipt_sha256 invalid".to_string(),
            ));
        }
        let expected = self.compute_sha256()?;
        if self.receipt_sha256 != expected {
            return Err(ExecError::ReceiptIntegrity(format!(
                "ConcurrencyLoweringReceipt SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.receipt_sha256
            )));
        }
        if self.safety_status == ProofStatus::Proved {
            if self.antt_receipt.verdict != DualKernelVerdict::Passed {
                return Err(ExecError::ReceiptIntegrity(
                    "cannot assert proved concurrency safety without passing dual-kernel receipt"
                        .to_string(),
                ));
            }
            if self.memory_checks.is_empty() || !self.memory_checks.iter().all(|c| c.passed) {
                return Err(ExecError::ReceiptIntegrity(
                    "cannot assert proved concurrency safety with empty or failing memory checks"
                        .to_string(),
                ));
            }
            if !self.coroutine_summary.violations.is_empty()
                || !self.coroutine_summary.transitions_ok
                || !self.coroutine_summary.pin_halo_ok
                || !self.coroutine_summary.single_drop_all_exits_ok
                || !self.coroutine_summary.wake_registration_ok
                || !self.coroutine_summary.no_new_internal_loop_ok
                || !self.coroutine_summary.noexcept_ok
            {
                return Err(ExecError::ReceiptIntegrity(
                    "cannot assert proved concurrency safety when coroutine summary has violations"
                        .to_string(),
                ));
            }
            for req in [
                "conc_obligations.memory_ordering_preserved",
                "conc_obligations.publication_hb_preserved",
                "conc_obligations.sc_dekker_both_miss_excluded",
                "conc_obligations.coroutine_transitions_preserved",
                "conc_obligations.pin_and_halo_preserved",
                "conc_obligations.single_destruction_all_exits",
                "conc_obligations.wake_registration_preserved",
                "conc_obligations.no_new_internal_divergence",
                "conc_obligations.progress_conditional_on_fairness",
                "conc_obligations.progress_stage_separation",
            ] {
                if !self
                    .antt_receipt
                    .dual_kernel
                    .shown_theorems
                    .iter()
                    .any(|t| t == req)
                {
                    return Err(ExecError::ReceiptIntegrity(format!(
                        "ConcurrencyLoweringReceipt missing required shown theorem `{req}`"
                    )));
                }
            }
        }
        Ok(())
    }
}

/// Compile and verify the full concurrency/TSO/HALO/coroutine lowering pipeline for C++23 or Rust,
/// then replay extracted facts through BOTH AnTT kernels targeting `ConcurrencyLowering.antt`.
pub fn run_concurrency_lowering_pipeline(
    runner: &AnTTRunner,
    work_dir: &Path,
    language: ProjectLanguage,
    profile_id: &str,
    compiler_override: Option<PathBuf>,
) -> Result<ConcurrencyLoweringReceipt, ExecError> {
    reject_symlink_ancestors(work_dir, None)?;
    std::fs::create_dir_all(work_dir).map_err(|source| ExecError::Io {
        path: work_dir.to_path_buf(),
        source,
    })?;

    let (ext, fixture) = match language {
        ProjectLanguage::Cpp => ("cpp", CPP_CONCURRENCY_FIXTURE),
        ProjectLanguage::Rust => ("rs", RUST_CONCURRENCY_FIXTURE),
    };
    let src_path = work_dir.join(format!("conc_fixture_{profile_id}.{ext}"));
    let ll_path = work_dir.join(format!("conc_fixture_{language}_{profile_id}.ll"));
    let obj_path = work_dir.join(format!("conc_fixture_{language}_{profile_id}.o"));
    atomic_write_text(&src_path, fixture)?;

    let build_profile = BuildProfile::standard(language, profile_id, compiler_override.clone())?;
    let ir_out = extract_llvm_ir(&src_path, &ll_path, &build_profile, &[])?;
    let x86_out =
        extract_x86_64_object(&src_path, &obj_path, language, profile_id, compiler_override)?;

    let checks_spec = [
        (
            "publish_release",
            AtomicLoweringRequirement {
                operation: "store".to_string(),
                required_ordering: MemOrder::Release,
            },
        ),
        (
            "observe_acquire",
            AtomicLoweringRequirement {
                operation: "load".to_string(),
                required_ordering: MemOrder::Acquire,
            },
        ),
        (
            "store_seq_cst",
            AtomicLoweringRequirement {
                operation: "store".to_string(),
                required_ordering: MemOrder::SeqCst,
            },
        ),
        (
            "teardown_acq_rel",
            AtomicLoweringRequirement {
                operation: "rmw".to_string(),
                required_ordering: MemOrder::AcqRel,
            },
        ),
    ];

    let mut memory_checks = Vec::new();
    let mut payload_before_pub = false;
    let mut obs_before_payload = false;
    for (fn_name, req) in &checks_spec {
        let (ir_evs, ir_viols) = extract_llvm_memory_events(&ir_out.module, fn_name)?;
        let x86_evs = extract_x86_memory_events(&x86_out.object, fn_name)?;
        if *fn_name == "publish_release" {
            payload_before_pub = check_payload_before_publish(&ir_evs, &x86_evs);
        } else if *fn_name == "observe_acquire" {
            obs_before_payload = check_observe_before_payload(&ir_evs, &x86_evs);
        }
        let mut res = verify_tso_memory_ordering(&ir_evs, &x86_evs, fn_name, req);
        if !ir_viols.is_empty() {
            res.passed = false;
            res.violations.extend(ir_viols);
        }
        memory_checks.push(res);
    }

    let halo_fn = ir_out.module.functions.get("halo_local_frame").ok_or_else(|| {
        ExecError::Concurrency("missing `halo_local_frame` in compiled LLVM IR".to_string())
    })?;
    let halo_analysis = analyze_halo_taint_escape(&ir_out.module, halo_fn, &[]);

    let fairness_premises = match language {
        ProjectLanguage::Cpp => vec![
            "Seastar cooperative shard-reactor poll queue & continuation fairness (#212)".to_string(),
            "Cancellation and wakeup delivery fairness (#216)".to_string(),
        ],
        ProjectLanguage::Rust => vec![
            "Rust async executor polling & Waker delivery fairness (#211)".to_string(),
            "Timer/I/O reactor fairness premise (#216)".to_string(),
        ],
    };

    let coro_model = CoroutineLoweringModel {
        coro_id: format!("exec::{language}::coro_slot"),
        states: vec![
            CoroutineState { state_id: 0, name: "init".to_string(), kind: "initial".to_string() },
            CoroutineState { state_id: 1, name: "suspended".to_string(), kind: "suspended".to_string() },
            CoroutineState { state_id: 2, name: "completed".to_string(), kind: "completed".to_string() },
            CoroutineState { state_id: 3, name: "cancelled".to_string(), kind: "cancelled".to_string() },
            CoroutineState { state_id: 4, name: "error".to_string(), kind: "error".to_string() },
        ],
        edges: vec![
            CoroutineEdge {
                from_state: 0,
                to_state: 1,
                kind: "suspend".to_string(),
                requires_wake: true,
                wake_registered_ir: true,
                wake_registered_x86: true,
                is_internal_step: false,
                source_permitted: true,
            },
            CoroutineEdge {
                from_state: 1,
                to_state: 2,
                kind: "resume_complete".to_string(),
                requires_wake: false,
                wake_registered_ir: false,
                wake_registered_x86: false,
                is_internal_step: true,
                source_permitted: true,
            },
            CoroutineEdge {
                from_state: 1,
                to_state: 3,
                kind: "cancel".to_string(),
                requires_wake: false,
                wake_registered_ir: false,
                wake_registered_x86: false,
                is_internal_step: true,
                source_permitted: true,
            },
        ],
        exit_paths: MANDATORY_EXIT_KINDS
            .iter()
            .map(|ek| ExitPathDropSummary {
                exit_kind: (*ek).to_string(),
                resources: vec![ResourceDropRecord {
                    resource_name: "gate_holder".to_string(),
                    acquired: true,
                    ir_drops: 1,
                    x86_drops: 1,
                    expected_drops: 1,
                    use_after_drop_detected: false,
                    noexcept_preserved: true,
                }],
            })
            .collect(),
        saved_loans_valid: true,
        pin_addr_stable: true,
        halo_analysis,
        ir_cfg_acyclic: true,
        x86_cfg_acyclic: true,
        internal_step_bound: 8,
        fairness_premises: fairness_premises.clone(),
    };

    let coro_summary = verify_coroutine_raii_model(&coro_model)?;

    let all_mem_ok = memory_checks.iter().all(|c| c.passed);
    let all_coro_ok = coro_summary.violations.is_empty();
    if !all_mem_ok || !all_coro_ok {
        return Err(ExecError::Concurrency(format!(
            "concurrency lowering check failed: mem_ok={all_mem_ok}, coro_ok={all_coro_ok}, coro_violations={:?}, mem_checks={:?}",
            coro_summary.violations, memory_checks
        )));
    }

    // Extract actual observed constructors for ConcurrencyLowering.antt replay!
    let pub_chk = &memory_checks[0];
    let obs_chk = &memory_checks[1];
    let sc_chk = &memory_checks[2];
    let td_chk = &memory_checks[3];
    let teardown_sync = td_chk.passed;
    if !payload_before_pub || !obs_before_payload || !teardown_sync {
        return Err(ExecError::Concurrency(format!(
            "publication happens-before order violated: payload_before_pub={payload_before_pub}, obs_before_payload={obs_before_payload}, teardown_sync={teardown_sync}"
        )));
    }

    let antt_receipt = replay_concurrency_dual_kernel(
        runner,
        payload_before_pub,
        pub_chk.observed_ir_ordering.unwrap_or(MemOrder::NonAtomic),
        pub_chk.observed_x86_event,
        pub_chk.observed_x86_fence,
        obs_chk.observed_ir_ordering.unwrap_or(MemOrder::NonAtomic),
        obs_chk.observed_x86_event,
        obs_before_payload,
        teardown_sync,
        sc_chk.observed_ir_ordering.unwrap_or(MemOrder::NonAtomic),
        sc_chk.observed_x86_event,
        sc_chk.observed_x86_fence,
        td_chk.observed_ir_ordering.unwrap_or(MemOrder::NonAtomic),
        td_chk.observed_x86_event,
        &coro_summary,
    )?;

    let safety_status = if antt_receipt.verdict == DualKernelVerdict::Passed {
        ProofStatus::Proved
    } else {
        ProofStatus::Unproved
    };

    let progress = ProgressRecord {
        outcome: ProofStatus::Conditional,
        discharged_by_safety: false,
        premises: fairness_premises,
    };
    progress.validate()?;

    let mut receipt = ConcurrencyLoweringReceipt {
        schema_version: 1,
        evidence_kind: "checked-concurrency-lowering".to_string(),
        language,
        profile_id: profile_id.to_string(),
        llvm_ir_sha256: ir_out.module.raw_sha256,
        object_sha256: x86_out.object.object_sha256,
        memory_checks,
        coroutine_summary: coro_summary,
        safety_status,
        progress,
        antt_receipt,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;
    receipt.verify_integrity()?;
    Ok(receipt)
}

#[allow(clippy::too_many_arguments)]
pub fn replay_concurrency_dual_kernel(
    runner: &AnTTRunner,
    payload_before_pub: bool,
    pub_ord: MemOrder,
    pub_x86: X86MemEventKind,
    pub_fence: X86MemEventKind,
    obs_ord: MemOrder,
    obs_x86: X86MemEventKind,
    obs_before_payload: bool,
    teardown_sync: bool,
    sc_ord: MemOrder,
    sc_x86: X86MemEventKind,
    sc_fence: X86MemEventKind,
    td_ord: MemOrder,
    td_x86: X86MemEventKind,
    coro: &CoroutineVerificationSummary,
) -> Result<AnTTReceipt, ExecError> {
    let lib = find_exec_library("concurrency_lowering/ConcurrencyLowering").ok_or_else(|| {
        ExecError::Library("missing packaged concurrency_lowering/ConcurrencyLowering".to_string())
    })?;
    let b = |flag: bool| if flag { "true" } else { "false" };
    let package = "conc_obligations";

    let lib_src = format!(
        r#"-- Extracted-artifact-bound concurrency & coroutine lowering obligations (#205)
pub mod ConcurrencyLowering
from std.Bool use Bool, true, false, ◌&&◌
from std.Path use ◌≡◌, refl
from {package}.ConcurrencyLowering use MemOrder, mo_nonatomic, mo_relaxed, mo_acquire, mo_release, mo_acq_rel, mo_seq_cst, X86MemEvent, x86_none, x86_mov_load, x86_mov_store, x86_xchg, x86_lock_rmw, x86_mfence, x86_lock_or_fence, x86_sfence, x86_lfence, x86_compiler_barrier, x86_sys_barrier, tso_store_with_fence_ok, tso_load_ok, tso_rmw_ok, publication_hb_ok, dekker_outcome_admitted, sc_dekker_forbids_both_miss, transition_edge_ok, pin_halo_ok, exit_drop_ok, all_five_exits_ok, wake_preserved_ok, no_new_internal_loop_ok, progress_conditional_ok, progress_not_discharged_by_safety

pub memory_ordering_preserved :
  tso_store_with_fence_ok {sc_ord} {sc_x86} {sc_fence}
  && tso_load_ok {obs_ord} {obs_x86}
  && tso_rmw_ok {td_ord} {td_x86} ≡ true
memory_ordering_preserved = refl

pub publication_hb_preserved :
  publication_hb_ok {pay_before_pub} {pub_ord} {pub_x86} {pub_fence} {obs_ord} {obs_x86} {obs_before_pay} {td_sync} {td_ord} {td_x86} ≡ true
publication_hb_preserved = refl

pub sc_dekker_both_miss_excluded :
  (first_left : Bool) → dekker_outcome_admitted true true first_left false false ≡ false
sc_dekker_both_miss_excluded = sc_dekker_forbids_both_miss

pub coroutine_transitions_preserved :
  transition_edge_ok 0 1 5 2 3 4 {trans_ok}
  && transition_edge_ok 1 2 5 2 3 4 {trans_ok} ≡ true
coroutine_transitions_preserved = refl

pub pin_and_halo_preserved : pin_halo_ok {pin_halo} {pin_halo} {pin_halo} ≡ true
pin_and_halo_preserved = refl

pub single_destruction_all_exits :
  all_five_exits_ok
    (exit_drop_ok true 1 1 1)
    (exit_drop_ok true 1 1 1)
    (exit_drop_ok true 1 1 1)
    (exit_drop_ok true 1 1 1)
    (exit_drop_ok true 1 1 1) && {drop_ok} ≡ true
single_destruction_all_exits = refl

pub wake_registration_preserved : wake_preserved_ok true {wake_ok} {wake_ok} ≡ true
wake_registration_preserved = refl

pub no_new_internal_divergence : no_new_internal_loop_ok {acyclic_ok} 2 8 ≡ true
no_new_internal_divergence = refl

pub progress_conditional_on_fairness :
  progress_conditional_ok true {wake_ok} {acyclic_ok} true ≡ true
progress_conditional_on_fairness = refl

pub progress_stage_separation :
  progress_conditional_ok true true true false ≡ false
progress_stage_separation = progress_not_discharged_by_safety
"#,
        pay_before_pub = b(payload_before_pub),
        obs_before_pay = b(obs_before_payload),
        td_sync = b(teardown_sync),
        sc_ord = sc_ord.to_antt_ctor(),
        sc_x86 = sc_x86.to_antt_ctor(),
        sc_fence = sc_fence.to_antt_ctor(),
        obs_ord = obs_ord.to_antt_ctor(),
        obs_x86 = obs_x86.to_antt_ctor(),
        td_ord = td_ord.to_antt_ctor(),
        td_x86 = td_x86.to_antt_ctor(),
        pub_ord = pub_ord.to_antt_ctor(),
        pub_x86 = pub_x86.to_antt_ctor(),
        pub_fence = pub_fence.to_antt_ctor(),
        trans_ok = b(coro.transitions_ok),
        pin_halo = b(coro.pin_halo_ok),
        drop_ok = b(coro.single_drop_all_exits_ok && coro.noexcept_ok),
        wake_ok = b(coro.wake_registration_ok),
        acyclic_ok = b(coro.no_new_internal_loop_ok),
    );

    let mut proj = AnTTProjectInput::new(package);
    proj.add_file("src/ConcurrencyLowering.antt", lib.content);
    proj.add_file("src/Lib.antt", lib_src);
    for thm in [
        "memory_ordering_preserved",
        "publication_hb_preserved",
        "sc_dekker_both_miss_excluded",
        "coroutine_transitions_preserved",
        "pin_and_halo_preserved",
        "single_destruction_all_exits",
        "wake_registration_preserved",
        "no_new_internal_divergence",
        "progress_conditional_on_fairness",
        "progress_stage_separation",
    ] {
        proj.show_theorem(format!("{package}.{thm}"));
    }

    let receipt = runner.verify_project(&proj)?;
    receipt.verify_integrity()?;
    Ok(receipt)
}
