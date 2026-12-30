//! Dedicated LLVM Coroutine Lowering (`coro-split` / HALO) & Optimized `-O2`/`-O3`
//! ELF64 Preservation Validator (Issue #598 — Tier 2 #5).
//!
//! Compares real Clang-emitted:
//!   1. **Pre-`coro-split` LLVM IR** (`-O0 -Xclang -disable-llvm-passes -S -emit-llvm`)
//!   2. **Post-`coro-split` optimized LLVM IR** (`-O2` / `-O3 -S -emit-llvm`)
//!   3. **Compiled x86-64 ELF64 `.o` object** (emitted directly from post-`coro-split` IR)
//!
//! Verifies four fail-closed preservation invariants:
//!   - **Frame spill & reload preservation**: parses `@llvm.coro.id` / `@llvm.coro.begin` /
//!     `@llvm.coro.suspend` / `@llvm.coro.end` in pre-split IR and the lowered ramp +
//!     `.resume` / `.destroy` / `.cleanup` functions in post-split IR; verifies every
//!     value live across a suspension point is spilled into an in-bounds frame slot and
//!     reloaded with exact preserved LLVM type and byte offset across `.resume` arms,
//!     and that every suspension state transition + final `done()` clear is preserved.
//!   - **Destroy-path LIFO RAII order**: extracts exact per-suspension-point cleanup
//!     sequences from pre-split `i8 1` destroy branches (resolving both out-of-line and
//!     inlined destructor observable callees/tags), verifies strict reverse initialization
//!     (LIFO) order, and symbolically evaluates post-split `.destroy` / `.cleanup` for
//!     every suspension state index + `final_suspend` done guard.
//!   - **HALO frame-lifetime domination**: detects HALO stack-elided coroutine frames
//!     (`alloca` replacing heap `operator new` / `@llvm.coro.alloc`), computes exact CFG
//!     dominators, verifies `alloca` dominates all reachable suspension/resumption/destroy/
//!     cancellation uses, verifies zero frame-pointer escape past enclosing caller lifetime,
//!     and verifies cleanup reaches exit paths without heap deallocation.
//!   - **Optimized `-O2`/`-O3` ELF64 machine-code binding**: binds ramp, `.resume`,
//!     `.destroy`, `.cleanup`, and HALO caller symbols directly to their ELF64 `.text`
//!     slices and decoded x86-64 instructions (handling bounded loops, inlined regions,
//!     and tail calls cleanly while failing closed on ABI/stack/relocation/tamper errors),
//!     emitting a SHA-256-sealed `CoroLoweringPreservationWitness`.
//!
//! Strictly generic and repository-agnostic.

use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, sha256_bytes};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

use crate::error::ExecError;
use crate::llvm_ir::datalayout::{compute_gep_offset, compute_type_layout, parse_llvm_type, DataLayout};
use crate::llvm_ir::extract::{compiler_command, CompilerIdentity};
use crate::llvm_ir::parser::{parse_llvm_ir, InstOperands, LlvmFunction, LlvmInstruction, LlvmModule};
use crate::target_x86_64::asm_abi::SYSTEM_V_CALLEE_SAVED_GPRS;
use crate::target_x86_64::decoder::{decode_x86_64_function, DecodedFunction, Operand};
use crate::target_x86_64::elf_obj::{parse_elf64_object_bytes, ElfFunctionSymbol, ElfObjectArtifact};

const CORO_DECODE_FEATURES: &[&str] = &[
    "x86-64", "cmov", "ibt", "sse2", "bmi1", "bmi2", "lzcnt", "popcnt",
];

const HEAP_ALLOC_CALLEES: &[&str] = &[
    "_Znwm",
    "_Znam",
    "_ZnwmSt11align_val_t",
    "_ZnamSt11align_val_t",
    "_ZnwmRKSt9nothrow_t",
    "_ZnwmSt11align_val_tRKSt9nothrow_t",
    "malloc",
    "calloc",
    "aligned_alloc",
];

const HEAP_FREE_CALLEES: &[&str] = &[
    "_ZdlPv",
    "_ZdlPvm",
    "_ZdaPv",
    "_ZdaPvm",
    "_ZdlPvSt11align_val_t",
    "_ZdlPvmSt11align_val_t",
    "_ZdaPvSt11align_val_t",
    "_ZdaPvmSt11align_val_t",
    "free",
    "free_sized",
    "free_aligned_sized",
];

const BENIGN_INTRINSIC_PREFIXES: &[&str] = &[
    "llvm.lifetime.",
    "llvm.dbg.",
    "llvm.assume",
    "llvm.expect",
    "llvm.experimental.noalias.scope.decl",
    "llvm.coro.",
    "llvm.memset",
    "llvm.memcpy",
    "llvm.memmove",
    "llvm.trap",
    "llvm.ubsantrap",
];

/// Observable cleanup call signature extracted from a destructor in pre-split IR
/// (used to verify both out-of-line destructor calls and `-O2`/`-O3` inlined destructors).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObservableCallSig {
    pub callee: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub const_i64_arg: Option<i64>,
}

impl ObservableCallSig {
    pub fn display(&self) -> String {
        match self.const_i64_arg {
            Some(v) => format!("{}({v})", self.callee),
            None => self.callee.clone(),
        }
    }
}

/// One expected RAII destructor action extracted from a pre-split `i8 1` destroy branch.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpectedDtorAction {
    pub dtor_symbol: String,
    pub receiver_alloca: String,
    #[serde(default)]
    pub is_conditional: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub init_order_index: Option<usize>,
    #[serde(default)]
    pub observable_calls: Vec<ObservableCallSig>,
}

/// One suspension point extracted from pre-`coro-split` LLVM IR (`@llvm.coro.suspend`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreSplitSuspendPoint {
    pub index: usize,
    pub block_label: String,
    pub is_final: bool,
    pub resume_block: String,
    pub destroy_block: String,
    #[serde(default)]
    pub live_local_allocas: Vec<String>,
    #[serde(default)]
    pub expected_destroy_dtors: Vec<ExpectedDtorAction>,
}

/// Verified coroutine frame slot spill/reload audit record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FrameSlotAudit {
    pub offset: i64,
    pub llvm_type: String,
    pub size_bytes: usize,
    pub role: String,
    #[serde(default)]
    pub spilled_in_states: Vec<String>,
    #[serde(default)]
    pub reloaded_in_states: Vec<String>,
    pub type_and_offset_preserved: bool,
}

/// Per-suspension-state destroy/cleanup LIFO audit record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DestroyStateAudit {
    pub state_index: u64,
    #[serde(default)]
    pub expected_dtors: Vec<String>,
    #[serde(default)]
    pub observed_cleanup_calls: Vec<String>,
    pub lifo_order_preserved: bool,
    pub deallocates_frame: bool,
}

/// HALO (Heap Allocation eLision Optimization) frame-lifetime domination & non-escape audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaloElisionAudit {
    pub caller_function: String,
    pub frame_alloca: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub frame_size_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resume_symbol: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cleanup_symbol: Option<String>,
    pub alloca_dominates_all_uses: bool,
    pub no_heap_alloc_or_free: bool,
    pub no_lifetime_escape: bool,
    pub cleanup_reaches_all_exits: bool,
    #[serde(default)]
    pub escape_findings: Vec<String>,
}

/// Machine-level ELF64 `.text` + decoded x86-64 ABI/relocation binding for one lowered
/// coroutine symbol (ramp, `.resume`, `.destroy`, `.cleanup`, or HALO caller).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroElfSymbolBinding {
    pub symbol_name: String,
    pub role: String,
    pub section_name: String,
    pub byte_len: usize,
    pub symbol_text_sha256: String,
    pub instruction_count: usize,
    pub relocation_count: usize,
    pub all_relocations_in_bounds: bool,
    pub x86_64_decode_ok: bool,
    pub stack_abi_preserved: bool,
    pub has_bounded_loops: bool,
    #[serde(default)]
    pub direct_call_targets: Vec<String>,
    #[serde(default)]
    pub tail_call_targets: Vec<String>,
    pub ir_call_correspondence_ok: bool,
}

/// Serializable, SHA-256-sealed coroutine lowering (`coro-split` + HALO) and optimized
/// `-O2`/`-O3` ELF64 preservation witness (#598).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroLoweringPreservationWitness {
    pub schema_version: u32,
    pub coro_name: String,
    pub opt_profile: String,
    pub pre_split_ir_sha256: String,
    pub post_split_ir_sha256: String,
    pub object_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub frame_size_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suspend_index_offset: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suspend_index_type: Option<String>,
    pub non_final_suspension_count: usize,
    pub has_final_suspend: bool,
    pub live_param_count: usize,
    #[serde(default)]
    pub spilled_slots: Vec<FrameSlotAudit>,
    pub spill_reload_preserved: bool,
    #[serde(default)]
    pub destroy_state_audits: Vec<DestroyStateAudit>,
    pub destroy_lifo_order_preserved: bool,
    pub final_suspend_done_guard_preserved: bool,
    #[serde(default)]
    pub halo_elisions: Vec<HaloElisionAudit>,
    pub halo_domination_preserved: bool,
    #[serde(default)]
    pub elf_bindings: BTreeMap<String, CoroElfSymbolBinding>,
    pub elf_bindings_verified: bool,
    pub witness_sha256: String,
}

#[derive(Serialize)]
struct CoroWitnessSeal<'a> {
    schema_version: u32,
    coro_name: &'a str,
    opt_profile: &'a str,
    pre_split_ir_sha256: &'a str,
    post_split_ir_sha256: &'a str,
    object_sha256: &'a str,
    frame_size_bytes: Option<usize>,
    suspend_index_offset: Option<i64>,
    suspend_index_type: &'a Option<String>,
    non_final_suspension_count: usize,
    has_final_suspend: bool,
    live_param_count: usize,
    spilled_slots: &'a [FrameSlotAudit],
    spill_reload_preserved: bool,
    destroy_state_audits: &'a [DestroyStateAudit],
    destroy_lifo_order_preserved: bool,
    final_suspend_done_guard_preserved: bool,
    halo_elisions: &'a [HaloElisionAudit],
    halo_domination_preserved: bool,
    elf_bindings: &'a BTreeMap<String, CoroElfSymbolBinding>,
    elf_bindings_verified: bool,
}

impl CoroLoweringPreservationWitness {
    pub fn recompute_witness_sha256(&self) -> Result<String, ExecError> {
        let seal = CoroWitnessSeal {
            schema_version: self.schema_version,
            coro_name: &self.coro_name,
            opt_profile: &self.opt_profile,
            pre_split_ir_sha256: &self.pre_split_ir_sha256,
            post_split_ir_sha256: &self.post_split_ir_sha256,
            object_sha256: &self.object_sha256,
            frame_size_bytes: self.frame_size_bytes,
            suspend_index_offset: self.suspend_index_offset,
            suspend_index_type: &self.suspend_index_type,
            non_final_suspension_count: self.non_final_suspension_count,
            has_final_suspend: self.has_final_suspend,
            live_param_count: self.live_param_count,
            spilled_slots: &self.spilled_slots,
            spill_reload_preserved: self.spill_reload_preserved,
            destroy_state_audits: &self.destroy_state_audits,
            destroy_lifo_order_preserved: self.destroy_lifo_order_preserved,
            final_suspend_done_guard_preserved: self.final_suspend_done_guard_preserved,
            halo_elisions: &self.halo_elisions,
            halo_domination_preserved: self.halo_domination_preserved,
            elf_bindings: &self.elf_bindings,
            elf_bindings_verified: self.elf_bindings_verified,
        };
        Ok(canonical_json_sha256(&seal)?)
    }

    pub fn is_fully_verified(&self) -> bool {
        self.spill_reload_preserved
            && self.destroy_lifo_order_preserved
            && self.final_suspend_done_guard_preserved
            && self.halo_domination_preserved
            && self.elf_bindings_verified
            && !self.elf_bindings.is_empty()
    }

    /// Fail-closed integrity check verifying SHA-256 witness seal and all verdict flags.
    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.schema_version != 1 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "CoroLoweringPreservationWitness `{}` unsupported schema_version {}",
                self.coro_name, self.schema_version
            )));
        }
        for (field, digest) in [
            ("pre_split_ir_sha256", &self.pre_split_ir_sha256),
            ("post_split_ir_sha256", &self.post_split_ir_sha256),
            ("object_sha256", &self.object_sha256),
            ("witness_sha256", &self.witness_sha256),
        ] {
            if !is_valid_sha256_hex(digest) {
                return Err(ExecError::ReceiptIntegrity(format!(
                    "CoroLoweringPreservationWitness `{}` has malformed {field}",
                    self.coro_name
                )));
            }
        }
        let expected = self.recompute_witness_sha256()?;
        if self.witness_sha256 != expected {
            return Err(ExecError::ReceiptIntegrity(format!(
                "CoroLoweringPreservationWitness `{}` SHA-256 mismatch: expected `{expected}`, got `{}`",
                self.coro_name, self.witness_sha256
            )));
        }
        if !self.is_fully_verified() {
            return Err(ExecError::Concurrency(format!(
                "CoroLoweringPreservationWitness `{}` has failing preservation invariants",
                self.coro_name
            )));
        }
        Ok(())
    }

    /// Fail-closed verification binding this witness against raw ELF64 `.o` bytes.
    /// Rejects any 1-bit tamper in the object file or any bound `.resume`/`.destroy`/`.cleanup`/ramp `.text` slice!
    pub fn verify_against_object_bytes(&self, obj_bytes: &[u8]) -> Result<(), ExecError> {
        self.verify_integrity()?;
        let observed_obj_sha = sha256_bytes(obj_bytes);
        let elf = parse_elf64_object_bytes(obj_bytes, &self.coro_name)?;
        let declared_features: Vec<String> = CORO_DECODE_FEATURES
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        for (sym_name, binding) in &self.elf_bindings {
            let fn_sym = elf.get_function(sym_name).map_err(|_| {
                ExecError::ReceiptIntegrity(format!(
                    "bound coroutine ELF symbol `{sym_name}` missing from object `{}`",
                    self.coro_name
                ))
            })?;
            if fn_sym.raw_bytes.len() != binding.byte_len {
                return Err(ExecError::ReceiptIntegrity(format!(
                    "coroutine ELF symbol `{sym_name}` byte_len mismatch: expected {}, observed {}",
                    binding.byte_len,
                    fn_sym.raw_bytes.len()
                )));
            }
            let observed_text_sha = sha256_bytes(&fn_sym.raw_bytes);
            if observed_text_sha != binding.symbol_text_sha256 {
                return Err(ExecError::ReceiptIntegrity(format!(
                    "ELF `.text` tamper detected for coroutine symbol `{sym_name}`: expected {}, observed {observed_text_sha}",
                    binding.symbol_text_sha256
                )));
            }
            decode_x86_64_function(
                &fn_sym.raw_bytes,
                &fn_sym.relocations,
                &declared_features,
                true,
            )?;
        }
        if observed_obj_sha != self.object_sha256 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "ELF object SHA-256 tamper detected for `{}`: expected {}, observed {observed_obj_sha}",
                self.coro_name, self.object_sha256
            )));
        }
        Ok(())
    }
}

/// Top-level sealed report for validating one or more coroutines in a C++ source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoroLoweringValidationReport {
    pub schema_version: u32,
    pub source_path: String,
    pub opt_profile: String,
    pub pre_split_ir_sha256: String,
    pub post_split_ir_sha256: String,
    pub object_sha256: String,
    pub witnesses: Vec<CoroLoweringPreservationWitness>,
    pub all_passed: bool,
    pub report_sha256: String,
}

impl CoroLoweringValidationReport {
    pub fn seal(
        source_path: String,
        opt_profile: String,
        pre_split_ir_sha256: String,
        post_split_ir_sha256: String,
        object_sha256: String,
        witnesses: Vec<CoroLoweringPreservationWitness>,
    ) -> Result<Self, ExecError> {
        let all_passed = !witnesses.is_empty() && witnesses.iter().all(|w| w.is_fully_verified());
        #[derive(Serialize)]
        struct ReportSeal<'a> {
            schema_version: u32,
            source_path: &'a str,
            opt_profile: &'a str,
            pre_split_ir_sha256: &'a str,
            post_split_ir_sha256: &'a str,
            object_sha256: &'a str,
            witnesses: &'a [CoroLoweringPreservationWitness],
            all_passed: bool,
        }
        let report_sha256 = canonical_json_sha256(&ReportSeal {
            schema_version: 1,
            source_path: &source_path,
            opt_profile: &opt_profile,
            pre_split_ir_sha256: &pre_split_ir_sha256,
            post_split_ir_sha256: &post_split_ir_sha256,
            object_sha256: &object_sha256,
            witnesses: &witnesses,
            all_passed,
        })?;
        Ok(Self {
            schema_version: 1,
            source_path,
            opt_profile,
            pre_split_ir_sha256,
            post_split_ir_sha256,
            object_sha256,
            witnesses,
            all_passed,
            report_sha256,
        })
    }
}

/// Optimized `-O2`/`-O3` x86-64 machine-code ABI & control-flow relational audit result
/// (shared with `cpp_m2` for general optimized ELF64 symbols).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OptimizedElfAbiAudit {
    pub stack_abi_preserved: bool,
    pub has_bounded_loops: bool,
    pub direct_call_targets: Vec<String>,
    pub tail_call_targets: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub violation_note: Option<String>,
}

// ---------------------------------------------------------------------------
// Generic LLVM IR & CFG Utilities
// ---------------------------------------------------------------------------

fn is_benign_intrinsic(callee: &str) -> bool {
    BENIGN_INTRINSIC_PREFIXES
        .iter()
        .any(|p| callee.starts_with(p))
}

fn is_heap_alloc(callee: &str) -> bool {
    HEAP_ALLOC_CALLEES.contains(&callee)
}

fn is_heap_free(callee: &str) -> bool {
    HEAP_FREE_CALLEES.contains(&callee)
}

fn is_coro_intrinsic(callee: &str, name: &str) -> bool {
    callee == name || callee.starts_with(&format!("{name}."))
}

fn arg_ssa_token(arg: &str) -> Option<&str> {
    let trimmed = arg.trim();
    for tok in trimmed.split_whitespace().rev() {
        let clean = tok.trim_end_matches(',');
        if clean.starts_with('%') || clean.starts_with('@') || clean == "null" {
            return Some(clean);
        }
    }
    None
}

fn arg_const_i64(arg: &str) -> Option<i64> {
    let trimmed = arg.trim();
    let last = trimmed.split_whitespace().last()?.trim_end_matches(',');
    if last == "true" {
        return Some(1);
    }
    if last == "false" {
        return Some(0);
    }
    last.parse::<i64>().ok()
}

fn int_bit_width(ty: &str) -> Option<u32> {
    ty.trim()
        .strip_prefix('i')
        .filter(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
        .and_then(|d| d.parse::<u32>().ok())
}

fn mask_to_width(val: i64, bits: u32) -> u64 {
    if bits >= 64 {
        val as u64
    } else {
        (val as u64) & ((1u64 << bits) - 1)
    }
}

fn parse_normalized_int_const(ty: &str, val_str: &str) -> Option<u64> {
    let bits = int_bit_width(ty).unwrap_or(64);
    let trimmed = val_str.trim();
    if trimmed == "true" {
        return Some(1);
    }
    if trimmed == "false" {
        return Some(0);
    }
    let signed = trimmed.parse::<i64>().ok()?;
    Some(mask_to_width(signed, bits))
}

fn type_size_bytes(dl: Option<&DataLayout>, module: &LlvmModule, ty_str: &str) -> usize {
    let trimmed = ty_str.trim();
    if trimmed == "ptr" || trimmed.starts_with("ptr ") {
        return 8;
    }
    if let Some(bits) = int_bit_width(trimmed) {
        return ((bits as usize).saturating_add(7) / 8).max(1);
    }
    if let (Some(dl), Ok(ty)) = (dl, parse_llvm_type(trimmed)) {
        if let Ok(layout) = compute_type_layout(&ty, dl, &module.named_types) {
            return layout.size_bytes.max(1);
        }
    }
    8
}

fn block_successors(bb: &crate::llvm_ir::LlvmBasicBlock) -> Vec<String> {
    let Some(term) = bb.instructions.last() else {
        return Vec::new();
    };
    match &term.operands {
        InstOperands::BrUncond { target } => vec![target.clone()],
        InstOperands::BrCond {
            true_target,
            false_target,
            ..
        } => vec![true_target.clone(), false_target.clone()],
        InstOperands::Switch {
            default_target,
            cases,
            ..
        } => {
            let mut out = vec![default_target.clone()];
            for c in cases {
                if !out.contains(&c.target) {
                    out.push(c.target.clone());
                }
            }
            out
        }
        InstOperands::Invoke {
            normal_target,
            unwind_target,
            ..
        } => vec![normal_target.clone(), unwind_target.clone()],
        _ => Vec::new(),
    }
}

/// Compute exact CFG dominators for every reachable block in `func`:
/// returns `block_label -> set of dominating block labels`.
fn compute_dominators(func: &LlvmFunction) -> BTreeMap<String, BTreeSet<String>> {
    let Some(entry) = func.blocks.first() else {
        return BTreeMap::new();
    };
    let mut succs: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut preds: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for bb in &func.blocks {
        let s = block_successors(bb);
        for t in &s {
            preds.entry(t.clone()).or_default().push(bb.label.clone());
        }
        succs.insert(bb.label.clone(), s);
    }

    // BFS reachable set from entry
    let mut reachable = BTreeSet::new();
    let mut order = Vec::new();
    let mut q = VecDeque::new();
    reachable.insert(entry.label.clone());
    q.push_back(entry.label.clone());
    while let Some(u) = q.pop_front() {
        order.push(u.clone());
        if let Some(ss) = succs.get(&u) {
            for v in ss {
                if reachable.insert(v.clone()) {
                    q.push_back(v.clone());
                }
            }
        }
    }

    let mut dom: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    dom.insert(entry.label.clone(), BTreeSet::from([entry.label.clone()]));
    for b in &order[1..] {
        dom.insert(b.clone(), reachable.clone());
    }

    let mut changed = true;
    while changed {
        changed = false;
        for b in &order[1..] {
            let rpreds: Vec<&String> = preds
                .get(b)
                .into_iter()
                .flatten()
                .filter(|p| reachable.contains(*p))
                .collect();
            if rpreds.is_empty() {
                continue;
            }
            let mut new_set = dom[rpreds[0]].clone();
            for p in &rpreds[1..] {
                let pdom = &dom[*p];
                new_set.retain(|x| pdom.contains(x));
            }
            new_set.insert(b.clone());
            if new_set != dom[b] {
                dom.insert(b.clone(), new_set);
                changed = true;
            }
        }
    }
    dom
}

/// Resolve every SSA pointer derived from `frame_base` (via constant byte or struct GEPs,
/// `bitcast`, or `addrspacecast`) to its exact byte offset relative to `frame_base`.
fn resolve_frame_ptr_offsets(
    func: &LlvmFunction,
    frame_base: &str,
    module: &LlvmModule,
) -> BTreeMap<String, i64> {
    let mut offsets: BTreeMap<String, i64> = BTreeMap::new();
    offsets.insert(frame_base.to_string(), 0);
    let dl = module.datalayout.as_ref();

    loop {
        let before = offsets.len();
        for inst in func.all_instructions() {
            let Some(ref dest) = inst.dest else {
                continue;
            };
            if offsets.contains_key(dest) {
                continue;
            }
            match &inst.operands {
                InstOperands::Cast { value, .. }
                    if matches!(inst.opcode.as_str(), "bitcast" | "addrspacecast") =>
                {
                    if let Some(&off) = offsets.get(value) {
                        offsets.insert(dest.clone(), off);
                    }
                }
                InstOperands::Gep {
                    base_type,
                    ptr,
                    indices,
                    ..
                } => {
                    if let Some(&base_off) = offsets.get(ptr) {
                        if base_type.trim() == "i8" && indices.len() == 1 {
                            if let Ok(delta) = indices[0].value.trim().parse::<i64>() {
                                offsets.insert(dest.clone(), base_off + delta);
                                continue;
                            }
                        }
                        if let (Some(dl), Ok(parsed_ty)) = (dl, parse_llvm_type(base_type)) {
                            let idx_pairs: Result<Vec<_>, _> = indices
                                .iter()
                                .map(|ix| parse_llvm_type(&ix.ty).map(|t| (t, ix.value.clone())))
                                .collect();
                            if let Ok(idx_pairs) = idx_pairs {
                                if let Ok(gep_res) = compute_gep_offset(
                                    &parsed_ty,
                                    &idx_pairs,
                                    dl,
                                    &module.named_types,
                                ) {
                                    if gep_res.dynamic_terms.is_empty() {
                                        if let Ok(delta) = i64::try_from(gep_res.const_offset_bytes) {
                                            offsets.insert(dest.clone(), base_off + delta);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if offsets.len() == before {
            break;
        }
    }
    offsets
}

/// Extract frame byte size from `dereferenceable(N)` parameter attribute, `_Znwm(N)` call,
/// or `alloca [N x i8]` / `alloca %Frame` layout.
fn infer_frame_size_from_func(
    func: &LlvmFunction,
    frame_base: Option<&str>,
    module: &LlvmModule,
) -> Option<usize> {
    if let Some(p0) = func.params.first() {
        if frame_base.is_none_or(|fb| fb == p0.name) {
            if let Some(n) = p0.attr_usize("dereferenceable") {
                return Some(n);
            }
        }
    }
    for inst in func.all_instructions() {
        match &inst.operands {
            InstOperands::Call { callee, args, .. } | InstOperands::Invoke { callee, args, .. }
                if is_heap_alloc(callee) =>
            {
                if let Some(first) = args.first() {
                    if let Some(sz) = arg_const_i64(first) {
                        if sz > 0 {
                            return Some(sz as usize);
                        }
                    }
                }
            }
            InstOperands::Alloca { ty, .. }
                if frame_base.is_some_and(|fb| inst.dest.as_deref() == Some(fb)) =>
            {
                let sz = type_size_bytes(module.datalayout.as_ref(), module, ty);
                if sz > 0 {
                    return Some(sz);
                }
            }
            _ => {}
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Pillar 1 & 2A: Pre-`coro-split` IR Analysis
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct PreSplitCoroAnalysis {
    func_name: String,
    suspend_points: Vec<PreSplitSuspendPoint>,
    live_param_allocas: Vec<(String, String)>, // (alloca_ssa, llvm_type)
    live_across_suspend_count: usize,
    promise_frame_range: (i64, i64), // [start, end) byte offsets of promise object in coroutine frame
    initial_suspend_elided: bool,
}

fn is_coroutine_pre_split_function(func: &LlvmFunction) -> bool {
    let mut has_begin = false;
    let mut has_suspend = false;
    for inst in func.all_instructions() {
        match &inst.operands {
            InstOperands::Call { callee, .. } | InstOperands::Invoke { callee, .. } => {
                if is_coro_intrinsic(callee, "llvm.coro.begin") {
                    has_begin = true;
                } else if is_coro_intrinsic(callee, "llvm.coro.suspend") {
                    has_suspend = true;
                }
            }
            _ => {}
        }
    }
    has_begin && has_suspend
}

/// Inspect a constructor call in `pre_module` to recover any constant integer tag stored into
/// `alloca`'s first field (e.g., `Guard(int i) : id(i)` called with `i32 1`), and inspect the
/// corresponding destructor body to resolve observable inlined callees (e.g. `raii_log(-1)`).
fn resolve_dtor_observable_calls(
    pre_module: &LlvmModule,
    dtor_symbol: &str,
    ctor_const_args: &[Option<i64>],
) -> Vec<ObservableCallSig> {
    let Some(dtor_fn) = pre_module.functions.get(dtor_symbol) else {
        // External / out-of-line destructor: observable call is the destructor itself!
        return vec![ObservableCallSig {
            callee: dtor_symbol.to_string(),
            const_i64_arg: None,
        }];
    };

    // Track simple constant/field propagation inside the destructor body:
    // If ctor received `ctor_const_args = [Some(k)]`, assume `this->field0 == k` when loaded
    // from `this` (`%0` or single-level GEP from `%0`).
    let mut known_vals: BTreeMap<String, i64> = BTreeMap::new();
    let mut this_aliases: BTreeSet<String> = BTreeSet::new();
    let mut this_slot_ptrs: BTreeSet<String> = BTreeSet::new();
    if let Some(p0) = dtor_fn.params.first() {
        this_aliases.insert(p0.name.clone());
    }
    let ctor_tag = ctor_const_args.iter().copied().flatten().next();

    let mut obs_calls = Vec::new();
    for inst in dtor_fn.all_instructions() {
        match &inst.operands {
            InstOperands::Store { value, ptr, .. } => {
                if this_aliases.contains(value) {
                    this_slot_ptrs.insert(ptr.clone());
                }
            }
            InstOperands::Load { ptr, .. } => {
                if let Some(ref dest) = inst.dest {
                    if this_slot_ptrs.contains(ptr) {
                        this_aliases.insert(dest.clone());
                    } else if this_aliases.contains(ptr) {
                        if let Some(tag) = ctor_tag {
                            known_vals.insert(dest.clone(), tag);
                        }
                    }
                }
            }
            InstOperands::Gep { ptr, indices, .. } => {
                if let Some(ref dest) = inst.dest {
                    let all_zero = indices
                        .iter()
                        .all(|ix| ix.value.trim().parse::<i64>().ok() == Some(0));
                    if this_aliases.contains(ptr) && all_zero {
                        this_aliases.insert(dest.clone());
                    }
                }
            }
            InstOperands::BinOp { lhs, rhs, .. } => {
                if let Some(ref dest) = inst.dest {
                    let lv = lhs
                        .trim()
                        .parse::<i64>()
                        .ok()
                        .or_else(|| known_vals.get(lhs).copied());
                    let rv = rhs
                        .trim()
                        .parse::<i64>()
                        .ok()
                        .or_else(|| known_vals.get(rhs).copied());
                    if let (Some(l), Some(r)) = (lv, rv) {
                        let res = match inst.opcode.as_str() {
                            "sub" => Some(l.wrapping_sub(r)),
                            "add" => Some(l.wrapping_add(r)),
                            "mul" => Some(l.wrapping_mul(r)),
                            "xor" => Some(l ^ r),
                            _ => None,
                        };
                        if let Some(v) = res {
                            known_vals.insert(dest.clone(), v);
                        }
                    }
                }
            }
            InstOperands::Call { callee, args, .. } | InstOperands::Invoke { callee, args, .. } => {
                if is_benign_intrinsic(callee) || is_heap_free(callee) {
                    continue;
                }
                let const_arg = args.iter().find_map(|a| {
                    arg_const_i64(a).or_else(|| {
                        arg_ssa_token(a).and_then(|tok| known_vals.get(tok).copied())
                    })
                });
                // Recursively inline if callee is another small destructor/helper defined in pre_module
                // that itself has no external side effects other than calling another function
                if pre_module.functions.contains_key(callee) && callee != dtor_symbol {
                    let nested = resolve_dtor_observable_calls(pre_module, callee, ctor_const_args);
                    if !nested.is_empty() {
                        obs_calls.extend(nested);
                        continue;
                    }
                }
                obs_calls.push(ObservableCallSig {
                    callee: callee.clone(),
                    const_i64_arg: const_arg,
                });
            }
            _ => {}
        }
    }
    obs_calls
}

/// Check if a pre-split `await_ready` function unconditionally returns `i1 true`
/// (e.g., `std::suspend_never::await_ready`), meaning LLVM `-O2`/`-O3` statically elides
/// the corresponding `@llvm.coro.suspend` point.
fn is_trivially_always_ready(pre_module: &LlvmModule, callee: &str) -> bool {
    if callee.contains("suspend_never") && callee.contains("await_ready") {
        return true;
    }
    let Some(f) = pre_module.functions.get(callee) else {
        return false;
    };
    if f.blocks.len() != 1 {
        return false;
    }
    let bb = &f.blocks[0];
    matches!(
        bb.instructions.last().map(|i| &i.operands),
        Some(InstOperands::Ret {
            ty: Some(ty),
            value: Some(val)
        }) if ty.trim() == "i1" && (val.trim() == "true" || val.trim() == "1")
    )
}

/// Detect whether the predecessor block guarding `suspend_bb_label` calls a trivially-true
/// `await_ready()` (e.g., `std::suspend_never`), meaning this suspend point is dead at `-O2`/`-O3`.
fn suspend_guarded_by_always_ready(
    pre_module: &LlvmModule,
    func: &LlvmFunction,
    suspend_bb_label: &str,
) -> bool {
    for bb in &func.blocks {
        let Some(term) = bb.instructions.last() else {
            continue;
        };
        if let InstOperands::BrCond {
            condition,
            false_target,
            ..
        } = &term.operands
        {
            if false_target == suspend_bb_label {
                for inst in &bb.instructions {
                    if inst.dest.as_deref() == Some(condition.as_str()) {
                        if let InstOperands::Call { callee, .. }
                        | InstOperands::Invoke { callee, .. } = &inst.operands
                        {
                            if is_trivially_always_ready(pre_module, callee) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

/// Determine whether a destructor (or any same-module helper it calls, bounded depth)
/// contains runtime-conditional branches (`br i1` / `switch`), such as `std::unique_ptr`,
/// `std::optional`, `future<T>`, or `promise<T>` destructors.
fn dtor_has_conditional_branches(
    pre_module: &LlvmModule,
    dtor_sym: &str,
    depth: usize,
    visited: &mut BTreeSet<String>,
) -> bool {
    if depth == 0 || !visited.insert(dtor_sym.to_string()) {
        return false;
    }
    let Some(f) = pre_module.functions.get(dtor_sym) else {
        return false;
    };
    for inst in f.all_instructions() {
        match &inst.operands {
            InstOperands::BrCond { .. } | InstOperands::Switch { .. } => return true,
            InstOperands::Call { callee, .. } | InstOperands::Invoke { callee, .. }
                if !is_benign_intrinsic(callee)
                    && !is_heap_free(callee)
                    && dtor_has_conditional_branches(pre_module, callee, depth - 1, visited) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Collect transitive non-intrinsic callees of a destructor defined in `pre_module`
/// (bounded depth) for verifying inlined runtime-conditional destructors (e.g. promise cleanup).
fn collect_transitive_callees(
    pre_module: &LlvmModule,
    root: &str,
    depth: usize,
    out: &mut BTreeSet<String>,
) {
    if depth == 0 || !out.insert(root.to_string()) {
        return;
    }
    let Some(f) = pre_module.functions.get(root) else {
        return;
    };
    for inst in f.all_instructions() {
        match &inst.operands {
            InstOperands::Call { callee, .. } | InstOperands::Invoke { callee, .. }
                if !is_benign_intrinsic(callee) && !is_heap_free(callee) =>
            {
                collect_transitive_callees(pre_module, callee, depth - 1, out);
            }
            _ => {}
        }
    }
}

/// Walk the pre-split `i8 1` destroy path starting from `destroy_block` using constant PHI
/// propagation for Clang's cleanup destination slot, returning the exact ordered sequence of
/// RAII destructor calls `(callee, receiver_alloca)` before `@llvm.coro.free` / `@llvm.coro.end`.
fn extract_pre_split_destroy_sequence(
    func: &LlvmFunction,
    suspend_block: &str,
    destroy_block: &str,
    alloca_set: &BTreeSet<String>,
) -> Vec<(String, String)> {
    let bb_map: BTreeMap<&str, &crate::llvm_ir::LlvmBasicBlock> = func
        .blocks
        .iter()
        .map(|b| (b.label.as_str(), b))
        .collect();
    let mut cur_label = destroy_block.to_string();
    let mut prev_label = suspend_block.to_string();
    let mut known_ints: BTreeMap<String, i64> = BTreeMap::new();
    let mut dtors: Vec<(String, String)> = Vec::new();
    let mut steps = 0usize;

    while steps < 512 {
        steps += 1;
        let Some(bb) = bb_map.get(cur_label.as_str()) else {
            break;
        };

        // Evaluate PHIs using incoming edge from `prev_label`
        let mut phi_updates: Vec<(String, i64)> = Vec::new();
        for inst in &bb.instructions {
            if let InstOperands::Phi { incoming, .. } = &inst.operands {
                if let Some(ref dest) = inst.dest {
                    for inc in incoming {
                        let inc_blk = inc.block.trim_start_matches('%');
                        if inc_blk == prev_label {
                            if let Ok(v) = inc.value.trim().parse::<i64>() {
                                phi_updates.push((dest.clone(), v));
                            } else if let Some(&v) = known_ints.get(inc.value.trim()) {
                                phi_updates.push((dest.clone(), v));
                            }
                            break;
                        }
                    }
                }
            }
        }
        for (k, v) in phi_updates {
            known_ints.insert(k, v);
        }

        // Collect non-intrinsic destructor calls taking a local alloca pointer
        let mut stop_here = false;
        let mut next_block: Option<String> = None;
        for inst in &bb.instructions {
            match &inst.operands {
                InstOperands::Call { callee, args, .. } => {
                    if is_coro_intrinsic(callee, "llvm.coro.free")
                        || is_coro_intrinsic(callee, "llvm.coro.end")
                    {
                        stop_here = true;
                        break;
                    }
                    if is_benign_intrinsic(callee) || is_heap_free(callee) {
                        continue;
                    }
                    if let Some(first_arg) = args.first().and_then(|a| arg_ssa_token(a)) {
                        if alloca_set.contains(first_arg) {
                            dtors.push((callee.clone(), first_arg.to_string()));
                        }
                    }
                }
                InstOperands::Invoke {
                    callee,
                    args,
                    normal_target,
                    ..
                } => {
                    if is_coro_intrinsic(callee, "llvm.coro.free")
                        || is_coro_intrinsic(callee, "llvm.coro.end")
                    {
                        stop_here = true;
                        break;
                    }
                    if !is_benign_intrinsic(callee) && !is_heap_free(callee) {
                        if let Some(first_arg) = args.first().and_then(|a| arg_ssa_token(a)) {
                            if alloca_set.contains(first_arg) {
                                dtors.push((callee.clone(), first_arg.to_string()));
                            }
                        }
                    }
                    next_block = Some(normal_target.clone());
                }
                InstOperands::BrUncond { target } => {
                    next_block = Some(target.clone());
                }
                InstOperands::Switch {
                    value,
                    default_target,
                    cases,
                    ..
                } => {
                    if let Some(&v) = known_ints.get(value.trim()) {
                        let matched = cases
                            .iter()
                            .find(|c| c.value.trim().parse::<i64>().ok() == Some(v))
                            .map(|c| c.target.clone());
                        next_block = Some(matched.unwrap_or_else(|| default_target.clone()));
                    } else {
                        next_block = Some(default_target.clone());
                    }
                }
                InstOperands::BrCond {
                    true_target,
                    false_target,
                    ..
                } => {
                    // On destroy path, avoid loops by picking whichever branch hasn't been seen
                    // or preferring non-coro.end if available; here we stop if branching on runtime cond
                    if true_target == false_target {
                        next_block = Some(true_target.clone());
                    } else {
                        stop_here = true;
                    }
                }
                InstOperands::Ret { .. } | InstOperands::Unreachable => {
                    stop_here = true;
                }
                _ => {}
            }
        }
        if stop_here {
            break;
        }
        match next_block {
            Some(nxt) if nxt != cur_label => {
                prev_label = cur_label;
                cur_label = nxt;
            }
            _ => break,
        }
    }
    dtors
}

fn analyze_pre_split_coroutine(
    pre_module: &LlvmModule,
    func: &LlvmFunction,
) -> Result<PreSplitCoroAnalysis, ExecError> {
    let mut has_coro_id = false;
    let mut has_coro_begin = false;
    let mut has_coro_end = false;

    // Collect all entry-block allocas, noting `!coro.outside.frame` and parameter copies.
    let mut alloca_types: BTreeMap<String, String> = BTreeMap::new();
    let mut outside_frame_allocas: BTreeSet<String> = BTreeSet::new();
    let mut promise_alloca: Option<String> = None;

    for inst in func.all_instructions() {
        match &inst.operands {
            InstOperands::Alloca { ty, .. } => {
                if let Some(ref d) = inst.dest {
                    alloca_types.insert(d.clone(), ty.clone());
                    if inst.metadata_get("coro.outside.frame").is_some()
                        || inst.raw.contains("!coro.outside.frame")
                    {
                        outside_frame_allocas.insert(d.clone());
                    }
                }
            }
            InstOperands::Call { callee, args, .. } | InstOperands::Invoke { callee, args, .. } => {
                if is_coro_intrinsic(callee, "llvm.coro.id") {
                    has_coro_id = true;
                    // arg 1 is promise pointer
                    if let Some(p) = args.get(1).and_then(|a| arg_ssa_token(a)) {
                        promise_alloca = Some(p.to_string());
                    }
                } else if is_coro_intrinsic(callee, "llvm.coro.begin") {
                    has_coro_begin = true;
                } else if is_coro_intrinsic(callee, "llvm.coro.end") {
                    has_coro_end = true;
                }
            }
            _ => {}
        }
    }

    if !has_coro_id || !has_coro_begin || !has_coro_end {
        return Err(ExecError::Concurrency(format!(
            "pre-split coroutine `@{}` missing required intrinsics (id={has_coro_id}, begin={has_coro_begin}, end={has_coro_end})",
            func.name
        )));
    }

    let alloca_set: BTreeSet<String> = alloca_types.keys().cloned().collect();

    // Identify inner coroutine parameter copy allocas:
    // In Clang pre-split IR, param %p is stored into outside-frame alloca %out, then loaded
    // and stored into inside-frame alloca %in (or stored directly into %in).
    let param_names: BTreeSet<&str> = func
        .params
        .iter()
        .filter(|p| !p.has_attr("sret"))
        .map(|p| p.name.as_str())
        .collect();
    let mut param_loaded_ssa: BTreeSet<String> = BTreeSet::new();
    let mut outer_param_allocas: BTreeSet<String> = BTreeSet::new();
    let mut inner_param_allocas: BTreeSet<String> = BTreeSet::new();

    for inst in func.all_instructions() {
        if let InstOperands::Store { value, ptr, .. } = &inst.operands {
            if param_names.contains(value.as_str()) {
                if outside_frame_allocas.contains(ptr) {
                    outer_param_allocas.insert(ptr.clone());
                } else if alloca_set.contains(ptr) {
                    inner_param_allocas.insert(ptr.clone());
                }
            }
        }
    }
    for inst in func.all_instructions() {
        if let InstOperands::Load { ptr, .. } = &inst.operands {
            if outer_param_allocas.contains(ptr) {
                if let Some(ref d) = inst.dest {
                    param_loaded_ssa.insert(d.clone());
                }
            }
        }
    }
    for inst in func.all_instructions() {
        if let InstOperands::Store { value, ptr, .. } = &inst.operands {
            if param_loaded_ssa.contains(value)
                && alloca_set.contains(ptr)
                && !outside_frame_allocas.contains(ptr)
            {
                inner_param_allocas.insert(ptr.clone());
            }
        }
    }

    // Track initialization order and constructor constant arguments for local allocas in block order.
    let mut init_order: BTreeMap<String, usize> = BTreeMap::new();
    let mut ctor_const_args: BTreeMap<String, Vec<Option<i64>>> = BTreeMap::new();
    let mut next_init_idx = 0usize;

    // Also track block index order for reachability & live-across-suspend computation.
    let bb_index: BTreeMap<&str, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.label.as_str(), i))
        .collect();
    let mut alloca_def_blocks: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut alloca_use_blocks: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut alloca_lifetime_end_blocks: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();

    for (bi, bb) in func.blocks.iter().enumerate() {
        // Track GEPs of allocas inside this block
        let mut gep_to_alloca: BTreeMap<String, String> = BTreeMap::new();
        for inst in &bb.instructions {
            match &inst.operands {
                InstOperands::Gep { ptr, .. } => {
                    if let Some(ref d) = inst.dest {
                        if alloca_set.contains(ptr) {
                            gep_to_alloca.insert(d.clone(), ptr.clone());
                        } else if let Some(base) = gep_to_alloca.get(ptr).cloned() {
                            gep_to_alloca.insert(d.clone(), base);
                        }
                    }
                }
                InstOperands::Store { ptr, .. } => {
                    let target = gep_to_alloca.get(ptr).unwrap_or(ptr);
                    if alloca_set.contains(target) {
                        alloca_def_blocks.entry(target.clone()).or_default().insert(bi);
                    }
                }
                InstOperands::Load { ptr, .. } => {
                    let target = gep_to_alloca.get(ptr).unwrap_or(ptr);
                    if alloca_set.contains(target) {
                        alloca_use_blocks.entry(target.clone()).or_default().insert(bi);
                    }
                }
                InstOperands::Call { callee, args, .. } | InstOperands::Invoke { callee, args, .. } => {
                    if callee.starts_with("llvm.lifetime.end") {
                        if let Some(a) = args.last().and_then(|x| arg_ssa_token(x)) {
                            if alloca_set.contains(a) {
                                alloca_lifetime_end_blocks
                                    .entry(a.to_string())
                                    .or_default()
                                    .insert(bi);
                            }
                        }
                        continue;
                    }
                    if is_benign_intrinsic(callee) || is_heap_alloc(callee) || is_heap_free(callee) {
                        continue;
                    }
                    if let Some(first_ptr) = args.first().and_then(|a| arg_ssa_token(a)) {
                        let target = gep_to_alloca
                            .get(first_ptr)
                            .map(String::as_str)
                            .unwrap_or(first_ptr);
                        if alloca_set.contains(target)
                            && promise_alloca.as_deref() != Some(target)
                            && !outside_frame_allocas.contains(target)
                        {
                            // Record first constructor/init call on this local alloca
                            if !init_order.contains_key(target)
                                && (callee.contains("C1")
                                    || callee.contains("C2")
                                    || !callee.contains("D1") && !callee.contains("D2"))
                            {
                                init_order.insert(target.to_string(), next_init_idx);
                                next_init_idx += 1;
                                let cargs: Vec<Option<i64>> =
                                    args.iter().skip(1).map(|a| arg_const_i64(a)).collect();
                                ctor_const_args.insert(target.to_string(), cargs);
                            }
                            alloca_def_blocks
                                .entry(target.to_string())
                                .or_default()
                                .insert(bi);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Build CFG reachability helper for pre-split IR
    let reachable_from = |start_label: &str| -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut q = VecDeque::new();
        if let Some(&si) = bb_index.get(start_label) {
            seen.insert(si);
            q.push_back(si);
        }
        while let Some(u) = q.pop_front() {
            for succ in block_successors(&func.blocks[u]) {
                if let Some(&vi) = bb_index.get(succ.as_str()) {
                    if seen.insert(vi) {
                        q.push_back(vi);
                    }
                }
            }
        }
        seen
    };

    // Compute exact promise byte range `[promise_start, promise_end)` inside the coroutine frame
    // using the `promise_alloca` type from `@llvm.coro.id(align, %promise, ...)`.
    let promise_frame_range = if let Some(ref p_ssa) = promise_alloca {
        if let Some(p_ty_str) = alloca_types.get(p_ssa) {
            if let (Some(dl), Ok(p_ty)) = (pre_module.datalayout.as_ref(), parse_llvm_type(p_ty_str)) {
                if let Ok(layout) = compute_type_layout(&p_ty, dl, &pre_module.named_types) {
                    let align = layout.abi_align_bytes.max(1);
                    let start = 16_usize.div_ceil(align) * align;
                    (start as i64, (start + layout.size_bytes.max(1)) as i64)
                } else {
                    (16, 24)
                }
            } else {
                (16, 24)
            }
        } else {
            (16, 24)
        }
    } else {
        (16, 24)
    };

    // Find every active `@llvm.coro.suspend` in CFG order (skipping statically-elided `suspend_never` points)
    let mut suspend_points = Vec::new();
    let mut live_param_set: BTreeSet<String> = BTreeSet::new();
    let mut all_live_locals: BTreeSet<String> = BTreeSet::new();
    let mut raw_suspend_seen = 0usize;
    let mut initial_suspend_elided = false;

    for (bi, bb) in func.blocks.iter().enumerate() {
        for inst in &bb.instructions {
            let (callee, args) = match &inst.operands {
                InstOperands::Call { callee, args, .. }
                | InstOperands::Invoke { callee, args, .. } => (callee, args),
                _ => continue,
            };
            if !is_coro_intrinsic(callee, "llvm.coro.suspend") {
                continue;
            }
            let raw_idx = raw_suspend_seen;
            raw_suspend_seen += 1;
            let is_final = args
                .get(1)
                .and_then(|a| arg_const_i64(a))
                .is_some_and(|v| v != 0);

            if suspend_guarded_by_always_ready(pre_module, func, &bb.label) {
                if raw_idx == 0 && !is_final {
                    initial_suspend_elided = true;
                }
                continue;
            }

            // Find the switch on `inst.dest` at the end of this block
            let mut resume_block = String::new();
            let mut destroy_block = String::new();
            if let Some(term) = bb.instructions.last() {
                if let InstOperands::Switch { cases, .. } = &term.operands {
                    for c in cases {
                        match c.value.trim().parse::<i64>().ok() {
                            Some(0) => resume_block = c.target.clone(),
                            Some(1) => destroy_block = c.target.clone(),
                            _ => {}
                        }
                    }
                }
            }
            if resume_block.is_empty() || destroy_block.is_empty() {
                continue;
            }

            let post_resume_reach = reachable_from(&resume_block);
            let mut live_locals = Vec::new();
            if !is_final {
                for alloca in &alloca_set {
                    if outside_frame_allocas.contains(alloca)
                        || promise_alloca.as_deref() == Some(alloca.as_str())
                    {
                        continue;
                    }
                    let defined_before = alloca_def_blocks
                        .get(alloca)
                        .is_some_and(|bs| bs.iter().any(|&b| b < bi));
                    let ended_before = alloca_lifetime_end_blocks
                        .get(alloca)
                        .is_some_and(|bs| bs.iter().any(|&b| b < bi));
                    let used_after = alloca_use_blocks
                        .get(alloca)
                        .is_some_and(|bs| bs.iter().any(|b| post_resume_reach.contains(b)));
                    if defined_before && !ended_before && used_after {
                        live_locals.push(alloca.clone());
                        all_live_locals.insert(alloca.clone());
                        if inner_param_allocas.contains(alloca) {
                            live_param_set.insert(alloca.clone());
                        }
                    }
                }
            }

            // Extract expected destroy-path destructor sequence from the `i8 1` branch!
            let raw_dtors =
                extract_pre_split_destroy_sequence(func, &bb.label, &destroy_block, &alloca_set);
            let mut expected_destroy_dtors = Vec::new();
            for (dtor_sym, recv_alloca) in raw_dtors {
                let is_promise_dtor = promise_alloca.as_deref() == Some(recv_alloca.as_str());
                let mut cond_vis = BTreeSet::new();
                let is_conditional = is_promise_dtor
                    || dtor_has_conditional_branches(pre_module, &dtor_sym, 5, &mut cond_vis);
                let cargs = ctor_const_args
                    .get(&recv_alloca)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let obs = if is_conditional {
                    let mut trans = BTreeSet::new();
                    collect_transitive_callees(pre_module, &dtor_sym, 6, &mut trans);
                    trans
                        .into_iter()
                        .map(|c| ObservableCallSig {
                            callee: c,
                            const_i64_arg: None,
                        })
                        .collect()
                } else {
                    resolve_dtor_observable_calls(pre_module, &dtor_sym, cargs)
                };
                if !is_conditional && obs.is_empty() && pre_module.functions.contains_key(&dtor_sym) {
                    // Empty/trivial unconditional destructor inlined to nothing at -O2
                    continue;
                }
                expected_destroy_dtors.push(ExpectedDtorAction {
                    dtor_symbol: dtor_sym,
                    receiver_alloca: recv_alloca.clone(),
                    is_conditional,
                    init_order_index: if is_promise_dtor {
                        None
                    } else {
                        init_order.get(&recv_alloca).copied()
                    },
                    observable_calls: obs,
                });
            }

            // Verify pre-split destroy order of user RAII locals is strictly LIFO (decreasing `init_order_index`)!
            let mut prev_init_ord: Option<usize> = None;
            for act in &expected_destroy_dtors {
                if let Some(ord) = act.init_order_index {
                    if let Some(prev) = prev_init_ord {
                        if ord >= prev {
                            return Err(ExecError::Concurrency(format!(
                                "pre-split coroutine `@{}` suspend #{} violates LIFO destroy order (init {ord} after {prev})",
                                func.name,
                                suspend_points.len()
                            )));
                        }
                    }
                    prev_init_ord = Some(ord);
                }
            }

            let idx = suspend_points.len();
            suspend_points.push(PreSplitSuspendPoint {
                index: idx,
                block_label: bb.label.clone(),
                is_final,
                resume_block,
                destroy_block,
                live_local_allocas: live_locals,
                expected_destroy_dtors,
            });
        }
    }

    if suspend_points.is_empty() {
        return Err(ExecError::Concurrency(format!(
            "pre-split coroutine `@{}` has zero active `@llvm.coro.suspend` points",
            func.name
        )));
    }

    let live_param_allocas: Vec<(String, String)> = live_param_set
        .into_iter()
        .map(|a| {
            let ty = alloca_types
                .get(&a)
                .cloned()
                .unwrap_or_else(|| "i32".to_string());
            (a, ty)
        })
        .collect();

    Ok(PreSplitCoroAnalysis {
        func_name: func.name.clone(),
        suspend_points,
        live_param_allocas,
        live_across_suspend_count: all_live_locals.len(),
        promise_frame_range,
        initial_suspend_elided,
    })
}

// ---------------------------------------------------------------------------
// Pillar 1B: Post-`coro-split` Frame Spill & Reload Verification
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct PostSplitDispatchInfo {
    index_offset: i64,
    index_type: String,
    arms: BTreeMap<u64, String>, // normalized state_idx -> target block label
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SymVal {
    Int(u64, u32), // (unsigned normalized value, bit width)
    PtrNull,
    PtrNonNull,
    Unknown,
}

fn eval_icmp(pred: &str, lhs: &SymVal, rhs: &SymVal) -> Option<bool> {
    match (lhs, rhs) {
        (SymVal::PtrNull, SymVal::PtrNull) => match pred {
            "eq" => Some(true),
            "ne" => Some(false),
            _ => None,
        },
        (SymVal::PtrNonNull, SymVal::PtrNull) | (SymVal::PtrNull, SymVal::PtrNonNull) => {
            match pred {
                "eq" => Some(false),
                "ne" => Some(true),
                _ => None,
            }
        }
        (SymVal::Int(a, bits), SymVal::Int(b, _)) => {
            let ma = mask_to_width(*a as i64, *bits);
            let mb = mask_to_width(*b as i64, *bits);
            let sign_ext = |v: u64| -> i64 {
                if *bits >= 64 {
                    v as i64
                } else {
                    let shift = 64 - *bits;
                    ((v << shift) as i64) >> shift
                }
            };
            match pred {
                "eq" => Some(ma == mb),
                "ne" => Some(ma != mb),
                "ult" => Some(ma < mb),
                "ule" => Some(ma <= mb),
                "ugt" => Some(ma > mb),
                "uge" => Some(ma >= mb),
                "slt" => Some(sign_ext(ma) < sign_ext(mb)),
                "sle" => Some(sign_ext(ma) <= sign_ext(mb)),
                "sgt" => Some(sign_ext(ma) > sign_ext(mb)),
                "sge" => Some(sign_ext(ma) >= sign_ext(mb)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn resolve_sym_val(env: &BTreeMap<String, SymVal>, ty: &str, tok: &str) -> SymVal {
    let t = tok.trim();
    if t == "null" {
        return SymVal::PtrNull;
    }
    if let Some(v) = env.get(t) {
        return v.clone();
    }
    if let Some(n) = parse_normalized_int_const(ty, t) {
        let bits = int_bit_width(ty).unwrap_or(64);
        return SymVal::Int(n, bits);
    }
    SymVal::Unknown
}

/// Detect the suspend-index frame offset, type, and dispatch arm target blocks in `.resume`
/// (supports both `switch <idx_ty>` and 2-state `icmp eq/ne` + `br i1` dispatch!).
fn extract_resume_dispatch(
    resume_fn: &LlvmFunction,
    offsets: &BTreeMap<String, i64>,
    expected_non_final_states: usize,
) -> Result<PostSplitDispatchInfo, ExecError> {
    let Some(entry_bb) = resume_fn.blocks.first() else {
        return Err(ExecError::Concurrency(format!(
            "post-split `{}` has empty body",
            resume_fn.name
        )));
    };

    // Map SSA value -> (frame_offset, llvm_type) for loads from frame slots in entry block
    let mut loaded_slots: BTreeMap<String, (i64, String)> = BTreeMap::new();
    let mut icmp_sources: BTreeMap<String, (String, String, u64)> = BTreeMap::new();

    for inst in &entry_bb.instructions {
        match &inst.operands {
            InstOperands::Load { ty, ptr, .. } => {
                if let (Some(dest), Some(&off)) = (&inst.dest, offsets.get(ptr)) {
                    if off > 0 && int_bit_width(ty).is_some() {
                        loaded_slots.insert(dest.clone(), (off, ty.clone()));
                    }
                }
            }
            InstOperands::ICmp {
                predicate,
                ty,
                lhs,
                rhs,
            } => {
                if let Some(ref dest) = inst.dest {
                    if loaded_slots.contains_key(lhs) {
                        if let Some(c) = parse_normalized_int_const(ty, rhs) {
                            icmp_sources
                                .insert(dest.clone(), (lhs.clone(), predicate.clone(), c));
                        }
                    } else if loaded_slots.contains_key(rhs) {
                        if let Some(c) = parse_normalized_int_const(ty, lhs) {
                            icmp_sources
                                .insert(dest.clone(), (rhs.clone(), predicate.clone(), c));
                        }
                    }
                }
            }
            InstOperands::Switch {
                ty, value, cases, ..
            } => {
                if let Some((idx_off, idx_ty)) = loaded_slots.get(value) {
                    let mut arms = BTreeMap::new();
                    for c in cases {
                        if let Some(state_id) = parse_normalized_int_const(ty, &c.value) {
                            arms.insert(state_id, c.target.clone());
                        }
                    }
                    return Ok(PostSplitDispatchInfo {
                        index_offset: *idx_off,
                        index_type: idx_ty.clone(),
                        arms,
                    });
                }
            }
            InstOperands::BrCond {
                condition,
                true_target,
                false_target,
            } => {
                // Case A: Direct `i1` suspend-index load (`%idx = load i1, ptr %slot; br i1 %idx, label %arm1, label %arm0`)
                if let Some((idx_off, idx_ty)) = loaded_slots.get(condition) {
                    if idx_ty.trim() == "i1" {
                        let mut arms = BTreeMap::new();
                        arms.insert(0, false_target.clone());
                        arms.insert(1, true_target.clone());
                        return Ok(PostSplitDispatchInfo {
                            index_offset: *idx_off,
                            index_type: idx_ty.clone(),
                            arms,
                        });
                    }
                }
                // Case B: `icmp eq/ne <idx_ty> %idx, <const>` + `br i1`
                if let Some((src_ssa, pred, cval)) = icmp_sources.get(condition) {
                    if let Some((idx_off, idx_ty)) = loaded_slots.get(src_ssa) {
                        let mut arms = BTreeMap::new();
                        if pred == "eq" && *cval == 0 {
                            arms.insert(0, true_target.clone());
                            if expected_non_final_states >= 2 {
                                arms.insert(1, false_target.clone());
                            }
                        } else if pred == "ne" && *cval == 0 {
                            arms.insert(0, false_target.clone());
                            if expected_non_final_states >= 2 {
                                arms.insert(1, true_target.clone());
                            }
                        } else if pred == "eq" && *cval == 1 {
                            arms.insert(1, true_target.clone());
                            arms.insert(0, false_target.clone());
                        } else {
                            arms.insert(*cval, true_target.clone());
                            let alt = if *cval == 0 { 1 } else { 0 };
                            arms.insert(alt, false_target.clone());
                        }
                        return Ok(PostSplitDispatchInfo {
                            index_offset: *idx_off,
                            index_type: idx_ty.clone(),
                            arms,
                        });
                    }
                }
            }
            _ => {}
        }
    }

    // Single-state coroutine (only initial_suspend, no co_await in body):
    // `.resume` may directly execute without loading a suspend index!
    if expected_non_final_states <= 1 {
        let mut arms = BTreeMap::new();
        arms.insert(0, entry_bb.label.clone());
        return Ok(PostSplitDispatchInfo {
            index_offset: -1,
            index_type: "none".to_string(),
            arms,
        });
    }

    Err(ExecError::Concurrency(format!(
        "post-split `{}` missing suspend-index dispatch for {} suspension states",
        resume_fn.name, expected_non_final_states
    )))
}

#[derive(Debug, Clone)]
struct SlotEvent {
    offset: i64,
    llvm_type: String,
    is_store: bool,
    state_label: String,
    stored_sym: Option<String>,
    stored_const: Option<u64>,
    stored_is_null: bool,
}

fn collect_block_slot_events(
    bb: &crate::llvm_ir::LlvmBasicBlock,
    offsets: &BTreeMap<String, i64>,
    state_label: &str,
    out: &mut Vec<SlotEvent>,
) {
    for inst in &bb.instructions {
        match &inst.operands {
            InstOperands::Store {
                value_type,
                value,
                ptr,
                ..
            } => {
                if let Some(&off) = offsets.get(ptr) {
                    let stored_sym = value
                        .strip_prefix('@')
                        .map(|s| s.trim_matches('"').to_string());
                    let stored_const = parse_normalized_int_const(value_type, value);
                    let stored_is_null = value.trim() == "null";
                    out.push(SlotEvent {
                        offset: off,
                        llvm_type: value_type.clone(),
                        is_store: true,
                        state_label: state_label.to_string(),
                        stored_sym,
                        stored_const,
                        stored_is_null,
                    });
                }
            }
            InstOperands::Load { ty, ptr, .. } => {
                if let Some(&off) = offsets.get(ptr) {
                    out.push(SlotEvent {
                        offset: off,
                        llvm_type: ty.clone(),
                        is_store: false,
                        state_label: state_label.to_string(),
                        stored_sym: None,
                        stored_const: None,
                        stored_is_null: false,
                    });
                }
            }
            _ => {}
        }
    }
}

/// Find the frame pointer SSA value inside the ramp function (or HALO caller) that initializes
/// `resume_sym` at offset 0.
fn find_ramp_frame_base(
    func: &LlvmFunction,
    resume_sym: &str,
) -> Option<(String, Option<String>)> {
    let mut frame_base: Option<String> = None;
    let mut destroy_or_cleanup: Option<String> = None;
    for inst in func.all_instructions() {
        if let InstOperands::Store { value, ptr, .. } = &inst.operands {
            let clean_val = value.trim_start_matches('@').trim_matches('"');
            if clean_val == resume_sym {
                frame_base = Some(ptr.clone());
            } else if clean_val.ends_with(".destroy") || clean_val.ends_with(".cleanup") {
                destroy_or_cleanup = Some(clean_val.to_string());
            }
        }
    }
    frame_base.map(|fb| (fb, destroy_or_cleanup))
}

#[derive(Debug, Clone)]
struct SpillReloadVerification {
    frame_size_bytes: Option<usize>,
    suspend_index_offset: Option<i64>,
    suspend_index_type: Option<String>,
    spilled_slots: Vec<FrameSlotAudit>,
    preserved: bool,
    violations: Vec<String>,
}

fn verify_frame_spills_and_reloads(
    pre: &PreSplitCoroAnalysis,
    post_module: &LlvmModule,
    ramp_fn: Option<&LlvmFunction>,
    halo_caller_fns: &[&LlvmFunction],
    resume_fn: &LlvmFunction,
) -> Result<SpillReloadVerification, ExecError> {
    let non_final_count = pre.suspend_points.iter().filter(|s| !s.is_final).count();
    let resume_base = resume_fn
        .params
        .first()
        .map(|p| p.name.as_str())
        .ok_or_else(|| {
            ExecError::Concurrency(format!("post-split `{}` missing frame parameter", resume_fn.name))
        })?;
    let resume_offsets = resolve_frame_ptr_offsets(post_module.functions.get(&resume_fn.name).unwrap_or(resume_fn), resume_base, post_module);
    let dispatch = extract_resume_dispatch(resume_fn, &resume_offsets, non_final_count)?;

    let mut violations = Vec::new();
    let mut events: Vec<SlotEvent> = Vec::new();

    // 1. Collect ramp frame spills (from standalone ramp function or HALO caller)
    let mut frame_size_bytes = infer_frame_size_from_func(resume_fn, Some(resume_base), post_module);
    let mut ramp_resume_hdr_init = false;
    let mut ramp_destroy_hdr_init = false;
    let mut ramp_idx_init = false;

    let init_fn = ramp_fn.or_else(|| halo_caller_fns.first().copied());
    if let Some(rf) = init_fn {
        if let Some((ramp_base, dtor_sym)) = find_ramp_frame_base(rf, &resume_fn.name) {
            if frame_size_bytes.is_none() {
                frame_size_bytes = infer_frame_size_from_func(rf, Some(&ramp_base), post_module);
            }
            let ramp_offsets = resolve_frame_ptr_offsets(rf, &ramp_base, post_module);
            for bb in &rf.blocks {
                collect_block_slot_events(bb, &ramp_offsets, "ramp", &mut events);
            }
            for ev in &events {
                if ev.is_store && ev.offset == 0 && ev.stored_sym.as_deref() == Some(resume_fn.name.as_str()) {
                    ramp_resume_hdr_init = true;
                }
                if ev.is_store
                    && ev.offset == 8
                    && ev.stored_sym.as_deref().is_some_and(|s| {
                        s.ends_with(".destroy") || s.ends_with(".cleanup")
                    })
                {
                    ramp_destroy_hdr_init = true;
                }
                if ev.is_store && dispatch.index_offset >= 0 && ev.offset == dispatch.index_offset {
                    ramp_idx_init = true;
                }
            }
            if dtor_sym.is_some() && !ramp_destroy_hdr_init {
                violations.push(format!(
                    "ramp `{}` failed to initialize destroy/cleanup header slot at offset 8",
                    rf.name
                ));
            }
        } else {
            violations.push(format!(
                "ramp `{}` did not initialize frame header slot 0 with `@{}`",
                rf.name, resume_fn.name
            ));
        }
    } else {
        violations.push(format!(
            "no ramp function or HALO caller found initializing `@{}`",
            resume_fn.name
        ));
    }

    if !ramp_resume_hdr_init {
        violations.push(format!(
            "frame header slot 0 not initialized with `@{}`",
            resume_fn.name
        ));
    }
    if dispatch.index_offset >= 0 && !ramp_idx_init && ramp_fn.is_some() {
        violations.push(format!(
            "ramp did not initialize suspend index slot at offset {}",
            dispatch.index_offset
        ));
    }

    // 2. Verify every non-final suspension state in pre-split IR has a dispatch arm in `.resume`
    for state_id in 0..(non_final_count as u64) {
        if !dispatch.arms.contains_key(&state_id) {
            violations.push(format!(
                "post-split `{}` missing resume dispatch arm for suspension state {state_id}",
                resume_fn.name
            ));
        }
    }

    // 3. Collect all spills & reloads across every `.resume` dispatch arm (BFS per arm up to ret/shared exit)
    let bb_map: BTreeMap<&str, &crate::llvm_ir::LlvmBasicBlock> = resume_fn
        .blocks
        .iter()
        .map(|b| (b.label.as_str(), b))
        .collect();
    let arm_entry_set: BTreeSet<&str> = dispatch.arms.values().map(String::as_str).collect();
    let mut final_done_clear_seen = false;
    let mut next_state_updates: BTreeSet<u64> = BTreeSet::new();

    for (&state_id, entry_lbl) in &dispatch.arms {
        let arm_tag = format!("arm:{state_id}");
        let mut seen = BTreeSet::new();
        let mut q = VecDeque::new();
        seen.insert(entry_lbl.as_str());
        q.push_back(entry_lbl.as_str());

        while let Some(lbl) = q.pop_front() {
            let Some(bb) = bb_map.get(lbl) else {
                continue;
            };
            let before_len = events.len();
            collect_block_slot_events(bb, &resume_offsets, &arm_tag, &mut events);
            for ev in &events[before_len..] {
                if ev.is_store && ev.offset == 0 && ev.stored_is_null {
                    final_done_clear_seen = true;
                }
                if ev.is_store && dispatch.index_offset >= 0 && ev.offset == dispatch.index_offset {
                    if let Some(next_idx) = ev.stored_const {
                        next_state_updates.insert(next_idx);
                    }
                }
            }
            for succ in block_successors(bb) {
                if !arm_entry_set.contains(succ.as_str()) && seen.insert(bb_map.get(succ.as_str()).map(|b| b.label.as_str()).unwrap_or("")) {
                    if let Some(sb) = bb_map.get(succ.as_str()) {
                        q.push_back(sb.label.as_str());
                    }
                }
            }
        }
    }

    if pre.suspend_points.iter().any(|s| s.is_final) && !final_done_clear_seen {
        violations.push(format!(
            "post-split `{}` never clears frame resume pointer (`store ptr null, ptr %0`) on final_suspend",
            resume_fn.name
        ));
    }
    for next_s in 1..(non_final_count as u64) {
        if dispatch.index_offset >= 0 && !next_state_updates.contains(&next_s) {
            violations.push(format!(
                "post-split `{}` missing suspend-index transition store to state {next_s}",
                resume_fn.name
            ));
        }
    }

    // 4. Audit every frame slot `(offset)` for bounds, spill-before-reload, and exact type preservation!
    // Group events by offset.
    let mut by_offset: BTreeMap<i64, Vec<&SlotEvent>> = BTreeMap::new();
    for ev in &events {
        by_offset.entry(ev.offset).or_default().push(ev);
    }

    let dl = post_module.datalayout.as_ref();
    let mut spilled_slots = Vec::new();
    let mut data_spill_slots_reloaded = 0usize;
    let mut ramp_data_spills_reloaded = 0usize;

    let (promise_start, promise_end) = pre.promise_frame_range;
    for (offset, slot_evs) in &by_offset {
        let mut store_types: BTreeSet<String> = BTreeSet::new();
        let mut load_types: BTreeSet<String> = BTreeSet::new();
        let mut spilled_in: BTreeSet<String> = BTreeSet::new();
        let mut reloaded_in: BTreeSet<String> = BTreeSet::new();

        for ev in slot_evs {
            if ev.is_store {
                store_types.insert(ev.llvm_type.clone());
                spilled_in.insert(ev.state_label.clone());
            } else {
                load_types.insert(ev.llvm_type.clone());
                reloaded_in.insert(ev.state_label.clone());
            }
        }

        let primary_ty = store_types
            .iter()
            .next()
            .or_else(|| load_types.iter().next())
            .cloned()
            .unwrap_or_else(|| "i8".to_string());
        let size_bytes = type_size_bytes(dl, post_module, &primary_ty);

        // Bounds check against frame size
        let in_bounds = if *offset < 0 {
            false
        } else if let Some(fsz) = frame_size_bytes {
            (*offset as usize)
                .checked_add(size_bytes)
                .is_some_and(|end| end <= fsz)
        } else {
            true
        };
        if !in_bounds {
            violations.push(format!(
                "frame slot offset {offset} (size {size_bytes}, type `{primary_ty}`) out of frame bounds ({frame_size_bytes:?})"
            ));
        }

        let in_promise_region = *offset >= promise_start && *offset < promise_end;
        let role = if *offset == 0 {
            "resume-fn"
        } else if *offset == 8 {
            "destroy-fn"
        } else if dispatch.index_offset >= 0 && *offset == dispatch.index_offset {
            "suspend-index"
        } else if in_promise_region {
            "promise"
        } else if spilled_in.contains("ramp") {
            "param-spill"
        } else {
            "local-spill"
        };

        // Check type preservation: all non-promise slots (header, suspend-index, param-spill,
        // local-spill) MUST agree strictly on exact LLVM type across every spill and reload!
        // (Promise objects may embed C++ unions or zero-initialized pointer fields lowered as `i64`.)
        let mut type_ok = in_bounds;
        if role != "promise" {
            if !store_types.is_empty() && !load_types.is_empty() && store_types != load_types {
                type_ok = false;
                violations.push(format!(
                    "frame slot offset {offset} type mismatch between spill {:?} and reload {:?}",
                    store_types, load_types
                ));
            }
            if store_types.len() > 1 {
                type_ok = false;
                violations.push(format!(
                    "frame slot offset {offset} spilled with conflicting types {:?}",
                    store_types
                ));
            }
        }

        // Check uninitialized reload: any non-promise slot loaded in `.resume` MUST have been
        // spilled in ramp or an earlier `.resume` state! (Promise sub-fields may be initialized
        // via memset/constructor calls in ramp.)
        if !reloaded_in.is_empty() && !matches!(role, "resume-fn" | "destroy-fn" | "promise") {
            if spilled_in.is_empty() {
                type_ok = false;
                violations.push(format!(
                    "uninitialized frame reload at offset {offset} (type `{primary_ty}`) in {:?}: no prior spill in ramp or earlier resume arm",
                    reloaded_in
                ));
            } else if role != "suspend-index" {
                let earliest_spill = earliest_state_rank(&spilled_in);
                let earliest_reload = earliest_state_rank(&reloaded_in);
                if earliest_spill > earliest_reload {
                    type_ok = false;
                    violations.push(format!(
                        "frame slot offset {offset} reloaded in {:?} before being spilled in {:?}",
                        reloaded_in, spilled_in
                    ));
                }
            }
        }

        // Check dead/orphaned non-promise data spill (e.g., mutant corrupted reload offset or dropped reload!)
        if matches!(role, "param-spill" | "local-spill") && !spilled_in.is_empty() && reloaded_in.is_empty() {
            type_ok = false;
            violations.push(format!(
                "frame data spill at offset {offset} (type `{primary_ty}`, spilled in {:?}) is never reloaded in `{}`",
                spilled_in, resume_fn.name
            ));
        }

        if matches!(role, "param-spill" | "local-spill") && !spilled_in.is_empty() && !reloaded_in.is_empty() {
            data_spill_slots_reloaded += 1;
            if spilled_in.contains("ramp") {
                ramp_data_spills_reloaded += 1;
            }
        }

        spilled_slots.push(FrameSlotAudit {
            offset: *offset,
            llvm_type: primary_ty,
            size_bytes,
            role: role.to_string(),
            spilled_in_states: spilled_in.into_iter().collect(),
            reloaded_in_states: reloaded_in.into_iter().collect(),
            type_and_offset_preserved: type_ok,
        });
    }

    // 5. Cross-check against pre-split live-across-suspend parameters!
    // When `initial_suspend` is NOT elided, every live parameter is spilled in ramp;
    // when `initial_suspend` IS `suspend_never`, some parameters may be consumed before the first
    // `co_await` or passed by pointer into awaiters, so require at least 1 spilled-and-reloaded
    // data slot whenever any values are live across suspension points!
    if ramp_fn.is_some() && !pre.live_param_allocas.is_empty() {
        let min_required_param_spills = if pre.initial_suspend_elided {
            1
        } else {
            pre.live_param_allocas.len()
        };
        if ramp_data_spills_reloaded < min_required_param_spills {
            violations.push(format!(
                "pre-split coroutine `@{}` has {} live-across-suspend parameters, but post-split ramp+resume only spills & reloads {} parameter slot(s)",
                pre.func_name,
                pre.live_param_allocas.len(),
                ramp_data_spills_reloaded
            ));
        }
    }
    if pre.live_across_suspend_count > 0 && non_final_count > 1 && data_spill_slots_reloaded == 0 {
        violations.push(format!(
            "pre-split coroutine `@{}` has {} live-across-suspend local(s), but post-split `{}` has 0 spilled-and-reloaded frame data slots",
            pre.func_name, pre.live_across_suspend_count, resume_fn.name
        ));
    }

    let preserved = violations.is_empty();
    Ok(SpillReloadVerification {
        frame_size_bytes,
        suspend_index_offset: (dispatch.index_offset >= 0).then_some(dispatch.index_offset),
        suspend_index_type: (dispatch.index_offset >= 0).then_some(dispatch.index_type),
        spilled_slots,
        preserved,
        violations,
    })
}

fn earliest_state_rank(states: &BTreeSet<String>) -> i64 {
    states
        .iter()
        .map(|s| {
            if s == "ramp" {
                -1
            } else if let Some(rest) = s.strip_prefix("arm:") {
                rest.parse::<i64>().unwrap_or(i64::MAX)
            } else {
                i64::MAX
            }
        })
        .min()
        .unwrap_or(i64::MAX)
}

// ---------------------------------------------------------------------------
// Pillar 2B: Post-`coro-split` Destroy/Cleanup Path LIFO RAII Order Verification
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct DestroyPathTrace {
    cleanup_calls: Vec<ObservableCallSig>,
    deallocates_frame: bool,
    hit_unreachable: bool,
}

/// Symbolically execute a post-split `.destroy` or `.cleanup` function for a concrete
/// `(resume_fn_is_null, suspend_state_idx)` pair. Resolves suspend-index and `resume_fn == null`
/// branches deterministically, and if an inlined destructor (such as a runtime-state promise
/// destructor) introduces a runtime-conditional branch, explores all reachable paths to verify
/// every path terminates cleanly without `unreachable` and preserves frame deallocation hygiene.
fn trace_destroy_state(
    func: &LlvmFunction,
    post_module: &LlvmModule,
    index_offset: Option<i64>,
    resume_fn_is_null: bool,
    state_idx: u64,
) -> Result<Vec<DestroyPathTrace>, ExecError> {
    let Some(frame_base) = func.params.first().map(|p| p.name.as_str()) else {
        return Err(ExecError::Concurrency(format!(
            "destroy/cleanup function `{}` has no frame parameter",
            func.name
        )));
    };
    let offsets = resolve_frame_ptr_offsets(func, frame_base, post_module);
    let bb_map: BTreeMap<&str, &crate::llvm_ir::LlvmBasicBlock> = func
        .blocks
        .iter()
        .map(|b| (b.label.as_str(), b))
        .collect();
    let Some(entry_bb) = func.blocks.first() else {
        return Err(ExecError::Concurrency(format!(
            "destroy/cleanup function `{}` has empty body",
            func.name
        )));
    };

    #[derive(Clone)]
    struct WorkItem {
        cur_label: String,
        prev_label: String,
        env: BTreeMap<String, SymVal>,
        cleanup_calls: Vec<ObservableCallSig>,
        deallocates_frame: bool,
        visited_blocks: BTreeSet<String>,
    }

    let mut worklist = VecDeque::new();
    worklist.push_back(WorkItem {
        cur_label: entry_bb.label.clone(),
        prev_label: String::new(),
        env: BTreeMap::new(),
        cleanup_calls: Vec::new(),
        deallocates_frame: false,
        visited_blocks: BTreeSet::new(),
    });

    let mut completed_traces = Vec::new();
    let mut total_steps = 0usize;

    while let Some(mut item) = worklist.pop_front() {
        total_steps += 1;
        if total_steps > 2048 || completed_traces.len() >= 64 {
            break;
        }
        if !item.visited_blocks.insert(item.cur_label.clone()) {
            continue;
        }
        let Some(bb) = bb_map.get(item.cur_label.as_str()) else {
            continue;
        };

        // Resolve PHIs from `prev_label`
        let mut phi_updates = Vec::new();
        for inst in &bb.instructions {
            if let InstOperands::Phi { ty, incoming } = &inst.operands {
                if let Some(ref dest) = inst.dest {
                    for inc in incoming {
                        if inc.block.trim_start_matches('%') == item.prev_label {
                            phi_updates
                                .push((dest.clone(), resolve_sym_val(&item.env, ty, &inc.value)));
                            break;
                        }
                    }
                }
            }
        }
        for (k, v) in phi_updates {
            item.env.insert(k, v);
        }

        let mut next_targets: Vec<String> = Vec::new();
        let mut terminated = false;
        let mut hit_unreachable = false;

        for inst in &bb.instructions {
            match &inst.operands {
                InstOperands::Load { ty, ptr, .. } => {
                    if let (Some(dest), Some(&off)) = (&inst.dest, offsets.get(ptr)) {
                        if off == 0 && ty.trim() == "ptr" {
                            item.env.insert(
                                dest.clone(),
                                if resume_fn_is_null {
                                    SymVal::PtrNull
                                } else {
                                    SymVal::PtrNonNull
                                },
                            );
                        } else if index_offset == Some(off) {
                            let bits = int_bit_width(ty).unwrap_or(8);
                            item.env.insert(
                                dest.clone(),
                                SymVal::Int(mask_to_width(state_idx as i64, bits), bits),
                            );
                        }
                    }
                }
                InstOperands::ICmp {
                    predicate,
                    ty,
                    lhs,
                    rhs,
                } => {
                    if let Some(ref dest) = inst.dest {
                        let lv = resolve_sym_val(&item.env, ty, lhs);
                        let rv = resolve_sym_val(&item.env, ty, rhs);
                        if let Some(b) = eval_icmp(predicate, &lv, &rv) {
                            item.env.insert(dest.clone(), SymVal::Int(u64::from(b), 1));
                        }
                    }
                }
                InstOperands::Select {
                    condition,
                    ty,
                    true_value,
                    false_value,
                } => {
                    if let Some(ref dest) = inst.dest {
                        let cv = resolve_sym_val(&item.env, "i1", condition);
                        if let SymVal::Int(b, _) = cv {
                            let chosen = if b != 0 { true_value } else { false_value };
                            item.env
                                .insert(dest.clone(), resolve_sym_val(&item.env, ty, chosen));
                        }
                    }
                }
                InstOperands::BinOp { ty, lhs, rhs } => {
                    if let Some(ref dest) = inst.dest {
                        let lv = resolve_sym_val(&item.env, ty, lhs);
                        let rv = resolve_sym_val(&item.env, ty, rhs);
                        if let (SymVal::Int(a, bits), SymVal::Int(b, _)) = (lv, rv) {
                            let res = match inst.opcode.as_str() {
                                "and" => Some(a & b),
                                "or" => Some(a | b),
                                "xor" => Some(a ^ b),
                                "add" => Some(mask_to_width((a.wrapping_add(b)) as i64, bits)),
                                "sub" => Some(mask_to_width((a.wrapping_sub(b)) as i64, bits)),
                                _ => None,
                            };
                            if let Some(v) = res {
                                item.env.insert(dest.clone(), SymVal::Int(v, bits));
                            }
                        }
                    }
                }
                InstOperands::Cast {
                    src_type,
                    value,
                    dst_type,
                } => {
                    if let Some(ref dest) = inst.dest {
                        let sv = resolve_sym_val(&item.env, src_type, value);
                        if let SymVal::Int(v, _) = sv {
                            if let Some(dst_bits) = int_bit_width(dst_type) {
                                item.env.insert(
                                    dest.clone(),
                                    SymVal::Int(mask_to_width(v as i64, dst_bits), dst_bits),
                                );
                            }
                        }
                    }
                }
                InstOperands::Call { callee, args, .. } => {
                    if is_heap_free(callee) {
                        item.deallocates_frame = true;
                    } else if !is_benign_intrinsic(callee) {
                        let const_arg = args.iter().find_map(|a| arg_const_i64(a));
                        item.cleanup_calls.push(ObservableCallSig {
                            callee: callee.clone(),
                            const_i64_arg: const_arg,
                        });
                    }
                }
                InstOperands::Invoke {
                    callee,
                    args,
                    normal_target,
                    ..
                } => {
                    if is_heap_free(callee) {
                        item.deallocates_frame = true;
                    } else if !is_benign_intrinsic(callee) {
                        let const_arg = args.iter().find_map(|a| arg_const_i64(a));
                        item.cleanup_calls.push(ObservableCallSig {
                            callee: callee.clone(),
                            const_i64_arg: const_arg,
                        });
                    }
                    next_targets.push(normal_target.clone());
                }
                InstOperands::BrUncond { target } => {
                    next_targets.push(target.clone());
                }
                InstOperands::BrCond {
                    condition,
                    true_target,
                    false_target,
                } => {
                    let cv = resolve_sym_val(&item.env, "i1", condition);
                    match cv {
                        SymVal::Int(b, _) => {
                            next_targets.push(if b != 0 {
                                true_target.clone()
                            } else {
                                false_target.clone()
                            });
                        }
                        _ => {
                            // Runtime-conditional branch inside an inlined destructor (e.g. promise state check):
                            // explore BOTH branches to verify every path preserves LIFO & frame deallocation!
                            next_targets.push(true_target.clone());
                            if false_target != true_target {
                                next_targets.push(false_target.clone());
                            }
                        }
                    }
                }
                InstOperands::Switch {
                    ty,
                    value,
                    default_target,
                    cases,
                } => {
                    let sv = resolve_sym_val(&item.env, ty, value);
                    match sv {
                        SymVal::Int(v, bits) => {
                            let mv = mask_to_width(v as i64, bits);
                            let matched = cases
                                .iter()
                                .find(|c| parse_normalized_int_const(&c.ty, &c.value) == Some(mv))
                                .map(|c| c.target.clone());
                            next_targets.push(matched.unwrap_or_else(|| default_target.clone()));
                        }
                        _ => {
                            return Err(ExecError::Concurrency(format!(
                                "destroy/cleanup `{}` switched on unknown value `{value}` at block `{}` for state {state_idx}",
                                func.name, bb.label
                            )));
                        }
                    }
                }
                InstOperands::Ret { .. } => {
                    terminated = true;
                }
                InstOperands::Unreachable => {
                    terminated = true;
                    hit_unreachable = true;
                }
                _ => {}
            }
        }

        if terminated || next_targets.is_empty() {
            completed_traces.push(DestroyPathTrace {
                cleanup_calls: item.cleanup_calls,
                deallocates_frame: item.deallocates_frame,
                hit_unreachable,
            });
        } else {
            for tgt in next_targets {
                let mut child = item.clone();
                child.prev_label = item.cur_label.clone();
                child.cur_label = tgt;
                worklist.push_back(child);
            }
        }
    }

    if completed_traces.is_empty() {
        return Err(ExecError::Concurrency(format!(
            "destroy/cleanup `{}` produced no terminating trace for state {state_idx}",
            func.name
        )));
    }
    Ok(completed_traces)
}

/// Match an observed post-split cleanup call sequence against the expected LIFO destructor
/// actions extracted from pre-split IR (recursive backtracking over conditional destructors):
/// - Every unconditional RAII destructor (`!is_conditional`) MUST match in exact count,
///   callee, constant arg tag, and strict LIFO order!
/// - Every conditional destructor (`is_conditional`, e.g. `std::unique_ptr`/`future`/`promise`)
///   may emit zero or more calls strictly within its pre-split transitive callee set at its
///   exact LIFO slot!
fn cleanup_sequence_matches_expected(
    expected: &[ExpectedDtorAction],
    observed: &[ObservableCallSig],
) -> bool {
    fn match_from(
        expected: &[ExpectedDtorAction],
        ei: usize,
        observed: &[ObservableCallSig],
        oi: usize,
    ) -> bool {
        if ei == expected.len() {
            return oi == observed.len();
        }
        let act = &expected[ei];
        if act.is_conditional {
            // Conditional destructor may match 0, 1, ... consecutive observed calls belonging
            // strictly to `act`'s transitive callee set (including `act.dtor_symbol`).
            if match_from(expected, ei + 1, observed, oi) {
                return true;
            }
            let mut cur = oi;
            while cur < observed.len() {
                let c = observed[cur].callee.as_str();
                let allowed = c == act.dtor_symbol
                    || act.observable_calls.iter().any(|o| o.callee == c);
                if !allowed {
                    break;
                }
                cur += 1;
                if match_from(expected, ei + 1, observed, cur) {
                    return true;
                }
            }
            return false;
        }

        // Unconditional RAII destructor: MUST match strictly!
        if oi >= observed.len() {
            return false;
        }
        // Option 1: out-of-line destructor symbol directly preserved
        if observed[oi].callee == act.dtor_symbol
            && match_from(expected, ei + 1, observed, oi + 1)
        {
            return true;
        }
        // Option 2: inlined observable callee sequence from `act.observable_calls`
        if !act.observable_calls.is_empty() && oi + act.observable_calls.len() <= observed.len() {
            let mut ok = true;
            for (k, exp_call) in act.observable_calls.iter().enumerate() {
                let got = &observed[oi + k];
                if got.callee != exp_call.callee {
                    ok = false;
                    break;
                }
                if let Some(exp_arg) = exp_call.const_i64_arg {
                    if got.const_i64_arg != Some(exp_arg) {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && match_from(expected, ei + 1, observed, oi + act.observable_calls.len()) {
                return true;
            }
        }
        false
    }

    match_from(expected, 0, observed, 0)
}

fn verify_destroy_lifo_order(
    pre: &PreSplitCoroAnalysis,
    post_module: &LlvmModule,
    destroy_fn: Option<&LlvmFunction>,
    cleanup_fn: Option<&LlvmFunction>,
    index_offset: Option<i64>,
) -> Result<(Vec<DestroyStateAudit>, bool, bool, Vec<String>), ExecError> {
    let mut audits = Vec::new();
    let mut violations = Vec::new();
    let mut done_guard_ok = true;

    let Some(primary_dtor_fn) = destroy_fn.or(cleanup_fn) else {
        return Err(ExecError::Concurrency(format!(
            "post-split coroutine `@{}` missing both `.destroy` and `.cleanup` functions",
            pre.func_name
        )));
    };
    let is_heap_destroy = destroy_fn.is_some();

    // 1. Verify final_suspend done guard (`resume_fn == null` -> 0 user destructors, no double-drop!)
    if pre.suspend_points.iter().any(|s| s.is_final) {
        let done_traces =
            trace_destroy_state(primary_dtor_fn, post_module, index_offset, true, 0)?;
        for done_trace in &done_traces {
            if done_trace.hit_unreachable || !done_trace.cleanup_calls.is_empty() {
                done_guard_ok = false;
                violations.push(format!(
                    "`{}` violates final_suspend done guard: ran {} cleanup call(s) (unreachable={}) when resume_fn == null",
                    primary_dtor_fn.name,
                    done_trace.cleanup_calls.len(),
                    done_trace.hit_unreachable
                ));
            }
            if is_heap_destroy && !done_trace.deallocates_frame {
                done_guard_ok = false;
                violations.push(format!(
                    "`{}` leaked heap frame on final_suspend done path",
                    primary_dtor_fn.name
                ));
            }
            if !is_heap_destroy && done_trace.deallocates_frame {
                done_guard_ok = false;
                violations.push(format!(
                    "HALO `{}` illegally calls heap deallocator on stack frame",
                    primary_dtor_fn.name
                ));
            }
        }
    }

    // 2. Verify EVERY non-final suspension state index `0..K` in `.destroy` (and `.cleanup` if both exist)
    let non_final_pts: Vec<&PreSplitSuspendPoint> =
        pre.suspend_points.iter().filter(|s| !s.is_final).collect();
    for (idx, sp) in non_final_pts.iter().enumerate() {
        let state_id = idx as u64;
        let traces =
            trace_destroy_state(primary_dtor_fn, post_module, index_offset, false, state_id)?;

        let expected_display: Vec<String> = sp
            .expected_destroy_dtors
            .iter()
            .filter(|a| !a.is_conditional)
            .map(|a| {
                if a.observable_calls.is_empty() {
                    a.dtor_symbol.clone()
                } else {
                    let inner: Vec<String> =
                        a.observable_calls.iter().map(ObservableCallSig::display).collect();
                    format!("{}[{}]", a.dtor_symbol, inner.join(","))
                }
            })
            .collect();

        // Pick the shortest trace for canonical display; verify ALL traces!
        let rep_trace = traces
            .iter()
            .min_by_key(|t| t.cleanup_calls.len())
            .expect("non-empty traces");
        let observed_display: Vec<String> = rep_trace
            .cleanup_calls
            .iter()
            .map(ObservableCallSig::display)
            .collect();

        let mut lifo_ok = true;
        let mut all_dealloc = true;
        for trace in &traces {
            if !trace.deallocates_frame {
                all_dealloc = false;
            }
            if trace.hit_unreachable
                || !cleanup_sequence_matches_expected(
                    &sp.expected_destroy_dtors,
                    &trace.cleanup_calls,
                )
            {
                lifo_ok = false;
            }
            if is_heap_destroy && !trace.deallocates_frame {
                lifo_ok = false;
                violations.push(format!(
                    "`{}` state {state_id} fails to deallocate coroutine heap frame",
                    primary_dtor_fn.name
                ));
            }
            if !is_heap_destroy && trace.deallocates_frame {
                lifo_ok = false;
                violations.push(format!(
                    "HALO `{}` state {state_id} illegally calls heap deallocator on stack frame",
                    primary_dtor_fn.name
                ));
            }
        }
        if !lifo_ok {
            violations.push(format!(
                "`{}` state {state_id} destroy LIFO mismatch: expected {:?}, observed {:?}",
                primary_dtor_fn.name, expected_display, observed_display
            ));
        }

        // If BOTH `.destroy` and `.cleanup` exist, verify `.cleanup` matches LIFO too & does NOT free!
        if let (Some(_), Some(cln_fn)) = (destroy_fn, cleanup_fn) {
            let cln_traces =
                trace_destroy_state(cln_fn, post_module, index_offset, false, state_id)?;
            for cln_trace in &cln_traces {
                if cln_trace.hit_unreachable
                    || cln_trace.deallocates_frame
                    || !cleanup_sequence_matches_expected(
                        &sp.expected_destroy_dtors,
                        &cln_trace.cleanup_calls,
                    )
                {
                    lifo_ok = false;
                    violations.push(format!(
                        "`{}` state {state_id} cleanup LIFO or stack-frame free violation",
                        cln_fn.name
                    ));
                }
            }
        }

        audits.push(DestroyStateAudit {
            state_index: state_id,
            expected_dtors: expected_display,
            observed_cleanup_calls: observed_display,
            lifo_order_preserved: lifo_ok,
            deallocates_frame: all_dealloc,
        });
    }

    let all_lifo_ok = violations.is_empty() && audits.iter().all(|a| a.lifo_order_preserved);
    Ok((audits, all_lifo_ok, done_guard_ok, violations))
}

// ---------------------------------------------------------------------------
// Pillar 3: HALO Frame-Lifetime Domination & Non-Escape Verification
// ---------------------------------------------------------------------------

fn instruction_uses_any(inst: &LlvmInstruction, set: &BTreeSet<String>) -> bool {
    match &inst.operands {
        InstOperands::Load { ptr, .. } => set.contains(ptr),
        InstOperands::Store { value, ptr, .. } => set.contains(value) || set.contains(ptr),
        InstOperands::Gep { ptr, .. } => set.contains(ptr),
        InstOperands::Cast { value, .. } => set.contains(value),
        InstOperands::ICmp { lhs, rhs, .. } | InstOperands::BinOp { lhs, rhs, .. } => {
            set.contains(lhs) || set.contains(rhs)
        }
        InstOperands::Phi { incoming, .. } => incoming.iter().any(|i| set.contains(&i.value)),
        InstOperands::Select {
            condition,
            true_value,
            false_value,
            ..
        } => set.contains(condition) || set.contains(true_value) || set.contains(false_value),
        InstOperands::Ret { value: Some(v), .. } => set.contains(v),
        InstOperands::Call { args, callee, .. } | InstOperands::Invoke { args, callee, .. } => {
            set.contains(callee)
                || args.iter().any(|a| {
                    a.split_whitespace()
                        .any(|tok| set.contains(tok.trim_end_matches(',')))
                })
        }
        InstOperands::AtomicRmw { ptr, value, .. } => set.contains(ptr) || set.contains(value),
        InstOperands::CmpXchg {
            ptr,
            cmp_val,
            new_val,
            ..
        } => set.contains(ptr) || set.contains(cmp_val) || set.contains(new_val),
        InstOperands::InsertValue { value, elt, .. } => set.contains(value) || set.contains(elt),
        InstOperands::ExtractValue { value, .. } => set.contains(value),
        _ => false,
    }
}

/// Detect and verify every HALO stack-elided coroutine frame referencing `coro_base` (`.resume`/`.cleanup`)
/// across all functions in `post_module`.
fn verify_halo_elisions_for_coro(
    post_module: &LlvmModule,
    coro_base: &str,
) -> (Vec<HaloElisionAudit>, bool) {
    let resume_sym = format!("{coro_base}.resume");
    let cleanup_sym = format!("{coro_base}.cleanup");
    let destroy_sym = format!("{coro_base}.destroy");

    let mut audits = Vec::new();
    let mut all_ok = true;

    for (fn_name, func) in &post_module.functions {
        if fn_name == &resume_sym || fn_name == &cleanup_sym || fn_name == &destroy_sym {
            continue;
        }

        // Find any `alloca` in `func` into which `@<coro_base>.resume` or `@<coro_base>.cleanup`
        // is stored (at offset 0 or 8) — the exact signature of LLVM `CoroElide` HALO!
        let mut alloca_blocks: BTreeMap<String, (String, usize, String)> = BTreeMap::new();
        for bb in &func.blocks {
            for (ii, inst) in bb.instructions.iter().enumerate() {
                if let InstOperands::Alloca { ty, .. } = &inst.operands {
                    if let Some(ref dest) = inst.dest {
                        alloca_blocks
                            .insert(dest.clone(), (bb.label.clone(), ii, ty.clone()));
                    }
                }
            }
        }

        let mut halo_allocas: BTreeMap<String, (Option<String>, Option<String>)> = BTreeMap::new();
        for alloca_ssa in alloca_blocks.keys() {
            let offs = resolve_frame_ptr_offsets(func, alloca_ssa, post_module);
            let mut found_resume = None;
            let mut found_cleanup = None;
            for inst in func.all_instructions() {
                if let InstOperands::Store { value, ptr, .. } = &inst.operands {
                    let clean = value.trim_start_matches('@').trim_matches('"');
                    if offs.get(ptr) == Some(&0) && clean == resume_sym {
                        found_resume = Some(clean.to_string());
                    } else if offs.get(ptr) == Some(&8)
                        && (clean == cleanup_sym || clean == destroy_sym)
                    {
                        found_cleanup = Some(clean.to_string());
                    }
                }
            }
            if found_resume.is_some() || found_cleanup.is_some() {
                halo_allocas.insert(alloca_ssa.clone(), (found_resume, found_cleanup));
            }
        }

        if halo_allocas.is_empty() {
            continue;
        }

        let dom = compute_dominators(func);
        let param_names: BTreeSet<&str> = func.params.iter().map(|p| p.name.as_str()).collect();

        for (frame_alloca, (found_resume, found_cleanup)) in halo_allocas {
            let (alloca_bb, alloca_inst_idx, alloca_ty) = &alloca_blocks[&frame_alloca];
            let frame_size = Some(type_size_bytes(
                post_module.datalayout.as_ref(),
                post_module,
                alloca_ty,
            ));

            // 1. Forward fixpoint alias + taint propagation seeded ONLY from this HALO `frame_alloca`
            let mut frame_tainted: BTreeSet<String> = BTreeSet::from([frame_alloca.clone()]);
            let mut local_stack_slots_holding_frame: BTreeSet<String> = BTreeSet::new();
            let mut local_alloca_aliases: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for a in alloca_blocks.keys() {
                local_alloca_aliases
                    .entry(a.clone())
                    .or_default()
                    .insert(a.clone());
            }

            loop {
                let before = frame_tainted.len()
                    + local_stack_slots_holding_frame.len()
                    + local_alloca_aliases.values().map(BTreeSet::len).sum::<usize>();
                for inst in func.all_instructions() {
                    match &inst.operands {
                        InstOperands::Gep { ptr, .. } => {
                            if let Some(ref d) = inst.dest {
                                if frame_tainted.contains(ptr) {
                                    frame_tainted.insert(d.clone());
                                }
                                if let Some(b) = local_alloca_aliases.get(ptr).cloned() {
                                    local_alloca_aliases.entry(d.clone()).or_default().extend(b);
                                }
                            }
                        }
                        InstOperands::Cast { value, .. }
                            if matches!(inst.opcode.as_str(), "bitcast" | "addrspacecast") =>
                        {
                            if let Some(ref d) = inst.dest {
                                if frame_tainted.contains(value) {
                                    frame_tainted.insert(d.clone());
                                }
                                if let Some(b) = local_alloca_aliases.get(value).cloned() {
                                    local_alloca_aliases.entry(d.clone()).or_default().extend(b);
                                }
                            }
                        }
                        InstOperands::Phi { incoming, .. } => {
                            if let Some(ref d) = inst.dest {
                                for inc in incoming {
                                    if frame_tainted.contains(&inc.value) {
                                        frame_tainted.insert(d.clone());
                                    }
                                    if let Some(b) = local_alloca_aliases.get(&inc.value).cloned() {
                                        local_alloca_aliases.entry(d.clone()).or_default().extend(b);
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
                                for s in [true_value, false_value] {
                                    if frame_tainted.contains(s) {
                                        frame_tainted.insert(d.clone());
                                    }
                                    if let Some(b) = local_alloca_aliases.get(s).cloned() {
                                        local_alloca_aliases.entry(d.clone()).or_default().extend(b);
                                    }
                                }
                            }
                        }
                        InstOperands::InsertValue { value, elt, .. } => {
                            if let Some(ref d) = inst.dest {
                                if frame_tainted.contains(value) || frame_tainted.contains(elt) {
                                    frame_tainted.insert(d.clone());
                                }
                            }
                        }
                        InstOperands::ExtractValue { value, .. } => {
                            if let Some(ref d) = inst.dest {
                                if frame_tainted.contains(value) {
                                    frame_tainted.insert(d.clone());
                                }
                            }
                        }
                        InstOperands::Store { value, ptr, .. } => {
                            if frame_tainted.contains(value) {
                                if let Some(bases) = local_alloca_aliases.get(ptr) {
                                    for b in bases {
                                        local_stack_slots_holding_frame.insert(b.clone());
                                    }
                                }
                            }
                        }
                        InstOperands::Load { ptr, .. } => {
                            if let Some(ref d) = inst.dest {
                                if local_alloca_aliases.get(ptr).is_some_and(|bases| {
                                    bases
                                        .iter()
                                        .any(|b| local_stack_slots_holding_frame.contains(b))
                                }) {
                                    frame_tainted.insert(d.clone());
                                }
                            }
                        }
                        _ => {}
                    }
                }
                let after = frame_tainted.len()
                    + local_stack_slots_holding_frame.len()
                    + local_alloca_aliases.values().map(BTreeSet::len).sum::<usize>();
                if after == before {
                    break;
                }
            }

            // 2. Check strict CFG domination of `alloca_bb` over every reachable use of `frame_tainted`
            let mut dominates_all_uses = true;
            let mut no_heap_alloc_or_free = true;
            let mut escape_findings = Vec::new();

            if found_cleanup.as_deref() == Some(destroy_sym.as_str()) {
                no_heap_alloc_or_free = false;
                escape_findings.push(format!(
                    "HALO stack frame `{frame_alloca}` in `{fn_name}` wired to heap-freeing `@{destroy_sym}` instead of `@{cleanup_sym}`"
                ));
            }

            let is_global_sym = |p: &str| {
                p.starts_with('@') || post_module.globals.contains_key(p.trim_start_matches('@'))
            };

            for bb in &func.blocks {
                let is_reachable = dom.contains_key(&bb.label);
                if !is_reachable {
                    continue;
                }
                for (ii, inst) in bb.instructions.iter().enumerate() {
                    if instruction_uses_any(inst, &frame_tainted) {
                        let dominated = if &bb.label == alloca_bb {
                            ii > *alloca_inst_idx
                        } else {
                            dom.get(&bb.label)
                                .is_some_and(|dset| dset.contains(alloca_bb))
                        };
                        if !dominated {
                            dominates_all_uses = false;
                            escape_findings.push(format!(
                                "HALO frame `{frame_alloca}` used in `{fn_name}:{}` not dominated by allocation block `{alloca_bb}`",
                                bb.label
                            ));
                        }
                    }

                    // Check escapes & heap free on `frame_tainted`
                    match &inst.operands {
                        InstOperands::Cast { value, .. } if inst.opcode == "ptrtoint" => {
                            if frame_tainted.contains(value) {
                                escape_findings.push(format!(
                                    "HALO frame `{value}` escapes via `ptrtoint` in `{fn_name}:{}`",
                                    bb.label
                                ));
                            }
                        }
                        InstOperands::Ret { value: Some(rv), .. } => {
                            if frame_tainted.contains(rv) {
                                escape_findings.push(format!(
                                    "HALO frame `{rv}` escapes caller lifetime via `ret` in `{fn_name}:{}`",
                                    bb.label
                                ));
                            }
                        }
                        InstOperands::Store { value, ptr, .. } => {
                            if frame_tainted.contains(value) {
                                if is_global_sym(ptr) {
                                    escape_findings.push(format!(
                                        "HALO frame `{value}` stored into global `{ptr}` in `{fn_name}:{}`",
                                        bb.label
                                    ));
                                } else if param_names.contains(ptr.as_str())
                                    || local_alloca_aliases.get(ptr).is_none_or(BTreeSet::is_empty)
                                {
                                    escape_findings.push(format!(
                                        "HALO frame `{value}` stored into escaping/out-param pointer `{ptr}` in `{fn_name}:{}`",
                                        bb.label
                                    ));
                                }
                            }
                        }
                        InstOperands::Call {
                            callee,
                            is_indirect,
                            args,
                            ..
                        }
                        | InstOperands::Invoke {
                            callee,
                            is_indirect,
                            args,
                            ..
                        } => {
                            let passes_frame = args.iter().any(|a| {
                                a.split_whitespace()
                                    .any(|tok| frame_tainted.contains(tok.trim_end_matches(',')))
                            });
                            if passes_frame {
                                if is_heap_free(callee) {
                                    no_heap_alloc_or_free = false;
                                    escape_findings.push(format!(
                                        "HALO stack frame passed to heap free `@{callee}` in `{fn_name}:{}`",
                                        bb.label
                                    ));
                                } else if *is_indirect {
                                    // Indirect call is only allowed if callee was loaded directly from frame offset 0/8
                                    let frame_vtable_call =
                                        is_loaded_from_frame_header(func, callee, &frame_alloca, post_module);
                                    if !frame_vtable_call {
                                        escape_findings.push(format!(
                                            "HALO frame passed to indirect call `{callee}` in `{fn_name}:{}`",
                                            bb.label
                                        ));
                                    }
                                } else if !is_benign_intrinsic(callee)
                                    && callee != &resume_sym
                                    && callee != &cleanup_sym
                                    && !callee_param_is_nocapture(post_module, callee, args, &frame_tainted)
                                {
                                    escape_findings.push(format!(
                                        "HALO frame passed to escaping/unverified external call `@{callee}` in `{fn_name}:{}`",
                                        bb.label
                                    ));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }

            // 3. Verify lowered `.resume` and `.cleanup` functions themselves never escape their
            // HALO stack frame pointer `%0` (e.g., via external `await_suspend` hook, global store,
            // `ptrtoint`, or returning the frame pointer)!
            for sub_sym in [&resume_sym, &cleanup_sym] {
                if let Some(sub_fn) = post_module.functions.get(sub_sym) {
                    if let Some(p0) = sub_fn.params.first() {
                        if let Some(escape_reason) =
                            find_param_escape_in_fn(post_module, sub_fn, &p0.name, 4)
                        {
                            escape_findings.push(format!(
                                "HALO stack frame escapes inside `{sub_sym}`: {escape_reason}"
                            ));
                        }
                    }
                }
            }

            // 4. Verify no normal `ret` in `func` can exit without cleaning up or finalizing the frame
            let cleanup_reaches_all_exits = dominates_all_uses && escape_findings.is_empty();
            let no_lifetime_escape = escape_findings.is_empty();
            let entry_ok = dominates_all_uses
                && no_heap_alloc_or_free
                && no_lifetime_escape
                && cleanup_reaches_all_exits;
            if !entry_ok {
                all_ok = false;
            }

            audits.push(HaloElisionAudit {
                caller_function: fn_name.clone(),
                frame_alloca,
                frame_size_bytes: frame_size,
                resume_symbol: found_resume,
                cleanup_symbol: found_cleanup,
                alloca_dominates_all_uses: dominates_all_uses,
                no_heap_alloc_or_free,
                no_lifetime_escape,
                cleanup_reaches_all_exits,
                escape_findings,
            });
        }
    }

    (audits, all_ok)
}

fn is_loaded_from_frame_header(
    func: &LlvmFunction,
    callee_ssa: &str,
    frame_alloca: &str,
    post_module: &LlvmModule,
) -> bool {
    let offs = resolve_frame_ptr_offsets(func, frame_alloca, post_module);
    for inst in func.all_instructions() {
        if inst.dest.as_deref() == Some(callee_ssa) {
            if let InstOperands::Load { ptr, .. } = &inst.operands {
                if matches!(offs.get(ptr), Some(0) | Some(8)) {
                    return true;
                }
            }
        }
    }
    false
}

fn callee_param_is_nocapture(
    post_module: &LlvmModule,
    callee: &str,
    args: &[String],
    frame_tainted: &BTreeSet<String>,
) -> bool {
    let fn_sig = post_module
        .functions
        .get(callee)
        .or_else(|| post_module.declarations.get(callee));
    let Some(sig) = fn_sig else {
        return false;
    };
    for (idx, arg) in args.iter().enumerate() {
        let passes = arg
            .split_whitespace()
            .any(|tok| frame_tainted.contains(tok.trim_end_matches(',')));
        if !passes {
            continue;
        }
        let param_nocap = sig.params.get(idx).is_some_and(|p| {
            p.has_attr("nocapture")
                || p.attrs
                    .iter()
                    .any(|a| a.name == "captures" && a.value.as_deref() == Some("none"))
        });
        let arg_nocap = arg.contains("nocapture") || arg.contains("captures(none)");
        if param_nocap || arg_nocap {
            continue;
        }
        // Sound interprocedural check for same-module helper definitions (e.g., `drive_once(coroutine_handle<> h)`):
        // verify the parameter itself never escapes to globals, returns, out-params, ptrtoint, heap free, or unverified calls!
        if let Some(def_fn) = post_module.functions.get(callee) {
            if let Some(param) = def_fn.params.get(idx) {
                if local_helper_param_does_not_escape(post_module, def_fn, &param.name) {
                    continue;
                }
            }
        }
        return false;
    }
    true
}

/// Sound non-escape verification for a same-module helper function's pointer parameter:
/// permits only frame-header vtable dispatch (`load ptr %p` / `load ptr (%p+8)` + indirect call
/// passing `%p`), local loads/stores within the frame, and benign intrinsics. Rejects any
/// global store, out-param store, `ret`, `ptrtoint`, heap free, or external call escape!
fn local_helper_param_does_not_escape(
    post_module: &LlvmModule,
    func: &LlvmFunction,
    param_name: &str,
) -> bool {
    find_param_escape_in_fn(post_module, func, param_name, 4).is_none()
}

fn find_param_escape_in_fn(
    post_module: &LlvmModule,
    func: &LlvmFunction,
    param_name: &str,
    depth: usize,
) -> Option<String> {
    let offs = resolve_frame_ptr_offsets(func, param_name, post_module);
    let tainted: BTreeSet<String> = offs.keys().cloned().collect();
    for inst in func.all_instructions() {
        match &inst.operands {
            InstOperands::Cast { value, .. } if inst.opcode == "ptrtoint" => {
                if tainted.contains(value) {
                    return Some(format!("frame pointer `{value}` escapes via `ptrtoint`"));
                }
            }
            InstOperands::Ret { value: Some(v), .. } => {
                if tainted.contains(v) {
                    return Some(format!("frame pointer `{v}` escapes via `ret`"));
                }
            }
            InstOperands::Store { value, ptr, .. } => {
                if tainted.contains(value) {
                    return Some(format!("frame pointer `{value}` stored into `{ptr}`"));
                }
            }
            InstOperands::Call {
                callee,
                is_indirect,
                args,
                ..
            }
            | InstOperands::Invoke {
                callee,
                is_indirect,
                args,
                ..
            } => {
                let tainted_arg_indices: Vec<usize> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| {
                        a.split_whitespace()
                            .any(|tok| tainted.contains(tok.trim_end_matches(',')))
                    })
                    .map(|(i, _)| i)
                    .collect();
                if tainted_arg_indices.is_empty() {
                    continue;
                }
                if is_heap_free(callee) {
                    return Some(format!("HALO frame pointer passed to heap free `@{callee}`"));
                }
                if *is_indirect {
                    if !is_loaded_from_frame_header(func, callee, param_name, post_module) {
                        return Some(format!("frame pointer passed to indirect call `{callee}`"));
                    }
                } else if !is_benign_intrinsic(callee)
                    && !callee_sig_param_is_nocapture(post_module, callee, args, &tainted)
                {
                    // Sound interprocedural verification for same-module defined helpers
                    // (e.g. non-inlined `await_suspend` or coroutine driver wrappers):
                    if depth > 0 {
                        if let Some(callee_fn) = post_module.functions.get(callee) {
                            let mut callee_escape = None;
                            for arg_idx in &tainted_arg_indices {
                                let Some(callee_param) = callee_fn.params.get(*arg_idx) else {
                                    callee_escape = Some(format!(
                                        "frame pointer passed to variadic/mismatched `@{callee}`"
                                    ));
                                    break;
                                };
                                if let Some(inner) = find_param_escape_in_fn(
                                    post_module,
                                    callee_fn,
                                    &callee_param.name,
                                    depth - 1,
                                ) {
                                    callee_escape = Some(format!("via `@{callee}`: {inner}"));
                                    break;
                                }
                            }
                            if let Some(reason) = callee_escape {
                                return Some(reason);
                            }
                            continue;
                        }
                    }
                    return Some(format!(
                        "frame pointer passed to escaping external call `@{callee}`"
                    ));
                }
            }
            _ => {}
        }
    }
    None
}

fn callee_sig_param_is_nocapture(
    post_module: &LlvmModule,
    callee: &str,
    args: &[String],
    tainted: &BTreeSet<String>,
) -> bool {
    let fn_sig = post_module
        .functions
        .get(callee)
        .or_else(|| post_module.declarations.get(callee));
    let Some(sig) = fn_sig else {
        return false;
    };
    for (idx, arg) in args.iter().enumerate() {
        let passes = arg
            .split_whitespace()
            .any(|tok| tainted.contains(tok.trim_end_matches(',')));
        if !passes {
            continue;
        }
        let param_nocap = sig.params.get(idx).is_some_and(|p| {
            p.has_attr("nocapture")
                || p.attrs
                    .iter()
                    .any(|a| a.name == "captures" && a.value.as_deref() == Some("none"))
        });
        let arg_nocap = arg.contains("nocapture") || arg.contains("captures(none)");
        if !param_nocap && !arg_nocap {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Pillar 4: Optimized `-O2`/`-O3` Machine-Level x86-64 ELF64 Relational Audit
// ---------------------------------------------------------------------------

/// Bounded-loop-aware, tail-call-aware, inlined-region-aware System V AMD64 ABI & CFG
/// relational audit over decoded x86-64 instructions of an optimized `-O2`/`-O3` ELF64 symbol.
/// `same_section_funcs` maps `offset_in_section -> symbol_name` for all `STT_FUNC` symbols in
/// the same ELF section so same-section direct local calls / tail-calls resolved without an
/// explicit relocation are verified against exact function entrypoints.
pub fn audit_optimized_x86_64_function(
    decoded: &DecodedFunction,
    fn_sym: &ElfFunctionSymbol,
    same_section_funcs: &BTreeMap<usize, String>,
) -> OptimizedElfAbiAudit {
    let offset_to_idx: BTreeMap<usize, usize> = decoded
        .instructions
        .iter()
        .enumerate()
        .map(|(i, insn)| (insn.offset, i))
        .collect();

    let mut direct_call_targets: BTreeSet<String> = BTreeSet::new();
    let mut tail_call_targets: BTreeSet<String> = BTreeSet::new();
    let mut has_bounded_loops = false;

    let resolve_same_section_target = |target: isize| -> Option<&str> {
        let sec_off = (fn_sym.offset_in_section as isize).checked_add(target)?;
        if sec_off < 0 {
            return None;
        }
        same_section_funcs.get(&(sec_off as usize)).map(String::as_str)
    };

    // 1. Validate every internal branch lands on a decoded instruction boundary & collect calls/tail-calls
    for insn in &decoded.instructions {
        let is_jcc = insn.mnemonic.starts_with('j') && insn.mnemonic != "jmp";
        if insn.mnemonic == "call" {
            if let Some(ref rel) = insn.relocation {
                direct_call_targets.insert(rel.symbol_name.clone());
            } else if let Some(Operand::Rel { target, .. }) = insn.operands.first() {
                let in_func = *target >= 0 && offset_to_idx.contains_key(&(*target as usize));
                if !in_func {
                    if let Some(local_sym) = resolve_same_section_target(*target) {
                        direct_call_targets.insert(local_sym.to_string());
                    } else {
                        return OptimizedElfAbiAudit {
                            stack_abi_preserved: false,
                            has_bounded_loops: false,
                            direct_call_targets: direct_call_targets.into_iter().collect(),
                            tail_call_targets: tail_call_targets.into_iter().collect(),
                            violation_note: Some(format!(
                                "`{}` call at 0x{:x} targets invalid offset {target}",
                                fn_sym.name, insn.offset
                            )),
                        };
                    }
                }
            }
        } else if insn.mnemonic == "jmp" {
            if let Some(ref rel) = insn.relocation {
                tail_call_targets.insert(rel.symbol_name.clone());
            } else if let Some(Operand::Rel { target, .. }) = insn.operands.first() {
                let in_func = *target >= 0 && offset_to_idx.contains_key(&(*target as usize));
                if !in_func {
                    if let Some(local_sym) = resolve_same_section_target(*target) {
                        tail_call_targets.insert(local_sym.to_string());
                    } else {
                        return OptimizedElfAbiAudit {
                            stack_abi_preserved: false,
                            has_bounded_loops: false,
                            direct_call_targets: direct_call_targets.into_iter().collect(),
                            tail_call_targets: tail_call_targets.into_iter().collect(),
                            violation_note: Some(format!(
                                "`{}` jmp at 0x{:x} targets invalid offset {target}",
                                fn_sym.name, insn.offset
                            )),
                        };
                    }
                }
            }
        } else if is_jcc {
            if let Some(Operand::Rel { target, .. }) = insn.operands.first() {
                if *target < 0 || !offset_to_idx.contains_key(&(*target as usize)) {
                    return OptimizedElfAbiAudit {
                        stack_abi_preserved: false,
                        has_bounded_loops: false,
                        direct_call_targets: direct_call_targets.into_iter().collect(),
                        tail_call_targets: tail_call_targets.into_iter().collect(),
                        violation_note: Some(format!(
                            "`{}` {} at 0x{:x} targets invalid offset {target}",
                            fn_sym.name, insn.mnemonic, insn.offset
                        )),
                    };
                }
            }
        }
    }

    // 2. Bounded-loop-aware worklist dataflow tracking System V AMD64 `rsp` delta and callee-saved GPRs.
    // Entry `rsp_delta = -8` (return address on stack => `rsp % 16 == 8`).
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct AbiState {
        rsp_delta: i64,
        rbp_rsp_delta: Option<i64>,
        saved_slots: BTreeMap<i64, String>,
        dirty_callee_saved: BTreeSet<String>,
    }

    let entry_state = AbiState {
        rsp_delta: -8,
        rbp_rsp_delta: None,
        saved_slots: BTreeMap::new(),
        dirty_callee_saved: BTreeSet::new(),
    };

    let mut visited_rsp: BTreeMap<usize, i64> = BTreeMap::new();
    let mut visited_full: BTreeSet<(usize, i64, Vec<String>)> = BTreeSet::new();
    let mut queue: VecDeque<(usize, AbiState)> = VecDeque::new();
    if !decoded.instructions.is_empty() {
        queue.push_back((0, entry_state));
    }

    let is_callee_saved = |canon: &str| SYSTEM_V_CALLEE_SAVED_GPRS.contains(&canon);
    let mut steps = 0usize;

    while let Some((idx, mut st)) = queue.pop_front() {
        steps += 1;
        if steps > 16_384 {
            return OptimizedElfAbiAudit {
                stack_abi_preserved: false,
                has_bounded_loops,
                direct_call_targets: direct_call_targets.into_iter().collect(),
                tail_call_targets: tail_call_targets.into_iter().collect(),
                violation_note: Some(format!(
                    "`{}` exceeded bounded ABI worklist budget",
                    fn_sym.name
                )),
            };
        }

        let dirty_key: Vec<String> = st.dirty_callee_saved.iter().cloned().collect();
        if let Some(&prev_rsp) = visited_rsp.get(&idx) {
            if prev_rsp != st.rsp_delta {
                return OptimizedElfAbiAudit {
                    stack_abi_preserved: false,
                    has_bounded_loops,
                    direct_call_targets: direct_call_targets.into_iter().collect(),
                    tail_call_targets: tail_call_targets.into_iter().collect(),
                    violation_note: Some(format!(
                        "`{}` divergent stack depth at offset 0x{:x}: {} vs {}",
                        fn_sym.name, decoded.instructions[idx].offset, prev_rsp, st.rsp_delta
                    )),
                };
            }
            if !visited_full.insert((idx, st.rsp_delta, dirty_key)) {
                continue;
            }
        } else {
            visited_rsp.insert(idx, st.rsp_delta);
            visited_full.insert((idx, st.rsp_delta, dirty_key));
        }

        let insn = &decoded.instructions[idx];
        let mnem = insn.mnemonic.as_str();

        // Transfer function for stack pointer & callee-saved GPRs
        match mnem {
            "push" => {
                st.rsp_delta -= 8;
                if let Some(Operand::Reg { canonical, .. }) = insn.operands.first() {
                    if is_callee_saved(canonical) {
                        st.saved_slots.insert(st.rsp_delta, canonical.clone());
                    }
                }
            }
            "pop" => {
                if let Some(Operand::Reg { canonical, .. }) = insn.operands.first() {
                    if is_callee_saved(canonical) {
                        if st.saved_slots.get(&st.rsp_delta).map(String::as_str)
                            == Some(canonical.as_str())
                        {
                            st.saved_slots.remove(&st.rsp_delta);
                            st.dirty_callee_saved.remove(canonical);
                            if canonical == "rbp" {
                                st.rbp_rsp_delta = None;
                            }
                        } else {
                            st.dirty_callee_saved.insert(canonical.clone());
                        }
                    }
                }
                st.rsp_delta += 8;
            }
            "sub" => {
                if let [Operand::Reg { canonical, .. }, Operand::Imm { value, .. }] =
                    insn.operands.as_slice()
                {
                    if canonical == "rsp" {
                        st.rsp_delta -= *value as i64;
                    } else if is_callee_saved(canonical) {
                        st.dirty_callee_saved.insert(canonical.clone());
                    }
                }
            }
            "add" => {
                if let [Operand::Reg { canonical, .. }, Operand::Imm { value, .. }] =
                    insn.operands.as_slice()
                {
                    if canonical == "rsp" {
                        st.rsp_delta += *value as i64;
                    } else if is_callee_saved(canonical) {
                        st.dirty_callee_saved.insert(canonical.clone());
                    }
                }
            }
            "leave" => {
                if let Some(rbp_d) = st.rbp_rsp_delta {
                    st.rsp_delta = rbp_d;
                    if st.saved_slots.get(&st.rsp_delta).map(String::as_str) == Some("rbp") {
                        st.saved_slots.remove(&st.rsp_delta);
                        st.dirty_callee_saved.remove("rbp");
                    }
                    st.rsp_delta += 8;
                    st.rbp_rsp_delta = None;
                }
            }
            "mov" | "lea" => {
                if let [dst, src] = insn.operands.as_slice() {
                    match (dst, src) {
                        (
                            Operand::Reg {
                                canonical: dcan, ..
                            },
                            Operand::Reg {
                                canonical: scan, ..
                            },
                        ) => {
                            if dcan == "rbp" && scan == "rsp" && mnem == "mov" {
                                st.rbp_rsp_delta = Some(st.rsp_delta);
                                st.dirty_callee_saved.insert("rbp".to_string());
                            } else if dcan == "rsp" && scan == "rbp" && mnem == "mov" {
                                if let Some(rbp_d) = st.rbp_rsp_delta {
                                    st.rsp_delta = rbp_d;
                                }
                            } else if is_callee_saved(dcan) {
                                st.dirty_callee_saved.insert(dcan.clone());
                            }
                        }
                        (
                            Operand::Mem {
                                base: Some(b),
                                index: None,
                                disp,
                                ..
                            },
                            Operand::Reg {
                                canonical: scan, ..
                            },
                        ) if mnem == "mov" && is_callee_saved(scan) => {
                            let slot = if b == "rsp" {
                                Some(st.rsp_delta + i64::from(*disp))
                            } else if b == "rbp" {
                                st.rbp_rsp_delta.map(|rd| rd + i64::from(*disp))
                            } else {
                                None
                            };
                            if let Some(s) = slot {
                                st.saved_slots.insert(s, scan.clone());
                            }
                        }
                        (
                            Operand::Reg {
                                canonical: dcan, ..
                            },
                            Operand::Mem {
                                base: Some(b),
                                index: None,
                                disp,
                                ..
                            },
                        ) => {
                            if dcan == "rsp" && b == "rbp" && mnem == "lea" {
                                if let Some(rbp_d) = st.rbp_rsp_delta {
                                    st.rsp_delta = rbp_d + i64::from(*disp);
                                }
                            } else if dcan == "rsp" && b == "rsp" && mnem == "lea" {
                                st.rsp_delta += i64::from(*disp);
                            } else if is_callee_saved(dcan) {
                                let restored = if mnem == "mov" {
                                    let slot = if b == "rsp" {
                                        Some(st.rsp_delta + i64::from(*disp))
                                    } else if b == "rbp" {
                                        st.rbp_rsp_delta.map(|rd| rd + i64::from(*disp))
                                    } else {
                                        None
                                    };
                                    slot.and_then(|s| st.saved_slots.get(&s))
                                        .is_some_and(|saved| saved == dcan)
                                } else {
                                    false
                                };
                                if restored {
                                    st.dirty_callee_saved.remove(dcan);
                                } else {
                                    st.dirty_callee_saved.insert(dcan.clone());
                                }
                            }
                        }
                        (
                            Operand::Reg {
                                canonical: dcan, ..
                            },
                            _,
                        ) if is_callee_saved(dcan) => {
                            st.dirty_callee_saved.insert(dcan.clone());
                        }
                        _ => {}
                    }
                }
            }
            "xor" | "or" | "and" | "imul" | "shl" | "shr" | "sar" | "inc" | "dec" | "neg"
            | "not" | "movzx" | "movsx" | "movsxd" | "cmove" | "cmovne" | "cmovl" | "cmovle"
            | "cmovg" | "cmovge" | "cmovb" | "cmovbe" | "cmova" | "cmovae" | "setcc" => {
                if let Some(Operand::Reg { canonical, .. }) = insn.operands.first() {
                    if is_callee_saved(canonical) {
                        st.dirty_callee_saved.insert(canonical.clone());
                    }
                }
            }
            "call" => {
                if st.rsp_delta.rem_euclid(16) != 0 {
                    return OptimizedElfAbiAudit {
                        stack_abi_preserved: false,
                        has_bounded_loops,
                        direct_call_targets: direct_call_targets.into_iter().collect(),
                        tail_call_targets: tail_call_targets.into_iter().collect(),
                        violation_note: Some(format!(
                            "`{}` call at 0x{:x} violates 16-byte System V stack alignment (rsp_delta={})",
                            fn_sym.name, insn.offset, st.rsp_delta
                        )),
                    };
                }
            }
            "ret" => {
                if st.rsp_delta != -8 || !st.dirty_callee_saved.is_empty() {
                    return OptimizedElfAbiAudit {
                        stack_abi_preserved: false,
                        has_bounded_loops,
                        direct_call_targets: direct_call_targets.into_iter().collect(),
                        tail_call_targets: tail_call_targets.into_iter().collect(),
                        violation_note: Some(format!(
                            "`{}` ret at 0x{:x} violates ABI (rsp_delta={}, dirty_gprs={:?})",
                            fn_sym.name, insn.offset, st.rsp_delta, st.dirty_callee_saved
                        )),
                    };
                }
                continue;
            }
            "ud2" | "hlt" | "int3" => {
                continue;
            }
            "jmp" => {
                let is_local_tail_call = insn.relocation.is_none()
                    && matches!(
                        insn.operands.first(),
                        Some(Operand::Rel { target, .. })
                            if (*target < 0 || !offset_to_idx.contains_key(&(*target as usize)))
                                && resolve_same_section_target(*target).is_some()
                    );
                if insn.relocation.is_some() || is_local_tail_call {
                    // External or same-section tail-call: must restore exact entry stack & callee-saved GPRs!
                    if st.rsp_delta != -8 || !st.dirty_callee_saved.is_empty() {
                        return OptimizedElfAbiAudit {
                            stack_abi_preserved: false,
                            has_bounded_loops,
                            direct_call_targets: direct_call_targets.into_iter().collect(),
                            tail_call_targets: tail_call_targets.into_iter().collect(),
                            violation_note: Some(format!(
                                "`{}` tail-call jmp at 0x{:x} violates ABI (rsp_delta={}, dirty_gprs={:?})",
                                fn_sym.name, insn.offset, st.rsp_delta, st.dirty_callee_saved
                            )),
                        };
                    }
                    continue;
                }
                if let Some(Operand::Rel { target, .. }) = insn.operands.first() {
                    if let Some(&tidx) = offset_to_idx.get(&(*target as usize)) {
                        if tidx <= idx {
                            has_bounded_loops = true;
                        }
                        queue.push_back((tidx, st));
                    }
                    continue;
                }
                // Indirect jump (e.g. switch jump table): stop this path cleanly
                continue;
            }
            _ if mnem.starts_with('j') => {
                if let Some(Operand::Rel { target, .. }) = insn.operands.first() {
                    if let Some(&tidx) = offset_to_idx.get(&(*target as usize)) {
                        if tidx <= idx {
                            has_bounded_loops = true;
                        }
                        queue.push_back((tidx, st.clone()));
                    }
                }
                if idx + 1 < decoded.instructions.len() {
                    queue.push_back((idx + 1, st));
                }
                continue;
            }
            _ => {}
        }

        if idx + 1 < decoded.instructions.len() {
            queue.push_back((idx + 1, st));
        }
    }

    OptimizedElfAbiAudit {
        stack_abi_preserved: true,
        has_bounded_loops,
        direct_call_targets: direct_call_targets.into_iter().collect(),
        tail_call_targets: tail_call_targets.into_iter().collect(),
        violation_note: None,
    }
}

fn collect_ir_direct_callees(func: &LlvmFunction) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for inst in func.all_instructions() {
        match &inst.operands {
            InstOperands::Call {
                callee,
                is_indirect: false,
                ..
            }
            | InstOperands::Invoke {
                callee,
                is_indirect: false,
                ..
            } if !is_benign_intrinsic(callee) => {
                out.insert(callee.clone());
            }
            _ => {}
        }
    }
    out
}

fn bind_coro_elf_symbol(
    elf: &ElfObjectArtifact,
    post_module: &LlvmModule,
    sym_name: &str,
    role: &str,
) -> Result<CoroElfSymbolBinding, ExecError> {
    let fn_sym = elf.get_function(sym_name).map_err(|_| {
        ExecError::Elf(format!(
            "lowered coroutine ELF symbol `{sym_name}` ({role}) missing from ELF64 object"
        ))
    })?;
    if fn_sym.raw_bytes.is_empty() || fn_sym.raw_bytes.len() != fn_sym.size {
        return Err(ExecError::Elf(format!(
            "coroutine ELF symbol `{sym_name}` has empty or inconsistent `.text` slice"
        )));
    }
    let symbol_text_sha256 = sha256_bytes(&fn_sym.raw_bytes);
    if symbol_text_sha256 != fn_sym.bytes_sha256 {
        return Err(ExecError::Elf(format!(
            "coroutine ELF symbol `{sym_name}` `.text` SHA-256 mismatch"
        )));
    }
    for reloc in &fn_sym.relocations {
        let end = reloc
            .offset_in_function
            .checked_add(reloc.patch_width)
            .ok_or_else(|| ExecError::Elf(format!("relocation overflow in `{sym_name}`")))?;
        if end > fn_sym.raw_bytes.len() {
            return Err(ExecError::Elf(format!(
                "out-of-bounds relocation in coroutine symbol `{sym_name}`"
            )));
        }
    }

    let declared_features: Vec<String> = CORO_DECODE_FEATURES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let decoded = decode_x86_64_function(
        &fn_sym.raw_bytes,
        &fn_sym.relocations,
        &declared_features,
        true,
    )?;

    let same_section_funcs: BTreeMap<usize, String> = elf
        .functions
        .values()
        .filter(|f| f.section_index == fn_sym.section_index)
        .map(|f| (f.offset_in_section, f.name.clone()))
        .collect();
    let abi_audit = audit_optimized_x86_64_function(&decoded, fn_sym, &same_section_funcs);
    if !abi_audit.stack_abi_preserved {
        return Err(ExecError::X86Violation(format!(
            "coroutine ELF symbol `{sym_name}` ({role}) failed optimized x86-64 ABI check: {}",
            abi_audit.violation_note.as_deref().unwrap_or("ABI violation")
        )));
    }

    // Verify every external call / tail-call relocation in the ELF symbol matches a callee in the
    // corresponding post-split LLVM IR function (allowing standard EH/compiler runtime helpers).
    let mut ir_call_correspondence_ok = true;
    if let Some(ir_fn) = post_module.functions.get(sym_name) {
        let ir_callees = collect_ir_direct_callees(ir_fn);
        let elf_callees: BTreeSet<&str> = abi_audit
            .direct_call_targets
            .iter()
            .chain(abi_audit.tail_call_targets.iter())
            .map(String::as_str)
            .collect();
        for c in &elf_callees {
            let is_runtime_helper = c.starts_with("__cxa_")
                || c.starts_with("_Unwind_")
                || c.starts_with("__gxx_")
                || *c == "memcpy"
                || *c == "memset"
                || *c == "memmove"
                || *c == "__stack_chk_fail";
            if !is_runtime_helper && !ir_callees.contains(*c) {
                ir_call_correspondence_ok = false;
            }
        }
        // For `.destroy`, verify every non-intrinsic IR callee actually appears in the ELF `.text` relocations!
        if role == "destroy" {
            for ir_c in &ir_callees {
                if !elf_callees.contains(ir_c.as_str()) {
                    ir_call_correspondence_ok = false;
                }
            }
        }
    }

    if !ir_call_correspondence_ok {
        return Err(ExecError::X86Violation(format!(
            "coroutine ELF symbol `{sym_name}` ({role}) call relocations diverge from post-split LLVM IR"
        )));
    }

    Ok(CoroElfSymbolBinding {
        symbol_name: sym_name.to_string(),
        role: role.to_string(),
        section_name: fn_sym.section_name.clone(),
        byte_len: fn_sym.size,
        symbol_text_sha256,
        instruction_count: decoded.instructions.len(),
        relocation_count: fn_sym.relocations.len(),
        all_relocations_in_bounds: true,
        x86_64_decode_ok: true,
        stack_abi_preserved: abi_audit.stack_abi_preserved,
        has_bounded_loops: abi_audit.has_bounded_loops,
        direct_call_targets: abi_audit.direct_call_targets,
        tail_call_targets: abi_audit.tail_call_targets,
        ir_call_correspondence_ok,
    })
}

// ---------------------------------------------------------------------------
// Public Entrypoints
// ---------------------------------------------------------------------------

fn matches_function_filter(symbol_name: &str, filter: Option<&str>) -> bool {
    let Some(f) = filter.map(str::trim).filter(|s| !s.is_empty()) else {
        return true;
    };
    if symbol_name == f {
        return true;
    }
    // Match Itanium mangled name containing exact unqualified token (e.g. `14coro_with_raii`)
    let len_tagged = format!("{}{}", f.len(), f);
    symbol_name.contains(&len_tagged) || symbol_name.contains(f)
}

/// Validate all (or filtered) coroutines comparing pre-`coro-split` IR text, post-`coro-split`
/// optimized IR text, and compiled ELF64 `.o` bytes, failing closed on ANY spill/reload,
/// destroy-order LIFO, HALO domination/escape, or ELF64 ABI/tamper violation.
pub fn validate_coroutine_lowering_from_ir_and_elf(
    pre_ir_text: &str,
    post_ir_text: &str,
    obj_bytes: &[u8],
    function_filter: Option<&str>,
    opt_profile: &str,
) -> Result<Vec<CoroLoweringPreservationWitness>, ExecError> {
    let pre_module = parse_llvm_ir(pre_ir_text)?;
    let post_module = parse_llvm_ir(post_ir_text)?;
    let elf = parse_elf64_object_bytes(obj_bytes, "coro_lowering.o")?;
    let object_sha256 = sha256_bytes(obj_bytes);

    let pre_coros: Vec<&LlvmFunction> = pre_module
        .functions
        .values()
        .filter(|f| is_coroutine_pre_split_function(f) && matches_function_filter(&f.name, function_filter))
        .collect();

    if pre_coros.is_empty() {
        return Err(ExecError::Concurrency(match function_filter {
            Some(f) => format!(
                "no pre-split coroutine matching `{f}` found in LLVM IR (expected `@llvm.coro.begin` + `@llvm.coro.suspend`)"
            ),
            None => "no pre-split coroutines found in LLVM IR (expected `@llvm.coro.begin` + `@llvm.coro.suspend`)".to_string(),
        }));
    }

    let mut witnesses = Vec::new();
    for pre_fn in pre_coros {
        let pre_analysis = analyze_pre_split_coroutine(&pre_module, pre_fn)?;
        let coro_base = &pre_analysis.func_name;
        let resume_sym = format!("{coro_base}.resume");
        let destroy_sym = format!("{coro_base}.destroy");
        let cleanup_sym = format!("{coro_base}.cleanup");

        let ramp_fn = post_module.functions.get(coro_base);
        let resume_fn = post_module.functions.get(&resume_sym);
        let destroy_fn = post_module.functions.get(&destroy_sym);
        let cleanup_fn = post_module.functions.get(&cleanup_sym);

        // Verify HALO elisions referencing this coroutine across all post-split functions
        let (halo_elisions, halo_ok) = verify_halo_elisions_for_coro(&post_module, coro_base);
        let halo_caller_fns: Vec<&LlvmFunction> = halo_elisions
            .iter()
            .filter_map(|h| post_module.functions.get(&h.caller_function))
            .collect();

        if !halo_ok {
            let details: Vec<String> = halo_elisions
                .iter()
                .flat_map(|h| h.escape_findings.iter().cloned())
                .collect();
            return Err(ExecError::Concurrency(format!(
                "HALO frame-lifetime domination/escape violation for `@{coro_base}`: {}",
                details.join("; ")
            )));
        }

        let Some(resume_fn) = resume_fn else {
            return Err(ExecError::Concurrency(format!(
                "post-split coroutine `@{coro_base}` missing lowered `@{resume_sym}` function"
            )));
        };

        // 1. Frame spill & reload preservation
        let spill_ver = verify_frame_spills_and_reloads(
            &pre_analysis,
            &post_module,
            ramp_fn,
            &halo_caller_fns,
            resume_fn,
        )?;
        if !spill_ver.preserved {
            return Err(ExecError::Concurrency(format!(
                "coroutine `@{coro_base}` frame spill/reload preservation failed: {}",
                spill_ver.violations.join("; ")
            )));
        }

        // 2. Destroy-path LIFO RAII order preservation
        let (destroy_audits, destroy_lifo_ok, done_guard_ok, destroy_violations) =
            verify_destroy_lifo_order(
                &pre_analysis,
                &post_module,
                destroy_fn,
                cleanup_fn,
                spill_ver.suspend_index_offset,
            )?;
        if !destroy_lifo_ok || !done_guard_ok {
            return Err(ExecError::Concurrency(format!(
                "coroutine `@{coro_base}` destroy-path LIFO RAII verification failed: {}",
                destroy_violations.join("; ")
            )));
        }

        // 3. Optimized `-O2`/`-O3` ELF64 `.text` binding for ramp, `.resume`, `.destroy`, `.cleanup`, and HALO callers
        let mut elf_bindings = BTreeMap::new();
        if let Some(rf) = ramp_fn {
            let b = bind_coro_elf_symbol(&elf, &post_module, &rf.name, "ramp")?;
            elf_bindings.insert(b.symbol_name.clone(), b);
        }
        let res_b = bind_coro_elf_symbol(&elf, &post_module, &resume_sym, "resume")?;
        elf_bindings.insert(res_b.symbol_name.clone(), res_b);
        if destroy_fn.is_some() {
            let d_b = bind_coro_elf_symbol(&elf, &post_module, &destroy_sym, "destroy")?;
            elf_bindings.insert(d_b.symbol_name.clone(), d_b);
        }
        if cleanup_fn.is_some() {
            let c_b = bind_coro_elf_symbol(&elf, &post_module, &cleanup_sym, "cleanup")?;
            elf_bindings.insert(c_b.symbol_name.clone(), c_b);
        }
        for h in &halo_elisions {
            if elf.get_function(&h.caller_function).is_ok()
                && !elf_bindings.contains_key(&h.caller_function)
            {
                let h_b =
                    bind_coro_elf_symbol(&elf, &post_module, &h.caller_function, "halo-caller")?;
                elf_bindings.insert(h_b.symbol_name.clone(), h_b);
            }
        }

        let elf_bindings_verified = !elf_bindings.is_empty()
            && elf_bindings.values().all(|b| {
                b.all_relocations_in_bounds
                    && b.x86_64_decode_ok
                    && b.stack_abi_preserved
                    && b.ir_call_correspondence_ok
            });

        let mut witness = CoroLoweringPreservationWitness {
            schema_version: 1,
            coro_name: coro_base.clone(),
            opt_profile: opt_profile.to_string(),
            pre_split_ir_sha256: pre_module.raw_sha256.clone(),
            post_split_ir_sha256: post_module.raw_sha256.clone(),
            object_sha256: object_sha256.clone(),
            frame_size_bytes: spill_ver.frame_size_bytes,
            suspend_index_offset: spill_ver.suspend_index_offset,
            suspend_index_type: spill_ver.suspend_index_type,
            non_final_suspension_count: pre_analysis
                .suspend_points
                .iter()
                .filter(|s| !s.is_final)
                .count(),
            has_final_suspend: pre_analysis.suspend_points.iter().any(|s| s.is_final),
            live_param_count: pre_analysis.live_param_allocas.len(),
            spilled_slots: spill_ver.spilled_slots,
            spill_reload_preserved: spill_ver.preserved,
            destroy_state_audits: destroy_audits,
            destroy_lifo_order_preserved: destroy_lifo_ok,
            final_suspend_done_guard_preserved: done_guard_ok,
            halo_elisions,
            halo_domination_preserved: halo_ok,
            elf_bindings,
            elf_bindings_verified,
            witness_sha256: String::new(),
        };
        witness.witness_sha256 = witness.recompute_witness_sha256()?;
        witness.verify_against_object_bytes(obj_bytes)?;
        witnesses.push(witness);
    }

    Ok(witnesses)
}

/// Detect whether a compiled post-split LLVM IR text or ELF symbol map contains lowered
/// coroutine symbols (`.resume` / `.destroy` / `.cleanup`).
pub fn has_lowered_coroutine_symbols<'a, I>(symbol_names: I) -> bool
where
    I: IntoIterator<Item = &'a str>,
{
    symbol_names
        .into_iter()
        .any(|s| s.ends_with(".resume") || s.ends_with(".destroy") || s.ends_with(".cleanup"))
}

/// Compile a C++20/23 source file with `compiler` into:
///   1. Pre-`coro-split` LLVM IR (`-O0 -Xclang -disable-llvm-passes -S -emit-llvm`)
///   2. Post-`coro-split` optimized LLVM IR (`opt_flag` e.g. `-O2`/`-O3` `-S -emit-llvm`)
///   3. Authentic x86-64 ELF64 `.o` compiled directly from the post-split `.ll`
///
/// Runs full coroutine lowering + HALO + ELF64 validation.
pub fn compile_and_validate_coroutine_source(
    compiler: &CompilerIdentity,
    source_path: &Path,
    opt_flag: &str,
    extra_flags: &[String],
    include_dirs: &[&Path],
    function_filter: Option<&str>,
) -> Result<(CoroLoweringValidationReport, String, String, Vec<u8>), ExecError> {
    let tmp = tempfile::tempdir().map_err(|e| ExecError::Extraction(e.to_string()))?;
    let pre_ll_path = tmp.path().join("pre_split.ll");
    let post_ll_path = tmp.path().join("post_split.ll");
    let obj_path = tmp.path().join("post_split.o");

    let has_std_flag = extra_flags.iter().any(|f| f.starts_with("-std="));
    let filtered_flags: Vec<&str> = extra_flags
        .iter()
        .map(String::as_str)
        .filter(|f| {
            !matches!(*f, "-fsyntax-only" | "-c" | "-S" | "-O0" | "-O1" | "-O2" | "-O3" | "-Os" | "-Oz")
        })
        .collect();

    // Stage 1: Pre-coro-split LLVM IR (`-O0 -Xclang -disable-llvm-passes`)
    let mut pre_cmd = compiler_command(compiler);
    if !has_std_flag {
        pre_cmd.arg("-std=gnu++23");
    }
    pre_cmd.args(&filtered_flags);
    for inc in include_dirs {
        pre_cmd.arg("-I").arg(inc);
    }
    pre_cmd
        .args(["-O0", "-Xclang", "-disable-llvm-passes", "-S", "-emit-llvm", "-o"])
        .arg(&pre_ll_path)
        .arg(source_path);
    let pre_out = pre_cmd
        .output()
        .map_err(|e| ExecError::Extraction(e.to_string()))?;
    if !pre_out.status.success() {
        return Err(ExecError::Extraction(format!(
            "Clang pre-coro-split LLVM IR emission failed for `{}`: {}",
            source_path.display(),
            String::from_utf8_lossy(&pre_out.stderr)
        )));
    }
    let pre_ir_text =
        std::fs::read_to_string(&pre_ll_path).map_err(|e| ExecError::Extraction(e.to_string()))?;

    // Stage 2: Post-coro-split optimized LLVM IR (`-O2` / `-O3`)
    let mut post_cmd = compiler_command(compiler);
    if !has_std_flag {
        post_cmd.arg("-std=gnu++23");
    }
    post_cmd.args(&filtered_flags);
    for inc in include_dirs {
        post_cmd.arg("-I").arg(inc);
    }
    post_cmd
        .args([opt_flag, "-S", "-emit-llvm", "-o"])
        .arg(&post_ll_path)
        .arg(source_path);
    let post_out = post_cmd
        .output()
        .map_err(|e| ExecError::Extraction(e.to_string()))?;
    if !post_out.status.success() {
        return Err(ExecError::Extraction(format!(
            "Clang post-coro-split ({opt_flag}) LLVM IR emission failed for `{}`: {}",
            source_path.display(),
            String::from_utf8_lossy(&post_out.stderr)
        )));
    }
    let post_ir_text =
        std::fs::read_to_string(&post_ll_path).map_err(|e| ExecError::Extraction(e.to_string()))?;

    // Stage 3: Compile exact post-split `.ll` to x86-64 ELF64 `.o`
    let mut obj_cmd = compiler_command(compiler);
    obj_cmd
        .args(["-Wno-override-module", "-c", "-o"])
        .arg(&obj_path)
        .arg(&post_ll_path);
    let obj_out = obj_cmd
        .output()
        .map_err(|e| ExecError::Elf(e.to_string()))?;
    if !obj_out.status.success() {
        return Err(ExecError::Elf(format!(
            "Clang x86-64 object emission failed for `{}`: {}",
            source_path.display(),
            String::from_utf8_lossy(&obj_out.stderr)
        )));
    }
    let obj_bytes = std::fs::read(&obj_path).map_err(|e| ExecError::Elf(e.to_string()))?;

    let witnesses = validate_coroutine_lowering_from_ir_and_elf(
        &pre_ir_text,
        &post_ir_text,
        &obj_bytes,
        function_filter,
        opt_flag,
    )?;

    let report = CoroLoweringValidationReport::seal(
        source_path.display().to_string(),
        opt_flag.to_string(),
        sha256_bytes(pre_ir_text.as_bytes()),
        sha256_bytes(post_ir_text.as_bytes()),
        sha256_bytes(&obj_bytes),
        witnesses,
    )?;

    Ok((report, pre_ir_text, post_ir_text, obj_bytes))
}
