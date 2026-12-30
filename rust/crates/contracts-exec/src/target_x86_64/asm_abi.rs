//! Machine-level x86-64 inline assembly & System V AMD64 context-switch ABI verifier (#597).
//!
//! Operates directly on raw ELF64 `.text` bytes decoded via `target_x86_64::decoder` —
//! never trusting source comments, `objdump` text, or coarse AST flags.
//!
//! Verifies:
//! 1. **`ContextSwitch` (`verify_context_switch_abi`)**:
//!    - Direct stack-based or context-struct switches: every System V AMD64 callee-saved GPR
//!      (`rbx`, `rbp`, `r12`..`r15`) and any saved control/status word (`mxcsr`, `x87-fcw`) is
//!      symmetrically saved into the outgoing stack/context and restored from the identical
//!      slot/offset on the incoming stack/context, with exact stack-pointer balance, 16-byte
//!      System V ABI alignment, zero red-zone corruption, and zero unintended control-flow escape.
//!    - Delegated runtime-switch trampolines (e.g. wrappers calling `_setjmp`/`longjmp`/
//!      `swapcontext`/`setcontext`): full CFG dataflow verification that every modified
//!      callee-saved GPR is symmetrically saved & restored across all exits, every `call` site
//!      obeys 16-byte stack alignment (`rsp % 16 == 0`), every `ret`/tail-call restores exact
//!      entry `rsp`, zero red-zone corruption occurs, and external runtime switch callees are
//!      explicitly recorded in the witness.
//! 2. **`MemoryBarrier` (`verify_memory_barrier_asm`)**:
//!    - Explicit hardware memory-ordering / spin-wait instruction (`mfence`, `lfence`, `sfence`,
//!      `pause`, or `lock or [mem], 0`) is present in the decoded ELF `.text` slice with
//!      preserved ABI invariants and zero unintended control-flow escape.
//! 3. **`AtomicOp` (`verify_atomic_op_asm`)**:
//!    - Explicit `lock`-prefixed RMW (`lock cmpxchg`, `lock xadd`, `lock add/sub/or/and/xor/
//!      inc/dec/bts/btr/btc`, `lock cmpxchg8b/16b`) or memory-operand `xchg` is present with
//!      zero unintended control-flow escape.
//! 4. **`BitOp` (`verify_bit_op_asm`)**:
//!    - Explicit hardware bit-manipulation instruction (`bsf`, `bsr`, `tzcnt`, `lzcnt`,
//!      `popcnt`, `bt`, `bts`, `btr`, `btc`, `bswap`) is present with zero unintended
//!      control-flow escape.
//!
//! Every passing check emits a serializable `AsmPreservationWitness` cryptographically bound via
//! SHA-256 to the exact ELF64 symbol `.text` slice and fails closed on any 1-bit tamper.

use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, sha256_bytes};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::error::ExecError;
use crate::target_x86_64::decoder::{decode_x86_64_function, DecodedFunction, DecodedInstruction, Operand};
use crate::target_x86_64::elf_obj::{ElfObjectArtifact, ElfRelocation};

/// System V AMD64 ABI callee-saved general-purpose registers.
pub const SYSTEM_V_CALLEE_SAVED_GPRS: [&str; 6] = ["rbx", "rbp", "r12", "r13", "r14", "r15"];

const ASM_ABI_DECODE_FEATURES: &[&str] = &[
    "x86-64", "cmov", "ibt", "sse2", "bmi1", "bmi2", "lzcnt", "popcnt",
];

/// Classification of machine-level inline assembly / low-level ABI contracts verified directly
/// from decoded ELF64 `.text` bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AsmAbiKind {
    /// System V AMD64 cooperative fiber / coroutine context-switch routine.
    ContextSwitch,
    /// Explicit CPU memory-ordering fence / barrier or spin-wait pause (`mfence`/`lfence`/`sfence`/`pause`/`lock or [mem], 0`).
    MemoryBarrier,
    /// Atomic read-modify-write instruction (`lock`-prefixed RMW or memory `xchg`).
    AtomicOp,
    /// Hardware bit-manipulation instruction (`bsf`/`bsr`/`lzcnt`/`tzcnt`/`popcnt`/`bt`/`bts`/`btr`/`btc`/`bswap`).
    BitOp,
}

impl AsmAbiKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ContextSwitch => "context-switch",
            Self::MemoryBarrier => "memory-barrier",
            Self::AtomicOp => "atomic-op",
            Self::BitOp => "bit-op",
        }
    }
}

/// How a verified context-switch symbol transfers control across stacks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ContextSwitchMode {
    /// Direct stack-pointer swap: saves all 6 System V callee-saved GPRs (and any control words)
    /// onto the outgoing stack, saves `rsp`, loads incoming `rsp`, and restores all slots
    /// symmetrically from the incoming stack.
    DirectStackSwitch,
    /// Direct context-struct switch: saves all 6 System V callee-saved GPRs, `rsp` (and any
    /// control words) into an outgoing context struct pointer and restores them from identical
    /// offsets in the incoming context struct pointer.
    DirectStructSwitch,
    /// Compiled ABI trampoline that preserves all modified callee-saved GPRs, 16-byte stack
    /// alignment across all call/tail-call boundaries, and zero red-zone corruption while
    /// delegating the low-level stack jump to explicit external runtime switch symbols.
    DelegatedRuntimeSwitch,
}

impl ContextSwitchMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DirectStackSwitch => "direct-stack-switch",
            Self::DirectStructSwitch => "direct-struct-switch",
            Self::DelegatedRuntimeSwitch => "delegated-runtime-switch",
        }
    }
}

/// Serializable, SHA-256-sealed machine-level ABI preservation witness bound to an exact
/// ELF64 `.text` symbol byte slice.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AsmPreservationWitness {
    pub symbol_name: String,
    pub section_name: String,
    pub abi_kind: AsmAbiKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub context_switch_mode: Option<ContextSwitchMode>,
    pub byte_len: usize,
    pub symbol_text_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub object_sha256: Option<String>,
    pub instruction_count: usize,
    pub required_features: Vec<String>,
    #[serde(default)]
    pub preserved_callee_saved_gprs: Vec<String>,
    #[serde(default)]
    pub preserved_control_words: Vec<String>,
    pub stack_alignment_preserved: bool,
    pub red_zone_preserved: bool,
    #[serde(default)]
    pub verified_instructions: Vec<String>,
    #[serde(default)]
    pub delegated_switch_callees: Vec<String>,
    pub no_unintended_control_flow_escape: bool,
    pub witness_sha256: String,
}

#[derive(Serialize)]
struct WitnessDigestPayload<'a> {
    symbol_name: &'a str,
    section_name: &'a str,
    abi_kind: AsmAbiKind,
    context_switch_mode: Option<ContextSwitchMode>,
    byte_len: usize,
    symbol_text_sha256: &'a str,
    object_sha256: &'a Option<String>,
    instruction_count: usize,
    required_features: &'a [String],
    preserved_callee_saved_gprs: &'a [String],
    preserved_control_words: &'a [String],
    stack_alignment_preserved: bool,
    red_zone_preserved: bool,
    verified_instructions: &'a [String],
    delegated_switch_callees: &'a [String],
    no_unintended_control_flow_escape: bool,
}

impl AsmPreservationWitness {
    fn recompute_witness_sha256(&self) -> Result<String, ExecError> {
        let payload = WitnessDigestPayload {
            symbol_name: &self.symbol_name,
            section_name: &self.section_name,
            abi_kind: self.abi_kind,
            context_switch_mode: self.context_switch_mode,
            byte_len: self.byte_len,
            symbol_text_sha256: &self.symbol_text_sha256,
            object_sha256: &self.object_sha256,
            instruction_count: self.instruction_count,
            required_features: &self.required_features,
            preserved_callee_saved_gprs: &self.preserved_callee_saved_gprs,
            preserved_control_words: &self.preserved_control_words,
            stack_alignment_preserved: self.stack_alignment_preserved,
            red_zone_preserved: self.red_zone_preserved,
            verified_instructions: &self.verified_instructions,
            delegated_switch_callees: &self.delegated_switch_callees,
            no_unintended_control_flow_escape: self.no_unintended_control_flow_escape,
        };
        Ok(canonical_json_sha256(&payload)?)
    }

    /// Fail-closed integrity check binding this witness to the exact ELF64 `.text` bytes of
    /// `self.symbol_name`. Any 1-bit tamper in either the witness or `.text` fails closed.
    pub fn verify_against_bytes(&self, symbol_text_bytes: &[u8]) -> Result<(), ExecError> {
        if !is_valid_sha256_hex(&self.symbol_text_sha256) {
            return Err(ExecError::ReceiptIntegrity(format!(
                "AsmPreservationWitness `{}` has malformed symbol_text_sha256",
                self.symbol_name
            )));
        }
        if !is_valid_sha256_hex(&self.witness_sha256) {
            return Err(ExecError::ReceiptIntegrity(format!(
                "AsmPreservationWitness `{}` has malformed witness_sha256",
                self.symbol_name
            )));
        }
        if self.byte_len != symbol_text_bytes.len() {
            return Err(ExecError::ReceiptIntegrity(format!(
                "AsmPreservationWitness `{}` byte_len mismatch: expected {}, observed {}",
                self.symbol_name,
                self.byte_len,
                symbol_text_bytes.len()
            )));
        }
        let observed_text_sha = sha256_bytes(symbol_text_bytes);
        if observed_text_sha != self.symbol_text_sha256 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "AsmPreservationWitness `{}` `.text` tamper detected: expected {}, observed {observed_text_sha}",
                self.symbol_name, self.symbol_text_sha256
            )));
        }
        let expected_witness_sha = self.recompute_witness_sha256()?;
        if expected_witness_sha != self.witness_sha256 {
            return Err(ExecError::ReceiptIntegrity(format!(
                "AsmPreservationWitness `{}` digest tamper detected: expected {expected_witness_sha}, observed {}",
                self.symbol_name, self.witness_sha256
            )));
        }
        if !self.stack_alignment_preserved
            || !self.red_zone_preserved
            || !self.no_unintended_control_flow_escape
        {
            return Err(ExecError::ReceiptIntegrity(format!(
                "AsmPreservationWitness `{}` records failed invariant flags",
                self.symbol_name
            )));
        }
        Ok(())
    }

    /// Fail-closed integrity check binding this witness against a parsed `ElfObjectArtifact`.
    pub fn verify_against_elf(&self, object: &ElfObjectArtifact) -> Result<(), ExecError> {
        if let Some(ref expected_obj_sha) = self.object_sha256 {
            if expected_obj_sha != &object.object_sha256 {
                return Err(ExecError::ReceiptIntegrity(format!(
                    "AsmPreservationWitness `{}` object SHA-256 mismatch: expected {expected_obj_sha}, observed {}",
                    self.symbol_name, object.object_sha256
                )));
            }
        }
        let sym = object.get_function(&self.symbol_name)?;
        self.verify_against_bytes(&sym.raw_bytes)
    }
}

#[allow(clippy::too_many_arguments)]
fn seal_witness(
    symbol_name: &str,
    section_name: &str,
    abi_kind: AsmAbiKind,
    context_switch_mode: Option<ContextSwitchMode>,
    raw_bytes: &[u8],
    object_sha256: Option<String>,
    decoded: &DecodedFunction,
    preserved_callee_saved_gprs: Vec<String>,
    preserved_control_words: Vec<String>,
    verified_instructions: Vec<String>,
    delegated_switch_callees: Vec<String>,
) -> Result<AsmPreservationWitness, ExecError> {
    let symbol_text_sha256 = sha256_bytes(raw_bytes);
    let mut witness = AsmPreservationWitness {
        symbol_name: symbol_name.to_string(),
        section_name: section_name.to_string(),
        abi_kind,
        context_switch_mode,
        byte_len: raw_bytes.len(),
        symbol_text_sha256,
        object_sha256,
        instruction_count: decoded.instructions.len(),
        required_features: decoded.required_features.clone(),
        preserved_callee_saved_gprs,
        preserved_control_words,
        stack_alignment_preserved: true,
        red_zone_preserved: true,
        verified_instructions,
        delegated_switch_callees,
        no_unintended_control_flow_escape: true,
        witness_sha256: String::new(),
    };
    witness.witness_sha256 = witness.recompute_witness_sha256()?;
    Ok(witness)
}

fn is_callee_saved_gpr(reg: &str) -> bool {
    SYSTEM_V_CALLEE_SAVED_GPRS.contains(&reg)
}

fn reg_canonical(op: &Operand) -> Option<&str> {
    match op {
        Operand::Reg { canonical, .. } => Some(canonical.as_str()),
        _ => None,
    }
}

fn reg_64(op: &Operand) -> Option<&str> {
    match op {
        Operand::Reg {
            canonical, bits: 64, ..
        } => Some(canonical.as_str()),
        _ => None,
    }
}

fn is_leaf_lock_or_zero_red_zone_fence(insn: &DecodedInstruction) -> bool {
    if !insn.lock_prefix || insn.mnemonic != "or" {
        return false;
    }
    let is_red_zone_rsp = matches!(
        insn.operands.first(),
        Some(Operand::Mem {
            base: Some(b),
            index: None,
            disp,
            ..
        }) if b == "rsp" && (-128..0).contains(disp)
    );
    let is_zero_imm = matches!(insn.operands.get(1), Some(Operand::Imm { value: 0, .. }));
    is_red_zone_rsp && is_zero_imm
}

/// Fail closed if any instruction accesses the System V red zone `[rsp - 128, rsp)`.
/// For true leaf barrier functions (no calls, no stack switches), LLVM's canonical
/// `lock orl $0, -4(%rsp)` SeqCst fence is explicitly permitted.
fn check_red_zone(
    symbol_name: &str,
    decoded: &DecodedFunction,
    allow_leaf_lock_or_zero: bool,
) -> Result<(), ExecError> {
    let has_call = decoded.instructions.iter().any(|i| i.mnemonic == "call");
    for insn in &decoded.instructions {
        if insn.mnemonic == "lea" {
            continue;
        }
        if allow_leaf_lock_or_zero && !has_call && is_leaf_lock_or_zero_red_zone_fence(insn) {
            continue;
        }
        for op in &insn.operands {
            if let Operand::Mem {
                base: Some(base),
                disp,
                ..
            } = op
            {
                if base == "rsp" && *disp < 0 {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` accesses System V red zone [rsp {disp}] at offset 0x{:x} (`{}`)",
                        insn.offset, insn.mnemonic
                    )));
                }
            }
        }
    }
    Ok(())
}

/// Return canonical 64-bit register names modified by `insn` (excluding stack-pointer `rsp`
/// and `pop` which is handled explicitly).
fn modified_gprs(insn: &DecodedInstruction) -> Vec<&str> {
    let m = insn.mnemonic.as_str();
    match m {
        "nop" | "endbr64" | "pause" | "mfence" | "lfence" | "sfence" | "fwait" | "ret" | "jmp"
        | "call" | "ud2" | "cmp" | "test" | "bt" | "push" | "stmxcsr" | "ldmxcsr" | "fnstcw"
        | "fldcw" => vec![],
        m if m.starts_with('j') => vec![],
        "xchg" | "xadd" => {
            let mut out = Vec::new();
            for op in &insn.operands {
                if let Some(r) = reg_canonical(op) {
                    out.push(r);
                }
            }
            out
        }
        "cmpxchg" => {
            let mut out = vec!["rax"];
            if let Some(r) = insn.operands.first().and_then(reg_canonical) {
                out.push(r);
            }
            out
        }
        "cmpxchg8b" | "cmpxchg16b" | "mul" | "div" | "idiv" => vec!["rax", "rdx"],
        "cdqe" | "cwde" => vec!["rax"],
        "cdq" | "cqo" => vec!["rdx"],
        "leave" => vec!["rbp"],
        _ => insn
            .operands
            .first()
            .and_then(reg_canonical)
            .into_iter()
            .collect(),
    }
}

fn is_noreturn_symbol(sym: &str) -> bool {
    matches!(
        sym,
        "longjmp"
            | "_longjmp"
            | "__longjmp_chk"
            | "siglongjmp"
            | "setcontext"
            | "abort"
            | "exit"
            | "_exit"
            | "_Exit"
            | "__cxa_throw"
            | "_Unwind_Resume"
            | "__stack_chk_fail"
            | "__assert_fail"
    ) || sym.contains("final_switch_out")
}

fn is_runtime_switch_symbol(sym: &str) -> bool {
    matches!(
        sym,
        "setjmp"
            | "_setjmp"
            | "sigsetjmp"
            | "__sigsetjmp"
            | "longjmp"
            | "_longjmp"
            | "__longjmp_chk"
            | "siglongjmp"
            | "swapcontext"
            | "setcontext"
            | "getcontext"
            | "makecontext"
            | "jump_fcontext"
            | "ontop_fcontext"
    ) || sym.contains("jmp_buf_link")
        || sym.contains("switch_in")
        || sym.contains("switch_out")
        || sym.contains("switch_context")
        || sym.contains("fcontext")
}

/// Returns `true` if `insn` loads `rsp` from a non-`rsp`, non-`rbp` register or from a
/// non-stack memory address (i.e. performs a direct stack switch).
fn is_direct_rsp_reload(insn: &DecodedInstruction) -> bool {
    if insn.mnemonic == "mov"
        && insn.op_bits == 64
        && insn.operands.first().and_then(reg_64) == Some("rsp")
    {
        return match insn.operands.get(1) {
            Some(Operand::Reg {
                canonical, bits: 64, ..
            }) => canonical != "rsp" && canonical != "rbp",
            Some(Operand::Mem {
                base, rip_relative, ..
            }) => *rip_relative || base.as_deref().is_some_and(|b| b != "rsp" && b != "rbp"),
            _ => false,
        };
    }
    if insn.mnemonic == "xchg" && insn.op_bits == 64 {
        return insn.operands.iter().any(|o| reg_64(o) == Some("rsp"));
    }
    false
}

/// Extract `(base_reg, disp)` if `op` is a simple `[base + disp]` memory operand (no index, not RIP-rel).
fn base_disp_mem(op: &Operand) -> Option<(&str, i32)> {
    match op {
        Operand::Mem {
            base: Some(b),
            index: None,
            disp,
            rip_relative: false,
            ..
        } => Some((b.as_str(), *disp)),
        _ => None,
    }
}

/// Verify a direct stack-based context switch (push / `mov [rsp+d]` saves -> `mov [from], rsp`
/// -> `mov rsp, to` -> symmetric pop / `mov reg, [rsp+d]` restores -> `ret`).
fn verify_direct_stack_switch(
    symbol_name: &str,
    section_name: &str,
    raw_bytes: &[u8],
    object_sha256: Option<String>,
    decoded: &DecodedFunction,
    switch_idx: usize,
) -> Result<AsmPreservationWitness, ExecError> {
    let mut rsp_delta: i64 = 0;
    let mut saved_gprs: BTreeMap<String, i64> = BTreeMap::new();
    let mut saved_ctrl: BTreeMap<String, i64> = BTreeMap::new();
    let mut modified_before_save: BTreeSet<String> = BTreeSet::new();
    let mut saved_rsp_delta: Option<i64> = None;
    let mut verified_insns: Vec<String> = Vec::new();

    // Phase 1: outgoing context save before `switch_idx`.
    for insn in &decoded.instructions[..switch_idx] {
        let m = insn.mnemonic.as_str();
        if m == "ud2" || m == "ret" || m == "jmp" || m.starts_with('j') {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` has unexpected control-flow `{m}` before stack switch at offset 0x{:x}",
                insn.offset
            )));
        }
        if m == "call" {
            if (8 + rsp_delta).rem_euclid(16) != 0 {
                return Err(ExecError::X86Violation(format!(
                    "`{symbol_name}` breaks 16-byte stack alignment before `call` at offset 0x{:x} (rsp_delta={rsp_delta})",
                    insn.offset
                )));
            }
            continue;
        }
        match m {
            "push" => {
                rsp_delta -= 8;
                if let Some(r) = insn.operands.first().and_then(reg_64) {
                    if is_callee_saved_gpr(r) {
                        if modified_before_save.contains(r) {
                            return Err(ExecError::X86Violation(format!(
                                "`{symbol_name}` clobbered callee-saved `{r}` before saving at offset 0x{:x}",
                                insn.offset
                            )));
                        }
                        saved_gprs.entry(r.to_string()).or_insert(rsp_delta);
                    }
                }
            }
            "pop" => {
                rsp_delta += 8;
                if let Some(r) = insn.operands.first().and_then(reg_64) {
                    if is_callee_saved_gpr(r) {
                        modified_before_save.insert(r.to_string());
                    }
                }
            }
            "sub" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `sub rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                rsp_delta -= *value as i64;
            }
            "add" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `add rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                rsp_delta += *value as i64;
            }
            "lea" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some((base, disp)) = insn.operands.get(1).and_then(base_disp_mem) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has unsupported `lea rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                if base != "rsp" {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has unsupported `lea rsp, [{base} + {disp}]` at offset 0x{:x}",
                        insn.offset
                    )));
                }
                rsp_delta += disp as i64;
            }
            "mov" if insn.op_bits == 64 => {
                // `mov [rsp + disp], gpr`
                if let (Some(("rsp", disp)), Some(src)) = (
                    insn.operands.first().and_then(base_disp_mem),
                    insn.operands.get(1).and_then(reg_64),
                ) {
                    if is_callee_saved_gpr(src) {
                        if modified_before_save.contains(src) {
                            return Err(ExecError::X86Violation(format!(
                                "`{symbol_name}` clobbered callee-saved `{src}` before saving at offset 0x{:x}",
                                insn.offset
                            )));
                        }
                        saved_gprs
                            .entry(src.to_string())
                            .or_insert(rsp_delta + disp as i64);
                    }
                } else if insn.operands.get(1).and_then(reg_64) == Some("rsp")
                    && matches!(insn.operands.first(), Some(Operand::Mem { .. }))
                {
                    // `mov [from_ptr + disp], rsp`
                    saved_rsp_delta = Some(rsp_delta);
                    verified_insns.push(format!("0x{:02x}:save-rsp", insn.offset));
                } else {
                    for r in modified_gprs(insn) {
                        if is_callee_saved_gpr(r) && !saved_gprs.contains_key(r) {
                            modified_before_save.insert(r.to_string());
                        }
                    }
                }
            }
            "stmxcsr" => {
                if let Some(("rsp", disp)) = insn.operands.first().and_then(base_disp_mem) {
                    saved_ctrl.insert("mxcsr".to_string(), rsp_delta + disp as i64);
                    verified_insns.push(format!("0x{:02x}:stmxcsr", insn.offset));
                }
            }
            "fnstcw" => {
                if let Some(("rsp", disp)) = insn.operands.first().and_then(base_disp_mem) {
                    saved_ctrl.insert("x87-fcw".to_string(), rsp_delta + disp as i64);
                    verified_insns.push(format!("0x{:02x}:fnstcw", insn.offset));
                }
            }
            "ldmxcsr" | "fldcw" => {
                return Err(ExecError::X86Violation(format!(
                    "`{symbol_name}` restores control word `{m}` before stack switch at offset 0x{:x}",
                    insn.offset
                )));
            }
            _ => {
                for r in modified_gprs(insn) {
                    if is_callee_saved_gpr(r) && !saved_gprs.contains_key(r) {
                        modified_before_save.insert(r.to_string());
                    }
                }
            }
        }
    }

    let sw_delta = saved_rsp_delta.ok_or_else(|| {
        ExecError::X86Violation(format!(
            "`{symbol_name}` reloads `rsp` at offset 0x{:x} without saving outgoing `rsp` first",
            decoded.instructions[switch_idx].offset
        ))
    })?;
    if sw_delta != rsp_delta {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` modified `rsp` between saving outgoing `rsp` (delta={sw_delta}) and switching `rsp` (delta={rsp_delta})"
        )));
    }
    verified_insns.push(format!(
        "0x{:02x}:switch-rsp",
        decoded.instructions[switch_idx].offset
    ));

    // Check every System V callee-saved GPR was saved before switching stacks.
    for gpr in SYSTEM_V_CALLEE_SAVED_GPRS {
        if !saved_gprs.contains_key(gpr) {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` fails to save System V callee-saved register `{gpr}` before stack switch"
            )));
        }
    }

    // Normalize all saved stack slots relative to saved `rsp`.
    let saved_gprs_rel: BTreeMap<String, i64> = saved_gprs
        .into_iter()
        .map(|(r, d)| (r, d - sw_delta))
        .collect();
    let saved_ctrl_rel: BTreeMap<String, i64> = saved_ctrl
        .into_iter()
        .map(|(c, d)| (c, d - sw_delta))
        .collect();

    // Phase 2: incoming context restore after `switch_idx`.
    let mut post_rsp_delta: i64 = 0;
    let mut restored_gprs: BTreeMap<String, i64> = BTreeMap::new();
    let mut restored_ctrl: BTreeMap<String, i64> = BTreeMap::new();
    let mut clobbered_after_restore: BTreeSet<String> = BTreeSet::new();
    let mut saw_ret = false;

    for insn in &decoded.instructions[switch_idx + 1..] {
        if saw_ret {
            if matches!(insn.mnemonic.as_str(), "nop" | "endbr64") {
                continue;
            }
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` has unreachable non-nop instruction `{}` after `ret` at offset 0x{:x}",
                insn.mnemonic, insn.offset
            )));
        }
        let m = insn.mnemonic.as_str();
        if m == "ud2" || m == "jmp" || m.starts_with('j') {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` has unexpected control-flow `{m}` after stack switch at offset 0x{:x}",
                insn.offset
            )));
        }
        if is_direct_rsp_reload(insn) {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` performs multiple stack-pointer reloads (second at offset 0x{:x})",
                insn.offset
            )));
        }
        match m {
            "pop" => {
                let slot = post_rsp_delta;
                post_rsp_delta += 8;
                if let Some(r) = insn.operands.first().and_then(reg_64) {
                    if is_callee_saved_gpr(r) {
                        restored_gprs.insert(r.to_string(), slot);
                        clobbered_after_restore.remove(r);
                    }
                }
            }
            "push" => {
                post_rsp_delta -= 8;
            }
            "add" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `add rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                post_rsp_delta += *value as i64;
            }
            "sub" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `sub rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                post_rsp_delta -= *value as i64;
            }
            "lea" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some((base, disp)) = insn.operands.get(1).and_then(base_disp_mem) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has unsupported `lea rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                if base != "rsp" {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has unsupported `lea rsp, [{base} + {disp}]` at offset 0x{:x}",
                        insn.offset
                    )));
                }
                post_rsp_delta += disp as i64;
            }
            "mov" if insn.op_bits == 64 => {
                if let (Some(dst), Some(("rsp", disp))) = (
                    insn.operands.first().and_then(reg_64),
                    insn.operands.get(1).and_then(base_disp_mem),
                ) {
                    if is_callee_saved_gpr(dst) {
                        restored_gprs.insert(dst.to_string(), post_rsp_delta + disp as i64);
                        clobbered_after_restore.remove(dst);
                    }
                } else {
                    for r in modified_gprs(insn) {
                        if restored_gprs.contains_key(r) {
                            clobbered_after_restore.insert(r.to_string());
                        }
                    }
                }
            }
            "ldmxcsr" => {
                if let Some(("rsp", disp)) = insn.operands.first().and_then(base_disp_mem) {
                    restored_ctrl.insert("mxcsr".to_string(), post_rsp_delta + disp as i64);
                    verified_insns.push(format!("0x{:02x}:ldmxcsr", insn.offset));
                }
            }
            "fldcw" => {
                if let Some(("rsp", disp)) = insn.operands.first().and_then(base_disp_mem) {
                    restored_ctrl.insert("x87-fcw".to_string(), post_rsp_delta + disp as i64);
                    verified_insns.push(format!("0x{:02x}:fldcw", insn.offset));
                }
            }
            "call" => {
                if (8 + sw_delta + post_rsp_delta).rem_euclid(16) != 0 {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` breaks 16-byte stack alignment before `call` at offset 0x{:x}",
                        insn.offset
                    )));
                }
            }
            "ret" => {
                saw_ret = true;
            }
            _ => {
                for r in modified_gprs(insn) {
                    if restored_gprs.contains_key(r) {
                        clobbered_after_restore.insert(r.to_string());
                    }
                }
            }
        }
    }

    if !saw_ret {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` does not terminate with `ret` after direct stack switch"
        )));
    }
    if sw_delta + post_rsp_delta != 0 {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` breaks System V stack balance/16-byte alignment across switch (saved_delta={sw_delta}, restore_delta={post_rsp_delta}, net={})",
            sw_delta + post_rsp_delta
        )));
    }

    // Verify exact symmetric restore of every System V callee-saved GPR.
    for gpr in SYSTEM_V_CALLEE_SAVED_GPRS {
        let Some(&save_slot) = saved_gprs_rel.get(gpr) else {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` missing saved slot for `{gpr}`"
            )));
        };
        let Some(&rest_slot) = restored_gprs.get(gpr) else {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` drops restore of System V callee-saved register `{gpr}`"
            )));
        };
        if save_slot != rest_slot {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` asymmetric stack slot for `{gpr}`: saved at rsp+{save_slot}, restored from rsp+{rest_slot}"
            )));
        }
        if clobbered_after_restore.contains(gpr) {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` clobbers System V callee-saved register `{gpr}` after restoring it"
            )));
        }
    }

    // Verify exact symmetric save/restore of control words (`mxcsr`, `x87-fcw`).
    if saved_ctrl_rel != restored_ctrl {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` asymmetric control-word save/restore: saved={saved_ctrl_rel:?}, restored={restored_ctrl:?}"
        )));
    }

    let preserved_gprs: Vec<String> = SYSTEM_V_CALLEE_SAVED_GPRS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let preserved_ctrl: Vec<String> = restored_ctrl.keys().cloned().collect();

    seal_witness(
        symbol_name,
        section_name,
        AsmAbiKind::ContextSwitch,
        Some(ContextSwitchMode::DirectStackSwitch),
        raw_bytes,
        object_sha256,
        decoded,
        preserved_gprs,
        preserved_ctrl,
        verified_insns,
        Vec::new(),
    )
}

/// Verify a direct struct-based context switch (`void switch_ctx(Ctx* from, const Ctx* to)`),
/// where all 6 callee-saved GPRs + `rsp` (+ optional `mxcsr`/`x87-fcw`/`rip`) are saved into
/// `[from_base + off]` and restored from `[to_base + off]` at identical struct offsets.
fn verify_direct_struct_switch(
    symbol_name: &str,
    section_name: &str,
    raw_bytes: &[u8],
    object_sha256: Option<String>,
    decoded: &DecodedFunction,
) -> Result<AsmPreservationWitness, ExecError> {
    let mut from_base: Option<String> = None;
    let mut to_base: Option<String> = None;

    let mut saved_gprs: BTreeMap<String, i32> = BTreeMap::new();
    let mut restored_gprs: BTreeMap<String, i32> = BTreeMap::new();
    let mut saved_ctrl: BTreeMap<String, i32> = BTreeMap::new();
    let mut restored_ctrl: BTreeMap<String, i32> = BTreeMap::new();

    // `saved_rsp`: `(disp, rsp_adj)` where `rsp_adj == 0` for `mov [from+d], rsp`
    // and `rsp_adj == k` for `lea tmp, [rsp + k]; mov [from+d], tmp`.
    let mut saved_rsp: Option<(i32, i64)> = None;
    let mut restored_rsp: Option<i32> = None;
    let mut saved_rip: Option<i32> = None;
    let mut loaded_rip_reg: Option<(String, i32)> = None;

    // Track `lea tmp, [rsp + k]` and `mov tmp, [rsp]` aliases in caller-saved temps.
    let mut rsp_alias_reg: BTreeMap<String, i64> = BTreeMap::new();
    let mut rip_alias_reg: BTreeSet<String> = BTreeSet::new();

    let mut rsp_delta: i64 = 0;
    let mut post_rsp_delta: i64 = 0;
    let mut switched_rsp = false;
    let mut clobbered_before_save: BTreeSet<String> = BTreeSet::new();
    let mut clobbered_after_restore: BTreeSet<String> = BTreeSet::new();
    let mut verified_insns: Vec<String> = Vec::new();
    let mut saw_exit = false;
    let mut exit_via_indirect_jmp = false;

    for insn in &decoded.instructions {
        if saw_exit {
            if matches!(insn.mnemonic.as_str(), "nop" | "endbr64") {
                continue;
            }
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` has unreachable instruction `{}` after context-switch exit at offset 0x{:x}",
                insn.mnemonic, insn.offset
            )));
        }
        let m = insn.mnemonic.as_str();
        if m == "ud2" || m == "call" || (m.starts_with('j') && m != "jmp") {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` has unexpected control-flow `{m}` in direct struct context switch at offset 0x{:x}",
                insn.offset
            )));
        }

        // Track stack adjustments.
        match m {
            "sub" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `sub rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                if switched_rsp {
                    post_rsp_delta -= *value as i64;
                } else {
                    rsp_delta -= *value as i64;
                }
                continue;
            }
            "add" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `add rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                if switched_rsp {
                    post_rsp_delta += *value as i64;
                } else {
                    rsp_delta += *value as i64;
                }
                continue;
            }
            "push" => {
                if switched_rsp {
                    post_rsp_delta -= 8;
                } else {
                    rsp_delta -= 8;
                }
                continue;
            }
            "pop" => {
                if switched_rsp {
                    post_rsp_delta += 8;
                } else {
                    rsp_delta += 8;
                }
                if let Some(r) = insn.operands.first().and_then(reg_64) {
                    if restored_gprs.contains_key(r) {
                        clobbered_after_restore.insert(r.to_string());
                    }
                }
                continue;
            }
            "lea" => {
                if let (Some(dst), Some(("rsp", disp))) = (
                    insn.operands.first().and_then(reg_64),
                    insn.operands.get(1).and_then(base_disp_mem),
                ) {
                    if dst == "rsp" {
                        if switched_rsp {
                            post_rsp_delta += disp as i64;
                        } else {
                            rsp_delta += disp as i64;
                        }
                    } else {
                        rsp_alias_reg.insert(dst.to_string(), rsp_delta + disp as i64);
                        rip_alias_reg.remove(dst);
                    }
                    continue;
                }
            }
            "stmxcsr" => {
                if let Some((base, disp)) = insn.operands.first().and_then(base_disp_mem) {
                    if base != "rsp" {
                        if let Some(ref fb) = from_base {
                            if fb != base {
                                return Err(ExecError::X86Violation(format!(
                                    "`{symbol_name}` inconsistent outgoing context base `{base}` vs `{fb}` at offset 0x{:x}",
                                    insn.offset
                                )));
                            }
                        } else {
                            from_base = Some(base.to_string());
                        }
                        saved_ctrl.insert("mxcsr".to_string(), disp);
                        verified_insns.push(format!("0x{:02x}:stmxcsr", insn.offset));
                        continue;
                    }
                }
            }
            "fnstcw" => {
                if let Some((base, disp)) = insn.operands.first().and_then(base_disp_mem) {
                    if base != "rsp" {
                        if let Some(ref fb) = from_base {
                            if fb != base {
                                return Err(ExecError::X86Violation(format!(
                                    "`{symbol_name}` inconsistent outgoing context base `{base}` vs `{fb}` at offset 0x{:x}",
                                    insn.offset
                                )));
                            }
                        } else {
                            from_base = Some(base.to_string());
                        }
                        saved_ctrl.insert("x87-fcw".to_string(), disp);
                        verified_insns.push(format!("0x{:02x}:fnstcw", insn.offset));
                        continue;
                    }
                }
            }
            "ldmxcsr" => {
                if let Some((base, disp)) = insn.operands.first().and_then(base_disp_mem) {
                    if base != "rsp" {
                        if let Some(ref tb) = to_base {
                            if tb != base {
                                return Err(ExecError::X86Violation(format!(
                                    "`{symbol_name}` inconsistent incoming context base `{base}` vs `{tb}` at offset 0x{:x}",
                                    insn.offset
                                )));
                            }
                        } else {
                            to_base = Some(base.to_string());
                        }
                        restored_ctrl.insert("mxcsr".to_string(), disp);
                        verified_insns.push(format!("0x{:02x}:ldmxcsr", insn.offset));
                        continue;
                    }
                }
            }
            "fldcw" => {
                if let Some((base, disp)) = insn.operands.first().and_then(base_disp_mem) {
                    if base != "rsp" {
                        if let Some(ref tb) = to_base {
                            if tb != base {
                                return Err(ExecError::X86Violation(format!(
                                    "`{symbol_name}` inconsistent incoming context base `{base}` vs `{tb}` at offset 0x{:x}",
                                    insn.offset
                                )));
                            }
                        } else {
                            to_base = Some(base.to_string());
                        }
                        restored_ctrl.insert("x87-fcw".to_string(), disp);
                        verified_insns.push(format!("0x{:02x}:fldcw", insn.offset));
                        continue;
                    }
                }
            }
            "mov" if insn.op_bits == 64 => {
                // Store into context struct: `mov [base + disp], src`
                if let (Some((base, disp)), Some(src)) = (
                    insn.operands.first().and_then(base_disp_mem),
                    insn.operands.get(1).and_then(reg_64),
                ) {
                    if base != "rsp" {
                        if let Some(ref fb) = from_base {
                            if fb != base {
                                return Err(ExecError::X86Violation(format!(
                                    "`{symbol_name}` inconsistent outgoing context base `{base}` vs `{fb}` at offset 0x{:x}",
                                    insn.offset
                                )));
                            }
                        } else {
                            from_base = Some(base.to_string());
                        }
                        if is_callee_saved_gpr(src) {
                            if clobbered_before_save.contains(src) {
                                return Err(ExecError::X86Violation(format!(
                                    "`{symbol_name}` clobbered `{src}` before saving at offset 0x{:x}",
                                    insn.offset
                                )));
                            }
                            saved_gprs.insert(src.to_string(), disp);
                        } else if src == "rsp" {
                            saved_rsp = Some((disp, rsp_delta));
                            verified_insns.push(format!("0x{:02x}:save-rsp", insn.offset));
                        } else if let Some(&adj) = rsp_alias_reg.get(src) {
                            saved_rsp = Some((disp, adj));
                            verified_insns.push(format!("0x{:02x}:save-rsp", insn.offset));
                        } else if rip_alias_reg.contains(src) {
                            saved_rip = Some(disp);
                        }
                        continue;
                    }
                }
                // Load from context struct or stack: `mov dst, [base + disp]`
                if let (Some(dst), Some((base, disp))) = (
                    insn.operands.first().and_then(reg_64),
                    insn.operands.get(1).and_then(base_disp_mem),
                ) {
                    if base == "rsp" && disp == 0 && !switched_rsp && rsp_delta == 0 {
                        // Loading return address from top of entry stack: `mov rax, [rsp]`
                        rip_alias_reg.insert(dst.to_string());
                        rsp_alias_reg.remove(dst);
                        continue;
                    }
                    if base != "rsp" {
                        if let Some(ref tb) = to_base {
                            if tb != base {
                                return Err(ExecError::X86Violation(format!(
                                    "`{symbol_name}` inconsistent incoming context base `{base}` vs `{tb}` at offset 0x{:x}",
                                    insn.offset
                                )));
                            }
                        } else {
                            to_base = Some(base.to_string());
                        }
                        if is_callee_saved_gpr(dst) {
                            restored_gprs.insert(dst.to_string(), disp);
                            clobbered_after_restore.remove(dst);
                        } else if dst == "rsp" {
                            restored_rsp = Some(disp);
                            switched_rsp = true;
                            post_rsp_delta = 0;
                            verified_insns.push(format!("0x{:02x}:switch-rsp", insn.offset));
                        } else {
                            // Possibly loading incoming RIP into a scratch register (`mov rcx, [rsi + off_rip]`).
                            loaded_rip_reg = Some((dst.to_string(), disp));
                            rsp_alias_reg.remove(dst);
                            rip_alias_reg.remove(dst);
                        }
                        continue;
                    }
                }
            }
            "ret" => {
                saw_exit = true;
                continue;
            }
            "jmp" => {
                // Only legal if jumping to the saved RIP field of the incoming context struct!
                let jmp_ok = match insn.operands.first() {
                    Some(Operand::Reg {
                        canonical, bits: 64, ..
                    }) => loaded_rip_reg
                        .as_ref()
                        .is_some_and(|(r, d)| r == canonical && saved_rip == Some(*d)),
                    Some(op) => base_disp_mem(op).is_some_and(|(b, d)| {
                        to_base.as_deref() == Some(b) && saved_rip == Some(d)
                    }),
                    None => false,
                };
                if !jmp_ok {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has unverified indirect `jmp` at offset 0x{:x}",
                        insn.offset
                    )));
                }
                saw_exit = true;
                exit_via_indirect_jmp = true;
                continue;
            }
            _ => {}
        }

        // Generic register-clobber tracking for other instructions.
        for r in modified_gprs(insn) {
            rsp_alias_reg.remove(r);
            rip_alias_reg.remove(r);
            if is_callee_saved_gpr(r) {
                if restored_gprs.contains_key(r) {
                    clobbered_after_restore.insert(r.to_string());
                } else if !saved_gprs.contains_key(r) {
                    clobbered_before_save.insert(r.to_string());
                }
            }
        }
    }

    if !saw_exit {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` does not terminate with `ret` or verified RIP `jmp`"
        )));
    }
    let (save_rsp_off, saved_rsp_adj) = saved_rsp.ok_or_else(|| {
        ExecError::X86Violation(format!(
            "`{symbol_name}` fails to save outgoing `rsp` into context struct"
        ))
    })?;
    let rest_rsp_off = restored_rsp.ok_or_else(|| {
        ExecError::X86Violation(format!(
            "`{symbol_name}` fails to restore incoming `rsp` from context struct"
        ))
    })?;
    if save_rsp_off != rest_rsp_off {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` asymmetric `rsp` struct offset: saved at +{save_rsp_off}, restored from +{rest_rsp_off}"
        )));
    }
    if let (Some(fb), Some(tb)) = (&from_base, &to_base) {
        if fb == tb {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` saves to and restores from the same base pointer `{fb}`"
            )));
        }
    }

    // Verify 16-byte stack alignment at switch exit.
    if exit_via_indirect_jmp {
        // Jumping directly to saved RIP (bypassing `ret`): incoming stack must be 16-byte aligned
        // (`entry_rsp = 16k + 8`; `saved_rsp_adj = +8` -> `16k + 16 = 0 mod 16`).
        if (8 + saved_rsp_adj + post_rsp_delta).rem_euclid(16) != 0 {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` breaks 16-byte stack alignment at context-switch jump (saved_rsp_adj={saved_rsp_adj}, post_rsp_delta={post_rsp_delta})"
            )));
        }
    } else if saved_rsp_adj + post_rsp_delta != 0 {
        // Returning via `ret`: `rsp` must point at the saved return address (`saved_rsp_adj + post_rsp_delta == 0`)
        // so that after `ret` pops 8 bytes, caller observes `rsp % 16 == 0`.
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` breaks System V stack balance/16-byte alignment at `ret` (saved_rsp_adj={saved_rsp_adj}, post_rsp_delta={post_rsp_delta})"
        )));
    }

    // Verify all 6 System V callee-saved GPRs saved & restored at identical struct offsets.
    for gpr in SYSTEM_V_CALLEE_SAVED_GPRS {
        let Some(&save_off) = saved_gprs.get(gpr) else {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` fails to save System V callee-saved register `{gpr}` into context struct"
            )));
        };
        let Some(&rest_off) = restored_gprs.get(gpr) else {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` drops restore of System V callee-saved register `{gpr}` from context struct"
            )));
        };
        if save_off != rest_off {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` asymmetric struct offset for `{gpr}`: saved at +{save_off}, restored from +{rest_off}"
            )));
        }
        if clobbered_after_restore.contains(gpr) {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` clobbers System V callee-saved register `{gpr}` after restore"
            )));
        }
    }

    if saved_ctrl != restored_ctrl {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` asymmetric control-word save/restore: saved={saved_ctrl:?}, restored={restored_ctrl:?}"
        )));
    }

    let preserved_gprs: Vec<String> = SYSTEM_V_CALLEE_SAVED_GPRS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let preserved_ctrl: Vec<String> = restored_ctrl.keys().cloned().collect();

    seal_witness(
        symbol_name,
        section_name,
        AsmAbiKind::ContextSwitch,
        Some(ContextSwitchMode::DirectStructSwitch),
        raw_bytes,
        object_sha256,
        decoded,
        preserved_gprs,
        preserved_ctrl,
        verified_insns,
        Vec::new(),
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CfgAbiState {
    rsp_delta: i64,
    rbp_delta: Option<i64>,
    saved_gprs: BTreeMap<String, i64>,
    restored_gprs: BTreeSet<String>,
    modified_gprs: BTreeSet<String>,
    saved_ctrl: BTreeMap<String, i64>,
    restored_ctrl: BTreeSet<String>,
}

impl CfgAbiState {
    fn entry() -> Self {
        Self {
            rsp_delta: 0,
            rbp_delta: None,
            saved_gprs: BTreeMap::new(),
            restored_gprs: BTreeSet::new(),
            modified_gprs: BTreeSet::new(),
            saved_ctrl: BTreeMap::new(),
            restored_ctrl: BTreeSet::new(),
        }
    }

    fn meet(&mut self, other: &Self) -> Result<bool, String> {
        if self.rsp_delta != other.rsp_delta {
            return Err(format!(
                "inconsistent stack depth at CFG join ({} vs {})",
                self.rsp_delta, other.rsp_delta
            ));
        }
        let mut changed = false;
        if self.rbp_delta != other.rbp_delta && self.rbp_delta.is_some() {
            self.rbp_delta = None;
            changed = true;
        }
        let prev_saved_len = self.saved_gprs.len();
        self.saved_gprs
            .retain(|k, v| other.saved_gprs.get(k) == Some(v));
        if self.saved_gprs.len() != prev_saved_len {
            changed = true;
        }
        let prev_rest_len = self.restored_gprs.len();
        self.restored_gprs
            .retain(|k| other.restored_gprs.contains(k));
        if self.restored_gprs.len() != prev_rest_len {
            changed = true;
        }
        for r in &other.modified_gprs {
            if self.modified_gprs.insert(r.clone()) {
                changed = true;
            }
        }
        let prev_sc_len = self.saved_ctrl.len();
        self.saved_ctrl
            .retain(|k, v| other.saved_ctrl.get(k) == Some(v));
        if self.saved_ctrl.len() != prev_sc_len {
            changed = true;
        }
        let prev_rc_len = self.restored_ctrl.len();
        self.restored_ctrl
            .retain(|k| other.restored_ctrl.contains(k));
        if self.restored_ctrl.len() != prev_rc_len {
            changed = true;
        }
        Ok(changed)
    }
}

struct CfgAuditSummary {
    preserved_gprs: BTreeSet<String>,
    preserved_ctrl: BTreeSet<String>,
    external_callees: BTreeSet<String>,
    saw_normal_exit: bool,
}

/// Full CFG dataflow verification of System V AMD64 ABI invariants:
/// - 16-byte stack alignment (`(8 + rsp_delta) % 16 == 0`) at every `call`
/// - Exact stack restoration (`rsp_delta == 0`) at every `ret` / tail-call `jmp`
/// - Every modified callee-saved GPR (`rbx`, `rbp`, `r12`..`r15`) is saved before modification
///   and restored from its exact saved stack slot before every exit
/// - No unintended control-flow escape (no indirect jumps, no `ud2`, and when
///   `allow_external_calls == false`, no external calls or external tail-calls).
fn audit_cfg_system_v_abi(
    symbol_name: &str,
    decoded: &DecodedFunction,
    allow_external_calls: bool,
) -> Result<CfgAuditSummary, ExecError> {
    let offset_to_idx: BTreeMap<usize, usize> = decoded
        .instructions
        .iter()
        .enumerate()
        .map(|(idx, insn)| (insn.offset, idx))
        .collect();

    let mut states: Vec<Option<CfgAbiState>> = vec![None; decoded.instructions.len()];
    let mut worklist: VecDeque<usize> = VecDeque::new();
    states[0] = Some(CfgAbiState::entry());
    worklist.push_back(0);

    let mut preserved_gprs = BTreeSet::new();
    let mut preserved_ctrl = BTreeSet::new();
    let mut external_callees = BTreeSet::new();
    let mut saw_normal_exit = false;
    let mut saw_noreturn_exit = false;

    let enqueue = |target_idx: usize,
                       next_state: CfgAbiState,
                       states: &mut [Option<CfgAbiState>],
                       worklist: &mut VecDeque<usize>|
     -> Result<(), ExecError> {
        match &mut states[target_idx] {
            None => {
                states[target_idx] = Some(next_state);
                worklist.push_back(target_idx);
            }
            Some(existing) => {
                let changed = existing.meet(&next_state).map_err(|msg| {
                    ExecError::X86Violation(format!(
                        "`{symbol_name}` at offset 0x{:x}: {msg}",
                        decoded.instructions[target_idx].offset
                    ))
                })?;
                if changed {
                    worklist.push_back(target_idx);
                }
            }
        }
        Ok(())
    };

    while let Some(idx) = worklist.pop_front() {
        let mut st = states[idx].clone().expect("queued state exists");
        let insn = &decoded.instructions[idx];
        let m = insn.mnemonic.as_str();

        if m == "ud2" {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` contains trapping `ud2` at offset 0x{:x}",
                insn.offset
            )));
        }

        // Check `ret` exit.
        if m == "ret" {
            if st.rsp_delta != 0 {
                return Err(ExecError::X86Violation(format!(
                    "`{symbol_name}` unbalanced stack pointer at `ret` (offset 0x{:x}, rsp_delta={})",
                    insn.offset, st.rsp_delta
                )));
            }
            for r in &st.modified_gprs {
                if !st.restored_gprs.contains(r) {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` fails to restore modified callee-saved register `{r}` before `ret` at offset 0x{:x}",
                        insn.offset
                    )));
                }
            }
            for r in st.saved_gprs.keys() {
                if !st.restored_gprs.contains(r) {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` saved callee-saved register `{r}` without restoring it before `ret` at offset 0x{:x}",
                        insn.offset
                    )));
                }
                preserved_gprs.insert(r.clone());
            }
            for c in st.saved_ctrl.keys() {
                if !st.restored_ctrl.contains(c) {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` saved control word `{c}` without restoring it before `ret` at offset 0x{:x}",
                        insn.offset
                    )));
                }
                preserved_ctrl.insert(c.clone());
            }
            saw_normal_exit = true;
            continue;
        }

        // Check `jmp` (internal branch vs external tail-call vs forbidden indirect jump).
        if m == "jmp" {
            if let Some(ref reloc) = insn.relocation {
                if !allow_external_calls {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has unintended external tail-call `jmp {}` at offset 0x{:x}",
                        reloc.symbol_name, insn.offset
                    )));
                }
                if st.rsp_delta != 0 {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` unbalanced stack pointer at tail-call `jmp {}` (offset 0x{:x}, rsp_delta={})",
                        reloc.symbol_name, insn.offset, st.rsp_delta
                    )));
                }
                for r in &st.modified_gprs {
                    if !st.restored_gprs.contains(r) {
                        return Err(ExecError::X86Violation(format!(
                            "`{symbol_name}` fails to restore modified callee-saved `{r}` before tail-call `jmp {}`",
                            reloc.symbol_name
                        )));
                    }
                }
                for r in st.saved_gprs.keys() {
                    if !st.restored_gprs.contains(r) {
                        return Err(ExecError::X86Violation(format!(
                            "`{symbol_name}` saved callee-saved `{r}` without restoring before tail-call `jmp {}`",
                            reloc.symbol_name
                        )));
                    }
                    preserved_gprs.insert(r.clone());
                }
                external_callees.insert(reloc.symbol_name.clone());
                saw_normal_exit = true;
                continue;
            }
            if let Some(Operand::Rel { target, .. }) = insn.operands.first() {
                let &t_idx = offset_to_idx.get(&(*target as usize)).ok_or_else(|| {
                    ExecError::X86Violation(format!(
                        "`{symbol_name}` internal `jmp` target 0x{target:x} out of bounds"
                    ))
                })?;
                enqueue(t_idx, st, &mut states, &mut worklist)?;
                continue;
            }
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` has unintended indirect `jmp` at offset 0x{:x}",
                insn.offset
            )));
        }

        // Check conditional branches `jcc`.
        if m.starts_with('j') {
            let Some(Operand::Rel { target, .. }) = insn.operands.first() else {
                return Err(ExecError::X86Violation(format!(
                    "`{symbol_name}` malformed branch `{m}` at offset 0x{:x}",
                    insn.offset
                )));
            };
            let &t_idx = offset_to_idx.get(&(*target as usize)).ok_or_else(|| {
                ExecError::X86Violation(format!(
                    "`{symbol_name}` branch `{m}` target 0x{target:x} out of bounds"
                ))
            })?;
            enqueue(t_idx, st.clone(), &mut states, &mut worklist)?;
            if idx + 1 < decoded.instructions.len() {
                enqueue(idx + 1, st, &mut states, &mut worklist)?;
            }
            continue;
        }

        // Check `call`.
        if m == "call" {
            if !allow_external_calls {
                return Err(ExecError::X86Violation(format!(
                    "`{symbol_name}` has unintended `call` at offset 0x{:x}",
                    insn.offset
                )));
            }
            if (8 + st.rsp_delta).rem_euclid(16) != 0 {
                return Err(ExecError::X86Violation(format!(
                    "`{symbol_name}` breaks 16-byte System V stack alignment before `call` at offset 0x{:x} (rsp_delta={})",
                    insn.offset, st.rsp_delta
                )));
            }
            let callee = insn
                .relocation
                .as_ref()
                .map(|r| r.symbol_name.clone())
                .unwrap_or_else(|| "<indirect>".to_string());
            external_callees.insert(callee.clone());
            if is_noreturn_symbol(&callee) {
                saw_noreturn_exit = true;
                continue;
            }
            if idx + 1 < decoded.instructions.len() {
                enqueue(idx + 1, st, &mut states, &mut worklist)?;
            }
            continue;
        }

        // Ordinary instruction state transfer.
        match m {
            "push" => {
                st.rsp_delta -= 8;
                if let Some(r) = insn.operands.first().and_then(reg_64) {
                    if is_callee_saved_gpr(r)
                        && !st.modified_gprs.contains(r)
                        && !st.saved_gprs.contains_key(r)
                    {
                        st.saved_gprs.insert(r.to_string(), st.rsp_delta);
                    }
                }
            }
            "pop" => {
                let slot = st.rsp_delta;
                st.rsp_delta += 8;
                if let Some(r) = insn.operands.first().and_then(reg_64) {
                    if is_callee_saved_gpr(r) {
                        if st.saved_gprs.get(r) == Some(&slot) {
                            st.restored_gprs.insert(r.to_string());
                        } else if !st.saved_gprs.contains_key(r) {
                            return Err(ExecError::X86Violation(format!(
                                "`{symbol_name}` clobbers unsaved callee-saved register `{r}` via `pop` at offset 0x{:x}",
                                insn.offset
                            )));
                        } else {
                            st.modified_gprs.insert(r.to_string());
                            st.restored_gprs.remove(r);
                        }
                    }
                }
            }
            "leave" => {
                let Some(bd) = st.rbp_delta else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` executes `leave` without tracked frame pointer at offset 0x{:x}",
                        insn.offset
                    )));
                };
                st.rsp_delta = bd;
                let slot = st.rsp_delta;
                st.rsp_delta += 8;
                if st.saved_gprs.get("rbp") == Some(&slot) {
                    st.restored_gprs.insert("rbp".to_string());
                } else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` `leave` pops `rbp` from mismatched slot at offset 0x{:x}",
                        insn.offset
                    )));
                }
                st.rbp_delta = None;
            }
            "sub" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `sub rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                st.rsp_delta -= *value as i64;
            }
            "add" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some(Operand::Imm { value, .. }) = insn.operands.get(1) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` has non-constant `add rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                st.rsp_delta += *value as i64;
            }
            "lea" if insn.operands.first().and_then(reg_64) == Some("rsp") => {
                let Some((base, disp)) = insn.operands.get(1).and_then(base_disp_mem) else {
                    return Err(ExecError::X86Violation(format!(
                        "`{symbol_name}` unsupported `lea rsp` at offset 0x{:x}",
                        insn.offset
                    )));
                };
                match base {
                    "rsp" => st.rsp_delta += disp as i64,
                    "rbp" => {
                        let Some(bd) = st.rbp_delta else {
                            return Err(ExecError::X86Violation(format!(
                                "`{symbol_name}` `lea rsp, [rbp+...]` without tracked `rbp` at offset 0x{:x}",
                                insn.offset
                            )));
                        };
                        st.rsp_delta = bd + disp as i64;
                    }
                    _ => {
                        return Err(ExecError::X86Violation(format!(
                            "`{symbol_name}` unsupported `lea rsp, [{base}+...]` at offset 0x{:x}",
                            insn.offset
                        )));
                    }
                }
            }
            "mov" if insn.op_bits == 64 => {
                let dst_reg = insn.operands.first().and_then(reg_64);
                let src_reg = insn.operands.get(1).and_then(reg_64);
                if dst_reg == Some("rbp") && src_reg == Some("rsp") {
                    if !st.saved_gprs.contains_key("rbp") {
                        return Err(ExecError::X86Violation(format!(
                            "`{symbol_name}` sets up frame pointer `mov rbp, rsp` without saving `rbp` at offset 0x{:x}",
                            insn.offset
                        )));
                    }
                    st.modified_gprs.insert("rbp".to_string());
                    st.restored_gprs.remove("rbp");
                    st.rbp_delta = Some(st.rsp_delta);
                } else if dst_reg == Some("rsp") && src_reg == Some("rbp") {
                    let Some(bd) = st.rbp_delta else {
                        return Err(ExecError::X86Violation(format!(
                            "`{symbol_name}` executes `mov rsp, rbp` without tracked `rbp` at offset 0x{:x}",
                            insn.offset
                        )));
                    };
                    st.rsp_delta = bd;
                } else if let (Some((base, disp)), Some(src)) =
                    (insn.operands.first().and_then(base_disp_mem), src_reg)
                {
                    let slot = match base {
                        "rsp" => Some(st.rsp_delta + disp as i64),
                        "rbp" => st.rbp_delta.map(|bd| bd + disp as i64),
                        _ => None,
                    };
                    if let Some(s) = slot {
                        if is_callee_saved_gpr(src)
                            && !st.modified_gprs.contains(src)
                            && !st.saved_gprs.contains_key(src)
                        {
                            st.saved_gprs.insert(src.to_string(), s);
                        }
                    }
                } else if let (Some(dst), Some((base, disp))) =
                    (dst_reg, insn.operands.get(1).and_then(base_disp_mem))
                {
                    if is_callee_saved_gpr(dst) {
                        let slot = match base {
                            "rsp" => Some(st.rsp_delta + disp as i64),
                            "rbp" => st.rbp_delta.map(|bd| bd + disp as i64),
                            _ => None,
                        };
                        if slot.is_some() && st.saved_gprs.get(dst) == slot.as_ref() {
                            st.restored_gprs.insert(dst.to_string());
                        } else if !st.saved_gprs.contains_key(dst) {
                            return Err(ExecError::X86Violation(format!(
                                "`{symbol_name}` clobbers unsaved callee-saved register `{dst}` at offset 0x{:x}",
                                insn.offset
                            )));
                        } else {
                            st.modified_gprs.insert(dst.to_string());
                            st.restored_gprs.remove(dst);
                        }
                    }
                } else if let Some(dst) = dst_reg {
                    if is_callee_saved_gpr(dst) {
                        if !st.saved_gprs.contains_key(dst) {
                            return Err(ExecError::X86Violation(format!(
                                "`{symbol_name}` clobbers unsaved callee-saved register `{dst}` at offset 0x{:x}",
                                insn.offset
                            )));
                        }
                        st.modified_gprs.insert(dst.to_string());
                        st.restored_gprs.remove(dst);
                    }
                }
            }
            "stmxcsr" | "fnstcw" => {
                if let Some((base, disp)) = insn.operands.first().and_then(base_disp_mem) {
                    let slot = match base {
                        "rsp" => Some(st.rsp_delta + disp as i64),
                        "rbp" => st.rbp_delta.map(|bd| bd + disp as i64),
                        _ => None,
                    };
                    if let Some(s) = slot {
                        let key = if m == "stmxcsr" { "mxcsr" } else { "x87-fcw" };
                        st.saved_ctrl.insert(key.to_string(), s);
                    }
                }
            }
            "ldmxcsr" | "fldcw" => {
                if let Some((base, disp)) = insn.operands.first().and_then(base_disp_mem) {
                    let slot = match base {
                        "rsp" => Some(st.rsp_delta + disp as i64),
                        "rbp" => st.rbp_delta.map(|bd| bd + disp as i64),
                        _ => None,
                    };
                    let key = if m == "ldmxcsr" { "mxcsr" } else { "x87-fcw" };
                    if slot.is_some() && st.saved_ctrl.get(key) == slot.as_ref() {
                        st.restored_ctrl.insert(key.to_string());
                    }
                }
            }
            _ => {
                for r in modified_gprs(insn) {
                    if is_callee_saved_gpr(r) {
                        if !st.saved_gprs.contains_key(r) {
                            return Err(ExecError::X86Violation(format!(
                                "`{symbol_name}` clobbers unsaved callee-saved register `{r}` via `{m}` at offset 0x{:x}",
                                insn.offset
                            )));
                        }
                        st.modified_gprs.insert(r.to_string());
                        st.restored_gprs.remove(r);
                    }
                }
            }
        }

        if idx + 1 < decoded.instructions.len() {
            enqueue(idx + 1, st, &mut states, &mut worklist)?;
        } else if !matches!(m, "nop" | "endbr64") {
            return Err(ExecError::X86Violation(format!(
                "`{symbol_name}` falls off end of function without `ret` or tail-call at offset 0x{:x}",
                insn.offset
            )));
        }
    }

    if !saw_normal_exit && !saw_noreturn_exit {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` has no reachable `ret` or verified exit"
        )));
    }

    Ok(CfgAuditSummary {
        preserved_gprs,
        preserved_ctrl,
        external_callees,
        saw_normal_exit,
    })
}

/// Verify System V AMD64 context-switch ABI preservation directly from raw ELF64 `.text` bytes.
pub fn verify_context_switch_abi_bytes(
    symbol_name: &str,
    section_name: &str,
    raw_bytes: &[u8],
    relocations: &[ElfRelocation],
    object_sha256: Option<String>,
) -> Result<AsmPreservationWitness, ExecError> {
    let declared: Vec<String> = ASM_ABI_DECODE_FEATURES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let decoded = decode_x86_64_function(raw_bytes, relocations, &declared, true)?;
    check_red_zone(symbol_name, &decoded, false)?;

    // Check for a direct `rsp` reload (stack-based or struct-based context switch).
    if let Some(switch_idx) = decoded.instructions.iter().position(is_direct_rsp_reload) {
        // Distinguish struct-based switch vs stack-based switch:
        // If `rsp` is loaded from `[base + disp]` (base != rsp) AND callee-saved GPRs are
        // stored into `[from_base + disp]` (base != rsp), verify as `DirectStructSwitch`.
        let has_struct_gpr_store = decoded.instructions.iter().any(|insn| {
            insn.mnemonic == "mov"
                && insn.op_bits == 64
                && insn
                    .operands
                    .first()
                    .and_then(base_disp_mem)
                    .is_some_and(|(b, _)| b != "rsp")
                && insn
                    .operands
                    .get(1)
                    .and_then(reg_64)
                    .is_some_and(is_callee_saved_gpr)
        });
        if has_struct_gpr_store {
            return verify_direct_struct_switch(
                symbol_name,
                section_name,
                raw_bytes,
                object_sha256,
                &decoded,
            );
        }
        return verify_direct_stack_switch(
            symbol_name,
            section_name,
            raw_bytes,
            object_sha256,
            &decoded,
            switch_idx,
        );
    }

    // No direct `rsp` reload: check whether this is a compiled ABI-preserving trampoline
    // delegating to an explicit runtime context-switch symbol (`_setjmp`/`longjmp`/`swapcontext`/etc.).
    let cfg = audit_cfg_system_v_abi(symbol_name, &decoded, true)?;
    let switch_callees: Vec<String> = cfg
        .external_callees
        .iter()
        .filter(|c| is_runtime_switch_symbol(c))
        .cloned()
        .collect();
    if switch_callees.is_empty() {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` neither performs a direct stack switch (`rsp` reload) nor delegates to a recognized runtime context-switch primitive"
        )));
    }

    let verified_insns: Vec<String> = switch_callees
        .iter()
        .map(|c| format!("delegate:{c}"))
        .collect();

    seal_witness(
        symbol_name,
        section_name,
        AsmAbiKind::ContextSwitch,
        Some(ContextSwitchMode::DelegatedRuntimeSwitch),
        raw_bytes,
        object_sha256,
        &decoded,
        cfg.preserved_gprs.into_iter().collect(),
        cfg.preserved_ctrl.into_iter().collect(),
        verified_insns,
        switch_callees,
    )
}

/// Verify System V AMD64 context-switch ABI preservation for `symbol_name` inside `object`.
pub fn verify_context_switch_abi(
    object: &ElfObjectArtifact,
    symbol_name: &str,
) -> Result<AsmPreservationWitness, ExecError> {
    let sym = object.get_function(symbol_name)?;
    verify_context_switch_abi_bytes(
        &sym.name,
        &sym.section_name,
        &sym.raw_bytes,
        &sym.relocations,
        Some(object.object_sha256.clone()),
    )
}

/// Verify explicit x86-64 memory-ordering barrier / fence / pause instructions directly from
/// raw ELF64 `.text` bytes, with zero unintended control-flow escape.
pub fn verify_memory_barrier_asm_bytes(
    symbol_name: &str,
    section_name: &str,
    raw_bytes: &[u8],
    relocations: &[ElfRelocation],
    object_sha256: Option<String>,
) -> Result<AsmPreservationWitness, ExecError> {
    let declared: Vec<String> = ASM_ABI_DECODE_FEATURES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let decoded = decode_x86_64_function(raw_bytes, relocations, &declared, true)?;
    check_red_zone(symbol_name, &decoded, true)?;
    let cfg = audit_cfg_system_v_abi(symbol_name, &decoded, false)?;
    if !cfg.saw_normal_exit {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` barrier routine does not return cleanly via `ret`"
        )));
    }

    let mut verified_insns = Vec::new();
    for insn in &decoded.instructions {
        let m = insn.mnemonic.as_str();
        if matches!(m, "mfence" | "lfence" | "sfence" | "pause") {
            verified_insns.push(format!("0x{:02x}:{m}", insn.offset));
        } else if insn.lock_prefix
            && m == "or"
            && matches!(insn.operands.first(), Some(Operand::Mem { .. }))
            && matches!(insn.operands.get(1), Some(Operand::Imm { value: 0, .. }))
        {
            verified_insns.push(format!("0x{:02x}:lock-or-zero", insn.offset));
        }
    }

    if verified_insns.is_empty() {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` contains no explicit memory barrier (`mfence`/`lfence`/`sfence`/`pause`/`lock or [mem], 0`)"
        )));
    }

    seal_witness(
        symbol_name,
        section_name,
        AsmAbiKind::MemoryBarrier,
        None,
        raw_bytes,
        object_sha256,
        &decoded,
        cfg.preserved_gprs.into_iter().collect(),
        cfg.preserved_ctrl.into_iter().collect(),
        verified_insns,
        Vec::new(),
    )
}

/// Verify explicit memory-ordering barrier asm for `symbol_name` inside `object`.
pub fn verify_memory_barrier_asm(
    object: &ElfObjectArtifact,
    symbol_name: &str,
) -> Result<AsmPreservationWitness, ExecError> {
    let sym = object.get_function(symbol_name)?;
    verify_memory_barrier_asm_bytes(
        &sym.name,
        &sym.section_name,
        &sym.raw_bytes,
        &sym.relocations,
        Some(object.object_sha256.clone()),
    )
}

/// Verify explicit x86-64 atomic RMW instructions (`lock`-prefixed RMW or memory `xchg`) directly
/// from raw ELF64 `.text` bytes, with zero unintended control-flow escape.
pub fn verify_atomic_op_asm_bytes(
    symbol_name: &str,
    section_name: &str,
    raw_bytes: &[u8],
    relocations: &[ElfRelocation],
    object_sha256: Option<String>,
) -> Result<AsmPreservationWitness, ExecError> {
    let declared: Vec<String> = ASM_ABI_DECODE_FEATURES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let decoded = decode_x86_64_function(raw_bytes, relocations, &declared, true)?;
    check_red_zone(symbol_name, &decoded, true)?;
    let cfg = audit_cfg_system_v_abi(symbol_name, &decoded, false)?;
    if !cfg.saw_normal_exit {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` atomic routine does not return cleanly via `ret`"
        )));
    }

    let mut verified_insns = Vec::new();
    for insn in &decoded.instructions {
        let m = insn.mnemonic.as_str();
        if insn.lock_prefix {
            verified_insns.push(format!("0x{:02x}:lock-{m}", insn.offset));
        } else if m == "xchg"
            && insn.operands.iter().any(|o| matches!(o, Operand::Mem { .. }))
        {
            verified_insns.push(format!("0x{:02x}:xchg-mem", insn.offset));
        }
    }

    if verified_insns.is_empty() {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` contains no `lock`-prefixed atomic RMW or memory-operand `xchg`"
        )));
    }

    seal_witness(
        symbol_name,
        section_name,
        AsmAbiKind::AtomicOp,
        None,
        raw_bytes,
        object_sha256,
        &decoded,
        cfg.preserved_gprs.into_iter().collect(),
        cfg.preserved_ctrl.into_iter().collect(),
        verified_insns,
        Vec::new(),
    )
}

/// Verify explicit atomic RMW asm for `symbol_name` inside `object`.
pub fn verify_atomic_op_asm(
    object: &ElfObjectArtifact,
    symbol_name: &str,
) -> Result<AsmPreservationWitness, ExecError> {
    let sym = object.get_function(symbol_name)?;
    verify_atomic_op_asm_bytes(
        &sym.name,
        &sym.section_name,
        &sym.raw_bytes,
        &sym.relocations,
        Some(object.object_sha256.clone()),
    )
}

/// Verify explicit x86-64 hardware bit-manipulation instructions (`bsf`/`bsr`/`tzcnt`/`lzcnt`/
/// `popcnt`/`bt`/`bts`/`btr`/`btc`/`bswap`) directly from raw ELF64 `.text` bytes.
pub fn verify_bit_op_asm_bytes(
    symbol_name: &str,
    section_name: &str,
    raw_bytes: &[u8],
    relocations: &[ElfRelocation],
    object_sha256: Option<String>,
) -> Result<AsmPreservationWitness, ExecError> {
    let declared: Vec<String> = ASM_ABI_DECODE_FEATURES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let decoded = decode_x86_64_function(raw_bytes, relocations, &declared, true)?;
    check_red_zone(symbol_name, &decoded, true)?;
    let cfg = audit_cfg_system_v_abi(symbol_name, &decoded, false)?;
    if !cfg.saw_normal_exit {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` bitop routine does not return cleanly via `ret`"
        )));
    }

    let mut verified_insns = Vec::new();
    for insn in &decoded.instructions {
        let m = insn.mnemonic.as_str();
        if matches!(
            m,
            "bsf" | "bsr" | "tzcnt" | "lzcnt" | "popcnt" | "bt" | "bts" | "btr" | "btc" | "bswap"
        ) {
            verified_insns.push(format!("0x{:02x}:{m}", insn.offset));
        }
    }

    if verified_insns.is_empty() {
        return Err(ExecError::X86Violation(format!(
            "`{symbol_name}` contains no hardware bit-manipulation instruction (`bsf`/`bsr`/`tzcnt`/`lzcnt`/`popcnt`/`bt*`/`bswap`)"
        )));
    }

    seal_witness(
        symbol_name,
        section_name,
        AsmAbiKind::BitOp,
        None,
        raw_bytes,
        object_sha256,
        &decoded,
        cfg.preserved_gprs.into_iter().collect(),
        cfg.preserved_ctrl.into_iter().collect(),
        verified_insns,
        Vec::new(),
    )
}

/// Verify explicit bit-manipulation asm for `symbol_name` inside `object`.
pub fn verify_bit_op_asm(
    object: &ElfObjectArtifact,
    symbol_name: &str,
) -> Result<AsmPreservationWitness, ExecError> {
    let sym = object.get_function(symbol_name)?;
    verify_bit_op_asm_bytes(
        &sym.name,
        &sym.section_name,
        &sym.raw_bytes,
        &sym.relocations,
        Some(object.object_sha256.clone()),
    )
}

/// Dispatch ABI verification for `kind` on `symbol_name` inside `object`.
pub fn verify_asm_abi(
    object: &ElfObjectArtifact,
    symbol_name: &str,
    kind: AsmAbiKind,
) -> Result<AsmPreservationWitness, ExecError> {
    match kind {
        AsmAbiKind::ContextSwitch => verify_context_switch_abi(object, symbol_name),
        AsmAbiKind::MemoryBarrier => verify_memory_barrier_asm(object, symbol_name),
        AsmAbiKind::AtomicOp => verify_atomic_op_asm(object, symbol_name),
        AsmAbiKind::BitOp => verify_bit_op_asm(object, symbol_name),
    }
}

/// Attempt to verify and emit an `AsmPreservationWitness` for an ELF symbol during M2 inspection.
/// Returns `Some(witness)` ONLY when the symbol genuinely satisfies one of the checked ABI
/// contracts (`ContextSwitch` -> `MemoryBarrier` -> `AtomicOp` -> `BitOp`); never fabricates
/// a witness for ordinary functions or unverified assembly.
pub fn detect_verified_asm_witness(
    symbol_name: &str,
    section_name: &str,
    raw_bytes: &[u8],
    relocations: &[ElfRelocation],
    object_sha256: Option<String>,
) -> Option<AsmPreservationWitness> {
    if let Ok(w) = verify_context_switch_abi_bytes(
        symbol_name,
        section_name,
        raw_bytes,
        relocations,
        object_sha256.clone(),
    ) {
        return Some(w);
    }
    if let Ok(w) = verify_memory_barrier_asm_bytes(
        symbol_name,
        section_name,
        raw_bytes,
        relocations,
        object_sha256.clone(),
    ) {
        return Some(w);
    }
    if let Ok(w) = verify_atomic_op_asm_bytes(
        symbol_name,
        section_name,
        raw_bytes,
        relocations,
        object_sha256.clone(),
    ) {
        return Some(w);
    }
    if let Ok(w) = verify_bit_op_asm_bytes(
        symbol_name,
        section_name,
        raw_bytes,
        relocations,
        object_sha256,
    ) {
        return Some(w);
    }
    None
}
