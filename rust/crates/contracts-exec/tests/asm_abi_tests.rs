//! Tests for machine-level x86-64 inline assembly & System V AMD64 context-switch ABI
//! verification (#597): both standalone raw-byte tests (runnable everywhere) and real
//! `clang++`-compiled ELF64 `.o` positive controls + 1-instruction negative-control mutants.

use contracts_exec::cpp_m2::{
    asm_discharged_by_witness, compile_and_inspect_tu_with_bytes, SymbolBindingKind,
};
use contracts_exec::llvm_ir::extract::{compiler_command, discover_compiler, probe_compiler_identity};
use contracts_exec::target_x86_64::{
    decode_x86_64_function, parse_elf64_object, verify_asm_abi, verify_atomic_op_asm,
    verify_atomic_op_asm_bytes, verify_bit_op_asm, verify_bit_op_asm_bytes,
    verify_context_switch_abi, verify_context_switch_abi_bytes, verify_memory_barrier_asm,
    verify_memory_barrier_asm_bytes, AsmAbiKind, ContextSwitchMode, ElfRelocation,
    SYSTEM_V_CALLEE_SAVED_GPRS,
};

fn reloc(offset: usize, symbol: &str) -> ElfRelocation {
    ElfRelocation {
        offset_in_function: offset,
        section_offset: offset,
        r_type: 4,
        r_type_name: "R_X86_64_PLT32".to_string(),
        patch_width: 4,
        symbol_index: 1,
        symbol_name: symbol.to_string(),
        symbol_bind: "STB_GLOBAL".to_string(),
        symbol_type: "STT_NOTYPE".to_string(),
        symbol_section: None,
        is_undefined: true,
        addend: -4,
    }
}

/// Valid System V AMD64 stack-based context switch saving/restoring all 6 callee-saved GPRs
/// (`rbp`, `rbx`, `r12`..`r15`), `mxcsr` (`stmxcsr`/`ldmxcsr`), `x87-fcw` (`fnstcw`/`fldcw`),
/// and swapping `rsp`:
/// ```asm
/// push rbp             ; 55
/// push rbx             ; 53
/// push r12             ; 41 54
/// push r13             ; 41 55
/// push r14             ; 41 56
/// push r15             ; 41 57
/// sub rsp, 8           ; 48 83 ec 08
/// stmxcsr [rsp]        ; 0f ae 1c 24
/// fnstcw [rsp + 4]     ; d9 7c 24 04
/// mov [rdi], rsp       ; 48 89 27
/// mov rsp, rsi         ; 48 89 f4
/// ldmxcsr [rsp]        ; 0f ae 14 24
/// fldcw [rsp + 4]      ; d9 6c 24 04
/// add rsp, 8           ; 48 83 c4 08
/// pop r15              ; 41 5f
/// pop r14              ; 41 5e
/// pop r13              ; 41 5d
/// pop r12              ; 41 5c
/// pop rbx              ; 5b
/// pop rbp              ; 5d
/// ret                  ; c3
/// ```
fn valid_stack_switch_bytes() -> Vec<u8> {
    vec![
        0x55, // push rbp
        0x53, // push rbx
        0x41, 0x54, // push r12
        0x41, 0x55, // push r13
        0x41, 0x56, // push r14
        0x41, 0x57, // push r15
        0x48, 0x83, 0xEC, 0x08, // sub rsp, 8
        0x0F, 0xAE, 0x1C, 0x24, // stmxcsr [rsp]
        0xD9, 0x7C, 0x24, 0x04, // fnstcw [rsp + 4]
        0x48, 0x89, 0x27, // mov [rdi], rsp
        0x48, 0x89, 0xF4, // mov rsp, rsi
        0x0F, 0xAE, 0x14, 0x24, // ldmxcsr [rsp]
        0xD9, 0x6C, 0x24, 0x04, // fldcw [rsp + 4]
        0x48, 0x83, 0xC4, 0x08, // add rsp, 8
        0x41, 0x5F, // pop r15
        0x41, 0x5E, // pop r14
        0x41, 0x5D, // pop r13
        0x41, 0x5C, // pop r12
        0x5B, // pop rbx
        0x5D, // pop rbp
        0xC3, // ret
    ]
}

#[test]
fn decoder_handles_context_switch_control_words_barriers_pause_and_bitops() {
    let feats: Vec<String> = vec![
        "x86-64", "cmov", "ibt", "sse2", "bmi1", "bmi2", "lzcnt", "popcnt",
    ]
    .into_iter()
    .map(String::from)
    .collect();

    let code = [
        // stmxcsr [rsp], ldmxcsr [rsp], fnstcw [rsp+4], fldcw [rsp+4]
        0x0F, 0xAE, 0x1C, 0x24,
        0x0F, 0xAE, 0x14, 0x24,
        0xD9, 0x7C, 0x24, 0x04,
        0xD9, 0x6C, 0x24, 0x04,
        // pause, mfence, lfence, sfence
        0xF3, 0x90,
        0x0F, 0xAE, 0xF0,
        0x0F, 0xAE, 0xE8,
        0x0F, 0xAE, 0xF8,
        // bsr eax, edi; tzcnt eax, edi; lzcnt eax, edi; popcnt eax, edi; bswap rax
        0x0F, 0xBD, 0xC7,
        0xF3, 0x0F, 0xBC, 0xC7,
        0xF3, 0x0F, 0xBD, 0xC7,
        0xF3, 0x0F, 0xB8, 0xC7,
        0x48, 0x0F, 0xC8,
        // ret
        0xC3,
    ];
    let dec = decode_x86_64_function(&code, &[], &feats, true).expect("decode extended ISA");
    let mnems: Vec<&str> = dec.instructions.iter().map(|i| i.mnemonic.as_str()).collect();
    assert_eq!(
        mnems,
        vec![
            "stmxcsr", "ldmxcsr", "fnstcw", "fldcw", "pause", "mfence", "lfence", "sfence",
            "bsr", "tzcnt", "lzcnt", "popcnt", "bswap", "ret"
        ]
    );
    assert!(dec.unadvertised_features.is_empty());
}

#[test]
fn positive_and_negative_controls_for_stack_context_switch_bytes() {
    let valid = valid_stack_switch_bytes();
    let witness =
        verify_context_switch_abi_bytes("fiber_switch", ".text", &valid, &[], None).unwrap();
    assert_eq!(witness.abi_kind, AsmAbiKind::ContextSwitch);
    assert_eq!(
        witness.context_switch_mode,
        Some(ContextSwitchMode::DirectStackSwitch)
    );
    assert_eq!(
        witness.preserved_callee_saved_gprs,
        SYSTEM_V_CALLEE_SAVED_GPRS
            .iter()
            .map(|s| (*s).to_string())
            .collect::<Vec<_>>()
    );
    assert_eq!(witness.preserved_control_words, vec!["mxcsr", "x87-fcw"]);
    assert!(witness.stack_alignment_preserved);
    assert!(witness.red_zone_preserved);
    assert!(witness.no_unintended_control_flow_escape);
    witness.verify_against_bytes(&valid).unwrap();

    // Negative control 1: 1-instruction mutant dropping `pop r15` (replace `41 5F` with `90 90`).
    let mut drop_pop_r15 = valid.clone();
    let pos = drop_pop_r15
        .windows(2)
        .position(|w| w == [0x41, 0x5F])
        .unwrap();
    drop_pop_r15[pos] = 0x90;
    drop_pop_r15[pos + 1] = 0x90;
    let err = verify_context_switch_abi_bytes("drop_pop_r15", ".text", &drop_pop_r15, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("alignment") || err.to_string().contains("r15"),
        "expected r15/alignment failure, got: {err}"
    );

    // Negative control 1b: 1-instruction mutant swapping `pop r15` (`41 5F`) and `pop r14` (`41 5E`).
    let mut swap_r14_r15 = valid.clone();
    swap_r14_r15[pos + 1] = 0x5E;
    swap_r14_r15[pos + 3] = 0x5F;
    let err = verify_context_switch_abi_bytes("swap_r14_r15", ".text", &swap_r14_r15, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("asymmetric stack slot"),
        "expected asymmetric slot failure, got: {err}"
    );

    // Negative control 2: 1-instruction mutant breaking 16-byte stack alignment (`add rsp, 16` instead of `add rsp, 8`).
    let mut bad_align = valid.clone();
    let add_pos = bad_align
        .windows(4)
        .position(|w| w == [0x48, 0x83, 0xC4, 0x08])
        .unwrap();
    bad_align[add_pos + 3] = 0x10;
    let err = verify_context_switch_abi_bytes("bad_align", ".text", &bad_align, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("alignment") || err.to_string().contains("balance"),
        "expected stack alignment failure, got: {err}"
    );

    // Negative control 2b: 1-instruction mutant dropping `ldmxcsr` after `stmxcsr`.
    let mut drop_ldmxcsr = valid.clone();
    let ld_pos = drop_ldmxcsr
        .windows(4)
        .position(|w| w == [0x0F, 0xAE, 0x14, 0x24])
        .unwrap();
    drop_ldmxcsr[ld_pos..ld_pos + 4].copy_from_slice(&[0x90, 0x90, 0x90, 0x90]);
    let err = verify_context_switch_abi_bytes("drop_ldmxcsr", ".text", &drop_ldmxcsr, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("control-word"),
        "expected control-word failure, got: {err}"
    );

    // Negative control 2c: red-zone corruption (`mov [rsp - 8], rax` = `48 89 44 24 F8`).
    let mut red_zone_bad = vec![0x48, 0x89, 0x44, 0x24, 0xF8];
    red_zone_bad.extend_from_slice(&valid);
    let err = verify_context_switch_abi_bytes("red_zone_bad", ".text", &red_zone_bad, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("red zone"),
        "expected red-zone failure, got: {err}"
    );

    // Negative control 4: 1-bit `.text` tamper on `AsmPreservationWitness` MUST fail closed!
    let mut tampered = valid.clone();
    tampered[0] ^= 0x01;
    let err = witness.verify_against_bytes(&tampered).unwrap_err();
    assert!(
        err.to_string().contains("tamper"),
        "expected tamper failure, got: {err}"
    );

    // Negative control 4b: 1-field JSON tamper on `AsmPreservationWitness` MUST fail closed!
    let mut bad_witness = witness.clone();
    bad_witness.instruction_count += 1;
    let err = bad_witness.verify_against_bytes(&valid).unwrap_err();
    assert!(
        err.to_string().contains("digest tamper"),
        "expected witness digest tamper failure, got: {err}"
    );
}

#[test]
fn positive_and_negative_controls_for_struct_and_delegated_context_switches() {
    // Struct-based context switch (`rdi` = from, `rsi` = to):
    // Saves rbx(+0), rbp(+8), r12(+16), r13(+24), r14(+32), r15(+40), rsp(+48), mxcsr(+56), fcw(+60)
    // and symmetrically restores them from `[rsi + off]`, returning via `ret`.
    let valid_struct: Vec<u8> = vec![
        0x48, 0x89, 0x1F, // mov [rdi], rbx
        0x48, 0x89, 0x6F, 0x08, // mov [rdi+8], rbp
        0x4C, 0x89, 0x67, 0x10, // mov [rdi+16], r12
        0x4C, 0x89, 0x6F, 0x18, // mov [rdi+24], r13
        0x4C, 0x89, 0x77, 0x20, // mov [rdi+32], r14
        0x4C, 0x89, 0x7F, 0x28, // mov [rdi+40], r15
        0x48, 0x89, 0x67, 0x30, // mov [rdi+48], rsp
        0x0F, 0xAE, 0x5F, 0x38, // stmxcsr [rdi+56]
        0xD9, 0x7F, 0x3C, // fnstcw [rdi+60]
        0x48, 0x8B, 0x1E, // mov rbx, [rsi]
        0x48, 0x8B, 0x6E, 0x08, // mov rbp, [rsi+8]
        0x4C, 0x8B, 0x66, 0x10, // mov r12, [rsi+16]
        0x4C, 0x8B, 0x6E, 0x18, // mov r13, [rsi+24]
        0x4C, 0x8B, 0x76, 0x20, // mov r14, [rsi+32]
        0x4C, 0x8B, 0x7E, 0x28, // mov r15, [rsi+40]
        0x48, 0x8B, 0x66, 0x30, // mov rsp, [rsi+48]
        0x0F, 0xAE, 0x56, 0x38, // ldmxcsr [rsi+56]
        0xD9, 0x6E, 0x3C, // fldcw [rsi+60]
        0xC3, // ret
    ];
    let w = verify_context_switch_abi_bytes("ctx_struct_switch", ".text", &valid_struct, &[], None)
        .unwrap();
    assert_eq!(w.context_switch_mode, Some(ContextSwitchMode::DirectStructSwitch));
    assert_eq!(w.preserved_control_words, vec!["mxcsr", "x87-fcw"]);
    w.verify_against_bytes(&valid_struct).unwrap();

    // 1-instruction mutant skipping restore of `r12` (`4C 8B 66 10` -> 4x nop).
    let mut skip_r12 = valid_struct.clone();
    let r12_pos = skip_r12
        .windows(4)
        .position(|w| w == [0x4C, 0x8B, 0x66, 0x10])
        .unwrap();
    skip_r12[r12_pos..r12_pos + 4].copy_from_slice(&[0x90, 0x90, 0x90, 0x90]);
    let err = verify_context_switch_abi_bytes("skip_r12", ".text", &skip_r12, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("r12"),
        "expected missing r12 error, got: {err}"
    );

    // Delegated runtime-switch trampoline (matches real `setjmp`/`longjmp` wrapper ABI):
    // push rbx; call _setjmp; test eax, eax; je +2; pop rbx; ret; call longjmp
    let delegated = vec![
        0x53, // 0: push rbx (rsp_delta = -8 -> 16-byte aligned for call!)
        0xE8, 0x00, 0x00, 0x00, 0x00, // 1: call _setjmp (reloc @ 2)
        0x85, 0xC0, // 6: test eax, eax
        0x74, 0x02, // 8: je 0x0c
        0x5B, // a: pop rbx
        0xC3, // b: ret
        0xE8, 0x00, 0x00, 0x00, 0x00, // c: call longjmp (reloc @ 0xd)
    ];
    let relocs = vec![reloc(2, "_setjmp"), reloc(0xd, "longjmp")];
    let wd = verify_context_switch_abi_bytes("trampoline_switch", ".text", &delegated, &relocs, None)
        .unwrap();
    assert_eq!(
        wd.context_switch_mode,
        Some(ContextSwitchMode::DelegatedRuntimeSwitch)
    );
    assert_eq!(wd.preserved_callee_saved_gprs, vec!["rbx"]);
    assert_eq!(wd.delegated_switch_callees, vec!["_setjmp", "longjmp"]);

    // Negative control: delegated trampoline with misaligned `call` (drop `push rbx` & `pop rbx`).
    let misaligned_delegated = vec![
        0xE8, 0x00, 0x00, 0x00, 0x00, // 0: call _setjmp with rsp_delta = 0 (misaligned!)
        0xC3,
    ];
    let err = verify_context_switch_abi_bytes(
        "misaligned_delegated",
        ".text",
        &misaligned_delegated,
        &[reloc(1, "_setjmp")],
        None,
    )
    .unwrap_err();
    assert!(
        err.to_string().contains("16-byte"),
        "expected 16-byte alignment error, got: {err}"
    );
}

#[test]
fn positive_and_negative_controls_for_barriers_atomics_and_bitops() {
    // Positive: mfence + ret
    let mfence_bytes = [0x0F, 0xAE, 0xF0, 0xC3];
    let wb = verify_memory_barrier_asm_bytes("full_fence", ".text", &mfence_bytes, &[], None)
        .unwrap();
    assert_eq!(wb.abi_kind, AsmAbiKind::MemoryBarrier);
    assert_eq!(wb.verified_instructions, vec!["0x00:mfence"]);
    wb.verify_against_bytes(&mfence_bytes).unwrap();

    // Positive: pause + ret
    let pause_bytes = [0xF3, 0x90, 0xC3];
    let wp = verify_memory_barrier_asm_bytes("cpu_pause", ".text", &pause_bytes, &[], None)
        .unwrap();
    assert_eq!(wp.verified_instructions, vec!["0x00:pause"]);

    // Positive: LLVM canonical SeqCst fence `lock orl $0, -4(%rsp); ret`
    let lock_or_stack = [0xF0, 0x83, 0x4C, 0x24, 0xFC, 0x00, 0xC3];
    let wl = verify_memory_barrier_asm_bytes("seq_cst_fence", ".text", &lock_or_stack, &[], None)
        .unwrap();
    assert_eq!(wl.verified_instructions, vec!["0x00:lock-or-zero"]);

    // Negative control 3: 1-instruction mutant replacing `mfence` with `nop` (`90 c3`).
    let nop_bytes = [0x90, 0x90, 0x90, 0xC3];
    let err = verify_memory_barrier_asm_bytes("nop_mutant", ".text", &nop_bytes, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("no explicit memory barrier"),
        "expected missing barrier failure, got: {err}"
    );

    // Negative control: unintended control-flow escape (`mfence; jmp rax`).
    let escape_bytes = [0x0F, 0xAE, 0xF0, 0xFF, 0xE0];
    let err = verify_memory_barrier_asm_bytes("escape_fence", ".text", &escape_bytes, &[], None)
        .unwrap_err();
    assert!(
        err.to_string().contains("indirect `jmp`"),
        "expected control-flow escape failure, got: {err}"
    );

    // Positive: atomic `lock cmpxchg [rdi], rsi; ret` and `xchg [rdi], al; ret`.
    let lock_cmpxchg = [0xF0, 0x48, 0x0F, 0xB1, 0x37, 0xC3];
    let wa = verify_atomic_op_asm_bytes("cas64", ".text", &lock_cmpxchg, &[], None).unwrap();
    assert_eq!(wa.abi_kind, AsmAbiKind::AtomicOp);
    assert_eq!(wa.verified_instructions, vec!["0x00:lock-cmpxchg"]);

    // Negative: stripped `lock` prefix (`cmpxchg [rdi], rsi; ret`) MUST fail closed!
    let unlocked_cmpxchg = [0x48, 0x0F, 0xB1, 0x37, 0xC3];
    assert!(
        verify_atomic_op_asm_bytes("unlocked_cas64", ".text", &unlocked_cmpxchg, &[], None)
            .is_err()
    );

    // Positive: bitops `bsr eax, edi; xor eax, 31; ret` and `tzcnt eax, edi; ret`.
    let clz_bytes = [0x0F, 0xBD, 0xC7, 0x83, 0xF0, 0x1F, 0xC3];
    let wbit = verify_bit_op_asm_bytes("clz32", ".text", &clz_bytes, &[], None).unwrap();
    assert_eq!(wbit.abi_kind, AsmAbiKind::BitOp);
    assert_eq!(wbit.verified_instructions, vec!["0x00:bsr"]);

    // Negative: bitop mutant replacing `bsr` with `mov eax, edi; ret`.
    let not_bitop = [0x89, 0xF8, 0xC3];
    assert!(verify_bit_op_asm_bytes("not_bitop", ".text", &not_bitop, &[], None).is_err());
}

#[test]
fn real_clang_compiled_context_switch_barrier_and_1_insn_mutants() {
    let Ok(bin) = discover_compiler("clang++") else {
        return;
    };
    let compiler = probe_compiler_identity(&bin).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let src_path = tmp.path().join("generic_asm_abi.cc");
    let obj_path = tmp.path().join("generic_asm_abi.o");

    // Strictly generic x86-64 System V ABI C/asm fixture (no target-repo-specific code).
    let src = r#"
#include <stdint.h>

extern "C" {

// Positive control 1: full System V AMD64 stack-based context switch with MXCSR & x87 FCW.
__attribute__((naked)) void ctx_switch_valid(void** old_sp, void* new_sp) {
    __asm__ volatile (
        "pushq %%rbp\n\t"
        "pushq %%rbx\n\t"
        "pushq %%r12\n\t"
        "pushq %%r13\n\t"
        "pushq %%r14\n\t"
        "pushq %%r15\n\t"
        "subq $8, %%rsp\n\t"
        "stmxcsr (%%rsp)\n\t"
        "fnstcw 4(%%rsp)\n\t"
        "movq %%rsp, (%%rdi)\n\t"
        "movq %%rsi, %%rsp\n\t"
        "ldmxcsr (%%rsp)\n\t"
        "fldcw 4(%%rsp)\n\t"
        "addq $8, %%rsp\n\t"
        "popq %%r15\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbx\n\t"
        "popq %%rbp\n\t"
        "retq\n\t"
        ::: "memory"
    );
}

// Negative control 1: 1-instruction mutant dropping `popq %r15`.
__attribute__((naked)) void ctx_switch_mutant_drop_r15(void** old_sp, void* new_sp) {
    __asm__ volatile (
        "pushq %%rbp\n\t"
        "pushq %%rbx\n\t"
        "pushq %%r12\n\t"
        "pushq %%r13\n\t"
        "pushq %%r14\n\t"
        "pushq %%r15\n\t"
        "subq $8, %%rsp\n\t"
        "stmxcsr (%%rsp)\n\t"
        "fnstcw 4(%%rsp)\n\t"
        "movq %%rsp, (%%rdi)\n\t"
        "movq %%rsi, %%rsp\n\t"
        "ldmxcsr (%%rsp)\n\t"
        "fldcw 4(%%rsp)\n\t"
        "addq $8, %%rsp\n\t"
        "nop\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbx\n\t"
        "popq %%rbp\n\t"
        "retq\n\t"
        ::: "memory"
    );
}

// Negative control 2: 1-instruction mutant breaking 16-byte stack alignment (unbalanced `subq $8, %rsp`).
__attribute__((naked)) void ctx_switch_mutant_misaligned(void** old_sp, void* new_sp) {
    __asm__ volatile (
        "pushq %%rbp\n\t"
        "pushq %%rbx\n\t"
        "pushq %%r12\n\t"
        "pushq %%r13\n\t"
        "pushq %%r14\n\t"
        "pushq %%r15\n\t"
        "subq $8, %%rsp\n\t"
        "movq %%rsp, (%%rdi)\n\t"
        "movq %%rsi, %%rsp\n\t"
        "popq %%r15\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbx\n\t"
        "popq %%rbp\n\t"
        "retq\n\t"
        ::: "memory"
    );
}

// Positive control 2: explicit mfence memory barrier.
void barrier_mfence() {
    __asm__ volatile ("mfence" ::: "memory");
}

// Negative control 3: 1-instruction mutant replacing `mfence` with `nop`.
void barrier_mutant_nop() {
    __asm__ volatile ("nop" ::: "memory");
}

// Positive control 3: explicit lock-prefixed atomic add and spin pause.
void atomic_touch_byte(char* p) {
    __asm__ volatile ("lock orb $0, %0" : "+m"(*p) :: "memory");
}

void spin_pause() {
    __asm__ volatile ("pause" ::: "memory");
}

unsigned bit_clz(unsigned x) {
    return __builtin_clz(x);
}

}
"#;
    std::fs::write(&src_path, src).unwrap();

    let mut cmd = compiler_command(&compiler);
    cmd.args([
        "-std=gnu++23",
        "-target",
        "x86_64-unknown-linux-gnu",
        "-O2",
        "-fno-exceptions",
        "-fcf-protection=none",
        "-c",
        "-o",
    ])
    .arg(&obj_path)
    .arg(&src_path);
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "clang++ failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let elf = parse_elf64_object(&obj_path).unwrap();

    // Positive controls pass and verify against ELF bytes!
    let w_ctx = verify_context_switch_abi(&elf, "ctx_switch_valid").unwrap();
    assert_eq!(w_ctx.abi_kind, AsmAbiKind::ContextSwitch);
    assert_eq!(
        w_ctx.context_switch_mode,
        Some(ContextSwitchMode::DirectStackSwitch)
    );
    assert_eq!(w_ctx.preserved_callee_saved_gprs.len(), 6);
    assert_eq!(w_ctx.preserved_control_words, vec!["mxcsr", "x87-fcw"]);
    w_ctx.verify_against_elf(&elf).unwrap();

    let w_bar = verify_memory_barrier_asm(&elf, "barrier_mfence").unwrap();
    assert_eq!(w_bar.abi_kind, AsmAbiKind::MemoryBarrier);
    w_bar.verify_against_elf(&elf).unwrap();

    let w_pause = verify_memory_barrier_asm(&elf, "spin_pause").unwrap();
    assert_eq!(w_pause.abi_kind, AsmAbiKind::MemoryBarrier);

    let w_atom = verify_atomic_op_asm(&elf, "atomic_touch_byte").unwrap();
    assert_eq!(w_atom.abi_kind, AsmAbiKind::AtomicOp);

    let w_bit = verify_bit_op_asm(&elf, "bit_clz").unwrap();
    assert_eq!(w_bit.abi_kind, AsmAbiKind::BitOp);

    // Negative controls ALL fail closed!
    assert!(verify_asm_abi(&elf, "ctx_switch_mutant_drop_r15", AsmAbiKind::ContextSwitch).is_err());
    assert!(verify_asm_abi(&elf, "ctx_switch_mutant_misaligned", AsmAbiKind::ContextSwitch).is_err());
    assert!(verify_asm_abi(&elf, "barrier_mutant_nop", AsmAbiKind::MemoryBarrier).is_err());

    // Negative control 4: 1-bit `.text` tamper on `AsmPreservationWitness` fails closed!
    let obj_bytes = std::fs::read(&obj_path).unwrap();
    let sym = elf.get_function("ctx_switch_valid").unwrap();
    let mut tampered_obj_bytes = obj_bytes.clone();
    tampered_obj_bytes[sym.file_offset] ^= 0x01;
    let tampered_elf =
        contracts_exec::target_x86_64::parse_elf64_object_bytes(&tampered_obj_bytes, "tampered.o")
            .unwrap();
    assert!(w_ctx.verify_against_elf(&tampered_elf).is_err());

    // Integration with `cpp_m2`: compiles TU and automatically attaches verified
    // `AsmPreservationWitness` to `SymbolM2Evidence` & `ResolvedSymbolBinding`.
    let m2_src = "\
extern \"C\" {\n\
__attribute__((naked)) void m2_switch(void** a, void* b) {\n\
  __asm__ volatile (\n\
    \"pushq %%rbp; pushq %%rbx; pushq %%r12; pushq %%r13; pushq %%r14; pushq %%r15;\"\n\
    \"movq %%rsp, (%%rdi); movq %%rsi, %%rsp;\"\n\
    \"popq %%r15; popq %%r14; popq %%r13; popq %%r12; popq %%rbx; popq %%rbp; retq\"\n\
    ::: \"memory\");\n\
}\n\
void m2_fence() { __asm__ volatile (\"mfence\" ::: \"memory\"); }\n\
}\n";
    let (arts, _) = compile_and_inspect_tu_with_bytes(
        &compiler,
        &[
            "-std=gnu++23".into(),
            "-O2".into(),
            "-fno-exceptions".into(),
            "-fcf-protection=none".into(),
        ],
        &[],
        "m2_asm.cc",
        m2_src,
    )
    .unwrap();
    let sw_bind = arts.resolve_symbol_binding("m2_asm.cc", 2, "m2_switch");
    assert_eq!(sw_bind.kind, SymbolBindingKind::DirectElfSymbol);
    let sw_w = sw_bind
        .asm_witness
        .as_ref()
        .expect("m2_switch should have verified AsmPreservationWitness");
    assert_eq!(sw_w.abi_kind, AsmAbiKind::ContextSwitch);
    assert!(asm_discharged_by_witness(true, Some(sw_w)));
    assert!(!asm_discharged_by_witness(true, None));

    let fence_bind = arts.resolve_symbol_binding("m2_asm.cc", 9, "m2_fence");
    assert_eq!(fence_bind.kind, SymbolBindingKind::DirectElfSymbol);
    let fence_w = fence_bind
        .asm_witness
        .as_ref()
        .expect("m2_fence should have verified AsmPreservationWitness");
    assert_eq!(fence_w.abi_kind, AsmAbiKind::MemoryBarrier);
}
