//! Linux x86-64 ELF64 `ET_REL` parser, raw machine-code byte decoder with CPU
//! feature gating, System V AMD64 ABI symbolic executor, machine-level inline asm &
//! context-switch ABI verifier (#597), and dual-kernel AnTT refinement replay (#203).

pub mod asm_abi;
pub mod decoder;
pub mod elf_obj;
pub mod refinement;
pub mod semantics;

pub use asm_abi::{
    detect_verified_asm_witness, verify_asm_abi, verify_atomic_op_asm, verify_atomic_op_asm_bytes,
    verify_bit_op_asm, verify_bit_op_asm_bytes, verify_context_switch_abi,
    verify_context_switch_abi_bytes, verify_memory_barrier_asm, verify_memory_barrier_asm_bytes,
    AsmAbiKind, AsmPreservationWitness, ContextSwitchMode, SYSTEM_V_CALLEE_SAVED_GPRS,
};
pub use decoder::{
    decode_x86_64_function, feature_bitmask, DecodedFunction, DecodedInstruction, Operand,
};
pub use elf_obj::{
    inspect_elf64_executable, inspect_elf64_executable_bytes, parse_elf64_object,
    parse_elf64_object_bytes, ElfExecutableInspection, ElfFunctionSymbol, ElfObjectArtifact,
    ElfRelocation, ElfSection,
};
pub use refinement::{
    check_x86_64_refinement, extract_x86_64_object, extract_x86_64_validation_fixture,
    verify_x86_64_dual_kernel, X86ExtractionOutput, X86RefinementResult, X86VerificationEvidence,
};
pub use semantics::{
    execute_x86_64_symbolic, trunc_x, xcond_to_antt_mexpr, xexpr_to_antt_mexpr, X86Path,
    X86SymbolicSummary, XCallEffect, XCond, XExpr, XStoreEffect,
};
