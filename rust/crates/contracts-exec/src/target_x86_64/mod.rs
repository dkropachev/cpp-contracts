//! Linux x86-64 ELF64 `ET_REL` parser, raw machine-code byte decoder with CPU
//! feature gating, System V AMD64 ABI symbolic executor, and dual-kernel AnTT
//! refinement replay (#203).

pub mod decoder;
pub mod elf_obj;
pub mod refinement;
pub mod semantics;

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
