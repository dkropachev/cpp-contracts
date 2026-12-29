//! LLVM 22 IR extraction, DataLayout engine, textual IR parser, path-complete
//! symbolic CFG verifier, and dual-kernel AnTT replay (#201).

pub mod datalayout;
pub mod extract;
pub mod parser;
pub mod scalar;
pub mod symbolic;

pub use datalayout::{
    align_up, alignment_divides, compute_gep_offset, compute_type_layout, is_power_of_two,
    parse_llvm_type, resolve_type, AlignmentSpec, DataLayout, DynamicGepTerm, Endianness,
    GepOffsetResult, LlvmType, PointerLayout, TypeLayout,
};
pub use extract::{
    compiler_command, discover_compiler, extract_llvm_ir, extract_validation_fixture,
    probe_compiler_identity, BuildProfile, CompilerIdentity, LlvmExtractionOutput,
    LlvmExtractionReceipt, CPP_VALIDATION_FIXTURE, REQUIRED_TARGET_TRIPLE, RUST_VALIDATION_FIXTURE,
};
pub use parser::{
    parse_llvm_ir, AttrValue, GepIndex, InstOperands, LlvmBasicBlock, LlvmFunction,
    LlvmInstruction, LlvmModule, LlvmParam, PhiIncoming, SwitchCase,
};
pub use symbolic::{
    check_llvm_correspondence, cmp_pred_to_antt, explore_symbolic_cfg, sym_expr_to_antt,
    verify_llvm_correspondence_dual_kernel, BehaviorKind, ExtractedLlvmFacts,
    LlvmCorrespondenceResult, LlvmVerificationEvidence, SourceFunctionSpec, SourceParamSpec,
    StructFieldSpec, StructLayoutSpec, SymEffect, SymExpr, SymMemSlot, SymPath, SymWrite,
};
