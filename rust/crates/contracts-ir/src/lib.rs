//! Language-neutral cross-language verification IR (`contracts-ir`).
//!
//! Unifies C++ (`contracts-frontend-cpp`) and Rust (`contracts-frontend-rust`)
//! extraction outputs with `#[serde(deny_unknown_fields)]`, strict separation
//! of `AnnotationStatus` vs `ProofStatus`, explicit overflow/abnormal outcome
//! modeling, `progress.discharged_by_safety == false` enforcement, and rich
//! functional IR nodes (struct/opaque-field projection & update, cursor splits,
//! collections, maps/sets, byte sequences, and async protocol state transitions).

pub mod cfg;
pub mod error;
pub mod shared_ir;

pub use cfg::{
    BasicBlock, BlockId, CfgContract, CfgFunction, CfgMetadata, CfgStmt, CfgTerminator,
    ExecutionDomain, LoopHeader, ModifiesTarget, PhiIncoming, PhiNode, SsaVar, SwitchCase,
    UnwindEdge, CFG_IR_SCHEMA_VERSION, CFG_IR_SEMANTICS,
};
pub use error::IrError;
pub use shared_ir::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedContract, SharedExpr,
    SharedLanguage, SharedParameter, SharedType, SharedVerificationUnit, SourceLocation,
    SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
};
