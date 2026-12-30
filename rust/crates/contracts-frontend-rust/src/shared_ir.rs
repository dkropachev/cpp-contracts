//! Re-export of the language-neutral shared verification IR from `contracts-ir`.
pub use contracts_ir::{
    ArithmeticDomain, ExprDomain, IrError, OutcomeKind, OverflowMode, SharedContract, SharedExpr,
    SharedLanguage, SharedParameter, SharedType, SharedVerificationUnit, SourceLocation,
    SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
};
