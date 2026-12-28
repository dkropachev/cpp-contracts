//! Native Rust frontend (`contracts-frontend-rust`):
//! - `driver`: pinned `cpp-contracts-rustc-driver` orchestrator & strict MIR/contract parser
//! - `features`: `#185` Cargo feature combination enumerator, axis partitioner, and `EquivalenceJustification`
//! - `shared_ir`: unified cross-language verification IR schema v1 (`SharedVerificationUnit`)

pub mod driver;
pub mod error;
pub mod features;
pub mod shared_ir;

pub use driver::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, parse_driver_output,
    ContractMetadata, DriverConfig, DriverInvocationPlan, PinnedDriver, RawDriverExtraction,
    RawRustFunction, RustDefinition, RustExtractionReport, Translation,
};
pub use error::RustFrontendError;
pub use features::{
    build_equivalence_justification, enumerate_requests, partition_feature_space,
    validate_equivalence_justification, EquivalenceClass, EquivalenceJustification,
    FeatureMemberEvidence, FeaturePartition, FeatureRequest, FeatureSpace, PackageFeatureSpec,
    PartitionBucket, EQUIVALENCE_KIND, EQUIVALENCE_SCHEMA_VERSION,
};
pub use shared_ir::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedContract, SharedExpr,
    SharedLanguage, SharedParameter, SharedType, SharedVerificationUnit, SourceLocation,
    SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
};
