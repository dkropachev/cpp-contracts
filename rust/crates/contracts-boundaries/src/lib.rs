//! Native Rust `#211`–`#219` boundary policy engine.
//!
//! Validates `boundaries.toml` and Seastar's `impossible-and-trusted.json`,
//! evaluates verification reports against cataloged trust/impossibility
//! boundaries, diffs registries to reject weakening/hollowing regressions, and
//! converts legacy JSON registries into canonical `boundaries.toml`.

pub mod audit;
pub mod diff;
pub mod error;
pub mod matcher;
pub mod model;
pub mod validate;

pub use audit::{build_compliant_template, evaluate_report, EvaluationReport};
pub use diff::{diff_registries, DiffReport};
pub use error::{BoundaryError, PolicyViolation};
pub use matcher::{
    fnmatchcase, match_target_boundaries, normalize_target_source_path, strip_template_args,
};
pub use model::{
    BoundaryEntry, BoundaryRegistry, CategoryDef, ProgressPolicy, RegistryScope,
    RequiredAssumption, SourceDescriptor, VerdictVocabulary, ALLOWED_BOUNDARY_VERDICTS,
    ALL_VERDICTS, ANNOTATION_READINESS_STATUSES, ASSUMPTION_CATEGORIES, BOUNDARY_KINDS,
    NATIVE_CATEGORIES, NATIVE_REGISTRY_KIND, REGISTRY_SCHEMA_VERSION, REQUIRED_SEASTAR_ISSUES,
    SEASTAR_CANONICAL_CATEGORIES, SEASTAR_REGISTRY_KIND, SOURCE_SCOPES,
};
pub use validate::{
    convert_json_to_toml, load_registry, parse_registry_json, parse_registry_toml, registry_digest,
    registry_to_toml_string, validate_registry, ValidationSummary,
};
