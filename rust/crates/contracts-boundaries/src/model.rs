//! Strict `#[serde(deny_unknown_fields)]` data model for boundary registries
//! (supporting both native `boundaries.toml` and Seastar's `impossible-and-trusted.json`).

use serde::{Deserialize, Serialize};

/// Supported boundary registry schema version.
pub const REGISTRY_SCHEMA_VERSION: u32 = 1;

/// Canonical Seastar boundary registry `kind`.
pub const SEASTAR_REGISTRY_KIND: &str = "seastar-boundary-registry";

/// Native M3 generic boundary registry `kind`.
pub const NATIVE_REGISTRY_KIND: &str = "boundary-registry";

/// Native M3 boundary category allowlist.
pub const NATIVE_CATEGORIES: &[&str] = &[
    "impossibility",
    "ffi",
    "syscall_and_kernel",
    "compiler_and_toolchain",
    "callback_and_policy",
    "generated_and_unexamined",
];

/// Seastar's canonical 5 boundary categories (in exact required order).
pub const SEASTAR_CANONICAL_CATEGORIES: &[&str] = &[
    "third-party-ffi-and-libraries",
    "kernel-hardware-and-low-level-runtime",
    "optimizing-compiler-and-coroutine-lowering",
    "undecidable-environment-and-caller-generality",
    "generated-and-unexamined-dimensions",
];

/// Allowed `boundary_kind` values.
pub const BOUNDARY_KINDS: &[&str] = &[
    "external-trusted-component",
    "impossible-unconditional-guarantee",
    "unverified-toolchain",
    "generated-code-boundary",
    "unexamined-configuration-dimension",
];

/// Allowed `required_assumptions[].category` values.
pub const ASSUMPTION_CATEGORIES: &[&str] = &[
    "external_ffi_abi",
    "os_kernel_syscall",
    "hardware_dma_memory",
    "compiler_translation",
    "peer_network_liveness",
    "scheduler_fairness",
    "realtime_timing_bound",
    "caller_callback_contract",
    "fault_termination_model",
    "generator_interface_contract",
    "build_configuration_scope",
];

/// Core proof/boundary verdict vocabulary required in every registry.
pub const CORE_VERDICTS: &[&str] = &[
    "proved",
    "conditional",
    "violated",
    "unproved",
    "unsupported",
    "tool-error",
    "unexamined",
];

/// Full proof/boundary verdict vocabulary (including single-meaning declaration verdicts).
pub const ALL_VERDICTS: &[&str] = &[
    "proved",
    "conditional",
    "non-callable",
    "interface-contract",
    "assumed-boundary",
    "violated",
    "unproved",
    "unsupported",
    "tool-error",
    "unexamined",
];

/// Core verdicts allowed for cataloged boundaries (NEVER `"proved"`).
pub const CORE_ALLOWED_BOUNDARY_VERDICTS: &[&str] = &["conditional", "unsupported", "unexamined"];

/// Verdicts allowed for cataloged non-provable boundaries (NEVER `"proved"`).
pub const ALLOWED_BOUNDARY_VERDICTS: &[&str] = &[
    "conditional",
    "non-callable",
    "interface-contract",
    "assumed-boundary",
    "unsupported",
    "unexamined",
];

/// Annotation readiness statuses (strictly separate from proof verdicts).
pub const ANNOTATION_READINESS_STATUSES: &[&str] = &["ready", "pending"];

/// Valid source scope descriptors.
pub const SOURCE_SCOPES: &[&str] = &["whole-file", "symbol-scoped"];

/// Upstream tracking issues required in Seastar's canonical boundary registry.
pub const REQUIRED_SEASTAR_ISSUES: &[&str] = &[
    "dkropachev/cpp-contracts#189",
    "dkropachev/cpp-contracts#211",
    "dkropachev/cpp-contracts#212",
    "dkropachev/cpp-contracts#216",
    "dkropachev/cpp-contracts#217",
    "dkropachev/cpp-contracts#218",
    "dkropachev/cpp-contracts#219",
];

/// Top-level boundary registry document.
///
/// `#[serde(deny_unknown_fields)]` guarantees that any unknown or weakening
/// key (`enforced`, `weakened`, `active`, `required`, `waived`, etc.) fails
/// closed at parse time.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundaryRegistry {
    pub schema_version: u32,
    pub kind: String,
    pub repository: String,
    pub scope: RegistryScope,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verdict_vocabulary: Option<VerdictVocabulary>,
    pub categories: Vec<CategoryDef>,
    pub entries: Vec<BoundaryEntry>,
}

/// Scope metadata for a boundary registry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegistryScope {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub branch: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub declared_profiles: Vec<String>,
    pub policy_statement: String,
}

/// Declared verdict vocabulary metadata.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerdictVocabulary {
    pub all: Vec<String>,
    pub allowed_for_boundaries: Vec<String>,
    pub unconditionally_forbidden_for_boundaries: Vec<String>,
    pub annotation_readiness_separate: Vec<String>,
}

/// Category definition in a boundary registry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CategoryDef {
    pub id: String,
    pub title: String,
    pub description: String,
}

/// A single cataloged trust or impossibility boundary entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundaryEntry {
    pub id: String,
    pub category: String,
    pub title: String,
    pub boundary_kind: String,
    pub sources: Vec<SourceDescriptor>,
    pub target_patterns: Vec<String>,
    pub rationale: String,
    pub strongest_achievable_guarantee: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub issues: Vec<String>,
    pub required_assumptions: Vec<RequiredAssumption>,
    pub allowed_verdicts: Vec<String>,
    pub forbidden_verdicts: Vec<String>,
    pub progress_policy: ProgressPolicy,
}

/// Source file descriptor within a boundary entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceDescriptor {
    pub path: String,
    #[serde(default)]
    pub generated: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generator: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generator_source: Option<String>,
    pub scope: String,
}

/// Required explicit assumption for a `conditional` verdict on a boundary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RequiredAssumption {
    pub id: String,
    pub category: String,
    pub description: String,
    pub discharge_path: String,
}

/// Safety-vs-progress separation policy for a boundary entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgressPolicy {
    pub discharged_by_safety: bool,
    pub requires_separate_progress_premises: bool,
    pub note: String,
}
