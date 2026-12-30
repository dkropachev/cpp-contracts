//! Strict `#[serde(deny_unknown_fields)]` data model for boundary registries
//! (supporting both native `boundaries.toml` and Seastar's `impossible-and-trusted.json`).

use serde::{Deserialize, Serialize};

use crate::attestation::ExternalProofAttestation;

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

/// Allowed `boundary_class` values.
pub const BOUNDARY_CLASSES: &[&str] = &["unverified-tcb", "specification-premise"];

/// Classification separating genuinely unverified external code/toolchains
/// (`unverified-tcb`) from domain/liveness/environment premises referenced by
/// contracts (`specification-premise`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum BoundaryClass {
    /// External binaries/FFI, OS kernel, unverified optimizing compiler passes,
    /// generated code boundaries, or unexamined configuration dimensions.
    UnverifiedTcb,
    /// Domain, liveness, or environment premises referenced by contracts
    /// (e.g., silent remote peers, arbitrary caller callbacks, scheduler fairness)
    /// — never counted as unverified external code.
    SpecificationPremise,
}

impl BoundaryClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UnverifiedTcb => "unverified-tcb",
            Self::SpecificationPremise => "specification-premise",
        }
    }

    pub const fn is_unverified_tcb(self) -> bool {
        matches!(self, Self::UnverifiedTcb)
    }

    pub const fn is_specification_premise(self) -> bool {
        matches!(self, Self::SpecificationPremise)
    }

    /// Derive the default `BoundaryClass` for a given `boundary_kind`.
    ///
    /// Only `impossible-unconditional-guarantee` defaults to
    /// `SpecificationPremise`; all external/toolchain/generated/unexamined
    /// boundary kinds default fail-closed to `UnverifiedTcb`.
    pub fn default_for_kind(boundary_kind: &str) -> Self {
        match boundary_kind {
            "impossible-unconditional-guarantee" => Self::SpecificationPremise,
            _ => Self::UnverifiedTcb,
        }
    }
}

impl std::fmt::Display for BoundaryClass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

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
    /// Optional inline external formal proof attestations (`#600`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub external_attestations: Vec<ExternalProofAttestation>,
}

impl BoundaryRegistry {
    /// Count of cataloged boundaries classified as `unverified-tcb`.
    pub fn unverified_tcb_count(&self) -> usize {
        self.entries.iter().filter(|e| e.is_unverified_tcb()).count()
    }

    /// Count of cataloged boundaries classified as `specification-premise`.
    pub fn specification_premise_count(&self) -> usize {
        self.entries
            .iter()
            .filter(|e| e.is_specification_premise())
            .count()
    }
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_class: Option<BoundaryClass>,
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

impl BoundaryEntry {
    /// Effective boundary classification: explicit `boundary_class` if set,
    /// otherwise derived deterministically from `boundary_kind`.
    pub fn effective_boundary_class(&self) -> BoundaryClass {
        self.boundary_class
            .unwrap_or_else(|| BoundaryClass::default_for_kind(&self.boundary_kind))
    }

    pub fn is_unverified_tcb(&self) -> bool {
        self.effective_boundary_class().is_unverified_tcb()
    }

    pub fn is_specification_premise(&self) -> bool {
        self.effective_boundary_class().is_specification_premise()
    }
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
