//! Declarative `contracts.toml` manifest schema, fail-closed validator,
//! and upward discovery refusing symlinks.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::error::SchemaError;
use crate::fs_safe::{
    is_normalized_relpath, read_regular_to_string, reject_symlink_ancestors,
};

/// Canonical configuration filename.
pub const CONFIG_FILENAME: &str = "contracts.toml";

/// Current `contracts.toml` schema version.
pub const CONFIG_SCHEMA_VERSION: u32 = 1;

/// Supported project languages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ProjectLanguage {
    Cpp,
    Rust,
}

impl std::fmt::Display for ProjectLanguage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Cpp => f.write_str("cpp"),
            Self::Rust => f.write_str("rust"),
        }
    }
}

/// Top-level `contracts.toml` schema (`#[serde(deny_unknown_fields)]`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractsConfig {
    pub schema_version: u32,
    pub project: ProjectConfig,
    pub toolchain: ToolchainConfig,
    pub boundaries: BoundariesConfig,
    #[serde(default)]
    pub profiles: BTreeMap<String, ProfileConfig>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rust_dependencies: BTreeMap<String, RustDependencyGroup>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rust_artifacts: BTreeMap<String, RustArtifactConfig>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rust_mutations: BTreeMap<String, RustMutationGroup>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rust_checks: Option<RustChecks>,
    #[serde(default)]
    pub features: Option<FeaturesConfig>,
    #[serde(default)]
    pub usage: Option<UsageConfig>,
    #[serde(default)]
    pub budgets: Option<BudgetsConfig>,
    #[serde(default)]
    pub exec: Option<ExecConfig>,
    #[serde(default)]
    pub progress: Option<ProgressConfig>,
    #[serde(default)]
    pub proc_macros: Option<ProcMacrosConfig>,
    #[serde(default)]
    pub lints: Option<LintsConfig>,
}

/// Negative controls selected by a single Cargo cfg. The checked IDs refer
/// to the independently compiled variant, never to display names.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RustMutationGroup {
    pub package: String,
    pub profile: String,
    pub cfg: String,
    #[serde(default)]
    pub functional: Vec<String>,
    #[serde(default)]
    pub progress: Vec<String>,
    #[serde(default)]
    pub undeclared: Vec<String>,
}

impl RustMutationGroup {
    fn validate(&self, name: &str, config: &ContractsConfig) -> Result<(), SchemaError> {
        let valid_id = |id: &String| {
            id.strip_prefix("rustc:")
                .is_some_and(crate::is_valid_sha256_hex)
        };
        let mut source = BTreeSet::new();
        let mut progress = BTreeSet::new();
        if config.project.language != ProjectLanguage::Rust
            || !valid_cargo_name(name)
            || !valid_cargo_name(&self.package)
            || config
                .profiles
                .get(&self.profile)
                .is_none_or(|p| p.cfgs.contains(&self.cfg))
            || !self.cfg.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            || !self.cfg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            || !self.functional.iter().chain(&self.undeclared)
                .all(|id| valid_id(id) && source.insert(id))
            || !self.progress.iter().all(|id| valid_id(id) && progress.insert(id))
            || (source.is_empty() && progress.is_empty())
        {
            return Err(SchemaError::ConfigValidation(format!(
                "rust_mutations.{name} requires a Rust package, profile, new cfg identifier and distinct rustc target IDs for the expected violations"
            )));
        }
        Ok(())
    }
}

/// Minimum per-profile declaration and progress counts for all-target replay.
#[derive(Debug, Clone, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RustChecks {
    #[serde(default)]
    pub expectations: BTreeMap<String, RustPredicateTable>,
    #[serde(default)]
    pub feature_shards: BTreeMap<String, usize>,
    #[serde(default)]
    pub deny_cleanup_only: bool,
    #[serde(default)]
    pub deny_unwind: bool,
    #[serde(default)]
    pub min_annotations: usize,
    #[serde(default)]
    pub min_postconditions: usize,
    #[serde(default)]
    pub min_protocol_claims: usize,
    #[serde(default)]
    pub min_proved_protocols: usize,
    #[serde(default)]
    pub min_proved_progress: usize,
}

/// Required shape of the exhaustive truth table in every Cargo profile.
/// The verifier derives all input and result values from the current build.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RustPredicateTable {
    pub rows: usize,
    pub integer_rank_parameters: Vec<String>,
    pub zero_anchored: bool,
}

/// One library package in the artifact matrix. All configured profiles apply.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RustArtifactConfig {
    #[serde(default)]
    pub min_object_proofs: BTreeMap<String, usize>,
    /// Workspace package/bin pairs to link against each fresh library.
    #[serde(default)]
    pub linked_bins: Vec<String>,
}

fn valid_cargo_name(s: &str) -> bool {
    !s.is_empty()
        && !s.starts_with('-')
        && s.chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-'))
}

/// A Cargo selection whose dependency receipts are required during source replay.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RustDependencyGroup {
    pub package: String,
    pub profile: String,
    pub dependencies: Vec<String>,
    /// Compile and verify these selected dependencies without treating
    /// their proofs as imports into the parent rustc invocation.
    #[serde(default)]
    pub compiled_only: Vec<String>,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default)]
    pub no_default_features: bool,
}

impl RustDependencyGroup {
    fn validate(&self, name: &str, config: &ContractsConfig) -> Result<(), SchemaError> {
        let invalid = |reason: &str| {
            SchemaError::ConfigValidation(format!("rust_dependencies.{name}: {reason}"))
        };
        if config.project.language != ProjectLanguage::Rust || !valid_cargo_name(name) {
            return Err(invalid(
                "expected a named dependency group in a Rust project",
            ));
        }
        if !config.profiles.contains_key(&self.profile) || !valid_cargo_name(&self.package) {
            return Err(invalid(
                "expected a configured profile and Cargo parent package",
            ));
        }
        let mut crates = BTreeSet::new();
        if self.dependencies.is_empty()
            || self
                .dependencies
                .iter()
                .any(|dep| !valid_cargo_name(dep) || !crates.insert(dep.replace('-', "_")))
        {
            return Err(invalid(
                "expected distinct, nonempty Cargo dependency names",
            ));
        }
        let mut separate = BTreeSet::new();
        if self.compiled_only.iter().any(|dep| {
            !self.dependencies.contains(dep) || !separate.insert(dep)
        }) {
            return Err(invalid(
                "compiled_only must be a distinct subset of dependencies",
            ));
        }
        let mut features = BTreeSet::new();
        if self.features.iter().any(|f| {
            f.is_empty()
                || f.starts_with('-')
                || f.contains([',', '/'])
                || f.chars().any(|c| c.is_whitespace() || c.is_control())
                || !features.insert(f)
        }) {
            return Err(invalid("expected distinct package-local Cargo features"));
        }
        Ok(())
    }
}

/// Optional `[lints]` configuration for generic source-linked checks (WS-6).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LintsConfig {
    /// Fail closed when a local `impl std::error::Error for T` leaves `Error::source()`
    /// returning `None` while `T` contains field(s) implementing `std::error::Error`.
    #[serde(default)]
    pub check_error_sources: bool,
    /// Fail closed on anti-masking warnings (e.g. discarding `None` from `.get()` in a
    /// `Result`-returning loop or using `saturating_sub` in index/slice arithmetic).
    #[serde(default)]
    pub deny_anti_masking: bool,
}

/// Declarative `[proc_macros]` configuration for generic adversarial macro-expansion
/// probing and expanded-MIR verification (WS-4).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProcMacrosConfig {
    /// Workspace proc-macro or derive-exporting crates under test.
    #[serde(default)]
    pub crates: Vec<String>,
    /// Map from Cargo dependency name to relative workspace crate path needed to compile
    /// macro-expanded probe modules (e.g. `my_crate = "my-crate"`).
    #[serde(default)]
    pub dependencies: BTreeMap<String, String>,
    /// Generic value field types used in synthesized struct probes (default: `["i32", "String"]`).
    #[serde(default)]
    pub sample_value_types: Vec<String>,
    /// Generic borrowed field types using lifetime `'a` (default: `["&'a str", "std::borrow::Cow<'a, str>", "std::borrow::Cow<'a, [u8]>"]`).
    #[serde(default)]
    pub sample_borrowed_types: Vec<String>,
    /// Per-derive probe specifications keyed by a short probe identifier.
    #[serde(default)]
    pub derives: BTreeMap<String, DeriveProbeConfig>,
}

/// Per-derive adversarial expansion probe configuration (WS-4).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeriveProbeConfig {
    /// Fully qualified derive macro path (e.g. `my_crate::MyDerive`).
    pub derive_path: String,
    /// Optional fully qualified trait path implemented by the derive.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trait_path: Option<String>,
    /// Optional container-level attributes to test in pairwise combinations.
    #[serde(default)]
    pub container_attrs: Vec<String>,
    /// Optional field-level attributes to test in pairwise combinations.
    #[serde(default)]
    pub field_attrs: Vec<String>,
    /// Optional field-level skip attribute (e.g. `#[my_attr(skip)]`) for all-skipped struct probes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub skip_attr: Option<String>,
    /// Enable borrowed-lifetime & `Cow<'a, str>` / `Cow<'a, [u8]>` probes (default: `true`).
    #[serde(default = "default_true")]
    pub enable_borrowed_probes: bool,
    /// Enable `Self`-in-field-type & generic-parameter collision probes (default: `true`).
    #[serde(default = "default_true")]
    pub enable_self_probes: bool,
    /// Enable pairwise `container_attrs x field_attrs` matrix probes (default: `true`).
    #[serde(default = "default_true")]
    pub enable_attr_matrix: bool,
}

/// Three-tier liveness & progress configuration (`#504` C-3).
///
/// Project-wide defaults apply **strictly** to suspending `async fn`s and may ONLY
/// list Tier 1 executor progress premises (`runnable_eventually_polled`,
/// `wake_eventually_delivered`). Tier 2 timer/peer/external premises must always be
/// declared explicitly per function or trait. `discharged_by_safety` is forbidden
/// from being set to `true`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgressConfig {
    #[serde(default)]
    pub discharged_by_safety: bool,
    #[serde(default)]
    pub defaults: Option<ProgressDefaultsConfig>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgressDefaultsConfig {
    #[serde(default)]
    pub async_premises: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_id: Option<String>,
}

pub const TIER1_ASYNC_DEFAULT_PREMISES: &[&str] = &[
    "runnable_eventually_polled",
    "wake_eventually_delivered",
];

pub const ALL_PROGRESS_PREMISES: &[&str] = &[
    "runnable_eventually_polled",
    "wake_eventually_delivered",
    "timer_eventually_fires",
    "peer_eventually_responds_or_closes",
    "peer_eventually_signals_or_drops",
    "external_call_eventually_completes",
];

/// Strategy for covering the repository's compile-time feature space (`#185`, `#339`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FeatureStrategy {
    /// Exhaustively verify every combination of active (non-dead) features (`2^|A|`).
    Exhaustive,
    /// Derive the static Feature Interference Matrix (FIM), decompose into connected
    /// components, and exhaustively verify each component's truth table + baseline + all-active.
    InterferenceComponents,
    /// Exhaustively verify each crate's active `cfg` features modularly + all-active integration.
    PerCrateExhaustive,
    /// Verify only a user-pinned concrete feature selection (`selected` / `[usage]`).
    UserPinned,
    /// Strength-`t` combinatorial covering array (explicitly marks higher-order tuples unexamined).
    TWise,
    /// Verify only explicit `[profiles.<id>.features]` entries (leaves unbuilt axes unexamined).
    Explicit,
}

impl std::fmt::Display for FeatureStrategy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Exhaustive => f.write_str("exhaustive"),
            Self::InterferenceComponents => f.write_str("interference-components"),
            Self::PerCrateExhaustive => f.write_str("per-crate-exhaustive"),
            Self::UserPinned => f.write_str("user-pinned"),
            Self::TWise => f.write_str("t-wise"),
            Self::Explicit => f.write_str("explicit"),
        }
    }
}

/// Artifact equivalence criterion across orthogonal / dead-cfg feature builds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FeatureEquivalenceMode {
    /// Compare extracted MIR/definition structure + normalized (SVH-stripped) ELF/rlib digests.
    MirAndNormalizedElf,
    /// Require strict raw SHA-256 equality of `.rlib` / crate hashes (splits on dead-cfg SVH).
    StrictByteHash,
}

impl std::fmt::Display for FeatureEquivalenceMode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MirAndNormalizedElf => f.write_str("mir-and-normalized-elf"),
            Self::StrictByteHash => f.write_str("strict-byte-hash"),
        }
    }
}

const fn default_feature_strategy() -> FeatureStrategy {
    FeatureStrategy::InterferenceComponents
}

const fn default_max_component_size() -> usize {
    6
}

const fn default_max_builds_per_profile() -> usize {
    64
}

const fn default_equivalence_mode() -> FeatureEquivalenceMode {
    FeatureEquivalenceMode::MirAndNormalizedElf
}

/// `[features]` section in `contracts.toml` governing compile-time feature coverage (`#185`, `#339`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeaturesConfig {
    /// Workspace packages in scope for feature-space analysis. Empty = infer from `source_roots`.
    #[serde(default)]
    pub packages: Vec<String>,
    /// Explicitly excluded unstable/experimental feature axes (e.g. `"my_crate/unstable-testing"`).
    #[serde(default)]
    pub exclude: Vec<String>,
    /// Coverage strategy over the active feature space.
    #[serde(default = "default_feature_strategy")]
    pub strategy: FeatureStrategy,
    /// Covering-array strength `t` when `strategy = "t-wise"` (`t >= 2`).
    #[serde(default)]
    pub t_wise_strength: Option<usize>,
    /// Pinned feature list when `strategy = "user-pinned"`.
    #[serde(default)]
    pub selected: Vec<String>,
    /// Whether `--no-default-features` is active for `strategy = "user-pinned"`.
    #[serde(default)]
    pub no_default_features: bool,
    /// Declared mutually exclusive feature sets (verified as expected compile rejections).
    #[serde(default)]
    pub mutually_exclusive: Vec<Vec<String>>,
    /// Fail-closed cap on the maximum coupled interference component size (1..=16).
    #[serde(default = "default_max_component_size")]
    pub max_component_size: usize,
    /// Fail-closed cap on maximum builds per profile generated by the planner (>= 1).
    #[serde(default = "default_max_builds_per_profile")]
    pub max_builds_per_profile: usize,
    /// Equivalence criterion across orthogonal and dead-cfg builds.
    #[serde(default = "default_equivalence_mode")]
    pub equivalence_mode: FeatureEquivalenceMode,
    /// Cargo target kinds included in workspace verification (`lib`, `proc-macro`, `bin`, `example`, `bench`).
    /// Empty defaults to `["lib"]` (plus `proc-macro` when `--include-proc-macros` is passed).
    #[serde(default)]
    pub target_kinds: Vec<String>,
}

/// `[usage]` section in `contracts.toml` for consumer/user-specific verification shrinking.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UsageConfig {
    /// Human-readable label for this consumer profile (e.g. `"payments-service-rustls"`).
    #[serde(default)]
    pub consumer_name: Option<String>,
    /// Concrete features enabled by this consumer.
    #[serde(default)]
    pub features: Vec<String>,
    /// Whether `--no-default-features` is used by this consumer.
    #[serde(default)]
    pub no_default_features: bool,
    /// When true, pin feature space to `(no_default_features, features)` (1 config/profile).
    /// When false, keep features open and prune only axes unreachable from `entrypoints`.
    #[serde(default = "default_true")]
    pub pin_features: bool,
    /// Optional relative path to a consumer `Cargo.toml` whose dependency features define the slice.
    #[serde(default)]
    pub consumer_manifest: Option<String>,
    /// Public API entrypoints (qualified symbol paths or prefixes) invoked by this consumer.
    #[serde(default)]
    pub entrypoints: Vec<String>,
    /// Optional subset of workspace crates directly used by this consumer.
    #[serde(default)]
    pub crates: Vec<String>,
}

/// `[project]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectConfig {
    pub name: String,
    pub language: ProjectLanguage,
    #[serde(default)]
    pub upstream_readonly: Option<String>,
    pub source_roots: Vec<String>,
    #[serde(default)]
    pub exclude_prefixes: Vec<String>,
}

/// `[toolchain]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolchainConfig {
    pub image: String,
    pub lock_file: String,
    pub antt_kernel: String,
    pub allow_axioms: bool,
    pub allow_holes: bool,
}

/// `[boundaries]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundariesConfig {
    pub registry: String,
    #[serde(default = "default_true")]
    pub require_canonical: bool,
}

const fn default_true() -> bool {
    true
}

/// Validate that a container image reference is non-empty, has no leading `-`
/// (preventing CLI option injection such as `--privileged`), and contains no
/// whitespace, NUL, or control characters.
pub fn is_safe_container_image(image: &str) -> bool {
    !image.is_empty()
        && !image.starts_with('-')
        && !image
            .chars()
            .any(|c| c.is_whitespace() || c.is_control() || c == '\0')
}

/// `[profiles.<id>]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileConfig {
    #[serde(default)]
    pub std: Option<String>,
    #[serde(default)]
    pub mode: Option<String>,
    #[serde(default)]
    pub compile_commands: Option<String>,
    #[serde(default)]
    pub target_triple: Option<String>,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default)]
    pub cargo_profile: Option<String>,
    /// Optional custom `--cfg` flags forwarded to `rustc` during extraction and feature planning (#530 G-4).
    #[serde(default)]
    pub cfgs: Vec<String>,
    /// Optional raw `rustc` flags forwarded via `CARGO_ENCODED_RUSTFLAGS` (#530 G-4).
    #[serde(default)]
    pub rustflags: Vec<String>,
}

/// `[budgets]` section.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetsConfig {
    #[serde(default)]
    pub max_cold_elapsed_ms: Option<u64>,
    #[serde(default)]
    pub max_warm_elapsed_ms: Option<u64>,
    #[serde(default)]
    pub min_warm_cache_hit_rate: Option<f64>,
    #[serde(default)]
    pub max_incremental_reverified_ratio: Option<f64>,
    #[serde(default)]
    pub max_peak_memory_kib: Option<u64>,
}

/// `[exec]` section.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecConfig {
    #[serde(default)]
    pub pilots: BTreeMap<String, ExecPilotConfig>,
}

/// `[exec.pilots.<name>]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecPilotConfig {
    pub header: String,
    pub sidecar: String,
    pub harness: String,
    pub models_dir: String,
    pub profiles: Vec<String>,
}

impl ContractsConfig {
    /// Fail-closed validation of every semantic invariant in `contracts.toml`.
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.schema_version != CONFIG_SCHEMA_VERSION {
            return Err(SchemaError::ConfigValidation(format!(
                "unsupported schema_version {} (expected {})",
                self.schema_version, CONFIG_SCHEMA_VERSION
            )));
        }

        // [project]
        if self.project.name.trim().is_empty() {
            return Err(SchemaError::ConfigValidation(
                "project.name must be non-empty".to_string(),
            ));
        }
        if let Some(ref upstream) = self.project.upstream_readonly {
            if upstream.trim().is_empty() {
                return Err(SchemaError::ConfigValidation(
                    "project.upstream_readonly must be non-empty when set".to_string(),
                ));
            }
        }
        if self.project.source_roots.is_empty() {
            return Err(SchemaError::ConfigValidation(
                "project.source_roots must contain at least one relative path".to_string(),
            ));
        }
        for root in &self.project.source_roots {
            if !is_normalized_relpath(root) {
                return Err(SchemaError::ConfigValidation(format!(
                    "project.source_roots entry `{root}` must be a normalized relative POSIX path"
                )));
            }
        }
        for excl in &self.project.exclude_prefixes {
            if !is_normalized_relpath(excl) {
                return Err(SchemaError::ConfigValidation(format!(
                    "project.exclude_prefixes entry `{excl}` must be a normalized relative POSIX path"
                )));
            }
        }

        // [toolchain] — strict verification integrity invariants
        if !is_safe_container_image(&self.toolchain.image) {
            return Err(SchemaError::ConfigValidation(format!(
                "toolchain.image {:?} must be non-empty, must not start with `-`, and must not contain whitespace or control characters",
                self.toolchain.image
            )));
        }
        if !is_normalized_relpath(&self.toolchain.lock_file) {
            return Err(SchemaError::ConfigValidation(format!(
                "toolchain.lock_file `{}` must be a normalized relative POSIX path",
                self.toolchain.lock_file
            )));
        }
        if self.toolchain.antt_kernel != "both" {
            return Err(SchemaError::ConfigValidation(format!(
                "toolchain.antt_kernel must strictly be \"both\" (got {:?})",
                self.toolchain.antt_kernel
            )));
        }
        if self.toolchain.allow_axioms {
            return Err(SchemaError::ConfigValidation(
                "toolchain.allow_axioms must strictly be false; axioms are forbidden".to_string(),
            ));
        }
        if self.toolchain.allow_holes {
            return Err(SchemaError::ConfigValidation(
                "toolchain.allow_holes must strictly be false; proof holes are forbidden"
                    .to_string(),
            ));
        }

        // [boundaries]
        if !is_normalized_relpath(&self.boundaries.registry) {
            return Err(SchemaError::ConfigValidation(format!(
                "boundaries.registry `{}` must be a normalized relative POSIX path",
                self.boundaries.registry
            )));
        }

        // [profiles]
        if self.profiles.is_empty() {
            return Err(SchemaError::ConfigValidation(
                "profiles must declare at least one profile".to_string(),
            ));
        }
        for (id, profile) in &self.profiles {
            if id.trim().is_empty() {
                return Err(SchemaError::ConfigValidation(
                    "profile id must be non-empty".to_string(),
                ));
            }
            if let Some(ref cc) = profile.compile_commands {
                if !is_normalized_relpath(cc) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "profiles.{id}.compile_commands `{cc}` must be a normalized relative POSIX path"
                    )));
                }
            }
            if profile.features.iter().any(|f| f.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(format!(
                    "profiles.{id}.features must not contain empty feature names"
                )));
            }
            for c in &profile.cfgs {
                if c.trim().is_empty()
                    || c.chars().any(|ch| ch.is_whitespace() || ch.is_control() || ch == '\0')
                {
                    return Err(SchemaError::ConfigValidation(format!(
                        "profiles.{id}.cfgs entry `{c}` must be non-empty without whitespace or control characters"
                    )));
                }
            }
            for rf in &profile.rustflags {
                if rf.trim().is_empty() || rf.chars().any(|ch| ch.is_control() || ch == '\0') {
                    return Err(SchemaError::ConfigValidation(format!(
                        "profiles.{id}.rustflags entry `{rf}` must be non-empty without control characters"
                    )));
                }
            }
        }

        if let Some(policy) = &self.rust_checks {
            if self.project.language != ProjectLanguage::Rust {
                return Err(SchemaError::ConfigValidation(
                    "rust_checks requires a Rust project".into(),
                ));
            }
            if !policy.feature_shards.is_empty()
                && (!policy.feature_shards.keys().eq(self.profiles.keys())
                    || policy.feature_shards.values().any(|n| *n == 0))
            {
                return Err(SchemaError::ConfigValidation(
                    "rust_checks.feature_shards needs a positive count for each declared profile"
                        .into(),
                ));
            }
            for (id, table) in &policy.expectations {
                let mut seen = BTreeSet::new();
                if id.trim().is_empty()
                    || table.rows == 0
                    || table.integer_rank_parameters.len() > 4
                    || table
                        .integer_rank_parameters
                        .iter()
                        .any(|name| name.trim().is_empty() || !seen.insert(name))
                {
                    return Err(SchemaError::ConfigValidation(format!(
                        "rust_checks.expectations.{id} requires an ID, positive rows and at most four distinct integer parameter names"
                    )));
                }
            }
        }
        for (package, artifact) in &self.rust_artifacts {
            if self.project.language != ProjectLanguage::Rust
                || !valid_cargo_name(package)
                || artifact.linked_bins.iter().any(|b| {
                    !b.split_once('/')
                        .is_some_and(|(pkg, bin)| valid_cargo_name(pkg) && valid_cargo_name(bin))
                })
                || artifact.linked_bins.iter().collect::<BTreeSet<_>>().len()
                    != artifact.linked_bins.len()
                || artifact
                    .min_object_proofs
                    .keys()
                    .any(|p| !self.profiles.contains_key(p))
            {
                return Err(SchemaError::ConfigValidation(format!(
                    "rust_artifacts.{package}: expected a Rust package, declared profiles and distinct package/bin pairs"
                )));
            }
        }
        for (name, group) in &self.rust_mutations {
            group.validate(name, self)?;
        }
        let mut selections = BTreeSet::new();
        for (name, group) in &self.rust_dependencies {
            group.validate(name, self)?;
            if !selections.insert((
                &group.profile,
                &group.package,
                group.no_default_features,
                group.features.iter().collect::<BTreeSet<_>>(),
                group.dependencies.iter().collect::<BTreeSet<_>>(),
            )) {
                return Err(SchemaError::ConfigValidation(format!(
                    "rust_dependencies.{name}: duplicate dependency selection"
                )));
            }
        }

        // [features]
        if let Some(ref f) = self.features {
            if f.packages.iter().any(|p| p.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(
                    "features.packages must not contain empty package names".to_string(),
                ));
            }
            if f.exclude.iter().any(|e| e.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(
                    "features.exclude must not contain empty feature names".to_string(),
                ));
            }
            if f.selected.iter().any(|s| s.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(
                    "features.selected must not contain empty feature names".to_string(),
                ));
            }
            if f.max_component_size == 0 || f.max_component_size > 16 {
                return Err(SchemaError::ConfigValidation(format!(
                    "features.max_component_size must be within 1..=16 (got {})",
                    f.max_component_size
                )));
            }
            if f.max_builds_per_profile == 0 {
                return Err(SchemaError::ConfigValidation(
                    "features.max_builds_per_profile must be >= 1".to_string(),
                ));
            }
            match f.strategy {
                FeatureStrategy::TWise => {
                    let t = f.t_wise_strength.unwrap_or(2);
                    if !(2..=6).contains(&t) {
                        return Err(SchemaError::ConfigValidation(format!(
                            "features.t_wise_strength must be within 2..=6 (got {t})"
                        )));
                    }
                }
                _ => {
                    if f.t_wise_strength.is_some() {
                        return Err(SchemaError::ConfigValidation(
                            "features.t_wise_strength is only valid when features.strategy = \"t-wise\""
                                .to_string(),
                        ));
                    }
                }
            }
            for group in &f.mutually_exclusive {
                if group.len() < 2 || group.iter().any(|g| g.trim().is_empty()) {
                    return Err(SchemaError::ConfigValidation(
                        "each features.mutually_exclusive group must contain at least 2 non-empty feature names"
                            .to_string(),
                    ));
                }
            }
            const VALID_TARGET_KINDS: &[&str] = &["lib", "proc-macro", "bin", "example", "bench"];
            for tk in &f.target_kinds {
                if !VALID_TARGET_KINDS.contains(&tk.as_str()) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "features.target_kinds entry `{tk}` is invalid (allowed: {})",
                        VALID_TARGET_KINDS.join(", ")
                    )));
                }
            }
        }

        // [usage]
        if let Some(ref u) = self.usage {
            if let Some(ref name) = u.consumer_name {
                if name.trim().is_empty() {
                    return Err(SchemaError::ConfigValidation(
                        "usage.consumer_name must be non-empty when set".to_string(),
                    ));
                }
            }
            if let Some(ref manifest) = u.consumer_manifest {
                if !is_normalized_relpath(manifest) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "usage.consumer_manifest `{manifest}` must be a normalized relative POSIX path"
                    )));
                }
            }
            if u.features.iter().any(|s| s.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(
                    "usage.features must not contain empty feature names".to_string(),
                ));
            }
            if u.entrypoints.iter().any(|s| s.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(
                    "usage.entrypoints must not contain empty symbols".to_string(),
                ));
            }
            if u.crates.iter().any(|s| s.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(
                    "usage.crates must not contain empty crate names".to_string(),
                ));
            }
        }

        // [progress] (#504 C-3)
        if let Some(ref prog) = self.progress {
            if prog.discharged_by_safety {
                return Err(SchemaError::ConfigValidation(
                    "progress.discharged_by_safety MUST remain false; safety never discharges progress"
                        .to_string(),
                ));
            }
            if let Some(ref defs) = prog.defaults {
                for p in &defs.async_premises {
                    if !TIER1_ASYNC_DEFAULT_PREMISES.contains(&p.as_str()) {
                        return Err(SchemaError::ConfigValidation(format!(
                            "progress.defaults.async_premises entry `{p}` is not a Tier 1 async executor premise (allowed: {}); Tier 2 timer/peer/external premises must be declared explicitly per function or trait",
                            TIER1_ASYNC_DEFAULT_PREMISES.join(", ")
                        )));
                    }
                }
                if let Some(ref bid) = defs.boundary_id {
                    if bid.trim().is_empty() {
                        return Err(SchemaError::ConfigValidation(
                            "progress.defaults.boundary_id must be non-empty when set".to_string(),
                        ));
                    }
                }
            }
        }

        // [proc_macros] (WS-4)
        if let Some(ref pm) = self.proc_macros {
            if pm.crates.iter().any(|c| c.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(
                    "proc_macros.crates must not contain empty crate names".to_string(),
                ));
            }
            for (dep_name, rel_path) in &pm.dependencies {
                if dep_name.trim().is_empty() {
                    return Err(SchemaError::ConfigValidation(
                        "proc_macros.dependencies keys must be non-empty".to_string(),
                    ));
                }
                if !is_normalized_relpath(rel_path) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "proc_macros.dependencies.`{dep_name}` path `{rel_path}` must be a normalized relative POSIX path"
                    )));
                }
            }
            for (name, spec) in &pm.derives {
                if name.trim().is_empty() || spec.derive_path.trim().is_empty() {
                    return Err(SchemaError::ConfigValidation(format!(
                        "proc_macros.derives.`{name}` requires a non-empty derive_path"
                    )));
                }
            }
        }

        // [budgets]
        if let Some(ref b) = self.budgets {
            if let Some(ms) = b.max_cold_elapsed_ms {
                if ms == 0 {
                    return Err(SchemaError::ConfigValidation(
                        "budgets.max_cold_elapsed_ms must be >= 1".to_string(),
                    ));
                }
            }
            if let Some(ms) = b.max_warm_elapsed_ms {
                if ms == 0 {
                    return Err(SchemaError::ConfigValidation(
                        "budgets.max_warm_elapsed_ms must be >= 1".to_string(),
                    ));
                }
            }
            if let Some(rate) = b.min_warm_cache_hit_rate {
                if !rate.is_finite() || !(0.0..=1.0).contains(&rate) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "budgets.min_warm_cache_hit_rate must be finite and within [0.0, 1.0] (got {rate})"
                    )));
                }
            }
            if let Some(ratio) = b.max_incremental_reverified_ratio {
                if !ratio.is_finite() || !(0.0..=1.0).contains(&ratio) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "budgets.max_incremental_reverified_ratio must be finite and within [0.0, 1.0] (got {ratio})"
                    )));
                }
            }
            if let Some(kib) = b.max_peak_memory_kib {
                if kib == 0 {
                    return Err(SchemaError::ConfigValidation(
                        "budgets.max_peak_memory_kib must be >= 1".to_string(),
                    ));
                }
            }
        }

        // [exec.pilots]
        if let Some(ref exec) = self.exec {
            for (pilot_name, pilot) in &exec.pilots {
                if pilot_name.trim().is_empty() {
                    return Err(SchemaError::ConfigValidation(
                        "exec.pilots name must be non-empty".to_string(),
                    ));
                }
                for (field, val) in [
                    ("header", &pilot.header),
                    ("sidecar", &pilot.sidecar),
                    ("harness", &pilot.harness),
                    ("models_dir", &pilot.models_dir),
                ] {
                    if !is_normalized_relpath(val) {
                        return Err(SchemaError::ConfigValidation(format!(
                            "exec.pilots.{pilot_name}.{field} `{val}` must be a normalized relative POSIX path"
                        )));
                    }
                }
                if pilot.profiles.is_empty() {
                    return Err(SchemaError::ConfigValidation(format!(
                        "exec.pilots.{pilot_name}.profiles must be non-empty"
                    )));
                }
                for prof in &pilot.profiles {
                    if !self.profiles.contains_key(prof) {
                        return Err(SchemaError::ConfigValidation(format!(
                            "exec.pilots.{pilot_name} references undeclared profile `{prof}`"
                        )));
                    }
                }
            }
        }

        Ok(())
    }
}

/// Parse and validate a `contracts.toml` string fail-closed.
pub fn parse_config_str(input: &str) -> Result<ContractsConfig, SchemaError> {
    let config: ContractsConfig = toml::from_str(input)?;
    config.validate()?;
    Ok(config)
}

/// Load and validate `contracts.toml` from `path`, refusing symlinks at `path`
/// or any ancestor directory.
pub fn load_config(path: &Path) -> Result<ContractsConfig, SchemaError> {
    let text = read_regular_to_string(path)?;
    parse_config_str(&text)
}

/// Walk upward from `start_dir` to discover `contracts.toml`, failing closed
/// if any visited directory or candidate `contracts.toml` is a symlink.
pub fn discover_config(start_dir: &Path) -> Result<PathBuf, SchemaError> {
    reject_symlink_ancestors(start_dir, None)?;

    let abs_start = if start_dir.is_absolute() {
        clean_curdir_components(start_dir)
    } else {
        let cwd = std::env::current_dir().map_err(|source| SchemaError::Io {
            path: start_dir.to_path_buf(),
            source,
        })?;
        clean_curdir_components(&cwd.join(start_dir))
    };

    reject_symlink_ancestors(&abs_start, None)?;
    let start_meta = fs::symlink_metadata(&abs_start).map_err(|source| SchemaError::Io {
        path: abs_start.clone(),
        source,
    })?;
    if !start_meta.file_type().is_dir() {
        return Err(SchemaError::ConfigValidation(format!(
            "config discovery start path `{}` is not a directory",
            abs_start.display()
        )));
    }

    let mut cur = abs_start;
    loop {
        let dir_meta = fs::symlink_metadata(&cur).map_err(|source| SchemaError::Io {
            path: cur.clone(),
            source,
        })?;
        if dir_meta.file_type().is_symlink() {
            return Err(SchemaError::SymlinkRejected { path: cur });
        }

        let candidate = cur.join(CONFIG_FILENAME);
        if let Ok(meta) = fs::symlink_metadata(&candidate) {
            if meta.file_type().is_symlink() {
                return Err(SchemaError::SymlinkRejected { path: candidate });
            }
            if meta.file_type().is_file() {
                reject_symlink_ancestors(&candidate, None)?;
                return Ok(candidate);
            }
            return Err(SchemaError::NotRegularFile { path: candidate });
        }

        match cur.parent() {
            Some(parent) if parent != cur => {
                cur = parent.to_path_buf();
            }
            _ => {
                return Err(SchemaError::ConfigNotFound {
                    start_dir: start_dir.to_path_buf(),
                });
            }
        }
    }
}

fn clean_curdir_components(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

#[cfg(test)]
mod lints_config_tests {
    use super::*;

    #[test]
    fn parses_lints_section_in_contracts_toml() {
        let toml = r#"
schema_version = 1
[project]
name = "demo"
language = "rust"
source_roots = ["src"]
[toolchain]
image = "ghcr.io/example/contracts:v1"
lock_file = "contracts/toolchain.lock"
antt_kernel = "both"
allow_axioms = false
allow_holes = false
[boundaries]
registry = "contracts/boundaries.toml"
[profiles.rust-dev]
cargo_profile = "dev"
[lints]
check_error_sources = true
deny_anti_masking = true
"#;
        let cfg = parse_config_str(toml).expect("valid config with [lints]");
        let lints = cfg.lints.expect("lints section present");
        assert!(lints.check_error_sources);
        assert!(lints.deny_anti_masking);
    }
}

#[cfg(test)]
mod dependency_tests {
    use super::*;

    const PROJECT: &str = r#"
schema_version = 1
[project]
name = "demo"
language = "rust"
source_roots = ["src"]
[toolchain]
image = "ghcr.io/example/contracts:v1"
lock_file = "contracts/toolchain.lock"
antt_kernel = "both"
allow_axioms = false
allow_holes = false
[boundaries]
registry = "contracts/boundaries.toml"
[profiles.debug]
cargo_profile = "dev"
"#;
    const GROUP: &str = r#"
[rust_dependencies.io]
profile = "debug"
package = "client"
dependencies = ["data-stream", "transport"]
features = ["fast", "async"]
no_default_features = true
"#;

    #[test]
    fn compiled_only_selects_a_distinct_subset_of_declared_dependencies() {
        let parse = |names: &str| parse_config_str(&format!(
            "{PROJECT}{GROUP}compiled_only = [{names}]"
        ));
        assert!(parse(r#""data-stream""#).is_ok());
        assert!(parse(r#""absent""#).is_err());
        assert!(parse(r#""transport", "transport""#).is_err());
    }

    #[test]
    fn shard_counts_cover_every_profile() {
        let source = format!("{PROJECT}\n[rust_checks]\nfeature_shards.debug = 2");
        assert!(parse_config_str(&source).is_ok());
        assert!(parse_config_str(&source.replace("= 2", "= 0")).is_err());
        assert!(
            parse_config_str(&(source + "\n[profiles.release]\ncargo_profile = \"release\""))
                .is_err()
        );
    }

    #[test]
    fn mutation_groups_require_compiler_identities_and_an_independent_cfg() {
        let id = format!("rustc:{}", "1".repeat(64));
        let group = format!(
            "{PROJECT}\n[rust_mutations.failure]\npackage = \"demo\"\nprofile = \"debug\"\ncfg = \"broken\"\n"
        );
        assert!(parse_config_str(&group).is_err());
        let cfg = format!("{group}functional = [\"{id}\"]");
        assert!(parse_config_str(&cfg).is_ok());
        assert!(parse_config_str(&cfg.replace(&id, "demo::run")).is_err());
        assert!(parse_config_str(&cfg.replace("broken", "--cfg")).is_err());
        assert!(parse_config_str(&format!("{cfg}\nundeclared = [\"{id}\"]")).is_err());
        assert!(parse_config_str(&format!("{cfg}\nprogress = [\"{id}\"]")).is_ok());
        assert!(parse_config_str(&cfg.replace(
            "[profiles.debug]", "[profiles.debug]\ncfgs = [\"broken\"]"
        )).is_err());
    }

    #[test]
    fn predicate_tables_require_a_positive_count_and_distinct_rank_parameters() {
        let source = format!(
            "{PROJECT}\n[rust_checks.expectations.before]\nrows = 3\ninteger_rank_parameters = [\"a\", \"b\"]\nzero_anchored = false"
        );
        assert!(parse_config_str(&source).is_ok());
        assert!(parse_config_str(&source.replace("rows = 3", "rows = 0")).is_err());
        assert!(parse_config_str(&source.replace("\"a\"", "\"b\"")).is_err());
        assert!(parse_config_str(&source.replace("zero_anchored", "wrong")).is_err());
    }

    #[test]
    fn artifact_thresholds_require_a_configured_profile() {
        let source = format!("{PROJECT}\n[rust_artifacts.client]\nmin_object_proofs.debug = 1");
        assert!(parse_config_str(&source).is_ok());
        assert!(parse_config_str(&source.replace("proofs.debug", "proofs.test")).is_err());
        assert!(parse_config_str(&source.replace("client", "--all")).is_err());
        assert!(parse_config_str(&source.replace("rust\"", "cpp\"")).is_err());
    }

    #[test]
    fn dependency_groups_require_distinct_cargo_requests() {
        let source = format!("{PROJECT}{GROUP}");
        let config = parse_config_str(&source).unwrap();
        let group = &config.rust_dependencies["io"];
        assert!(group.no_default_features);
        assert_eq!(group.features, ["fast", "async"]);
        for bad in [
            source.replace("language = \"rust\"", "language = \"cpp\""),
            source.replace("\"debug\"", "\"unknown\""),
            source.replace("data-stream", "--flag"),
            source.replace("transport", "data_stream"),
            source.replace("[\"data-stream\", \"transport\"]", "[]"),
            source.replace("fast", "other/flag"),
            source.replace("async", "fast"),
            source.replace("features =", "feature ="),
            source.clone()
                + &GROUP
                    .replace(".io]", ".duplicate]")
                    .replace("\"fast\", \"async\"", "\"async\", \"fast\""),
        ] {
            assert!(parse_config_str(&bad).is_err(), "{bad}");
        }
    }
}
