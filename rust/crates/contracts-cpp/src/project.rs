//! Repository-agnostic C++ project manifest (`contracts/cpp-project.toml`).
//!
//! All target-repository-specific proof models, harnesses, fixtures, profile
//! flags, header probe policies, subsystem mappings, core semantic areas,
//! executable pilots, Tier 2 protocols, and reviewed header checks are loaded
//! dynamically from the target repository's `contracts/` directory rather than
//! hardcoded inside `contracts-cpp`.

use contracts_frontend_cpp::compile_commands::ProfileSpec;
use contracts_schema::{
    read_regular_to_string, reject_symlink_ancestors, strict_contained_path, ContractsConfig,
    VerifiedDependencySpec,
};
use contracts_sidecar::subsystem_for_relpath;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::error::CppError;

/// Default relative path to a target repository's C++ project manifest.
pub const CPP_PROJECT_MANIFEST_RELPATH: &str = "contracts/cpp-project.toml";

/// Default compiler boundary ID when a project manifest does not specify one.
pub const DEFAULT_COMPILER_BOUNDARY_ID: &str = "compiler/unchecked-codegen";

/// Default codegen representation label when a project manifest does not specify one.
pub const DEFAULT_CODEGEN_REPRESENTATION: &str = "clang-cpp-explicit-boundary";

/// Schema version for `contracts/cpp-project.toml`.
pub const CPP_PROJECT_SCHEMA_VERSION: u32 = 1;

fn default_schema_version() -> u32 {
    CPP_PROJECT_SCHEMA_VERSION
}

fn default_antt_dir() -> String {
    "contracts/antt".to_string()
}

fn default_antt_manifest() -> String {
    "contracts/antt/manifest.json".to_string()
}

fn default_harnesses_dir() -> String {
    "contracts/harnesses".to_string()
}

fn default_fixtures_dir() -> String {
    "contracts/fixtures".to_string()
}

fn default_protocols_file() -> String {
    "contracts/protocols.toml".to_string()
}

fn default_compiler_boundary_id() -> String {
    DEFAULT_COMPILER_BOUNDARY_ID.to_string()
}

fn default_codegen_representation() -> String {
    DEFAULT_CODEGEN_REPRESENTATION.to_string()
}

fn default_std_flag_prefix() -> String {
    "-std=c++".to_string()
}

fn default_suite_name() -> String {
    "cpp-core-suite".to_string()
}

/// Top-level `contracts/cpp-project.toml` specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CppProjectConfig {
    #[serde(default = "default_schema_version")]
    pub schema_version: u32,
    #[serde(default)]
    pub assets: AssetsConfig,
    #[serde(default)]
    pub boundaries: BoundariesPolicyConfig,
    #[serde(default)]
    pub coverage: CoveragePolicyConfig,
    #[serde(default)]
    pub profile_flags: ProfileFlagsConfig,
    #[serde(default)]
    pub probes: ProbesConfig,
    #[serde(default)]
    pub subsystems: Vec<SubsystemRule>,
    #[serde(default)]
    pub suite: SuiteConfig,
    #[serde(default)]
    pub core_areas: Vec<CoreAreaSpec>,
    #[serde(default)]
    pub pilots: Vec<PilotSpec>,
    #[serde(default)]
    pub matrix: MatrixConfig,
    #[serde(default)]
    pub reviewed_checks: ReviewedChecksConfig,
    #[serde(default)]
    pub verified_dependencies: Vec<VerifiedDependencySpec>,
    #[serde(default)]
    pub generated_sources: Vec<GeneratedSourceSpec>,
}

impl Default for CppProjectConfig {
    fn default() -> Self {
        Self {
            schema_version: CPP_PROJECT_SCHEMA_VERSION,
            assets: AssetsConfig::default(),
            boundaries: BoundariesPolicyConfig::default(),
            coverage: CoveragePolicyConfig::default(),
            profile_flags: ProfileFlagsConfig::default(),
            probes: ProbesConfig::default(),
            subsystems: Vec::new(),
            suite: SuiteConfig::default(),
            core_areas: Vec::new(),
            pilots: Vec::new(),
            matrix: MatrixConfig::default(),
            reviewed_checks: ReviewedChecksConfig::default(),
            verified_dependencies: Vec::new(),
            generated_sources: Vec::new(),
        }
    }
}

/// Build-generated C++ source/header declaration (`[[generated_sources]]`),
/// resolved against `<cmake-build-dir>/<profile>/<generated_path>` and bound
/// cryptographically to BOTH `generator_input` and `generated_path` SHA-256 digests.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GeneratedSourceSpec {
    /// Code generator identifier (e.g. `"ragel"`, `"protoc"`).
    pub generator: String,
    /// Repository-relative path to the generator input (e.g. `"src/parser.rl"`).
    pub generator_input: String,
    /// Build-dir-relative path under `<cmake-build-dir>/<profile>/`
    /// (e.g. `"gen/include/pkg/parser.hh"` or `"gen/src/proto/messages.pb.cc"`).
    pub generated_path: String,
    /// Repository-relative sidecar contract path under `contracts/`.
    pub sidecar_path: String,
    /// Optional repo-relative `.cc` translation unit that compiles/includes this generated
    /// header, or `None` if the generated file itself is a `.cc` TU (or compiled standalone).
    #[serde(default)]
    pub translation_unit_anchor: Option<String>,
}

/// Pinned file asset entry under `contracts/harnesses/` or `contracts/fixtures/`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedAssetEntry {
    pub name: String,
    pub sha256: String,
}

/// Locations and optional SHA-256 pins for target-repository proof assets.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssetsConfig {
    #[serde(default = "default_antt_dir")]
    pub antt_dir: String,
    #[serde(default = "default_antt_manifest")]
    pub antt_manifest: String,
    #[serde(default = "default_harnesses_dir")]
    pub harnesses_dir: String,
    #[serde(default = "default_fixtures_dir")]
    pub fixtures_dir: String,
    #[serde(default = "default_protocols_file")]
    pub protocols_file: String,
    #[serde(default)]
    pub harnesses: Vec<PinnedAssetEntry>,
    #[serde(default)]
    pub fixtures: Vec<PinnedAssetEntry>,
    #[serde(default)]
    pub fixture_metadata: Vec<PinnedAssetEntry>,
}

impl Default for AssetsConfig {
    fn default() -> Self {
        Self {
            antt_dir: default_antt_dir(),
            antt_manifest: default_antt_manifest(),
            harnesses_dir: default_harnesses_dir(),
            fixtures_dir: default_fixtures_dir(),
            protocols_file: default_protocols_file(),
            harnesses: Vec::new(),
            fixtures: Vec::new(),
            fixture_metadata: Vec::new(),
        }
    }
}

/// Compiler boundary & codegen representation metadata.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundariesPolicyConfig {
    #[serde(default = "default_compiler_boundary_id")]
    pub compiler_boundary_id: String,
    #[serde(default = "default_codegen_representation")]
    pub codegen_representation: String,
    #[serde(default)]
    pub require_canonical_registry: bool,
}

impl Default for BoundariesPolicyConfig {
    fn default() -> Self {
        Self {
            compiler_boundary_id: default_compiler_boundary_id(),
            codegen_representation: default_codegen_representation(),
            require_canonical_registry: false,
        }
    }
}

/// Multi-profile and unlisted-header coverage policy.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoveragePolicyConfig {
    #[serde(default)]
    pub declared_profiles: Vec<String>,
    #[serde(default)]
    pub unlisted_headers: Vec<String>,
    #[serde(default)]
    pub scope_exclude_prefixes: Vec<String>,
}

/// Isolated header probe flag files and C++ standard flag prefix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileFlagsConfig {
    #[serde(default)]
    pub common_file: Option<String>,
    #[serde(default)]
    pub common: Vec<String>,
    #[serde(default)]
    pub mode_files: BTreeMap<String, String>,
    #[serde(default)]
    pub mode_flags: BTreeMap<String, Vec<String>>,
    #[serde(default = "default_std_flag_prefix")]
    pub std_flag_prefix: String,
}

impl Default for ProfileFlagsConfig {
    fn default() -> Self {
        Self {
            common_file: None,
            common: Vec::new(),
            mode_files: BTreeMap::new(),
            mode_flags: BTreeMap::new(),
            std_flag_prefix: default_std_flag_prefix(),
        }
    }
}

/// Generated build directory requirement for profile-configured CMake builds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GeneratedBuildDirSpec {
    pub subdir: String,
    #[serde(default)]
    pub required_files: Vec<String>,
}

/// Conditional source compatibility preamble when probing a specific file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourcePreambleSpec {
    pub file: String,
    pub when_target_suffix: String,
    pub preamble: String,
}

/// Project-specific header/TU probe configuration.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProbesConfig {
    #[serde(default)]
    pub primary_namespace_filter: String,
    #[serde(default)]
    pub extra_namespace_filters: Vec<String>,
    #[serde(default)]
    pub generated_dependent_headers: Vec<String>,
    #[serde(default)]
    pub generated_dependent_sources: Vec<String>,
    #[serde(default)]
    pub header_redirects: BTreeMap<String, String>,
    #[serde(default)]
    pub private_header_owners: BTreeMap<String, String>,
    #[serde(default)]
    pub tracepoint_header_owners: BTreeMap<String, String>,
    #[serde(default)]
    pub generated_build_dirs: Vec<GeneratedBuildDirSpec>,
    #[serde(default)]
    pub source_preambles: Vec<SourcePreambleSpec>,
}

/// Path-prefix to subsystem mapping entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubsystemRule {
    pub prefix: String,
    pub subsystem: String,
}

/// Core-suite metadata.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SuiteConfig {
    #[serde(default = "default_suite_name")]
    pub name: String,
    #[serde(default)]
    pub progress_premises: Vec<String>,
}

impl Default for SuiteConfig {
    fn default() -> Self {
        Self {
            name: default_suite_name(),
            progress_premises: Vec::new(),
        }
    }
}

/// Retained canonical function anchor checked inside a core-suite area sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RetainedAnchorSpec {
    pub name: String,
    pub canonical_id: String,
    pub file: String,
    pub line: u64,
}

/// Sidecar-to-source binding pair checked inside a core-suite area.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AreaSidecarSpec {
    pub sidecar_relpath: String,
    pub source_relpath: String,
    pub min_ready_count: usize,
    #[serde(default)]
    pub fixture_sidecar: Option<String>,
}

/// Declarative specification for one core semantic area.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreAreaSpec {
    pub short_name: String,
    pub canonical_area: String,
    #[serde(default)]
    pub is_async: bool,
    #[serde(default)]
    pub headers: Vec<String>,
    #[serde(default)]
    pub sidecars: Vec<AreaSidecarSpec>,
    #[serde(default)]
    pub retained_anchors: Vec<RetainedAnchorSpec>,
}

/// Reviewed canonical method anchor required in a pilot's adjacent sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotMethodAnchor {
    pub name: String,
    pub qualified_name: String,
    pub canonical_id: String,
    pub file: String,
    pub line: u64,
}

/// Declarative specification for one C++ executable pilot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotSpec {
    pub name: String,
    pub root_id: String,
    pub header_relpath: String,
    pub sidecar_relpath: String,
    pub harness_name: String,
    #[serde(default)]
    pub extra_harnesses: Vec<String>,
    #[serde(default)]
    pub profiles: Vec<String>,
    #[serde(default)]
    pub cxx_flags: Vec<String>,
    #[serde(default)]
    pub feature_set: Vec<String>,
    #[serde(default)]
    pub runtime_boundary_hooks: Vec<String>,
    #[serde(default)]
    pub required_anchors: Vec<PilotMethodAnchor>,
}

/// Excluded extension declaration for M2 executable matrix reports.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExcludedExtensionConfig {
    pub id: String,
    pub category: String,
    pub rationale: String,
}

/// One bitfield getter entry checked by `contracts_exec::bitfield::compile_batch`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BitfieldGetterSpec {
    pub symbol: String,
    pub method: String,
    pub field: String,
}

/// Optional bitfield getter matrix check specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BitfieldGettersConfig {
    pub header_relpath: String,
    pub include_header: String,
    pub record: String,
    pub getters: Vec<BitfieldGetterSpec>,
}

/// Optional record decision/length method matrix check specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FrameHeaderMethodsConfig {
    pub header_relpath: String,
    pub include_header: String,
    pub record: String,
    pub predicate: String,
    pub decision_field: String,
    pub decision_width: u32,
    pub decision_accepted: Vec<u8>,
    pub length_method: String,
    pub flag: String,
    pub tag: String,
    pub flag_cost: u64,
    pub additions: Vec<[u64; 2]>,
}

/// Optional bitops & byteorder ELF64/PIE check specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BitopsByteorderConfig {
    pub headers: Vec<String>,
    pub harness: String,
    pub symbols: Vec<String>,
}

/// Optional u64 alignment return-bit correspondence specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AlignValuesConfig {
    pub pilot: String,
    pub header_sha256: String,
    pub harness_sha256: String,
    pub antt_model: String,
    pub dev_up_symbol: String,
    pub dev_down_symbol: String,
    pub release_up_symbol: String,
    pub release_down_symbol: String,
}

/// Optional gate observer LLVM/x86-64 correspondence specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateObserverConfig {
    pub pilot: String,
    pub harness_sha256: String,
    pub observer_antt: String,
    pub dev_ir: String,
    pub dev_bodies: String,
    pub release_ir: String,
    pub release_bodies: String,
}

/// Executable matrix configuration section.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MatrixConfig {
    #[serde(default)]
    pub matrix_id: Option<String>,
    #[serde(default)]
    pub excluded_extensions: Vec<ExcludedExtensionConfig>,
    #[serde(default)]
    pub bitfield_getters: Option<BitfieldGettersConfig>,
    #[serde(default)]
    pub frame_header_methods: Option<FrameHeaderMethodsConfig>,
    #[serde(default)]
    pub bitops_byteorder: Option<BitopsByteorderConfig>,
    #[serde(default)]
    pub align_values: Option<AlignValuesConfig>,
    #[serde(default)]
    pub gate_observer: Option<GateObserverConfig>,
}

/// Reviewed deleted copy constructor specification for gate methods check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeletedCopySpec {
    pub target_id: String,
    pub block_sha256: String,
    pub canonical_signature: String,
    pub kind: String,
    pub name: String,
    pub signature: String,
    pub line: usize,
    pub column: u64,
    pub offset: u64,
}

/// Reviewed contract-block digest and theorem list for one gate method.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateContractSpec {
    pub name: String,
    pub block_sha256: String,
    pub theorems: Vec<String>,
}

/// Optional reviewed gate accounting & finite drain check specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateMethodsCheckConfig {
    pub pilot: String,
    pub header_relpath: String,
    pub sidecar_relpath: String,
    pub header_sha256: String,
    pub probe: String,
    pub methods_antt_id: String,
    pub progress_model: String,
    pub owner_shapes: String,
    pub finalizer_header: String,
    pub finalizer_sidecar: String,
    pub finalizer_header_sha256: String,
    pub finalizer_shapes: String,
    pub finalizer_protocol: String,
    pub deleted_copy: DeletedCopySpec,
    pub contracts: Vec<GateContractSpec>,
}

/// Optional reviewed deleted-overload call restriction check specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeletedOverloadCheckConfig {
    pub header_relpath: String,
    pub sidecar_relpath: String,
    pub header_sha256: String,
    pub target_id: String,
    pub block_sha256: String,
    pub line: usize,
    pub column: u64,
    pub call_line: usize,
    pub call_column: usize,
    pub overload_candidate_line: usize,
    pub overload_candidate_column: usize,
    pub error: String,
    pub negative_probe: String,
    pub positive_probe: String,
}

/// Optional reviewed project-specific header checks.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReviewedChecksConfig {
    #[serde(default)]
    pub gate_methods: Option<GateMethodsCheckConfig>,
    #[serde(default)]
    pub deleted_overload: Option<DeletedOverloadCheckConfig>,
}

/// Return `true` when a profile name targets a pure C standard (e.g. `gnu11-dev`,
/// `c11-release`, `c-gnu11-dev`).
pub fn is_c_profile(profile: &str) -> bool {
    let std_part = profile
        .rsplit_once('-')
        .map(|(s, _)| s)
        .unwrap_or(profile);
    let clean = std_part.strip_prefix("c-").unwrap_or(std_part);
    contracts_frontend_cpp::is_c_dialect(clean)
}

/// Resolve the database shared by source extraction and expectation replay.
/// Projects with no scalar bindings may use isolated probes without generating
/// any of the build directories listed in contracts.toml.
pub(crate) fn profile_database(
    root: &Path,
    contracts_root: &Path,
    profile: &str,
    builds: Option<&Path>,
    explicit: Option<&Path>,
) -> Result<Option<PathBuf>, CppError> {
    use contracts_schema::expectations::{Binding, MANIFEST};
    if let Some(dir) = builds {
        return Ok(Some(strict_contained_path(dir, &format!("{profile}/compile_commands.json"))?));
    }
    if let Some(db) = explicit {
        reject_symlink_ancestors(db, None)?;
        return Ok(Some(db.to_owned()));
    }
    let manifest = root.join(MANIFEST);
    if !manifest.try_exists().map_err(|source| CppError::Io { path: manifest, source })? {
        return Ok(None);
    }
    let inventory = contracts_sidecar::expectations::inventory(root).map_err(CppError::Project)?;
    if !inventory.expectations.iter().any(|e| {
        matches!(e.binding, Binding::Function { .. }) && e.profiles.iter().any(|p| p == profile)
    }) {
        return Ok(None);
    }
    let cfg = contracts_schema::load_config(&strict_contained_path(contracts_root, "contracts.toml")?)?;
    match cfg.profiles.get(profile).and_then(|p| p.compile_commands.as_deref()) {
        Some(file) => Ok(Some(strict_contained_path(root, file)?)),
        None => Ok(None),
    }
}

/// Prefer the declared dialect, mode and target over profile naming conventions.
pub(crate) fn profile_spec(root: &Path, profile: &str) -> Result<ProfileSpec, CppError> {
    let path = root.join("contracts.toml");
    let config = if path.try_exists().map_err(|source| CppError::Io {
        path: path.clone(),
        source,
    })? {
        contracts_schema::load_config(&path)?.profiles.remove(profile)
    } else {
        None
    };
    let (dialect, mode) = ProfileSpec::resolve_settings(
        profile,
        config.as_ref().and_then(|c| c.std.as_deref()),
        config.as_ref().and_then(|c| c.mode.as_deref()),
    );
    let mut spec = ProfileSpec::new(profile, dialect, mode, ProfileSpec::default_mode_flags(mode));
    spec.target_triple = config.and_then(|c| c.target_triple).unwrap_or_default();
    Ok(spec)
}

impl CppProjectConfig {
    /// Resolve scalar probes through the same configuration as ordinary source probes.
    /// Minimal repositories without a C++ manifest use contracts.toml alone.
    pub fn expectation_flags(
        &self,
        root: &Path,
        contracts_root: &Path,
        cfg: &ContractsConfig,
    ) -> Result<BTreeMap<String, Vec<String>>, CppError> {
        if !root.join(contracts_schema::expectations::MANIFEST).exists() {
            return Ok(BTreeMap::new());
        }
        let root = root.canonicalize().map_err(|e| CppError::Project(e.to_string()))?;
        let mut result = BTreeMap::new();
        for profile in self.declared_profiles(cfg) {
            let mut flags = self.profile_flags(contracts_root, &profile)?;
            for dir in [&root, &root.join("include"), &root.join("src")] {
                flags.push("-I".into());
                flags.push(dir.display().to_string());
            }
            result.insert(profile, flags);
        }
        Ok(result)
    }

    /// Load `<contracts_root>/contracts/cpp-project.toml` (or `<contracts_root>/cpp-project.toml`
    /// for external `--contracts-dir` overlays) if present, or return generic
    /// defaults for minimal C/C++ repositories that only ship `contracts.toml`.
    pub fn load(contracts_root: &Path) -> Result<Self, CppError> {
        reject_symlink_ancestors(contracts_root, None)?;
        let relpath = if contracts_root.join(CPP_PROJECT_MANIFEST_RELPATH).exists() {
            CPP_PROJECT_MANIFEST_RELPATH
        } else if contracts_root.join("cpp-project.toml").exists() {
            "cpp-project.toml"
        } else {
            return Ok(Self::default());
        };
        let checked = strict_contained_path(contracts_root, relpath)?;
        let raw = read_regular_to_string(&checked)?;
        let parsed: Self = toml::from_str(&raw)?;
        if parsed.schema_version != CPP_PROJECT_SCHEMA_VERSION {
            return Err(CppError::Project(format!(
                "unsupported cpp-project.toml schema_version={} (expected {CPP_PROJECT_SCHEMA_VERSION})",
                parsed.schema_version
            )));
        }
        let mut seen_deps = BTreeSet::new();
        for dep in &parsed.verified_dependencies {
            dep.validate()?;
            if !seen_deps.insert(dep.name.as_str()) {
                return Err(CppError::Project(format!(
                    "duplicate [[verified_dependencies]] entry `{}` in {relpath}",
                    dep.name
                )));
            }
        }
        Ok(parsed)
    }

    /// Return the ordered list of declared verification profiles, preferring
    /// `coverage.declared_profiles` in `cpp-project.toml` and falling back to
    /// `contracts.toml` `[profiles]`.
    pub fn declared_profiles(&self, cfg: &ContractsConfig) -> Vec<String> {
        if !self.coverage.declared_profiles.is_empty() {
            self.coverage.declared_profiles.clone()
        } else {
            cfg.profiles.keys().cloned().collect()
        }
    }

    /// Look up a declared pilot specification by name (e.g. `"align"` or `"gate"`).
    pub fn pilot_spec(&self, name: &str) -> Result<&PilotSpec, CppError> {
        self.pilots.iter().find(|p| p.name == name).ok_or_else(|| {
            let known: Vec<&str> = self.pilots.iter().map(|p| p.name.as_str()).collect();
            CppError::Pilot(format!(
                "unknown C++ pilot `{name}` (declared in {}: {:?})",
                CPP_PROJECT_MANIFEST_RELPATH, known
            ))
        })
    }

    /// Map a repository-relative source path to its subsystem name using
    /// `[[subsystems]]` rules, falling back to generic path-based derivation.
    pub fn subsystem_for(&self, relpath: &str) -> String {
        for rule in &self.subsystems {
            if relpath.starts_with(&rule.prefix) {
                return rule.subsystem.clone();
            }
        }
        subsystem_for_relpath(relpath)
    }

    /// Compute isolated header-probe compiler flags for `profile` from
    /// `[profile_flags]` in `contracts/cpp-project.toml` (or generic `-std=...`
    /// fallback when no flag files are configured).
    pub fn profile_flags(&self, contracts_root: &Path, profile: &str) -> Result<Vec<String>, CppError> {
        if !self.coverage.declared_profiles.is_empty()
            && !self.coverage.declared_profiles.iter().any(|p| p == profile)
        {
            return Err(CppError::Project(format!(
                "unknown declared profile `{profile}`"
            )));
        }
        let spec = profile_spec(contracts_root, profile)?;
        let mode = spec.mode.as_str();
        let std_part = spec.dialect.as_str();

        let mut args = Vec::new();
        if let Some(common_file) = &self.profile_flags.common_file {
            let p = strict_contained_path(contracts_root, common_file)?;
            let raw = read_regular_to_string(&p)?;
            args.extend(
                raw.lines()
                    .map(str::trim)
                    .filter(|l| !l.is_empty() && !l.starts_with('#'))
                    .map(ToString::to_string),
            );
        }
        args.extend(self.profile_flags.common.iter().cloned());

        if let Some(mode_file) = self.profile_flags.mode_files.get(mode) {
            let p = strict_contained_path(contracts_root, mode_file)?;
            let raw = read_regular_to_string(&p)?;
            args.extend(
                raw.lines()
                    .map(str::trim)
                    .filter(|l| !l.is_empty() && !l.starts_with('#'))
                    .map(ToString::to_string),
            );
        } else if let Some(extra) = self.profile_flags.mode_flags.get(mode) {
            args.extend(extra.iter().cloned());
        } else if !self.profile_flags.mode_files.is_empty()
            || !self.profile_flags.mode_flags.is_empty()
        {
            return Err(CppError::Project(format!(
                "unknown profile mode `{mode}` in `{profile}`"
            )));
        } else {
            match mode {
                "dev" | "release" => args.push("-O2".to_string()),
                "debug" => args.push("-g".to_string()),
                _ => {}
            }
        }

        if !spec.target_triple.is_empty() {
            let target = format!("--target={}", spec.target_triple);
            if args.iter().rev().find(|arg| arg.starts_with("--target=")) != Some(&target) {
                args.push(target);
            }
        }
        if let Some(ver) = std_part.strip_prefix("c++") {
            args.push(format!("{}{ver}", self.profile_flags.std_flag_prefix));
        } else if !std_part.is_empty() {
            args.push(format!("-std={std_part}"));
        }
        Ok(args)
    }
}
