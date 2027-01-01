//! Complete-coverage CI gate engine (`evaluate_coverage_gate`).
//!
//! Direct native Rust replacement for `cpp_contracts/coverage_gate.py` (`#233`)
//! and `seastar/contracts/ci/coverage_gate_integration.py` (`#189`).
//!
//! Enforces every hardened verification integrity rule fail-closed:
//! - Strict stage separation (`AnnotationStatus` vs `ProofStatus`).
//! - Safety NEVER discharges progress (`progress.discharged_by_safety == false`).
//! - `pending == 0`, `unobserved_source_files == []`, `unexamined_profiles == []`
//!   required for `whole_project_complete = true` and exit `0`.
//! - Every live sidecar target (respecting `#229` per-profile disjoint scopes)
//!   MUST be accounted for in every examined profile (`unchecked-covered-target`
//!   fails closed with exit `1`).
//! - Cross-profile self-certification blocked: distinct declared profiles MUST
//!   carry distinct, slot-consistent `configuration_fingerprint`s (exit `2`).
//! - Conflicting `source_revision` across per-profile inputs fails closed (exit `2`).
//! - `#219` boundary registry integrity & anti-hollowing via `contracts-boundaries`.
//! - Clean-vs-incremental replay bundle integrity (exit `2`) and equivalence (exit `1`).

use contracts_boundaries::{
    build_compliant_template, diff_registries, load_registry, BoundaryMatcher, BoundaryRegistry,
    PolicyViolation, SEASTAR_REGISTRY_KIND,
};
use contracts_frontend_rust::{validate_coverage, WorkspaceCoverageReport};
use contracts_incremental::{
    compare_clean_and_incremental, evaluate_budgets, evaluate_incremental_only_budget,
    replay_bundle_with_manifest, validate_compositional_bundle, BudgetEvaluation, BudgetThresholds,
    BundleManifest, BundledTargetVerdict, CompositionalImportOptions, DependencyImportReceipt,
    EquivalenceReport, ImportedAbiSymbol, ProofScope, ReplayOptions, VerifiedDependencySpec,
};
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_bytes, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, strict_contained_path, AnnotationStatus, ExitCode,
    ProfileConfig, ProgressRecord, ProofStatus, SchemaError,
};
use contracts_sidecar::{
    scan_and_parse, ScanOptions, SidecarFile, SubsystemBacklog, DEFAULT_EXCLUDE_PREFIXES,
    DEFAULT_SOURCE_ROOTS,
};
use contracts_verify::rust_mir::source::NestedBody;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::GateError;

mod rust_replay;

/// Schema version for complete-coverage gate reports.
pub const GATE_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for complete-coverage gate reports.
pub const GATE_REPORT_KIND: &str = "complete-coverage-gate-report";

/// Canonical 6 Linux x86-64 Seastar build profiles.
pub const SEASTAR_DECLARED_PROFILES: &[(&str, &str, &str)] = &[
    ("c++23-dev", "c++23", "dev"),
    ("c++23-debug", "c++23", "debug"),
    ("c++23-release", "c++23", "release"),
    ("c++26-dev", "c++26", "dev"),
    ("c++26-debug", "c++26", "debug"),
    ("c++26-release", "c++26", "release"),
];

/// Required canonical `#219` Seastar boundary IDs (25 entries; generated Ragel/protoc
/// sources are now verified directly via `[[generated_sources]]` rather than assumed).
pub const REQUIRED_SEASTAR_BOUNDARY_IDS: &[&str] = &[
    "compiler/llvm-coroutine-lowering-and-halo",
    "compiler/ordinary-clang-seastar-executable",
    "environment/arbitrary-user-callbacks-and-functors",
    "environment/hard-realtime-deadlines-on-cooperative-reactor",
    "environment/process-termination-hardware-fault-and-oom",
    "environment/scheduler-and-resource-starvation",
    "environment/silent-remote-peers",
    "ffi/c-ares",
    "ffi/glibc-libstdcxx-runtime",
    "ffi/gnutls",
    "ffi/hwloc",
    "ffi/liblz4",
    "ffi/libprotobuf",
    "ffi/liburing",
    "ffi/lksctp-tools",
    "ffi/lttng-ust",
    "ffi/openssl",
    "ffi/yaml-cpp",
    "kernel/cpu-memory-ordering-and-asm",
    "kernel/fiber-context-switching",
    "kernel/kernel-bypass-and-hypervisor-dma",
    "kernel/linker-and-unwinder-hooks",
    "kernel/reactor-syscalls-and-async-io",
    "unexamined/architectures-and-compilers",
    "unexamined/optional-build-modes-and-features",
];

/// Construct the canonical 6 Seastar profile declarations.
pub fn seastar_declared_profiles() -> BTreeMap<String, ProfileConfig> {
    let mut map = BTreeMap::new();
    for (id, std_ver, mode) in SEASTAR_DECLARED_PROFILES {
        map.insert(
            (*id).to_string(),
            ProfileConfig {
                std: Some((*std_ver).to_string()),
                mode: Some((*mode).to_string()),
                compile_commands: None,
                target_triple: Some("x86_64-unknown-linux-gnu".to_string()),
                features: Vec::new(),
                cargo_profile: None,
                cfgs: Vec::new(),
                rustflags: Vec::new(),
            },
        );
    }
    map
}

/// Individual gate blocker with deterministic exit classification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateBlocker {
    pub code: String,
    pub severity: String,
    pub exit_class: i32,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub profile_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_id: Option<String>,
}

impl GateBlocker {
    pub fn policy(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            severity: "error".to_string(),
            exit_class: ExitCode::GateFailed.as_i32(),
            message: message.into(),
            profile_id: None,
            target_id: None,
            boundary_id: None,
        }
    }

    pub fn incomplete(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            severity: "incomplete".to_string(),
            exit_class: ExitCode::GateFailed.as_i32(),
            message: message.into(),
            profile_id: None,
            target_id: None,
            boundary_id: None,
        }
    }

    pub fn with_profile(mut self, pid: impl Into<String>) -> Self {
        self.profile_id = Some(pid.into());
        self
    }

    pub fn with_target(mut self, tid: impl Into<String>) -> Self {
        self.target_id = Some(tid.into());
        self
    }

    pub fn with_boundary(mut self, bid: impl Into<String>) -> Self {
        self.boundary_id = Some(bid.into());
        self
    }
}

/// Per-target verification row supplied inside a `ProfileReportInput`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileReportTarget {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub annotation_status: AnnotationStatus,
    pub proof_status: ProofStatus,
    #[serde(default)]
    pub assumptions: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub progress: Option<ProgressRecord>,
}

/// Per-profile coverage/proof report input passed to `evaluate_coverage_gate`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileReportInput {
    pub id: String,
    /// `"checked"` | `"inventoried"` | `"unexamined"`
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub std: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub configuration: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub configuration_fingerprint: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    #[serde(default)]
    pub source_dirty: bool,
    #[serde(default)]
    pub unobserved_source_files: Vec<String>,
    #[serde(default)]
    pub functions: Vec<ProfileReportTarget>,
}

/// Wrapper JSON schema accepted by `--profile-reports <path>`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileReportsFile {
    pub schema_version: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    #[serde(default)]
    pub source_dirty: bool,
    pub profiles: Vec<ProfileReportInput>,
}

/// Load a `profile_reports` JSON file fail-closed (rejecting symlinks and unknown fields).
pub fn load_profile_reports_file(path: &Path) -> Result<ProfileReportsFile, GateError> {
    let raw = read_regular_to_string(path)?;
    // Accept either `{ schema_version, profiles: [...] }` or a bare `[...]` array of ProfileReportInput.
    let val: Value = serde_json::from_str(&raw)?;
    if val.is_array() {
        let profiles: Vec<ProfileReportInput> = serde_json::from_value(val)?;
        return Ok(ProfileReportsFile {
            schema_version: GATE_SCHEMA_VERSION,
            source_revision: None,
            source_dirty: false,
            profiles,
        });
    }
    let parsed: ProfileReportsFile = serde_json::from_value(val)?;
    if parsed.schema_version != GATE_SCHEMA_VERSION {
        return Err(GateError::InvalidInput(format!(
            "profile_reports schema_version must be {GATE_SCHEMA_VERSION} (got {})",
            parsed.schema_version
        )));
    }
    Ok(parsed)
}

/// Request parameters for `evaluate_coverage_gate`.
#[derive(Debug, Clone)]
pub struct CoverageGateRequest {
    live_rust: Option<rust_replay::LiveProofs>,
    pub expectation_baseline: Option<PathBuf>,
    /// Absolute compilation database overrides supplied by the enclosing verifier.
    pub expectation_databases: BTreeMap<String, PathBuf>,
    /// The project's effective arguments for profiles with no database.
    pub expectation_flags: BTreeMap<String, Vec<String>>,
    pub repo_root: PathBuf,
    /// Optional external `--contracts-dir` overlay holding sidecars, `boundaries.toml`,
    /// and `contracts.toml` while `repo_root` remains unmodified and read-only.
    pub contracts_dir: Option<PathBuf>,
    pub declared_profiles: BTreeMap<String, ProfileConfig>,
    pub source_roots: Vec<String>,
    pub exclude_prefixes: Vec<String>,
    pub boundary_registry_path: Option<PathBuf>,
    pub canonical_boundary_registry_path: Option<PathBuf>,
    pub boundary_report: Option<Value>,
    pub profile_reports: Option<Vec<ProfileReportInput>>,
    pub top_level_source_revision: Option<String>,
    pub top_level_source_dirty: bool,
    pub clean_reference_bundle: Option<PathBuf>,
    pub incremental_bundle: Option<PathBuf>,
    pub require_all_profiles: bool,
    pub require_canonical_boundaries: bool,
    pub require_seastar_registry: bool,
    pub validate_boundary_paths: bool,
    pub allow_dirty: bool,
    pub claimed_verdict: Option<ProofStatus>,
    pub budget_check: bool,
    /// The second bundle came from a no-change rerun against the populated cache.
    pub warm_replay: bool,
    pub budget_thresholds: Option<BudgetThresholds>,
    pub budget_evaluation: Option<BudgetEvaluation>,
    /// Optional live compiler-extracted Rust workspace coverage report used to
    /// reconcile every in-scope Rust definition when a repository has no C++ sidecars.
    pub rust_coverage_report: Option<WorkspaceCoverageReport>,
    /// Optional path to a JSON `WorkspaceCoverageReport` file (validated symlink-free).
    pub rust_coverage_path: Option<PathBuf>,
    /// Optional `[[verified_dependencies]]` compositional proof bundles to validate
    /// and propagate residual boundaries from (`#596`).
    pub verified_dependencies: Vec<VerifiedDependencySpec>,
    /// Optional pre-validated `DependencyImportReceipt`s (re-verified fail-closed).
    pub imported_dependency_receipts: Vec<DependencyImportReceipt>,
    /// WS-6: Fail closed if any public API target relies on `exits(unwind)`.
    pub deny_unwind_in_public_api: bool,
    /// WS-6: Fail closed if total `exits(unwind)` target count exceeds this cap.
    pub max_unwind: Option<usize>,
    /// WS-6: Fail closed if any target carries anti-masking warnings.
    pub deny_anti_masking: bool,
}

impl CoverageGateRequest {
    pub fn for_repo(repo_root: PathBuf) -> Self {
        Self {
            live_rust: None,
            expectation_baseline: None,
            expectation_databases: BTreeMap::new(),
            expectation_flags: BTreeMap::new(),
            repo_root,
            contracts_dir: None,
            declared_profiles: BTreeMap::new(),
            source_roots: DEFAULT_SOURCE_ROOTS
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            exclude_prefixes: DEFAULT_EXCLUDE_PREFIXES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            boundary_registry_path: None,
            canonical_boundary_registry_path: None,
            boundary_report: None,
            profile_reports: None,
            top_level_source_revision: None,
            top_level_source_dirty: false,
            clean_reference_bundle: None,
            incremental_bundle: None,
            require_all_profiles: true,
            require_canonical_boundaries: true,
            require_seastar_registry: false,
            validate_boundary_paths: true,
            allow_dirty: false,
            claimed_verdict: None,
            budget_check: false,
            warm_replay: false,
            budget_thresholds: None,
            budget_evaluation: None,
            rust_coverage_report: None,
            rust_coverage_path: None,
            verified_dependencies: Vec::new(),
            imported_dependency_receipts: Vec::new(),
            deny_unwind_in_public_api: false,
            max_unwind: None,
            deny_anti_masking: false,
        }
    }
}

/// Summary of one validated compositional dependency bundle embedded in `CoverageGateReport`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateImportedDependency {
    pub name: String,
    pub bundle_path: String,
    pub bundle_sha256: String,
    pub overall_verdict: ProofStatus,
    pub unconditional_proved: bool,
    pub verified_symbol_count: usize,
    pub verified_library_count: usize,
    #[serde(default)]
    pub residual_boundary_ids: Vec<String>,
}

/// Live sidecar annotation readiness summary (strictly separated from proofs).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateAnnotationReadiness {
    pub sidecar_files: usize,
    pub sidecars_with_targets: usize,
    pub type_blocks: usize,
    pub total_targets: usize,
    pub ready: usize,
    pub pending: usize,
    /// Always `0` — sidecar readiness NEVER discharges proofs.
    pub proved: usize,
    /// Always `ProofStatus::Unproved`.
    pub proof_status: ProofStatus,
    /// Total `(profile_id, target_id)` entries expanded across declared profiles
    /// respecting `#229` per-profile disjoint scopes.
    pub expanded_profile_target_entries: usize,
    /// Always `0` — duplicate `(profile_id, target_id)` fails closed with Exit 2.
    pub duplicate_entries: usize,
    pub subsystems: BTreeMap<String, SubsystemBacklog>,
}

/// Boundary audit summary embedded in `CoverageGateReport`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateBoundaryAudit {
    pub registry_kind: String,
    pub registry_sha256: String,
    pub entry_count: usize,
    pub unverified_tcb_boundaries: usize,
    pub specification_premises: usize,
    pub passed: bool,
    pub violation_count: usize,
    pub violations: Vec<PolicyViolation>,
}

/// Per-profile reconciliation summary inside `CoverageGateReport`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileGateSummary {
    pub profile_id: String,
    pub status: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub configuration_fingerprint: Option<String>,
    pub live_expected_targets: usize,
    pub ready_targets: usize,
    pub pending_targets: usize,
    pub checked_targets: usize,
    pub proved_pure_targets: usize,
    pub conditional_tcb_targets: usize,
    pub missing_live_targets: usize,
    pub unobserved_source_files: Vec<String>,
    pub verdict_counts: BTreeMap<String, usize>,
}

type ProfileItems = BTreeMap<String, contracts_frontend_rust::CompilerItem>;
type ProfileInterfaces = BTreeMap<String, RustInterface>;
pub type RustObservations = BTreeMap<String, ProfileItems>;

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustInterface {
    pub implementations: Vec<String>,
    pub boundaries: BTreeMap<String, Vec<String>>,
}

/// Complete fail-closed multi-profile coverage gate report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverageGateReport {
    /// Source-linked checks made during this exact library compilation.
    /// These entries cannot supply function contracts or termination facts.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rust_compiler_items: RustObservations,
    /// Concrete implementation checks and explicit open-world premises.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rust_interfaces: BTreeMap<String, ProfileInterfaces>,
    /// Exact compiler bodies checked by recursive exit proofs, separate
    /// from the count of independently annotated function targets.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub rust_nested_bodies: BTreeMap<String, BTreeMap<String, NestedBody>>,
    /// Outcome of the existing checks before specification adequacy enforcement.
    pub source_verdict: ProofStatus,
    pub expectations: crate::expectations::Assessment,
    pub schema_version: u32,
    pub kind: String,
    pub status: String,
    pub exit_code: i32,
    pub overall_verdict: ProofStatus,
    pub unconditional_proved: bool,
    pub whole_project_complete: bool,
    pub proved_pure_targets: usize,
    pub conditional_tcb_targets: usize,
    #[serde(default)]
    pub unwind_allowed_count: usize,
    #[serde(default)]
    pub public_api_unwind_count: usize,
    #[serde(default)]
    pub anti_masking_warning_count: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_revision: Option<String>,
    pub progress: ProgressRecord,
    pub annotation_readiness: GateAnnotationReadiness,
    pub boundary_audit: GateBoundaryAudit,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub imported_dependencies: Vec<GateImportedDependency>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub residual_dependency_boundaries: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub equivalence: Option<EquivalenceReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub budget: Option<BudgetEvaluation>,
    pub declared_profiles: Vec<String>,
    pub examined_profiles: Vec<String>,
    pub unexamined_profiles: Vec<String>,
    pub profiles: Vec<ProfileGateSummary>,
    pub blockers: Vec<GateBlocker>,
    pub report_sha256: String,
}

impl CoverageGateReport {
    pub fn exit(&self) -> ExitCode {
        ExitCode::from_i32(self.exit_code).unwrap_or(ExitCode::ToolOrIntegrityError)
    }
}

fn normalize_dialect(raw: &str) -> String {
    let low = raw.trim().to_ascii_lowercase();
    if let Some(rest) = low.strip_prefix("gnu++") {
        format!("c++{rest}")
    } else {
        low
    }
}

/// Validate a single profile's configuration & fingerprint against its declared slot.
#[allow(clippy::too_many_arguments)]
fn validate_profile_configuration(
    pid: &str,
    declared: Option<&ProfileConfig>,
    cfg_val: Option<&Value>,
    cfg_fp: Option<&str>,
    std_opt: Option<&str>,
    mode_opt: Option<&str>,
    require_config: bool,
    label: &str,
) -> Result<Option<String>, GateError> {
    if let Some(fp) = cfg_fp {
        if !is_valid_sha256_hex(fp) {
            return Err(GateError::Integrity(format!(
                "{label} ({pid}): configuration_fingerprint `{fp}` is not a valid 64-hex SHA-256"
            )));
        }
    }

    let effective_fp = if let Some(cfg) = cfg_val {
        let Some(obj) = cfg.as_object() else {
            return Err(GateError::Integrity(format!(
                "{label} ({pid}): configuration must be a JSON object"
            )));
        };
        if obj.is_empty() {
            return Err(GateError::Integrity(format!(
                "{label} ({pid}): configuration object must not be empty"
            )));
        }
        let computed = canonical_json_sha256(cfg)?;
        if let Some(fp) = cfg_fp {
            if fp != computed {
                return Err(GateError::Integrity(format!(
                    "{label} ({pid}): configuration_fingerprint `{fp}` disagrees with computed digest `{computed}`"
                )));
            }
        }
        // Check slot consistency inside configuration object
        for key in ["profile_id", "id"] {
            if let Some(val) = obj.get(key).and_then(Value::as_str) {
                if val.trim() != pid {
                    return Err(GateError::Integrity(format!(
                        "{label} ({pid}): configuration.{key}={val:?} disagrees with declared profile `{pid}`"
                    )));
                }
            }
        }
        if let Some(decl) = declared {
            if let Some(ref exp_std) = decl.std {
                let exp_norm = normalize_dialect(exp_std);
                for key in ["dialect", "std", "cxx_standard", "cpp_standard", "standard"] {
                    if let Some(val) = obj.get(key).and_then(Value::as_str) {
                        if normalize_dialect(val) != exp_norm {
                            return Err(GateError::Integrity(format!(
                                "{label} ({pid}): configuration.{key}={val:?} disagrees with expected std `{exp_std}`"
                            )));
                        }
                    }
                }
            }
            if let Some(ref exp_mode) = decl.mode {
                let exp_low = exp_mode.trim().to_ascii_lowercase();
                for key in ["mode", "build_mode", "build_type", "cmake_build_type"] {
                    if let Some(val) = obj.get(key).and_then(Value::as_str) {
                        if val.trim().to_ascii_lowercase() != exp_low {
                            return Err(GateError::Integrity(format!(
                                "{label} ({pid}): configuration.{key}={val:?} disagrees with expected mode `{exp_mode}`"
                            )));
                        }
                    }
                }
            }
        }
        Some(computed)
    } else {
        cfg_fp.map(ToString::to_string)
    };

    if let Some(decl) = declared {
        if let (Some(exp_std), Some(got_std)) = (&decl.std, std_opt) {
            if normalize_dialect(got_std) != normalize_dialect(exp_std) {
                return Err(GateError::Integrity(format!(
                    "{label} ({pid}): std `{got_std}` disagrees with declared std `{exp_std}`"
                )));
            }
        }
        if let (Some(exp_mode), Some(got_mode)) = (&decl.mode, mode_opt) {
            if !got_mode.trim().eq_ignore_ascii_case(exp_mode.trim()) {
                return Err(GateError::Integrity(format!(
                    "{label} ({pid}): mode `{got_mode}` disagrees with declared mode `{exp_mode}`"
                )));
            }
        }
    }

    if require_config && effective_fp.is_none() {
        return Err(GateError::Integrity(format!(
            "{label} ({pid}): checked profile must supply configuration or configuration_fingerprint"
        )));
    }

    Ok(effective_fp)
}

/// Check canonical Seastar `#219` boundary entries when evaluating a Seastar registry.
fn check_canonical_seastar_boundaries(registry: &BoundaryRegistry) -> Vec<PolicyViolation> {
    let mut violations = Vec::new();
    let by_id: BTreeMap<&str, _> = registry
        .entries
        .iter()
        .map(|e| (e.id.as_str(), e))
        .collect();

    for req_id in REQUIRED_SEASTAR_BOUNDARY_IDS {
        match by_id.get(*req_id) {
            None => {
                violations.push(
                    PolicyViolation::new(
                        "dropped_canonical_boundary",
                        format!("canonical #219 boundary `{req_id}` is missing from registry"),
                    )
                    .with_boundary(*req_id),
                );
            }
            Some(entry) => {
                if entry.sources.is_empty() {
                    violations.push(
                        PolicyViolation::new(
                            "hollowed_boundary_sources",
                            format!("canonical #219 boundary `{req_id}` has empty sources"),
                        )
                        .with_boundary(*req_id),
                    );
                }
                if entry.target_patterns.is_empty() {
                    violations.push(
                        PolicyViolation::new(
                            "hollowed_boundary_patterns",
                            format!("canonical #219 boundary `{req_id}` has empty target_patterns"),
                        )
                        .with_boundary(*req_id),
                    );
                }
                if entry.allowed_verdicts.iter().any(|v| v == "proved")
                    || !entry.forbidden_verdicts.iter().any(|v| v == "proved")
                {
                    violations.push(
                        PolicyViolation::new(
                            "weakened_boundary_verdicts",
                            format!(
                                "canonical #219 boundary `{req_id}` must forbid unconditional `proved`"
                            ),
                        )
                        .with_boundary(*req_id),
                    );
                }
                if entry.progress_policy.discharged_by_safety {
                    violations.push(
                        PolicyViolation::new(
                            "weakened_progress_policy",
                            format!(
                                "canonical #219 boundary `{req_id}` sets progress_policy.discharged_by_safety=true"
                            ),
                        )
                        .with_boundary(*req_id),
                    );
                }
                if entry.allowed_verdicts.iter().any(|v| v == "conditional")
                    && entry.required_assumptions.is_empty()
                {
                    violations.push(
                        PolicyViolation::new(
                            "hollowed_required_assumptions",
                            format!(
                                "canonical #219 boundary `{req_id}` allows `conditional` with empty required_assumptions"
                            ),
                        )
                        .with_boundary(*req_id),
                    );
                }
            }
        }
    }
    violations
}

/// Resolve the default boundary registry path under `repo_root`.
fn resolve_boundary_registry_path(
    repo_root: &Path,
    explicit: Option<&Path>,
) -> Result<PathBuf, GateError> {
    if let Some(p) = explicit {
        let full = if p.is_absolute() {
            p.to_path_buf()
        } else {
            repo_root.join(p)
        };
        reject_symlink_ancestors(&full, None)?;
        return Ok(full);
    }
    for rel in [
        "contracts/boundaries.toml",
        "contracts/boundaries/impossible-and-trusted.json",
    ] {
        let cand = repo_root.join(rel);
        if fs::symlink_metadata(&cand).is_ok() {
            reject_symlink_ancestors(&cand, Some(repo_root))?;
            return Ok(cand);
        }
    }
    Err(GateError::InvalidInput(format!(
        "no boundary registry found under `{}` (checked `contracts/boundaries.toml` and `contracts/boundaries/impossible-and-trusted.json`)",
        repo_root.display()
    )))
}

// Keep the original row order for duplicate checks, Rust name matching and diagnostics.
struct ReportedTarget<'a> {
    target_id: &'a str,
    qualified_name: &'a str,
    source_file: &'a String,
    annotation_status: AnnotationStatus,
    proof_status: ProofStatus,
    assumptions: &'a [String],
    progress: Option<&'a ProgressRecord>,
}

struct ReportedProfile<'a> {
    status: &'a str,
    configuration_fingerprint: Option<String>,
    unobserved_source_files: &'a [String],
    functions: Vec<ReportedTarget<'a>>,
}

#[derive(Default)]
struct ReplayTargets<'a> {
    unindexed: &'a [BundledTargetVerdict],
    runs: BTreeMap<&'a str, Vec<&'a [BundledTargetVerdict]>>,
}

impl<'a> ReplayTargets<'a> {
    fn new(targets: &'a [BundledTargetVerdict], requests: usize) -> Self {
        let mut rows = Self::default();
        if requests <= 1 {
            rows.unindexed = targets;
        } else {
            // Sealing normally produces one run per profile. Keep disjoint runs
            // in encounter order for manifests that were supplied unsorted.
            for run in targets.chunk_by(|a, b| a.profile_id == b.profile_id) {
                rows.runs.entry(&run[0].profile_id).or_default().push(run);
            }
        }
        rows
    }

    fn for_profile<'b>(
        &'b self,
        id: &'b str,
    ) -> impl Iterator<Item = &'a BundledTargetVerdict> + 'b {
        self.unindexed
            .iter()
            .filter(move |t| t.profile_id == id)
            .chain(
                self.runs
                    .get(id)
                    .into_iter()
                    .flatten()
                    .flat_map(|run| run.iter()),
            )
    }
}

struct LiveTargetInfo {
    qualified_name: String,
    source_file: String,
    status: AnnotationStatus,
}

type LiveTargetsByProfile = BTreeMap<String, BTreeMap<String, LiveTargetInfo>>;

// A canonical domain regression has no production body. Keep its kernel
// result out of ANY repository's coverage numerator even when a caller supplies
// a fresh target ID, model digest, profile and pair of agreeing bundles.
fn domain_fixture_digests() -> Result<HashSet<String>, GateError> {
    use contracts_incremental::contracts_verify::{
        canonical_domain_target, emit_antt_project, VerificationDomain,
    };
    VerificationDomain::ALL
        .iter()
        .map(|&domain| {
            let project = emit_antt_project(&canonical_domain_target(domain))
                .map_err(|e| GateError::Integrity(e.to_string()))?;
            let source = project.files.get("src/Lib.antt").ok_or_else(|| {
                GateError::Integrity(format!("missing {domain:?} fixture source"))
            })?;
            Ok(contracts_schema::sha256_bytes(source.as_bytes()))
        })
        .collect()
}

fn bundle_proof_input_error(
    inputs: &BTreeMap<String, Value>,
    fixtures: &HashSet<String>,
) -> Option<&'static str> {
    let digest = |key: &str| {
        inputs
            .get(key)
            .and_then(Value::as_str)
            .filter(|s| is_valid_sha256_hex(s))
    };
    match digest("antt_lib_sha256") {
        Some(lib) if fixtures.contains(lib) => Some("domain-fixture-as-proof"),
        Some(_) if digest("antt_receipt_sha256").is_some() => None,
        _ => Some("missing-antt-proof-input"),
    }
}

fn check_bundle_proof_inputs<'a>(
    bundle: &'a BundleManifest,
    accepted: &mut HashSet<(&'a str, &'a str)>,
) -> Result<Vec<GateBlocker>, GateError> {
    let fixtures = domain_fixture_digests()?;
    let mut failures = BTreeMap::<(&str, &str), (usize, &str)>::new();
    for target in &bundle.targets {
        if !target.outcome.is_discharged() {
            continue;
        }
        let Some(code) = bundle_proof_input_error(&target.generated_inputs, &fixtures) else {
            accepted.insert((&target.profile_id, &target.target_id));
            continue;
        };
        let entry = failures
            .entry((&target.profile_id, code))
            .or_insert((0, &target.target_id));
        entry.0 += 1;
    }
    Ok(failures
        .into_iter()
        .map(|((profile, code), (count, first))| {
            GateBlocker::policy(
                code,
                format!("{count} target(s) in `{profile}` lack production proof inputs, first target `{first}`"),
            )
            .with_profile(profile)
            .with_target(first)
        })
        .collect())
}

fn load_rust_coverage_report(
    req: &CoverageGateRequest,
) -> Result<Option<WorkspaceCoverageReport>, GateError> {
    let report = if let Some(ref explicit) = req.rust_coverage_report {
        Some(explicit.clone())
    } else if let Some(ref path) = req.rust_coverage_path {
        let full = if path.is_absolute() {
            path.clone()
        } else {
            req.repo_root.join(path)
        };
        reject_symlink_ancestors(&full, None)?;
        let raw = read_regular_to_string(&full)?;
        let parsed: WorkspaceCoverageReport = serde_json::from_str(&raw)?;
        Some(parsed)
    } else {
        None
    };

    if let Some(ref cov) = report {
        validate_coverage(cov, None).map_err(|e| {
            GateError::Integrity(format!("invalid Rust workspace coverage report: {e}"))
        })?;
    }
    Ok(report)
}

fn match_rust_coverage_profile<'a>(
    cov: &'a WorkspaceCoverageReport,
    declared_pid: &str,
    declared_cfg: Option<&ProfileConfig>,
) -> Option<&'a contracts_frontend_rust::ProfileCoverage> {
    if let Some(p) = cov.profiles.iter().find(|p| p.id == declared_pid) {
        return Some(p);
    }
    if let Some(cfg) = declared_cfg {
        if let Some(ref cargo_prof) = cfg.cargo_profile {
            if let Some(p) = cov.profiles.iter().find(|p| p.id == *cargo_prof) {
                return Some(p);
            }
        }
        if let Some(ref mode) = cfg.mode {
            if let Some(p) = cov
                .profiles
                .iter()
                .find(|p| p.id.eq_ignore_ascii_case(mode))
            {
                return Some(p);
            }
        }
    }
    if let Some(stripped) = declared_pid.strip_prefix("rust-") {
        if let Some(p) = cov.profiles.iter().find(|p| p.id == stripped) {
            return Some(p);
        }
    }
    None
}

type RustExpansion = (LiveTargetsByProfile, usize, usize, usize, Vec<GateBlocker>);

fn expand_live_rust_targets_by_profile(
    cov: &WorkspaceCoverageReport,
    declared_profiles: &[String],
    declared_map: &BTreeMap<String, ProfileConfig>,
    nested: &BTreeMap<String, BTreeMap<String, NestedBody>>,
    observations: &RustObservations,
) -> Result<RustExpansion, GateError> {
    let mut per_profile: LiveTargetsByProfile = BTreeMap::new();
    let mut total_expanded = 0usize;
    let mut unique_defs: BTreeMap<String, AnnotationStatus> = BTreeMap::new();
    let mut blockers = Vec::new();

    for pid in declared_profiles {
        let mut bucket = BTreeMap::new();
        match match_rust_coverage_profile(cov, pid, declared_map.get(pid)) {
            None => {
                blockers.push(
                    GateBlocker::incomplete(
                        "unexamined-rust-coverage-profile",
                        format!(
                            "declared profile `{pid}` is missing from the Rust workspace coverage inventory"
                        ),
                    )
                    .with_profile(pid.clone()),
                );
            }
            Some(prof) => {
                let mut items = observations.get(pid).cloned().unwrap_or_default();
                let mut children = nested.get(pid).cloned().unwrap_or_default();
                for (hash, def) in &prof.definitions {
                    let unit = prof.invocations.get(&def.unit).ok_or_else(|| {
                        GateError::Integrity(format!("missing compiler unit for {hash}"))
                    })?;
                    let def_id = contracts_frontend_rust::rust_definition_id(
                        &unit.crate_name,
                        hash,
                        &def.name,
                    )
                    .map_err(|e| GateError::Integrity(e.to_string()))?;
                    if let Some(item) = items.remove(&def_id) {
                        if !item.observed()
                            || item.def_hash != *hash
                            || item.qualified_name != def.name
                            || item.kind != def.kind
                            || (item.stage == "declaration"
                                && item.details["visibility"].as_str() != def.visibility.as_deref())
                            || item.stage != def.stage
                            || item.source.begin.file != def.source_file
                            || def.annotation.is_some()
                        {
                            return Err(GateError::Integrity(format!(
                                "compiler observation mismatch {pid}/{def_id}"
                            )));
                        }
                        // Keep these checks separate from function verdicts.
                        // Absent or inconclusive items stay in the pending set.
                        continue;
                    }
                    if let Some(child) = children.remove(&def_id) {
                        if !matches!(def.kind.as_str(), "Closure" | "SyntheticCoroutineBody")
                            || def.stage != "mir_drops_elaborated_and_const_checked"
                            || def.annotation.is_some()
                            || child.def_hash != *hash
                            || child.qualified_name != def.name
                            || child.source_file != def.source_file
                            || !prof
                                .definitions
                                .get(&child.parent_hash)
                                .is_some_and(|p| p.unit == def.unit)
                        {
                            return Err(GateError::Integrity(format!(
                                "nested body identity mismatch {pid}/{def_id}"
                            )));
                        }
                        // Preserve the child in rust_nested_bodies with its
                        // own summary and the owner's exact exit certificate.
                        continue;
                    }
                    let status = if def
                        .annotation
                        .as_deref()
                        .is_some_and(|a| !a.trim().is_empty() && a.trim() != "pending")
                    {
                        AnnotationStatus::Ready
                    } else {
                        AnnotationStatus::Pending
                    };
                    let entry = unique_defs
                        .entry(def_id.clone())
                        .or_insert(AnnotationStatus::Ready);
                    if status == AnnotationStatus::Pending {
                        *entry = AnnotationStatus::Pending;
                    }
                    bucket.insert(
                        def_id.clone(),
                        LiveTargetInfo {
                            qualified_name: def.name.clone(),
                            source_file: def.source_file.clone(),
                            status,
                        },
                    );
                    total_expanded += 1;
                }
                if !items.is_empty() {
                    return Err(GateError::Integrity(format!(
                        "Rust inventory missing {} compiler observations for {pid}",
                        items.len()
                    )));
                }
                if !children.is_empty() {
                    return Err(GateError::Integrity(format!(
                        "Rust inventory missing {} nested bodies for {pid}",
                        children.len()
                    )));
                }
            }
        }
        per_profile.insert(pid.clone(), bucket);
    }

    let ready = unique_defs
        .values()
        .filter(|&&s| s == AnnotationStatus::Ready)
        .count();
    let pending = unique_defs.len() - ready;
    Ok((per_profile, total_expanded, ready, pending, blockers))
}

fn has_live_rust_sources(
    repo_root: &Path,
    source_roots: &[String],
    exclude_prefixes: &[String],
) -> bool {
    let mut stack: Vec<PathBuf> = source_roots.iter().map(|r| repo_root.join(r)).collect();
    while let Some(dir) = stack.pop() {
        let Ok(meta) = fs::symlink_metadata(&dir) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
            continue;
        }
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let rust_extension = path.extension().and_then(|s| s.to_str()) == Some("rs");
            if !rust_extension && entry.file_type().is_ok_and(|ty| ty.is_file()) {
                continue;
            }
            let Ok(rel) = path.strip_prefix(repo_root) else {
                continue;
            };
            let rel_posix = rel.to_string_lossy().replace('\\', "/");
            if exclude_prefixes.iter().any(|p| {
                rel_posix
                    .strip_prefix(p)
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
            }) {
                continue;
            }
            let Ok(emeta) = fs::symlink_metadata(&path) else {
                continue;
            };
            if emeta.file_type().is_symlink() {
                continue;
            }
            if emeta.file_type().is_dir() {
                stack.push(path);
            } else if emeta.file_type().is_file() && rust_extension {
                return true;
            }
        }
    }
    false
}

/// Expand live parsed sidecars across `declared_profiles`, strictly respecting
/// `#229` per-profile disjoint scopes and failing closed on ANY duplicate
/// `(profile_id, target_id)` entry.
fn expand_live_targets_by_profile(
    sidecars: &[SidecarFile],
    declared_profiles: &[String],
) -> Result<(LiveTargetsByProfile, usize), GateError> {
    let mut per_profile: BTreeMap<String, BTreeMap<String, LiveTargetInfo>> = BTreeMap::new();
    for pid in declared_profiles {
        per_profile.insert(pid.clone(), BTreeMap::new());
    }

    let mut total_expanded = 0usize;
    for sc in sidecars {
        for tgt in &sc.target_blocks {
            let active_profiles: Vec<&String> = if tgt.effective_profiles.is_empty() {
                declared_profiles.iter().collect()
            } else {
                declared_profiles
                    .iter()
                    .filter(|pid| tgt.effective_profiles.iter().any(|ep| ep == *pid))
                    .collect()
            };

            for pid in active_profiles {
                let bucket = per_profile.get_mut(pid).expect("declared profile exists");
                if bucket.contains_key(&tgt.bind.id) {
                    return Err(GateError::Integrity(format!(
                        "duplicate live sidecar target_id `{}` in profile `{pid}` (sidecar `{}`)",
                        tgt.bind.id, sc.relpath
                    )));
                }
                bucket.insert(
                    tgt.bind.id.clone(),
                    LiveTargetInfo {
                        qualified_name: tgt.qualified_name.clone(),
                        source_file: sc.source_relpath.clone(),
                        status: tgt.status,
                    },
                );
                total_expanded += 1;
            }
        }
    }

    Ok((per_profile, total_expanded))
}

/// A re-gate must not silently fall back to project flags when the source
/// verification selected a different implementation using a compilation database.
fn validate_expectation_databases(
    req: &CoverageGateRequest,
    configs: &BTreeMap<&str, &Value>,
) -> Result<(), GateError> {
    let root = &req.repo_root;
    let manifest = root.join(contracts_schema::expectations::MANIFEST);
    if !manifest.try_exists().map_err(|source| GateError::Io { path: manifest, source })? {
        return Ok(());
    }
    let inventory = contracts_sidecar::expectations::inventory(root)
        .map_err(GateError::InvalidInput)?;
    let profiles: std::collections::BTreeSet<_> = inventory.expectations.iter()
        .filter(|e| matches!(e.binding, contracts_schema::expectations::Binding::Function { .. }))
        .flat_map(|e| &e.profiles)
        .collect();
    if profiles.is_empty() {
        return Ok(());
    }
    if let Some(dir) = &req.contracts_dir {
        let absolute = |path: &Path| path.canonicalize().map_err(|source| GateError::Io {
            path: path.to_owned(),
            source,
        });
        if absolute(dir)? != absolute(root)? {
            return Err(GateError::InvalidInput(
                "scalar expectation approvals require project and sidecar files in the target checkout".into(),
            ));
        }
    }
    for profile in profiles {
        let Some(config) = configs.get(profile.as_str()) else { continue };
        let Some(expected) = config.get("compile_commands_sha256") else {
            if req.expectation_databases.contains_key(profile)
                || req.declared_profiles.get(profile).is_some_and(|p| p.compile_commands.is_some())
            {
                return Err(GateError::Integrity(format!(
                    "profile {profile} has no recorded compilation database digest"
                )));
            }
            continue;
        };
        let db = match req.expectation_databases.get(profile) {
            Some(override_path) => override_path.clone(),
            None => {
                let file = req.declared_profiles.get(profile)
                    .and_then(|c| c.compile_commands.as_deref())
                    .ok_or_else(|| GateError::InvalidInput(format!(
                        "profile {profile} requires the source compilation database. Supply --compile-commands or --cmake-build-dir"
                    )))?;
                strict_contained_path(root, file)?
            }
        };
        if expected != contracts_schema::sha256_file(&db)?.as_str() {
            return Err(GateError::Integrity(format!(
                "profile {profile} compilation database differs from the source proof"
            )));
        }
    }
    Ok(())
}

/// Evaluate the complete-coverage CI gate fail-closed across live sidecars,
/// declared profiles, `#219` boundary registry, profile reports, and clean/incremental
/// replay bundles.
pub fn evaluate_coverage_gate(req: &CoverageGateRequest) -> Result<CoverageGateReport, GateError> {
    // 1. Fail closed on symlinked repo_root.
    reject_symlink_ancestors(&req.repo_root, None)?;
    let root_meta = fs::symlink_metadata(&req.repo_root).map_err(|source| GateError::Io {
        path: req.repo_root.clone(),
        source,
    })?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(GateError::Integrity(format!(
            "repository root `{}` must be a regular non-symlink directory",
            req.repo_root.display()
        )));
    }

    let declared_map = &req.declared_profiles;
    let declared_profiles: Vec<String> = declared_map.keys().cloned().collect();
    if declared_profiles.is_empty() {
        return Err(GateError::InvalidInput(
            "at least one declared profile is required".to_string(),
        ));
    }

    // 2. Scan ALL live sidecars fail-closed (symlink-safe, orphan-safe, #229 disjoint),
    //    or load and validate a compiler-extracted Rust workspace coverage inventory.
    let scan_opts = ScanOptions {
        source_roots: req.source_roots.clone(),
        exclude_prefixes: req.exclude_prefixes.clone(),
        paths: Vec::new(),
        sidecar_root: req.contracts_dir.clone(),
    };
    let (sidecars, backlog) = scan_and_parse(&req.repo_root, &scan_opts)?;
    let (mut live_by_profile, mut expanded_entries) =
        expand_live_targets_by_profile(&sidecars, &declared_profiles)?;

    let rust_coverage = load_rust_coverage_report(req)?;
    let mut rust_inventory_blockers = Vec::new();
    let mut using_rust_inventory = false;
    let rust_compiler_items = req
        .live_rust
        .as_ref()
        .map(|live| live.observations.clone())
        .unwrap_or_default();
    let rust_nested_bodies = req
        .live_rust
        .as_ref()
        .map(|live| live.nested.clone())
        .unwrap_or_default();

    let mut annotation_readiness = GateAnnotationReadiness {
        sidecar_files: backlog.sidecar_files,
        sidecars_with_targets: backlog.sidecars_with_targets,
        type_blocks: backlog.type_blocks,
        total_targets: backlog.total_targets,
        ready: backlog.ready,
        pending: backlog.pending,
        proved: 0,
        proof_status: ProofStatus::Unproved,
        expanded_profile_target_entries: expanded_entries,
        duplicate_entries: 0,
        subsystems: backlog.subsystems,
    };

    if expanded_entries == 0 {
        if let Some(ref cov) = rust_coverage {
            using_rust_inventory = true;
            let (rust_by_profile, rust_expanded, rust_ready, rust_pending, rust_blockers) =
                expand_live_rust_targets_by_profile(
                    cov,
                    &declared_profiles,
                    declared_map,
                    &rust_nested_bodies,
                    &rust_compiler_items,
                )?;
            live_by_profile = rust_by_profile;
            expanded_entries = rust_expanded;
            annotation_readiness.total_targets = rust_ready + rust_pending;
            annotation_readiness.ready = rust_ready;
            annotation_readiness.pending = rust_pending;
            annotation_readiness.expanded_profile_target_entries = expanded_entries;
            rust_inventory_blockers = rust_blockers;
        }
    }

    // 3. Load and validate #219 boundary registry fail-closed.
    let reg_path =
        resolve_boundary_registry_path(&req.repo_root, req.boundary_registry_path.as_deref())?;
    let (registry, reg_summary) =
        load_registry(&reg_path, &req.repo_root, req.validate_boundary_paths)?;
    if let Some(live) = &req.live_rust {
        if !using_rust_inventory {
            return Err(GateError::Integrity(
                "Rust replay requires the Rust inventory".into(),
            ));
        }
        live.check(req, &registry, rust_coverage.as_ref())?;
    }
    let reg_sha = reg_summary.registry_sha256;
    let matcher = BoundaryMatcher::new(&registry);

    let mut boundary_violations: Vec<PolicyViolation> = Vec::new();
    let mut blockers: Vec<GateBlocker> = rust_inventory_blockers;

    // 3b. Validate compositional verified dependencies & receipts fail-closed (#596),
    //     propagating every residual boundary ID into caller trust accounting.
    let mut imported_dependencies: Vec<GateImportedDependency> = Vec::new();
    let mut imported_symbols_by_name: BTreeMap<String, ImportedAbiSymbol> = BTreeMap::new();
    let mut residual_dep_boundary_set: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    let mut seen_dep_names: HashSet<String> = HashSet::new();

    for spec in &req.verified_dependencies {
        spec.validate().map_err(|e| {
            GateError::Integrity(format!(
                "invalid verified_dependencies spec `{}`: {e}",
                spec.name
            ))
        })?;
        if !seen_dep_names.insert(spec.name.clone()) {
            return Err(GateError::Integrity(format!(
                "duplicate verified_dependencies entry `{}`",
                spec.name
            )));
        }
        let bundle_full = strict_contained_path(&req.repo_root, &spec.bundle_path)
            .map_err(|e| GateError::Integrity(format!("verified dependency `{}` bundle path error: {e}", spec.name)))?;
        let mut verify_libraries = Vec::new();
        if let (Some(lp), Some(expected_elf_sha)) = (&spec.library_path, &spec.library_elf_sha256) {
            let lib_path = if Path::new(lp).is_absolute() {
                let p = PathBuf::from(lp);
                reject_symlink_ancestors(&p, None)?;
                p
            } else {
                strict_contained_path(&req.repo_root, lp).map_err(|e| {
                    GateError::Integrity(format!(
                        "verified dependency `{}` library_path error: {e}",
                        spec.name
                    ))
                })?
            };
            let live_bytes = read_regular_bytes(&lib_path)?;
            let live_sha = sha256_bytes(&live_bytes);
            if live_sha != *expected_elf_sha {
                return Err(GateError::Integrity(format!(
                    "verified dependency `{}` library `{lp}` ELF SHA-256 mismatch: expected `{expected_elf_sha}`, live `{live_sha}`",
                    spec.name
                )));
            }
            verify_libraries.push(lib_path);
        }
        let import_opts = CompositionalImportOptions {
            expected_bundle_sha256: Some(spec.bundle_sha256.clone()),
            verify_libraries,
            expected_symbols: Vec::new(),
            verify_against_source: None,
            strict: true,
        };
        let receipt = validate_compositional_bundle(&bundle_full, &import_opts)?;
        for bid in &receipt.residual_boundary_ids {
            residual_dep_boundary_set.insert(bid.clone());
        }
        for sym in &receipt.verified_symbols {
            imported_symbols_by_name.insert(sym.symbol_name.clone(), sym.clone());
        }
        imported_dependencies.push(GateImportedDependency {
            name: spec.name.clone(),
            bundle_path: spec.bundle_path.clone(),
            bundle_sha256: receipt.bundle_sha256.clone(),
            overall_verdict: receipt.overall_verdict,
            unconditional_proved: receipt.unconditional_proved,
            verified_symbol_count: receipt.verified_symbols.len(),
            verified_library_count: receipt.verified_libraries.len(),
            residual_boundary_ids: receipt.residual_boundary_ids.clone(),
        });
    }

    for (idx, receipt) in req.imported_dependency_receipts.iter().enumerate() {
        receipt.verify_integrity().map_err(|e| {
            GateError::Integrity(format!(
                "invalid imported_dependency_receipts[{idx}]: {e}"
            ))
        })?;
        for bid in &receipt.residual_boundary_ids {
            residual_dep_boundary_set.insert(bid.clone());
        }
        for sym in &receipt.verified_symbols {
            imported_symbols_by_name.insert(sym.symbol_name.clone(), sym.clone());
        }
        imported_dependencies.push(GateImportedDependency {
            name: format!("receipt-{idx}"),
            bundle_path: receipt.bundle_path.clone(),
            bundle_sha256: receipt.bundle_sha256.clone(),
            overall_verdict: receipt.overall_verdict,
            unconditional_proved: receipt.unconditional_proved,
            verified_symbol_count: receipt.verified_symbols.len(),
            verified_library_count: receipt.verified_libraries.len(),
            residual_boundary_ids: receipt.residual_boundary_ids.clone(),
        });
    }

    let residual_dependency_boundaries: Vec<String> =
        residual_dep_boundary_set.into_iter().collect();
    let has_residual_dependency_boundaries = !residual_dependency_boundaries.is_empty();

    // Anti-hollowing diff against optional canonical baseline registry.
    if let Some(ref canon_path) = req.canonical_boundary_registry_path {
        reject_symlink_ancestors(canon_path, None)?;
        let (canonical_reg, _) = load_registry(canon_path, &req.repo_root, false)?;
        let diff = diff_registries(&canonical_reg, &registry);
        if !diff.passed() {
            for r in diff.regressions {
                blockers.push(
                    GateBlocker::policy("boundary-regression", r.message.clone())
                        .with_boundary(r.boundary_id.clone().unwrap_or_default()),
                );
                boundary_violations.push(r);
            }
        }
    }

    // An alternate registry must not turn a Seastar gate into a generic gate.
    if req.require_seastar_registry && registry.kind != SEASTAR_REGISTRY_KIND {
        return Err(GateError::Integrity(
            "the Seastar project requires its canonical boundary registry".into(),
        ));
    }
    if registry.kind == SEASTAR_REGISTRY_KIND
        && (req.require_seastar_registry || req.require_canonical_boundaries)
    {
        for v in check_canonical_seastar_boundaries(&registry) {
            blockers.push(
                GateBlocker::policy(v.code.clone(), v.message.clone())
                    .with_boundary(v.boundary_id.clone().unwrap_or_default()),
            );
            boundary_violations.push(v);
        }
    }

    // 4. Phase 1 replay verification of optional clean/incremental replay bundles (Exit 2 on tamper/integrity!).
    if req.profile_reports.is_some()
        && (req.clean_reference_bundle.is_some() ^ req.incremental_bundle.is_some())
    {
        return Err(GateError::InvalidInput(
            "when `profile_reports` is supplied alongside replay bundles, BOTH `clean_reference_bundle` and `incremental_bundle` must be provided for Phase 2 equivalence verification"
                .to_string(),
        ));
    }

    let mut clean_manifest: Option<BundleManifest> = None;
    let mut inc_manifest: Option<BundleManifest> = None;
    let mut seen_revisions: Vec<String> = Vec::new();
    let mut seen_cfg_fps: BTreeMap<String, String> = BTreeMap::new(); // fp -> first profile_id
    let mut bundle_cfg_fp_by_pid: BTreeMap<String, String> = BTreeMap::new(); // pid -> expected fp from bundles
    let mut any_dirty = req.top_level_source_dirty;

    let mut record_revision = |rev: Option<&str>, label: &str| -> Result<(), GateError> {
        if let Some(r) = rev.map(str::trim).filter(|s| !s.is_empty()) {
            if !seen_revisions.iter().any(|x| x == r) {
                seen_revisions.push(r.to_string());
                if seen_revisions.len() > 1 {
                    return Err(GateError::Integrity(format!(
                        "conflicting source_revision across gate inputs at {label}: {}",
                        seen_revisions.join(" vs ")
                    )));
                }
            }
        }
        Ok(())
    };

    record_revision(req.top_level_source_revision.as_deref(), "request")?;
    if let Some(ref cov) = rust_coverage {
        record_revision(cov.source_revision.as_deref(), "rust_coverage_report")?;
        if cov.source_dirty == Some(true) {
            any_dirty = true;
        }
    }

    let replay_opts = ReplayOptions {
        verify_against_source: Some(req.repo_root.clone()),
        contracts_dir: req.contracts_dir.clone(),
        strict: true,
        expected_toolkit_digest: None,
        include_dirs: req.source_roots.clone(),
    };

    if let Some(ref clean_path) = req.clean_reference_bundle {
        let (_, manifest) = replay_bundle_with_manifest(clean_path, &replay_opts)?;
        if manifest.targets.iter().any(|t| t.cache_hit) {
            return Err(GateError::Integrity(
                "clean reference contains cached proof results".to_string(),
            ));
        }
        if manifest.proof_scope != ProofScope::Full {
            return Err(GateError::Integrity(format!(
                "clean_reference_bundle must have proof_scope `full` for coverage gating (got `{}`)",
                manifest.proof_scope
            )));
        }
        if manifest.boundary_registry_sha256 != reg_sha {
            return Err(GateError::Integrity(format!(
                "clean_reference_bundle boundary_registry_sha256 `{}` disagrees with live registry `{reg_sha}`",
                manifest.boundary_registry_sha256
            )));
        }
        record_revision(
            manifest.source_revision.as_deref(),
            "clean_reference_bundle",
        )?;
        if manifest.source_dirty {
            any_dirty = true;
        }
        for (pid, pcfg) in &manifest.profiles {
            if let Some(fp) = validate_profile_configuration(
                pid,
                declared_map.get(pid),
                Some(&pcfg.configuration),
                Some(&pcfg.configuration_fingerprint),
                pcfg.std.as_deref(),
                pcfg.mode.as_deref(),
                true,
                "clean_reference_bundle",
            )? {
                if let Some(prev) = seen_cfg_fps.insert(fp.clone(), pid.clone()) {
                    if prev != *pid {
                        return Err(GateError::Integrity(format!(
                            "cross-profile configuration collision in clean_reference_bundle: `{prev}` and `{pid}` share `{fp}`"
                        )));
                    }
                }
                if let Some(prev_fp) = bundle_cfg_fp_by_pid.insert(pid.clone(), fp.clone()) {
                    if prev_fp != fp {
                        return Err(GateError::Integrity(format!(
                            "clean_reference_bundle configuration_fingerprint mismatch for profile `{pid}`"
                        )));
                    }
                }
            }
        }
        clean_manifest = Some(manifest);
    }

    if let Some(ref inc_path) = req.incremental_bundle {
        let (_, manifest) = replay_bundle_with_manifest(inc_path, &replay_opts)?;
        if manifest.proof_scope != ProofScope::Full {
            return Err(GateError::Integrity(format!(
                "incremental_bundle must have proof_scope `full` for coverage gating (got `{}`)",
                manifest.proof_scope
            )));
        }
        if manifest.boundary_registry_sha256 != reg_sha {
            return Err(GateError::Integrity(format!(
                "incremental_bundle boundary_registry_sha256 `{}` disagrees with live registry `{reg_sha}`",
                manifest.boundary_registry_sha256
            )));
        }
        record_revision(manifest.source_revision.as_deref(), "incremental_bundle")?;
        if manifest.source_dirty {
            any_dirty = true;
        }
        for (pid, pcfg) in &manifest.profiles {
            if let Some(fp) = validate_profile_configuration(
                pid,
                declared_map.get(pid),
                Some(&pcfg.configuration),
                Some(&pcfg.configuration_fingerprint),
                pcfg.std.as_deref(),
                pcfg.mode.as_deref(),
                true,
                "incremental_bundle",
            )? {
                if let Some(prev) = seen_cfg_fps.insert(fp.clone(), pid.clone()) {
                    if prev != *pid {
                        return Err(GateError::Integrity(format!(
                            "cross-profile configuration collision in incremental_bundle: `{prev}` and `{pid}` share `{fp}`"
                        )));
                    }
                }
                if let Some(prev_fp) = bundle_cfg_fp_by_pid.insert(pid.clone(), fp.clone()) {
                    if prev_fp != fp {
                        return Err(GateError::Integrity(format!(
                            "incremental_bundle configuration_fingerprint for profile `{pid}` (`{fp}`) disagrees with clean_reference_bundle (`{prev_fp}`)"
                        )));
                    }
                }
            }
        }
        inc_manifest = Some(manifest);
    }

    // 5. Phase 2 clean-vs-incremental equivalence verification.
    let mut equivalence: Option<EquivalenceReport> = None;
    if let (Some(ref clean), Some(ref inc)) = (&clean_manifest, &inc_manifest) {
        if clean.bundle_sha256 == inc.bundle_sha256 {
            return Err(GateError::Integrity(
                "clean and incremental evidence must come from separate runs".into(),
            ));
        }
        let eq = compare_clean_and_incremental(clean, inc)?;
        if !eq.equivalent {
            for m in &eq.mismatches {
                let mut b = GateBlocker::policy(
                    "clean-incremental-disagreement",
                    format!(
                        "clean vs incremental mismatch on `{}`: clean={} vs incremental={}",
                        m.field, m.clean_value, m.incremental_value
                    ),
                );
                if let Some(ref pid) = m.profile_id {
                    b = b.with_profile(pid.clone());
                }
                if let Some(ref tid) = m.target_id {
                    b = b.with_target(tid.clone());
                }
                blockers.push(b);
            }
        }
        equivalence = Some(eq);
    }

    let has_replay_bundle = inc_manifest.is_some() || clean_manifest.is_some();
    let mut accepted_bundle_inputs = HashSet::new();
    // Enforce production AnTT proof inputs and reject canonical domain fixtures
    // across ALL repositories (C++ and Rust), not only Seastar.
    if let Some(bundle) = inc_manifest.as_ref().or(clean_manifest.as_ref()) {
        blockers.extend(check_bundle_proof_inputs(
            bundle,
            &mut accepted_bundle_inputs,
        )?);
    }

    // A Seastar summary alone is not evidence of a clean and incremental run.
    // Preserve the no-input inventory diagnostics for the bounded PR lane.
    if registry.kind == SEASTAR_REGISTRY_KIND {
        for (id, expected) in seastar_declared_profiles() {
            if !declared_map.get(&id).is_some_and(|p| {
                p.std == expected.std
                    && p.mode == expected.mode
                    && p.target_triple == expected.target_triple
            }) {
                blockers.push(
                    GateBlocker::incomplete(
                        "missing-seastar-profile",
                        format!("required Seastar profile `{id}` missing or redefined"),
                    )
                    .with_profile(id),
                );
            }
        }
        if equivalence.is_none()
            && (req.profile_reports.is_some() || clean_manifest.is_some() || inc_manifest.is_some())
        {
            blockers.push(GateBlocker::incomplete(
                "missing-replay-pair",
                "Seastar requires both clean and incremental full proof bundles",
            ));
        }
    }

    // 6. Assemble per-profile reports from explicit `profile_reports` and/or replay bundles.
    let mut reports_by_pid: BTreeMap<&str, ReportedProfile<'_>> = BTreeMap::new();
    if let Some(ref explicit_reports) = req.profile_reports {
        let replay = inc_manifest.as_ref().map(|bundle| {
            (
                bundle,
                ReplayTargets::new(&bundle.targets, explicit_reports.len()),
            )
        });
        for pr in explicit_reports {
            if pr.id.trim().is_empty() {
                return Err(GateError::InvalidInput(
                    "profile report id must be non-empty".to_string(),
                ));
            }
            if !matches!(pr.status.as_str(), "checked" | "inventoried" | "unexamined") {
                return Err(GateError::InvalidInput(format!(
                    "profile_reports[{}].status must be one of `checked`, `inventoried`, or `unexamined` (got {:?})",
                    pr.id, pr.status
                )));
            }
            if reports_by_pid.contains_key(pr.id.as_str()) {
                return Err(GateError::InvalidInput(format!(
                    "duplicate profile report for `{}`",
                    pr.id
                )));
            }
            record_revision(
                pr.source_revision.as_deref(),
                &format!("profile_reports[{}]", pr.id),
            )?;
            if pr.source_dirty {
                any_dirty = true;
            }
            let require_cfg = pr.status == "checked";
            let fp = validate_profile_configuration(
                &pr.id,
                declared_map.get(&pr.id),
                pr.configuration.as_ref(),
                pr.configuration_fingerprint.as_deref(),
                pr.std.as_deref(),
                pr.mode.as_deref(),
                require_cfg,
                "profile_reports",
            )?;
            if let Some(ref fp_val) = fp {
                if let Some(prev) = seen_cfg_fps.insert(fp_val.clone(), pr.id.clone()) {
                    if prev != pr.id {
                        return Err(GateError::Integrity(format!(
                            "cross-profile self-certification rejected: distinct profiles `{prev}` and `{}` share configuration_fingerprint `{fp_val}`",
                            pr.id
                        )));
                    }
                }
                if let Some(bundle_fp) = bundle_cfg_fp_by_pid.get(&pr.id) {
                    if bundle_fp != fp_val {
                        return Err(GateError::Integrity(format!(
                            "profile `{}` configuration_fingerprint in profile_reports (`{fp_val}`) disagrees with replay bundle (`{bundle_fp}`)",
                            pr.id
                        )));
                    }
                }
            }
            // A caller-supplied summary cannot overwrite a replayed outcome,
            // omit its assumptions or add a claim absent from the bundle.
            if let Some((bundle, targets)) = &replay {
                let rows: BTreeMap<_, _> = targets
                    .for_profile(&pr.id)
                    .map(|t| (t.target_id.as_str(), t))
                    .collect();
                if bundle
                    .profiles
                    .get(&pr.id)
                    .is_none_or(|p| p.status != pr.status)
                    || rows.len() != pr.functions.len()
                    || pr.functions.iter().any(|f| {
                        !rows.get(f.target_id.as_str()).is_some_and(|t| {
                            t.qualified_name == f.qualified_name
                                && t.source_file == f.source_file
                                && t.annotation_status == f.annotation_status
                                && t.outcome == f.proof_status
                                && t.assumptions == f.assumptions
                                && f.progress.as_ref() == Some(&t.progress)
                        })
                    })
                {
                    blockers.push(
                        GateBlocker::policy(
                            "profile-replay-mismatch",
                            format!("profile `{}` does not match its replayed targets", pr.id),
                        )
                        .with_profile(pr.id.clone()),
                    );
                }
            }
            reports_by_pid.insert(
                &pr.id,
                ReportedProfile {
                    status: &pr.status,
                    configuration_fingerprint: fp,
                    unobserved_source_files: &pr.unobserved_source_files,
                    functions: pr
                        .functions
                        .iter()
                        .map(|f| ReportedTarget {
                            target_id: &f.target_id,
                            qualified_name: &f.qualified_name,
                            source_file: &f.source_file,
                            annotation_status: f.annotation_status,
                            proof_status: f.proof_status,
                            assumptions: &f.assumptions,
                            progress: f.progress.as_ref(),
                        })
                        .collect(),
                },
            );
        }
    } else if let Some(bundle) = inc_manifest.as_ref().or(clean_manifest.as_ref()) {
        // Derive per-profile inputs directly from the verified replay bundle.
        let replay = ReplayTargets::new(&bundle.targets, bundle.profiles.len());
        for (pid, pcfg) in &bundle.profiles {
            if !matches!(
                pcfg.status.as_str(),
                "checked" | "inventoried" | "unexamined"
            ) {
                return Err(GateError::InvalidInput(format!(
                    "replay bundle profile `{pid}` has invalid status {:?}",
                    pcfg.status
                )));
            }
            let functions = replay
                .for_profile(pid)
                .map(|t| ReportedTarget {
                    target_id: &t.target_id,
                    qualified_name: &t.qualified_name,
                    source_file: &t.source_file,
                    annotation_status: t.annotation_status,
                    proof_status: t.outcome,
                    assumptions: &t.assumptions,
                    progress: Some(&t.progress),
                })
                .collect();
            reports_by_pid.insert(
                pid,
                ReportedProfile {
                    status: &pcfg.status,
                    configuration_fingerprint: Some(pcfg.configuration_fingerprint.clone()),
                    unobserved_source_files: &[],
                    functions,
                },
            );
        }
    }

    if any_dirty && !req.allow_dirty {
        blockers.push(GateBlocker::incomplete(
            "dirty-working-tree",
            "inputs were generated from a dirty source tree (`source_dirty=true`)",
        ));
    }

    // 7. Enforce pending == 0 across all live targets (C++ sidecars or Rust coverage).
    if annotation_readiness.pending > 0 {
        let kind_label = if using_rust_inventory {
            "live Rust workspace definition(s) lack ready `#[contract(...)]` annotations"
        } else {
            "live sidecar target(s) still have `//@ status pending`"
        };
        blockers.push(GateBlocker::policy(
            "pending-annotations",
            format!("{} {kind_label}", annotation_readiness.pending),
        ));
    }

    // Fail closed if the repository has live Rust sources under `source_roots`
    // but neither C++ sidecars nor a verified `WorkspaceCoverageReport` was supplied.
    if expanded_entries == 0 && !using_rust_inventory {
        if has_live_rust_sources(&req.repo_root, &req.source_roots, &req.exclude_prefixes) {
            blockers.push(GateBlocker::incomplete(
                "missing-live-rust-inventory",
                "repository contains live `.rs` files under configured source_roots, but no verified Rust WorkspaceCoverageReport (--rust-coverage) was supplied; self-reported function subsets cannot establish whole-project completeness",
            ));
        } else {
            blockers.push(GateBlocker::incomplete(
                "missing-live-target-inventory",
                "repository has neither live C++ sidecar targets nor a verified Rust workspace coverage inventory; whole-project completeness cannot be established",
            ));
        }
    }

    // 8. Reconcile EVERY declared profile against ALL live sidecar targets for that profile.
    let mut examined_profiles = Vec::new();
    let mut unexamined_profiles = Vec::new();
    let mut profile_summaries = Vec::new();
    let mut all_boundary_audit_targets: Vec<Value> = Vec::new();
    let mut all_verdicts: HashSet<ProofStatus> = HashSet::new();
    // Explicit reports and replay bundles carry the same fingerprinted profile
    // configuration. A bundle remains authoritative if both forms are present.
    let mut inputs = BTreeMap::new();
    for report in req.profile_reports.iter().flatten() {
        if let Some(config) = &report.configuration {
            inputs.insert(report.id.as_str(), config);
        }
    }
    if let Some(bundle) = inc_manifest.as_ref().or(clean_manifest.as_ref()) {
        for (profile, config) in &bundle.profiles {
            inputs.insert(profile.as_str(), &config.configuration);
        }
    }
    for (&profile, config) in &inputs {
        if let Some(raw) = config.get("generated_functional_refutations") {
            let models: BTreeMap<String, contracts_verify::vc::ConcreteCounterexample> =
                serde_json::from_value(raw.clone())?;
            for (id, model) in models {
                all_verdicts.insert(ProofStatus::Violated);
                blockers.push(
                    GateBlocker::policy(
                        "generated-functional-refutation",
                        format!("{}: {}", model.vc_id, model.explanation),
                    )
                    .with_target(id)
                    .with_profile(profile),
                );
            }
        }
    }
    let mut any_assumptions = false;
    let mut unwind_allowed_count = 0usize;
    let mut public_api_unwind_count = 0usize;
    let mut anti_masking_warning_count = 0usize;

    for pid in &declared_profiles {
        let live_targets = &live_by_profile[pid];
        let live_ready = live_targets
            .values()
            .filter(|t| t.status == AnnotationStatus::Ready)
            .count();
        let live_pending = live_targets.len() - live_ready;

        let Some(pr) = reports_by_pid.remove(pid.as_str()) else {
            unexamined_profiles.push(pid.clone());
            blockers.push(
                GateBlocker::incomplete(
                    "unexamined-profile",
                    format!("declared profile `{pid}` was not examined"),
                )
                .with_profile(pid.clone()),
            );
            profile_summaries.push(ProfileGateSummary {
                profile_id: pid.clone(),
                status: "unexamined".to_string(),
                configuration_fingerprint: None,
                live_expected_targets: live_targets.len(),
                ready_targets: live_ready,
                pending_targets: live_pending,
                checked_targets: 0,
                proved_pure_targets: 0,
                conditional_tcb_targets: 0,
                missing_live_targets: live_targets.len(),
                unobserved_source_files: Vec::new(),
                verdict_counts: BTreeMap::new(),
            });
            continue;
        };

        match pr.status {
            "unexamined" => {
                unexamined_profiles.push(pid.clone());
                blockers.push(
                    GateBlocker::incomplete(
                        "unexamined-profile",
                        format!("declared profile `{pid}` is marked `unexamined`"),
                    )
                    .with_profile(pid.clone()),
                );
            }
            "inventoried" => {
                examined_profiles.push(pid.clone());
                blockers.push(
                    GateBlocker::incomplete(
                        "profile-not-checked",
                        format!(
                            "declared profile `{pid}` has status `inventoried` (only `checked` profiles satisfy completeness)"
                        ),
                    )
                    .with_profile(pid.clone()),
                );
            }
            "checked" => {
                examined_profiles.push(pid.clone());
            }
            other => {
                return Err(GateError::InvalidInput(format!(
                    "declared profile `{pid}` has unsupported status {other:?}"
                )));
            }
        }

        if !pr.unobserved_source_files.is_empty() {
            blockers.push(
                GateBlocker::incomplete(
                    "unobserved-source-files",
                    format!(
                        "profile `{pid}` has {} unobserved source file(s): {}",
                        pr.unobserved_source_files.len(),
                        pr.unobserved_source_files
                            .iter()
                            .take(5)
                            .cloned()
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                )
                .with_profile(pid.clone()),
            );
        }

        // Index reported functions for this profile & reject duplicates.
        let mut reported_by_tid = BTreeMap::new();
        for f in &pr.functions {
            if reported_by_tid.insert(f.target_id, f).is_some() {
                return Err(GateError::Integrity(format!(
                    "duplicate target_id `{}` in profile `{pid}` report",
                    f.target_id
                )));
            }
            if let Some(prog) = f.progress {
                if let Err(e) = prog.validate() {
                    blockers.push(
                        GateBlocker::policy(
                            "progress-discharged-by-safety",
                            format!("profile `{pid}` target `{}`: {e}", f.target_id),
                        )
                        .with_profile(pid.clone())
                        .with_target(f.target_id),
                    );
                }
                if prog.outcome == ProofStatus::Proved
                    && !req
                        .live_rust
                        .as_ref()
                        .is_some_and(|live| live.proved_termination(pid, f.target_id))
                {
                    blockers.push(
                        GateBlocker::policy(
                            "unconditional-progress-proved",
                            format!(
                                "profile `{pid}` target `{}` claims unconditional progress.outcome=`proved`",
                                f.target_id
                            ),
                        )
                        .with_profile(pid.clone())
                        .with_target(f.target_id),
                    );
                }
            }
            if f.annotation_status == AnnotationStatus::Pending && f.proof_status.is_discharged() {
                blockers.push(
                    GateBlocker::policy(
                        "stage-conflation",
                        format!(
                            "profile `{pid}` target `{}` is `pending` but claims proof_status `{}`",
                            f.target_id, f.proof_status
                        ),
                    )
                    .with_profile(pid.clone())
                    .with_target(f.target_id),
                );
            }
            if f.proof_status == ProofStatus::Proved && !f.assumptions.is_empty() {
                blockers.push(
                    GateBlocker::policy(
                        "unconditional-proved-with-assumptions",
                        format!(
                            "profile `{pid}` target `{}` claims unconditional `proved` despite {} active assumption(s)",
                            f.target_id,
                            f.assumptions.len()
                        ),
                    )
                    .with_profile(pid.clone())
                    .with_target(f.target_id),
                );
            }
                    if !f.assumptions.is_empty() {
                any_assumptions = true;
            }
            if f.assumptions.iter().any(|a| {
                a == "mir-exits-unwind-cleanup-only" || a == "exits(unwind)"
            }) {
                unwind_allowed_count += 1;
            }
            if f.assumptions
                .iter()
                .any(|a| a == "public-api-unwind-cleanup-only")
            {
                public_api_unwind_count += 1;
            }
            if f.assumptions
                .iter()
                .any(|a| a == "anti-masking-warning" || a.starts_with("anti-masking-warning:"))
            {
                anti_masking_warning_count += 1;
            }
        }

        // Reconcile EVERY live target (C++ sidecar or Rust workspace definition)
        // against this examined profile.
        let mut missing_live = 0usize;
        let mut pending_live = 0usize;
        let mut checked_count = 0usize;
        let mut proved_pure_targets = 0usize;
        let mut conditional_tcb_targets = 0usize;
        let mut verdict_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut matched_reported_ids: HashSet<&str> = HashSet::new();

        for (tid, live_t) in live_targets {
            // Distinct rustc definitions can share a display path, including
            // impls for different versions of one dependency. Never reuse a
            // verdict across identities, even when the name matches exactly.
            let matched_rep = reported_by_tid.get(tid.as_str()).copied();
            match matched_rep {
                None => {
                    missing_live += 1;
                    if missing_live <= 20 {
                        let source_kind = if !using_rust_inventory {
                            "live sidecar target"
                        } else {
                            "live Rust definition"
                        };
                        blockers.push(
                            GateBlocker::policy(
                                "unchecked-covered-target",
                                format!(
                                    "{source_kind} `{}` ({}) in `{}` was omitted from profile `{pid}` report",
                                    live_t.qualified_name, tid, live_t.source_file
                                ),
                            )
                            .with_profile(pid.clone())
                            .with_target(tid.clone()),
                        );
                    }
                }
                Some(rep) => {
                    if using_rust_inventory {
                        matched_reported_ids.insert(rep.target_id);
                    }
                    if rep.qualified_name != live_t.qualified_name
                        || rep.source_file != &live_t.source_file
                    {
                        return Err(GateError::Integrity(format!(
                            "profile `{pid}` target `{tid}` identity mismatch: report has (`{}`, `{}`), live inventory has (`{}`, `{}`)",
                            rep.qualified_name,
                            rep.source_file,
                            live_t.qualified_name,
                            live_t.source_file
                        )));
                    }

                    // Live pending target overrides any stale ready claim in report!
                    if live_t.status == AnnotationStatus::Pending {
                        pending_live += 1;
                        if pending_live <= 20 {
                            blockers.push(
                                GateBlocker::policy(
                                    "pending-annotations",
                                    format!(
                                        "live target `{}` ({}) is `pending` in profile `{pid}`",
                                        live_t.qualified_name, tid
                                    ),
                                )
                                .with_profile(pid.clone())
                                .with_target(tid.clone()),
                            );
                        }
                    }
                    let rejected = has_replay_bundle
                        && rep.proof_status.is_discharged()
                        && !accepted_bundle_inputs.contains(&(pid.as_str(), rep.target_id));
                    let outcome = if rejected {
                        ProofStatus::Unproved
                    } else {
                        rep.proof_status
                    };
                    *verdict_counts.entry(outcome.to_string()).or_insert(0) += 1;
                    all_verdicts.insert(outcome);

                    let boundary_file = live_t.source_file.as_str();
                    let needs_boundary_match = req.boundary_report.is_none()
                        || matches!(outcome, ProofStatus::Proved | ProofStatus::AssumedBoundary);
                    let matched = if needs_boundary_match {
                        matcher.match_target(
                            std::slice::from_ref(&live_t.qualified_name),
                            &[boundary_file.to_string()],
                            None,
                            &req.repo_root,
                        )
                    } else {
                        Vec::new()
                    };

                    match outcome {
                        // The bundle proof-input validation above reports these failures by profile.
                        ProofStatus::Unproved if rejected => {}
                        ProofStatus::Proved => {
                            let matched_unverified_tcb =
                                matched.iter().find(|e| e.is_unverified_tcb());
                            let imported_sym =
                                imported_symbols_by_name.get(&live_t.qualified_name);
                            if let Some(sym) = imported_sym {
                                if !sym.residual_boundary_ids.is_empty()
                                    || sym.composed_verdict == ProofStatus::Conditional
                                {
                                    blockers.push(
                                        GateBlocker::policy(
                                            "dependency-residual-boundary-promotion",
                                            format!(
                                                "target `{}` ({}) in profile `{pid}` imports dependency symbol with residual boundaries {:?} and cannot claim `proved`",
                                                live_t.qualified_name, tid, sym.residual_boundary_ids
                                            ),
                                        )
                                        .with_profile(pid.clone())
                                        .with_target(tid.clone()),
                                    );
                                    continue;
                                }
                            }
                            if let Some(entry) = matched_unverified_tcb {
                                blockers.push(
                                    GateBlocker::policy(
                                        "unverified-tcb-proved-promotion",
                                        format!(
                                            "target `{}` ({}) in profile `{pid}` matches unverified-tcb boundary `{}` and cannot claim `proved`",
                                            live_t.qualified_name, tid, entry.id
                                        ),
                                    )
                                    .with_profile(pid.clone())
                                    .with_target(tid.clone())
                                    .with_boundary(entry.id.clone()),
                                );
                            } else if let Some(entry) = matched.first() {
                                blockers.push(
                                    GateBlocker::policy(
                                        "boundary-proved-promotion",
                                        format!(
                                            "target `{}` ({}) in profile `{pid}` matches cataloged boundary `{}` and cannot claim `proved`",
                                            live_t.qualified_name, tid, entry.id
                                        ),
                                    )
                                    .with_profile(pid.clone())
                                    .with_target(tid.clone())
                                    .with_boundary(entry.id.clone()),
                                );
                            } else {
                                checked_count += 1;
                                if rep.assumptions.is_empty() {
                                    proved_pure_targets += 1;
                                }
                            }
                        }
                        ProofStatus::Conditional => {
                            checked_count += 1;
                            conditional_tcb_targets += 1;
                        }
                        ProofStatus::NonCallable | ProofStatus::InterfaceContract => {
                            checked_count += 1;
                        }
                        ProofStatus::AssumedBoundary => {
                            if matched.is_empty() || rep.assumptions.is_empty() {
                                blockers.push(
                                    GateBlocker::policy(
                                        "unregistered-assumed-boundary",
                                        format!(
                                            "target `{}` ({}) in profile `{pid}` claims `assumed-boundary` without a matched #219 boundary and explicit assumptions",
                                            live_t.qualified_name, tid
                                        ),
                                    )
                                    .with_profile(pid.clone())
                                    .with_target(tid.clone()),
                                );
                            } else {
                                checked_count += 1;
                            }
                        }
                        ProofStatus::Unproved
                        | ProofStatus::Violated
                        | ProofStatus::Unsupported
                        | ProofStatus::ToolError => {
                            blockers.push(
                                GateBlocker::policy(
                                    "proof-not-passing",
                                    format!(
                                        "target `{}` ({}) in profile `{pid}` has non-passing proof_status `{}`",
                                        live_t.qualified_name, tid, rep.proof_status
                                    ),
                                )
                                .with_profile(pid.clone())
                                .with_target(tid.clone()),
                            );
                        }
                    }

                    // Only the generated audit needs these rows, including targets
                    // with no reported assumptions. Explicit reports are evaluated below.
                    if req.boundary_report.is_some() {
                        continue;
                    }
                    if !matched.is_empty() {
                        let mut req_assumption_meta: BTreeMap<&str, (&str, &str)> = BTreeMap::new();
                        for entry in &matched {
                            for ra in &entry.required_assumptions {
                                req_assumption_meta.insert(
                                    ra.id.as_str(),
                                    (ra.category.as_str(), ra.description.as_str()),
                                );
                            }
                        }
                        let assumption_objs: Vec<Value> = rep
                            .assumptions
                            .iter()
                            .map(|a| {
                                let (cat, desc) = req_assumption_meta
                                    .get(a.as_str())
                                    .copied()
                                    .unwrap_or(("unrecognized", "Reported assumption"));
                                json!({
                                    "id": a,
                                    "category": cat,
                                    "description": desc,
                                })
                            })
                            .collect();

                        all_boundary_audit_targets.push(json!({
                            "target": live_t.qualified_name,
                            "file": boundary_file,
                            "verdict": outcome.to_string(),
                            "assumptions": assumption_objs,
                            "progress": rep.progress.map(|p| json!({
                                "outcome": p.outcome.to_string(),
                                "discharged_by_safety": p.discharged_by_safety,
                                "premises": p.premises,
                            })).unwrap_or_else(|| json!({
                                "outcome": "unproved",
                                "discharged_by_safety": false,
                                "premises": ["safety verification never discharges progress"],
                            })),
                        }));
                    }
                }
            }
        }
        if missing_live > 20 {
            blockers.push(
                GateBlocker::policy(
                    "unchecked-covered-target",
                    format!(
                        "profile `{pid}` omitted {missing_live} total live target(s) (first 20 listed)"
                    ),
                )
                .with_profile(pid.clone()),
            );
        }
        if pending_live > 20 {
            blockers.push(
                GateBlocker::policy(
                    "pending-annotations",
                    format!(
                        "profile `{pid}` has {pending_live} total live pending target(s) (first 20 listed)"
                    ),
                )
                .with_profile(pid.clone()),
            );
        }

        // Reject reported targets that do not exist in the live Rust inventory
        // (prevents synthetic fixture/model IDs from inflating Rust proof counts).
        if using_rust_inventory {
            let mut unknown_count = 0usize;
            for rep in &pr.functions {
                if !matched_reported_ids.contains(rep.target_id) {
                    unknown_count += 1;
                    if unknown_count <= 20 {
                        blockers.push(
                            GateBlocker::policy(
                                "unknown-target-not-in-live-inventory",
                                format!(
                                    "reported target `{}` ({}) in profile `{pid}` does not match any live Rust workspace definition",
                                    rep.qualified_name, rep.target_id
                                ),
                            )
                            .with_profile(pid.clone())
                            .with_target(rep.target_id),
                        );
                    }
                }
            }
            if unknown_count > 20 {
                blockers.push(
                    GateBlocker::policy(
                        "unknown-target-not-in-live-inventory",
                        format!(
                            "profile `{pid}` reported {unknown_count} target(s) absent from the live Rust workspace inventory (first 20 listed)"
                        ),
                    )
                    .with_profile(pid.clone()),
                );
            }
        }

        profile_summaries.push(ProfileGateSummary {
            profile_id: pid.clone(),
            status: pr.status.to_owned(),
            configuration_fingerprint: pr.configuration_fingerprint,
            live_expected_targets: live_targets.len(),
            ready_targets: live_ready,
            pending_targets: live_pending,
            checked_targets: checked_count,
            proved_pure_targets,
            conditional_tcb_targets,
            missing_live_targets: missing_live,
            unobserved_source_files: pr.unobserved_source_files.to_vec(),
            verdict_counts,
        });
    }

    // 9. Evaluate the #219 boundary report using the prepared registry matcher.
    // Normalize `<repo>/` and `<workspace>/` path aliases in boundary report targets
    // so prefixed whole-file paths can never evade boundary matching.
    let mut effective_boundary_report = match &req.boundary_report {
        Some(val) => val.clone(),
        None => {
            let mut tpl = build_compliant_template(&registry, true);
            if let Some(obj) = tpl.as_object_mut() {
                obj.insert(
                    "targets".to_string(),
                    Value::Array(all_boundary_audit_targets),
                );
            }
            tpl
        }
    };
    normalize_boundary_report_path_aliases(&mut effective_boundary_report);

    let eval_rep = matcher.evaluate_report(
        &effective_boundary_report,
        &req.repo_root,
        req.validate_boundary_paths,
    )?;
    if !eval_rep.passed() {
        for v in eval_rep.violations {
            let mut b = GateBlocker::policy(format!("boundary/{}", v.code), v.message.clone());
            if let Some(ref bid) = v.boundary_id {
                b = b.with_boundary(bid.clone());
            }
            if let Some(ref tid) = v.target {
                b = b.with_target(tid.clone());
            }
            blockers.push(b);
            boundary_violations.push(v);
        }
    }

    let unverified_tcb_boundaries = registry.unverified_tcb_count();
    let specification_premises = registry.specification_premise_count();

    // Reject explicit claimed_verdict == Proved when unverified-tcb boundaries,
    // external assumptions, residual dependency boundaries, conditional targets,
    // or assumed-boundary targets exist.
    if req.claimed_verdict == Some(ProofStatus::Proved)
        && (unverified_tcb_boundaries > 0
            || has_residual_dependency_boundaries
            || any_assumptions
            || all_verdicts.contains(&ProofStatus::Conditional)
            || all_verdicts.contains(&ProofStatus::AssumedBoundary))
    {
        blockers.push(GateBlocker::policy(
            "unconditional-proved-forbidden",
            "claimed_verdict=`proved` is forbidden while active unverified-tcb boundaries, residual dependency boundaries, external assumptions, conditional targets, or assumed-boundary targets exist",
        ));
    }

    // 10. Budget evaluation (evaluated AFTER Phase 1 replay_bundle verification; fails closed if
    //     budget_check is requested without valid verified telemetry!).
    let effective_budget = if req.warm_replay {
        Some(no_change_budget(
            clean_manifest.as_ref().and_then(|m| m.telemetry.as_ref()),
            inc_manifest.as_ref().and_then(|m| m.telemetry.as_ref()),
            &req.budget_thresholds.clone().unwrap_or_default(),
        )?)
    } else if let Some(ref explicit_budget) = req.budget_evaluation {
        Some(explicit_budget.clone())
    } else if req.budget_check {
        let thresholds = req.budget_thresholds.clone().unwrap_or_default();
        let clean_telem = clean_manifest.as_ref().and_then(|m| m.telemetry.as_ref());
        let inc_telem = inc_manifest.as_ref().and_then(|m| m.telemetry.as_ref());
        match (clean_telem, inc_telem) {
            (Some(cold), inc_opt) => Some(evaluate_budgets(cold, None, inc_opt, &thresholds)?),
            (None, Some(inc)) => {
                if inc.cache_hits == 0 {
                    Some(evaluate_budgets(inc, None, None, &thresholds)?)
                } else {
                    Some(evaluate_incremental_only_budget(inc, &thresholds)?)
                }
            }
            (None, None) => {
                return Err(GateError::InvalidInput(
                    "budget_check requested, but no verified replay bundle telemetry was provided"
                        .to_string(),
                ));
            }
        }
    } else {
        None
    };

    if let Some(ref budget) = effective_budget {
        if !budget.passed {
            for v in &budget.violations {
                blockers.push(GateBlocker::policy("budget-violation", v.clone()));
            }
        }
    }

    if req.deny_unwind_in_public_api && public_api_unwind_count > 0 {
        blockers.push(GateBlocker::policy(
            "unwind-in-public-api",
            format!(
                "--deny-unwind-in-public-api rejected {public_api_unwind_count} public API target(s) relying on exits(unwind)"
            ),
        ));
    }
    if let Some(max_u) = req.max_unwind {
        if unwind_allowed_count > max_u {
            blockers.push(GateBlocker::policy(
                "max-unwind-exceeded",
                format!(
                    "--max-unwind {max_u} exceeded: observed {unwind_allowed_count} exits(unwind) target(s)"
                ),
            ));
        }
    }
    if req.deny_anti_masking && anti_masking_warning_count > 0 {
        blockers.push(GateBlocker::policy(
            "anti-masking-warnings",
            format!(
                "--deny-anti-masking rejected {anti_masking_warning_count} target(s) with anti-masking warnings"
            ),
        ));
    }

    let source_verdict = compute_gate_overall_verdict(
        &all_verdicts,
        unverified_tcb_boundaries > 0 || has_residual_dependency_boundaries,
        any_assumptions,
        !unexamined_profiles.is_empty(),
        annotation_readiness.pending > 0,
        !blockers.is_empty(),
    );
    let check_databases = || validate_expectation_databases(req, &inputs);
    check_databases()?;
    let expectations = crate::expectations::assess_inputs(
        &req.repo_root,
        &req.declared_profiles,
        req.expectation_baseline.as_deref(),
        crate::expectations::Stage::Verify,
        &req.expectation_databases,
        &req.expectation_flags,
        req.live_rust.as_ref().map(|live| &live.scalars),
    )
    .map_err(GateError::InvalidInput)?;
    check_databases()?;
    let profiles_complete = unexamined_profiles.is_empty()
        && annotation_readiness.pending == 0
        && profile_summaries
            .iter()
            .all(|p| p.unobserved_source_files.is_empty() && p.missing_live_targets == 0);
    let ReleaseDecision {
        overall_verdict, whole_project_complete, unconditional_proved, status, exit_code,
    } = release_decision(
        source_verdict,
        profiles_complete,
        req.claimed_verdict,
        expectations.conditional,
        &expectations.gaps,
        &mut blockers,
    );

    let proved_pure_targets: usize = profile_summaries.iter().map(|p| p.proved_pure_targets).sum();
    let conditional_tcb_targets: usize = profile_summaries
        .iter()
        .map(|p| p.conditional_tcb_targets)
        .sum();

    let boundary_audit = GateBoundaryAudit {
        registry_kind: registry.kind.clone(),
        registry_sha256: reg_sha,
        entry_count: registry.entries.len(),
        unverified_tcb_boundaries,
        specification_premises,
        passed: boundary_violations.is_empty(),
        violation_count: boundary_violations.len(),
        violations: boundary_violations,
    };

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "safety verification never discharges scheduler fairness, wakeup delivery, timer advancement, memory availability, or I/O liveness".to_string(),
        ],
    };

    let mut report = CoverageGateReport {
        rust_nested_bodies,
        rust_compiler_items,
        rust_interfaces: req
            .live_rust
            .as_ref()
            .map(|live| live.interfaces.clone())
            .unwrap_or_default(),
        expectations,
        source_verdict,
        schema_version: GATE_SCHEMA_VERSION,
        kind: GATE_REPORT_KIND.to_string(),
        status,
        exit_code,
        overall_verdict,
        unconditional_proved,
        whole_project_complete,
        proved_pure_targets,
        conditional_tcb_targets,
        unwind_allowed_count,
        public_api_unwind_count,
        anti_masking_warning_count,
        source_revision: seen_revisions.into_iter().next(),
        progress,
        annotation_readiness,
        boundary_audit,
        imported_dependencies,
        residual_dependency_boundaries,
        equivalence,
        budget: effective_budget,
        declared_profiles,
        examined_profiles,
        unexamined_profiles,
        profiles: profile_summaries,
        blockers,
        report_sha256: String::new(),
    };

    report.report_sha256 = canonical_json_sha256(&report).map_err(|err| match err {
        SchemaError::Json(source) => GateError::Json(source),
        other => GateError::Schema(other),
    })?;
    Ok(report)
}

struct ReleaseDecision {
    overall_verdict: ProofStatus,
    whole_project_complete: bool,
    unconditional_proved: bool,
    status: String,
    exit_code: i32,
}

/// Apply expectation policy after computing the independent source verdict.
/// A gap can block release but must never hide a violation or tool error.
fn release_decision(
    source: ProofStatus,
    profiles_complete: bool,
    claimed: Option<ProofStatus>,
    conditional: bool,
    gaps: &[String],
    blockers: &mut Vec<GateBlocker>,
) -> ReleaseDecision {
    if claimed == Some(ProofStatus::Proved) && conditional {
        blockers.push(GateBlocker::policy(
            "unconditional-proved-forbidden",
            "expectation assumptions or exclusions require a conditional verdict",
        ));
    }
    for gap in gaps {
        blockers.push(GateBlocker::incomplete("expectation-unsatisfied", gap));
    }
    let overall_verdict = match source {
        ProofStatus::Proved | ProofStatus::Conditional if !blockers.is_empty() || !profiles_complete => {
            ProofStatus::Unproved
        }
        ProofStatus::Proved if conditional => ProofStatus::Conditional,
        other => other,
    };
    let whole_project_complete = matches!(overall_verdict, ProofStatus::Proved | ProofStatus::Conditional);
    let unconditional_proved = overall_verdict == ProofStatus::Proved;
    let (status, exit_code) = if whole_project_complete {
        ("passed".to_string(), ExitCode::Pass.as_i32())
    } else if blockers.iter().all(|b| b.severity == "incomplete") {
        ("incomplete".to_string(), ExitCode::GateFailed.as_i32())
    } else {
        ("failed".to_string(), ExitCode::GateFailed.as_i32())
    };

    ReleaseDecision {
        overall_verdict, whole_project_complete, unconditional_proved, status, exit_code,
    }
}

#[test]
fn release_requires_complete_profiles_and_no_expectation_gaps() {
    use ProofStatus::{Conditional, Proved, Unproved, Violated};
    for (source, conditional, expected) in [
        (Proved, false, Proved),
        (Conditional, false, Conditional),
        (Proved, true, Conditional),
    ] {
        let decision = release_decision(source, true, None, conditional, &[], &mut vec![]);
        assert_eq!(decision.overall_verdict, expected);
        assert!(decision.whole_project_complete);
        assert_eq!(decision.unconditional_proved, expected == Proved);
        assert_eq!(decision.exit_code, 0);
        assert_eq!(decision.status, "passed");
    }
    let gap = ["pending review".to_owned()];
    for (source, complete, gaps, expected) in [
        (Proved, true, &gap[..], Unproved),
        (Conditional, false, &[][..], Unproved),
        (Violated, true, &gap[..], Violated),
    ] {
        let decision = release_decision(source, complete, None, false, gaps, &mut vec![]);
        assert_eq!(decision.overall_verdict, expected);
        assert!(!decision.whole_project_complete);
        assert!(!decision.unconditional_proved);
        assert_eq!(decision.exit_code, 1);
    }
    let overclaim = release_decision(Proved, true, Some(Proved), true, &[], &mut vec![]);
    assert_eq!(overclaim.status, "failed");
    assert_eq!(overclaim.exit_code, 1);
}

fn compute_gate_overall_verdict(
    verdicts: &HashSet<ProofStatus>,
    has_boundaries: bool,
    has_assumptions: bool,
    has_unexamined: bool,
    has_pending: bool,
    has_blockers: bool,
) -> ProofStatus {
    if verdicts.contains(&ProofStatus::ToolError) {
        return ProofStatus::ToolError;
    }
    if verdicts.contains(&ProofStatus::Violated) {
        return ProofStatus::Violated;
    }
    if verdicts.contains(&ProofStatus::Unsupported) {
        return ProofStatus::Unsupported;
    }
    if verdicts.is_empty()
        || verdicts.contains(&ProofStatus::Unproved)
        || has_unexamined
        || has_pending
    {
        return ProofStatus::Unproved;
    }
    if has_blockers {
        return ProofStatus::Unproved;
    }
    if has_boundaries
        || has_assumptions
        || verdicts.contains(&ProofStatus::Conditional)
        || verdicts.contains(&ProofStatus::AssumedBoundary)
    {
        return ProofStatus::Conditional;
    }
    ProofStatus::Proved
}

fn strip_repo_workspace_alias(raw: &str) -> Option<String> {
    let normalized = raw.trim().replace('\\', "/");
    for prefix in ["<repo>/", "<workspace>/"] {
        if let Some(rest) = normalized.strip_prefix(prefix) {
            return Some(rest.to_string());
        }
    }
    None
}

fn normalize_boundary_report_path_aliases(report: &mut Value) {
    let Some(targets) = report.get_mut("targets").and_then(Value::as_array_mut) else {
        return;
    };
    for target in targets {
        let Some(obj) = target.as_object_mut() else {
            continue;
        };
        for key in ["file", "source_file"] {
            if let Some(val) = obj.get_mut(key) {
                if let Some(stripped) = val.as_str().and_then(strip_repo_workspace_alias) {
                    *val = Value::String(stripped);
                }
            }
        }
        if let Some(src_obj) = obj.get_mut("source").and_then(Value::as_object_mut) {
            if let Some(val) = src_obj.get_mut("file") {
                if let Some(stripped) = val.as_str().and_then(strip_repo_workspace_alias) {
                    *val = Value::String(stripped);
                }
            }
        }
    }
}

fn no_change_budget(
    cold: Option<&contracts_incremental::PhaseTelemetry>,
    warm: Option<&contracts_incremental::PhaseTelemetry>,
    thresholds: &BudgetThresholds,
) -> Result<BudgetEvaluation, GateError> {
    let (Some(cold), Some(warm)) = (cold, warm) else {
        return Err(GateError::InvalidInput(
            "no-change replay requires both clean and warm telemetry".into(),
        ));
    };
    Ok(evaluate_budgets(cold, Some(warm), None, thresholds)?)
}

#[cfg(test)]
mod rust_source_tests {
    use super::*;

    #[test]
    fn standalone_gate_requires_the_database_that_produced_the_profile() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir(root.join("contracts")).unwrap();
        let inventory = serde_json::json!({"repository":"demo/project","expectations":[{
            "id":"check","behavior":"return positive","profiles":["dev"],
            "assumptions":[],"exclusions":[],"evidence":["spec.md"],"trigger":"x > 0",
            "property":"result > 0","require_executable":false,
            "binding":{"kind":"function","source":"sample.cc","sidecar":"sample.cc.contracts.hpp",
                       "target_id":"clang:sample"}
        }]});
        fs::write(root.join(contracts_schema::expectations::MANIFEST), inventory.to_string()).unwrap();
        let mut req = CoverageGateRequest::for_repo(root.to_owned());
        let db = root.join("compile_commands.json");
        let contents = r#"[{"file":"sample.cc","arguments":["clang++","-DFEATURE","sample.cc"]}]"#;
        fs::write(&db, contents).unwrap();
        let config = serde_json::json!({"compile_commands_sha256":sha256_bytes(contents.as_bytes())});
        let profiles = BTreeMap::from([("dev", &config)]);
        assert!(matches!(validate_expectation_databases(&req, &profiles), Err(GateError::InvalidInput(_))));
        let configured = serde_json::from_value(serde_json::json!({
            "compile_commands": "compile_commands.json"
        })).unwrap();
        req.declared_profiles.insert("dev".into(), configured);
        validate_expectation_databases(&req, &profiles).unwrap();
        let missing = serde_json::json!({});
        let no_digest = BTreeMap::from([("dev", &missing)]);
        assert!(matches!(validate_expectation_databases(&req, &no_digest), Err(GateError::Integrity(_))));
        req.expectation_databases.insert("dev".into(), db.clone());
        validate_expectation_databases(&req, &profiles).unwrap();
        fs::write(&db, contents.replace("-DFEATURE", "-UFEATURE")).unwrap();
        assert!(matches!(validate_expectation_databases(&req, &profiles), Err(GateError::Integrity(_))));
    }

    #[test]
    fn rust_source_detection_keeps_directory_and_exclusion_semantics() {
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path();
        let roots = ["src".to_string()];
        fs::create_dir_all(repo.join("src/core")).unwrap();
        fs::create_dir_all(repo.join("src/core2")).unwrap();
        fs::write(repo.join("src/core/lib.rs"), "").unwrap();
        fs::write(repo.join("src/core2/lib.rs.bak"), "").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("../core/lib.rs", repo.join("src/core2/link.rs")).unwrap();

        let excluded = ["src/core".to_string()];
        assert!(!has_live_rust_sources(repo, &roots, &excluded));
        fs::write(repo.join("src/core2/lib.rs"), "").unwrap();
        assert!(has_live_rust_sources(repo, &roots, &excluded));
    }
}

#[cfg(test)]
mod proof_input_tests {
    use super::*;
    use contracts_incremental::contracts_verify::{
        canonical_domain_target, emit_antt_project, VerificationDomain,
    };

    #[test]
    fn relabeling_a_domain_example_does_not_change_the_kernel_input() {
        let fixtures = domain_fixture_digests().unwrap();
        assert_eq!(
            bundle_proof_input_error(&BTreeMap::new(), &fixtures),
            Some("missing-antt-proof-input")
        );
        for &domain in VerificationDomain::ALL {
            let mut target = canonical_domain_target(domain);
            target.qualified_name = "seastar::gate::try_enter".into();
            target.source_file = "include/seastar/core/gate.hh".into();
            target.id = format!("clang:{}", "b".repeat(64));
            let project = emit_antt_project(&target).unwrap();
            let digest = contracts_schema::sha256_bytes(project.files["src/Lib.antt"].as_bytes());
            let inputs = BTreeMap::from([
                ("antt_lib_sha256".into(), json!(digest)),
                ("antt_receipt_sha256".into(), json!("b".repeat(64))),
            ]);
            assert_eq!(
                bundle_proof_input_error(&inputs, &fixtures),
                Some("domain-fixture-as-proof"),
                "{domain:?}"
            );
        }
    }
}

#[cfg(test)]
mod warm_budget_tests {
    use super::*;
    use contracts_incremental::PhaseTelemetry;

    #[test]
    fn no_change_replay_enforces_warm_limit_and_requires_both_runs() {
        let limits = BudgetThresholds {
            min_warm_cache_hit_rate: 0.85,
            ..BudgetThresholds::default()
        };
        let cold = PhaseTelemetry::from_measured(10.0, 512, 0, 100, false).unwrap();
        assert!(no_change_budget(Some(&cold), None, &limits).is_err());
        assert!(no_change_budget(None, Some(&cold), &limits).is_err());
        for (hits, expected) in [(80, false), (85, true)] {
            let warm = PhaseTelemetry::from_measured(1.0, 512, hits, 100 - hits, false).unwrap();
            let report = no_change_budget(Some(&cold), Some(&warm), &limits).unwrap();
            assert_eq!(report.passed, expected);
            assert_eq!(
                report.summary.warm_cache_hit_rate,
                Some(hits as f64 / 100.0)
            );
            assert_eq!(report.summary.incremental_cache_hit_rate, None);
            assert!(
                evaluate_budgets(&cold, None, Some(&warm), &limits)
                    .unwrap()
                    .passed
            );
        }
    }
}
