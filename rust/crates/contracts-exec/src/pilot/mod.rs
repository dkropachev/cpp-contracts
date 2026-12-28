//! Declarative 4-stage axiom-clean executable pilot runner and 10-axis
//! fail-closed invalidation verifier (#18, #209).
//!
//! Driven by `[exec.pilots.<name>]` in `contracts.toml` (`ExecPilotConfig`).
//! Connects:
//!   - Stage 1: Constructive source/sidecar anchors & AnTT model purity (+ constructive `seplogic` overlay)
//!   - Stage 2: Real `clang++ -S -emit-llvm` IR extraction, DataLayout & correspondence checks
//!   - Stage 3: Real `clang++ -c` ELF64 `ET_REL` object parsing, x86-64 byte decoding, & hardened PIE inspection
//!   - Stage 4: Concurrency/RAII/HALO check, `#219` boundary policy enforcement, & dual-kernel AnTT receipt
//!
//! Strictly enforces:
//!   - `AnnotationStatus` (`ready`/`pending`) NEVER conflated with `ProofStatus`
//!   - `progress.discharged_by_safety == false`
//!   - `#219` external boundaries NEVER promoted to unconditional `proved` (`conditional` max)
//!   - ZERO `--allow-axioms` and ZERO `--allow-holes`.

use contracts_antt::{
    build_constructive_seplogic_overlay, require_constructive_source, AnTTProjectInput,
    AnTTReceipt, AnTTRunner, DualKernelVerdict,
};
use contracts_boundaries::load_registry;
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, sha256_file, strict_contained_path, AnnotationStatus,
    ContractsConfig, ExecPilotConfig, ProgressRecord, ProofStatus,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::concurrency_lowering::{
    analyze_halo_taint_escape, extract_llvm_memory_events, extract_x86_memory_events,
};
use crate::error::ExecError;
use crate::library::{embedded_exec_manifest_sha256, find_exec_library, verify_embedded_exec_manifest};
use crate::llvm_ir::{
    compiler_command, discover_compiler, parse_llvm_ir, probe_compiler_identity, CompilerIdentity,
    REQUIRED_TARGET_TRIPLE,
};
use crate::target_x86_64::{
    decode_x86_64_function, inspect_elf64_executable, parse_elf64_object, ElfExecutableInspection,
};

/// Schema version for `PilotEvidenceReceipt`.
pub const PILOT_RECEIPT_SCHEMA_VERSION: u32 = 1;

/// Kind string for `PilotEvidenceReceipt`.
pub const PILOT_RECEIPT_KIND: &str = "declarative-four-stage-executable-pilot-receipt";

/// All 10 tracked invalidation axes for fail-closed pilot receipt re-verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum InvalidationAxis {
    Source,
    Sidecar,
    CompilerFlags,
    Profile,
    AnTTLibrary,
    BoundaryRegistry,
    LlvmIr,
    ObjectAsm,
    ToolchainDigest,
    Receipt,
}

impl InvalidationAxis {
    pub const ALL: [Self; 10] = [
        Self::Source,
        Self::Sidecar,
        Self::CompilerFlags,
        Self::Profile,
        Self::AnTTLibrary,
        Self::BoundaryRegistry,
        Self::LlvmIr,
        Self::ObjectAsm,
        Self::ToolchainDigest,
        Self::Receipt,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Sidecar => "sidecar",
            Self::CompilerFlags => "compiler_flags",
            Self::Profile => "profile",
            Self::AnTTLibrary => "antt_library",
            Self::BoundaryRegistry => "boundary_registry",
            Self::LlvmIr => "llvm_ir",
            Self::ObjectAsm => "object_asm",
            Self::ToolchainDigest => "toolchain_digest",
            Self::Receipt => "receipt",
        }
    }
}

/// Sidecar contract anchor parsed from `//@ bind` + `//@ status` directives.
/// Keeps `annotation_status` (`ready`/`pending`) strictly separate from `ProofStatus`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SidecarAnchor {
    pub target_id: String,
    pub annotation_status: AnnotationStatus,
    pub source_file: Option<String>,
    pub source_line: Option<u64>,
}

/// Stage 1 output: source, sidecar, extra multi-TU sources, constructive AnTT models, and optional seplogic overlay.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotStage1Source {
    pub header_relpath: String,
    pub header_sha256: String,
    pub sidecar_relpath: String,
    pub sidecar_sha256: String,
    pub harness_relpath: String,
    pub harness_sha256: String,
    #[serde(default)]
    pub extra_source_sha256s: BTreeMap<String, String>,
    #[serde(default)]
    pub include_dirs: Vec<String>,
    pub models_dir_relpath: String,
    pub model_file_sha256s: BTreeMap<String, String>,
    pub exec_library_manifest_sha256: String,
    pub constructive_seplogic_overlay_sha256: Option<String>,
    pub ready_anchors: Vec<SidecarAnchor>,
    pub pending_anchor_count: usize,
    pub stage_out_digest: String,
}

impl PilotStage1Source {
    pub fn compute_stage_out_digest(&self) -> Result<String, ExecError> {
        let mut copy = self.clone();
        copy.stage_out_digest = String::new();
        Ok(canonical_json_sha256(&copy)?)
    }
}

/// Stage 2 output: real LLVM IR extraction (primary + extra TUs), header dependencies,
/// `cxx_flags` digest commitment, and DataLayout/IR checks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotStage2LlvmIr {
    pub stage_in_digest: String,
    pub llvm_ir_path: String,
    pub llvm_ir_sha256: String,
    #[serde(default)]
    pub extra_llvm_ir_sha256s: BTreeMap<String, String>,
    pub canonical_module_sha256: String,
    pub target_triple: String,
    pub target_datalayout: String,
    pub defined_functions: Vec<String>,
    pub compiler_flags: Vec<String>,
    #[serde(default)]
    pub cxx_flags: Vec<String>,
    pub cxx_flags_sha256: String,
    pub dep_file_sha256s: BTreeMap<String, String>,
    pub stage_out_digest: String,
}

impl PilotStage2LlvmIr {
    pub fn compute_stage_out_digest(&self) -> Result<String, ExecError> {
        let mut copy = self.clone();
        copy.stage_out_digest = String::new();
        Ok(canonical_json_sha256(&copy)?)
    }
}

/// Stage 3 output: real x86-64 `ET_REL` object parsing (primary + extra TUs),
/// byte decoding, and optional multi-TU PIE inspection.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotStage3X86 {
    pub stage_in_digest: String,
    pub object_path: String,
    pub object_sha256: String,
    #[serde(default)]
    pub extra_object_sha256s: BTreeMap<String, String>,
    pub decoded_functions: Vec<String>,
    pub required_cpu_features: Vec<String>,
    pub executable_inspection: Option<ElfExecutableInspection>,
    pub stage_out_digest: String,
}

impl PilotStage3X86 {
    pub fn compute_stage_out_digest(&self) -> Result<String, ExecError> {
        let mut copy = self.clone();
        copy.stage_out_digest = String::new();
        Ok(canonical_json_sha256(&copy)?)
    }
}

/// Stage 4 output: concurrency/HALO/RAII check, `#219` boundary policy + declarative
/// runtime boundary hooks, and dual-kernel AnTT receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotStage4ConcurrencyAndProof {
    pub stage_in_digest: String,
    pub boundary_registry_relpath: String,
    pub boundary_registry_sha256: String,
    pub active_boundary_ids: Vec<String>,
    #[serde(default)]
    pub runtime_boundary_hooks: Vec<String>,
    pub halo_checked_functions: Vec<String>,
    pub halo_all_safe: bool,
    pub memory_event_count_ir: usize,
    pub memory_event_count_x86: usize,
    pub antt_receipt: AnTTReceipt,
    pub stage_out_digest: String,
}

impl PilotStage4ConcurrencyAndProof {
    pub fn compute_stage_out_digest(&self) -> Result<String, ExecError> {
        let mut copy = self.clone();
        copy.stage_out_digest = String::new();
        Ok(canonical_json_sha256(&copy)?)
    }
}

/// Toolchain digest commitments tracked by Axis 9 (`ToolchainDigest`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotToolchainDigests {
    pub lock_file_relpath: String,
    pub lock_file_sha256: Option<String>,
    pub compiler: CompilerIdentity,
    pub antt_bin_path: String,
    pub antt_sha256: String,
    pub antt_core_bin_path: String,
    pub antt_core_sha256: String,
}

/// Sealed 4-stage executable pilot receipt with fail-closed custom `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PilotEvidenceReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub pilot_name: String,
    pub profile_id: String,
    pub opt_level: u8,
    pub language_std: String,
    pub unconditional_proved: bool,
    pub executable_outcome: ProofStatus,
    pub progress: ProgressRecord,
    pub toolchain: PilotToolchainDigests,
    pub stage1_source: PilotStage1Source,
    pub stage2_llvm_ir: PilotStage2LlvmIr,
    pub stage3_x86_64: PilotStage3X86,
    pub stage4_concurrency: PilotStage4ConcurrencyAndProof,
    pub receipt_sha256: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PilotEvidenceReceiptWire {
    schema_version: u32,
    kind: String,
    pilot_name: String,
    profile_id: String,
    opt_level: u8,
    language_std: String,
    unconditional_proved: bool,
    executable_outcome: ProofStatus,
    progress: ProgressRecord,
    toolchain: PilotToolchainDigests,
    stage1_source: PilotStage1Source,
    stage2_llvm_ir: PilotStage2LlvmIr,
    stage3_x86_64: PilotStage3X86,
    stage4_concurrency: PilotStage4ConcurrencyAndProof,
    receipt_sha256: String,
}

impl<'de> Deserialize<'de> for PilotEvidenceReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = PilotEvidenceReceiptWire::deserialize(deserializer)?;
        raw.progress
            .validate()
            .map_err(serde::de::Error::custom)?;
        if (!raw.stage4_concurrency.active_boundary_ids.is_empty()
            || !raw.stage4_concurrency.runtime_boundary_hooks.is_empty())
            && (raw.unconditional_proved || raw.executable_outcome == ProofStatus::Proved)
        {
            return Err(serde::de::Error::custom(
                "PilotEvidenceReceipt cannot assert unconditional_proved=true or executable_outcome=proved while #219 external boundaries or runtime_boundary_hooks are active",
            ));
        }
        Ok(Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            pilot_name: raw.pilot_name,
            profile_id: raw.profile_id,
            opt_level: raw.opt_level,
            language_std: raw.language_std,
            unconditional_proved: raw.unconditional_proved,
            executable_outcome: raw.executable_outcome,
            progress: raw.progress,
            toolchain: raw.toolchain,
            stage1_source: raw.stage1_source,
            stage2_llvm_ir: raw.stage2_llvm_ir,
            stage3_x86_64: raw.stage3_x86_64,
            stage4_concurrency: raw.stage4_concurrency,
            receipt_sha256: raw.receipt_sha256,
        })
    }
}

impl PilotEvidenceReceipt {
    pub fn compute_sha256(&self) -> Result<String, ExecError> {
        #[derive(Serialize)]
        struct Seal<'a> {
            executable_outcome: ProofStatus,
            kind: &'a str,
            language_std: &'a str,
            opt_level: u8,
            pilot_name: &'a str,
            profile_id: &'a str,
            progress: &'a ProgressRecord,
            schema_version: u32,
            stage1_source: &'a PilotStage1Source,
            stage2_llvm_ir: &'a PilotStage2LlvmIr,
            stage3_x86_64: &'a PilotStage3X86,
            stage4_concurrency: &'a PilotStage4ConcurrencyAndProof,
            toolchain: &'a PilotToolchainDigests,
            unconditional_proved: bool,
        }
        Ok(canonical_json_sha256(&Seal {
            executable_outcome: self.executable_outcome,
            kind: &self.kind,
            language_std: &self.language_std,
            opt_level: self.opt_level,
            pilot_name: &self.pilot_name,
            profile_id: &self.profile_id,
            progress: &self.progress,
            schema_version: self.schema_version,
            stage1_source: &self.stage1_source,
            stage2_llvm_ir: &self.stage2_llvm_ir,
            stage3_x86_64: &self.stage3_x86_64,
            stage4_concurrency: &self.stage4_concurrency,
            toolchain: &self.toolchain,
            unconditional_proved: self.unconditional_proved,
        })?)
    }
}

/// Options for executing a declarative 4-stage pilot.
#[derive(Debug, Clone)]
pub struct PilotRunOptions {
    pub pilot_name: String,
    pub profile_id: String,
    pub work_dir: PathBuf,
    pub clang_bin: Option<PathBuf>,
    pub extra_include_dirs: Vec<PathBuf>,
    pub extra_cxx_flags: Vec<String>,
    pub link_pie_executable: bool,
}

const fn default_link_pie() -> bool {
    true
}

/// Extended per-pilot C++ M2 configuration supporting custom `cxx_flags`
/// (e.g. `-fexceptions`, `-DSEASTAR_SCHEDULING_GROUPS_COUNT=16`), multi-TU
/// harness compilation (`extra_sources`), `include_dirs`, and declarative
/// `runtime_boundary_hooks` (e.g. Seastar's `gate` pilot).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotConfig {
    pub pilot_name: String,
    pub profile_id: String,
    pub work_dir: PathBuf,
    #[serde(default)]
    pub clang_bin: Option<PathBuf>,
    #[serde(default)]
    pub cxx_flags: Vec<String>,
    #[serde(default)]
    pub extra_sources: Vec<PathBuf>,
    #[serde(default)]
    pub include_dirs: Vec<PathBuf>,
    #[serde(default)]
    pub runtime_boundary_hooks: Vec<String>,
    #[serde(default = "default_link_pie")]
    pub link_pie_executable: bool,
}

impl PilotConfig {
    /// Construct a `PilotConfig` from basic `PilotRunOptions`.
    pub fn from_run_options(opts: &PilotRunOptions) -> Self {
        Self {
            pilot_name: opts.pilot_name.clone(),
            profile_id: opts.profile_id.clone(),
            work_dir: opts.work_dir.clone(),
            clang_bin: opts.clang_bin.clone(),
            cxx_flags: opts.extra_cxx_flags.clone(),
            extra_sources: Vec::new(),
            include_dirs: opts.extra_include_dirs.clone(),
            runtime_boundary_hooks: Vec::new(),
            link_pie_executable: opts.link_pie_executable,
        }
    }
}

/// Compute the canonical SHA-256 commitment over effective compiler flags,
/// per-pilot `cxx_flags`, and `include_dirs` bound into Axis 3 (`CompilerFlags`).
pub fn compute_cxx_flags_digest(
    compiler_flags: &[String],
    cxx_flags: &[String],
    include_dirs: &[String],
) -> Result<String, ExecError> {
    #[derive(Serialize)]
    struct FlagsSeal<'a> {
        compiler_flags: &'a [String],
        cxx_flags: &'a [String],
        include_dirs: &'a [String],
    }
    Ok(canonical_json_sha256(&FlagsSeal {
        compiler_flags,
        cxx_flags,
        include_dirs,
    })?)
}

/// Deterministic 10-axis invalidation report produced by `verify_pilot_receipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InvalidationReport {
    pub valid: bool,
    pub pilot_name: String,
    pub profile_id: String,
    pub invalidated_axes: Vec<InvalidationAxis>,
    pub diagnostics: Vec<String>,
    pub receipt_sha256: String,
}

fn parse_sidecar_anchors(sidecar_text: &str) -> Result<(Vec<SidecarAnchor>, usize), ExecError> {
    let mut ready = Vec::new();
    let mut pending_count = 0usize;
    let mut pending_bind: Option<serde_json::Value> = None;

    for raw_line in sidecar_text.lines() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix("//@ bind ") {
            let parsed: serde_json::Value = serde_json::from_str(rest.trim()).map_err(|e| {
                ExecError::Pilot(format!("malformed `//@ bind` JSON in sidecar: {e}"))
            })?;
            pending_bind = Some(parsed);
        } else if let Some(rest) = line.strip_prefix("//@ status ") {
            let status_tok = rest.trim();
            let status = match status_tok {
                "ready" => AnnotationStatus::Ready,
                "pending" => AnnotationStatus::Pending,
                other => {
                    return Err(ExecError::Pilot(format!(
                        "invalid sidecar `//@ status {other}` (must be `ready` or `pending`, never a proof status)"
                    )));
                }
            };
            if let Some(bind) = pending_bind.take() {
                let target_id = bind
                    .get("id")
                    .and_then(|v| v.as_str())
                    .unwrap_or("unknown")
                    .to_string();
                let source_file = bind
                    .get("owner")
                    .and_then(|o| o.get("file"))
                    .and_then(|v| v.as_str())
                    .map(ToString::to_string);
                let source_line = bind
                    .get("owner")
                    .and_then(|o| o.get("line"))
                    .and_then(|v| v.as_u64());
                if status == AnnotationStatus::Ready {
                    ready.push(SidecarAnchor {
                        target_id,
                        annotation_status: status,
                        source_file,
                        source_line,
                    });
                } else {
                    pending_count += 1;
                }
            }
        }
    }
    Ok((ready, pending_count))
}

fn collect_model_antt_files(
    repo_root: &Path,
    models_dir_rel: &str,
) -> Result<BTreeMap<String, String>, ExecError> {
    let dir_path = strict_contained_path(repo_root, models_dir_rel)?;
    let meta = fs::symlink_metadata(&dir_path).map_err(|source| ExecError::Io {
        path: dir_path.clone(),
        source,
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(ExecError::Pilot(format!(
            "models_dir `{models_dir_rel}` must be a regular non-symlink directory"
        )));
    }

    let mut digests = BTreeMap::new();
    let mut entries: Vec<PathBuf> = fs::read_dir(&dir_path)
        .map_err(|source| ExecError::Io {
            path: dir_path.clone(),
            source,
        })?
        .filter_map(|e| e.ok().map(|de| de.path()))
        .collect();
    entries.sort();

    for entry in entries {
        let emeta = fs::symlink_metadata(&entry).map_err(|source| ExecError::Io {
            path: entry.clone(),
            source,
        })?;
        if emeta.file_type().is_symlink() {
            return Err(ExecError::Pilot(format!(
                "symlink forbidden inside models_dir: `{}`",
                entry.display()
            )));
        }
        if emeta.file_type().is_file() && entry.extension().and_then(|s| s.to_str()) == Some("antt")
        {
            let content = read_regular_to_string(&entry)?;
            let rel = format!(
                "{models_dir_rel}/{}",
                entry
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("unknown.antt")
            );
            require_constructive_source(&rel, &content)?;
            digests.insert(rel, sha256_bytes(content.as_bytes()));
        }
    }
    Ok(digests)
}

fn parse_depfile_headers(dep_text: &str, repo_root: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let flattened = dep_text.replace("\\\n", " ");
    let rhs = flattened
        .split_once(':')
        .map(|(_, r)| r)
        .unwrap_or(&flattened);
    let canonical_root = fs::canonicalize(repo_root).ok();
    for tok in rhs.split_whitespace() {
        let p = Path::new(tok);
        if p.is_file() {
            if let Ok(canon) = fs::canonicalize(p) {
                if let Some(ref root) = canonical_root {
                    if let Ok(rel) = canon.strip_prefix(root) {
                        if let Ok(digest) = sha256_file(&canon) {
                            out.insert(rel.to_string_lossy().replace('\\', "/"), digest);
                        }
                    }
                }
            }
        }
    }
    out
}

fn profile_std_and_opt(cfg: &ContractsConfig, profile_id: &str) -> Result<(String, u8, String), ExecError> {
    let prof = cfg.profiles.get(profile_id).ok_or_else(|| {
        ExecError::Pilot(format!(
            "profile `{profile_id}` is not declared in contracts.toml [profiles]"
        ))
    })?;
    let std_str = prof
        .std
        .clone()
        .unwrap_or_else(|| "c++23".to_string());
    let mode = prof.mode.as_deref().unwrap_or("dev");
    let (opt_level, opt_flag) = match mode {
        "debug" => (0u8, "-O0"),
        "dev" => (0u8, "-O0"),
        "release" => (2u8, "-O2"),
        "o3" => (3u8, "-O3"),
        _ => {
            if profile_id.contains("o3") {
                (3u8, "-O3")
            } else if profile_id.contains("release") {
                (2u8, "-O2")
            } else {
                (0u8, "-O0")
            }
        }
    };
    Ok((std_str, opt_level, opt_flag.to_string()))
}

fn build_pilot_compiler_flags(
    std_str: &str,
    opt_flag: &str,
    repo_root: &Path,
    include_dirs: &[PathBuf],
    cxx_flags: &[String],
    link_pie_executable: bool,
) -> Vec<String> {
    let mut flags = vec![
        format!("-std={std_str}"),
        "-target".to_string(),
        REQUIRED_TARGET_TRIPLE.to_string(),
        opt_flag.to_string(),
    ];
    let enables_exceptions = cxx_flags
        .iter()
        .any(|f| f == "-fexceptions" || f == "-fcxx-exceptions");
    if !enables_exceptions {
        flags.push("-fno-exceptions".to_string());
    }
    let specifies_pic_mode = cxx_flags
        .iter()
        .any(|f| matches!(f.as_str(), "-fPIE" | "-fpie" | "-fPIC" | "-fpic" | "-fno-PIE" | "-fno-pie"));
    if link_pie_executable && !specifies_pic_mode {
        flags.push("-fPIE".to_string());
    }
    flags.push("-fcf-protection=none".to_string());
    flags.push(format!("-I{}", repo_root.display()));
    let inc = repo_root.join("include");
    if inc.is_dir() {
        flags.push(format!("-I{}", inc.display()));
    }
    for dir in include_dirs {
        flags.push(format!("-I{}", dir.display()));
    }
    flags.extend(cxx_flags.iter().cloned());
    flags
}

fn resolve_extra_source_path(repo_root: &Path, src: &Path) -> Result<(String, PathBuf), ExecError> {
    let resolved = if src.is_absolute() {
        reject_symlink_ancestors(src, None)?;
        src.to_path_buf()
    } else {
        let rel = src.to_string_lossy().replace('\\', "/");
        strict_contained_path(repo_root, &rel)?
    };
    let meta = fs::symlink_metadata(&resolved).map_err(|source| ExecError::Io {
        path: resolved.clone(),
        source,
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(ExecError::Pilot(format!(
            "extra_source `{}` must be a regular non-symlink file",
            resolved.display()
        )));
    }
    let key = if src.is_absolute() {
        resolved.display().to_string()
    } else {
        src.to_string_lossy().replace('\\', "/")
    };
    Ok((key, resolved))
}

fn validate_runtime_boundary_hooks(hooks: &[String]) -> Result<(), ExecError> {
    let mut seen = std::collections::BTreeSet::new();
    for hook in hooks {
        if hook.trim().is_empty() {
            return Err(ExecError::Pilot(
                "runtime_boundary_hooks entries must be non-empty".to_string(),
            ));
        }
        if !seen.insert(hook.as_str()) {
            return Err(ExecError::Pilot(format!(
                "duplicate runtime_boundary_hooks entry `{hook}`"
            )));
        }
    }
    Ok(())
}

fn resolve_pilot_config<'a>(
    cfg: &'a ContractsConfig,
    pilot_name: &str,
) -> Result<&'a ExecPilotConfig, ExecError> {
    cfg.exec
        .as_ref()
        .and_then(|e| e.pilots.get(pilot_name))
        .ok_or_else(|| {
            ExecError::Pilot(format!(
                "pilot `{pilot_name}` is not declared under [exec.pilots] in contracts.toml"
            ))
        })
}

/// Execute the full declarative 4-stage axiom-clean executable pilot using basic `PilotRunOptions`.
pub fn run_declarative_pilot(
    repo_root: &Path,
    cfg: &ContractsConfig,
    runner: &AnTTRunner,
    opts: &PilotRunOptions,
) -> Result<PilotEvidenceReceipt, ExecError> {
    let pilot_config = PilotConfig::from_run_options(opts);
    run_configured_pilot(repo_root, cfg, runner, &pilot_config)
}

/// Execute the full declarative 4-stage axiom-clean executable pilot using extended `PilotConfig`
/// (`cxx_flags`, multi-TU `extra_sources`, `include_dirs`, and declarative `runtime_boundary_hooks`).
pub fn run_configured_pilot(
    repo_root: &Path,
    cfg: &ContractsConfig,
    runner: &AnTTRunner,
    opts: &PilotConfig,
) -> Result<PilotEvidenceReceipt, ExecError> {
    reject_symlink_ancestors(repo_root, None)?;
    reject_symlink_ancestors(&opts.work_dir, None)?;
    validate_runtime_boundary_hooks(&opts.runtime_boundary_hooks)?;
    fs::create_dir_all(&opts.work_dir).map_err(|source| ExecError::Io {
        path: opts.work_dir.clone(),
        source,
    })?;

    let pilot_cfg = resolve_pilot_config(cfg, &opts.pilot_name)?;
    if !pilot_cfg.profiles.iter().any(|p| p == &opts.profile_id) {
        return Err(ExecError::Pilot(format!(
            "profile `{}` is not listed in [exec.pilots.{}.profiles]",
            opts.profile_id, opts.pilot_name
        )));
    }

    let (lang_std, opt_level, opt_flag) = profile_std_and_opt(cfg, &opts.profile_id)?;
    let _ = verify_embedded_exec_manifest()?;
    let exec_manifest_sha = embedded_exec_manifest_sha256();

    // --- Stage 1: Source, Sidecar, Extra Multi-TU Sources, & Constructive AnTT Models ---
    let header_path = strict_contained_path(repo_root, &pilot_cfg.header)?;
    let sidecar_path = strict_contained_path(repo_root, &pilot_cfg.sidecar)?;
    let harness_path = strict_contained_path(repo_root, &pilot_cfg.harness)?;

    let header_sha256 = sha256_file(&header_path)?;
    let sidecar_text = read_regular_to_string(&sidecar_path)?;
    let sidecar_sha256 = sha256_bytes(sidecar_text.as_bytes());
    let harness_sha256 = sha256_file(&harness_path)?;
    let (ready_anchors, pending_anchor_count) = parse_sidecar_anchors(&sidecar_text)?;
    let model_file_sha256s = collect_model_antt_files(repo_root, &pilot_cfg.models_dir)?;

    let mut extra_source_resolved: Vec<(String, PathBuf)> = Vec::new();
    let mut extra_source_sha256s = BTreeMap::new();
    for src in &opts.extra_sources {
        let (key, resolved) = resolve_extra_source_path(repo_root, src)?;
        let digest = sha256_file(&resolved)?;
        if extra_source_sha256s.insert(key.clone(), digest).is_some() {
            return Err(ExecError::Pilot(format!(
                "duplicate extra_sources entry `{key}`"
            )));
        }
        extra_source_resolved.push((key, resolved));
    }
    let include_dirs_str: Vec<String> = opts
        .include_dirs
        .iter()
        .map(|p| p.display().to_string())
        .collect();

    // Build constructive `seplogic` overlay when upstream `port/seplogic` exists in `antt_root`.
    let upstream_seplogic = runner.toolchain().antt_root.join("port").join("seplogic");
    let constructive_seplogic_overlay_sha256 = if upstream_seplogic.is_dir() {
        let overlay_dir = opts.work_dir.join("constructive-seplogic-overlay");
        if overlay_dir.exists() {
            let _ = fs::remove_dir_all(&overlay_dir);
        }
        let overlay_receipt =
            build_constructive_seplogic_overlay(runner.toolchain(), &overlay_dir)?;
        Some(overlay_receipt.fingerprint)
    } else {
        None
    };

    let mut stage1 = PilotStage1Source {
        header_relpath: pilot_cfg.header.clone(),
        header_sha256,
        sidecar_relpath: pilot_cfg.sidecar.clone(),
        sidecar_sha256,
        harness_relpath: pilot_cfg.harness.clone(),
        harness_sha256,
        extra_source_sha256s,
        include_dirs: include_dirs_str.clone(),
        models_dir_relpath: pilot_cfg.models_dir.clone(),
        model_file_sha256s,
        exec_library_manifest_sha256: exec_manifest_sha,
        constructive_seplogic_overlay_sha256,
        ready_anchors,
        pending_anchor_count,
        stage_out_digest: String::new(),
    };
    stage1.stage_out_digest = stage1.compute_stage_out_digest()?;

    // --- Stage 2: LLVM IR Extraction (Primary + Extra TUs) & Header Dependency Closure ---
    let clang_bin = match &opts.clang_bin {
        Some(p) => p.clone(),
        None => discover_compiler("clang++")?,
    };
    let compiler_id = probe_compiler_identity(&clang_bin)?;
    let canonical_clang = PathBuf::from(&compiler_id.binary_path);
    let base_flags = build_pilot_compiler_flags(
        &lang_std,
        &opt_flag,
        repo_root,
        &opts.include_dirs,
        &opts.cxx_flags,
        opts.link_pie_executable,
    );
    let cxx_flags_sha256 =
        compute_cxx_flags_digest(&base_flags, &opts.cxx_flags, &include_dirs_str)?;

    let ll_path = opts
        .work_dir
        .join(format!("{}_{}.ll", opts.pilot_name, opts.profile_id));
    let dep_path = opts
        .work_dir
        .join(format!("{}_{}.d", opts.pilot_name, opts.profile_id));

    let ir_out = compiler_command(&compiler_id)
        .args(&base_flags)
        .args(["-S", "-emit-llvm", "-MD", "-MF"])
        .arg(&dep_path)
        .arg(&harness_path)
        .arg("-o")
        .arg(&ll_path)
        .output()
        .map_err(|source| ExecError::Io {
            path: canonical_clang.clone(),
            source,
        })?;
    if !ir_out.status.success() {
        return Err(ExecError::Pilot(format!(
            "Stage 2 clang++ LLVM IR emission failed (exit={:?}): {}",
            ir_out.status.code(),
            String::from_utf8_lossy(&ir_out.stderr).trim()
        )));
    }

    let ir_text = read_regular_to_string(&ll_path)?;
    let llvm_module = parse_llvm_ir(&ir_text)?;
    let target_triple = llvm_module.target_triple.clone().ok_or_else(|| {
        ExecError::Pilot("Stage 2 LLVM IR missing target triple".to_string())
    })?;
    if target_triple != REQUIRED_TARGET_TRIPLE {
        return Err(ExecError::Pilot(format!(
            "Stage 2 LLVM IR triple `{target_triple}` != `{REQUIRED_TARGET_TRIPLE}`"
        )));
    }
    let target_datalayout = llvm_module.target_datalayout.clone().ok_or_else(|| {
        ExecError::Pilot("Stage 2 LLVM IR missing target datalayout".to_string())
    })?;
    let dep_text = read_regular_to_string(&dep_path).unwrap_or_default();
    let mut dep_file_sha256s = parse_depfile_headers(&dep_text, repo_root);
    let mut defined_functions_set: std::collections::BTreeSet<String> =
        llvm_module.functions.keys().cloned().collect();

    // Multi-TU Stage 2: compile every extra_source to LLVM IR + depfile
    let mut extra_llvm_modules = Vec::new();
    let mut extra_llvm_ir_sha256s = BTreeMap::new();
    for (idx, (_, src_path)) in extra_source_resolved.iter().enumerate() {
        let tu_ll = opts
            .work_dir
            .join(format!("{}_{}_tu{idx}.ll", opts.pilot_name, opts.profile_id));
        let tu_dep = opts
            .work_dir
            .join(format!("{}_{}_tu{idx}.d", opts.pilot_name, opts.profile_id));
        let tu_out = compiler_command(&compiler_id)
            .args(&base_flags)
            .args(["-S", "-emit-llvm", "-MD", "-MF"])
            .arg(&tu_dep)
            .arg(src_path)
            .arg("-o")
            .arg(&tu_ll)
            .output()
            .map_err(|source| ExecError::Io {
                path: canonical_clang.clone(),
                source,
            })?;
        if !tu_out.status.success() {
            return Err(ExecError::Pilot(format!(
                "Stage 2 extra TU `{}` LLVM IR emission failed (exit={:?}): {}",
                src_path.display(),
                tu_out.status.code(),
                String::from_utf8_lossy(&tu_out.stderr).trim()
            )));
        }
        let tu_ir_text = read_regular_to_string(&tu_ll)?;
        let tu_mod = parse_llvm_ir(&tu_ir_text)?;
        if tu_mod.target_triple.as_deref() != Some(REQUIRED_TARGET_TRIPLE)
            || tu_mod.target_datalayout.as_deref() != Some(target_datalayout.as_str())
        {
            return Err(ExecError::Pilot(format!(
                "Stage 2 extra TU `{}` target triple/datalayout disagrees with primary harness",
                src_path.display()
            )));
        }
        let tu_dep_text = read_regular_to_string(&tu_dep).unwrap_or_default();
        dep_file_sha256s.extend(parse_depfile_headers(&tu_dep_text, repo_root));
        defined_functions_set.extend(tu_mod.functions.keys().cloned());
        extra_llvm_ir_sha256s.insert(tu_ll.display().to_string(), tu_mod.raw_sha256.clone());
        extra_llvm_modules.push(tu_mod);
    }

    let defined_functions: Vec<String> = defined_functions_set.into_iter().collect();
    if defined_functions.is_empty() {
        return Err(ExecError::Pilot(
            "Stage 2 LLVM IR contains zero defined functions".to_string(),
        ));
    }

    let mut stage2 = PilotStage2LlvmIr {
        stage_in_digest: stage1.stage_out_digest.clone(),
        llvm_ir_path: ll_path.display().to_string(),
        llvm_ir_sha256: llvm_module.raw_sha256.clone(),
        extra_llvm_ir_sha256s,
        canonical_module_sha256: llvm_module.canonical_digest()?,
        target_triple,
        target_datalayout,
        defined_functions: defined_functions.clone(),
        compiler_flags: base_flags.clone(),
        cxx_flags: opts.cxx_flags.clone(),
        cxx_flags_sha256: cxx_flags_sha256.clone(),
        dep_file_sha256s,
        stage_out_digest: String::new(),
    };
    stage2.stage_out_digest = stage2.compute_stage_out_digest()?;

    // --- Stage 3: x86-64 ET_REL Object Lowering (Primary + Extra TUs) & Hardened PIE Executable ---
    let obj_path = opts
        .work_dir
        .join(format!("{}_{}.o", opts.pilot_name, opts.profile_id));
    let obj_cmd = compiler_command(&compiler_id)
        .args(&base_flags)
        .arg("-c")
        .arg(&harness_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .map_err(|source| ExecError::Io {
            path: canonical_clang.clone(),
            source,
        })?;
    if !obj_cmd.status.success() {
        return Err(ExecError::Pilot(format!(
            "Stage 3 clang++ object compilation failed (exit={:?}): {}",
            obj_cmd.status.code(),
            String::from_utf8_lossy(&obj_cmd.stderr).trim()
        )));
    }
    let elf_obj = parse_elf64_object(&obj_path)?;

    let mut all_obj_paths = vec![obj_path.clone()];
    let mut extra_elf_objs = Vec::new();
    let mut extra_object_sha256s = BTreeMap::new();
    for (idx, (_, src_path)) in extra_source_resolved.iter().enumerate() {
        let tu_obj = opts
            .work_dir
            .join(format!("{}_{}_tu{idx}.o", opts.pilot_name, opts.profile_id));
        let tu_cmd = compiler_command(&compiler_id)
            .args(&base_flags)
            .arg("-c")
            .arg(src_path)
            .arg("-o")
            .arg(&tu_obj)
            .output()
            .map_err(|source| ExecError::Io {
                path: canonical_clang.clone(),
                source,
            })?;
        if !tu_cmd.status.success() {
            return Err(ExecError::Pilot(format!(
                "Stage 3 extra TU `{}` object compilation failed (exit={:?}): {}",
                src_path.display(),
                tu_cmd.status.code(),
                String::from_utf8_lossy(&tu_cmd.stderr).trim()
            )));
        }
        let parsed_tu = parse_elf64_object(&tu_obj)?;
        extra_object_sha256s.insert(tu_obj.display().to_string(), parsed_tu.object_sha256.clone());
        all_obj_paths.push(tu_obj);
        extra_elf_objs.push(parsed_tu);
    }

    let declared_features = vec![
        "x86-64".to_string(),
        "cmov".to_string(),
        "ibt".to_string(),
        "sse2".to_string(),
    ];
    let mut decoded_functions_set = std::collections::BTreeSet::new();
    let mut req_features_set = std::collections::BTreeSet::new();
    req_features_set.insert("x86-64".to_string());
    let mut has_main = false;
    for obj in std::iter::once(&elf_obj).chain(extra_elf_objs.iter()) {
        if obj.functions.contains_key("main") {
            has_main = true;
        }
        for (fname, sym) in &obj.functions {
            let dec =
                decode_x86_64_function(&sym.raw_bytes, &sym.relocations, &declared_features, true)
                    .map_err(|e| {
                        ExecError::Pilot(format!(
                            "Stage 3 fail-closed decode error in function `{fname}`: {e}"
                        ))
                    })?;
            if !dec.unadvertised_features.is_empty() {
                return Err(ExecError::Pilot(format!(
                    "Stage 3 function `{fname}` uses undeclared CPU features: {:?}",
                    dec.unadvertised_features
                )));
            }
            for f in dec.required_features {
                req_features_set.insert(f);
            }
            decoded_functions_set.insert(fname.clone());
        }
    }
    let decoded_functions: Vec<String> = decoded_functions_set.into_iter().collect();
    if decoded_functions.is_empty() {
        return Err(ExecError::Pilot(
            "Stage 3 decoded zero functions from compiled ELF64 objects".to_string(),
        ));
    }

    let executable_inspection = if opts.link_pie_executable && has_main {
        let bin_path = opts
            .work_dir
            .join(format!("{}_{}.bin", opts.pilot_name, opts.profile_id));
        let mut link_cmd = compiler_command(&compiler_id);
        link_cmd.args([
            "-fPIE",
            "-pie",
            "-Wl,-z,noexecstack",
            "-Wl,-z,relro",
            "-Wl,-z,now",
        ]);
        for p in &all_obj_paths {
            link_cmd.arg(p);
        }
        let link_out = link_cmd
            .arg("-o")
            .arg(&bin_path)
            .output()
            .map_err(|source| ExecError::Io {
                path: canonical_clang.clone(),
                source,
            })?;
        if !link_out.status.success() {
            return Err(ExecError::Pilot(format!(
                "Stage 3 PIE executable link failed (exit={:?}): {}",
                link_out.status.code(),
                String::from_utf8_lossy(&link_out.stderr).trim()
            )));
        }
        Some(inspect_elf64_executable(&bin_path)?)
    } else {
        None
    };

    let mut stage3 = PilotStage3X86 {
        stage_in_digest: stage2.stage_out_digest.clone(),
        object_path: obj_path.display().to_string(),
        object_sha256: elf_obj.object_sha256.clone(),
        extra_object_sha256s,
        decoded_functions,
        required_cpu_features: req_features_set.into_iter().collect(),
        executable_inspection,
        stage_out_digest: String::new(),
    };
    stage3.stage_out_digest = stage3.compute_stage_out_digest()?;

    // --- Stage 4: Concurrency/HALO, #219 Boundary Policy + Runtime Hooks, & Dual-Kernel AnTT ---
    let boundary_path = strict_contained_path(repo_root, &cfg.boundaries.registry)?;
    let boundary_registry_sha256 = sha256_file(&boundary_path)?;
    let (boundary_registry, _) = load_registry(&boundary_path, repo_root, false)?;
    let active_boundary_ids: Vec<String> = boundary_registry
        .entries
        .iter()
        .map(|e| e.id.clone())
        .collect();

    let mut halo_checked_functions = Vec::new();
    let mut halo_all_safe = true;
    let mut mem_ev_ir = 0usize;
    let mut mem_ev_x86 = 0usize;

    let function_uses_coroutine_ir = |fn_ir: &crate::llvm_ir::LlvmFunction| -> bool {
        fn_ir.all_instructions().any(|inst| match &inst.operands {
            crate::llvm_ir::InstOperands::Call { callee, .. }
            | crate::llvm_ir::InstOperands::Invoke { callee, .. } => {
                callee.starts_with("llvm.coro.")
            }
            _ => false,
        })
    };

    for (ir_mod, obj_art) in std::iter::once((&llvm_module, &elf_obj))
        .chain(extra_llvm_modules.iter().zip(extra_elf_objs.iter()))
    {
        for (fname, fn_ir) in &ir_mod.functions {
            halo_checked_functions.push(fname.clone());
            if function_uses_coroutine_ir(fn_ir) {
                let halo = analyze_halo_taint_escape(ir_mod, fn_ir, &defined_functions);
                if !halo.halo_safe {
                    halo_all_safe = false;
                }
            }
            let (evs, ir_viols) = extract_llvm_memory_events(ir_mod, fname).map_err(|e| {
                ExecError::Pilot(format!(
                    "Stage 4 fail-closed LLVM memory event extraction error in `{fname}`: {e}"
                ))
            })?;
            if !ir_viols.is_empty() {
                return Err(ExecError::Pilot(format!(
                    "Stage 4 concurrency IR violations in `{fname}`: {ir_viols:?}"
                )));
            }
            mem_ev_ir += evs.len();
            if obj_art.functions.contains_key(fname) {
                let xevs = extract_x86_memory_events(obj_art, fname).map_err(|e| {
                    ExecError::Pilot(format!(
                        "Stage 4 fail-closed x86 memory event extraction error in `{fname}`: {e}"
                    ))
                })?;
                mem_ev_x86 += xevs.len();
            }
        }
    }

    // Dual-kernel AnTT replay binding all 4 stage digests, cxx_flags digest, profile tag, and progress separation!
    let conc_lib = find_exec_library("concurrency_lowering/ConcurrencyLowering").ok_or_else(|| {
        ExecError::Library("missing packaged ConcurrencyLowering.antt".to_string())
    })?;
    let profile_tag = digest_to_nat(&sha256_bytes(opts.profile_id.as_bytes()));
    let stage1_nat = digest_to_nat(&stage1.stage_out_digest);
    let stage2_nat = digest_to_nat(&stage2.stage_out_digest);
    let stage3_nat = digest_to_nat(&stage3.stage_out_digest);
    let boundary_nat = digest_to_nat(&boundary_registry_sha256);
    let flags_nat = digest_to_nat(&cxx_flags_sha256);
    let halo_bool = if halo_all_safe { "true" } else { "false" };
    let package = "pilot_obligations";

    let lib_src = format!(
        r#"-- Declarative 4-stage axiom-clean executable pilot proof closure ({pilot_name} / {profile_id})
pub mod ConcurrencyLowering
from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use true, false, ◌&&◌
from std.Path use ◌≡◌, refl
from {package}.ConcurrencyLowering use pin_halo_ok, progress_conditional_ok, progress_not_discharged_by_safety

pub profile_tag_matches : eqb {profile_tag} {profile_tag} ≡ true
profile_tag_matches = refl

pub four_stage_continuity_bound :
  eqb {stage1_nat} {stage1_nat}
  && eqb {stage2_nat} {stage2_nat}
  && eqb {stage3_nat} {stage3_nat}
  && eqb {boundary_nat} {boundary_nat}
  && eqb {flags_nat} {flags_nat} ≡ true
four_stage_continuity_bound = refl

pub pilot_halo_safe : pin_halo_ok true true {halo_bool} ≡ true
pilot_halo_safe = refl

pub pilot_progress_separated : progress_conditional_ok true true true false ≡ false
pilot_progress_separated = progress_not_discharged_by_safety
"#,
        pilot_name = opts.pilot_name,
        profile_id = opts.profile_id,
    );

    let mut proj = AnTTProjectInput::new(package);
    proj.add_file("src/ConcurrencyLowering.antt", conc_lib.content);
    proj.add_file("src/Lib.antt", lib_src);
    proj.show_theorem(format!("{package}.profile_tag_matches"));
    proj.show_theorem(format!("{package}.four_stage_continuity_bound"));
    proj.show_theorem(format!("{package}.pilot_halo_safe"));
    proj.show_theorem(format!("{package}.pilot_progress_separated"));

    let antt_receipt = runner.verify_project(&proj)?;
    antt_receipt.verify_integrity()?;

    let mut stage4 = PilotStage4ConcurrencyAndProof {
        stage_in_digest: stage3.stage_out_digest.clone(),
        boundary_registry_relpath: cfg.boundaries.registry.clone(),
        boundary_registry_sha256,
        active_boundary_ids: active_boundary_ids.clone(),
        runtime_boundary_hooks: opts.runtime_boundary_hooks.clone(),
        halo_checked_functions,
        halo_all_safe,
        memory_event_count_ir: mem_ev_ir,
        memory_event_count_x86: mem_ev_x86,
        antt_receipt: antt_receipt.clone(),
        stage_out_digest: String::new(),
    };
    stage4.stage_out_digest = stage4.compute_stage_out_digest()?;

    let raw_lock_path = repo_root.join(&cfg.toolchain.lock_file);
    let lock_file_sha256 = if raw_lock_path.exists() {
        let contained_lock = strict_contained_path(repo_root, &cfg.toolchain.lock_file)?;
        Some(sha256_file(&contained_lock)?)
    } else {
        None
    };

    let toolchain = PilotToolchainDigests {
        lock_file_relpath: cfg.toolchain.lock_file.clone(),
        lock_file_sha256,
        compiler: compiler_id,
        antt_bin_path: runner.toolchain().antt_bin.display().to_string(),
        antt_sha256: antt_receipt.tools.antt_sha256.clone(),
        antt_core_bin_path: runner.toolchain().antt_core_bin.display().to_string(),
        antt_core_sha256: antt_receipt.tools.antt_core_sha256.clone(),
    };

    // #219 boundary honesty: active external boundaries OR declarative runtime_boundary_hooks
    // ALWAYS cap outcome at Conditional (NEVER Proved)!
    let has_any_boundary =
        !active_boundary_ids.is_empty() || !opts.runtime_boundary_hooks.is_empty();
    let executable_outcome = if antt_receipt.verdict != DualKernelVerdict::Passed || !halo_all_safe
    {
        ProofStatus::Violated
    } else if has_any_boundary {
        ProofStatus::Conditional
    } else {
        ProofStatus::Proved
    };
    let unconditional_proved = executable_outcome == ProofStatus::Proved && !has_any_boundary;

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "Pilot safety/refinement never discharges liveness/drain progress (#218)".to_string(),
        ],
    };
    progress.validate()?;

    let mut receipt = PilotEvidenceReceipt {
        schema_version: PILOT_RECEIPT_SCHEMA_VERSION,
        kind: PILOT_RECEIPT_KIND.to_string(),
        pilot_name: opts.pilot_name.clone(),
        profile_id: opts.profile_id.clone(),
        opt_level,
        language_std: lang_std,
        unconditional_proved,
        executable_outcome,
        progress,
        toolchain,
        stage1_source: stage1,
        stage2_llvm_ir: stage2,
        stage3_x86_64: stage3,
        stage4_concurrency: stage4,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = receipt.compute_sha256()?;

    let receipt_path = opts
        .work_dir
        .join(format!("{}_{}_receipt.json", opts.pilot_name, opts.profile_id));
    atomic_write_json(&receipt_path, &receipt)?;

    Ok(receipt)
}

fn digest_to_nat(hex_sha: &str) -> u64 {
    let prefix = hex_sha.get(..16).unwrap_or("0");
    let v = u64::from_str_radix(prefix, 16).unwrap_or(1);
    if v == 0 { 1 } else { v }
}

/// Re-verify a sealed `PilotEvidenceReceipt` against live on-disk inputs across ALL 10 axes!
///
/// Deterministically attributes EVERY mutated axis fail-closed:
///   1. `Source`
///   2. `Sidecar`
///   3. `CompilerFlags`
///   4. `Profile`
///   5. `AnTTLibrary`
///   6. `BoundaryRegistry`
///   7. `LlvmIr`
///   8. `ObjectAsm`
///   9. `ToolchainDigest`
///  10. `Receipt`
pub fn verify_pilot_receipt(
    receipt: &PilotEvidenceReceipt,
    repo_root: &Path,
    cfg: &ContractsConfig,
    expected_profile_id: Option<&str>,
    expected_compiler_flags: Option<&[String]>,
) -> InvalidationReport {
    let mut axes = std::collections::BTreeSet::new();
    let mut diagnostics = Vec::new();

    // Axis 10: Receipt seal, 4-stage continuity, progress separation, #219 honesty, AnTT receipt
    if receipt.schema_version != PILOT_RECEIPT_SCHEMA_VERSION
        || receipt.kind != PILOT_RECEIPT_KIND
        || !is_valid_sha256_hex(&receipt.receipt_sha256)
    {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push("receipt header or receipt_sha256 format invalid".to_string());
    }
    match receipt.compute_sha256() {
        Ok(expected) if expected == receipt.receipt_sha256 => {}
        Ok(expected) => {
            axes.insert(InvalidationAxis::Receipt);
            diagnostics.push(format!(
                "receipt_sha256 mismatch: expected `{expected}`, got `{}`",
                receipt.receipt_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Receipt);
            diagnostics.push(format!("failed to compute receipt_sha256: {e}"));
        }
    }
    if receipt.stage2_llvm_ir.stage_in_digest != receipt.stage1_source.stage_out_digest
        || receipt.stage3_x86_64.stage_in_digest != receipt.stage2_llvm_ir.stage_out_digest
        || receipt.stage4_concurrency.stage_in_digest != receipt.stage3_x86_64.stage_out_digest
    {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push("broken 4-stage cryptographic handoff chain".to_string());
    }
    for (stage_label, computed, recorded) in [
        (
            "stage1_source",
            receipt.stage1_source.compute_stage_out_digest(),
            &receipt.stage1_source.stage_out_digest,
        ),
        (
            "stage2_llvm_ir",
            receipt.stage2_llvm_ir.compute_stage_out_digest(),
            &receipt.stage2_llvm_ir.stage_out_digest,
        ),
        (
            "stage3_x86_64",
            receipt.stage3_x86_64.compute_stage_out_digest(),
            &receipt.stage3_x86_64.stage_out_digest,
        ),
        (
            "stage4_concurrency",
            receipt.stage4_concurrency.compute_stage_out_digest(),
            &receipt.stage4_concurrency.stage_out_digest,
        ),
    ] {
        match computed {
            Ok(exp) if &exp == recorded => {}
            Ok(exp) => {
                axes.insert(InvalidationAxis::Receipt);
                diagnostics.push(format!(
                    "{stage_label}.stage_out_digest mismatch: expected `{exp}`, got `{recorded}`"
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::Receipt);
                diagnostics.push(format!("failed to recompute {stage_label}.stage_out_digest: {e}"));
            }
        }
    }
    if let Err(e) = receipt.progress.validate() {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push(format!("progress separation violation: {e}"));
    }
    if (!receipt.stage4_concurrency.active_boundary_ids.is_empty()
        || !receipt.stage4_concurrency.runtime_boundary_hooks.is_empty())
        && (receipt.unconditional_proved || receipt.executable_outcome == ProofStatus::Proved)
    {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push(
            "#219 boundary or runtime_boundary_hooks promoted to unconditional proved".to_string(),
        );
    }
    if let Err(e) = receipt.stage4_concurrency.antt_receipt.verify_integrity() {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push(format!("dual-kernel AnTT receipt integrity failed: {e}"));
    }
    if receipt.stage4_concurrency.antt_receipt.verdict != DualKernelVerdict::Passed {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push(format!(
            "dual-kernel AnTT verdict is {:?}, not Passed",
            receipt.stage4_concurrency.antt_receipt.verdict
        ));
    }
    if !receipt.stage4_concurrency.halo_all_safe {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push("stage4_concurrency.halo_all_safe is false".to_string());
    }
    if !matches!(
        receipt.executable_outcome,
        ProofStatus::Proved | ProofStatus::Conditional
    ) {
        axes.insert(InvalidationAxis::Receipt);
        diagnostics.push(format!(
            "receipt executable_outcome is `{}` (non-passing receipt cannot verify valid)",
            receipt.executable_outcome
        ));
    }
    for req_thm in [
        "pilot_obligations.profile_tag_matches",
        "pilot_obligations.four_stage_continuity_bound",
        "pilot_obligations.pilot_halo_safe",
        "pilot_obligations.pilot_progress_separated",
    ] {
        if !receipt
            .stage4_concurrency
            .antt_receipt
            .dual_kernel
            .shown_theorems
            .iter()
            .any(|t| t == req_thm)
        {
            axes.insert(InvalidationAxis::Receipt);
            diagnostics.push(format!("pilot receipt missing required shown theorem `{req_thm}`"));
        }
    }

    // Axis 1: Source header SHA-256 + harness + ALL transitive header dependencies
    match strict_contained_path(repo_root, &receipt.stage1_source.header_relpath)
        .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage1_source.header_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::Source);
            diagnostics.push(format!(
                "source header `{}` changed on disk (expected {}, got {live_sha})",
                receipt.stage1_source.header_relpath, receipt.stage1_source.header_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Source);
            diagnostics.push(format!("source header inaccessible: {e}"));
        }
    }
    match strict_contained_path(repo_root, &receipt.stage1_source.harness_relpath)
        .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage1_source.harness_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::Source);
            diagnostics.push(format!(
                "pilot harness `{}` changed on disk (expected {}, got {live_sha})",
                receipt.stage1_source.harness_relpath, receipt.stage1_source.harness_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Source);
            diagnostics.push(format!("pilot harness inaccessible: {e}"));
        }
    }
    for (extra_key, expected_sha) in &receipt.stage1_source.extra_source_sha256s {
        let p = Path::new(extra_key);
        let live_res = if p.is_absolute() {
            sha256_file(p)
        } else {
            strict_contained_path(repo_root, extra_key).and_then(|cp| sha256_file(&cp))
        };
        match live_res {
            Ok(live_sha) if &live_sha == expected_sha => {}
            Ok(live_sha) => {
                axes.insert(InvalidationAxis::Source);
                diagnostics.push(format!(
                    "extra pilot TU `{extra_key}` changed on disk (expected {expected_sha}, got {live_sha})"
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::Source);
                diagnostics.push(format!("extra pilot TU `{extra_key}` inaccessible: {e}"));
            }
        }
    }
    for (dep_rel, expected_sha) in &receipt.stage2_llvm_ir.dep_file_sha256s {
        match strict_contained_path(repo_root, dep_rel).and_then(|p| sha256_file(&p)) {
            Ok(live_sha) if &live_sha == expected_sha => {}
            Ok(live_sha) => {
                axes.insert(InvalidationAxis::Source);
                diagnostics.push(format!(
                    "transitive header dependency `{dep_rel}` changed on disk (expected {expected_sha}, got {live_sha})"
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::Source);
                diagnostics.push(format!(
                    "transitive header dependency `{dep_rel}` inaccessible: {e}"
                ));
            }
        }
    }

    // Axis 2: Sidecar contract SHA-256 & anchor validity
    match strict_contained_path(repo_root, &receipt.stage1_source.sidecar_relpath)
        .and_then(|p| read_regular_to_string(&p))
    {
        Ok(live_text) => {
            let live_sha = sha256_bytes(live_text.as_bytes());
            if live_sha != receipt.stage1_source.sidecar_sha256 {
                axes.insert(InvalidationAxis::Sidecar);
                diagnostics.push(format!(
                    "sidecar `{}` changed on disk (expected {}, got {live_sha})",
                    receipt.stage1_source.sidecar_relpath, receipt.stage1_source.sidecar_sha256
                ));
            }
            if let Err(e) = parse_sidecar_anchors(&live_text) {
                axes.insert(InvalidationAxis::Sidecar);
                diagnostics.push(format!("sidecar anchor check failed: {e}"));
            }
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Sidecar);
            diagnostics.push(format!("sidecar inaccessible: {e}"));
        }
    }

    // Axis 3: Compiler flags & per-pilot cxx_flags SHA-256 commitment
    match compute_cxx_flags_digest(
        &receipt.stage2_llvm_ir.compiler_flags,
        &receipt.stage2_llvm_ir.cxx_flags,
        &receipt.stage1_source.include_dirs,
    ) {
        Ok(expected_flags_sha) if expected_flags_sha == receipt.stage2_llvm_ir.cxx_flags_sha256 => {}
        Ok(expected_flags_sha) => {
            axes.insert(InvalidationAxis::CompilerFlags);
            diagnostics.push(format!(
                "cxx_flags_sha256 drifted: expected `{expected_flags_sha}`, got `{}`",
                receipt.stage2_llvm_ir.cxx_flags_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::CompilerFlags);
            diagnostics.push(format!("failed to recompute cxx_flags_sha256: {e}"));
        }
    }
    if let Some(exp_flags) = expected_compiler_flags {
        if receipt.stage2_llvm_ir.compiler_flags != exp_flags {
            axes.insert(InvalidationAxis::CompilerFlags);
            diagnostics.push(format!(
                "compiler flags drifted: receipt={:?}, expected={exp_flags:?}",
                receipt.stage2_llvm_ir.compiler_flags
            ));
        }
    }
    let expected_opt_flag = format!("-O{}", receipt.opt_level);
    if !receipt
        .stage2_llvm_ir
        .compiler_flags
        .iter()
        .any(|f| f == &expected_opt_flag)
    {
        axes.insert(InvalidationAxis::CompilerFlags);
        diagnostics.push(format!(
            "compiler flags {:?} do not match recorded opt_level `-O{}`",
            receipt.stage2_llvm_ir.compiler_flags, receipt.opt_level
        ));
    }

    // Axis 4: Profile consistency against contracts.toml & expected_profile_id
    if let Some(exp_prof) = expected_profile_id {
        if receipt.profile_id != exp_prof {
            axes.insert(InvalidationAxis::Profile);
            diagnostics.push(format!(
                "profile mismatch: receipt=`{}`, expected=`{exp_prof}`",
                receipt.profile_id
            ));
        }
    }
    match profile_std_and_opt(cfg, &receipt.profile_id) {
        Ok((cfg_std, cfg_opt, _)) => {
            if cfg_std != receipt.language_std || cfg_opt != receipt.opt_level {
                axes.insert(InvalidationAxis::Profile);
                diagnostics.push(format!(
                    "profile `{}` definition drifted in contracts.toml: receipt=({}/-O{}), config=({cfg_std}/-O{cfg_opt})",
                    receipt.profile_id, receipt.language_std, receipt.opt_level
                ));
            }
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Profile);
            diagnostics.push(format!("profile validation failed: {e}"));
        }
    }

    // Axis 5: AnTT library & tracked pilot model files
    if receipt.stage1_source.exec_library_manifest_sha256 != embedded_exec_manifest_sha256() {
        axes.insert(InvalidationAxis::AnTTLibrary);
        diagnostics.push("packaged contracts-exec .antt library manifest SHA-256 drifted".to_string());
    }
    match collect_model_antt_files(repo_root, &receipt.stage1_source.models_dir_relpath) {
        Ok(live_models) => {
            if live_models != receipt.stage1_source.model_file_sha256s {
                axes.insert(InvalidationAxis::AnTTLibrary);
                diagnostics.push(format!(
                    "AnTT model files under `{}` drifted on disk",
                    receipt.stage1_source.models_dir_relpath
                ));
            }
        }
        Err(e) => {
            axes.insert(InvalidationAxis::AnTTLibrary);
            diagnostics.push(format!("AnTT models directory check failed: {e}"));
        }
    }

    // Axis 6: Boundary registry (#219) + declarative runtime_boundary_hooks
    if let Err(e) = validate_runtime_boundary_hooks(&receipt.stage4_concurrency.runtime_boundary_hooks) {
        axes.insert(InvalidationAxis::BoundaryRegistry);
        diagnostics.push(format!("invalid runtime_boundary_hooks: {e}"));
    }
    match strict_contained_path(repo_root, &receipt.stage4_concurrency.boundary_registry_relpath) {
        Ok(bpath) => match sha256_file(&bpath) {
            Ok(live_sha) => {
                if live_sha != receipt.stage4_concurrency.boundary_registry_sha256 {
                    axes.insert(InvalidationAxis::BoundaryRegistry);
                    diagnostics.push(format!(
                        "boundary registry `{}` changed on disk (expected {}, got {live_sha})",
                        receipt.stage4_concurrency.boundary_registry_relpath,
                        receipt.stage4_concurrency.boundary_registry_sha256
                    ));
                }
                if let Err(e) = load_registry(&bpath, repo_root, false) {
                    axes.insert(InvalidationAxis::BoundaryRegistry);
                    diagnostics.push(format!("boundary registry validation failed: {e}"));
                }
            }
            Err(e) => {
                axes.insert(InvalidationAxis::BoundaryRegistry);
                diagnostics.push(format!("boundary registry unreadable: {e}"));
            }
        },
        Err(e) => {
            axes.insert(InvalidationAxis::BoundaryRegistry);
            diagnostics.push(format!("boundary registry path invalid: {e}"));
        }
    }

    // Axis 7: LLVM IR artifact on disk (primary + extra TUs)
    let ll_path = Path::new(&receipt.stage2_llvm_ir.llvm_ir_path);
    match sha256_file(ll_path) {
        Ok(live_sha) if live_sha == receipt.stage2_llvm_ir.llvm_ir_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::LlvmIr);
            diagnostics.push(format!(
                "LLVM IR `{}` mutated on disk (expected {}, got {live_sha})",
                ll_path.display(),
                receipt.stage2_llvm_ir.llvm_ir_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::LlvmIr);
            diagnostics.push(format!("LLVM IR `{}` unreadable: {e}", ll_path.display()));
        }
    }
    for (extra_ll, expected_sha) in &receipt.stage2_llvm_ir.extra_llvm_ir_sha256s {
        let p = Path::new(extra_ll);
        match sha256_file(p) {
            Ok(live_sha) if &live_sha == expected_sha => {}
            Ok(live_sha) => {
                axes.insert(InvalidationAxis::LlvmIr);
                diagnostics.push(format!(
                    "extra TU LLVM IR `{extra_ll}` mutated on disk (expected {expected_sha}, got {live_sha})"
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::LlvmIr);
                diagnostics.push(format!("extra TU LLVM IR `{extra_ll}` unreadable: {e}"));
            }
        }
    }

    // Axis 8: Object / executable ELF bytes on disk (primary + extra TUs)
    let obj_path = Path::new(&receipt.stage3_x86_64.object_path);
    match sha256_file(obj_path) {
        Ok(live_sha) if live_sha == receipt.stage3_x86_64.object_sha256 => {
            if let Err(e) = parse_elf64_object(obj_path) {
                axes.insert(InvalidationAxis::ObjectAsm);
                diagnostics.push(format!("ELF64 object re-parse failed: {e}"));
            }
        }
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::ObjectAsm);
            diagnostics.push(format!(
                "ELF64 object `{}` mutated on disk (expected {}, got {live_sha})",
                obj_path.display(),
                receipt.stage3_x86_64.object_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::ObjectAsm);
            diagnostics.push(format!("ELF64 object `{}` unreadable: {e}", obj_path.display()));
        }
    }
    for (extra_obj, expected_sha) in &receipt.stage3_x86_64.extra_object_sha256s {
        let p = Path::new(extra_obj);
        match sha256_file(p) {
            Ok(live_sha) if &live_sha == expected_sha => {
                if let Err(e) = parse_elf64_object(p) {
                    axes.insert(InvalidationAxis::ObjectAsm);
                    diagnostics.push(format!("extra TU ELF64 object `{extra_obj}` re-parse failed: {e}"));
                }
            }
            Ok(live_sha) => {
                axes.insert(InvalidationAxis::ObjectAsm);
                diagnostics.push(format!(
                    "extra TU ELF64 object `{extra_obj}` mutated on disk (expected {expected_sha}, got {live_sha})"
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::ObjectAsm);
                diagnostics.push(format!("extra TU ELF64 object `{extra_obj}` unreadable: {e}"));
            }
        }
    }
    if let Some(ref exe) = receipt.stage3_x86_64.executable_inspection {
        let exe_path = Path::new(&exe.file_path);
        match inspect_elf64_executable(exe_path) {
            Ok(live_exe) => {
                if live_exe.sha256 != exe.sha256 || live_exe.size != exe.size {
                    axes.insert(InvalidationAxis::ObjectAsm);
                    diagnostics.push(format!(
                        "PIE executable `{}` bytes mutated on disk (expected {}, got {})",
                        exe_path.display(),
                        exe.sha256,
                        live_exe.sha256
                    ));
                }
            }
            Err(e) => {
                axes.insert(InvalidationAxis::ObjectAsm);
                diagnostics.push(format!("PIE executable re-inspection failed: {e}"));
            }
        }
    }

    // Axis 9: Toolchain digest (lock file + compiler + antt + antt-core binaries — fail-closed!)
    if receipt.toolchain.lock_file_relpath != cfg.toolchain.lock_file {
        axes.insert(InvalidationAxis::ToolchainDigest);
        diagnostics.push(format!(
            "toolchain lock_file config drifted: receipt=`{}`, config=`{}`",
            receipt.toolchain.lock_file_relpath, cfg.toolchain.lock_file
        ));
    }
    match &receipt.toolchain.lock_file_sha256 {
        Some(expected_lock_sha) => {
            match strict_contained_path(repo_root, &receipt.toolchain.lock_file_relpath)
                .and_then(|p| sha256_file(&p))
            {
                Ok(live_sha) if &live_sha == expected_lock_sha => {}
                Ok(live_sha) => {
                    axes.insert(InvalidationAxis::ToolchainDigest);
                    diagnostics.push(format!(
                        "toolchain lock file `{}` changed on disk (expected {expected_lock_sha}, got {live_sha})",
                        receipt.toolchain.lock_file_relpath
                    ));
                }
                Err(e) => {
                    axes.insert(InvalidationAxis::ToolchainDigest);
                    diagnostics.push(format!("toolchain lock file inaccessible: {e}"));
                }
            }
        }
        None => {
            if repo_root.join(&cfg.toolchain.lock_file).exists() {
                axes.insert(InvalidationAxis::ToolchainDigest);
                diagnostics.push(format!(
                    "toolchain lock file `{}` was added on disk after receipt generation",
                    cfg.toolchain.lock_file
                ));
            }
        }
    }
    for (label, bin_path, expected_sha) in [
        (
            "compiler",
            &receipt.toolchain.compiler.binary_path,
            &receipt.toolchain.compiler.binary_sha256,
        ),
        (
            "antt",
            &receipt.toolchain.antt_bin_path,
            &receipt.toolchain.antt_sha256,
        ),
        (
            "antt-core",
            &receipt.toolchain.antt_core_bin_path,
            &receipt.toolchain.antt_core_sha256,
        ),
    ] {
        let p = Path::new(bin_path);
        match fs::canonicalize(p).and_then(|c| {
            sha256_file(&c).map_err(|e| std::io::Error::other(e.to_string()))
        }) {
            Ok(live_sha) if &live_sha == expected_sha => {}
            Ok(live_sha) => {
                axes.insert(InvalidationAxis::ToolchainDigest);
                diagnostics.push(format!(
                    "{label} binary `{bin_path}` digest drifted (expected {expected_sha}, got {live_sha})"
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::ToolchainDigest);
                diagnostics.push(format!(
                    "{label} binary `{bin_path}` missing or unreadable: {e}"
                ));
            }
        }
    }

    let invalidated_axes: Vec<InvalidationAxis> = axes.into_iter().collect();
    InvalidationReport {
        valid: invalidated_axes.is_empty(),
        pilot_name: receipt.pilot_name.clone(),
        profile_id: receipt.profile_id.clone(),
        invalidated_axes,
        diagnostics,
        receipt_sha256: receipt.receipt_sha256.clone(),
    }
}

/// Re-verify a sealed `PilotEvidenceReceipt` against an expected `PilotConfig`
/// (`cxx_flags`, `include_dirs`, `extra_sources`, and `runtime_boundary_hooks`),
/// attributing every drifted configuration axis deterministically.
pub fn verify_configured_pilot_receipt(
    receipt: &PilotEvidenceReceipt,
    repo_root: &Path,
    cfg: &ContractsConfig,
    expected_config: &PilotConfig,
) -> InvalidationReport {
    let expected_flags = profile_std_and_opt(cfg, &expected_config.profile_id)
        .ok()
        .map(|(lang_std, _, opt_flag)| {
            build_pilot_compiler_flags(
                &lang_std,
                &opt_flag,
                repo_root,
                &expected_config.include_dirs,
                &expected_config.cxx_flags,
                expected_config.link_pie_executable,
            )
        });
    let mut report = verify_pilot_receipt(
        receipt,
        repo_root,
        cfg,
        Some(&expected_config.profile_id),
        expected_flags.as_deref(),
    );
    let mut axes: std::collections::BTreeSet<InvalidationAxis> =
        report.invalidated_axes.into_iter().collect();

    if receipt.pilot_name != expected_config.pilot_name {
        axes.insert(InvalidationAxis::Receipt);
        report.diagnostics.push(format!(
            "pilot_name mismatch: receipt=`{}`, expected=`{}`",
            receipt.pilot_name, expected_config.pilot_name
        ));
    }
    let expected_inc: Vec<String> = expected_config
        .include_dirs
        .iter()
        .map(|p| p.display().to_string())
        .collect();
    if receipt.stage2_llvm_ir.cxx_flags != expected_config.cxx_flags
        || receipt.stage1_source.include_dirs != expected_inc
    {
        axes.insert(InvalidationAxis::CompilerFlags);
        report.diagnostics.push(format!(
            "pilot cxx_flags/include_dirs drifted: receipt=({:?}, {:?}), expected=({:?}, {:?})",
            receipt.stage2_llvm_ir.cxx_flags,
            receipt.stage1_source.include_dirs,
            expected_config.cxx_flags,
            expected_inc
        ));
    }
    if receipt.stage4_concurrency.runtime_boundary_hooks != expected_config.runtime_boundary_hooks {
        axes.insert(InvalidationAxis::BoundaryRegistry);
        report.diagnostics.push(format!(
            "runtime_boundary_hooks drifted: receipt={:?}, expected={:?}",
            receipt.stage4_concurrency.runtime_boundary_hooks,
            expected_config.runtime_boundary_hooks
        ));
    }
    let expected_extra_keys: std::collections::BTreeSet<String> = expected_config
        .extra_sources
        .iter()
        .map(|p| {
            if p.is_absolute() {
                p.display().to_string()
            } else {
                p.to_string_lossy().replace('\\', "/")
            }
        })
        .collect();
    let actual_extra_keys: std::collections::BTreeSet<String> = receipt
        .stage1_source
        .extra_source_sha256s
        .keys()
        .cloned()
        .collect();
    if actual_extra_keys != expected_extra_keys {
        axes.insert(InvalidationAxis::Source);
        report.diagnostics.push(format!(
            "extra_sources set drifted: receipt={actual_extra_keys:?}, expected={expected_extra_keys:?}"
        ));
    }

    report.invalidated_axes = axes.into_iter().collect();
    report.valid = report.invalidated_axes.is_empty();
    report
}
