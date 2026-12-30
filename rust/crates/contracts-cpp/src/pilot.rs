//! Data-driven native Rust executable pilot runners for C++ projects.
//!
//! Driven 100% by `[[pilots]]` in `<repo>/contracts/cpp-project.toml`,
//! `<repo>/contracts.toml`, `<repo>/contracts/boundaries.toml`,
//! `<repo>/contracts/antt/`, and `<repo>/contracts/harnesses/`.
//!
//! Soundness invariants enforced fail-closed:
//! - Never misrepresents Clang as a proved Rattle backend.
//! - Never promotes `#219` compiler or runtime boundaries to unconditional `proved`.
//! - Always preserves `progress.discharged_by_safety == false`.
//! - Verifies all 10 invalidation axes against both staged artifacts and live `repo_root`.

use contracts_antt::AnTTRunner;
use contracts_boundaries::{load_registry, BoundaryRegistry};
use contracts_exec::pilot::{
    run_configured_pilot, verify_configured_pilot_receipt, InvalidationAxis, InvalidationReport,
    PilotConfig, PilotEvidenceReceipt,
};
use contracts_schema::{
    atomic_write_bytes, canonical_json_sha256, is_valid_sha256_hex, load_config,
    read_regular_bytes, read_regular_to_string, reject_symlink_ancestors, sha256_bytes,
    sha256_file, strict_contained_path, AnnotationStatus, ContractsConfig, ExecConfig,
    ExecPilotConfig, ProofStatus,
};
use contracts_sidecar::parse_sidecar_str;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::CppError;
use crate::harnesses::stage_harness;
use crate::library::{stage_project_models, verify_project_manifest};
use crate::project::{CppProjectConfig, PilotSpec};

/// Verified anchor summary for one method inside a pilot sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerifiedPilotAnchor {
    pub name: String,
    pub qualified_name: String,
    pub canonical_id: String,
    pub file: String,
    pub line: u64,
    pub annotation_status: AnnotationStatus,
    pub proof_status: ProofStatus,
}

/// Fail-closed anchor & `#219` boundary preflight report for a C++ pilot.
///
/// Annotation readiness (`ready`) is strictly separated from `ProofStatus`
/// (`proof_status` is always `Unproved` here).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotAnchorReport {
    pub schema_version: u32,
    pub kind: String,
    pub pilot: String,
    pub codegen_representation: String,
    pub proof_status: ProofStatus,
    pub progress_discharged_by_safety: bool,
    pub header: String,
    pub header_sha256: String,
    pub sidecar: String,
    pub sidecar_sha256: String,
    pub boundary_registry: String,
    pub boundary_registry_sha256: String,
    pub compiler_boundary_enforced: bool,
    pub runtime_boundary_hooks: Vec<String>,
    pub total_sidecar_targets: usize,
    pub pending_sidecar_targets: usize,
    pub verified_anchors: Vec<VerifiedPilotAnchor>,
    pub fingerprint: String,
}

/// Staged read-write pilot workspace prepared from a (possibly read-only) target checkout.
#[derive(Debug, Clone)]
pub struct PreparedPilotWorkspace {
    pub pilot: String,
    pub workspace_dir: PathBuf,
    pub staged_config: ContractsConfig,
    pub pilot_config: PilotConfig,
    pub anchors: PilotAnchorReport,
}

/// Complete result returned by `run_cpp_pilot`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CppPilotRunResult {
    pub pilot: String,
    pub codegen_representation: String,
    pub workspace_dir: PathBuf,
    pub anchors: PilotAnchorReport,
    pub pilot_config: PilotConfig,
    pub receipt: PilotEvidenceReceipt,
}

fn verify_compiler_boundary_entry(
    registry: &BoundaryRegistry,
    project: &CppProjectConfig,
    spec: &PilotSpec,
) -> Result<(), CppError> {
    let compiler_boundary_id = &project.boundaries.compiler_boundary_id;
    let compiler_entry = registry
        .entries
        .iter()
        .find(|e| &e.id == compiler_boundary_id)
        .ok_or_else(|| {
            CppError::Pilot(format!(
                "boundary registry missing required `#219` compiler boundary `{compiler_boundary_id}`"
            ))
        })?;

    if compiler_entry
        .allowed_verdicts
        .iter()
        .any(|v| v == "proved")
        || !compiler_entry
            .forbidden_verdicts
            .iter()
            .any(|v| v == "proved")
    {
        return Err(CppError::Pilot(format!(
            "`#219` compiler boundary `{compiler_boundary_id}` must forbid `proved`"
        )));
    }
    if compiler_entry.progress_policy.discharged_by_safety {
        return Err(CppError::Pilot(format!(
            "`#219` compiler boundary `{compiler_boundary_id}` cannot set discharged_by_safety=true"
        )));
    }

    let registry_ids: BTreeSet<&str> = registry.entries.iter().map(|e| e.id.as_str()).collect();
    for hook in &spec.runtime_boundary_hooks {
        if !registry_ids.contains(hook.as_str()) {
            return Err(CppError::Pilot(format!(
                "pilot `{}` runtime boundary hook `{hook}` is not declared in boundaries.toml",
                spec.name
            )));
        }
    }
    Ok(())
}

/// Verify real target header, adjacent sidecar anchors, and `#219` boundary
/// registry entries for a declared pilot fail-closed.
///
/// Always reports `proof_status = ProofStatus::Unproved` and
/// `progress_discharged_by_safety = false`.
pub fn verify_pilot_source_anchors(
    repo_root: &Path,
    pilot_name: &str,
) -> Result<PilotAnchorReport, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    let project = CppProjectConfig::load(repo_root)?;
    let spec = project.pilot_spec(pilot_name)?;

    let cfg = load_config(&strict_contained_path(repo_root, "contracts.toml")?)?;
    let header_path = strict_contained_path(repo_root, &spec.header_relpath)?;
    let sidecar_path = strict_contained_path(repo_root, &spec.sidecar_relpath)?;
    let boundary_path = strict_contained_path(repo_root, &cfg.boundaries.registry)?;

    let header_sha256 = sha256_file(&header_path)?;
    let sidecar_text = read_regular_to_string(&sidecar_path)?;
    let sidecar_sha256 = sha256_bytes(sidecar_text.as_bytes());
    let boundary_registry_sha256 = sha256_file(&boundary_path)?;

    let (registry, _) = load_registry(&boundary_path, repo_root, false)?;
    verify_compiler_boundary_entry(&registry, &project, spec)?;

    let parsed = parse_sidecar_str(
        &spec.sidecar_relpath,
        &sidecar_text,
        Some(&spec.header_relpath),
    )?;
    let mut by_id: BTreeMap<&str, Vec<&contracts_sidecar::TargetBlock>> = BTreeMap::new();
    let mut pending_count = 0usize;
    for target in &parsed.target_blocks {
        if target.status != AnnotationStatus::Ready {
            pending_count += 1;
        }
        by_id
            .entry(target.bind.id.as_str())
            .or_default()
            .push(target);
    }

    let mut verified_anchors = Vec::with_capacity(spec.required_anchors.len());
    for anchor in &spec.required_anchors {
        if !anchor
            .canonical_id
            .strip_prefix("clang:")
            .is_some_and(is_valid_sha256_hex)
        {
            return Err(CppError::Pilot(format!(
                "non-canonical anchor ID `{}` for `{}`",
                anchor.canonical_id, anchor.name
            )));
        }
        let variants = by_id.get(anchor.canonical_id.as_str()).ok_or_else(|| {
            CppError::Pilot(format!(
                "sidecar `{}` missing required pilot anchor `{}` ({})",
                spec.sidecar_relpath, anchor.name, anchor.canonical_id
            ))
        })?;
        for target in variants {
            if target.status != AnnotationStatus::Ready {
                return Err(CppError::Pilot(format!(
                    "pilot anchor `{}` ({}) in `{}` must have status `ready`, got `{}`",
                    anchor.name, anchor.canonical_id, spec.sidecar_relpath, target.status
                )));
            }
            if target.bind.owner.file != anchor.file || target.bind.owner.line as u64 != anchor.line
            {
                return Err(CppError::Pilot(format!(
                    "pilot anchor `{}` source location drifted: expected {}:{}, observed {}:{}",
                    anchor.name,
                    anchor.file,
                    anchor.line,
                    target.bind.owner.file,
                    target.bind.owner.line
                )));
            }
        }
        verified_anchors.push(VerifiedPilotAnchor {
            name: anchor.name.clone(),
            qualified_name: anchor.qualified_name.clone(),
            canonical_id: anchor.canonical_id.clone(),
            file: anchor.file.clone(),
            line: anchor.line,
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Unproved,
        });
    }

    let mut report = PilotAnchorReport {
        schema_version: 1,
        kind: "cpp-pilot-anchors".to_string(),
        pilot: spec.name.clone(),
        codegen_representation: project.boundaries.codegen_representation.clone(),
        proof_status: ProofStatus::Unproved,
        progress_discharged_by_safety: false,
        header: spec.header_relpath.clone(),
        header_sha256,
        sidecar: spec.sidecar_relpath.clone(),
        sidecar_sha256,
        boundary_registry: cfg.boundaries.registry,
        boundary_registry_sha256,
        compiler_boundary_enforced: true,
        runtime_boundary_hooks: spec.runtime_boundary_hooks.clone(),
        total_sidecar_targets: parsed.target_blocks.len(),
        pending_sidecar_targets: pending_count,
        verified_anchors,
        fingerprint: String::new(),
    };
    report.fingerprint = canonical_json_sha256(&report)?;
    Ok(report)
}

/// Build the declarative `contracts_exec::pilot::PilotConfig` for a declared pilot
/// without mutating disk or invoking external compilers.
pub fn build_cpp_pilot_config(
    repo_root: &Path,
    pilot_name: &str,
    profile_id: &str,
    work_dir: &Path,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<PilotConfig, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let spec = project.pilot_spec(pilot_name)?;
    if !spec.profiles.is_empty() && !spec.profiles.iter().any(|p| p == profile_id) {
        return Err(CppError::Pilot(format!(
            "profile `{profile_id}` is not enabled for C++ `{}` pilot (expected one of: {})",
            spec.name,
            spec.profiles.join(", ")
        )));
    }
    let mut include_dirs = vec![repo_root.join("include")];
    include_dirs.extend(extra_include_dirs);

    Ok(PilotConfig {
        pilot_name: spec.name.clone(),
        profile_id: profile_id.to_string(),
        work_dir: work_dir.to_path_buf(),
        clang_bin,
        cxx_flags: spec.cxx_flags.clone(),
        extra_sources: spec
            .extra_harnesses
            .iter()
            .map(|h| PathBuf::from(format!("harnesses/{h}")))
            .collect(),
        include_dirs,
        runtime_boundary_hooks: spec.runtime_boundary_hooks.clone(),
        link_pie_executable,
    })
}

fn copy_regular_into_workspace(
    repo_root: &Path,
    workspace_dir: &Path,
    relpath: &str,
) -> Result<(), CppError> {
    let src = strict_contained_path(repo_root, relpath)?;
    let bytes = read_regular_bytes(&src)?;
    let dst = workspace_dir.join(relpath);
    atomic_write_bytes(&dst, &bytes)?;
    Ok(())
}

/// Stage a self-contained read-write workspace under `work_dir/pilot-workspace-<pilot>-<profile>`
/// binding live files from `repo_root` (even when mounted read-only) alongside
/// the repository's harnesses and constructively audited `.antt` models.
pub fn prepare_cpp_pilot_workspace(
    repo_root: &Path,
    pilot_name: &str,
    profile_id: &str,
    work_dir: &Path,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<PreparedPilotWorkspace, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    reject_symlink_ancestors(work_dir, None)?;
    let project = CppProjectConfig::load(repo_root)?;
    let spec = project.pilot_spec(pilot_name)?;

    let anchors = verify_pilot_source_anchors(repo_root, pilot_name)?;
    let pilot_config = build_cpp_pilot_config(
        repo_root,
        pilot_name,
        profile_id,
        work_dir,
        clang_bin,
        extra_include_dirs,
        link_pie_executable,
    )?;

    let mut staged_config = load_config(&strict_contained_path(repo_root, "contracts.toml")?)?;
    if !staged_config.profiles.contains_key(profile_id) {
        return Err(CppError::Pilot(format!(
            "profile `{profile_id}` is missing from `{}/contracts.toml`",
            repo_root.display()
        )));
    }

    let workspace_dir = work_dir.join(format!("pilot-workspace-{}-{profile_id}", spec.name));
    fs::create_dir_all(&workspace_dir).map_err(|source| CppError::Io {
        path: workspace_dir.clone(),
        source,
    })?;

    copy_regular_into_workspace(repo_root, &workspace_dir, &spec.header_relpath)?;
    copy_regular_into_workspace(repo_root, &workspace_dir, &spec.sidecar_relpath)?;
    copy_regular_into_workspace(
        repo_root,
        &workspace_dir,
        &staged_config.boundaries.registry,
    )?;
    if repo_root.join(&staged_config.toolchain.lock_file).exists() {
        copy_regular_into_workspace(
            repo_root,
            &workspace_dir,
            &staged_config.toolchain.lock_file,
        )?;
    }

    let harnesses_dir = workspace_dir.join("harnesses");
    let _ = stage_harness(repo_root, &spec.harness_name, &harnesses_dir)?;
    for extra in &spec.extra_harnesses {
        let _ = stage_harness(repo_root, extra, &harnesses_dir)?;
    }
    let models_dir = workspace_dir.join("antt");
    let _ = stage_project_models(repo_root, &models_dir)?;

    let profiles = if spec.profiles.is_empty() {
        staged_config.profiles.keys().cloned().collect()
    } else {
        spec.profiles.clone()
    };

    let mut pilots = BTreeMap::new();
    pilots.insert(
        spec.name.clone(),
        ExecPilotConfig {
            header: spec.header_relpath.clone(),
            sidecar: spec.sidecar_relpath.clone(),
            harness: format!("harnesses/{}", spec.harness_name),
            models_dir: "antt".to_string(),
            profiles,
        },
    );
    staged_config.exec = Some(ExecConfig { pilots });
    staged_config.validate()?;

    Ok(PreparedPilotWorkspace {
        pilot: spec.name.clone(),
        workspace_dir,
        staged_config,
        pilot_config,
        anchors,
    })
}

/// Enforce non-promotion of `#219` compiler boundaries and strict safety/progress
/// separation on any produced or deserialized `PilotEvidenceReceipt`.
pub fn assert_pilot_receipt_honesty(
    receipt: &PilotEvidenceReceipt,
    project: &CppProjectConfig,
    spec: &PilotSpec,
) -> Result<(), CppError> {
    if receipt.progress.discharged_by_safety || receipt.progress.outcome != ProofStatus::Unproved {
        return Err(CppError::Pilot(
            "pilot receipt violated safety/progress separation (`progress.discharged_by_safety` must be false)"
                .to_string(),
        ));
    }
    if receipt.unconditional_proved || receipt.executable_outcome != ProofStatus::Unproved {
        return Err(CppError::Pilot(format!(
            "C++ `{}` pilot artifact checks require executable_outcome=unproved",
            spec.name
        )));
    }
    let compiler_boundary_id = &project.boundaries.compiler_boundary_id;
    if !receipt
        .stage4_concurrency
        .active_boundary_ids
        .iter()
        .any(|id| id == compiler_boundary_id)
    {
        return Err(CppError::Pilot(format!(
            "pilot receipt omitted mandatory `#219` compiler boundary `{compiler_boundary_id}`"
        )));
    }
    for hook in &spec.runtime_boundary_hooks {
        if !receipt
            .stage4_concurrency
            .runtime_boundary_hooks
            .iter()
            .any(|h| h == hook)
        {
            return Err(CppError::Pilot(format!(
                "pilot receipt omitted mandatory runtime boundary hook `{hook}`"
            )));
        }
    }
    Ok(())
}

/// Execute the full 4-stage axiom-clean C++ executable pilot via
/// `contracts_exec::pilot::run_configured_pilot`.
#[allow(clippy::too_many_arguments)]
pub fn run_cpp_pilot(
    repo_root: &Path,
    pilot_name: &str,
    profile_id: &str,
    work_dir: &Path,
    runner: &AnTTRunner,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<CppPilotRunResult, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let spec = project.pilot_spec(pilot_name)?;
    let prepared = prepare_cpp_pilot_workspace(
        repo_root,
        pilot_name,
        profile_id,
        work_dir,
        clang_bin,
        extra_include_dirs,
        link_pie_executable,
    )?;

    let receipt = run_configured_pilot(
        &prepared.workspace_dir,
        &prepared.staged_config,
        runner,
        &prepared.pilot_config,
    )?;
    assert_pilot_receipt_honesty(&receipt, &project, spec)?;

    Ok(CppPilotRunResult {
        pilot: spec.name.clone(),
        codegen_representation: project.boundaries.codegen_representation.clone(),
        workspace_dir: prepared.workspace_dir,
        anchors: prepared.anchors,
        pilot_config: prepared.pilot_config,
        receipt,
    })
}

/// Re-verify a sealed `PilotEvidenceReceipt` across all 10 invalidation
/// axes against both the staged workspace and the live target repository!
pub fn verify_cpp_pilot_receipt(
    receipt: &PilotEvidenceReceipt,
    repo_root: &Path,
    workspace_dir: &Path,
    expected_config: &PilotConfig,
) -> InvalidationReport {
    let project_res = CppProjectConfig::load(repo_root);
    let live_cfg_res = strict_contained_path(repo_root, "contracts.toml")
        .map_err(CppError::from)
        .and_then(|p| load_config(&p).map_err(CppError::from));

    let mut report = match (&live_cfg_res, &project_res) {
        (Ok(cfg), Ok(project)) => match project.pilot_spec(&expected_config.pilot_name) {
            Ok(spec) => {
                let mut staged_cfg = cfg.clone();
                let profiles = if spec.profiles.is_empty() {
                    staged_cfg.profiles.keys().cloned().collect()
                } else {
                    spec.profiles.clone()
                };
                let mut pilots = BTreeMap::new();
                pilots.insert(
                    spec.name.clone(),
                    ExecPilotConfig {
                        header: spec.header_relpath.clone(),
                        sidecar: spec.sidecar_relpath.clone(),
                        harness: format!("harnesses/{}", spec.harness_name),
                        models_dir: "antt".to_string(),
                        profiles,
                    },
                );
                staged_cfg.exec = Some(ExecConfig { pilots });
                verify_configured_pilot_receipt(receipt, workspace_dir, &staged_cfg, expected_config)
            }
            Err(e) => InvalidationReport {
                valid: false,
                pilot_name: receipt.pilot_name.clone(),
                profile_id: receipt.profile_id.clone(),
                invalidated_axes: vec![InvalidationAxis::Receipt],
                diagnostics: vec![format!("failed to resolve pilot spec: {e}")],
                receipt_sha256: receipt.receipt_sha256.clone(),
            },
        },
        _ => InvalidationReport {
            valid: false,
            pilot_name: receipt.pilot_name.clone(),
            profile_id: receipt.profile_id.clone(),
            invalidated_axes: vec![InvalidationAxis::Receipt],
            diagnostics: vec![
                "failed to load contracts.toml or contracts/cpp-project.toml during verification"
                    .to_string(),
            ],
            receipt_sha256: receipt.receipt_sha256.clone(),
        },
    };

    let mut axes: BTreeSet<InvalidationAxis> = report.invalidated_axes.into_iter().collect();

    if let Ok(ref project) = project_res {
        if let Ok(spec) = project.pilot_spec(&expected_config.pilot_name) {
            if let Err(err) = assert_pilot_receipt_honesty(receipt, project, spec) {
                axes.insert(InvalidationAxis::Receipt);
                report.diagnostics.push(err.to_string());
            }
        }
    }

    // Axis 1 (Source): live header
    match strict_contained_path(repo_root, &receipt.stage1_source.header_relpath)
        .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage1_source.header_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::Source);
            report.diagnostics.push(format!(
                "live header `{}` drifted (expected {}, got {live_sha})",
                receipt.stage1_source.header_relpath, receipt.stage1_source.header_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Source);
            report.diagnostics.push(format!("live header unreadable: {e}"));
        }
    }

    // Axis 2 (Sidecar): live sidecar
    match strict_contained_path(repo_root, &receipt.stage1_source.sidecar_relpath)
        .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage1_source.sidecar_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::Sidecar);
            report.diagnostics.push(format!(
                "live sidecar `{}` drifted (expected {}, got {live_sha})",
                receipt.stage1_source.sidecar_relpath, receipt.stage1_source.sidecar_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Sidecar);
            report
                .diagnostics
                .push(format!("live sidecar unreadable: {e}"));
        }
    }

    // Axis 5 (AnTTLibrary): project AnTT manifest integrity
    if let Err(e) = verify_project_manifest(repo_root) {
        axes.insert(InvalidationAxis::AnTTLibrary);
        report
            .diagnostics
            .push(format!("project AnTT manifest check failed: {e}"));
    }

    // Axis 6 (BoundaryRegistry): live boundaries.toml
    match strict_contained_path(
        repo_root,
        &receipt.stage4_concurrency.boundary_registry_relpath,
    )
    .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage4_concurrency.boundary_registry_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::BoundaryRegistry);
            report.diagnostics.push(format!(
                "live boundary registry `{}` drifted (expected {}, got {live_sha})",
                receipt.stage4_concurrency.boundary_registry_relpath,
                receipt.stage4_concurrency.boundary_registry_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::BoundaryRegistry);
            report
                .diagnostics
                .push(format!("live boundary registry unreadable: {e}"));
        }
    }

    // Axis 9 (ToolchainDigest): live lock file
    if let Some(expected_lock) = &receipt.toolchain.lock_file_sha256 {
        match strict_contained_path(repo_root, &receipt.toolchain.lock_file_relpath)
            .and_then(|p| sha256_file(&p))
        {
            Ok(live_sha) if &live_sha == expected_lock => {}
            Ok(live_sha) => {
                axes.insert(InvalidationAxis::ToolchainDigest);
                report.diagnostics.push(format!(
                    "live lock file `{}` drifted (expected {expected_lock}, got {live_sha})",
                    receipt.toolchain.lock_file_relpath
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::ToolchainDigest);
                report
                    .diagnostics
                    .push(format!("live lock file unreadable: {e}"));
            }
        }
    }

    report.invalidated_axes = axes.into_iter().collect();
    report.valid = report.invalidated_axes.is_empty();
    report
}
