//! Data-driven native Rust executable pilot runners for Seastar `align` and `gate`.
//!
//! Built directly on `contracts_exec::pilot::{PilotConfig, run_configured_pilot,
//! verify_configured_pilot_receipt}` and Seastar's real `include/seastar/core/{align,gate}.hh`,
//! adjacent sidecars, `contracts/boundaries.toml`, and embedded Seastar `.antt` models
//! + C++ harnesses.
//!
//! Soundness invariants enforced fail-closed:
//! - Per-pilot `cxx_flags`: `-fno-exceptions` for `align`; `-fexceptions` +
//!   `-DSEASTAR_SCHEDULING_GROUPS_COUNT=16` + declarative runtime boundary hooks for `gate`.
//! - Never misrepresents Clang as a proved Rattle backend.
//! - Never promotes `#219` compiler or runtime boundaries to unconditional `proved`.
//! - Always preserves `progress.discharged_by_safety == false`.
//! - Verifies all 10 invalidation axes against both staged artifacts and live `seastar_root`.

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

use crate::error::SeastarError;
use crate::harnesses::stage_harness;
use crate::library::{stage_seastar_models, verify_embedded_seastar_manifest};

/// Canonical `#219` compiler boundary ID for ordinary Clang Seastar executables.
pub const CLANG_COMPILER_BOUNDARY_ID: &str = "compiler/ordinary-clang-seastar-executable";

/// Explicit codegen representation label (never misrepresenting Clang as a proved Rattle backend).
pub const CLANG_CODEGEN_REPRESENTATION: &str = "clang-cpp23-explicit-boundary";

/// All 6 declared profiles supported by Seastar's `align` and `gate` executable pilots.
pub const PILOT_PROFILES: &[&str] = &[
    "c++23-dev",
    "c++23-debug",
    "c++23-release",
    "c++26-dev",
    "c++26-debug",
    "c++26-release",
];

/// Supported Seastar executable pilots.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SeastarPilotKind {
    Align,
    Gate,
}

impl SeastarPilotKind {
    pub const ALL: [Self; 2] = [Self::Align, Self::Gate];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Align => "align",
            Self::Gate => "gate",
        }
    }

    pub fn parse(name: &str) -> Result<Self, SeastarError> {
        match name {
            "align" => Ok(Self::Align),
            "gate" => Ok(Self::Gate),
            other => Err(SeastarError::Pilot(format!(
                "unknown Seastar pilot `{other}` (expected `align` or `gate`)"
            ))),
        }
    }
}

impl std::fmt::Display for SeastarPilotKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Reviewed canonical method anchor required in a pilot's adjacent sidecar.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PilotMethodAnchor {
    pub name: &'static str,
    pub qualified_name: &'static str,
    pub canonical_id: &'static str,
    pub file: &'static str,
    pub line: u64,
}

/// Static data-driven specification for one Seastar executable pilot.
#[derive(Debug, Clone, Copy)]
pub struct SeastarPilotSpec {
    pub kind: SeastarPilotKind,
    pub name: &'static str,
    pub header_relpath: &'static str,
    pub sidecar_relpath: &'static str,
    pub harness_name: &'static str,
    pub extra_harnesses: &'static [&'static str],
    pub profiles: &'static [&'static str],
    pub cxx_flags: &'static [&'static str],
    pub runtime_boundary_hooks: &'static [&'static str],
    pub required_anchors: &'static [PilotMethodAnchor],
}

/// All 4 ready canonical anchors in `include/seastar/core/align.hh.contracts.hpp`.
pub static ALIGN_READY_ANCHORS: &[PilotMethodAnchor] = &[
    PilotMethodAnchor {
        name: "align_up_scalar",
        qualified_name: "seastar::align_up",
        canonical_id: "clang:a727c4725ad30ffd274e4a0e0a66673bfeae2558ec619733940cd34898243a99",
        file: "include/seastar/core/align.hh",
        line: 32,
    },
    PilotMethodAnchor {
        name: "align_up_ptr",
        qualified_name: "seastar::align_up",
        canonical_id: "clang:52e83966572af3cee318d8064a840f98efc2e8965435e6bb1f2aa3f0769c1dba",
        file: "include/seastar/core/align.hh",
        line: 38,
    },
    PilotMethodAnchor {
        name: "align_down_scalar",
        qualified_name: "seastar::align_down",
        canonical_id: "clang:ef23e1feae64323dea2d150bf1ec182c6a6c556401f6e9ae63b33f398380c433",
        file: "include/seastar/core/align.hh",
        line: 45,
    },
    PilotMethodAnchor {
        name: "align_down_ptr",
        qualified_name: "seastar::align_down",
        canonical_id: "clang:6e73b531b4e099d62e1c33a4585c55ccf6427880035ed1112507f718836ba7ba",
        file: "include/seastar/core/align.hh",
        line: 51,
    },
];

/// All 5 ready canonical anchors in `include/seastar/core/gate.hh.contracts.hpp`.
pub static GATE_READY_ANCHORS: &[PilotMethodAnchor] = &[
    PilotMethodAnchor {
        name: "get_count",
        qualified_name: "seastar::gate::get_count",
        canonical_id: "clang:4118c42a62f6b7b6770e93bb1aa9005103604b0ac9bda0dec176b12738d39dce",
        file: "include/seastar/core/gate.hh",
        line: 167,
    },
    PilotMethodAnchor {
        name: "is_closed",
        qualified_name: "seastar::gate::is_closed",
        canonical_id: "clang:d3bc74e12cf5b8288fdbd11929f7cd94fc671a5b5a15c111c76b1bcc671952d2",
        file: "include/seastar/core/gate.hh",
        line: 172,
    },
    PilotMethodAnchor {
        name: "try_enter",
        qualified_name: "seastar::gate::try_enter",
        canonical_id: "clang:989d9d58beefed38aa787af815a3dbcc04ce59db39ff482cc3f393deb434a788",
        file: "include/seastar/core/gate.hh",
        line: 112,
    },
    PilotMethodAnchor {
        name: "leave",
        qualified_name: "seastar::gate::leave",
        canonical_id: "clang:ab22cffd462290eefdb2bbc5562b4332a768366e6141eef7b9cb34f73715a613",
        file: "include/seastar/core/gate.hh",
        line: 132,
    },
    PilotMethodAnchor {
        name: "close",
        qualified_name: "seastar::gate::close",
        canonical_id: "clang:0c2bf804e4dfa655e2d00f3f759908a5b5bdb183b5513bc5ea6e9868770a678c",
        file: "include/seastar/core/gate.hh",
        line: 157,
    },
];

/// Data-driven specification for the `align` executable pilot (`-fno-exceptions`).
pub const ALIGN_PILOT_SPEC: SeastarPilotSpec = SeastarPilotSpec {
    kind: SeastarPilotKind::Align,
    name: "align",
    header_relpath: "include/seastar/core/align.hh",
    sidecar_relpath: "include/seastar/core/align.hh.contracts.hpp",
    harness_name: "align-harness.cc",
    extra_harnesses: &[],
    profiles: PILOT_PROFILES,
    cxx_flags: &["-fno-exceptions"],
    runtime_boundary_hooks: &[CLANG_COMPILER_BOUNDARY_ID],
    required_anchors: ALIGN_READY_ANCHORS,
};

/// Data-driven specification for the `gate` executable pilot
/// (`-fexceptions -DSEASTAR_SCHEDULING_GROUPS_COUNT=16` + runtime boundary hooks).
pub const GATE_PILOT_SPEC: SeastarPilotSpec = SeastarPilotSpec {
    kind: SeastarPilotKind::Gate,
    name: "gate",
    header_relpath: "include/seastar/core/gate.hh",
    sidecar_relpath: "include/seastar/core/gate.hh.contracts.hpp",
    harness_name: "gate-harness.cc",
    extra_harnesses: &["gate-runtime-hooks.cc"],
    profiles: PILOT_PROFILES,
    cxx_flags: &["-fexceptions", "-DSEASTAR_SCHEDULING_GROUPS_COUNT=16"],
    runtime_boundary_hooks: &[
        CLANG_COMPILER_BOUNDARY_ID,
        "ffi/glibc-libstdcxx-runtime",
        "environment/scheduler-and-resource-starvation",
        "environment/arbitrary-user-callbacks-and-functors",
    ],
    required_anchors: GATE_READY_ANCHORS,
};

/// Return the static specification for a Seastar pilot.
pub const fn pilot_spec(kind: SeastarPilotKind) -> &'static SeastarPilotSpec {
    match kind {
        SeastarPilotKind::Align => &ALIGN_PILOT_SPEC,
        SeastarPilotKind::Gate => &GATE_PILOT_SPEC,
    }
}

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

/// Fail-closed anchor & `#219` boundary preflight report for a Seastar pilot.
///
/// Annotation readiness (`ready`) is strictly separated from `ProofStatus`
/// (`proof_status` is always `Unproved` here).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PilotAnchorReport {
    pub schema_version: u32,
    pub kind: String,
    pub pilot: SeastarPilotKind,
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

/// Staged read-write pilot workspace prepared from a (possibly read-only) Seastar checkout.
#[derive(Debug, Clone)]
pub struct PreparedPilotWorkspace {
    pub kind: SeastarPilotKind,
    pub workspace_dir: PathBuf,
    pub staged_config: ContractsConfig,
    pub pilot_config: PilotConfig,
    pub anchors: PilotAnchorReport,
}

/// Complete result returned by `run_seastar_pilot`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SeastarPilotRunResult {
    pub pilot: SeastarPilotKind,
    pub codegen_representation: String,
    pub workspace_dir: PathBuf,
    pub anchors: PilotAnchorReport,
    pub pilot_config: PilotConfig,
    pub receipt: PilotEvidenceReceipt,
}

fn verify_compiler_boundary_entry(
    registry: &BoundaryRegistry,
    spec: &SeastarPilotSpec,
) -> Result<(), SeastarError> {
    let compiler_entry = registry
        .entries
        .iter()
        .find(|e| e.id == CLANG_COMPILER_BOUNDARY_ID)
        .ok_or_else(|| {
            SeastarError::Pilot(format!(
                "boundary registry missing required `#219` compiler boundary `{CLANG_COMPILER_BOUNDARY_ID}`"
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
        return Err(SeastarError::Pilot(format!(
            "`#219` compiler boundary `{CLANG_COMPILER_BOUNDARY_ID}` must forbid `proved`"
        )));
    }
    if compiler_entry.progress_policy.discharged_by_safety {
        return Err(SeastarError::Pilot(format!(
            "`#219` compiler boundary `{CLANG_COMPILER_BOUNDARY_ID}` cannot set discharged_by_safety=true"
        )));
    }

    let registry_ids: BTreeSet<&str> = registry.entries.iter().map(|e| e.id.as_str()).collect();
    for hook in spec.runtime_boundary_hooks {
        if !registry_ids.contains(hook) {
            return Err(SeastarError::Pilot(format!(
                "pilot `{}` runtime boundary hook `{hook}` is not declared in boundaries.toml",
                spec.name
            )));
        }
    }
    Ok(())
}

/// Verify real Seastar header, adjacent sidecar anchors, and `#219` boundary
/// registry entries for `align` or `gate` fail-closed.
///
/// Always reports `proof_status = ProofStatus::Unproved` and
/// `progress_discharged_by_safety = false`.
pub fn verify_pilot_source_anchors(
    seastar_root: &Path,
    kind: SeastarPilotKind,
) -> Result<PilotAnchorReport, SeastarError> {
    reject_symlink_ancestors(seastar_root, None)?;
    let spec = pilot_spec(kind);

    let cfg = load_config(&strict_contained_path(seastar_root, "contracts.toml")?)?;
    let header_path = strict_contained_path(seastar_root, spec.header_relpath)?;
    let sidecar_path = strict_contained_path(seastar_root, spec.sidecar_relpath)?;
    let boundary_path = strict_contained_path(seastar_root, &cfg.boundaries.registry)?;

    let header_sha256 = sha256_file(&header_path)?;
    let sidecar_text = read_regular_to_string(&sidecar_path)?;
    let sidecar_sha256 = sha256_bytes(sidecar_text.as_bytes());
    let boundary_registry_sha256 = sha256_file(&boundary_path)?;

    let (registry, _) = load_registry(&boundary_path, seastar_root, false)?;
    verify_compiler_boundary_entry(&registry, spec)?;

    let parsed = parse_sidecar_str(
        spec.sidecar_relpath,
        &sidecar_text,
        Some(spec.header_relpath),
    )?;
    // `#229` allows disjoint profile-scoped target blocks sharing one canonical ID;
    // `parse_sidecar_str` already validated disjoint profile scoping fail-closed.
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
    for anchor in spec.required_anchors {
        if !anchor
            .canonical_id
            .strip_prefix("clang:")
            .is_some_and(is_valid_sha256_hex)
        {
            return Err(SeastarError::Pilot(format!(
                "non-canonical anchor ID `{}` for `{}`",
                anchor.canonical_id, anchor.name
            )));
        }
        let variants = by_id.get(anchor.canonical_id).ok_or_else(|| {
            SeastarError::Pilot(format!(
                "sidecar `{}` missing required pilot anchor `{}` ({})",
                spec.sidecar_relpath, anchor.name, anchor.canonical_id
            ))
        })?;
        for target in variants {
            if target.status != AnnotationStatus::Ready {
                return Err(SeastarError::Pilot(format!(
                    "pilot anchor `{}` ({}) in `{}` must have status `ready`, got `{}`",
                    anchor.name, anchor.canonical_id, spec.sidecar_relpath, target.status
                )));
            }
            if target.bind.owner.file != anchor.file || target.bind.owner.line as u64 != anchor.line
            {
                return Err(SeastarError::Pilot(format!(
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
            name: anchor.name.to_string(),
            qualified_name: anchor.qualified_name.to_string(),
            canonical_id: anchor.canonical_id.to_string(),
            file: anchor.file.to_string(),
            line: anchor.line,
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Unproved,
        });
    }

    let mut report = PilotAnchorReport {
        schema_version: 1,
        kind: "seastar-pilot-anchors".to_string(),
        pilot: kind,
        codegen_representation: CLANG_CODEGEN_REPRESENTATION.to_string(),
        proof_status: ProofStatus::Unproved,
        progress_discharged_by_safety: false,
        header: spec.header_relpath.to_string(),
        header_sha256,
        sidecar: spec.sidecar_relpath.to_string(),
        sidecar_sha256,
        boundary_registry: cfg.boundaries.registry,
        boundary_registry_sha256,
        compiler_boundary_enforced: true,
        runtime_boundary_hooks: spec
            .runtime_boundary_hooks
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        total_sidecar_targets: parsed.target_blocks.len(),
        pending_sidecar_targets: pending_count,
        verified_anchors,
        fingerprint: String::new(),
    };
    report.fingerprint = canonical_json_sha256(&report)?;
    Ok(report)
}

/// Build the declarative `contracts_exec::pilot::PilotConfig` for `align` or `gate`
/// without mutating disk or invoking external compilers.
pub fn build_seastar_pilot_config(
    seastar_root: &Path,
    kind: SeastarPilotKind,
    profile_id: &str,
    work_dir: &Path,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<PilotConfig, SeastarError> {
    let spec = pilot_spec(kind);
    if !spec.profiles.contains(&profile_id) {
        return Err(SeastarError::Pilot(format!(
            "profile `{profile_id}` is not enabled for Seastar `{}` pilot (expected one of: {})",
            spec.name,
            spec.profiles.join(", ")
        )));
    }
    let mut include_dirs = vec![seastar_root.join("include")];
    include_dirs.extend(extra_include_dirs);

    Ok(PilotConfig {
        pilot_name: spec.name.to_string(),
        profile_id: profile_id.to_string(),
        work_dir: work_dir.to_path_buf(),
        clang_bin,
        cxx_flags: spec.cxx_flags.iter().map(|s| (*s).to_string()).collect(),
        extra_sources: spec
            .extra_harnesses
            .iter()
            .map(|h| PathBuf::from(format!("harnesses/{h}")))
            .collect(),
        include_dirs,
        runtime_boundary_hooks: spec
            .runtime_boundary_hooks
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        link_pie_executable,
    })
}

fn copy_regular_into_workspace(
    seastar_root: &Path,
    workspace_dir: &Path,
    relpath: &str,
) -> Result<(), SeastarError> {
    let src = strict_contained_path(seastar_root, relpath)?;
    let bytes = read_regular_bytes(&src)?;
    let dst = workspace_dir.join(relpath);
    atomic_write_bytes(&dst, &bytes)?;
    Ok(())
}

/// Stage a self-contained read-write workspace under `work_dir/pilot-workspace`
/// binding live files from `seastar_root` (even when `seastar_root` is mounted read-only)
/// alongside embedded Seastar harnesses and constructively audited `.antt` models.
pub fn prepare_seastar_pilot_workspace(
    seastar_root: &Path,
    kind: SeastarPilotKind,
    profile_id: &str,
    work_dir: &Path,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<PreparedPilotWorkspace, SeastarError> {
    reject_symlink_ancestors(seastar_root, None)?;
    reject_symlink_ancestors(work_dir, None)?;
    let spec = pilot_spec(kind);

    let anchors = verify_pilot_source_anchors(seastar_root, kind)?;
    let pilot_config = build_seastar_pilot_config(
        seastar_root,
        kind,
        profile_id,
        work_dir,
        clang_bin,
        extra_include_dirs,
        link_pie_executable,
    )?;

    let mut staged_config = load_config(&strict_contained_path(seastar_root, "contracts.toml")?)?;
    if !staged_config.profiles.contains_key(profile_id) {
        return Err(SeastarError::Pilot(format!(
            "profile `{profile_id}` is missing from `{}/contracts.toml`",
            seastar_root.display()
        )));
    }

    let workspace_dir = work_dir.join(format!("pilot-workspace-{}-{profile_id}", spec.name));
    fs::create_dir_all(&workspace_dir).map_err(|source| SeastarError::Io {
        path: workspace_dir.clone(),
        source,
    })?;

    // Copy live header, sidecar, boundary registry, and optional lock/verifier file.
    copy_regular_into_workspace(seastar_root, &workspace_dir, spec.header_relpath)?;
    copy_regular_into_workspace(seastar_root, &workspace_dir, spec.sidecar_relpath)?;
    copy_regular_into_workspace(
        seastar_root,
        &workspace_dir,
        &staged_config.boundaries.registry,
    )?;
    if seastar_root.join(&staged_config.toolchain.lock_file).exists() {
        copy_regular_into_workspace(
            seastar_root,
            &workspace_dir,
            &staged_config.toolchain.lock_file,
        )?;
    }

    // Stage embedded harness(es) and all 28 constructively audited `.antt` models + `GateDrain.rt`.
    let harnesses_dir = workspace_dir.join("harnesses");
    let _ = stage_harness(spec.harness_name, &harnesses_dir, seastar_root)?;
    for extra in spec.extra_harnesses {
        let _ = stage_harness(extra, &harnesses_dir, seastar_root)?;
    }
    let models_dir = workspace_dir.join("antt");
    let _ = stage_seastar_models(&models_dir)?;

    let mut pilots = BTreeMap::new();
    pilots.insert(
        spec.name.to_string(),
        ExecPilotConfig {
            header: spec.header_relpath.to_string(),
            sidecar: spec.sidecar_relpath.to_string(),
            harness: format!("harnesses/{}", spec.harness_name),
            models_dir: "antt".to_string(),
            profiles: spec.profiles.iter().map(|s| (*s).to_string()).collect(),
        },
    );
    staged_config.exec = Some(ExecConfig { pilots });
    staged_config.validate()?;

    Ok(PreparedPilotWorkspace {
        kind,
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
    spec: &SeastarPilotSpec,
) -> Result<(), SeastarError> {
    if receipt.progress.discharged_by_safety || receipt.progress.outcome != ProofStatus::Unproved {
        return Err(SeastarError::Pilot(
            "pilot receipt violated safety/progress separation (`progress.discharged_by_safety` must be false)"
                .to_string(),
        ));
    }
    if receipt.unconditional_proved || receipt.executable_outcome == ProofStatus::Proved {
        return Err(SeastarError::Pilot(format!(
            "Seastar `{}` pilot cannot promote `#219` Clang compiler boundaries to unconditional `proved`",
            spec.name
        )));
    }
    if !receipt
        .stage4_concurrency
        .active_boundary_ids
        .iter()
        .any(|id| id == CLANG_COMPILER_BOUNDARY_ID)
    {
        return Err(SeastarError::Pilot(format!(
            "pilot receipt omitted mandatory `#219` compiler boundary `{CLANG_COMPILER_BOUNDARY_ID}`"
        )));
    }
    for hook in spec.runtime_boundary_hooks {
        if !receipt
            .stage4_concurrency
            .runtime_boundary_hooks
            .iter()
            .any(|h| h == hook)
        {
            return Err(SeastarError::Pilot(format!(
                "pilot receipt omitted mandatory runtime boundary hook `{hook}`"
            )));
        }
    }
    Ok(())
}

/// Execute the full 4-stage axiom-clean Seastar executable pilot (`align` or `gate`)
/// via `contracts_exec::pilot::run_configured_pilot`.
#[allow(clippy::too_many_arguments)]
pub fn run_seastar_pilot(
    seastar_root: &Path,
    kind: SeastarPilotKind,
    profile_id: &str,
    work_dir: &Path,
    runner: &AnTTRunner,
    clang_bin: Option<PathBuf>,
    extra_include_dirs: Vec<PathBuf>,
    link_pie_executable: bool,
) -> Result<SeastarPilotRunResult, SeastarError> {
    let prepared = prepare_seastar_pilot_workspace(
        seastar_root,
        kind,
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
    assert_pilot_receipt_honesty(&receipt, pilot_spec(kind))?;

    Ok(SeastarPilotRunResult {
        pilot: kind,
        codegen_representation: CLANG_CODEGEN_REPRESENTATION.to_string(),
        workspace_dir: prepared.workspace_dir,
        anchors: prepared.anchors,
        pilot_config: prepared.pilot_config,
        receipt,
    })
}

/// Re-verify a sealed Seastar `PilotEvidenceReceipt` across all 10 invalidation
/// axes against both the staged workspace and the live Seastar checkout!
pub fn verify_seastar_pilot_receipt(
    receipt: &PilotEvidenceReceipt,
    seastar_root: &Path,
    workspace_dir: &Path,
    expected_config: &PilotConfig,
) -> InvalidationReport {
    let kind_res = SeastarPilotKind::parse(&expected_config.pilot_name);

    let live_cfg_res = strict_contained_path(seastar_root, "contracts.toml")
        .map_err(SeastarError::from)
        .and_then(|p| load_config(&p).map_err(SeastarError::from));

    let mut report = match (&live_cfg_res, &kind_res) {
        (Ok(cfg), Ok(kind)) => {
            let spec = pilot_spec(*kind);
            let mut staged_cfg = cfg.clone();
            let mut pilots = BTreeMap::new();
            pilots.insert(
                spec.name.to_string(),
                ExecPilotConfig {
                    header: spec.header_relpath.to_string(),
                    sidecar: spec.sidecar_relpath.to_string(),
                    harness: format!("harnesses/{}", spec.harness_name),
                    models_dir: "antt".to_string(),
                    profiles: spec.profiles.iter().map(|s| (*s).to_string()).collect(),
                },
            );
            staged_cfg.exec = Some(ExecConfig { pilots });
            verify_configured_pilot_receipt(receipt, workspace_dir, &staged_cfg, expected_config)
        }
        _ => InvalidationReport {
            valid: false,
            pilot_name: receipt.pilot_name.clone(),
            profile_id: receipt.profile_id.clone(),
            invalidated_axes: vec![InvalidationAxis::Receipt],
            diagnostics: vec![
                "failed to load Seastar contracts.toml or resolve pilot kind during verification"
                    .to_string(),
            ],
            receipt_sha256: receipt.receipt_sha256.clone(),
        },
    };

    let mut axes: BTreeSet<InvalidationAxis> = report.invalidated_axes.into_iter().collect();

    // Enforce #219 honesty and progress separation
    if let Ok(kind) = kind_res {
        if let Err(err) = assert_pilot_receipt_honesty(receipt, pilot_spec(kind)) {
            axes.insert(InvalidationAxis::Receipt);
            report.diagnostics.push(err.to_string());
        }
    }

    // Cross-check live `seastar_root` files so edits to the real Seastar checkout invalidate immediately!
    // Axis 1 (Source): live header
    match strict_contained_path(seastar_root, &receipt.stage1_source.header_relpath)
        .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage1_source.header_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::Source);
            report.diagnostics.push(format!(
                "live Seastar header `{}` drifted (expected {}, got {live_sha})",
                receipt.stage1_source.header_relpath, receipt.stage1_source.header_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Source);
            report
                .diagnostics
                .push(format!("live Seastar header unreadable: {e}"));
        }
    }

    // Axis 2 (Sidecar): live sidecar
    match strict_contained_path(seastar_root, &receipt.stage1_source.sidecar_relpath)
        .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage1_source.sidecar_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::Sidecar);
            report.diagnostics.push(format!(
                "live Seastar sidecar `{}` drifted (expected {}, got {live_sha})",
                receipt.stage1_source.sidecar_relpath, receipt.stage1_source.sidecar_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::Sidecar);
            report
                .diagnostics
                .push(format!("live Seastar sidecar unreadable: {e}"));
        }
    }

    // Axis 5 (AnTTLibrary): embedded Seastar manifest integrity
    if let Err(e) = verify_embedded_seastar_manifest() {
        axes.insert(InvalidationAxis::AnTTLibrary);
        report
            .diagnostics
            .push(format!("embedded Seastar AnTT manifest check failed: {e}"));
    }

    // Axis 6 (BoundaryRegistry): live boundaries.toml
    match strict_contained_path(
        seastar_root,
        &receipt.stage4_concurrency.boundary_registry_relpath,
    )
    .and_then(|p| sha256_file(&p))
    {
        Ok(live_sha) if live_sha == receipt.stage4_concurrency.boundary_registry_sha256 => {}
        Ok(live_sha) => {
            axes.insert(InvalidationAxis::BoundaryRegistry);
            report.diagnostics.push(format!(
                "live Seastar boundary registry `{}` drifted (expected {}, got {live_sha})",
                receipt.stage4_concurrency.boundary_registry_relpath,
                receipt.stage4_concurrency.boundary_registry_sha256
            ));
        }
        Err(e) => {
            axes.insert(InvalidationAxis::BoundaryRegistry);
            report
                .diagnostics
                .push(format!("live Seastar boundary registry unreadable: {e}"));
        }
    }

    // Axis 9 (ToolchainDigest): live lock/verifier file when recorded
    if let Some(ref expected_lock_sha) = receipt.toolchain.lock_file_sha256 {
        match strict_contained_path(seastar_root, &receipt.toolchain.lock_file_relpath)
            .and_then(|p| sha256_file(&p))
        {
            Ok(live_sha) if &live_sha == expected_lock_sha => {}
            Ok(live_sha) => {
                axes.insert(InvalidationAxis::ToolchainDigest);
                report.diagnostics.push(format!(
                    "live Seastar toolchain pin `{}` drifted (expected {expected_lock_sha}, got {live_sha})",
                    receipt.toolchain.lock_file_relpath
                ));
            }
            Err(e) => {
                axes.insert(InvalidationAxis::ToolchainDigest);
                report
                    .diagnostics
                    .push(format!("live Seastar toolchain pin unreadable: {e}"));
            }
        }
    }

    report.invalidated_axes = axes.into_iter().collect();
    report.valid = report.invalidated_axes.is_empty();
    report
}
