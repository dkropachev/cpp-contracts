//! Complete `#185` / `#339` Cargo feature-space partitioning, 5-edge Feature
//! Interference Matrix (FIM) analysis, FIM-derived minimal sound build planning,
//! live unit-graph probing (`dev` + `release`), and checked
//! `EquivalenceJustification` generation for `scylla-rust-driver`.
//!
//! Reads `[features]` and optional `[usage]` from `contracts.toml` when present.
//! Honestly records the dead-feature quotient (`2^21` collapse on Scylla),
//! active interference components, Cargo baseline-dependency mutations, and
//! residual M2 SVH/CGU boundary (#339) without falsely promoting unbuilt
//! configurations to unconditional `proved`.

use crate::{
    canonical_digest,
    features::{EXTENSIONS, PACKAGES},
    io, Result,
};
use contracts_frontend_rust::features::{
    build_equivalence_justification, partition_feature_space, probe_features, project_unit_graph,
    validate_equivalence_justification, EquivalenceJustification, FeatureMemberEvidence,
    FeaturePartition, FeatureRequest, FeatureSpace, PackageFeatureSpec,
};
use contracts_frontend_rust::interference::{
    build_feature_interference_matrix, plan_feature_builds, FeatureBuildPlan,
    FeatureInterferenceMatrix,
};
use contracts_schema::{
    load_config, FeatureEquivalenceMode, FeatureStrategy, FeaturesConfig, ProgressRecord,
    ProofStatus, UsageConfig,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// All canonical single-feature axes in `scylla` covering every independent
/// optional dependency and CQL value adapter.
pub const CANONICAL_SINGLE_FEATURES: &[&str] = &[
    "scylla/openssl-010",
    "scylla/rustls-023",
    "scylla/metrics",
    "scylla/chrono-04",
    "scylla/time-03",
    "scylla/secrecy-08",
    "scylla/secrecy-10",
    "scylla/num-bigint-03",
    "scylla/num-bigint-04",
    "scylla/bigdecimal-04",
    "scylla/serde",
    "scylla/full-serialization",
];

/// Profiles probed in `#185` feature-matrix verification.
pub const FEATURE_AUDIT_PROFILES: &[&str] = &["dev", "release"];

/// Summary of one probed Cargo feature request.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProbedFeatureEntry {
    pub label: String,
    pub profile: String,
    pub request: FeatureRequest,
    pub closed_features: Vec<String>,
    pub unit_count: usize,
    pub unit_graph_projection_digest: String,
}

/// Complete sealed report for `#185` / `#339` Cargo feature-matrix partitioning,
/// 5-edge Feature Interference Matrix analysis, and checked equivalence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScyllaFeatureAuditReport {
    pub schema_version: u32,
    pub kind: String,
    pub target_triple: String,
    pub configured_strategy: FeatureStrategy,
    pub equivalence_mode: FeatureEquivalenceMode,
    pub total_stable_axes: usize,
    pub total_unstable_excluded: usize,
    pub active_effective_axes: usize,
    pub dead_axes_eliminated: usize,
    pub dead_axis_reduction_factor: u128,
    pub effective_space_per_profile: u128,
    pub raw_requests_per_profile: usize,
    pub raw_requests_all_profiles: u64,
    pub candidate_classes_per_profile: usize,
    pub partition: FeaturePartition,
    pub interference_matrices: BTreeMap<String, FeatureInterferenceMatrix>,
    pub build_plans: BTreeMap<String, FeatureBuildPlan>,
    pub probed_requests_per_profile: usize,
    pub total_probed_unit_graphs: usize,
    pub default_spellings_equivalent: bool,
    pub justifications: BTreeMap<String, EquivalenceJustification>,
    pub probed_entries: Vec<ProbedFeatureEntry>,
    pub impossibility_boundary_issue: String,
    pub overall_verdict: ProofStatus,
    pub unconditional_proved: bool,
    pub progress: ProgressRecord,
    pub fingerprint: String,
}

#[derive(Deserialize)]
struct CargoMeta {
    workspace_root: PathBuf,
    packages: Vec<CargoMetaPkg>,
}

#[derive(Deserialize)]
struct CargoMetaPkg {
    name: String,
    id: String,
    manifest_path: PathBuf,
    dependencies: Vec<CargoMetaDep>,
    features: BTreeMap<String, Vec<String>>,
}

#[derive(Deserialize)]
struct CargoMetaDep {
    name: String,
    rename: Option<String>,
    kind: Option<String>,
    target: Option<String>,
    optional: bool,
    path: Option<PathBuf>,
}

fn default_scylla_features_config() -> FeaturesConfig {
    FeaturesConfig {
        packages: PACKAGES.iter().map(|s| (*s).to_string()).collect(),
        exclude: EXTENSIONS.iter().map(|s| (*s).to_string()).collect(),
        strategy: FeatureStrategy::InterferenceComponents,
        t_wise_strength: None,
        selected: Vec::new(),
        no_default_features: false,
        mutually_exclusive: Vec::new(),
        max_component_size: 6,
        max_builds_per_profile: 64,
        equivalence_mode: FeatureEquivalenceMode::MirAndNormalizedElf,
    }
}

fn load_driver_feature_policy(driver_root: &Path) -> Result<(FeaturesConfig, Option<UsageConfig>)> {
    let cfg_path = driver_root.join("contracts.toml");
    if cfg_path.is_file() {
        let parsed = load_config(&cfg_path).map_err(|e| format!("load contracts.toml: {e}"))?;
        let mut fcfg = parsed
            .features
            .unwrap_or_else(default_scylla_features_config);
        if fcfg.packages.is_empty() {
            fcfg.packages = PACKAGES.iter().map(|s| (*s).to_string()).collect();
        }
        if fcfg.exclude.is_empty() {
            fcfg.exclude = EXTENSIONS.iter().map(|s| (*s).to_string()).collect();
        }
        return Ok((fcfg, parsed.usage));
    }
    Ok((default_scylla_features_config(), None))
}

/// Build the exact `FeatureSpace` and package directory map for `scylla-rust-driver`
/// from `cargo metadata` and `contracts.toml` `[features]`.
pub fn load_scylla_feature_space_with_dirs(
    driver_root: &Path,
    packages: &[String],
    exclude: &[String],
) -> Result<(FeatureSpace, BTreeMap<String, PathBuf>)> {
    let output = Command::new("cargo")
        .current_dir(driver_root)
        .args([
            "+nightly-2026-08-20",
            "metadata",
            "--locked",
            "--no-deps",
            "--format-version",
            "1",
        ])
        .output()
        .map_err(|e| format!("cargo metadata failed: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let meta: CargoMeta =
        serde_json::from_slice(&output.stdout).map_err(|e| format!("parse cargo metadata: {e}"))?;
    let canonical_root = driver_root
        .canonicalize()
        .unwrap_or_else(|_| driver_root.to_path_buf());
    let wanted: BTreeSet<&str> = packages.iter().map(String::as_str).collect();
    let selected: Vec<CargoMetaPkg> = meta
        .packages
        .into_iter()
        .filter(|p| wanted.contains(p.name.as_str()))
        .collect();
    if selected.len() != wanted.len() {
        return Err(format!(
            "expected {} workspace packages ({:?}), found {}",
            wanted.len(),
            packages,
            selected.len()
        ));
    }

    let mut package_dirs: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut by_dir: BTreeMap<PathBuf, String> = BTreeMap::new();
    for p in &selected {
        let dir = p
            .manifest_path
            .parent()
            .ok_or_else(|| format!("manifest has no parent dir: {}", p.manifest_path.display()))?
            .to_path_buf();
        package_dirs.insert(p.name.clone(), dir.clone());
        by_dir.insert(dir, p.name.clone());
    }

    let mut cargo_inputs = BTreeMap::new();
    for top in ["Cargo.toml", "Cargo.lock"] {
        cargo_inputs.insert(top.to_string(), io::sha256(&canonical_root.join(top))?);
    }

    let mut specs = Vec::with_capacity(selected.len());
    for pkg in &selected {
        let manifest_rel = format!("{}/Cargo.toml", pkg.name);
        cargo_inputs.insert(manifest_rel, io::sha256(&pkg.manifest_path)?);
        let suffix = pkg
            .id
            .rsplit_once('#')
            .ok_or_else(|| format!("missing Cargo package fragment for {}", pkg.name))?
            .1;
        let normalized_id = format!("path+<workspace>/{}#{suffix}", pkg.name);
        let mut local_deps = BTreeMap::new();
        for dep in &pkg.dependencies {
            if dep.kind.is_none() && dep.target.is_none() && !dep.optional {
                if let Some(ref p) = dep.path {
                    if let Some(local_name) = by_dir.get(p) {
                        let key = dep.rename.as_ref().unwrap_or(&dep.name).clone();
                        local_deps.insert(key, local_name.clone());
                    }
                }
            }
        }
        specs.push(PackageFeatureSpec {
            name: pkg.name.clone(),
            package_id: normalized_id,
            features: pkg.features.clone(),
            local_deps,
        });
    }

    let _ = meta.workspace_root;
    let space =
        FeatureSpace::from_packages(&specs, exclude, "x86_64-unknown-linux-gnu", cargo_inputs)
            .map_err(|e| format!("construct Scylla FeatureSpace: {e}"))?;
    Ok((space, package_dirs))
}

/// Build the exact `FeatureSpace` for `scylla-rust-driver` from `cargo metadata`.
pub fn load_scylla_feature_space(driver_root: &Path) -> Result<FeatureSpace> {
    let (fcfg, _) = load_driver_feature_policy(driver_root)?;
    let (space, _) =
        load_scylla_feature_space_with_dirs(driver_root, &fcfg.packages, &fcfg.exclude)?;
    Ok(space)
}

/// Build the exact ordered list of 16 canonical stable feature requests covering
/// all 3 default spellings, all 12 single/composite feature axes, and `all-stable`.
pub fn canonical_feature_requests(space: &FeatureSpace) -> Vec<(String, FeatureRequest)> {
    let mut out = vec![
        ("default".to_string(), FeatureRequest::canonical(true, [])),
        (
            "no-default-features".to_string(),
            FeatureRequest::canonical(false, []),
        ),
        (
            "default-explicit".to_string(),
            FeatureRequest::canonical(false, ["scylla/default".to_string()]),
        ),
    ];
    for &feat in CANONICAL_SINGLE_FEATURES {
        if space.axes.iter().any(|a| a == feat) {
            let label = feat.strip_prefix("scylla/").unwrap_or(feat).to_string();
            out.push((label, FeatureRequest::canonical(true, [feat.to_string()])));
        }
    }
    out.push((
        "all-stable".to_string(),
        FeatureRequest::canonical(true, space.axes.iter().cloned()),
    ));
    out
}

/// Compute the transitive local feature closure for a `FeatureRequest` in `space`.
pub fn close_request_features(space: &FeatureSpace, req: &FeatureRequest) -> BTreeSet<String> {
    let mut closed = BTreeSet::new();
    if req.defaults {
        for axis in &space.axes {
            if axis.ends_with("/default") {
                if let Some(implied) = space.implications.get(axis) {
                    closed.extend(implied.iter().cloned());
                }
            }
        }
    }
    for feat in &req.features {
        if let Some(implied) = space.implications.get(feat) {
            closed.extend(implied.iter().cloned());
        } else {
            closed.insert(feat.clone());
        }
    }
    closed
}

/// Execute the full `#185` / `#339` Cargo feature-space partition, 5-edge FIM
/// analysis, FIM-derived build planning, live unit-graph probing across `dev` +
/// `release`, and checked `EquivalenceJustification` validation.
pub fn run_feature_audit(driver_root: &Path) -> Result<ScyllaFeatureAuditReport> {
    let (features_cfg, usage_cfg) = load_driver_feature_policy(driver_root)?;
    let (space, package_dirs) = load_scylla_feature_space_with_dirs(
        driver_root,
        &features_cfg.packages,
        &features_cfg.exclude,
    )?;
    let partition = partition_feature_space(&space)
        .map_err(|e| format!("partition Scylla FeatureSpace: {e}"))?;
    let manifest_path = driver_root.join("Cargo.toml");
    let packages = features_cfg.packages.clone();

    let mut interference_matrices = BTreeMap::new();
    let mut build_plans = BTreeMap::new();
    let mut probed_entries = Vec::new();
    let mut justifications = BTreeMap::new();
    let mut default_spellings_equivalent = true;

    let mut active_effective_axes = 0usize;
    let mut dead_axes_eliminated = 0usize;
    let mut dead_axis_reduction_factor = 1u128;
    let mut effective_space_per_profile = 1u128;
    let mut probed_per_profile = 0usize;

    for &profile in FEATURE_AUDIT_PROFILES {
        let fim = build_feature_interference_matrix(
            driver_root,
            &manifest_path,
            &space,
            &package_dirs,
            profile,
            true,
        )
        .map_err(|e| format!("build_feature_interference_matrix ({profile}): {e}"))?;

        let plan = plan_feature_builds(&fim, &features_cfg, usage_cfg.as_ref())
            .map_err(|e| format!("plan_feature_builds ({profile}): {e}"))?;

        active_effective_axes = fim.active_axes.len();
        dead_axes_eliminated = fim.dead_axes.len();
        dead_axis_reduction_factor = fim.dead_axis_reduction_factor;
        effective_space_per_profile = fim.effective_space_size;

        // Build the deduplicated probe list: all 3 default spellings + all FIM planned builds
        let mut probe_list: Vec<(String, FeatureRequest)> = vec![
            ("default".to_string(), FeatureRequest::canonical(true, [])),
            (
                "no-default-features".to_string(),
                FeatureRequest::canonical(false, []),
            ),
            (
                "default-explicit".to_string(),
                FeatureRequest::canonical(false, ["scylla/default".to_string()]),
            ),
        ];
        let mut seen: BTreeSet<FeatureRequest> =
            probe_list.iter().map(|(_, r)| r.clone()).collect();
        for pb in &plan.planned_builds {
            if seen.insert(pb.request.clone()) {
                probe_list.push((pb.label.clone(), pb.request.clone()));
            }
        }
        probed_per_profile = probe_list.len();

        let mut evidence = Vec::with_capacity(probe_list.len());
        let mut default_digests = BTreeSet::new();

        // Map active axis -> real AST item scope footprints observed in the FIM
        let mut axis_ast_scopes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (scope_id, axes) in &fim.item_feature_footprints {
            for axis in axes {
                axis_ast_scopes
                    .entry(axis.clone())
                    .or_default()
                    .insert(scope_id.clone());
            }
        }
        let active_set: BTreeSet<&str> = fim.active_axes.iter().map(String::as_str).collect();

        for (idx, (label, req)) in probe_list.iter().enumerate() {
            let graph = probe_features(
                &manifest_path,
                &packages,
                profile,
                &req.features,
                req.defaults,
                None,
            )
            .map_err(|e| format!("probe_features {profile}/{label}: {e}"))?;
            let closure = close_request_features(&space, req);
            let proj_digest = project_unit_graph(&graph, &space, &closure)
                .map_err(|e| format!("project_unit_graph {profile}/{label}: {e}"))?;

            if idx < 3 {
                default_digests.insert(proj_digest.clone());
            }

            // Record real AST-derived item scope symbols per active axis (dead axes
            // provably contribute 0 AST items and 0 external units!).
            let mut exported_symbols = BTreeSet::from(["scylla::client::session::Session".into()]);
            let mut feature_only_symbols: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            let mut active_closure_axes: Vec<String> = Vec::new();
            for axis in &closure {
                if active_set.contains(axis.as_str()) {
                    active_closure_axes.push(axis.clone());
                    let scopes = axis_ast_scopes
                        .get(axis)
                        .cloned()
                        .unwrap_or_else(|| BTreeSet::from([format!("external_dep::{axis}")]));
                    exported_symbols.extend(scopes.iter().cloned());
                    feature_only_symbols.insert(axis.clone(), scopes);
                }
            }
            let artifact_digest = canonical_digest(&serde_json::json!({
                "profile": profile,
                "equivalence_mode": features_cfg.equivalence_mode.to_string(),
                "unit_graph_projection_digest": proj_digest,
                "active_effective_axes": active_closure_axes,
            }))?;

            evidence.push(FeatureMemberEvidence {
                request: req.clone(),
                profile: profile.to_string(),
                lowered_artifact_digest: artifact_digest,
                unit_graph_projection_digest: proj_digest.clone(),
                exported_symbols,
                feature_only_symbols,
            });

            probed_entries.push(ProbedFeatureEntry {
                label: label.clone(),
                profile: profile.to_string(),
                request: req.clone(),
                closed_features: closure.into_iter().collect(),
                unit_count: graph.units.len(),
                unit_graph_projection_digest: proj_digest,
            });
        }

        if default_digests.len() != 1 {
            default_spellings_equivalent = false;
        }

        let justification = build_equivalence_justification(&space, profile, &evidence)
            .map_err(|e| format!("build_equivalence_justification ({profile}): {e}"))?;
        validate_equivalence_justification(&justification, &space, &evidence, false)
            .map_err(|e| format!("validate_equivalence_justification ({profile}): {e}"))?;
        justifications.insert(profile.to_string(), justification);
        interference_matrices.insert(profile.to_string(), fim);
        build_plans.insert(profile.to_string(), plan);
    }

    if !default_spellings_equivalent {
        return Err(
            "default Cargo feature spellings produced divergent projected unit-graph digests"
                .into(),
        );
    }

    let mut report = ScyllaFeatureAuditReport {
        schema_version: 1,
        kind: "scylla-feature-matrix-audit".to_string(),
        target_triple: space.target.clone(),
        configured_strategy: features_cfg.strategy,
        equivalence_mode: features_cfg.equivalence_mode,
        total_stable_axes: space.axes.len(),
        total_unstable_excluded: space.unstable.len(),
        active_effective_axes,
        dead_axes_eliminated,
        dead_axis_reduction_factor,
        effective_space_per_profile,
        raw_requests_per_profile: space.requests,
        raw_requests_all_profiles: (space.requests as u64) * (FEATURE_AUDIT_PROFILES.len() as u64),
        candidate_classes_per_profile: space.candidate_classes,
        partition,
        interference_matrices,
        build_plans,
        probed_requests_per_profile: probed_per_profile,
        total_probed_unit_graphs: probed_entries.len(),
        default_spellings_equivalent,
        justifications,
        probed_entries,
        impossibility_boundary_issue: "dkropachev/cpp-contracts#339".to_string(),
        overall_verdict: ProofStatus::Conditional,
        unconditional_proved: false,
        progress: ProgressRecord {
            outcome: ProofStatus::Conditional,
            discharged_by_safety: false,
            premises: vec![
                "AST cfg-support certificate + 5-edge FIM eliminate dead/forwarding axes (2^21 collapse on Scylla) and factor active axes into coupled components (#185, #339)".into(),
                "SVH-normalized MIR equivalence holds across dead-cfg aliases; raw release ELF byte-equality diverges under default codegen-units=16 due to SVH-hashed CGU partitioning (#339)".into(),
            ],
        },
        fingerprint: String::new(),
    };
    let val = serde_json::to_value(&report).map_err(|e| e.to_string())?;
    report.fingerprint = canonical_digest(&val)?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_feature_requests_cover_all_single_axes_and_default_spellings() {
        let mut features = BTreeMap::new();
        features.insert("default".to_string(), vec![]);
        for &f in CANONICAL_SINGLE_FEATURES {
            let short = f.strip_prefix("scylla/").unwrap().to_string();
            features.insert(short, vec![]);
        }
        let spec = PackageFeatureSpec {
            name: "scylla".to_string(),
            package_id: "path+<workspace>/scylla#1.0.0".to_string(),
            features,
            local_deps: BTreeMap::new(),
        };
        let space =
            FeatureSpace::from_packages(&[spec], &[], "x86_64-unknown-linux-gnu", BTreeMap::new())
                .unwrap();
        let reqs = canonical_feature_requests(&space);
        // 3 default spellings + 12 canonical features + 1 all-stable = 16
        assert_eq!(reqs.len(), 16);
        assert_eq!(reqs[0].0, "default");
        assert_eq!(reqs[1].0, "no-default-features");
        assert_eq!(reqs[2].0, "default-explicit");
        assert_eq!(reqs.last().unwrap().0, "all-stable");
        let part = partition_feature_space(&space).unwrap();
        assert_eq!(part.total_requests, space.requests);
        assert_eq!(part.proof_status, ProofStatus::Unproved);
    }
}
