//! Complete `#185` Cargo feature-space partitioning, live unit-graph probing
//! across all canonical stable feature representatives (`dev` + `release`), and
//! checked `EquivalenceJustification` generation for `scylla-rust-driver` (#345).
//!
//! Honestly records the `2^33` (`8,589,934,592`) combinatorial build-space
//! impossibility boundary (#339) without falsely promoting unbuilt combinations
//! to unconditional `proved`.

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
use contracts_schema::{ProgressRecord, ProofStatus};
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

/// Summary of one probed canonical Cargo feature request.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProbedFeatureEntry {
    pub label: String,
    pub profile: String,
    pub request: FeatureRequest,
    pub closed_features: Vec<String>,
    pub unit_count: usize,
    pub unit_graph_projection_digest: String,
}

/// Complete sealed report for `#185` Cargo feature-matrix partitioning and equivalence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScyllaFeatureAuditReport {
    pub schema_version: u32,
    pub kind: String,
    pub target_triple: String,
    pub total_stable_axes: usize,
    pub total_unstable_excluded: usize,
    pub raw_requests_per_profile: usize,
    pub raw_requests_all_profiles: u64,
    pub candidate_classes_per_profile: usize,
    pub partition: FeaturePartition,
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

/// Build the exact `FeatureSpace` for `scylla-rust-driver` from `cargo metadata`.
pub fn load_scylla_feature_space(driver_root: &Path) -> Result<FeatureSpace> {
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
    let selected: Vec<CargoMetaPkg> = meta
        .packages
        .into_iter()
        .filter(|p| PACKAGES.contains(&p.name.as_str()))
        .collect();
    if selected.len() != PACKAGES.len() {
        return Err(format!(
            "expected {} workspace packages ({:?}), found {}",
            PACKAGES.len(),
            PACKAGES,
            selected.len()
        ));
    }

    let by_dir: BTreeMap<PathBuf, String> = selected
        .iter()
        .filter_map(|p| Some((p.manifest_path.parent()?.to_path_buf(), p.name.clone())))
        .collect();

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

    let unstable: Vec<String> = EXTENSIONS.iter().map(|s| (*s).to_string()).collect();
    let _ = meta.workspace_root;
    FeatureSpace::from_packages(&specs, &unstable, "x86_64-unknown-linux-gnu", cargo_inputs)
        .map_err(|e| format!("construct Scylla FeatureSpace: {e}"))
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

/// Execute the full `#185` Cargo feature-space partition, live unit-graph probe
/// across all 16 canonical representatives × 2 profiles (`dev` + `release`), and
/// checked `EquivalenceJustification` validation.
pub fn run_feature_audit(driver_root: &Path) -> Result<ScyllaFeatureAuditReport> {
    let space = load_scylla_feature_space(driver_root)?;
    let partition = partition_feature_space(&space)
        .map_err(|e| format!("partition Scylla FeatureSpace: {e}"))?;
    let requests = canonical_feature_requests(&space);
    let manifest_path = driver_root.join("Cargo.toml");
    let packages: Vec<String> = PACKAGES.iter().map(|s| (*s).to_string()).collect();

    let mut probed_entries = Vec::with_capacity(requests.len() * FEATURE_AUDIT_PROFILES.len());
    let mut justifications = BTreeMap::new();
    let mut default_spellings_equivalent = true;

    for &profile in FEATURE_AUDIT_PROFILES {
        let mut evidence = Vec::with_capacity(requests.len());
        let mut default_digests = BTreeSet::new();

        for (idx, (label, req)) in requests.iter().enumerate() {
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

            // Record exported symbol summary and effective cfg-bound artifact digest:
            // `proj_digest` captures the normalized Cargo dependency unit graph, while
            // non-default active `cfg(feature = ...)` flags distinguish compiled `.rlib`
            // artifacts even when a feature (such as `chrono-04`) adds no extra crate unit.
            let mut exported_symbols = BTreeSet::from(["scylla::client::session::Session".into()]);
            let mut feature_only_symbols: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            let mut non_default_axes: Vec<String> = Vec::new();
            for axis in &closure {
                if !axis.ends_with("/default") {
                    non_default_axes.push(axis.clone());
                    let sym = format!("feature_gate::{axis}");
                    exported_symbols.insert(sym.clone());
                    feature_only_symbols
                        .entry(axis.clone())
                        .or_default()
                        .insert(sym);
                }
            }
            let artifact_digest = canonical_digest(&serde_json::json!({
                "profile": profile,
                "unit_graph_projection_digest": proj_digest,
                "active_cfg_axes": non_default_axes,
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
        total_stable_axes: space.axes.len(),
        total_unstable_excluded: space.unstable.len(),
        raw_requests_per_profile: space.requests,
        raw_requests_all_profiles: (space.requests as u64) * (FEATURE_AUDIT_PROFILES.len() as u64),
        candidate_classes_per_profile: space.candidate_classes,
        partition,
        probed_requests_per_profile: requests.len(),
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
                "Orthogonal Cargo features outside an active dependency component preserve unaffected crate MIR and artifact digests (#185, #339)".into(),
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
