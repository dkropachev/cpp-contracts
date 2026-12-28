//! Native Rust `#185` Cargo feature combination enumerator, feature-axis
//! partitioner, and `EquivalenceJustification` generator/validator.
//!
//! Resolution and feature partitioning NEVER grant proof credit on their own
//! (`proof_status == ProofStatus::Unproved`). Equivalence classes require
//! identical lowered artifact digests, identical unit-graph projections, and
//! complete feature-only symbol accounting; any mismatch or unexamined axis
//! fails closed.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string, sha256_file, ProofStatus,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::process::Command;

use crate::error::RustFrontendError;

/// Schema version for `EquivalenceJustification`.
pub const EQUIVALENCE_SCHEMA_VERSION: u32 = 1;

/// Kind string for `EquivalenceJustification`.
pub const EQUIVALENCE_KIND: &str = "rust-feature-equivalence-justification";

/// Declarative feature specification for a workspace package.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageFeatureSpec {
    pub name: String,
    pub package_id: String,
    /// Map from feature name -> list of enabled feature expressions (`"feat"`, `"dep/feat"`, `"dep:foo"`).
    pub features: BTreeMap<String, Vec<String>>,
    /// Map from dependency alias/name -> local workspace package name (normal non-optional target-independent deps).
    #[serde(default)]
    pub local_deps: BTreeMap<String, String>,
}

/// Exact Cargo feature space over selected workspace packages.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeatureSpace {
    pub packages: Vec<String>,
    pub axes: Vec<String>,
    pub unstable: Vec<String>,
    pub target: String,
    pub cargo_inputs: BTreeMap<String, String>,
    pub implications: BTreeMap<String, Vec<String>>,
    pub external_axes: Vec<String>,
    pub package_ids: BTreeMap<String, String>,
    pub requests: usize,
    pub candidate_classes: usize,
    pub fingerprint: String,
}

#[derive(Serialize)]
struct SpaceFingerprintPayload<'a> {
    packages: &'a [String],
    axes: &'a [String],
    unstable: &'a [String],
    target: &'a str,
    cargo_inputs: &'a BTreeMap<String, String>,
    implications: &'a BTreeMap<String, Vec<String>>,
    external_axes: &'a [String],
    package_ids: &'a BTreeMap<String, String>,
    requests: usize,
    candidate_classes: usize,
}

/// A single Cargo feature selection request (`--no-default-features` vs defaults + explicit `--features`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeatureRequest {
    pub defaults: bool,
    pub features: Vec<String>,
}

impl FeatureRequest {
    pub fn canonical(defaults: bool, features: impl IntoIterator<Item = String>) -> Self {
        let sorted: Vec<String> = features
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        Self {
            defaults,
            features: sorted,
        }
    }

    pub fn key(&self) -> Result<String, RustFrontendError> {
        Ok(canonical_json_sha256(self)?)
    }
}

/// A single bucket in the exact feature-axis partition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PartitionBucket {
    pub external_features: Vec<String>,
    pub raw_requests: usize,
    pub candidate_classes: usize,
}

/// Exact connected-component partition of a `FeatureSpace`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeaturePartition {
    pub schema_version: u32,
    pub kind: String,
    pub space_fingerprint: String,
    pub buckets: Vec<PartitionBucket>,
    pub total_requests: usize,
    pub total_candidate_classes: usize,
    /// Partitioning alone NEVER grants proof credit.
    pub proof_status: ProofStatus,
}

/// Observed compiler/lowering evidence for one feature request member.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeatureMemberEvidence {
    pub request: FeatureRequest,
    pub profile: String,
    pub lowered_artifact_digest: String,
    pub unit_graph_projection_digest: String,
    #[serde(default)]
    pub exported_symbols: BTreeSet<String>,
    /// Map from feature axis (e.g. `"crate_a/tls"`) to symbols gated exclusively by that feature.
    #[serde(default)]
    pub feature_only_symbols: BTreeMap<String, BTreeSet<String>>,
}

/// Justified equivalence class grouping feature requests with identical lowered artifacts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EquivalenceClass {
    pub class_id: String,
    pub representative: FeatureRequest,
    pub members: Vec<FeatureRequest>,
    pub lowered_artifact_digest: String,
    pub unit_graph_projection_digest: String,
    pub exported_symbols: BTreeSet<String>,
    pub accounted_feature_only_symbols: BTreeSet<String>,
}

/// Sealed `#185` feature equivalence justification record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EquivalenceJustification {
    pub schema_version: u32,
    pub kind: String,
    pub space_fingerprint: String,
    pub profile: String,
    pub classes: Vec<EquivalenceClass>,
    pub examined_requests: usize,
    pub unexamined_requests: usize,
    pub unexamined_axes: Vec<String>,
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

#[derive(Serialize)]
struct JustificationFingerprintPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    space_fingerprint: &'a str,
    profile: &'a str,
    classes: &'a [EquivalenceClass],
    examined_requests: usize,
    unexamined_requests: usize,
    unexamined_axes: &'a [String],
    proof_status: ProofStatus,
}

impl FeatureSpace {
    /// Construct a validated, transitively-closed `FeatureSpace` from workspace package specs.
    pub fn from_packages(
        packages: &[PackageFeatureSpec],
        unstable: &[String],
        target: impl Into<String>,
        cargo_inputs: BTreeMap<String, String>,
    ) -> Result<Self, RustFrontendError> {
        if packages.is_empty() {
            return Err(RustFrontendError::Feature(
                "feature space requires at least one workspace package".to_string(),
            ));
        }

        let mut selected: BTreeMap<String, &PackageFeatureSpec> = BTreeMap::new();
        for pkg in packages {
            if pkg.name.trim().is_empty() || pkg.package_id.trim().is_empty() {
                return Err(RustFrontendError::Feature(
                    "package name and package_id must be non-empty".to_string(),
                ));
            }
            if selected.insert(pkg.name.clone(), pkg).is_some() {
                return Err(RustFrontendError::Feature(format!(
                    "duplicate package `{}` in feature space",
                    pkg.name
                )));
            }
        }

        let mut declared = BTreeSet::new();
        for (name, pkg) in &selected {
            for feat in pkg.features.keys() {
                if feat.trim().is_empty() {
                    return Err(RustFrontendError::Feature(format!(
                        "package `{name}` declares an empty feature name"
                    )));
                }
                declared.insert(format!("{name}/{feat}"));
            }
        }

        let unstable_set: BTreeSet<String> = unstable.iter().cloned().collect();
        for u in &unstable_set {
            if !declared.contains(u) {
                return Err(RustFrontendError::Feature(format!(
                    "unknown unstable feature `{u}` outside declared workspace features"
                )));
            }
            if u.ends_with("/default") {
                return Err(RustFrontendError::Feature(format!(
                    "default feature `{u}` cannot be excluded as unstable"
                )));
            }
        }

        let axes: Vec<String> = declared.difference(&unstable_set).cloned().collect();
        if axes.len() >= (usize::BITS as usize - 1) {
            return Err(RustFrontendError::Feature(format!(
                "feature space has {} axes which exceeds addressable request bit width",
                axes.len()
            )));
        }

        // Compute direct local implications + external switches.
        let mut edges: BTreeMap<String, BTreeSet<String>> = axes
            .iter()
            .map(|a| {
                let mut set = BTreeSet::new();
                set.insert(a.clone());
                (a.clone(), set)
            })
            .collect();
        let mut external_axes = BTreeSet::new();

        for (name, pkg) in &selected {
            for (flag, enables) in &pkg.features {
                let source = format!("{name}/{flag}");
                if !edges.contains_key(&source) {
                    continue;
                }
                for expr in enables {
                    let target_axis = if let Some((dep, feat)) = expr.split_once('/') {
                        pkg.local_deps
                            .get(dep)
                            .map(|local_pkg| format!("{local_pkg}/{feat}"))
                    } else {
                        Some(format!("{name}/{expr}"))
                    };
                    match target_axis {
                        Some(ref tgt) if edges.contains_key(tgt) => {
                            edges.get_mut(&source).unwrap().insert(tgt.clone());
                        }
                        _ => {
                            external_axes.insert(source.clone());
                        }
                    }
                }
            }
        }

        // Transitive closure (Floyd-Warshall over feature axes).
        let axis_list: Vec<String> = edges.keys().cloned().collect();
        for mid in &axis_list {
            let mid_implied = edges[mid].clone();
            for implied in edges.values_mut() {
                if implied.contains(mid) {
                    implied.extend(mid_implied.iter().cloned());
                }
            }
        }

        let implications: BTreeMap<String, Vec<String>> = edges
            .into_iter()
            .map(|(k, v)| (k, v.into_iter().collect()))
            .collect();

        let requests = 1usize
            .checked_shl((axes.len() + 1) as u32)
            .ok_or_else(|| {
                RustFrontendError::Feature("feature request count overflowed usize".to_string())
            })?;

        let candidate_classes = count_closed_sets(&implications);

        let package_names: Vec<String> = selected.keys().cloned().collect();
        let package_ids: BTreeMap<String, String> = selected
            .values()
            .map(|p| (p.package_id.clone(), p.name.clone()))
            .collect();
        let unstable_vec: Vec<String> = unstable_set.into_iter().collect();
        let external_vec: Vec<String> = external_axes.into_iter().collect();
        let target = target.into();

        let fingerprint = canonical_json_sha256(&SpaceFingerprintPayload {
            packages: &package_names,
            axes: &axes,
            unstable: &unstable_vec,
            target: &target,
            cargo_inputs: &cargo_inputs,
            implications: &implications,
            external_axes: &external_vec,
            package_ids: &package_ids,
            requests,
            candidate_classes,
        })?;

        Ok(Self {
            packages: package_names,
            axes,
            unstable: unstable_vec,
            target,
            cargo_inputs,
            implications,
            external_axes: external_vec,
            package_ids,
            requests,
            candidate_classes,
            fingerprint,
        })
    }

    /// Build a `FeatureSpace` directly from `cargo metadata --format-version 1 --no-deps`.
    pub fn from_cargo_manifest(
        manifest_path: &Path,
        packages: &[String],
        unstable: &[String],
        target: impl Into<String>,
    ) -> Result<Self, RustFrontendError> {
        // Validate manifest is a regular non-symlink file before spawning cargo.
        let _ = read_regular_to_string(manifest_path)?;

        let output = Command::new("cargo")
            .args([
                "metadata",
                "--format-version",
                "1",
                "--no-deps",
                "--manifest-path",
            ])
            .arg(manifest_path)
            .output()
            .map_err(|source| RustFrontendError::Io {
                path: manifest_path.to_path_buf(),
                source,
            })?;

        if !output.status.success() {
            return Err(RustFrontendError::Feature(format!(
                "cargo metadata failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            )));
        }

        let meta: Value = serde_json::from_slice(&output.stdout)?;
        let workspace_root = meta
            .get("workspace_root")
            .and_then(Value::as_str)
            .map(Path::new)
            .ok_or_else(|| {
                RustFrontendError::Feature("cargo metadata missing `workspace_root`".to_string())
            })?;

        let meta_packages = meta
            .get("packages")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                RustFrontendError::Feature("cargo metadata missing `packages` array".to_string())
            })?;

        let wanted: BTreeSet<&str> = packages.iter().map(String::as_str).collect();
        let mut path_to_name: BTreeMap<String, String> = BTreeMap::new();
        for p in meta_packages {
            if let (Some(name), Some(mpath)) = (
                p.get("name").and_then(Value::as_str),
                p.get("manifest_path").and_then(Value::as_str),
            ) {
                if wanted.is_empty() || wanted.contains(name) {
                    if let Some(parent) = Path::new(mpath).parent() {
                        path_to_name.insert(parent.to_string_lossy().to_string(), name.to_string());
                    }
                }
            }
        }

        let mut specs = Vec::new();
        let mut cargo_inputs = BTreeMap::new();
        for rel_file in ["Cargo.toml", "Cargo.lock"] {
            let p = workspace_root.join(rel_file);
            if std::fs::symlink_metadata(&p).is_ok() {
                let digest = sha256_file(&p)?;
                cargo_inputs.insert(rel_file.to_string(), digest);
            }
        }

        for p in meta_packages {
            let name = p
                .get("name")
                .and_then(Value::as_str)
                .unwrap_or_default()
                .to_string();
            if !wanted.is_empty() && !wanted.contains(name.as_str()) {
                continue;
            }
            let package_id = p
                .get("id")
                .and_then(Value::as_str)
                .unwrap_or(&name)
                .to_string();

            let mut features = BTreeMap::new();
            if let Some(fobj) = p.get("features").and_then(Value::as_object) {
                for (fname, fvals) in fobj {
                    let list = fvals
                        .as_array()
                        .map(|arr| {
                            arr.iter()
                                .filter_map(Value::as_str)
                                .map(ToString::to_string)
                                .collect()
                        })
                        .unwrap_or_default();
                    features.insert(fname.clone(), list);
                }
            }

            let mut local_deps = BTreeMap::new();
            if let Some(deps) = p.get("dependencies").and_then(Value::as_array) {
                for dep in deps {
                    let is_normal = dep.get("kind").map(Value::is_null).unwrap_or(true);
                    let is_optional = dep
                        .get("optional")
                        .and_then(Value::as_bool)
                        .unwrap_or(false);
                    let has_target = !dep.get("target").map(Value::is_null).unwrap_or(true);
                    if is_normal && !is_optional && !has_target {
                        if let Some(dep_path) = dep.get("path").and_then(Value::as_str) {
                            if let Some(local_pkg) = path_to_name.get(dep_path) {
                                let alias = dep
                                    .get("rename")
                                    .and_then(Value::as_str)
                                    .or_else(|| dep.get("name").and_then(Value::as_str))
                                    .unwrap_or(local_pkg);
                                local_deps.insert(alias.to_string(), local_pkg.clone());
                            }
                        }
                    }
                }
            }

            if let Some(mpath) = p.get("manifest_path").and_then(Value::as_str) {
                let mp = Path::new(mpath);
                if let Ok(rel) = mp.strip_prefix(workspace_root) {
                    let digest = sha256_file(mp)?;
                    cargo_inputs.insert(rel.to_string_lossy().replace('\\', "/"), digest);
                }
            }

            specs.push(PackageFeatureSpec {
                name,
                package_id,
                features,
                local_deps,
            });
        }

        if !wanted.is_empty() && specs.len() != wanted.len() {
            return Err(RustFrontendError::Feature(
                "one or more requested packages were not found in Cargo metadata".to_string(),
            ));
        }

        Self::from_packages(&specs, unstable, target, cargo_inputs)
    }

    /// Compute the exact transitive feature closure for a `FeatureRequest`.
    pub fn closure(&self, request: &FeatureRequest) -> Result<BTreeSet<String>, RustFrontendError> {
        let axis_set: BTreeSet<&str> = self.axes.iter().map(String::as_str).collect();
        for f in &request.features {
            if !axis_set.contains(f.as_str()) {
                return Err(RustFrontendError::Feature(format!(
                    "feature request contains undeclared or unstable axis `{f}`"
                )));
            }
        }
        let mut active = BTreeSet::new();
        for axis in &self.axes {
            let selected = request.features.iter().any(|f| f == axis)
                || (request.defaults && axis.ends_with("/default"));
            if selected {
                if let Some(implied) = self.implications.get(axis) {
                    active.extend(implied.iter().cloned());
                }
            }
        }
        Ok(active)
    }
}

fn pick_branch_axis(
    implications: &BTreeMap<String, Vec<String>>,
    remaining: &BTreeSet<String>,
) -> String {
    remaining
        .iter()
        .max_by(|a, b| {
            let la = implications.get(*a).map(Vec::len).unwrap_or(0);
            let lb = implications.get(*b).map(Vec::len).unwrap_or(0);
            la.cmp(&lb).then_with(|| a.cmp(b))
        })
        .expect("remaining set must be non-empty")
        .clone()
}

fn branch_split(
    implications: &BTreeMap<String, Vec<String>>,
    remaining: &BTreeSet<String>,
) -> (BTreeSet<String>, BTreeSet<String>, BTreeSet<String>) {
    let axis = pick_branch_axis(implications, remaining);
    let implied_set: BTreeSet<String> = implications
        .get(&axis)
        .map(|v| v.iter().cloned().collect())
        .unwrap_or_default();
    let forced: BTreeSet<String> = remaining.intersection(&implied_set).cloned().collect();
    let excluded: BTreeSet<String> = remaining
        .iter()
        .filter(|name| {
            implications
                .get(*name)
                .map(|v| v.iter().any(|x| x == &axis))
                .unwrap_or(false)
        })
        .cloned()
        .collect();
    let off: BTreeSet<String> = remaining.difference(&excluded).cloned().collect();
    let on: BTreeSet<String> = remaining.difference(&forced).cloned().collect();
    (off, on, forced)
}

fn count_closed_sets(implications: &BTreeMap<String, Vec<String>>) -> usize {
    fn recurse(
        implications: &BTreeMap<String, Vec<String>>,
        remaining: BTreeSet<String>,
        memo: &mut HashMap<Vec<String>, usize>,
    ) -> usize {
        if remaining.is_empty() {
            return 1;
        }
        let key: Vec<String> = remaining.iter().cloned().collect();
        if let Some(&cached) = memo.get(&key) {
            return cached;
        }
        let (off, on, _) = branch_split(implications, &remaining);
        let total = recurse(implications, off, memo) + recurse(implications, on, memo);
        memo.insert(key, total);
        total
    }
    let all: BTreeSet<String> = implications.keys().cloned().collect();
    let mut memo = HashMap::new();
    recurse(implications, all, &mut memo)
}

/// Enumerate Cargo feature requests in deterministic order.
///
/// When `representatives_only` is `true`, yields one closed-set representative per
/// candidate equivalence class (with `defaults = false` and explicit implied set).
/// When `false`, yields all `2^(|axes| + 1)` raw `(defaults, features)` requests.
pub fn enumerate_requests(space: &FeatureSpace, representatives_only: bool) -> Vec<FeatureRequest> {
    if representatives_only {
        fn collect(
            implications: &BTreeMap<String, Vec<String>>,
            remaining: BTreeSet<String>,
            enabled: BTreeSet<String>,
            out: &mut Vec<FeatureRequest>,
        ) {
            if remaining.is_empty() {
                out.push(FeatureRequest {
                    defaults: false,
                    features: enabled.into_iter().collect(),
                });
                return;
            }
            let (off, on, forced) = branch_split(implications, &remaining);
            collect(implications, off, enabled.clone(), out);
            let mut next_enabled = enabled;
            next_enabled.extend(forced);
            collect(implications, on, next_enabled, out);
        }
        let mut out = Vec::with_capacity(space.candidate_classes);
        let all: BTreeSet<String> = space.implications.keys().cloned().collect();
        collect(&space.implications, all, BTreeSet::new(), &mut out);
        out
    } else {
        let mut out = Vec::with_capacity(space.requests);
        let n = space.axes.len();
        for mask in 0..space.requests {
            let defaults = (mask >> n) != 0;
            let features = space
                .axes
                .iter()
                .enumerate()
                .filter_map(|(i, axis)| {
                    if (mask & (1usize << i)) != 0 {
                        Some(axis.clone())
                    } else {
                        None
                    }
                })
                .collect();
            out.push(FeatureRequest { defaults, features });
        }
        out
    }
}

/// Partition the feature space into exact connected components over external switches,
/// independently verifying total raw requests and total candidate classes.
pub fn partition_feature_space(space: &FeatureSpace) -> Result<FeaturePartition, RustFrontendError> {
    let mut effects: Vec<BTreeSet<String>> = space
        .implications
        .values()
        .map(|v| v.iter().cloned().collect())
        .collect();

    let mut defaults_effect = BTreeSet::new();
    for axis in &space.axes {
        if axis.ends_with("/default") {
            if let Some(implied) = space.implications.get(axis) {
                defaults_effect.extend(implied.iter().cloned());
            }
        }
    }
    effects.push(defaults_effect);

    // Group overlapping effects into connected components.
    let mut components: Vec<(BTreeSet<String>, Vec<BTreeSet<String>>)> = Vec::new();
    for effect in effects {
        let mut members = vec![effect.clone()];
        let mut domain = effect.clone();
        let mut remaining = Vec::new();
        for (prev_domain, prev_members) in components {
            if !prev_domain.is_disjoint(&effect) {
                domain.extend(prev_domain);
                members.extend(prev_members);
            } else {
                remaining.push((prev_domain, prev_members));
            }
        }
        remaining.push((domain, members));
        components = remaining;
    }

    let external: BTreeSet<String> = space.external_axes.iter().cloned().collect();
    let mut buckets: BTreeMap<Vec<String>, (usize, usize)> = BTreeMap::new();
    buckets.insert(Vec::new(), (1, 1));

    for (_, members) in components {
        let mut closures: BTreeMap<BTreeSet<String>, usize> = BTreeMap::new();
        closures.insert(BTreeSet::new(), 1);
        for effect in members {
            let snapshot: Vec<(BTreeSet<String>, usize)> =
                closures.iter().map(|(k, v)| (k.clone(), *v)).collect();
            for (flags, count) in snapshot {
                let mut merged = flags;
                merged.extend(effect.iter().cloned());
                *closures.entry(merged).or_insert(0) += count;
            }
        }
        let mut req_counts: BTreeMap<Vec<String>, usize> = BTreeMap::new();
        let mut cls_counts: BTreeMap<Vec<String>, usize> = BTreeMap::new();
        for (flags, count) in closures {
            let ext_key: Vec<String> = flags.intersection(&external).cloned().collect();
            *req_counts.entry(ext_key.clone()).or_insert(0) += count;
            *cls_counts.entry(ext_key).or_insert(0) += 1;
        }
        let mut next_buckets: BTreeMap<Vec<String>, (usize, usize)> = BTreeMap::new();
        for (left, (raw_l, cls_l)) in buckets {
            for (right, &raw_r) in &req_counts {
                let cls_r = cls_counts[right];
                let mut combined: BTreeSet<String> = left.iter().cloned().collect();
                combined.extend(right.iter().cloned());
                let key: Vec<String> = combined.into_iter().collect();
                let entry = next_buckets.entry(key).or_insert((0, 0));
                entry.0 += raw_l * raw_r;
                entry.1 += cls_l * cls_r;
            }
        }
        buckets = next_buckets;
    }

    let total_requests: usize = buckets.values().map(|(r, _)| *r).sum();
    let total_candidate_classes: usize = buckets.values().map(|(_, c)| *c).sum();

    if total_requests != space.requests || total_candidate_classes != space.candidate_classes {
        return Err(RustFrontendError::Feature(format!(
            "inconsistent Cargo feature partition: got ({total_requests}, {total_candidate_classes}) vs expected ({}, {})",
            space.requests, space.candidate_classes
        )));
    }

    let bucket_list = buckets
        .into_iter()
        .map(
            |(external_features, (raw_requests, candidate_classes))| PartitionBucket {
                external_features,
                raw_requests,
                candidate_classes,
            },
        )
        .collect();

    Ok(FeaturePartition {
        schema_version: 1,
        kind: "rust-feature-partition".to_string(),
        space_fingerprint: space.fingerprint.clone(),
        buckets: bucket_list,
        total_requests,
        total_candidate_classes,
        proof_status: ProofStatus::Unproved,
    })
}

/// Build a sealed `EquivalenceJustification` from observed per-request lowering evidence.
///
/// Groups members ONLY when their `lowered_artifact_digest`,
/// `unit_graph_projection_digest`, and `exported_symbols` are identical, and
/// accounts for every feature-only symbol on every active axis.
pub fn build_equivalence_justification(
    space: &FeatureSpace,
    profile: impl Into<String>,
    evidence: &[FeatureMemberEvidence],
) -> Result<EquivalenceJustification, RustFrontendError> {
    let profile = profile.into();
    if profile.trim().is_empty() {
        return Err(RustFrontendError::EquivalenceViolation(
            "profile name must be non-empty".to_string(),
        ));
    }
    if evidence.is_empty() {
        return Err(RustFrontendError::EquivalenceViolation(
            "cannot build equivalence justification from empty evidence".to_string(),
        ));
    }

    let mut seen_requests = BTreeSet::new();
    let mut covered_axes = BTreeSet::new();

    // First pass: validate per-member feature_only_symbols declarations and build
    // the canonical expected feature-only symbol set per axis across ALL evidence items.
    let mut canonical_axis_symbols: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in evidence {
        for (axis, syms) in &item.feature_only_symbols {
            if !space.axes.iter().any(|a| a == axis) {
                return Err(RustFrontendError::EquivalenceViolation(format!(
                    "feature_only_symbols references undeclared axis `{axis}`"
                )));
            }
            if let Some(prev) = canonical_axis_symbols.get(axis) {
                if prev != syms {
                    return Err(RustFrontendError::EquivalenceViolation(format!(
                        "inconsistent feature_only_symbols declared across evidence items for axis `{axis}`"
                    )));
                }
            } else {
                canonical_axis_symbols.insert(axis.clone(), syms.clone());
            }
        }
    }

    #[allow(clippy::type_complexity)]
    let mut groups: BTreeMap<
        (String, String),
        (
            Vec<FeatureRequest>,
            BTreeSet<String>,
            BTreeSet<String>,
        ),
    > = BTreeMap::new();

    for item in evidence {
        if item.profile != profile {
            return Err(RustFrontendError::EquivalenceViolation(format!(
                "evidence profile `{}` does not match target profile `{profile}`",
                item.profile
            )));
        }
        if !is_valid_sha256_hex(&item.lowered_artifact_digest) {
            return Err(RustFrontendError::EquivalenceViolation(format!(
                "invalid lowered_artifact_digest `{}`",
                item.lowered_artifact_digest
            )));
        }
        if !is_valid_sha256_hex(&item.unit_graph_projection_digest) {
            return Err(RustFrontendError::EquivalenceViolation(format!(
                "invalid unit_graph_projection_digest `{}`",
                item.unit_graph_projection_digest
            )));
        }
        let canonical_req =
            FeatureRequest::canonical(item.request.defaults, item.request.features.clone());
        let closure = space.closure(&canonical_req)?;
        if !seen_requests.insert(canonical_req.clone()) {
            return Err(RustFrontendError::EquivalenceViolation(format!(
                "duplicate feature request in evidence: {canonical_req:?}"
            )));
        }
        covered_axes.extend(closure.iter().cloned());

        // Enforce cross-member feature-only symbol accounting consistently:
        // Every active axis's canonical feature-only symbols MUST be present in
        // `exported_symbols`, even if this item omitted `axis` from its local map.
        let mut active_feature_only = BTreeSet::new();
        for (axis, syms) in &canonical_axis_symbols {
            if closure.contains(axis) {
                for sym in syms {
                    if !item.exported_symbols.contains(sym) {
                        return Err(RustFrontendError::EquivalenceViolation(format!(
                            "active feature axis `{axis}` is missing required feature-only symbol `{sym}` in exported_symbols"
                        )));
                    }
                    active_feature_only.insert(sym.clone());
                }
            }
        }
        // Reject feature-only symbols leaking when none of the axes providing them are active.
        for (axis, syms) in &canonical_axis_symbols {
            if !closure.contains(axis) {
                for sym in syms {
                    if item.exported_symbols.contains(sym) && !active_feature_only.contains(sym) {
                        return Err(RustFrontendError::EquivalenceViolation(format!(
                            "inactive feature axis `{axis}` leaked feature-only symbol `{sym}` into exported_symbols"
                        )));
                    }
                }
            }
        }

        let group_key = (
            item.lowered_artifact_digest.clone(),
            item.unit_graph_projection_digest.clone(),
        );
        match groups.get_mut(&group_key) {
            Some((members, expected_syms, accounted)) => {
                if *expected_syms != item.exported_symbols {
                    return Err(RustFrontendError::EquivalenceViolation(format!(
                        "members with identical lowered_artifact_digest `{}` disagree on exported_symbols",
                        item.lowered_artifact_digest
                    )));
                }
                members.push(canonical_req);
                accounted.extend(active_feature_only);
            }
            None => {
                groups.insert(
                    group_key,
                    (
                        vec![canonical_req],
                        item.exported_symbols.clone(),
                        active_feature_only,
                    ),
                );
            }
        }
    }

    let mut classes = Vec::with_capacity(groups.len());
    for ((artifact_digest, proj_digest), (mut members, exported_symbols, accounted)) in groups {
        members.sort();
        let representative = members[0].clone();
        let class_id = canonical_json_sha256(&(
            &profile,
            &artifact_digest,
            &proj_digest,
            &exported_symbols,
        ))?;
        classes.push(EquivalenceClass {
            class_id,
            representative,
            members,
            lowered_artifact_digest: artifact_digest,
            unit_graph_projection_digest: proj_digest,
            exported_symbols,
            accounted_feature_only_symbols: accounted,
        });
    }
    classes.sort_by(|a, b| a.class_id.cmp(&b.class_id));

    let examined_requests = seen_requests.len();
    let unexamined_requests = space.requests.saturating_sub(examined_requests);
    let unexamined_axes: Vec<String> = space
        .axes
        .iter()
        .filter(|axis| !covered_axes.contains(*axis))
        .cloned()
        .collect();

    let proof_status = ProofStatus::Unproved;
    let fingerprint = canonical_json_sha256(&JustificationFingerprintPayload {
        schema_version: EQUIVALENCE_SCHEMA_VERSION,
        kind: EQUIVALENCE_KIND,
        space_fingerprint: &space.fingerprint,
        profile: &profile,
        classes: &classes,
        examined_requests,
        unexamined_requests,
        unexamined_axes: &unexamined_axes,
        proof_status,
    })?;

    Ok(EquivalenceJustification {
        schema_version: EQUIVALENCE_SCHEMA_VERSION,
        kind: EQUIVALENCE_KIND.to_string(),
        space_fingerprint: space.fingerprint.clone(),
        profile,
        classes,
        examined_requests,
        unexamined_requests,
        unexamined_axes,
        proof_status,
        fingerprint,
    })
}

/// Fail-closed validator for an `EquivalenceJustification` against the `FeatureSpace`
/// and observed `FeatureMemberEvidence`.
///
/// When `require_complete` is `true`, rejects any justification with
/// `unexamined_requests > 0` or non-empty `unexamined_axes`.
pub fn validate_equivalence_justification(
    justification: &EquivalenceJustification,
    space: &FeatureSpace,
    evidence: &[FeatureMemberEvidence],
    require_complete: bool,
) -> Result<(), RustFrontendError> {
    if justification.schema_version != EQUIVALENCE_SCHEMA_VERSION {
        return Err(RustFrontendError::EquivalenceViolation(format!(
            "unsupported justification schema_version {}",
            justification.schema_version
        )));
    }
    if justification.kind != EQUIVALENCE_KIND {
        return Err(RustFrontendError::EquivalenceViolation(format!(
            "unexpected justification kind {:?}",
            justification.kind
        )));
    }
    if justification.space_fingerprint != space.fingerprint {
        return Err(RustFrontendError::EquivalenceViolation(
            "justification space_fingerprint does not match FeatureSpace".to_string(),
        ));
    }
    if justification.proof_status != ProofStatus::Unproved {
        return Err(RustFrontendError::EquivalenceViolation(format!(
            "feature equivalence justification must have proof_status=unproved (got {})",
            justification.proof_status
        )));
    }

    let expected_fp = canonical_json_sha256(&JustificationFingerprintPayload {
        schema_version: justification.schema_version,
        kind: &justification.kind,
        space_fingerprint: &justification.space_fingerprint,
        profile: &justification.profile,
        classes: &justification.classes,
        examined_requests: justification.examined_requests,
        unexamined_requests: justification.unexamined_requests,
        unexamined_axes: &justification.unexamined_axes,
        proof_status: justification.proof_status,
    })?;
    if justification.fingerprint != expected_fp {
        return Err(RustFrontendError::EquivalenceViolation(format!(
            "equivalence justification fingerprint mismatch: expected {expected_fp}, found {}",
            justification.fingerprint
        )));
    }

    // Recompute independently from raw evidence and verify exact structural match.
    let recomputed = build_equivalence_justification(space, &justification.profile, evidence)?;
    if recomputed.fingerprint != justification.fingerprint {
        return Err(RustFrontendError::EquivalenceViolation(
            "retained equivalence justification differs from independently recomputed evidence"
                .to_string(),
        ));
    }

    if require_complete
        && (justification.unexamined_requests > 0 || !justification.unexamined_axes.is_empty())
    {
        return Err(RustFrontendError::EquivalenceViolation(format!(
            "incomplete feature coverage: {} unexamined request(s), unexamined axes: {:?}",
            justification.unexamined_requests, justification.unexamined_axes
        )));
    }

    Ok(())
}
