//! Native Rust `#185` Cargo feature combination enumerator, feature-axis
//! partitioner, and `EquivalenceJustification` generator/validator.
//!
//! Resolution and feature partitioning NEVER grant proof credit on their own
//! (`proof_status == ProofStatus::Unproved`). Equivalence classes require
//! identical lowered artifact digests, identical unit-graph projections, and
//! complete feature-only symbol accounting; any mismatch or unexamined axis
//! fails closed.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string, sha256_bytes, sha256_file,
    ProofStatus,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, OnceLock};

use crate::driver::{is_safe_cargo_identifier, valid_package, PINNED_NIGHTLY};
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
            let raw_package_id = p
                .get("id")
                .and_then(Value::as_str)
                .unwrap_or(&name);
            let package_id = normalize_package_id(raw_package_id, workspace_root);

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

    /// Decode one raw request in certification order without visiting any
    /// preceding request. Bit zero enables Cargo defaults and bit i+1
    /// selects the feature at position i.
    pub fn request_at(&self, index: usize) -> Option<FeatureRequest> {
        (index < self.requests).then(|| self.decode_request(index))
    }

    fn decode_request(&self, index: usize) -> FeatureRequest {
        let mut bits = index >> 1;
        FeatureRequest {
            defaults: index & 1 != 0,
            features: self
                .axes
                .iter()
                .filter(|_| {
                    let enabled = bits & 1 != 0;
                    bits >>= 1;
                    enabled
                })
                .cloned()
                .collect(),
        }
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
/// When `false`, collects every request in [`FeatureSpace::request_at`] order.
/// Use indexed access directly for large spaces.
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
        (0..space.requests)
            .map(|index| space.decode_request(index))
            .collect()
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

// ============================================================================
// Live Cargo `--unit-graph` Probing, Normalization, and Artifact Reconciliation
// ============================================================================

/// Replace one directory prefix while preserving the entire relative name.
pub fn normalize_path(value: &str, prefixes: &[(&str, &str)]) -> String {
    for &(prefix, token) in prefixes {
        if !prefix.is_empty() {
            if value == prefix {
                return token.to_string();
            }
            if let Some(rest) = value.strip_prefix(prefix) {
                if rest.starts_with('/') {
                    return format!("{token}{rest}");
                }
            }
        }
    }
    value.to_string()
}

/// Normalize Cargo `path+file://<workspace_root>...#pkg@ver` package IDs to `path+<workspace>...#pkg@ver`.
pub fn normalize_package_id(package_id: &str, workspace_root: &Path) -> String {
    let (source, fragment) = match package_id.split_once('#') {
        Some((s, f)) => (s, Some(f)),
        None => (package_id, None),
    };
    let root_str = workspace_root.to_string_lossy();
    let root_norm = root_str.trim_end_matches('/');
    let prefix = format!("path+file://{root_norm}");
    let normalized = normalize_path(source, &[(&prefix, "path+<workspace>")]);
    match fragment {
        Some(f) => format!("{normalized}#{f}"),
        None => normalized,
    }
}

/// Target descriptor inside a Cargo `--unit-graph` unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CargoUnitTarget {
    pub kind: Vec<String>,
    #[serde(default)]
    pub crate_types: Vec<String>,
    pub name: String,
    pub src_path: String,
    #[serde(default)]
    pub edition: String,
    #[serde(flatten)]
    pub extra: BTreeMap<String, Value>,
}

/// Profile descriptor inside a Cargo `--unit-graph` unit or artifact event.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CargoUnitProfile {
    #[serde(default)]
    pub name: String,
    pub opt_level: String,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    #[serde(flatten)]
    pub extra: BTreeMap<String, Value>,
}

/// Dependency edge inside a Cargo `--unit-graph` unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CargoUnitDependency {
    pub index: usize,
    #[serde(default)]
    pub extern_crate_name: String,
    #[serde(flatten)]
    pub extra: BTreeMap<String, Value>,
}

/// A single compilation unit in `cargo -Z unstable-options --unit-graph`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CargoUnit {
    pub pkg_id: String,
    pub target: CargoUnitTarget,
    pub profile: CargoUnitProfile,
    #[serde(default)]
    pub platform: Option<String>,
    pub mode: String,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default)]
    pub dependencies: Vec<CargoUnitDependency>,
    #[serde(flatten)]
    pub extra: BTreeMap<String, Value>,
}

/// Resolved Cargo `--unit-graph` (version 1). Resolution alone NEVER grants proof credit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CargoUnitGraph {
    pub version: u32,
    pub units: Vec<CargoUnit>,
    pub roots: Vec<usize>,
}

/// Observed Cargo `--message-format=json` compiler-artifact summary for reconciliation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CargoArtifactRecord {
    pub selected: bool,
    pub package_id: String,
    pub crate_name: String,
    pub kind: Vec<String>,
    pub features: Vec<String>,
    pub profile: CargoUnitProfile,
}

/// Construct the canonical locked library build command shared by probing and coverage builds.
pub fn library_command(
    manifest: &Path,
    target_dir: &Path,
    packages: &[String],
    profile: &str,
    features: &[String],
    defaults: bool,
    toolchain: Option<&str>,
) -> Result<Vec<String>, RustFrontendError> {
    if packages.is_empty() {
        return Err(RustFrontendError::Feature(
            "library_command requires at least one package".into(),
        ));
    }
    if !is_safe_cargo_identifier(profile) {
        return Err(RustFrontendError::Feature(format!(
            "invalid Cargo profile {profile:?}"
        )));
    }
    for pkg in packages {
        if !valid_package(pkg) {
            return Err(RustFrontendError::Feature(format!(
                "invalid Cargo package {pkg:?}"
            )));
        }
    }
    for feat in features {
        if !is_safe_cargo_identifier(feat) {
            return Err(RustFrontendError::Feature(format!(
                "invalid Cargo feature {feat:?}"
            )));
        }
    }
    let tc = toolchain.unwrap_or(PINNED_NIGHTLY);
    if !is_safe_cargo_identifier(tc) {
        return Err(RustFrontendError::Feature(format!(
            "invalid Rust toolchain {tc:?}"
        )));
    }

    let mut command = vec![
        "cargo".to_string(),
        format!("+{tc}"),
        "build".to_string(),
        "--locked".to_string(),
        "--lib".to_string(),
        "--manifest-path".to_string(),
        manifest.to_string_lossy().to_string(),
        "--target-dir".to_string(),
        target_dir.to_string_lossy().to_string(),
        "--profile".to_string(),
        profile.to_string(),
        "--message-format=json-render-diagnostics".to_string(),
    ];
    for package in packages {
        command.push("-p".to_string());
        command.push(package.clone());
    }
    if !defaults {
        command.push("--no-default-features".to_string());
    }
    if !features.is_empty() {
        let mut sorted: Vec<String> = features
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        sorted.sort();
        command.push("--features".to_string());
        command.push(sorted.join(","));
    }
    Ok(command)
}

/// Validate that `roots` are non-empty, distinct, in-bounds, and every unit in `graph.units`
/// is reachable from `roots`.
pub fn validate_unit_graph_indices(graph: &CargoUnitGraph) -> Result<(), RustFrontendError> {
    if graph.version != 1 {
        return Err(RustFrontendError::Feature(format!(
            "unsupported Cargo unit graph version {} (expected 1)",
            graph.version
        )));
    }
    if graph.roots.is_empty() {
        return Err(RustFrontendError::Feature(
            "missing selected Cargo root in unit graph".into(),
        ));
    }
    let root_set: BTreeSet<usize> = graph.roots.iter().copied().collect();
    if root_set.len() != graph.roots.len() {
        return Err(RustFrontendError::Feature(
            "duplicate selected Cargo root in unit graph".into(),
        ));
    }
    let mut reached = BTreeSet::new();
    let mut pending = graph.roots.clone();
    while let Some(index) = pending.pop() {
        if index >= graph.units.len() {
            return Err(RustFrontendError::Feature(format!(
                "invalid Cargo dependency index {index} (units len = {})",
                graph.units.len()
            )));
        }
        if reached.insert(index) {
            for dep in &graph.units[index].dependencies {
                pending.push(dep.index);
            }
        }
    }
    if reached.len() != graph.units.len() {
        return Err(RustFrontendError::Feature(format!(
            "unreachable Cargo unit(s): reached {} of {}",
            reached.len(),
            graph.units.len()
        )));
    }
    Ok(())
}

/// Run `cargo -Z unstable-options --unit-graph` for the exact build command, normalize
/// workspace and `CARGO_HOME` paths, and validate graph reachability fail-closed.
pub fn resolve_units(
    command: &[String],
    workspace_root: &Path,
    env_overrides: &BTreeMap<String, String>,
) -> Result<CargoUnitGraph, RustFrontendError> {
    resolve_selected_units(command, workspace_root, env_overrides, false)
}

/// Cargo's plural selectors omit targets whose required features are inactive.
/// This consults the same resolver as the subsequent verification build, even
/// when a package has no library and every executable is gated.
pub fn target_enabled(
    manifest: &Path,
    profile: &str,
    package: &str,
    target: &crate::driver::RustTargetKind,
    features: &[String],
    defaults: bool,
) -> Result<bool, RustFrontendError> {
    use crate::driver::RustTargetKind;
    let (selector, kind, name) = match target {
        RustTargetKind::Lib => return Ok(true),
        RustTargetKind::Bin(name) => ("--bins", "bin", name),
        RustTargetKind::Example(name) => ("--examples", "example", name),
        RustTargetKind::Bench(name) => ("--benches", "bench", name),
    };
    let root = manifest.parent().ok_or_else(|| RustFrontendError::Feature("missing manifest root".into()))?;
    let mut command = library_command(
        manifest, &root.join("build/.probe"), &[package.to_owned()], profile,
        features, defaults, None,
    )?;
    let flag = command.iter_mut().find(|s| *s == "--lib")
        .ok_or_else(|| RustFrontendError::Feature("missing library selector".into()))?;
    *flag = selector.to_owned();
    let graph = resolve_selected_units(&command, root, &BTreeMap::new(), true)?;
    Ok(graph.roots.iter().any(|&i| {
        let target = &graph.units[i].target;
        target.name == *name && target.kind.iter().any(|k| k == kind)
    }))
}

fn resolve_selected_units(
    command: &[String],
    workspace_root: &Path,
    env_overrides: &BTreeMap<String, String>,
    allow_no_targets: bool,
) -> Result<CargoUnitGraph, RustFrontendError> {
    let Some((program, rest)) = command.split_first() else {
        return Err(RustFrontendError::Feature(
            "resolve_units requires a non-empty Cargo command".into(),
        ));
    };
    let mut cmd = Command::new(program);
    cmd.current_dir(workspace_root)
        .args(rest)
        .args(["-Z", "unstable-options", "--unit-graph"]);
    for (k, v) in env_overrides {
        cmd.env(k, v);
    }
    let output = cmd.output().map_err(|source| RustFrontendError::Io {
        path: PathBuf::from(program),
        source,
    })?;
    if !output.status.success() {
        return Err(RustFrontendError::Feature(format!(
            "Cargo unit resolution failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }

    let mut graph: CargoUnitGraph = serde_json::from_slice(&output.stdout)?;
    if allow_no_targets && graph.version == 1 && graph.roots.is_empty() && graph.units.is_empty() {
        return Ok(graph);
    }
    if graph.version != 1 || graph.roots.is_empty() {
        return Err(RustFrontendError::Feature(
            "unsupported Cargo unit graph".into(),
        ));
    }

    let root_str = workspace_root.to_string_lossy().to_string();
    let cargo_home = std::env::var("CARGO_HOME")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            std::env::var("HOME")
                .ok()
                .map(|h| format!("{}/.cargo", h.trim_end_matches('/')))
        })
        .unwrap_or_default();

    let prefixes: Vec<(&str, &str)> = if cargo_home.is_empty() {
        vec![(root_str.as_str(), "<workspace>")]
    } else {
        vec![
            (root_str.as_str(), "<workspace>"),
            (cargo_home.as_str(), "<cargo-home>"),
        ]
    };

    for unit in &mut graph.units {
        unit.pkg_id = normalize_package_id(&unit.pkg_id, workspace_root);
        unit.target.src_path = normalize_path(&unit.target.src_path, &prefixes);
    }
    validate_unit_graph_indices(&graph)?;
    Ok(graph)
}

/// Probe Cargo's live `--unit-graph` resolver for a candidate feature request without
/// compiling artifacts or awarding proof credit.
pub fn probe_features(
    manifest_path: &Path,
    packages: &[String],
    profile: &str,
    features: &[String],
    defaults: bool,
    toolchain: Option<&str>,
) -> Result<CargoUnitGraph, RustFrontendError> {
    feature_probe(manifest_path, packages, profile, toolchain)(features, defaults)
}

/// Share only pinned workspace discovery within a matrix or across repeated probes.
/// Each request still checks the original manifest and resolves a fresh unit graph,
/// including repeated requests.
pub fn feature_probe<'a>(
    manifest_path: &'a Path,
    packages: &'a [String],
    profile: &'a str,
    toolchain: Option<&'a str>,
) -> impl FnMut(&[String], bool) -> Result<CargoUnitGraph, RustFrontendError> + 'a {
    let tc = toolchain.unwrap_or(PINNED_NIGHTLY);
    struct Workspace {
        manifest: PathBuf,
        contents: String,
        root: PathBuf,
    }

    let mut workspace: Option<Workspace> = None;
    move |features, defaults| {
        let contents = read_regular_to_string(manifest_path)?;
        let manifest =
            std::fs::canonicalize(manifest_path).map_err(|source| RustFrontendError::Io {
                path: manifest_path.to_path_buf(),
                source,
            })?;
        let ws = if let Some(ws) = &workspace {
            if ws.manifest != manifest || ws.contents != contents {
                return Err(RustFrontendError::Feature(format!(
                    "Cargo manifest changed during feature probing: {}",
                    manifest_path.display()
                )));
            }
            ws
        } else {
            workspace.insert(Workspace {
                root: probe_workspace_root_cached(&manifest, &contents, tc)?,
                manifest,
                contents,
            })
        };
        let command = library_command(
            &ws.manifest,
            &ws.root.join("build/.probe"),
            packages,
            profile,
            features,
            defaults,
            Some(tc),
        )?;
        let env = BTreeMap::from([("CARGO_INCREMENTAL".to_string(), "0".to_string())]);
        resolve_units(&command, &ws.root, &env)
    }
}

#[derive(Debug, Clone)]
struct CachedWorkspaceRoot {
    root: PathBuf,
    /// Snapshotted SHA-256 of every `Cargo.toml` on the ancestor chain from
    /// `manifest.parent()` up to `root` (and `None` for directories lacking one),
    /// ensuring any workspace boundary edit invalidates the cache fail-closed.
    ancestor_manifests: Vec<(PathBuf, Option<String>)>,
}

fn workspace_root_cache() -> &'static Mutex<HashMap<(PathBuf, String), CachedWorkspaceRoot>> {
    static CACHE: OnceLock<Mutex<HashMap<(PathBuf, String), CachedWorkspaceRoot>>> =
        OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn snapshot_ancestor_manifests(
    manifest: &Path,
    manifest_contents: &str,
    workspace_root: &Path,
) -> Option<Vec<(PathBuf, Option<String>)>> {
    let mut cur = manifest.parent()?;
    let mut out = Vec::new();
    loop {
        let candidate = cur.join("Cargo.toml");
        let digest = if candidate == manifest {
            Some(sha256_bytes(manifest_contents.as_bytes()))
        } else {
            match std::fs::symlink_metadata(&candidate) {
                Ok(_) => Some(sha256_file(&candidate).ok()?),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(_) => return None,
            }
        };
        out.push((candidate, digest));
        if cur == workspace_root {
            return Some(out);
        }
        cur = cur.parent()?;
    }
}

fn cached_workspace_root_matches(
    cached: &CachedWorkspaceRoot,
    manifest: &Path,
    manifest_contents: &str,
) -> bool {
    let manifest_sha = sha256_bytes(manifest_contents.as_bytes());
    for (path, expected_sha) in &cached.ancestor_manifests {
        let actual_sha = if path == manifest {
            Some(manifest_sha.clone())
        } else {
            match std::fs::symlink_metadata(path) {
                Ok(_) => match sha256_file(path) {
                    Ok(sha) => Some(sha),
                    Err(_) => return false,
                },
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(_) => return false,
            }
        };
        if &actual_sha != expected_sha {
            return false;
        }
    }
    cached.root.is_dir()
}

fn probe_workspace_root_cached(
    manifest: &Path,
    manifest_contents: &str,
    tc: &str,
) -> Result<PathBuf, RustFrontendError> {
    if !is_safe_cargo_identifier(tc) {
        return Err(RustFrontendError::Feature(format!(
            "invalid Rust toolchain {tc:?}"
        )));
    }
    let key = (manifest.to_path_buf(), tc.to_string());
    if let Some(cached) = workspace_root_cache()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&key)
        .cloned()
    {
        if cached_workspace_root_matches(&cached, manifest, manifest_contents) {
            return Ok(cached.root);
        }
    }

    let root = probe_workspace_root(manifest, tc)?;
    if let Some(ancestor_manifests) = snapshot_ancestor_manifests(manifest, manifest_contents, &root)
    {
        workspace_root_cache()
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(
                key,
                CachedWorkspaceRoot {
                    root: root.clone(),
                    ancestor_manifests,
                },
            );
    }
    Ok(root)
}

fn probe_workspace_root(manifest: &Path, tc: &str) -> Result<PathBuf, RustFrontendError> {
    if !is_safe_cargo_identifier(tc) {
        return Err(RustFrontendError::Feature(format!(
            "invalid Rust toolchain {tc:?}"
        )));
    }
    let meta_out = Command::new("cargo")
        .args([
            &format!("+{tc}"),
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
        ])
        .arg(manifest)
        .output()
        .map_err(|source| RustFrontendError::Io {
            path: PathBuf::from("cargo"),
            source,
        })?;
    if !meta_out.status.success() {
        return Err(RustFrontendError::Feature(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&meta_out.stderr).trim()
        )));
    }
    let meta: Value = serde_json::from_slice(&meta_out.stdout)?;
    meta.get("workspace_root")
        .and_then(Value::as_str)
        .map(PathBuf::from)
        .ok_or_else(|| RustFrontendError::Feature("cargo metadata missing `workspace_root`".into()))
}

// A single Cargo invocation can emit a library and its test harness.
type ArtifactIdentity = (String, String, Vec<String>, bool);
type ArtifactReconcileKey = (ArtifactIdentity, Vec<String>, String, bool, bool);

fn artifact_key(
    package_id: &str,
    crate_name: &str,
    kind: &[String],
    features: &[String],
    profile: &CargoUnitProfile,
    test_mode: bool,
) -> ArtifactReconcileKey {
    let mut sorted_features = features.to_vec();
    sorted_features.sort();
    (
        (package_id.to_string(), crate_name.to_string(), kind.to_vec(), test_mode),
        sorted_features,
        profile.opt_level.clone(),
        profile.debug_assertions,
        profile.overflow_checks,
    )
}

fn unit_reconcile_key(unit: &CargoUnit) -> ArtifactReconcileKey {
    artifact_key(
        &unit.pkg_id,
        &unit.target.name,
        &unit.target.kind,
        &unit.features,
        &unit.profile,
        unit.mode == "test",
    )
}

fn observed_key(a: &CargoArtifactRecord) -> ArtifactReconcileKey {
    artifact_key(
        &a.package_id,
        &a.crate_name,
        &a.kind,
        &a.features,
        &a.profile,
        a.profile.extra.get("test") == Some(&Value::Bool(true)),
    )
}

/// Reconcile every library, proc-macro, and build-script compiler artifact event
/// against the resolved Cargo `--unit-graph`. Fails closed on any missing, extra,
/// mismatched, or duplicate root artifact.
pub fn check_artifacts(
    graph: &CargoUnitGraph,
    artifacts: &[CargoArtifactRecord],
) -> Result<(), RustFrontendError> {
    validate_unit_graph_indices(graph)?;

    let mut observed: BTreeMap<ArtifactReconcileKey, usize> = BTreeMap::new();
    for a in artifacts {
        let key = observed_key(a);
        *observed.entry(key).or_insert(0) += 1;
    }

    let mut expected: BTreeMap<ArtifactReconcileKey, usize> = BTreeMap::new();
    for unit in &graph.units {
        // Cargo can emit an ordinary library and its test harness in one build.
        if matches!(unit.mode.as_str(), "build" | "test") {
            *expected.entry(unit_reconcile_key(unit)).or_insert(0) += 1;
        }
    }

    if expected != observed {
        return Err(RustFrontendError::Feature(
            "resolved Cargo units and compiler artifacts differ".into(),
        ));
    }

    let mut roots: BTreeMap<ArtifactReconcileKey, usize> = BTreeMap::new();
    let mut root_identities: BTreeSet<ArtifactIdentity> = BTreeSet::new();
    for &idx in &graph.roots {
        let unit = graph.units.get(idx).ok_or_else(|| {
            RustFrontendError::Feature(format!("invalid Cargo root index {idx}"))
        })?;
        let key = unit_reconcile_key(unit);
        root_identities.insert(key.0.clone());
        *roots.entry(key).or_insert(0) += 1;
    }

    let mut selected: BTreeMap<ArtifactReconcileKey, usize> = BTreeMap::new();
    let mut selected_identities: BTreeSet<ArtifactIdentity> = BTreeSet::new();
    for a in artifacts.iter().filter(|a| a.selected) {
        let key = observed_key(a);
        selected_identities.insert(key.0.clone());
        *selected.entry(key).or_insert(0) += 1;
    }

    let missing_root = roots
        .iter()
        .any(|(k, &count)| selected.get(k).copied().unwrap_or(0) < count);
    if missing_root
        || root_identities != selected_identities
        || graph.roots.len() != selected_identities.len()
    {
        return Err(RustFrontendError::Feature(
            "missing or duplicate selected Cargo root".into(),
        ));
    }

    Ok(())
}

/// Strip only selected root feature vectors from a `CargoUnitGraph`, verifying that
/// root features match `expected_closure` and no feature-bearing package has a second
/// host/build-script unit, returning the canonical SHA-256 projection digest.
pub fn project_unit_graph(
    graph: &CargoUnitGraph,
    space: &FeatureSpace,
    expected_closure: &BTreeSet<String>,
) -> Result<String, RustFrontendError> {
    validate_unit_graph_indices(graph)?;
    let mut root_pkgs: BTreeMap<usize, String> = BTreeMap::new();
    for &idx in &graph.roots {
        let unit = &graph.units[idx];
        if unit
            .platform
            .as_deref()
            .is_some_and(|p| p != space.target.as_str())
            || unit.mode != "build"
        {
            return Err(RustFrontendError::Feature(
                "unexpected Cargo target platform or mode in root unit".into(),
            ));
        }
        let pkg_name = space.package_ids.get(&unit.pkg_id).ok_or_else(|| {
            RustFrontendError::Feature(format!(
                "unexpected Cargo package `{}` in unit graph root",
                unit.pkg_id
            ))
        })?;
        root_pkgs.insert(idx, pkg_name.clone());
    }

    let mut resolved_pkg_names: Vec<String> = root_pkgs.values().cloned().collect();
    resolved_pkg_names.sort();
    if resolved_pkg_names != space.packages {
        return Err(RustFrontendError::Feature(
            "Cargo resolved different library roots than FeatureSpace".into(),
        ));
    }

    let mut actual_features = BTreeSet::new();
    for (&idx, pkg_name) in &root_pkgs {
        for feat in &graph.units[idx].features {
            actual_features.insert(format!("{pkg_name}/{feat}"));
        }
    }
    if &actual_features != expected_closure {
        return Err(RustFrontendError::Feature(format!(
            "Cargo root features {actual_features:?} differ from local closure {expected_closure:?}"
        )));
    }

    let varying_pkgs: BTreeSet<&str> = space
        .axes
        .iter()
        .filter_map(|axis| axis.split_once('/').map(|(p, _)| p))
        .collect();

    let mut projected = graph.clone();
    for (idx, unit) in projected.units.iter_mut().enumerate() {
        if root_pkgs.contains_key(&idx) {
            unit.features.clear();
        } else if let Some(pkg) = space.package_ids.get(&unit.pkg_id) {
            if varying_pkgs.contains(pkg.as_str()) {
                return Err(RustFrontendError::Feature(format!(
                    "multiple Cargo units for feature-bearing package `{pkg}`"
                )));
            }
        }
    }

    Ok(canonical_json_sha256(&projected)?)
}

/// Enumerate every raw `(defaults, features)` request in `space` whose transitive
/// local closure equals that of `request`.
pub fn enumerate_feature_aliases(
    space: &FeatureSpace,
    request: &FeatureRequest,
) -> Result<Vec<FeatureRequest>, RustFrontendError> {
    let target = space.closure(request)?;
    let mut axes: Vec<String> = target.iter().cloned().collect();
    axes.sort_by(|a, b| {
        let la = space.implications.get(a).map(Vec::len).unwrap_or(0);
        let lb = space.implications.get(b).map(Vec::len).unwrap_or(0);
        la.cmp(&lb).then_with(|| a.cmp(b))
    });

    let mut available: Vec<BTreeSet<String>> = vec![BTreeSet::new()];
    for axis in &axes {
        let mut next = available.last().unwrap().clone();
        if let Some(implied) = space.implications.get(axis) {
            next.extend(implied.iter().cloned());
        }
        available.push(next);
    }

    struct AliasSearch<'a> {
        axes: &'a [String],
        available: &'a [BTreeSet<String>],
        implications: &'a BTreeMap<String, Vec<String>>,
        target: &'a BTreeSet<String>,
        defaults: bool,
        out: Vec<FeatureRequest>,
    }

    impl AliasSearch<'_> {
        fn visit(&mut self, end: usize, chosen: &mut Vec<String>, active: &BTreeSet<String>) {
            let reachable: BTreeSet<&String> = active.union(&self.available[end]).collect();
            if !self.target.iter().all(|t| reachable.contains(t)) {
                return;
            }
            if end == 0 {
                self.out
                    .push(FeatureRequest::canonical(self.defaults, chosen.iter().cloned()));
                return;
            }
            let axis = &self.axes[end - 1];
            self.visit(end - 1, chosen, active);
            chosen.push(axis.clone());
            let mut next_active = active.clone();
            if let Some(implied) = self.implications.get(axis) {
                next_active.extend(implied.iter().cloned());
            }
            self.visit(end - 1, chosen, &next_active);
            chosen.pop();
        }
    }

    let mut out = Vec::new();
    for defaults in [false, true] {
        let initial = space.closure(&FeatureRequest {
            defaults,
            features: Vec::new(),
        })?;
        if initial.is_subset(&target) {
            let mut search = AliasSearch {
                axes: &axes,
                available: &available,
                implications: &space.implications,
                target: &target,
                defaults,
                out: Vec::new(),
            };
            let mut chosen = Vec::new();
            search.visit(axes.len(), &mut chosen, &initial);
            out.extend(search.out);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod workspace_cache_tests {
    use super::*;
    use std::fs;

    #[test]
    fn workspace_root_snapshot_matches_until_any_ancestor_manifest_changes() {
        let tmp = tempfile::tempdir().unwrap();
        let ws_root = fs::canonicalize(tmp.path()).unwrap();
        let member_dir = ws_root.join("crates/member");
        fs::create_dir_all(&member_dir).unwrap();

        let root_manifest = ws_root.join("Cargo.toml");
        let member_manifest = member_dir.join("Cargo.toml");
        fs::write(
            &root_manifest,
            "[workspace]\nmembers = [\"crates/member\"]\n",
        )
        .unwrap();
        let member_text = "[package]\nname = \"member\"\nversion = \"0.1.0\"\n";
        fs::write(&member_manifest, member_text).unwrap();

        let ancestor_manifests =
            snapshot_ancestor_manifests(&member_manifest, member_text, &ws_root).unwrap();
        let cached = CachedWorkspaceRoot {
            root: ws_root.clone(),
            ancestor_manifests,
        };
        assert!(cached_workspace_root_matches(
            &cached,
            &member_manifest,
            member_text
        ));

        // Editing member Cargo.toml invalidates the cached root.
        assert!(!cached_workspace_root_matches(
            &cached,
            &member_manifest,
            "[package]\nname = \"member\"\nversion = \"0.2.0\"\n"
        ));

        // Adding an intermediate Cargo.toml invalidates the cached root.
        let mid_manifest = ws_root.join("crates/Cargo.toml");
        fs::write(&mid_manifest, "[workspace]\n").unwrap();
        assert!(!cached_workspace_root_matches(
            &cached,
            &member_manifest,
            member_text
        ));
        fs::remove_file(&mid_manifest).unwrap();
        assert!(cached_workspace_root_matches(
            &cached,
            &member_manifest,
            member_text
        ));

        // Editing workspace root Cargo.toml invalidates the cached root.
        fs::write(&root_manifest, "[workspace]\nmembers = []\n").unwrap();
        assert!(!cached_workspace_root_matches(
            &cached,
            &member_manifest,
            member_text
        ));
    }
}
