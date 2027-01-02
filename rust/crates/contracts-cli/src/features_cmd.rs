//! `contracts features` — generic Feature Interference Matrix (FIM) analyzer,
//! minimal sound build-plan generator, and consumer/user-specific verification
//! slicer (`#185`, `#339`).

mod certify;

use contracts_frontend_rust::{
    build_feature_interference_matrix, extract_consumer_features_from_manifest,
    plan_feature_builds, shrink_verification_for_usage, FeatureBuildPlan,
    FeatureInterferenceMatrix, FeatureSpace, PackageFeatureSpec, ProfileCoverage,
    UsageVerificationSlice, WorkspaceCoverageReport,
};
use contracts_schema::{
    atomic_write_json, discover_config, load_config, to_pretty_canonical_json_string,
    ContractsConfig, ExitCode, FeatureEquivalenceMode, FeatureStrategy, FeaturesConfig,
    UsageConfig,
};
use serde::Deserialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::cli::{Cli, FeaturesArgs, FeaturesCommand, OutputFormat};
use crate::resolve_root;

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
    targets: Vec<CargoMetaTarget>,
    features: BTreeMap<String, Vec<String>>,
}

#[derive(Deserialize)]
struct CargoMetaTarget {
    src_path: PathBuf,
    kind: Vec<String>,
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

struct LoadedWorkspaceFeatures {
    workspace_root: PathBuf,
    manifest_path: PathBuf,
    space: FeatureSpace,
    package_dirs: BTreeMap<String, PathBuf>,
    features_cfg: FeaturesConfig,
    usage_cfg: Option<UsageConfig>,
}

fn load_config_optional(cli: &Cli, root: &Path) -> Result<Option<ContractsConfig>, String> {
    if let Some(ref p) = cli.config {
        return load_config(p).map(Some).map_err(|e| e.to_string());
    }
    match discover_config(root) {
        Ok(p) => load_config(&p).map(Some).map_err(|e| e.to_string()),
        Err(_) => Ok(None),
    }
}

fn default_features_config() -> FeaturesConfig {
    FeaturesConfig {
        packages: Vec::new(),
        exclude: Vec::new(),
        strategy: FeatureStrategy::InterferenceComponents,
        t_wise_strength: None,
        selected: Vec::new(),
        no_default_features: false,
        mutually_exclusive: Vec::new(),
        max_component_size: 6,
        max_builds_per_profile: 64,
        equivalence_mode: FeatureEquivalenceMode::MirAndNormalizedElf,
        target_kinds: Vec::new(),
    }
}

impl CargoMetaTarget {
    fn selected(&self, kinds: &[String]) -> bool {
        self.kind.iter().any(|kind| match kind.as_str() {
            "lib" | "rlib" | "staticlib" | "cdylib" | "dylib" | "proc-macro" => {
                kinds.is_empty() || kinds.iter().any(|k| k == "lib" || k == "proc-macro")
            }
            _ => kinds.contains(kind),
        })
    }
}

// A package can load code below its manifest through an entry point
// elsewhere. Both the manifest and every selected target path contribute
// to inference. Keep all candidates when multiple packages overlap.
fn source_packages(
    root: &Path,
    packages: &[CargoMetaPkg],
    sources: &[String],
    kinds: Option<&[String]>,
) -> Result<BTreeSet<String>, String> {
    let mut owners: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
    for package in packages {
        let manifest = package
            .manifest_path
            .canonicalize()
            .map_err(|e| format!("cannot resolve manifest for {}: {e}", package.name))?;
        let dir = manifest
            .parent()
            .ok_or("package manifest has no directory")?;
        for target in package
            .targets
            .iter()
            .filter(|t| kinds.is_none_or(|k| t.selected(k)))
        {
            owners
                .entry(dir.to_owned())
                .or_default()
                .insert(package.name.clone());
            // Cargo may preserve ".." in a custom [lib].path.
            if let Ok(src) = target.src_path.canonicalize() {
                if let Some(parent) = src.parent() {
                    owners
                        .entry(parent.to_owned())
                        .or_default()
                        .insert(package.name.clone());
                }
                owners.entry(src).or_default().insert(package.name.clone());
            }
        }
    }
    let mut inferred = BTreeSet::new();
    for source in sources {
        let path = root
            .join(source)
            .canonicalize()
            .map_err(|e| format!("cannot resolve source root {source}: {e}"))?;
        let mut matches = owners
            .iter()
            .filter(|(p, _)| p.starts_with(&path))
            .peekable();
        if matches.peek().is_some() {
            for (_, names) in matches {
                inferred.extend(names.iter().cloned());
            }
        } else if let Some(names) = path.ancestors().find_map(|p| owners.get(p)) {
            // A member's source directory belongs to its closest owner,
            // even if the outer workspace also contains a root package.
            inferred.extend(names.iter().cloned());
        } else if kinds.is_none() {
            return Err(format!("no Cargo target covers source root {source}"));
        }
        // Explicit certification also checks every source root against
        // the compiler's loaded files, including paths outside this map.
    }
    Ok(inferred)
}

fn load_workspace_features(
    cli: &Cli,
    root: &Path,
    override_packages: &[String],
    override_exclude: &[String],
    certify: bool,
) -> Result<LoadedWorkspaceFeatures, String> {
    let config = load_config_optional(cli, root)?;
    let mut features_cfg = config
        .as_ref()
        .and_then(|c| c.features.clone())
        .unwrap_or_else(default_features_config);
    let usage_cfg = config.as_ref().and_then(|c| c.usage.clone());

    if !override_packages.is_empty() {
        features_cfg.packages = override_packages.to_vec();
    }
    if !override_exclude.is_empty() {
        features_cfg.exclude = override_exclude.to_vec();
    }

    let manifest_path = root.join("Cargo.toml");
    let output = Command::new("cargo")
        .current_dir(root)
        .args(["metadata", "--no-deps", "--format-version", "1"])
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
    let ws_root = meta
        .workspace_root
        .canonicalize()
        .unwrap_or_else(|_| meta.workspace_root.clone());

    let mut wanted_pkgs: BTreeSet<String> = features_cfg.packages.iter().cloned().collect();
    if certify && wanted_pkgs.is_empty() {
        // Neither manifest locations nor entry point paths bound the set
        // of modules that can be loaded by #[path], cfg or expansion.
        // Only an explicit package list may narrow the compiled universe.
        wanted_pkgs = meta
            .packages
            .iter()
            .filter(|p| {
                p.targets
                    .iter()
                    .any(|t| t.selected(&features_cfg.target_kinds))
            })
            .map(|p| p.name.clone())
            .collect();
        if wanted_pkgs.is_empty() {
            return Err("no workspace package has a selected Cargo target".into());
        }
    } else if let Some(cfg) = config
        .as_ref()
        .filter(|_| certify || wanted_pkgs.is_empty())
    {
        let inferred = source_packages(
            root,
            &meta.packages,
            &cfg.project.source_roots,
            certify.then_some(features_cfg.target_kinds.as_slice()),
        )?;
        if wanted_pkgs.is_empty() {
            wanted_pkgs = inferred;
        } else if let Some(missing) = inferred.difference(&wanted_pkgs).next() {
            return Err(format!("feature selection omits source package {missing}"));
        }
    }

    let selected: Vec<CargoMetaPkg> = meta
        .packages
        .into_iter()
        .filter(|p| wanted_pkgs.is_empty() || wanted_pkgs.contains(&p.name))
        .collect();
    if selected.is_empty() {
        return Err(format!(
            "no workspace packages matched selection {:?}",
            wanted_pkgs
        ));
    }

    let mut package_dirs = BTreeMap::new();
    let mut by_dir = BTreeMap::new();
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
        let p = ws_root.join(top);
        if p.is_file() {
            let digest = contracts_schema::sha256_file(&p).map_err(|e| e.to_string())?;
            cargo_inputs.insert(top.to_string(), digest);
        }
    }

    let mut specs = Vec::with_capacity(selected.len());
    for pkg in &selected {
        let rel_manifest = pkg
            .manifest_path
            .strip_prefix(&ws_root)
            .unwrap_or(&pkg.manifest_path)
            .to_string_lossy()
            .replace('\\', "/");
        if pkg.manifest_path.is_file() {
            let digest =
                contracts_schema::sha256_file(&pkg.manifest_path).map_err(|e| e.to_string())?;
            cargo_inputs.insert(rel_manifest, digest);
        }
        let suffix = pkg
            .id
            .rsplit_once('#')
            .map(|(_, s)| s)
            .unwrap_or(pkg.name.as_str());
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

    let space = FeatureSpace::from_packages(
        &specs,
        &features_cfg.exclude,
        "x86_64-unknown-linux-gnu",
        cargo_inputs,
    )
    .map_err(|e| format!("construct FeatureSpace: {e}"))?;

    Ok(LoadedWorkspaceFeatures {
        workspace_root: ws_root,
        manifest_path,
        space,
        package_dirs,
        features_cfg,
        usage_cfg,
    })
}

fn render_fim_human(fim: &FeatureInterferenceMatrix, out: &mut impl Write) -> std::io::Result<()> {
    writeln!(out, "Feature Interference Matrix ({})", fim.profile)?;
    writeln!(
        out,
        "  Raw requests / profile   : {}",
        fim.raw_requests_per_profile
    )?;
    writeln!(
        out,
        "  Cargo local closures     : {}",
        fim.candidate_closures_per_profile
    )?;
    writeln!(
        out,
        "  Dead/forwarding axes     : {} (reduction factor: {}x)",
        fim.dead_axes.len(),
        fim.dead_axis_reduction_factor
    )?;
    writeln!(
        out,
        "  Active effective axes    : {} (effective space: {})",
        fim.active_axes.len(),
        fim.effective_space_size
    )?;
    writeln!(
        out,
        "  Negated (non-monotonic)  : {:?}",
        fim.negated_axes
    )?;
    writeln!(
        out,
        "  Cargo resolution linear  : {}",
        fim.cargo_resolution_linear
    )?;
    if !fim.baseline_dependency_mutations.is_empty() {
        writeln!(out, "  Baseline dep mutations   :")?;
        for m in &fim.baseline_dependency_mutations {
            writeln!(
                out,
                "    - {} <= {:?} (+features: {:?})",
                m.crate_id, m.mutating_axes, m.added_features
            )?;
        }
    }
    writeln!(
        out,
        "  Interference edges       : {}",
        fim.edges.len()
    )?;
    for e in &fim.edges {
        writeln!(
            out,
            "    - {} <-> {} ({} reason(s))",
            e.axis_a,
            e.axis_b,
            e.reasons.len()
        )?;
    }
    writeln!(
        out,
        "  Connected components     : {}",
        fim.components.len()
    )?;
    for c in &fim.components {
        writeln!(
            out,
            "    - {}: {:?} ({} states, negated={}, edges={})",
            c.component_id, c.axes, c.state_count, c.has_negation, c.edge_count
        )?;
    }
    Ok(())
}

fn render_plan_human(plan: &FeatureBuildPlan, out: &mut impl Write) -> std::io::Result<()> {
    writeln!(
        out,
        "Feature Build Plan ({}, strategy={})",
        plan.profile, plan.strategy
    )?;
    writeln!(
        out,
        "  Raw space -> effective   : {} -> {} ({} dead axes eliminated)",
        plan.raw_space_size, plan.effective_space_size, plan.dead_axes_eliminated
    )?;
    writeln!(
        out,
        "  Component states covered : {}/{} (complete_for_strategy={})",
        plan.component_states_planned,
        plan.component_states_total,
        plan.mathematically_complete_for_strategy
    )?;
    writeln!(
        out,
        "  Planned builds           : {}",
        plan.planned_builds.len()
    )?;
    writeln!(
        out,
        "  Unplanned raw requests   : {} (equivalence {})",
        plan.unplanned_raw_requests, plan.proof_status
    )?;
    for (idx, b) in plan.planned_builds.iter().enumerate() {
        writeln!(
            out,
            "    {:2}. [{:18}] {:32} defaults={} features={:?}",
            idx + 1,
            b.role,
            b.label,
            b.request.defaults,
            b.request.features
        )?;
    }
    Ok(())
}

fn render_slice_human(slice: &UsageVerificationSlice, out: &mut impl Write) -> std::io::Result<()> {
    writeln!(
        out,
        "User-Specific Verification Slice ({}, profile={})",
        slice.consumer_name, slice.profile
    )?;
    writeln!(
        out,
        "  Feature space            : {} raw -> {} effective -> {} shrunk (pin_features={})",
        slice.original_raw_feature_configs,
        slice.original_effective_feature_configs,
        slice.shrunk_feature_configs,
        slice.pin_features
    )?;
    writeln!(
        out,
        "  Relevant active axes     : {:?}",
        slice.relevant_active_axes
    )?;
    writeln!(
        out,
        "  Pruned irrelevant axes   : {:?}",
        slice.pruned_irrelevant_axes
    )?;
    writeln!(
        out,
        "  Definitions reachable    : {}/{} (shrunk {:.2}%)",
        slice.reachable_definitions_count,
        slice.total_workspace_definitions,
        slice.definition_shrink_percent
    )?;
    writeln!(
        out,
        "  Instances reachable      : {}/{} (shrunk {:.2}%)",
        slice.reachable_instances_count,
        slice.total_workspace_instances,
        slice.instance_shrink_percent
    )?;
    writeln!(
        out,
        "  Boundary edges reachable : {}/{} (shrunk {:.2}%)",
        slice.reachable_boundaries_count,
        slice.total_workspace_boundaries,
        slice.boundary_shrink_percent
    )?;
    writeln!(
        out,
        "  Reachable crates         : {:?}",
        slice.reachable_crates
    )?;
    Ok(())
}

fn load_profile_coverage_from_json(path: &Path, profile_id: &str) -> Result<ProfileCoverage, String> {
    let bytes = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    // Support either full WorkspaceCoverageReport or single ProfileCoverage JSON
    if let Ok(ws) = serde_json::from_slice::<WorkspaceCoverageReport>(&bytes) {
        return ws
            .profiles
            .into_iter()
            .find(|p| p.id == profile_id)
            .ok_or_else(|| format!("profile `{profile_id}` not found in {}", path.display()));
    }
    if let Ok(prof) = serde_json::from_slice::<ProfileCoverage>(&bytes) {
        return Ok(prof);
    }
    // Also support raw `cpp-contracts-rustc-driver` directory of per-crate receipts!
    Err(format!(
        "could not parse `{}` as WorkspaceCoverageReport or ProfileCoverage JSON",
        path.display()
    ))
}

fn load_profile_coverage_from_receipt_dir(
    dir: &Path,
    profile_id: &str,
) -> Result<ProfileCoverage, String> {
    use contracts_frontend_rust::{
        CoverageDefinition, CoverageExpansion, CoverageInstance, CoverageInvocation,
        CoverageReexport, CoverageUseEdge,
    };

    let mut invocations = BTreeMap::new();
    let mut definitions = BTreeMap::new();
    let mut instances = BTreeMap::new();
    let mut reexports = Vec::new();

    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir {}: {e}", dir.display()))?;
    for entry in entries {
        let p = entry.map_err(|e| e.to_string())?.path();
        if p.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let val: Value = serde_json::from_slice(
            &fs::read(&p).map_err(|e| format!("read {}: {e}", p.display()))?,
        )
        .map_err(|e| format!("parse {}: {e}", p.display()))?;
        let Some(cname) = val.get("crate_name").and_then(Value::as_str) else {
            continue;
        };
        let Some(cov) = val.get("coverage") else {
            continue;
        };
        let crate_hash = cov
            .get("crate_hash")
            .and_then(Value::as_str)
            .unwrap_or_default()
            .to_string();
        let unit = format!("{cname}:{crate_hash}");
        invocations.insert(
            unit.clone(),
            CoverageInvocation {
                crate_hash,
                crate_name: cname.to_string(),
                target_triple: val
                    .get("target_triple")
                    .and_then(Value::as_str)
                    .unwrap_or("x86_64-unknown-linux-gnu")
                    .to_string(),
                pointer_width: val
                    .get("pointer_width")
                    .and_then(Value::as_u64)
                    .unwrap_or(64) as u16,
                opt_level: val
                    .get("opt_level")
                    .and_then(Value::as_str)
                    .unwrap_or("0")
                    .to_string(),
                debug_assertions: val
                    .get("debug_assertions")
                    .and_then(Value::as_bool)
                    .unwrap_or(true),
                overflow_checks: val
                    .get("overflow_checks")
                    .and_then(Value::as_bool)
                    .unwrap_or(true),
                panic: val
                    .get("panic")
                    .and_then(Value::as_str)
                    .unwrap_or("unwind")
                    .to_string(),
                features: val
                    .get("features")
                    .and_then(Value::as_array)
                    .map(|a| {
                        a.iter()
                            .filter_map(Value::as_str)
                            .map(String::from)
                            .collect()
                    })
                    .unwrap_or_default(),
                mir_stage: val
                    .get("mir_stage")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_string(),
                rustc_args: Vec::new(),
                inputs: BTreeMap::new(),
                imports: BTreeMap::new(),
                rlib_archive_sha256: None,
            },
        );

        if let Some(defs) = cov.get("definitions").and_then(Value::as_array) {
            for d in defs {
                let id = d
                    .get("id")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_string();
                let name = d
                    .get("name")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_string();
                let uses: Vec<CoverageUseEdge> = d
                    .get("uses")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .map(|u| CoverageUseEdge {
                                kind: u
                                    .get("kind")
                                    .and_then(Value::as_str)
                                    .unwrap_or_default()
                                    .to_string(),
                                target: u
                                    .get("target")
                                    .and_then(Value::as_str)
                                    .filter(|s| !s.is_empty())
                                    .map(String::from),
                                detail: u
                                    .get("detail")
                                    .and_then(Value::as_str)
                                    .unwrap_or_default()
                                    .to_string(),
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let expansion: Vec<CoverageExpansion> = d
                    .get("expansion")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .filter_map(|e| {
                                Some(CoverageExpansion {
                                    macro_id: e.get("macro")?.as_str()?.to_string(),
                                    kind: e.get("kind")?.as_str()?.to_string(),
                                })
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let lowering_error = d
                    .get("lowering_error")
                    .and_then(Value::as_str)
                    .map(String::from);
                let outcome = if lowering_error.is_some() {
                    "unsupported".to_string()
                } else {
                    "unproved".to_string()
                };
                definitions.insert(
                    id,
                    CoverageDefinition {
                        source_file: contracts_frontend_rust::coverage::coverage_source_file(d)
                            .map_err(|e| e.to_string())?,
                        unit: unit.clone(),
                        name,
                        kind: d
                            .get("kind")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        stage: d
                            .get("stage")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        visibility: d
                            .get("visibility")
                            .and_then(Value::as_str)
                            .map(String::from),
                        implements: d
                            .get("implements")
                            .and_then(Value::as_str)
                            .map(String::from),
                        expansion,
                        uses,
                        lowering_error,
                        annotation: None,
                        outcome,
                        rlib_artifact_sha256: None,
                        boundaries: d.get("boundaries").cloned(),
                    },
                );
            }
        }

        if let Some(inst_val) = cov.get("instances") {
            let mut insert_inst = |fallback_id: Option<&str>, inst: &Value| {
                let sym = inst
                    .get("symbol")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_string();
                let id = inst
                    .get("id")
                    .and_then(Value::as_str)
                    .or(fallback_id)
                    .unwrap_or(&sym)
                    .to_string();
                instances.insert(
                    id,
                    CoverageInstance {
                        unit: unit.clone(),
                        symbol: sym,
                        definition: inst
                            .get("definition")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        name: inst
                            .get("name")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        kind: inst
                            .get("kind")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        args: inst
                            .get("args")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        uses: inst
                            .get("uses")
                            .and_then(Value::as_array)
                            .map(|a| {
                                a.iter()
                                    .filter_map(Value::as_str)
                                    .map(String::from)
                                    .collect()
                            })
                            .unwrap_or_default(),
                        rlib_artifact_sha256: None,
                    },
                );
            };
            if let Some(arr) = inst_val.as_array() {
                for inst in arr {
                    insert_inst(None, inst);
                }
            } else if let Some(obj) = inst_val.as_object() {
                for (k, inst) in obj {
                    insert_inst(Some(k.as_str()), inst);
                }
            }
        }

        if let Some(re_arr) = cov.get("reexports").and_then(Value::as_array) {
            for r in re_arr {
                if let (Some(target), Some(name)) = (
                    r.get("target").and_then(Value::as_str),
                    r.get("name").and_then(Value::as_str),
                ) {
                    reexports.push(CoverageReexport {
                        unit: unit.clone(),
                        module: r
                            .get("module")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        alias: r
                            .get("alias")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                        target: target.to_string(),
                        name: name.to_string(),
                        kind: r
                            .get("kind")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_string(),
                    });
                }
            }
        }
    }

    // Filter out any `instance.uses` pointing to external/unloaded instances (so DependencyGraph builds cleanly)
    let known_inst_ids: BTreeSet<String> = instances.keys().cloned().collect();
    for inst in instances.values_mut() {
        inst.uses.retain(|u| known_inst_ids.contains(u));
    }

    if definitions.is_empty() {
        return Err(format!(
            "no rustc_driver coverage receipts found in {}",
            dir.display()
        ));
    }

    Ok(ProfileCoverage {
        id: profile_id.to_string(),
        status: "ok".to_string(),
        command: Vec::new(),
        invocations,
        artifacts: Vec::new(),
        definitions,
        instances,
        reexports,
        declarations: BTreeMap::new(),
        unsafe_impls: Vec::new(),
        unit_graph: None,
        counts: BTreeMap::new(),
        roots: Vec::new(),
        reachable_nodes: 0,
        reachable_boundaries: 0,
        edges: 0,
    })
}

pub(crate) struct VerificationPlan {
    pub fingerprint: String,
    pub requests: Vec<(Vec<String>, bool)>,
}

pub(crate) fn compute_feature_plan_cells(
    cli: &Cli,
    root: &Path,
    profile: &str,
    profile_features: &[String],
) -> Result<VerificationPlan, String> {
    verification_requests(&live_build_plan(cli, root, profile)?, profile_features)
}

pub(crate) fn live_build_plan(
    cli: &Cli,
    root: &Path,
    profile: &str,
) -> Result<FeatureBuildPlan, String> {
    let loaded = load_workspace_features(cli, root, &[], &[], false)?;
    let fim = build_feature_interference_matrix(
        &loaded.workspace_root,
        &loaded.manifest_path,
        &loaded.space,
        &loaded.package_dirs,
        profile,
        true,
    )
    .map_err(|e| e.to_string())?;
    plan_feature_builds(&fim, &loaded.features_cfg, loaded.usage_cfg.as_ref())
        .map_err(|e| e.to_string())
}

pub(crate) fn verification_requests(plan: &FeatureBuildPlan, profile_features: &[String]) -> Result<VerificationPlan, String> {
    let mut cells = Vec::new();
    for build in &plan.planned_builds {
        let mut feats: Vec<String> = build.request.features.clone();
        feats.extend_from_slice(profile_features);
        feats.sort();
        feats.dedup();
        cells.push((feats, !build.request.defaults));
    }
    if cells.is_empty() {
        return Err("empty Rust feature plan".into());
    }
    let fingerprint = contracts_schema::canonical_json_sha256(&(&plan.fingerprint, &cells))
        .map_err(|e| e.to_string())?;
    Ok(VerificationPlan { fingerprint, requests: cells })
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &FeaturesArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "{msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let res = match &args.command {
        FeaturesCommand::Certify {
            profile,
            expected,
            max_requests,
            request_index,
        } => {
            match certify::run(
                cli,
                &root,
                profile,
                expected.as_deref(),
                *max_requests,
                request_index,
                out,
            ) {
                Ok(true) => return ExitCode::Pass,
                Ok(false) => return ExitCode::GateFailed,
                Err(error) => Err(error),
            }
        }
        FeaturesCommand::Reconcile(args) => {
            match crate::verify_cmd::reconcile::run(cli, &root, args, out) {
                Ok(failures) if !failures.is_empty() => {
                    for failure in failures {
                        let _ = writeln!(err, "contracts features reconcile: {failure}");
                    }
                    return ExitCode::GateFailed;
                }
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            }
        }
        FeaturesCommand::Analyze {
            profile,
            packages,
            exclude,
            no_cargo_probe,
        } => (|| -> Result<(), String> {
            let loaded = load_workspace_features(cli, &root, packages, exclude, false)?;
            let fim = build_feature_interference_matrix(
                &loaded.workspace_root,
                &loaded.manifest_path,
                &loaded.space,
                &loaded.package_dirs,
                profile,
                !*no_cargo_probe,
            )
            .map_err(|e| e.to_string())?;
            if let Some(ref out_dir) = cli.output {
                let p = out_dir.join("feature-interference-matrix.json");
                atomic_write_json(&p, &fim).map_err(|e| e.to_string())?;
            }
            match cli.format {
                OutputFormat::Json => {
                    let s = to_pretty_canonical_json_string(&fim).map_err(|e| e.to_string())?;
                    writeln!(out, "{s}").map_err(|e| e.to_string())?;
                }
                _ => render_fim_human(&fim, out).map_err(|e| e.to_string())?,
            }
            Ok(())
        })(),
        FeaturesCommand::Plan {
            profile,
            packages,
            exclude,
            no_cargo_probe,
            strategy,
        } => (|| -> Result<(), String> {
            let mut loaded = load_workspace_features(cli, &root, packages, exclude, false)?;
            if let Some(ref s) = strategy {
                loaded.features_cfg.strategy = parse_strategy(s)?;
            }
            let fim = build_feature_interference_matrix(
                &loaded.workspace_root,
                &loaded.manifest_path,
                &loaded.space,
                &loaded.package_dirs,
                profile,
                !*no_cargo_probe,
            )
            .map_err(|e| e.to_string())?;
            let plan =
                plan_feature_builds(&fim, &loaded.features_cfg, loaded.usage_cfg.as_ref())
                    .map_err(|e| e.to_string())?;
            if let Some(ref out_dir) = cli.output {
                let p = out_dir.join("feature-build-plan.json");
                atomic_write_json(&p, &plan).map_err(|e| e.to_string())?;
            }
            match cli.format {
                OutputFormat::Json => {
                    let s = to_pretty_canonical_json_string(&plan).map_err(|e| e.to_string())?;
                    writeln!(out, "{s}").map_err(|e| e.to_string())?;
                }
                _ => render_plan_human(&plan, out).map_err(|e| e.to_string())?,
            }
            Ok(())
        })(),
        FeaturesCommand::Shrink {
            profile,
            coverage,
            consumer_name,
            consumer_manifest,
            features,
            no_default_features,
            unpinned,
            entrypoints,
            crates,
            exclude,
            no_cargo_probe,
        } => (|| -> Result<(), String> {
            let loaded = load_workspace_features(cli, &root, &[], exclude, false)?;
            let fim = build_feature_interference_matrix(
                &loaded.workspace_root,
                &loaded.manifest_path,
                &loaded.space,
                &loaded.package_dirs,
                profile,
                !*no_cargo_probe,
            )
            .map_err(|e| e.to_string())?;

            let mut usage = loaded.usage_cfg.unwrap_or(UsageConfig {
                consumer_name: None,
                features: Vec::new(),
                no_default_features: false,
                pin_features: true,
                consumer_manifest: None,
                entrypoints: Vec::new(),
                crates: Vec::new(),
            });
            if let Some(ref n) = consumer_name {
                usage.consumer_name = Some(n.clone());
            }
            if let Some(ref cm) = consumer_manifest {
                let (df, extracted) =
                    extract_consumer_features_from_manifest(cm, &loaded.space.packages)
                        .map_err(|e| e.to_string())?;
                usage.no_default_features = !df;
                usage.features = extracted;
            }
            if !features.is_empty() {
                usage.features = features.clone();
            }
            if *no_default_features {
                usage.no_default_features = true;
            }
            if *unpinned {
                usage.pin_features = false;
            }
            if !entrypoints.is_empty() {
                usage.entrypoints = entrypoints.clone();
            }
            if !crates.is_empty() {
                usage.crates = crates.clone();
            }

            let prof_cov = if coverage.is_dir() {
                load_profile_coverage_from_receipt_dir(coverage, profile)?
            } else {
                load_profile_coverage_from_json(coverage, profile)?
            };

            let slice = shrink_verification_for_usage(&prof_cov, &fim, &usage)
                .map_err(|e| e.to_string())?;
            if let Some(ref out_dir) = cli.output {
                let p = out_dir.join("usage-verification-slice.json");
                atomic_write_json(&p, &slice).map_err(|e| e.to_string())?;
            }
            match cli.format {
                OutputFormat::Json => {
                    let s = to_pretty_canonical_json_string(&slice).map_err(|e| e.to_string())?;
                    writeln!(out, "{s}").map_err(|e| e.to_string())?;
                }
                _ => render_slice_human(&slice, out).map_err(|e| e.to_string())?,
            }
            Ok(())
        })(),
    };

    match res {
        Ok(()) => ExitCode::Pass,
        Err(msg) => {
            let _ = writeln!(err, "error: {msg}");
            ExitCode::ToolOrIntegrityError
        }
    }
}

fn parse_strategy(s: &str) -> Result<FeatureStrategy, String> {
    match s {
        "exhaustive" => Ok(FeatureStrategy::Exhaustive),
        "interference-components" => Ok(FeatureStrategy::InterferenceComponents),
        "per-crate-exhaustive" => Ok(FeatureStrategy::PerCrateExhaustive),
        "user-pinned" => Ok(FeatureStrategy::UserPinned),
        "t-wise" => Ok(FeatureStrategy::TWise),
        "explicit" => Ok(FeatureStrategy::Explicit),
        other => Err(format!(
            "unknown feature strategy `{other}` (expected exhaustive, interference-components, per-crate-exhaustive, user-pinned, t-wise, or explicit)"
        )),
    }
}
