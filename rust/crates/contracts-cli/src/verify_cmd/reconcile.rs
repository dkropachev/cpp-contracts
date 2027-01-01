//! Check the exact ordered projection of each request onto Cargo targets.
//! Individual definition IDs can reappear in different feature builds.
use super::*;
use contracts_schema::{is_valid_sha256_hex, ProjectLanguage};

fn inventory(
    report: &VerificationReceipt,
    profile: &str,
    shard: &str,
    cells: &[feature_plan::Cell],
    plan: &crate::features_cmd::VerificationPlan,
    targets: &[(String, RustTargetKind, Vec<String>)],
    excluded: usize,
) -> Result<(), String> {
    let suite = format!(
        "rust-source:feature-plan:shard={shard}:{}cells:excluded_unstable={excluded}:cargo-check",
        cells.len()
    );
    let builds = cells.iter().map(|c| c.builds.len()).sum::<usize>();
    if report.suite != suite
        || report.rust_builds.len() != builds
        || !report.overall_status.is_discharged()
        || report.unlowered_clause_count != 0
        || report.verdicts.iter().any(|v| {
            matches!(
                v.progress.outcome,
                ProofStatus::Violated | ProofStatus::ToolError
            )
        })
        || (builds > 1 && report.profile != format!("{profile}:{builds}cells"))
    {
        return Err(format!(
            "invalid or incomplete report for {profile} shard {shard}"
        ));
    }
    let mut inputs = report.rust_builds.iter();
    for cell in cells {
        for (index, features) in &cell.builds {
            let (package, kind, _) = &targets[*index];
            let build = inputs.next().ok_or("missing feature build")?;
            if build.package != *package
                || build.target != kind.cargo_args()
                || build.features != *features
                || !build.cargo_check
                || build.instance_ids.is_some()
                || build.profile != profile
                || build.no_default_features != plan.requests[cell.request].1
                || !is_valid_sha256_hex(&build.compiler_sha256)
                || !build.feature_selection.as_ref().is_some_and(|selection| {
                    selection.plan_sha256 == plan.fingerprint && selection.request == cell.request
                })
            {
                return Err(format!(
                    "wrong build for {profile} shard {shard}, request {} {package} {:?}",
                    cell.request,
                    kind.cargo_args()
                ));
            }
        }
    }
    Ok(())
}

/// Physical build positions are zero based within each ordered receipt.
/// A shared package invocation does not establish workspace equivalence or
/// transfer a dependency proof between different cells.
#[derive(serde::Serialize)]
struct BuildRef {
    shard: usize,
    build: usize,
    request: usize,
    compiler_sha256: String,
    target_ids_sha256: String,
}

type Index = BTreeMap<(usize, usize), BuildRef>;

fn projections(
    requests: &[(Vec<String>, bool)],
    targets: &[(String, RustTargetKind, Vec<String>)],
    shards: usize,
    enabled: &BTreeSet<(usize, usize)>,
    index: &Index,
) -> Result<Vec<serde_json::Value>, String> {
    let mut seen = BTreeMap::new();
    let mut rows = Vec::new();
    for (request, (features, no_default)) in requests.iter().enumerate() {
        let mut builds = Vec::new();
        for (target, (pkg, kind, required)) in targets.iter().enumerate() {
            let supplement = request >= requests.len() - shards;
            let Some((flags, supplemented)) = feature_plan::project(
                features,
                pkg,
                required,
                supplement,
                enabled.contains(&(request, target)),
            ) else {
                builds.push(serde_json::Value::Null);
                continue;
            };
            let partition = matches!(kind, RustTargetKind::Lib).then_some(request % shards);
            let origin = *seen
                .entry((target, no_default, flags, partition))
                .or_insert(request);
            let source = index.get(&(origin, target)).ok_or_else(|| {
                format!("missing projected build for request {request}, target {target}")
            })?;
            builds.push(serde_json::json!({
                "source": source,
                "supplemented": supplemented,
            }));
        }
        rows.push(serde_json::json!({"request": request, "builds": builds}));
    }
    if seen.len() != index.len() {
        return Err("unreferenced feature build".into());
    }
    Ok(rows)
}

pub(crate) fn run(
    cli: &Cli,
    root: &Path,
    profile: &str,
    reports: &[PathBuf],
    replay: bool,
    target_dir: Option<&Path>,
    out: &mut impl Write,
) -> Result<(), String> {
    if !replay {
        return Err(
            "feature reconciliation requires --replay to check every shard against live source"
                .into(),
        );
    }
    let config_path = match &cli.config {
        Some(path) => path.clone(),
        None => discover_config(root).map_err(|e| e.to_string())?,
    };
    let config = load_config(&config_path).map_err(|e| e.to_string())?;
    if config.project.language != ProjectLanguage::Rust || reports.is_empty() {
        return Err("expected Rust project and at least one shard".into());
    }
    let p = config
        .profiles
        .get(profile)
        .ok_or_else(|| format!("unknown profile {profile}"))?;
    let cargo = p
        .cargo_profile
        .as_deref()
        .or(p.mode.as_deref())
        .unwrap_or(profile);
    let profiles = [(profile.to_owned(), cargo.to_owned())];
    let has = |kind: &str| {
        config
            .features
            .as_ref()
            .is_some_and(|c| c.target_kinds.iter().any(|k| k == kind))
    };
    let excluded = config.features.as_ref().map_or(0, |c| c.exclude.len());
    let manifest = root.join("Cargo.toml");
    let targets = resolve_manifest_targets(
        &manifest,
        None,
        has("proc-macro"),
        has("bin"),
        has("example"),
        has("bench"),
        None,
    )?;
    let space = crate::features_cmd::live_build_plan(cli, root, cargo)?;
    let plan = crate::features_cmd::verification_requests(&space, &p.features)?;
    let enabled = feature_plan::enabled_targets(&manifest, cargo, &plan.requests, &targets)?;
    let mut positions = Index::new();
    // Replay may share only proofs constructed during this invocation.
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    let toolchain = resolve_toolchain(None, None, None)?;
    let mut engine =
        VerificationEngine::new(AnTTRunner::new(toolchain.clone()).with_project_cache())
            .with_check_error_sources(true)
            .with_deny_anti_masking(config.lints.as_ref().is_some_and(|l| l.deny_anti_masking));
    if !config.boundaries.registry.is_empty() {
        let (registry, _) = load_registry(&root.join(&config.boundaries.registry), root, false)
            .map_err(|e| e.to_string())?;
        engine = engine.with_boundaries(registry, root.to_owned());
    }
    let mut checked = Vec::new();
    for (index, file) in reports.iter().enumerate() {
        let shard = format!("{}/{}", index + 1, reports.len());
        let cells = feature_plan::plan(
            &profiles,
            &plan.requests,
            &targets,
            &enabled,
            Some(&config),
            Some(&shard),
        )?;
        let submitted: VerificationReceipt =
            serde_json::from_str(&read_regular_to_string(file).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        inventory(
            &submitted, profile, &shard, &cells, &plan, &targets, excluded,
        )?;
        let args = VerifyArgs {
            profile: profile.to_owned(),
            feature_plan: true,
            shard: Some(shard.clone()),
            cargo_check: true,
            check_error_sources: true,
            cache_dir: Some(work.path().join("proofs")),
            target_dir: target_dir.map(Path::to_path_buf),
            ..Default::default()
        };
        let (fresh, _) = verify_rust_manifest(
            cli,
            root,
            &args,
            &engine,
            &toolchain,
            Some(&config),
            &manifest,
        )?;
        if fresh != submitted {
            return Err(format!(
                "fresh extraction or proofs differ for {profile} shard {shard}"
            ));
        }
        let coverage = contracts_gate::scorecard::rust::feature_coverage(&fresh)
            .map_err(|e| format!("{profile} shard {shard}: {e}"))?;
        for (build, ((request, target), evidence)) in cells
            .iter()
            .flat_map(|cell| cell.builds.iter().map(|(t, _)| (cell.request, *t)))
            .zip(&submitted.rust_builds)
            .enumerate()
        {
            let reference = BuildRef {
                shard: index,
                build,
                request,
                compiler_sha256: evidence.compiler_sha256.clone(),
                target_ids_sha256: contracts_schema::canonical_json_sha256(&evidence.target_ids)
                    .map_err(|e| e.to_string())?,
            };
            if positions.insert((request, target), reference).is_some() {
                return Err(format!(
                    "duplicate build for request {request}, target {target}"
                ));
            }
        }
        checked.push(serde_json::json!({
            "shard": shard,
            "builds": submitted.rust_builds.len(),
            "targets": submitted.target_count,
            "receipt_sha256": submitted.receipt_sha256,
            "cells": coverage,
        }));
    }
    let projections = projections(
        &plan.requests,
        &targets,
        reports.len(),
        &enabled,
        &positions,
    )?;
    let cargo_targets: Vec<_> = targets.iter().map(|(package, kind, required)| {
        serde_json::json!({"package": package, "target": kind.cargo_args(), "required": required})
    }).collect();
    let report = serde_json::json!({
        "profile": profile,
        "planned_requests": plan.requests.len(),
        "plan_sha256": plan.fingerprint,
        "raw_space_size": space.raw_space_size,
        "effective_space_size": space.effective_space_size,
        "unplanned_raw_requests": space.unplanned_raw_requests,
        "source_replayed": replay,
        "shards": checked,
        "cargo_targets": cargo_targets,
        "projections": projections,
        "equivalence": ProofStatus::Unproved,
    });
    if let Some(path) = &cli.output {
        atomic_write_json(&path.join("feature-reconciliation.json"), &report)
            .map_err(|e| e.to_string())?;
    }
    writeln!(
        out,
        "{}",
        to_pretty_canonical_json_string(&report).map_err(|e| e.to_string())?
    )
    .map_err(|e| e.to_string())
}
