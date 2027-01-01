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
        || (builds == 1 && !report.profile.starts_with(&format!("{profile}[")))
    {
        return Err(format!(
            "invalid or incomplete report for {profile} shard {shard}"
        ));
    }
    let mut inputs = report.rust_builds.iter();
    let mut verdicts = report.verdicts.iter();
    for cell in cells {
        for (index, features) in &cell.builds {
            let (package, kind, _) = &targets[*index];
            let build = inputs.next().ok_or("missing feature build")?;
            if build.package != *package
                || build.target != kind.cargo_args()
                || build.features != *features
                || build.profile != profile
                || build.no_default_features != plan.requests[cell.request].1
                || !is_valid_sha256_hex(&build.compiler_sha256)
                || !build.feature_selection.as_ref().is_some_and(|selection| {
                    selection.plan_sha256 == plan.fingerprint && selection.request == cell.request
                })
                || build.target_ids.len() != build.delegations.len()
                || build.target_ids.len() != build.annotations.len()
                || build.target_ids.is_empty()
            {
                return Err(format!(
                    "wrong build for {profile} shard {shard}, request {} {package} {:?}",
                    cell.request,
                    kind.cargo_args()
                ));
            }
            let mut seen = BTreeSet::new();
            for id in &build.target_ids {
                if !seen.insert(id) || verdicts.next().map(|v| &v.target_id) != Some(id) {
                    return Err(format!(
                        "missing, duplicate or reordered target {id} in {package}"
                    ));
                }
            }
        }
    }
    if verdicts.next().is_some() {
        return Err(format!("extra targets in {profile} shard {shard}"));
    }
    Ok(())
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
    let plan = crate::features_cmd::compute_feature_plan_cells(cli, root, cargo)?;
    // Replay may share only proofs constructed during this invocation.
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    let live = if replay {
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
        Some((toolchain, engine))
    } else {
        None
    };
    let mut checked = Vec::new();
    for (index, file) in reports.iter().enumerate() {
        let shard = format!("{}/{}", index + 1, reports.len());
        let cells = feature_plan::plan(
            &profiles,
            &plan.requests,
            &targets,
            Some(&config),
            Some(&shard),
        )?;
        let submitted: VerificationReceipt =
            serde_json::from_str(&read_regular_to_string(file).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        submitted.verify_integrity().map_err(|e| e.to_string())?;
        inventory(
            &submitted, profile, &shard, &cells, &plan, &targets, excluded,
        )?;
        if let Some((toolchain, engine)) = &live {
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
                engine,
                toolchain,
                Some(&config),
                &manifest,
            )?;
            if fresh != submitted {
                return Err(format!(
                    "fresh extraction or proofs differ for {profile} shard {shard}"
                ));
            }
        }
        checked.push(serde_json::json!({"shard":shard, "builds":submitted.rust_builds.len(), "targets":submitted.target_count,"receipt_sha256":submitted.receipt_sha256}));
    }
    let report = serde_json::json!({"profile":profile, "planned_requests":plan.requests.len(), "plan_sha256":plan.fingerprint, "source_replayed":replay, "shards":checked, "equivalence":ProofStatus::Unproved});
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
