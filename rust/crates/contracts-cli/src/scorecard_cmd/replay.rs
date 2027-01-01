//! Compare independently extracted all-target Cargo builds with the submitted
//! evidence. Re-sealing a modified report cannot make it match this replay.
use super::*;
use crate::cli::VerifyArgs;
use crate::verify_cmd::{resolve_toolchain, verify_rust_manifest};
use contracts_antt::AnTTRunner;
use contracts_incremental::{evaluate_budgets, BudgetThresholds};
use contracts_verify::{VerificationEngine, VerificationReceipt};

fn compare(submitted: &VerificationReceipt, live: &VerificationReceipt) -> Result<(), String> {
    let name = &live.profile;
    if submitted.profile != live.profile
        || submitted.suite != live.suite
        || submitted.library_manifest_sha256 != live.library_manifest_sha256
        || submitted.rust_builds.len() != live.rust_builds.len()
    {
        return Err(format!(
            "compiler inventory or build inputs differ for {name}"
        ));
    }
    for (a, b) in submitted.rust_builds.iter().zip(&live.rust_builds) {
        if a != b {
            return Err(format!(
                "compiler evidence differs for {name} {} {:?} (submitted {}, live {})",
                b.package, b.target, a.compiler_sha256, b.compiler_sha256
            ));
        }
    }
    let mut targets = BTreeMap::new();
    for verdict in &submitted.verdicts {
        if targets.insert(&verdict.target_id, verdict).is_some() {
            return Err(format!("duplicate target {} in {name}", verdict.target_id));
        }
    }
    for verdict in &live.verdicts {
        if targets.remove(&verdict.target_id) != Some(verdict) {
            return Err(format!(
                "missing or changed verdict for {} in {name}",
                verdict.target_id
            ));
        }
    }
    if let Some((id, _)) = targets.first_key_value() {
        return Err(format!("unexpected target {id} in {name}"));
    }
    Ok(())
}

/// Rebuild the parent Cargo package and every recorded dependency. A
/// benchmark in the parent may have a different crate name from the library.
fn dependency_args(
    report: &VerificationReceipt,
    config: &ContractsConfig,
    target_dir: Option<&Path>,
    cache_dir: &Path,
) -> Result<VerifyArgs, String> {
    report.verify_integrity().map_err(|e| e.to_string())?;
    let first = report
        .rust_builds
        .first()
        .ok_or("missing dependency parent")?;
    let package_name = |name: &str| {
        !name.is_empty()
            && !name.starts_with('-')
            && name
                .chars()
                .all(|c| c.is_alphanumeric() || c == '-' || c == '_')
    };
    let mut verify_dep = Vec::new();
    if !config.profiles.contains_key(&first.profile) || !package_name(&first.package) {
        return Err("invalid dependency parent or profile".into());
    }
    for build in &report.rust_builds {
        if build.profile != first.profile
            || build.package != first.package
            || build.no_default_features != first.no_default_features
            || build.feature_selection.is_some()
        {
            return Err("mixed dependency package or profile".into());
        }
        for dep in &build.dependencies {
            if !package_name(&dep.package) || dep.package.replace('-', "_") != dep.crate_name {
                return Err("invalid dependency package".into());
            }
            verify_dep.push(dep.package.clone());
        }
    }
    if verify_dep.is_empty() {
        return Err("no compiler-linked dependencies to replay".into());
    }
    Ok(VerifyArgs {
        package: Some(first.package.clone()),
        profile: first.profile.clone(),
        features: first.features.clone(),
        no_default_features: first.no_default_features,
        verify_dep,
        target_dir: target_dir.map(Path::to_owned),
        cache_dir: Some(cache_dir.to_owned()),
        ..Default::default()
    })
}

pub(super) fn check(
    cli: &Cli,
    verify: &mut Value,
    dependencies: &[std::path::PathBuf],
    target_dir: Option<&Path>,
    cache_report: Option<&Path>,
) -> Result<Vec<Value>, String> {
    let root = resolve_root(cli)?;
    let config = try_load_optional_config(cli, &root)?
        .filter(|cfg| cfg.project.language == ProjectLanguage::Rust && !cfg.profiles.is_empty())
        .ok_or("Rust replay requires configured Cargo profiles")?;
    let values = match verify["kind"].as_str() {
        Some("contracts-verification-report") => std::slice::from_ref(verify),
        Some("rust-verification-bundle") => verify["reports"]
            .as_array()
            .ok_or("missing Rust reports")?
            .as_slice(),
        _ => return Err("Rust replay requires native source reports".into()),
    };
    let mut reports = BTreeMap::new();
    for value in values {
        let name = value["profile"]
            .as_str()
            .and_then(|p| p.split([':', '[']).next())
            .ok_or("missing Rust profile")?;
        if reports.insert(name, value).is_some() {
            return Err(format!("duplicate Rust profile {name}"));
        }
    }
    if !config
        .profiles
        .keys()
        .map(String::as_str)
        .eq(reports.keys().copied())
    {
        return Err(format!(
            "declared profiles {:?} differ from submitted profiles {:?}",
            config.profiles.keys(),
            reports.keys()
        ));
    }
    let toolchain = resolve_toolchain(None, None, None)?;
    let make_engine = || -> Result<_, String> {
        let runner = AnTTRunner::new(toolchain.clone()).with_project_cache();
        let mut engine = VerificationEngine::new(runner)
            .with_check_error_sources(true)
            .with_deny_anti_masking(config.lints.as_ref().is_some_and(|l| l.deny_anti_masking));
        let registry = root.join(&config.boundaries.registry);
        if !config.boundaries.registry.is_empty() {
            let (registry, _) =
                load_registry(&registry, &root, false).map_err(|e| e.to_string())?;
            engine = engine.with_boundaries(registry, root.clone());
        }
        Ok(engine)
    };
    let mut measurements = BTreeMap::new();
    let mut budgets = Vec::new();
    for (name, profile) in &config.profiles {
        // Never import proof caches or share projects across measured passes.
        let work = tempfile::tempdir().map_err(|e| e.to_string())?;
        let submitted: VerificationReceipt =
            serde::Deserialize::deserialize(reports[name.as_str()]).map_err(|e| e.to_string())?;
        let args = VerifyArgs {
            profile: name.clone(),
            all_targets: true,
            cargo_check: true,
            check_error_sources: true,
            features: profile.features.clone(),
            cache_dir: Some(work.path().join("proofs")),
            target_dir: target_dir.map(Path::to_path_buf),
            ..Default::default()
        };
        let run = || {
            verify_rust_manifest(
                cli,
                &root,
                &args,
                &make_engine()?,
                &toolchain,
                Some(&config),
                Path::new("Cargo.toml"),
            )
        };
        let (live, cold) = run()?;
        compare(&submitted, &live)?;
        if cache_report.is_some() {
            // Keep only one typed reference receipt through the warm pass.
            if submitted != live {
                return Err(format!(
                    "submitted and clean Rust receipts differ for {name}"
                ));
            }
            drop(submitted);
            let (cached, warm) = run()?;
            if live != cached {
                return Err(format!("clean and warm Rust receipts differ for {name}"));
            }
            let cold = cold.ok_or("missing clean Rust measurements")?;
            let warm = warm.ok_or("missing warm Rust measurements")?;
            let thresholds = config
                .budgets
                .as_ref()
                .map(BudgetThresholds::from_config)
                .transpose()
                .map_err(|e| e.to_string())?
                .unwrap_or_default();
            let evaluation = evaluate_budgets(&cold, Some(&warm), None, &thresholds)
                .map_err(|e| e.to_string())?;
            measurements.insert(
                name,
                json!({
                    "receipt_sha256": live.receipt_sha256,
                    "cold": cold, "warm": warm, "budget": evaluation,
                }),
            );
            budgets.push(json!(evaluation));
        }
    }
    // Load dependency inventories only after measuring both source passes.
    // Only newly checked proofs may be shared across dependency builds.
    if !dependencies.is_empty() {
        let work = tempfile::tempdir().map_err(|e| e.to_string())?;
        let cache = work.path().join("proofs");
        let engine = make_engine()?
            .with_check_error_sources(config.lints.as_ref().is_some_and(|l| l.check_error_sources));
        let mut checked = Vec::new();
        for path in dependencies {
            let raw = read_regular_to_string(path).map_err(|e| e.to_string())?;
            let submitted: VerificationReceipt =
                serde_json::from_str(&raw).map_err(|e| e.to_string())?;
            drop(raw);
            let args = dependency_args(&submitted, &config, target_dir, &cache)?;
            let (fresh, _) = verify_rust_manifest(
                cli,
                &root,
                &args,
                &engine,
                &toolchain,
                Some(&config),
                Path::new("Cargo.toml"),
            )?;
            if fresh != submitted {
                return Err(format!(
                    "dependency evidence differs for {}",
                    path.display()
                ));
            }
            checked.push(serde_json::to_value(fresh).map_err(|e| e.to_string())?);
        }
        verify["dep_reports"] = Value::Array(checked);
    }
    if let Some(path) = cache_report {
        contracts_schema::atomic_write_json(path, &measurements).map_err(|e| e.to_string())?;
    }
    Ok(budgets)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cache_replay_requires_the_build_root_and_rejects_imported_timings() {
        use clap::Parser;
        let args = [
            "contracts",
            "scorecard",
            "--verify",
            "report.json",
            "--rust-cache-report",
            "cache.json",
        ];
        assert!(Cli::try_parse_from(args).is_err());
        let with_root = args.into_iter().chain(["--rust-target-dir", "target"]);
        assert!(Cli::try_parse_from(with_root.clone()).is_ok());
        assert!(Cli::try_parse_from(with_root.chain(["--budget", "imported.json"])).is_err());
    }

    // No generated evidence or canned verdicts. Run alongside verification
    // with the all-target report just produced from the production workspace.
    #[test]
    #[ignore = "requires CONTRACTS_RUST_SOURCE_REPORT from a fresh all-target extraction"]
    fn reject_resealed_inventory_and_proof_mutations() {
        let path = std::env::var_os("CONTRACTS_RUST_SOURCE_REPORT").unwrap();
        let live: VerificationReceipt =
            serde_json::from_reader(std::fs::File::open(path).unwrap()).unwrap();
        live.verify_integrity().unwrap();
        assert!(!live.rust_builds.is_empty());
        let score = |receipt: &VerificationReceipt| {
            build_scorecard_from_reports(&json!(receipt), None, None, None, None, None)
        };
        let card = score(&live).unwrap();
        let profile = card.rust_profiles.values().next().unwrap();
        assert_eq!(profile.targets.len(), live.target_count);
        assert_eq!(profile.specifications.total_targets, live.target_count);
        assert_eq!(
            card.depth.l2_spec_richness.as_ref(),
            Some(&profile.specifications)
        );
        assert_eq!(profile.specifications.provenance.independent, 0);
        assert_eq!(
            profile.counts.executable_preservation.outstanding,
            live.target_count
        );
        assert_eq!(
            profile.counts.specification_adequacy.outstanding,
            live.target_count
        );
        assert!(!card.trust.whole_project_complete);
        assert!(!card.trust.unconditional_proved);

        use contracts_gate::scorecard::rust::{compact_baseline, validate_baseline};
        let mut baseline = compact_baseline(card.clone()).unwrap();
        assert!(baseline
            .rust_profiles
            .values()
            .all(|p| p.targets.is_empty()));
        validate_baseline(&mut baseline).unwrap();
        assert!(compare_scorecards(&card, &baseline).passed);
        let mut open = baseline.clone();
        let deps = &mut open.rust_profiles.values_mut().next().unwrap().dependencies;
        deps.workspace_outstanding += 1;
        deps.provider_mismatch += 1;
        deps.unclassified += 1;
        deps.open_dispatch_targets += 1;
        deps.unresolved_drop_targets += 1;
        let delta = compare_scorecards(&open, &baseline);
        assert!(!delta.passed);
        assert_eq!(delta.regressions.len(), 5);
        assert!(compare_scorecards(&baseline, &open).passed);
        // A change in depth buckets must retain independent safety evidence.
        let mut shifted = card.clone();
        shifted.depth.l1_exits -= 1;
        assert!(!compare_scorecards(&shifted, &baseline).passed);
        shifted.depth.l3_source_contracts += 1;
        assert!(compare_scorecards(&shifted, &baseline).passed);
        let dims = &mut shifted.rust_profiles.values_mut().next().unwrap().counts;
        dims.safety.proved -= 1;
        dims.safety.outstanding += 1;
        assert!(!compare_scorecards(&shifted, &baseline).passed);
        baseline
            .rust_profiles
            .values_mut()
            .next()
            .unwrap()
            .target_count -= 1;
        assert!(validate_baseline(&mut baseline).is_err());

        let reseal = |r: &mut VerificationReceipt| {
            r.receipt_sha256 = r.compute_sha256().unwrap();
            r.verify_integrity().unwrap();
        };
        let mut changed = live.clone();
        changed.verdicts.reverse();
        reseal(&mut changed);
        compare(&changed, &live).unwrap();

        let mut shortened = live.clone();
        shortened.rust_builds[0].annotations.pop();
        reseal(&mut shortened);
        assert!(score(&shortened).is_err());
        assert!(compare(&shortened, &live).is_err());

        let mut erased = live.clone();
        let annotation = erased
            .rust_builds
            .iter_mut()
            .flat_map(|b| &mut b.annotations)
            .find(|a| {
                a.as_ref().is_some_and(|m| {
                    m.ensures
                        .iter()
                        .any(|e| !contracts_sidecar::parser::is_trivial_tautology(e))
                })
            })
            .expect("the live project must have a concrete specification");
        *annotation = None;
        reseal(&mut erased);
        assert!(compare(&erased, &live).is_err());
        let weakened = score(&erased).unwrap();
        assert!(!compare_scorecards(&weakened, &card).passed);

        let ids = &mut changed.rust_builds[0].target_ids;
        ids.push(ids[0].clone());
        reseal(&mut changed);
        assert!(score(&changed).is_err());
        assert!(compare(&changed, &live).is_err());
        changed.rust_builds[0].target_ids.pop();
        changed.rust_builds[0].compiler_sha256 = contracts_schema::sha256_bytes(b"changed");
        reseal(&mut changed);
        assert!(compare(&changed, &live).is_err());

        let mut changed = live.clone();
        let links = changed
            .rust_builds
            .iter_mut()
            .flat_map(|build| &mut build.delegations)
            .find(|links| !links.calls.is_empty())
            .expect("workspace must exercise dependency checks");
        links.calls.values_mut().next().unwrap().clear();
        reseal(&mut changed);
        assert!(score(&changed).is_err());
        assert!(compare(&changed, &live).is_err());

        let mut omitted = live.clone();
        let removed = omitted.verdicts.pop().unwrap();
        let mut omitted = VerificationReceipt::build_with_inventory(
            omitted.suite,
            omitted.profile,
            omitted.verdicts,
            omitted.rust_builds,
        )
        .unwrap();
        assert!(score(&omitted).is_err());
        for build in &mut omitted.rust_builds {
            if let Some(i) = build
                .target_ids
                .iter()
                .position(|id| id == &removed.target_id)
            {
                build.target_ids.remove(i);
                build.delegations.remove(i);
                build.annotations.remove(i);
            }
        }
        reseal(&mut omitted);
        assert!(compare(&omitted, &live).is_err());

        let mut changed = live.clone();
        let row = changed
            .verdicts
            .iter_mut()
            .find(|v| {
                v.theorem_names
                    .iter()
                    .any(|n| n == contracts_verify::rust_mir::progress::CFG_RETURNS)
            })
            .expect("workspace must exercise synchronous termination");
        row.conjunct_receipts.retain(|r| {
            !r.dual_kernel
                .shown_theorems
                .iter()
                .any(|n| n == contracts_verify::rust_mir::progress::CFG_RETURNS)
        });
        row.theorem_names
            .retain(|n| n != contracts_verify::rust_mir::progress::CFG_RETURNS);
        reseal(&mut changed);
        assert!(score(&changed).is_err());
        assert!(compare(&changed, &live).is_err());

        let mut changed = live.clone();
        let row = changed
            .verdicts
            .iter_mut()
            .find(|v| v.progress.outcome == contracts_schema::ProofStatus::Conditional)
            .expect("workspace must exercise async conditional progress");
        row.conjunct_receipts.retain(|r| {
            !r.dual_kernel
                .shown_theorems
                .iter()
                .any(|t| t == "obligations.progress_leads_ok")
        });
        reseal(&mut changed);
        assert!(score(&changed).is_err());
        assert!(compare(&changed, &live).is_err());

        let mut changed = live.clone();
        let row = changed
            .verdicts
            .iter_mut()
            .find(|v| {
                v.domain == contracts_verify::VerificationDomain::Exits
                    && v.proof_status.is_discharged()
            })
            .unwrap();
        row.domain = contracts_verify::VerificationDomain::Scalar;
        reseal(&mut changed);
        assert!(score(&changed).is_err());
        assert!(compare(&changed, &live).is_err());
    }
}
