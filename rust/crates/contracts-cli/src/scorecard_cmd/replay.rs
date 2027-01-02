//! Compare independently extracted all-target Cargo builds with the submitted
//! evidence. Re-sealing a modified report cannot make it match this replay.
use super::*;
use crate::cli::VerifyArgs;
use crate::verify_cmd::{resolve_toolchain, rust_checks, verify_rust_manifest};
use contracts_antt::AnTTRunner;
use contracts_incremental::{evaluate_budgets, BudgetEvaluation, BudgetThresholds};
use contracts_schema::{config::RustChecks, ProofStatus};
use contracts_verify::{VerificationEngine, VerificationReceipt};

mod inventory;
use inventory::compare;

/// The manifest supplies the requests. A submitted report must never decide
/// what to rebuild, even when it has a valid seal.
fn check_group_count(config: &ContractsConfig, supplied: usize) -> Result<(), String> {
    let groups = &config.rust_dependencies;
    if groups.len() != supplied {
        return Err(format!(
            "expected {} --dep-verify reports for rust_dependencies {:?}, received {supplied}",
            groups.len(),
            groups.keys()
        ));
    }
    Ok(())
}

fn replay_dependencies(
    config: &ContractsConfig,
    paths: &[std::path::PathBuf],
    diagnostics: &mut Diagnostics,
    mut rebuild: impl FnMut(&str) -> Result<VerificationReceipt, String>,
) -> Result<Vec<Value>, String> {
    let mut submitted = BTreeMap::new();
    for path in paths {
        let raw = read_regular_to_string(path).map_err(|e| e.to_string())?;
        let report: VerificationReceipt =
            serde_json::from_str(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
        report
            .verify_integrity()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if submitted
            .insert(report.receipt_sha256.clone(), report)
            .is_some()
        {
            return Err(format!("duplicate dependency report {}", path.display()));
        }
    }
    let mut checked = Vec::new();
    let policy = config.rust_checks.as_ref().cloned().unwrap_or_default();
    let mut mismatches = Vec::new();
    for (name, group) in &config.rust_dependencies {
        let fresh = rebuild(name).map_err(|e| format!("rust_dependencies.{name}: {e}"))?;
        if submitted.remove(&fresh.receipt_sha256).as_ref() != Some(&fresh) {
            mismatches.push(format!(
                "no matching report for rust_dependencies.{name} ({} {}, dependencies {:?}, expected receipt {})",
                group.package, group.profile, group.dependencies, fresh.receipt_sha256
            ));
            continue;
        }
        // Only expose target details from a matched, independently rebuilt receipt.
        let targets: BTreeMap<_, _> = fresh
            .verdicts
            .iter()
            .map(|v| (v.target_id.as_str(), v))
            .collect();
        rust_checks::check_proofs(&fresh, &policy, |id, reason| {
            let row = id.and_then(|id| targets.get(id));
            let target = id.unwrap_or("group");
            let detail = row
                .and_then(|v| v.diagnostic.as_deref())
                .unwrap_or_default();
            diagnostics.failures.push(format!(
                "rust_dependencies.{name} {} {target} {reason} {detail}",
                group.profile
            ));
            diagnostics.dependency_failures.push(json!({
                "group": name,
                "parent_package": group.package,
                "profile": group.profile,
                "receipt_sha256": fresh.receipt_sha256,
                "target_id": id,
                "qualified_name": row.map(|v| &v.qualified_name),
                "source_file": row.map(|v| &v.source_file),
                "proof_status": row.map(|v| v.proof_status),
                "unlowered_clause_count": row.map(|v| v.unlowered_clause_count),
                "reason": reason,
                "diagnostic": row.and_then(|v| v.diagnostic.as_deref()),
                "unwind_path": row.and_then(|v| v.unwind_path.as_ref()),
            }));
        });
        checked.push(serde_json::to_value(fresh).map_err(|e| e.to_string())?);
    }
    if !mismatches.is_empty() {
        return Err(mismatches.join("\n"));
    }
    if !submitted.is_empty() {
        return Err("unexpected dependency reports".into());
    }
    Ok(checked)
}

fn check_workspace(
    submitted: &VerificationReceipt,
    live: &VerificationReceipt,
    policy: Option<&RustChecks>,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    compare(submitted, live)?;
    if let Some(policy) = policy {
        failures.extend(rust_checks::workspace_failures(live, policy));
    }
    // The receipt counter covers source errors only. A progress checker may
    // fail independently, including on an already unproved source target.
    let mut tool_error = live.tool_error_count != 0;
    for row in &live.verdicts {
        let checker_failed = row.proof_status == ProofStatus::ToolError
            || row.progress.outcome == ProofStatus::ToolError;
        tool_error |= checker_failed;
        // Even a partial scorecard must fail on a counterexample.
        let violated = row.proof_status == ProofStatus::Violated
            || row.progress.outcome == ProofStatus::Violated;
        if checker_failed || (policy.is_none() && violated) {
            failures.push(format!(
                "{} {} {} source={} progress={} {}",
                live.profile,
                row.target_id,
                row.qualified_name,
                row.proof_status,
                row.progress.outcome,
                row.diagnostic.as_deref().unwrap_or_default()
            ));
        }
    }
    if tool_error {
        return Err(format!("workspace tool error in {}", live.profile));
    }
    Ok(())
}

pub(super) fn check(
    cli: &Cli,
    verify: &mut Value,
    args: &ScorecardArgs,
    matrix: Option<&Value>,
    diagnostics: &mut Diagnostics,
) -> Result<BTreeMap<String, BudgetEvaluation>, String> {
    let failures = &mut diagnostics.failures;
    let dependencies = &args.dep_verify;
    let target_dir = args.rust_target_dir.as_deref();
    let cache_report = args.rust_cache_report.as_deref();
    let require_specializations = args.require_rust_specializations;
    let require_memory = args.require_rust_memory;
    let require_budgets = args.require_rust_budgets || args.require_rust_complete;
    let root = resolve_root(cli)?;
    let config = try_load_optional_config(cli, &root)?
        .filter(|cfg| cfg.project.language == ProjectLanguage::Rust && !cfg.profiles.is_empty())
        .ok_or("Rust replay requires configured Cargo profiles")?;
    check_group_count(&config, dependencies.len())?;
    failures.extend(crate::exec_cmd::check_rust_matrix(&root, &config, matrix)?);
    if verify["kind"] != "rust-verification-bundle" {
        return Err("Rust replay requires native source reports".into());
    }
    let values = verify["reports"]
        .as_array_mut()
        .ok_or("missing Rust reports")?;
    let mut reports = BTreeMap::new();
    for value in values.drain(..) {
        let name = value["rust_builds"][0]["profile"]
            .as_str()
            .ok_or("missing compiler inventory or Rust profile")?
            .to_owned();
        if reports.insert(name.clone(), value).is_some() {
            return Err(format!("duplicate Rust profile {name}"));
        }
    }
    inventory::check_profiles(config.profiles.keys(), reports.keys())?;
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
    // Ordinary scorecards can measure partial coverage. Baselines and the
    // complete gate require source proofs even without a project policy.
    let default_policy = (args.compact_rust_baseline || args.require_rust_complete)
        .then(RustChecks::default);
    let policy = config.rust_checks.as_ref().or(default_policy.as_ref());
    let mut measurements = BTreeMap::new();
    let mut budgets = BTreeMap::new();
    for name in config.profiles.keys() {
        // Never import proof caches or share projects across measured passes.
        let work = tempfile::tempdir().map_err(|e| e.to_string())?;
        let submitted: VerificationReceipt =
            serde_json::from_value(reports.remove(name).ok_or("missing profile")?)
                .map_err(|e| format!("{name}: {e}"))?;
        submitted
            .verify_integrity()
            .map_err(|e| format!("{name}: {e}"))?;
        let check_memory = require_memory || submitted.rust_builds.iter().any(|b| b.memory.is_some());
        if check_memory && submitted.rust_builds.iter().any(|b| b.cargo_check || !b.dependencies.is_empty()) {
            return Err(format!("compiled memory inventory required for {name}"));
        }
        let check_instances = require_specializations
            || submitted
                .rust_builds
                .iter()
                .any(|build| build.specializations.is_some());
        if check_instances && submitted.rust_builds.iter().any(|b| b.cargo_check) {
            return Err(format!(
                "compiled specialization inventory required for {name}"
            ));
        }
        let args = VerifyArgs {
            require_specializations: check_instances,
            require_memory: check_memory,
            profile: name.clone(),
            all_targets: true,
            cargo_check: submitted.rust_builds[0].cargo_check,
            check_error_sources: true,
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
        check_workspace(&submitted, &live, policy, failures)?;
        if require_memory {
            for build in &live.rust_builds {
                let report = build.memory.as_ref().ok_or("missing Rust memory evidence")?;
                if !report.complete() {
                    failures.push(format!(
                        "open memory obligation in {name} {} {:?}: {}",
                        build.package,
                        build.target,
                        report.first_open()
                    ));
                }
            }
        }
        if require_specializations {
            for build in &live.rust_builds {
                let checked = build
                    .specializations
                    .as_ref()
                    .ok_or("missing specializations")?;
                if !checked.complete() {
                    failures.push(format!(
                        "open specialization in {name} {} {:?}: {}",
                        build.package,
                        build.target,
                        checked.first_open()
                    ));
                }
            }
        }
        // Aggregate the canonical live rows, even when the submitted rows
        // were sealed in a different order.
        drop(submitted);
        if cache_report.is_some() {
            let (cached, warm) = run()?;
            compare(&cached, &live)
                .map_err(|e| format!("clean and warm Rust receipts differ for {name}: {e}"))?;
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
            if require_budgets && !evaluation.passed {
                failures.push(format!(
                    "{name} budget failed: {}",
                    evaluation.violations.join(", ")
                ));
            }
            measurements.insert(
                name,
                json!({
                    "receipt_sha256": live.receipt_sha256,
                    "warm_receipt_sha256": cached.receipt_sha256,
                    "cold": cold, "warm": warm, "budget": evaluation,
                }),
            );
            budgets.insert(name.clone(), evaluation);
        }
        values.push(serde_json::to_value(live).map_err(|e| e.to_string())?);
    }
    // Load dependency inventories only after measuring both source passes.
    // Only newly checked proofs may be shared across dependency builds.
    if !dependencies.is_empty() {
        let work = tempfile::tempdir().map_err(|e| e.to_string())?;
        let cache = work.path().join("proofs");
        let engine = make_engine()?
            .with_check_error_sources(config.lints.as_ref().is_some_and(|l| l.check_error_sources));
        let checked = replay_dependencies(&config, dependencies, diagnostics, |group| {
            let args = VerifyArgs {
                dependency_group: Some(group.to_owned()),
                target_dir: target_dir.map(Path::to_owned),
                cache_dir: Some(cache.clone()),
                ..Default::default()
            };
            verify_rust_manifest(
                cli,
                &root,
                &args,
                &engine,
                &toolchain,
                Some(&config),
                Path::new("Cargo.toml"),
            )
            .map(|(receipt, _)| receipt)
        })?;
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
    fn matched_source_and_progress_tool_errors_abort_workspace_replay() {
        use ProofStatus::{ToolError, Unproved, Violated};
        // Negative receipts carry no proof. Matching a failure on replay
        // must not turn a checker malfunction into an ordinary verdict.
        for (source, progress) in [
            (ToolError, Unproved),
            (Unproved, ToolError),
            (Violated, Unproved),
        ] {
            let row = serde_json::from_value(json!({
                "target_id": "test-target",
                "qualified_name": "example::entry",
                "source_file": "src/lib.rs",
                "domain": "exits",
                "family": "verification",
                "annotation_status": "ready",
                "proof_status": source,
                "theorem_names": [],
                "active_boundaries": [],
                "progress": { "outcome": progress, "discharged_by_safety": false },
                "diagnostic": "failure details",
            }))
            .unwrap();
            let live = VerificationReceipt::build("rust-source", "development", vec![row]).unwrap();
            live.verify_integrity().unwrap();
            let mut failures = vec!["earlier policy failure".to_string()];
            let mut partial = Vec::new();
            let result = check_workspace(&live, &live, None, &mut partial);
            assert_eq!(result.is_err(), source != Violated);
            assert!(partial[0].contains("test-target example::entry"));
            let result = check_workspace(&live, &live, Some(&RustChecks::default()), &mut failures);
            assert_eq!(failures[0], "earlier policy failure");
            if source == Violated {
                assert!(result.is_ok());
                assert!(failures[1].contains("source proof is violated"));
            } else {
                assert!(result.unwrap_err().contains("workspace tool error"));
                let detail = failures.last().unwrap();
                assert!(detail.contains("test-target example::entry"));
                assert!(detail.contains(&format!("source={source} progress={progress}")));
                assert!(detail.contains("failure details"));
            }
        }
    }

    #[test]
    fn compact_baseline_cannot_run_regressions_or_release_checks() {
        use clap::Parser;
        let command = [
            "contracts",
            "scorecard",
            "--verify",
            "input.json",
            "--format",
            "json",
            "--rust-target-dir",
            "target",
            "--rust-cache-report",
            "timings.json",
            "--compact-rust-baseline",
        ];
        assert!(Cli::try_parse_from(command).is_ok());
        for flags in [
            &["--baseline", "base.json"][..],
            &["--fail-on-regression"],
            &["--rust-limits", "limits.json"],
            &[
                "--baseline",
                "base.json",
                "--fail-on-regression",
                "--require-rust-complete",
            ],
        ] {
            let error = Cli::try_parse_from(command.iter().chain(flags)).unwrap_err();
            assert_eq!(
                error.kind(),
                clap::error::ErrorKind::ArgumentConflict,
                "{error}"
            );
        }
    }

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
        assert!(Cli::try_parse_from(with_root.clone().chain(["--require-rust-budgets"])).is_ok());
        assert!(
            Cli::try_parse_from(args[..4].iter().copied().chain(["--require-rust-budgets"]))
                .is_err()
        );
        assert!(Cli::try_parse_from(with_root.chain(["--budget", "imported.json"])).is_err());
    }
}
