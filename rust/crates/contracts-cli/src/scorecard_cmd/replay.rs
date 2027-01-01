//! Compare independently extracted all-target Cargo builds with the submitted
//! evidence. Re-sealing a modified report cannot make it match this replay.
use super::*;
use crate::cli::VerifyArgs;
use crate::verify_cmd::{resolve_toolchain, verify_rust_manifest};
use contracts_antt::AnTTRunner;
use contracts_incremental::{evaluate_budgets, BudgetThresholds};
use contracts_verify::{evidence::RustBuild, VerificationEngine, VerificationReceipt};
use std::collections::BTreeSet;

mod inventory;
use inventory::compare;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Parent {
    profile: String,
    package: String,
    target: Vec<String>,
    features: Vec<String>,
    no_default_features: bool,
    cargo_check: bool,
    compiler_sha256: String,
}

impl From<&RustBuild> for Parent {
    fn from(build: &RustBuild) -> Self {
        Self {
            profile: build.profile.clone(),
            package: build.package.clone(),
            target: build.target.clone(),
            features: build.features.clone(),
            no_default_features: build.no_default_features,
            cargo_check: build.cargo_check,
            compiler_sha256: build.compiler_sha256.clone(),
        }
    }
}

/// Rebuild the parent Cargo package and every recorded dependency. A
/// benchmark in the parent may have a different crate name from the library.
fn dependency_args(
    report: &VerificationReceipt,
    parents: &BTreeSet<Parent>,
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
    for build in &report.rust_builds {
        if !parents.contains(&Parent::from(build)) {
            return Err(format!(
                "dependency parent {} {} {:?} differs from the replayed workspace build",
                build.profile, build.package, build.target
            ));
        }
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
        cargo_check: first.cargo_check,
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
    let mut parents = BTreeSet::new();
    let mut measurements = BTreeMap::new();
    let mut budgets = Vec::new();
    for name in config.profiles.keys() {
        // Never import proof caches or share projects across measured passes.
        let work = tempfile::tempdir().map_err(|e| e.to_string())?;
        let submitted: VerificationReceipt =
            serde_json::from_value(reports.remove(name).ok_or("missing profile")?)
                .map_err(|e| format!("{name}: {e}"))?;
        submitted
            .verify_integrity()
            .map_err(|e| format!("{name}: {e}"))?;
        let args = VerifyArgs {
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
        compare(&submitted, &live)?;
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
            measurements.insert(
                name,
                json!({
                    "receipt_sha256": live.receipt_sha256,
                    "warm_receipt_sha256": cached.receipt_sha256,
                    "cold": cold, "warm": warm, "budget": evaluation,
                }),
            );
            budgets.push(json!(evaluation));
        }
        if !dependencies.is_empty() {
            parents.extend(live.rust_builds.iter().map(Parent::from));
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
        let mut checked = Vec::new();
        for path in dependencies {
            let raw = read_regular_to_string(path).map_err(|e| e.to_string())?;
            let submitted: VerificationReceipt =
                serde_json::from_str(&raw).map_err(|e| e.to_string())?;
            drop(raw);
            let args = dependency_args(&submitted, &parents, target_dir, &cache)?;
            let (fresh, _) = verify_rust_manifest(
                cli,
                &root,
                &args,
                &engine,
                &toolchain,
                Some(&config),
                Path::new("Cargo.toml"),
            )?;
            compare(&submitted, &fresh)
                .map_err(|e| format!("dependency evidence differs for {}: {e}", path.display()))?;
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
}
