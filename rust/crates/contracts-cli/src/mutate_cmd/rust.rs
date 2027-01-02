//! Negative controls already expressed as conditional Rust source. The
//! manifest identifies expected failures. It cannot supply proof outcomes.
use super::*;
use crate::cli::VerifyArgs;
use crate::verify_cmd::{rust_checks, verify_rust_manifest};
use contracts_antt::{AnTTToolchain, DualKernelVerdict};
use contracts_schema::{
    canonical_json_sha256, load_config, read_regular_to_string, to_pretty_canonical_json_string,
    ProofStatus,
};
use contracts_verify::{model::VerificationDomain, VerificationReceipt};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn inventory(
    receipt: &VerificationReceipt,
) -> Result<BTreeMap<&str, &[String]>, String> {
    receipt.verify_integrity().map_err(|e| e.to_string())?;
    let mut ids = BTreeMap::new();
    for build in &receipt.rust_builds {
        for id in &build.target_ids {
            if ids.insert(id.as_str(), build.target.as_slice()).is_some() {
                return Err(format!("repeated compiler target {id}"));
            }
        }
    }
    if ids.is_empty()
        || ids.len() != receipt.verdicts.len()
        || !receipt
            .verdicts
            .iter()
            .map(|v| v.target_id.as_str())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .eq(ids.keys().copied())
    {
        return Err("control verdicts differ from the compiler inventory".into());
    }
    Ok(ids)
}

pub(super) fn run(
    cli: &Cli,
    args: &MutateArgs,
    root: &Path,
    name: &str,
    toolchain: &AnTTToolchain,
    out: &mut impl Write,
) -> Result<bool, String> {
    if cli.contracts_dir.is_some() {
        return Err("Rust controls require the checkout's own configuration".into());
    }
    let config = load_config(&root.join("contracts.toml")).map_err(|e| e.to_string())?;
    let group = config
        .rust_mutations
        .get(name)
        .ok_or("unknown Rust mutation group")?;
    let (registry, _) =
        contracts_boundaries::load_registry(&root.join(&config.boundaries.registry), root, false)
            .map_err(|e| e.to_string())?;
    let engine = VerificationEngine::new(AnTTRunner::new(toolchain.clone()))
        .with_check_error_sources(true)
        .with_deny_anti_masking(config.lints.as_ref().is_some_and(|l| l.deny_anti_masking))
        .with_boundaries(registry, root.to_owned());
    let run = |cfg| {
        let selection = VerifyArgs {
            package: Some(group.package.clone()),
            profile: group.profile.clone(),
            check_error_sources: true,
            no_cache: true,
            cfg,
            ..Default::default()
        };
        verify_rust_manifest(
            cli,
            root,
            &selection,
            &engine,
            toolchain,
            Some(&config),
            Path::new("Cargo.toml"),
        )
        .map(|(report, _)| report)
    };
    let baseline = run(Vec::new()).map_err(|e| format!("baseline: {e}"))?;
    let baseline_ids = inventory(&baseline)?;
    let policy = config.rust_checks.clone().unwrap_or_default();
    let clean = rust_checks::proof_failures(&baseline, &policy);
    if !clean.is_empty() || baseline.unlowered_clause_count != 0 {
        return Err(format!(
            "invalid control baseline ({} unlowered clauses): {}",
            baseline.unlowered_clause_count,
            clean.join(", ")
        ));
    }
    let variant = run(vec![group.cfg.clone()]).map_err(|e| format!("cfg {}: {e}", group.cfg))?;
    let variant_ids = inventory(&variant)?;
    if baseline.rust_builds.len() != variant.rust_builds.len()
        || baseline
            .rust_builds
            .iter()
            .zip(&variant.rust_builds)
            .any(|(a, b)| {
                a.package != group.package
                    || b.package != group.package
                    || a.profile != group.profile
                    || b.profile != group.profile
                    || a.target != b.target
                    || a.compiler_sha256 == b.compiler_sha256
            })
    {
        return Err("the cfg variant needs distinct extraction of the same Cargo builds".into());
    }
    let mut failures = Vec::new();
    let mut controls = Vec::new();
    // rustc can print the same qualified name for distinct impls. Only a
    // compiler ID in the same source file and Cargo target can carry over.
    let mut existing = baseline
        .verdicts
        .iter()
        .map(|v| {
            (
                v.target_id.as_str(),
                (baseline_ids[v.target_id.as_str()], &v.source_file),
            )
        })
        .collect::<BTreeMap<_, _>>();
    for id in group
        .functional
        .iter()
        .chain(&group.undeclared)
        .chain(&group.progress)
    {
        if !variant_ids.contains_key(id.as_str()) {
            failures.push(format!(
                "{id} missing from {} compiler inventory",
                group.cfg
            ));
        }
    }
    for row in &variant.verdicts {
        let id = &row.target_id;
        let progress = group.progress.contains(id);
        let functional = group.functional.contains(id);
        let undeclared = group.undeclared.contains(id);
        let selected = progress || functional || undeclared;
        let prior = match existing.remove(id.as_str()) {
            Some((target, source)) => {
                if variant_ids[id.as_str()] != target || *source != row.source_file {
                    failures.push(format!("{id} changed Cargo target or source file"));
                }
                true
            }
            None => false,
        };
        if !prior && !selected {
            failures.push(format!("{id} new definition has no declared control"));
        }
        if row.progress.discharged_by_safety
            || row.unlowered_clause_count != 0
            || row.progress.outcome == ProofStatus::ToolError
            || row
                .antt_receipt
                .iter()
                .chain(&row.conjunct_receipts)
                .any(|r| {
                    r.verdict == DualKernelVerdict::ToolError
                        || r.allow_axioms_used
                        || r.allow_holes_used
                })
        {
            failures.push(format!("{id} invalid control evidence or tool failure"));
        }
        if (row.progress.outcome == ProofStatus::Violated) != progress {
            failures.push(format!(
                "{id} expected progress violation={progress}, observed {}",
                row.progress.outcome
            ));
        }
        let diagnostic = row.diagnostic.as_deref().unwrap_or_default();
        let missing_external = diagnostic
            .contains("C-2 extern_contract! fail-closed: undeclared external crate call(s): ");
        let correct_source = if undeclared {
            prior && row.proof_status == ProofStatus::Violated && missing_external
        } else if functional {
            row.proof_status == ProofStatus::Violated
                && matches!(
                    row.domain,
                    VerificationDomain::Scalar
                        | VerificationDomain::Structured
                        | VerificationDomain::Collections
                        | VerificationDomain::Transfer
                        | VerificationDomain::Events
                )
                && !missing_external
                && !diagnostic.is_empty()
        } else {
            matches!(
                row.proof_status,
                ProofStatus::Proved | ProofStatus::Conditional
            )
        };
        if !correct_source {
            failures.push(format!(
                "{id} expected functional violation={functional}, undeclared call={undeclared}, observed {} in {:?}: {diagnostic}",
                row.proof_status, row.domain
            ));
        }
        if selected {
            controls.push(json!({
                "target": row.target_id, "source": row.source_file, "definition": row.qualified_name,
                "domain": row.domain, "source_status": row.proof_status,
                "progress": row.progress, "diagnostic": row.diagnostic,
            }));
        }
    }
    for (id, (target, file)) in existing {
        failures.push(format!("cfg variant removed {id} {target:?} {file}"));
    }
    let passed = failures.is_empty();
    let report = json!({
        "kind": "rust-cfg-controls", "schema_version": 1, "group": name, "selection": group,
        "configuration_sha256": canonical_json_sha256(&config).map_err(|e| e.to_string())?,
        "baseline_receipt_sha256": baseline.receipt_sha256, "variant_receipt_sha256": variant.receipt_sha256,
        "controls": controls, "failures": failures, "passed": passed,
    });
    emit(cli, args, root, name, &report, &failures, out)
}

pub(super) fn emit(
    cli: &Cli,
    args: &MutateArgs,
    root: &Path,
    name: &str,
    report: &serde_json::Value,
    failures: &[String],
    out: &mut impl Write,
) -> Result<bool, String> {
    let passed = failures.is_empty();
    let text = to_pretty_canonical_json_string(report).map_err(|e| e.to_string())?;
    if let Some(path) = &args.replay {
        if read_regular_to_string(path)
            .map_err(|e| e.to_string())?
            .trim()
            != text.trim()
        {
            return Err("Rust control report differs from fresh replay".into());
        }
    }
    if let Some(path) = &cli.output {
        let code = if passed {
            ExitCode::Pass
        } else {
            ExitCode::GateFailed
        };
        persist_mutation_output(path, root, report, code)?;
    }
    if !cli.quiet {
        if args.json || cli.format == OutputFormat::Json {
            writeln!(out, "{text}").map_err(|e| e.to_string())?;
        } else {
            writeln!(
                out,
                "{name}: {} controls, {} failures",
                report["controls"].as_array().map_or(0, Vec::len),
                failures.len()
            )
            .map_err(|e| e.to_string())?;
            for reason in failures {
                writeln!(out, "{reason}").map_err(|e| e.to_string())?;
            }
        }
    }
    Ok(passed)
}
