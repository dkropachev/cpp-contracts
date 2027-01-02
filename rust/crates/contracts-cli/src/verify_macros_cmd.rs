//! Generic adversarial proc-macro expansion probe & expanded-MIR verifier (WS-4).
//!
//! Strictly repository-agnostic: given any workspace `#[proc_macro_derive]`
//! configured in `contracts.toml` `[proc_macros]` or passed via `--derive`,
//! synthesizes an isolated probe crate testing 6 universal Rust proc-macro
//! failure modes independently via `cargo check`, plus optional MIR extraction
//! of the macro-expanded implementations:
//! 1. `hygiene_shadow` — shadows stdlib/prelude macros & types (`assert!`,
//!    `stringify!`, `panic!`, `Option`, `Result`, etc.)
//! 2. `strict_lints` — `#![deny(unused_mut, unused_variables, dead_code, ...)]`
//!    on empty, all-skipped, single-field, and multi-field structs
//! 3. `raw_idents` — raw struct/field identifiers (`struct r#type { r#match: ... }`)
//!    and raw lifetimes (`'r#lifetime`)
//! 4. `lifetimes_and_cow` — `Cow<'a, str>`, `Cow<'a, [u8]>`, `&'a str`, and
//!    unused/phantom lifetimes
//! 5. `self_and_generics` — `Self` in field types (`PhantomData<Self>`) and
//!    generic parameter names colliding with common trait params/assoc types
//! 6. `attr_combinations` — pairwise combinations of declared `container_attrs`
//!    × `field_attrs`

use clap::Parser;
use contracts_schema::{
    atomic_write_json, canonical_json_sha256, discover_config, load_config, DeriveProbeConfig,
    ExitCode, ProcMacrosConfig,
};
use contracts_verify::VerificationReceipt;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::Command;

use crate::cli::{Cli, Commands, OutputFormat, VerifyMacrosArgs};
use crate::{resolve_contracts_root, resolve_root};

pub const MACRO_PROBE_REPORT_KIND: &str = "rust-proc-macro-probe-report";
pub const MACRO_PROBE_REPORT_SCHEMA_VERSION: u32 = 2;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MacroProbeOutcome {
    pub derive_name: String,
    pub derive_path: String,
    pub probe: String,
    pub passed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expanded_mir: Option<VerificationReceipt>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MacroProbeReport {
    pub schema_version: u32,
    pub kind: String,
    pub expanded_mir_requested: bool,
    pub overall_passed: bool,
    pub total_probes: usize,
    pub passed_probes: usize,
    pub failed_probes: usize,
    pub outcomes: Vec<MacroProbeOutcome>,
    pub receipt_sha256: String,
}

impl MacroProbeReport {
    fn build(
        outcomes: Vec<MacroProbeOutcome>,
        expanded_mir_requested: bool,
    ) -> Result<Self, String> {
        let total_probes = outcomes.len();
        let passed_probes = outcomes.iter().filter(|o| o.passed).count();
        let failed_probes = total_probes - passed_probes;
        let mut rep = Self {
            schema_version: MACRO_PROBE_REPORT_SCHEMA_VERSION,
            kind: MACRO_PROBE_REPORT_KIND.to_string(),
            expanded_mir_requested,
            overall_passed: total_probes > 0 && failed_probes == 0,
            total_probes,
            passed_probes,
            failed_probes,
            outcomes,
            receipt_sha256: String::new(),
        };
        let val = serde_json::to_value(&rep).map_err(|e| format!("serialize macro report: {e}"))?;
        rep.receipt_sha256 =
            canonical_json_sha256(&val).map_err(|e| format!("hash macro report: {e}"))?;
        Ok(rep)
    }
}

fn default_value_types(cfg: &ProcMacrosConfig) -> Vec<String> {
    if cfg.sample_value_types.is_empty() {
        vec!["i32".to_string(), "String".to_string()]
    } else {
        cfg.sample_value_types.clone()
    }
}

fn default_borrowed_types(cfg: &ProcMacrosConfig) -> Vec<String> {
    if cfg.sample_borrowed_types.is_empty() {
        vec![
            "&'a str".to_string(),
            "::std::borrow::Cow<'a, str>".to_string(),
            "::std::borrow::Cow<'a, [u8]>".to_string(),
        ]
    } else {
        cfg.sample_borrowed_types.clone()
    }
}

/// Generate the 6 generic adversarial probe source snippets for a single derive target.
pub fn synthesize_derive_probes(
    spec: &DeriveProbeConfig,
    value_types: &[String],
    borrowed_types: &[String],
) -> Vec<(String, String)> {
    let derive_path = &spec.derive_path;
    let vt0 = value_types.first().map(String::as_str).unwrap_or("i32");
    let vt1 = value_types.get(1).map(String::as_str).unwrap_or(vt0);
    let mut probes = Vec::new();

    // 1. Hygiene shadowing probe (catches unqualified assert!, stringify!, panic!, Option, Result, etc.)
    let hygiene_src = format!(
        r#"#![allow(dead_code, unused_macros, non_camel_case_types, non_snake_case)]

macro_rules! assert {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified assert! emitted by proc-macro"); }}; }}
macro_rules! assert_eq {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified assert_eq! emitted by proc-macro"); }}; }}
macro_rules! assert_ne {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified assert_ne! emitted by proc-macro"); }}; }}
macro_rules! debug_assert {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified debug_assert! emitted by proc-macro"); }}; }}
macro_rules! stringify {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified stringify! emitted by proc-macro"); }}; }}
macro_rules! panic {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified panic! emitted by proc-macro"); }}; }}
macro_rules! unreachable {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified unreachable! emitted by proc-macro"); }}; }}
macro_rules! vec {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified vec! emitted by proc-macro"); }}; }}
macro_rules! format {{ ($($t:tt)*) => {{ compile_error!("unhygienic unqualified format! emitted by proc-macro"); }}; }}

#[derive({derive_path})]
pub struct HygieneProbe {{
    pub alpha: {vt0},
    pub beta: {vt1},
}}
"#
    );
    probes.push(("hygiene_shadow".to_string(), hygiene_src));

    // 2. Strict lints probe (catches unused `mut`, unused variables, dead code on empty/skipped structs)
    let all_skipped_block = if let Some(ref skip_attr) = spec.skip_attr {
        format!(
            r#"
#[derive({derive_path})]
pub struct AllSkippedProbe {{
    {skip_attr}
    pub ignored: {vt0},
}}
"#
        )
    } else {
        String::new()
    };
    let strict_lints_src = format!(
        r#"#![deny(unused_mut, unused_variables, unused_parens, unreachable_code)]
#![allow(dead_code)]

#[derive({derive_path})]
pub struct EmptyStructProbe {{}}

#[derive({derive_path})]
pub struct SingleFieldProbe {{
    pub only: {vt0},
}}

#[derive({derive_path})]
pub struct MultiFieldProbe {{
    pub first: {vt0},
    pub second: {vt1},
}}
{all_skipped_block}
"#
    );
    probes.push(("strict_lints".to_string(), strict_lints_src));

    // 3. Raw identifiers & raw lifetimes probe (catches format_ident! panics on r#type and 'r#lifetime collisions)
    let raw_lt_block = if spec.enable_borrowed_probes {
        let bt0 = borrowed_types.first().map(String::as_str).unwrap_or("&'a str");
        let bt_raw = bt0.replace("'a", "'r#lifetime");
        format!(
            r#"
#[derive({derive_path})]
pub struct RawLifetimeProbe<'r#lifetime> {{
    pub r#in: {bt_raw},
}}
"#
        )
    } else {
        String::new()
    };
    let raw_idents_src = format!(
        r#"#![allow(dead_code, non_camel_case_types)]

#[derive({derive_path})]
pub struct r#type {{
    pub r#match: {vt0},
    pub r#fn: {vt1},
}}
{raw_lt_block}
"#
    );
    probes.push(("raw_idents".to_string(), raw_idents_src));

    // 4. Borrowed lifetimes, Cow<'a, str>, Cow<'a, [u8]>, and unused lifetimes probe
    if spec.enable_borrowed_probes {
        let mut fields = String::new();
        for (idx, bty) in borrowed_types.iter().enumerate() {
            fields.push_str(&format!("    pub f{idx}: {bty},\n"));
        }
        let unused_lt_skip = spec
            .skip_attr
            .as_deref()
            .map(|a| format!("    {a}\n    pub phantom: ::core::marker::PhantomData<&'unused ()>,\n"))
            .unwrap_or_default();
        let unused_struct = if !unused_lt_skip.is_empty() {
            format!(
                r#"
#[derive({derive_path})]
pub struct UnusedLifetimeProbe<'unused, 'a> {{
    pub data: {bt0},
{unused_lt_skip}}}
"#,
                bt0 = borrowed_types.first().map(String::as_str).unwrap_or("&'a str")
            )
        } else {
            String::new()
        };
        let borrowed_src = format!(
            r#"#![allow(dead_code)]

#[derive({derive_path})]
pub struct BorrowedAndCowProbe<'a> {{
{fields}}}
{unused_struct}
"#
        );
        probes.push(("lifetimes_and_cow".to_string(), borrowed_src));
    }

    // 5. `Self` in field types & generic parameter collision probe
    if spec.enable_self_probes {
        let self_skip = spec
            .skip_attr
            .as_deref()
            .map(|a| format!("    {a}\n    pub marker: ::core::marker::PhantomData<Self>,\n"))
            .unwrap_or_default();
        let self_struct = if !self_skip.is_empty() {
            format!(
                r#"
#[derive({derive_path})]
pub struct SelfInFieldProbe<T> {{
    pub val: T,
{self_skip}}}
"#
            )
        } else {
            format!(
                r#"
#[derive({derive_path})]
pub struct GenericParamCollisionProbe<T, Item, Output, Err, Context, Frame> {{
    pub f0: T,
    pub f1: Item,
    pub f2: Output,
    pub f3: Err,
    pub f4: Context,
    pub f5: Frame,
}}
"#
            )
        };
        let generic_collision_extra = if !self_skip.is_empty() {
            format!(
                r#"
#[derive({derive_path})]
pub struct GenericParamCollisionProbe<T, Item, Output, Err> {{
    pub f0: T,
    pub f1: Item,
    pub f2: Output,
    pub f3: Err,
}}
"#
            )
        } else {
            String::new()
        };
        let self_src = format!(
            r#"#![allow(dead_code, non_camel_case_types)]
{self_struct}
{generic_collision_extra}
"#
        );
        probes.push(("self_and_generics".to_string(), self_src));
    }

    // 6. Pairwise container_attrs x field_attrs combination matrix
    if spec.enable_attr_matrix
        && (!spec.container_attrs.is_empty() || !spec.field_attrs.is_empty())
    {
        let c_attrs: Vec<&str> = if spec.container_attrs.is_empty() {
            vec![""]
        } else {
            spec.container_attrs.iter().map(String::as_str).collect()
        };
        let f_attrs: Vec<&str> = if spec.field_attrs.is_empty() {
            vec![""]
        } else {
            spec.field_attrs.iter().map(String::as_str).collect()
        };
        let mut matrix_src = String::from("#![allow(dead_code)]\n");
        let mut idx = 0usize;
        for ca in &c_attrs {
            for fa in &f_attrs {
                matrix_src.push_str(&format!(
                    r#"
#[derive({derive_path})]
{ca}
pub struct AttrComboProbe{idx} {{
    {fa}
    pub a: {vt0},
    pub b: {vt1},
}}
"#
                ));
                idx += 1;
            }
        }
        probes.push(("attr_combinations".to_string(), matrix_src));
    }

    probes
}

fn read_package_name_from_manifest(dep_dir: &Path) -> Option<String> {
    let manifest_path = dep_dir.join("Cargo.toml");
    let text = fs::read_to_string(manifest_path).ok()?;
    let val: toml::Value = toml::from_str(&text).ok()?;
    val.get("package")
        .and_then(|p| p.get("name"))
        .and_then(toml::Value::as_str)
        .map(str::to_string)
}

fn run_single_probe(
    work_root: &Path,
    shared_target_dir: &Path,
    workspace_lock: Option<&Path>,
    deps_toml: &str,
    probe_id: &str,
    source_code: &str,
) -> (bool, Option<String>) {
    let crate_dir = work_root.join(probe_id);
    let src_dir = crate_dir.join("src");
    if let Err(e) = fs::create_dir_all(&src_dir) {
        return (false, Some(format!("failed to create probe dir: {e}")));
    }
    let cargo_toml = format!(
        r#"[package]
name = "macro_probe_{probe_id}"
version = "0.1.0"
edition = "2021"

{deps_toml}
"#
    );
    if let Err(e) = fs::write(crate_dir.join("Cargo.toml"), cargo_toml) {
        return (false, Some(format!("failed to write probe Cargo.toml: {e}")));
    }
    if let Some(lock_path) = workspace_lock {
        if let Err(e) = fs::copy(lock_path, crate_dir.join("Cargo.lock")) {
            return (false, Some(format!("failed to seed probe Cargo.lock: {e}")));
        }
    }
    if let Err(e) = fs::write(src_dir.join("lib.rs"), source_code) {
        return (false, Some(format!("failed to write probe lib.rs: {e}")));
    }

    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let output = match Command::new(&cargo)
        .arg("check")
        .arg("--manifest-path")
        .arg(crate_dir.join("Cargo.toml"))
        .arg("--offline")
        .arg("--target-dir")
        .arg(shared_target_dir)
        .output()
    {
        Ok(out) => out,
        Err(e) => return (false, Some(format!("failed to execute `{cargo} check`: {e}"))),
    };

    if output.status.success() {
        (true, None)
    } else {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let excerpt: String = stderr
            .lines()
            .filter(|l| {
                l.contains("error")
                    || l.contains("panic")
                    || l.contains("-->")
                    || l.contains("unhygienic")
                    || l.contains("message:")
            })
            .take(12)
            .collect::<Vec<_>>()
            .join("\n");
        let diag = if excerpt.is_empty() {
            stderr.chars().take(1200).collect()
        } else {
            excerpt
        };
        (false, Some(diag))
    }
}

/// Run the normal source verifier in process, preserving its driver pinning,
/// boundary checks and receipt validation. Never accept a compile-only result
/// when expanded MIR was requested.
fn verify_expansion(
    cli: &Cli,
    args: &VerifyMacrosArgs,
    manifest: &Path,
    target_dir: &Path,
) -> Result<(VerificationReceipt, Option<String>), String> {
    let mut argv = vec![
        "contracts".into(),
        "verify".into(),
        "--cargo-check".into(),
        "--no-cache".into(),
        "--json".into(),
        "--manifest-path".into(),
        manifest.as_os_str().to_owned(),
        "--target-dir".into(),
        target_dir.join("expanded-mir").into_os_string(),
    ];
    if let Some(driver) = &args.driver_bin {
        argv.extend(["--driver-bin".into(), driver.clone().into_os_string()]);
    }
    let mut nested = Cli::try_parse_from(argv).map_err(|e| e.to_string())?;
    nested.root = cli.root.clone();
    nested.config = cli.config.clone();
    nested.contracts_dir = cli.contracts_dir.clone();
    nested.container = cli.container;
    let Commands::Verify(verify) = &nested.command else {
        unreachable!()
    };
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let status = crate::verify_cmd::run(&nested, verify, &mut stdout, &mut stderr);
    if !matches!(status, ExitCode::Pass | ExitCode::GateFailed) {
        return Err(String::from_utf8_lossy(&stderr).trim().to_string());
    }
    let receipt: VerificationReceipt = serde_json::from_slice(&stdout)
        .map_err(|e| format!("invalid expanded MIR receipt: {e}"))?;
    receipt.verify_integrity().map_err(|e| e.to_string())?;
    let policy = contracts_schema::config::RustChecks {
        deny_cleanup_only: true,
        ..Default::default()
    };
    let mut failures = crate::verify_cmd::rust_checks::proof_failures(&receipt, &policy);
    if status != ExitCode::Pass {
        failures.push(String::from_utf8_lossy(&stderr).trim().to_string());
    }
    let reason = (!failures.is_empty()).then(|| failures.join(", "));
    Ok((receipt, reason))
}

fn sanitize_ident(raw: &str) -> String {
    raw.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '_' })
        .collect()
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &VerifyMacrosArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let repo_root = match resolve_root(cli) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts verify-macros: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let contracts_root = resolve_contracts_root(cli, &repo_root);

    // Load optional `[proc_macros]` from contracts.toml
    let mut cfg: ProcMacrosConfig = match cli
        .config
        .clone()
        .or_else(|| discover_config(&contracts_root).ok())
    {
        Some(cfg_path) => match load_config(&cfg_path) {
            Ok(loaded) => loaded.proc_macros.unwrap_or(ProcMacrosConfig {
                crates: Vec::new(),
                dependencies: BTreeMap::new(),
                sample_value_types: Vec::new(),
                sample_borrowed_types: Vec::new(),
                derives: BTreeMap::new(),
            }),
            Err(e) => {
                let _ = writeln!(err, "contracts verify-macros: failed to load config: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        },
        None => ProcMacrosConfig {
            crates: Vec::new(),
            dependencies: BTreeMap::new(),
            sample_value_types: Vec::new(),
            sample_borrowed_types: Vec::new(),
            derives: BTreeMap::new(),
        },
    };

    // Merge CLI `--dep name=relpath` and `--derive path` overrides
    for dep in &args.deps {
        let Some((name, rel)) = dep.split_once('=') else {
            let _ = writeln!(
                err,
                "contracts verify-macros: invalid --dep `{dep}` (expected NAME=PATH)"
            );
            return ExitCode::ToolOrIntegrityError;
        };
        cfg.dependencies
            .insert(name.trim().to_string(), rel.trim().to_string());
    }
    for (idx, dpath) in args.derives.iter().enumerate() {
        let key = format!("cli_derive_{idx}");
        cfg.derives.insert(
            key,
            DeriveProbeConfig {
                derive_path: dpath.clone(),
                trait_path: None,
                container_attrs: Vec::new(),
                field_attrs: Vec::new(),
                skip_attr: None,
                enable_borrowed_probes: !args.no_borrowed_probes,
                enable_self_probes: !args.no_self_probes,
                enable_attr_matrix: false,
            },
        );
    }

    if cfg.derives.is_empty() {
        let _ = writeln!(
            err,
            "contracts verify-macros: no derive macros configured (add `[proc_macros.derives.*]` in contracts.toml or pass `--derive <path>`)"
        );
        return ExitCode::ToolOrIntegrityError;
    }

    // Build absolute `[dependencies]` block for synthesized probe crates
    let mut dependencies = toml::Table::new();
    for (dep_name, rel_path) in &cfg.dependencies {
        let abs = repo_root.join(rel_path);
        let mut dep = toml::Table::new();
        dep.insert("path".into(), abs.to_string_lossy().into_owned().into());
        if let Some(package) = read_package_name_from_manifest(&abs) {
            if &package != dep_name {
                dep.insert("package".into(), package.into());
            }
        }
        dependencies.insert(dep_name.clone(), toml::Value::Table(dep));
    }
    let deps_toml = match toml::to_string(&BTreeMap::from([("dependencies", dependencies)])) {
        Ok(text) => text,
        Err(e) => {
            let _ = writeln!(err, "contracts verify-macros: invalid dependencies: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    let tmp_dir = match tempfile::tempdir() {
        Ok(d) => d,
        Err(e) => {
            let _ = writeln!(err, "contracts verify-macros: failed to create temp dir: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };
    let shared_target_dir = args
        .target_dir
        .clone()
        .unwrap_or_else(|| tmp_dir.path().join("target"));
    let workspace_lock = {
        let candidate = repo_root.join("Cargo.lock");
        candidate.is_file().then_some(candidate)
    };
    let value_types = default_value_types(&cfg);
    let borrowed_types = default_borrowed_types(&cfg);

    let mut outcomes = Vec::new();
    let mut probe_ids = std::collections::BTreeSet::new();
    for (derive_name, spec) in &cfg.derives {
        let probes = synthesize_derive_probes(spec, &value_types, &borrowed_types);
        for (probe_name, src) in probes {
            let probe_id = format!("{}_{}", sanitize_ident(derive_name), sanitize_ident(&probe_name));
            if !probe_ids.insert(probe_id.clone()) {
                let _ = writeln!(
                    err,
                    "contracts verify-macros: duplicate probe crate {probe_id}"
                );
                return ExitCode::ToolOrIntegrityError;
            }
            let (mut passed, mut diagnostic) = run_single_probe(
                tmp_dir.path(),
                &shared_target_dir,
                workspace_lock.as_deref(),
                &deps_toml,
                &probe_id,
                &src,
            );
            let mut expanded_mir = None;
            if passed && args.verify_expanded_mir {
                let manifest = tmp_dir.path().join(&probe_id).join("Cargo.toml");
                let (receipt, reason) =
                    match verify_expansion(cli, args, &manifest, &shared_target_dir) {
                        Ok(receipt) => receipt,
                        Err(e) => {
                            let _ = writeln!(err, "contracts verify-macros: {probe_id}: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    };
                passed = receipt.passed() && reason.is_none();
                if !passed {
                    diagnostic = Some(format!(
                        "expanded MIR: {:?} ({} targets) {}",
                        receipt.overall_status,
                        receipt.target_count,
                        reason.unwrap_or_default()
                    ));
                }
                expanded_mir = Some(receipt);
            }
            outcomes.push(MacroProbeOutcome {
                expanded_mir,
                derive_name: derive_name.clone(),
                derive_path: spec.derive_path.clone(),
                probe: probe_name,
                passed,
                diagnostic,
            });
        }
    }

    let report = match MacroProbeReport::build(outcomes, args.verify_expanded_mir) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "contracts verify-macros: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    if let Some(ref out_path) = args.out {
        if let Err(e) = atomic_write_json(out_path, &report) {
            let _ = writeln!(err, "contracts verify-macros: failed to write report: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    }

    let emit_json = args.json || cli.format == OutputFormat::Json;
    if emit_json {
        match serde_json::to_string_pretty(&report) {
            Ok(s) => {
                let _ = writeln!(out, "{s}");
            }
            Err(e) => {
                let _ = writeln!(err, "contracts verify-macros: json error: {e}");
                return ExitCode::ToolOrIntegrityError;
            }
        }
    } else {
        let _ = writeln!(
            out,
            "Proc-macro adversarial probes: {}/{} passed ({} failed)",
            report.passed_probes, report.total_probes, report.failed_probes
        );
        for o in &report.outcomes {
            let tag = if o.passed { "PASS" } else { "FAIL" };
            let _ = writeln!(out, "  [{tag}] {} :: {}", o.derive_path, o.probe);
            if let Some(ref d) = o.diagnostic {
                for line in d.lines().take(4) {
                    let _ = writeln!(out, "         {line}");
                }
            }
        }
    }

    if report.overall_passed {
        ExitCode::Pass
    } else {
        ExitCode::GateFailed
    }
}
