//! `contracts exec` — native Rust M2 executable assurance CLI subcommands (#297):
//!   - `contracts exec ir`
//!   - `contracts exec x86`
//!   - `contracts exec conc`
//!   - `contracts exec pilot`
//!   - `contracts exec verify`
//!   - `contracts exec matrix`

use contracts_antt::AnTTRunner;
use contracts_exec::concurrency_lowering::run_concurrency_lowering_pipeline;
use contracts_exec::llvm_ir::{
    extract_llvm_ir, extract_validation_fixture, verify_llvm_correspondence_dual_kernel,
    BuildProfile, SourceFunctionSpec,
};
use contracts_exec::matrix::{
    build_canonical_matrix_fixture, evaluate_executable_matrix, verify_matrix_dual_kernel,
    ExecutableMatrixSpec, MatrixRepoKind, MatrixVerdict,
};
use contracts_exec::pilot::{
    run_declarative_pilot, verify_pilot_receipt, InvalidationAxis, PilotEvidenceReceipt,
    PilotRunOptions,
};
use contracts_exec::target_x86_64::{
    extract_x86_64_validation_fixture, parse_elf64_object, verify_x86_64_dual_kernel,
};
use contracts_schema::{
    atomic_write_json, discover_config, load_config, read_regular_to_string,
    reject_symlink_ancestors, to_pretty_canonical_json_string, ExitCode, ProjectLanguage,
    ProofStatus,
};
use std::io::Write;
use std::path::Path;
use tempfile::TempDir;

use crate::cli::{Cli, ExecArgs, ExecCommand, InitLang, OutputFormat};
use crate::container::{build_container_argv, plan_container_execution, ContainerPlan};
use crate::resolve_root;
use crate::verify_cmd::{
    build_host_probe_env, execute_container_plan, map_path_to_container, resolve_toolchain,
};

fn to_project_lang(l: InitLang) -> ProjectLanguage {
    match l {
        InitLang::Cpp => ProjectLanguage::Cpp,
        InitLang::Rust => ProjectLanguage::Rust,
    }
}

fn format_str(fmt: OutputFormat) -> &'static str {
    match fmt {
        OutputFormat::Human => "human",
        OutputFormat::Table => "table",
        OutputFormat::Json => "json",
        OutputFormat::Markdown => "markdown",
        OutputFormat::Sarif => "sarif",
    }
}

fn spec_for_function(
    fn_name: &str,
    lang: ProjectLanguage,
    profile: &str,
    opt_level: u8,
) -> Result<SourceFunctionSpec, String> {
    match fn_name {
        "scalar_convert_add" => Ok(SourceFunctionSpec::scalar_convert_add(lang, profile, opt_level)),
        "slice_lookup" => Ok(SourceFunctionSpec::slice_lookup(lang, profile, opt_level)),
        "buf_append" => Ok(SourceFunctionSpec::buf_append(lang, profile, opt_level)),
        other => Err(format!(
            "unknown built-in M2 target function `{other}` (expected `scalar_convert_add`, `slice_lookup`, or `buf_append`)"
        )),
    }
}

fn write_output_artifact<T: serde::Serialize>(
    out_opt: Option<&Path>,
    default_filename: &str,
    value: &T,
) -> Result<(), String> {
    let Some(path) = out_opt else {
        return Ok(());
    };
    reject_symlink_ancestors(path, None).map_err(|e| e.to_string())?;
    if path.extension().and_then(|s| s.to_str()) == Some("json") {
        atomic_write_json(path, value).map_err(|e| e.to_string())
    } else {
        atomic_write_json(&path.join(default_filename), value).map_err(|e| e.to_string())
    }
}

fn render_output<T: serde::Serialize, W: Write>(
    fmt: OutputFormat,
    quiet: bool,
    value: &T,
    human: &str,
    markdown: &str,
    out: &mut W,
) {
    if quiet {
        return;
    }
    match fmt {
        OutputFormat::Json | OutputFormat::Sarif => {
            if let Ok(text) = to_pretty_canonical_json_string(value) {
                let _ = write!(out, "{text}");
            }
        }
        OutputFormat::Markdown => {
            let _ = write!(out, "{markdown}");
        }
        OutputFormat::Human | OutputFormat::Table => {
            let _ = write!(out, "{human}");
        }
    }
}

/// Construct the delegated in-container CLI argv for ANY `contracts exec <subcommand>`,
/// mapping and forwarding EVERY user-supplied path and flag fail-closed.
///
/// Returns `Err` (never silently dropping user inputs!) if any path cannot be mapped
/// into `/workspace` (e.g. lies outside `repo_root` or traverses a symlink).
pub fn build_delegated_exec_args(
    cli: &Cli,
    args: &ExecArgs,
    repo_root: &Path,
) -> Result<Vec<String>, String> {
    let sub_json = match &args.command {
        ExecCommand::Ir { json, .. }
        | ExecCommand::X86 { json, .. }
        | ExecCommand::Conc { json, .. }
        | ExecCommand::Pilot { json, .. }
        | ExecCommand::Verify { json, .. }
        | ExecCommand::Matrix { json, .. } => *json,
    };
    let fmt = if sub_json { OutputFormat::Json } else { cli.format };

    let mut sub = vec!["--format".to_string(), format_str(fmt).to_string()];
    if cli.quiet {
        sub.push("--quiet".to_string());
    }
    if let Some(ref o) = cli.output {
        let mapped = map_path_to_container(o, repo_root, "--output")?;
        sub.push("--output".to_string());
        sub.push(mapped);
    }

    sub.push("exec".to_string());

    let lang_str = |l: &InitLang| match l {
        InitLang::Cpp => "cpp",
        InitLang::Rust => "rust",
    };

    match &args.command {
        ExecCommand::Ir {
            pilot,
            lang,
            profile,
            source,
            function,
            compiler_bin,
            ..
        } => {
            sub.push("ir".to_string());
            if let Some(ref p) = pilot {
                sub.push("--pilot".to_string());
                sub.push(p.clone());
            }
            sub.push("--lang".to_string());
            sub.push(lang_str(lang).to_string());
            sub.push("--profile".to_string());
            sub.push(profile.clone());
            sub.push("--function".to_string());
            sub.push(function.clone());
            if let Some(ref s) = source {
                let mapped = map_path_to_container(s, repo_root, "--source")?;
                sub.push("--source".to_string());
                sub.push(mapped);
            }
            if let Some(ref cb) = compiler_bin {
                let mapped = map_path_to_container(cb, repo_root, "--compiler-bin")?;
                sub.push("--compiler-bin".to_string());
                sub.push(mapped);
            }
        }
        ExecCommand::X86 {
            pilot,
            lang,
            profile,
            object,
            function,
            compiler_bin,
            ..
        } => {
            sub.push("x86".to_string());
            if let Some(ref p) = pilot {
                sub.push("--pilot".to_string());
                sub.push(p.clone());
            }
            sub.push("--lang".to_string());
            sub.push(lang_str(lang).to_string());
            sub.push("--profile".to_string());
            sub.push(profile.clone());
            sub.push("--function".to_string());
            sub.push(function.clone());
            if let Some(ref o) = object {
                let mapped = map_path_to_container(o, repo_root, "--object")?;
                sub.push("--object".to_string());
                sub.push(mapped);
            }
            if let Some(ref cb) = compiler_bin {
                let mapped = map_path_to_container(cb, repo_root, "--compiler-bin")?;
                sub.push("--compiler-bin".to_string());
                sub.push(mapped);
            }
        }
        ExecCommand::Conc {
            pilot,
            lang,
            profile,
            compiler_bin,
            ..
        } => {
            sub.push("conc".to_string());
            if let Some(ref p) = pilot {
                sub.push("--pilot".to_string());
                sub.push(p.clone());
            }
            sub.push("--lang".to_string());
            sub.push(lang_str(lang).to_string());
            sub.push("--profile".to_string());
            sub.push(profile.clone());
            if let Some(ref cb) = compiler_bin {
                let mapped = map_path_to_container(cb, repo_root, "--compiler-bin")?;
                sub.push("--compiler-bin".to_string());
                sub.push(mapped);
            }
        }
        ExecCommand::Pilot {
            name,
            profile,
            clang_bin,
            ..
        } => {
            sub.push("pilot".to_string());
            sub.push("--name".to_string());
            sub.push(name.clone());
            if let Some(ref p) = profile {
                sub.push("--profile".to_string());
                sub.push(p.clone());
            }
            if let Some(ref cb) = clang_bin {
                let mapped = map_path_to_container(cb, repo_root, "--clang-bin")?;
                sub.push("--clang-bin".to_string());
                sub.push(mapped);
            }
        }
        ExecCommand::Verify {
            receipt,
            pilot,
            expected_profile,
            ..
        } => {
            sub.push("verify".to_string());
            let mapped = map_path_to_container(receipt, repo_root, "--receipt")?;
            sub.push("--receipt".to_string());
            sub.push(mapped);
            if let Some(ref p) = pilot {
                sub.push("--pilot".to_string());
                sub.push(p.clone());
            }
            if let Some(ref ep) = expected_profile {
                sub.push("--expected-profile".to_string());
                sub.push(ep.clone());
            }
        }
        ExecCommand::Matrix {
            spec,
            incremental_spec,
            repo,
            profile,
            eval_only,
            ..
        } => {
            sub.push("matrix".to_string());
            sub.push("--repo".to_string());
            sub.push(repo.clone());
            if let Some(ref p) = profile {
                sub.push("--profile".to_string());
                sub.push(p.clone());
            }
            if let Some(ref sp) = spec {
                let mapped = map_path_to_container(sp, repo_root, "--spec")?;
                sub.push("--spec".to_string());
                sub.push(mapped);
            }
            if let Some(ref inc) = incremental_spec {
                let mapped = map_path_to_container(inc, repo_root, "--incremental-spec")?;
                sub.push("--incremental-spec".to_string());
                sub.push(mapped);
            }
            if *eval_only {
                sub.push("--eval-only".to_string());
            }
        }
    }

    Ok(sub)
}

fn maybe_delegate_container<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ExecArgs,
    root: &Path,
    needs_toolchain: bool,
    explicit_tools: bool,
    out: &mut W1,
    err: &mut W2,
) -> Result<Option<ExitCode>, String> {
    let (probe_env, _) = build_host_probe_env(cli, root, explicit_tools)?;
    let initial = plan_container_execution(cli.container, needs_toolchain, &probe_env, &[]);
    let effective = match initial {
        ContainerPlan::Delegate {
            runtime,
            image,
            reason,
            ..
        } => {
            let sub_args = build_delegated_exec_args(cli, args, &probe_env.repo_root)?;
            match build_container_argv(
                runtime,
                &image,
                &probe_env.repo_root,
                probe_env.config_path.as_deref(),
                &sub_args,
            ) {
                Ok(argv) => ContainerPlan::Delegate {
                    runtime,
                    image,
                    argv,
                    reason,
                },
                Err(r) => ContainerPlan::Unavailable { reason: r },
            }
        }
        other => other,
    };
    Ok(execute_container_plan(&effective, out, err))
}

fn load_contracts_cfg(cli: &Cli, root: &Path) -> Result<contracts_schema::ContractsConfig, String> {
    let path = match &cli.config {
        Some(p) => p.clone(),
        None => discover_config(root).map_err(|e| format!("failed to locate contracts.toml: {e}"))?,
    };
    load_config(&path).map_err(|e| format!("failed to load contracts.toml: {e}"))
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &ExecArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts exec: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    match &args.command {
        ExecCommand::Ir {
            pilot: _,
            lang,
            profile,
            source,
            function,
            json,
            compiler_bin,
            antt_bin,
            antt_core_bin,
            antt_root,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            let explicit_tools =
                antt_bin.is_some() && antt_core_bin.is_some() && antt_root.is_some();
            match maybe_delegate_container(cli, args, &root, true, explicit_tools, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec ir: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }

            let tc = match resolve_toolchain(
                antt_bin.as_deref(),
                antt_core_bin.as_deref(),
                antt_root.as_deref(),
            ) {
                Ok(t) => t,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec ir: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let runner = AnTTRunner::new(tc);
            let plang = to_project_lang(*lang);
            let tmp = match TempDir::new() {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(err, "contracts exec ir: tempdir error: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let extracted = match source {
                Some(src_path) => {
                    let bp = match BuildProfile::standard(plang, profile, compiler_bin.clone()) {
                        Ok(b) => b,
                        Err(e) => {
                            let _ = writeln!(err, "contracts exec ir: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    };
                    let ll_out = tmp.path().join("extracted.ll");
                    extract_llvm_ir(src_path, &ll_out, &bp, &[])
                }
                None => extract_validation_fixture(tmp.path(), plang, profile, compiler_bin.clone()),
            };
            let extracted = match extracted {
                Ok(o) => o,
                Err(e) => {
                    let _ = writeln!(err, "contracts exec ir: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let spec = match spec_for_function(
                function,
                plang,
                profile,
                extracted.receipt.opt_level,
            ) {
                Ok(s) => s,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec ir: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            match verify_llvm_correspondence_dual_kernel(
                &runner,
                &extracted.module,
                &spec,
                Some(&extracted.receipt),
            ) {
                Ok(ev) => {
                    if let Err(msg) =
                        write_output_artifact(cli.output.as_deref(), "llvm-ir-evidence.json", &ev)
                    {
                        let _ = writeln!(err, "contracts exec ir: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                    let human = format!(
                        "contracts exec ir: {} ({}/{}) -> {} (dual-kernel: {:?}, sha256: {})\n",
                        ev.correspondence.function_name,
                        ev.correspondence.language,
                        ev.correspondence.profile_id,
                        ev.correspondence.overall_outcome,
                        ev.antt_receipt.verdict,
                        ev.evidence_sha256
                    );
                    let md = format!(
                        "# LLVM IR Correspondence\n\n- **Function:** `{}`\n- **Profile:** `{}` (`{}`)\n- **Outcome:** `{}`\n- **Evidence SHA-256:** `{}`\n",
                        ev.correspondence.function_name,
                        ev.correspondence.profile_id,
                        ev.correspondence.language,
                        ev.correspondence.overall_outcome,
                        ev.evidence_sha256
                    );
                    render_output(fmt, cli.quiet, &ev, &human, &md, out);
                    match ev.correspondence.overall_outcome {
                        ProofStatus::Proved | ProofStatus::Conditional => ExitCode::Pass,
                        ProofStatus::ToolError => ExitCode::ToolOrIntegrityError,
                        _ => ExitCode::GateFailed,
                    }
                }
                Err(contracts_exec::ExecError::SymbolicViolation(msg))
                | Err(contracts_exec::ExecError::SymbolicUnsupported(msg)) => {
                    let _ = writeln!(err, "contracts exec ir: refinement failed: {msg}");
                    ExitCode::GateFailed
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts exec ir: {e}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }

        ExecCommand::X86 {
            pilot: _,
            lang,
            profile,
            object,
            function,
            json,
            compiler_bin,
            antt_bin,
            antt_core_bin,
            antt_root,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            let explicit_tools =
                antt_bin.is_some() && antt_core_bin.is_some() && antt_root.is_some();
            match maybe_delegate_container(cli, args, &root, true, explicit_tools, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec x86: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }

            let tc = match resolve_toolchain(
                antt_bin.as_deref(),
                antt_core_bin.as_deref(),
                antt_root.as_deref(),
            ) {
                Ok(t) => t,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec x86: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let runner = AnTTRunner::new(tc);
            let plang = to_project_lang(*lang);
            let tmp = match TempDir::new() {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(err, "contracts exec x86: tempdir error: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let (elf_obj, opt_level) = match object {
                Some(obj_path) => match parse_elf64_object(obj_path) {
                    Ok(o) => (o, 2u8),
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec x86: {e}");
                        return ExitCode::GateFailed;
                    }
                },
                None => match extract_x86_64_validation_fixture(
                    tmp.path(),
                    plang,
                    profile,
                    compiler_bin.clone(),
                ) {
                    Ok(o) => (o.object, o.opt_level),
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec x86: {e}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                },
            };
            let spec = match spec_for_function(function, plang, profile, opt_level) {
                Ok(s) => s,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec x86: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let declared = vec![
                "x86-64".to_string(),
                "cmov".to_string(),
                "ibt".to_string(),
            ];
            match verify_x86_64_dual_kernel(&runner, &elf_obj, &spec, &declared, None) {
                Ok(ev) => {
                    if let Err(msg) =
                        write_output_artifact(cli.output.as_deref(), "x86-64-evidence.json", &ev)
                    {
                        let _ = writeln!(err, "contracts exec x86: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                    let human = format!(
                        "contracts exec x86: {} ({}/{}) -> {} (insns={}, sha256={})\n",
                        ev.refinement.function_name,
                        ev.refinement.language,
                        ev.refinement.profile_id,
                        ev.overall_outcome,
                        ev.refinement.instruction_count,
                        ev.evidence_sha256
                    );
                    let md = format!(
                        "# x86-64 Target Refinement\n\n- **Function:** `{}`\n- **Instructions:** {}\n- **Outcome:** `{}`\n- **Evidence SHA-256:** `{}`\n",
                        ev.refinement.function_name,
                        ev.refinement.instruction_count,
                        ev.overall_outcome,
                        ev.evidence_sha256
                    );
                    render_output(fmt, cli.quiet, &ev, &human, &md, out);
                    match ev.overall_outcome {
                        ProofStatus::Proved | ProofStatus::Conditional => ExitCode::Pass,
                        ProofStatus::ToolError => ExitCode::ToolOrIntegrityError,
                        _ => ExitCode::GateFailed,
                    }
                }
                Err(contracts_exec::ExecError::X86Violation(msg))
                | Err(contracts_exec::ExecError::X86Unsupported(msg))
                | Err(contracts_exec::ExecError::Elf(msg)) => {
                    let _ = writeln!(err, "contracts exec x86: refinement failed: {msg}");
                    ExitCode::GateFailed
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts exec x86: {e}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }

        ExecCommand::Conc {
            pilot: _,
            lang,
            profile,
            json,
            compiler_bin,
            antt_bin,
            antt_core_bin,
            antt_root,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            let explicit_tools =
                antt_bin.is_some() && antt_core_bin.is_some() && antt_root.is_some();
            match maybe_delegate_container(cli, args, &root, true, explicit_tools, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec conc: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }

            let tc = match resolve_toolchain(
                antt_bin.as_deref(),
                antt_core_bin.as_deref(),
                antt_root.as_deref(),
            ) {
                Ok(t) => t,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec conc: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let runner = AnTTRunner::new(tc);
            let tmp = match TempDir::new() {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(err, "contracts exec conc: tempdir error: {e}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            match run_concurrency_lowering_pipeline(
                &runner,
                tmp.path(),
                to_project_lang(*lang),
                profile,
                compiler_bin.clone(),
            ) {
                Ok(receipt) => {
                    if let Err(msg) = write_output_artifact(
                        cli.output.as_deref(),
                        "concurrency-lowering-receipt.json",
                        &receipt,
                    ) {
                        let _ = writeln!(err, "contracts exec conc: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                    let human = format!(
                        "contracts exec conc: {}/{} -> safety={}, progress={} (discharged_by_safety={}, sha256={})\n",
                        receipt.language,
                        receipt.profile_id,
                        receipt.safety_status,
                        receipt.progress.outcome,
                        receipt.progress.discharged_by_safety,
                        receipt.receipt_sha256
                    );
                    let md = format!(
                        "# Concurrency Lowering\n\n- **Language/Profile:** `{}` / `{}`\n- **Safety:** `{}`\n- **Progress:** `{}` (`discharged_by_safety={}`)\n- **Receipt SHA-256:** `{}`\n",
                        receipt.language,
                        receipt.profile_id,
                        receipt.safety_status,
                        receipt.progress.outcome,
                        receipt.progress.discharged_by_safety,
                        receipt.receipt_sha256
                    );
                    render_output(fmt, cli.quiet, &receipt, &human, &md, out);
                    match receipt.safety_status {
                        ProofStatus::Proved | ProofStatus::Conditional => ExitCode::Pass,
                        ProofStatus::ToolError => ExitCode::ToolOrIntegrityError,
                        _ => ExitCode::GateFailed,
                    }
                }
                Err(contracts_exec::ExecError::Concurrency(msg)) => {
                    let _ = writeln!(err, "contracts exec conc: lowering check failed: {msg}");
                    ExitCode::GateFailed
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts exec conc: {e}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }

        ExecCommand::Pilot {
            name,
            profile,
            json,
            clang_bin,
            antt_bin,
            antt_core_bin,
            antt_root,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            let explicit_tools =
                antt_bin.is_some() && antt_core_bin.is_some() && antt_root.is_some();
            match maybe_delegate_container(cli, args, &root, true, explicit_tools, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec pilot: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }

            let cfg = match load_contracts_cfg(cli, &root) {
                Ok(c) => c,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec pilot: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let chosen_profile = match profile {
                Some(p) => p.clone(),
                None => match cfg
                    .exec
                    .as_ref()
                    .and_then(|e| e.pilots.get(name))
                    .and_then(|p| p.profiles.first())
                {
                    Some(p) => p.clone(),
                    None => {
                        let _ = writeln!(
                            err,
                            "contracts exec pilot: pilot `{name}` not found or has no declared profiles in contracts.toml"
                        );
                        return ExitCode::ToolOrIntegrityError;
                    }
                },
            };

            let tc = match resolve_toolchain(
                antt_bin.as_deref(),
                antt_core_bin.as_deref(),
                antt_root.as_deref(),
            ) {
                Ok(t) => t,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec pilot: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let runner = AnTTRunner::new(tc);
            let work_dir = match &cli.output {
                Some(p) => p.clone(),
                None => root.join("build").join("exec-pilot").join(format!("{name}-{chosen_profile}")),
            };
            let opts = PilotRunOptions {
                pilot_name: name.clone(),
                profile_id: chosen_profile,
                work_dir,
                clang_bin: clang_bin.clone(),
                extra_include_dirs: Vec::new(),
                extra_cxx_flags: Vec::new(),
                link_pie_executable: true,
            };
            match run_declarative_pilot(&root, &cfg, &runner, &opts) {
                Ok(receipt) => {
                    let human = format!(
                        "contracts exec pilot `{}` ({}) -> outcome={}, unconditional_proved={}, progress.discharged_by_safety={}, receipt_sha256={}\n",
                        receipt.pilot_name,
                        receipt.profile_id,
                        receipt.executable_outcome,
                        receipt.unconditional_proved,
                        receipt.progress.discharged_by_safety,
                        receipt.receipt_sha256
                    );
                    let md = format!(
                        "# Executable Pilot `{}` (`{}`)\n\n- **Outcome:** `{}` (`unconditional_proved={}`)\n- **Progress:** `{}` (`discharged_by_safety={}`)\n- **Receipt SHA-256:** `{}`\n",
                        receipt.pilot_name,
                        receipt.profile_id,
                        receipt.executable_outcome,
                        receipt.unconditional_proved,
                        receipt.progress.outcome,
                        receipt.progress.discharged_by_safety,
                        receipt.receipt_sha256
                    );
                    render_output(fmt, cli.quiet, &receipt, &human, &md, out);
                    match receipt.executable_outcome {
                        ProofStatus::Proved | ProofStatus::Conditional => ExitCode::Pass,
                        ProofStatus::ToolError => ExitCode::ToolOrIntegrityError,
                        _ => ExitCode::GateFailed,
                    }
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts exec pilot: {e}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }

        ExecCommand::Verify {
            receipt: receipt_path,
            pilot,
            expected_profile,
            json,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            match maybe_delegate_container(cli, args, &root, false, false, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec verify: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            let cfg = match load_contracts_cfg(cli, &root) {
                Ok(c) => c,
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec verify: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let text = match read_regular_to_string(receipt_path) {
                Ok(t) => t,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts exec verify: failed to read receipt `{}`: {e}",
                        receipt_path.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let receipt: PilotEvidenceReceipt = match serde_json::from_str(&text) {
                Ok(r) => r,
                Err(e) => {
                    let _ = writeln!(
                        err,
                        "contracts exec verify: receipt failed fail-closed deserialization: {e}"
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let mut report = verify_pilot_receipt(
                &receipt,
                &root,
                &cfg,
                expected_profile.as_deref(),
                None,
            );
            if let Some(ref expected_pilot) = pilot {
                if receipt.pilot_name != *expected_pilot {
                    report.valid = false;
                    if !report.invalidated_axes.contains(&InvalidationAxis::Receipt) {
                        report.invalidated_axes.push(InvalidationAxis::Receipt);
                    }
                    report.diagnostics.push(format!(
                        "pilot name mismatch: receipt=`{}`, expected=`{expected_pilot}`",
                        receipt.pilot_name
                    ));
                }
            }
            if let Err(msg) =
                write_output_artifact(cli.output.as_deref(), "invalidation-report.json", &report)
            {
                let _ = writeln!(err, "contracts exec verify: {msg}");
                return ExitCode::ToolOrIntegrityError;
            }
            let axes_list: Vec<&str> = report.invalidated_axes.iter().map(|a| a.as_str()).collect();
            let human = format!(
                "contracts exec verify `{}` ({}) -> valid={}, invalidated_axes={:?}\n",
                report.pilot_name, report.profile_id, report.valid, axes_list
            );
            let md = format!(
                "# 10-Axis Pilot Receipt Verification\n\n- **Pilot:** `{}` (`{}`)\n- **Valid:** `{}`\n- **Invalidated Axes:** `{:?}`\n",
                report.pilot_name, report.profile_id, report.valid, axes_list
            );
            render_output(fmt, cli.quiet, &report, &human, &md, out);
            if report.valid {
                ExitCode::Pass
            } else {
                ExitCode::GateFailed
            }
        }

        ExecCommand::Matrix {
            spec,
            incremental_spec,
            repo,
            profile: _,
            eval_only,
            json,
            antt_bin,
            antt_core_bin,
            antt_root,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            let explicit_tools =
                antt_bin.is_some() && antt_core_bin.is_some() && antt_root.is_some();
            match maybe_delegate_container(cli, args, &root, !*eval_only, explicit_tools, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec matrix: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }

            let clean_spec: ExecutableMatrixSpec = match spec {
                Some(p) => {
                    let text = match read_regular_to_string(p) {
                        Ok(t) => t,
                        Err(e) => {
                            let _ = writeln!(err, "contracts exec matrix: failed to read spec: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    };
                    match serde_json::from_str(&text) {
                        Ok(s) => s,
                        Err(e) => {
                            let _ = writeln!(err, "contracts exec matrix: invalid spec JSON: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                }
                None => {
                    let rk = match repo.as_str() {
                        "generic" => MatrixRepoKind::Generic,
                        "seastar" => MatrixRepoKind::Seastar,
                        "rust-driver" | "rust" => MatrixRepoKind::RustDriver,
                        other => {
                            let _ = writeln!(
                                err,
                                "contracts exec matrix: unknown --repo `{other}` (expected `generic`, `seastar` or `rust-driver`)"
                            );
                            return ExitCode::ToolOrIntegrityError;
                        }
                    };
                    build_canonical_matrix_fixture(rk, true)
                }
            };

            if clean_spec.scope != contracts_exec::matrix::MatrixScope::Preservation {
                let _ = writeln!(err, "contracts exec matrix: preservation evidence is required");
                return ExitCode::GateFailed;
            }
            let inc_spec: Option<ExecutableMatrixSpec> = match incremental_spec {
                Some(p) => {
                    let text = match read_regular_to_string(p) {
                        Ok(t) => t,
                        Err(e) => {
                            let _ = writeln!(
                                err,
                                "contracts exec matrix: failed to read incremental spec: {e}"
                            );
                            return ExitCode::ToolOrIntegrityError;
                        }
                    };
                    match serde_json::from_str(&text) {
                        Ok(s) => Some(s),
                        Err(e) => {
                            let _ = writeln!(
                                err,
                                "contracts exec matrix: invalid incremental spec JSON: {e}"
                            );
                            return ExitCode::ToolOrIntegrityError;
                        }
                    }
                }
                // The built-in control supplies both sample inputs. A user
                // matrix requires a separate incremental file.
                None if spec.is_none() => Some(build_canonical_matrix_fixture(clean_spec.repo_kind, true)),
                None => None,
            };

            if *eval_only {
                match evaluate_executable_matrix(&clean_spec, inc_spec.as_ref()) {
                    Ok(report) => {
                        if let Err(msg) = write_output_artifact(
                            cli.output.as_deref(),
                            "matrix-report.json",
                            &report,
                        ) {
                            let _ = writeln!(err, "contracts exec matrix: {msg}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                        let human = format!(
                            "contracts exec matrix `{}` -> verdict={:?}, observed={}/{}, clean_eq_incr={}\n",
                            report.matrix_id,
                            report.overall_verdict,
                            report.observed_profiles.len(),
                            report.declared_profiles.len(),
                            report.clean_equals_incremental
                        );
                        let md = format!(
                            "# Executable Coverage Matrix `{}`\n\n- **Verdict:** `{:?}`\n- **Profiles:** {}/{}\n- **Clean == Incremental:** `{}`\n",
                            report.matrix_id,
                            report.overall_verdict,
                            report.observed_profiles.len(),
                            report.declared_profiles.len(),
                            report.clean_equals_incremental
                        );
                        render_output(fmt, cli.quiet, &report, &human, &md, out);
                        match report.overall_verdict {
                            MatrixVerdict::CompleteProved | MatrixVerdict::CompleteConditional => {
                                ExitCode::Pass
                            }
                            MatrixVerdict::ToolError => ExitCode::ToolOrIntegrityError,
                            _ => ExitCode::GateFailed,
                        }
                    }
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec matrix: {e}");
                        ExitCode::ToolOrIntegrityError
                    }
                }
            } else {
                let tc = match resolve_toolchain(
                    antt_bin.as_deref(),
                    antt_core_bin.as_deref(),
                    antt_root.as_deref(),
                ) {
                    Ok(t) => t,
                    Err(msg) => {
                        let _ = writeln!(err, "contracts exec matrix: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                };
                let runner = AnTTRunner::new(tc);
                match verify_matrix_dual_kernel(&runner, &clean_spec, inc_spec.as_ref()) {
                    Ok(ev) => {
                        if let Err(msg) = write_output_artifact(
                            cli.output.as_deref(),
                            "matrix-evidence.json",
                            &ev,
                        ) {
                            let _ = writeln!(err, "contracts exec matrix: {msg}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                        let human = format!(
                            "contracts exec matrix `{}` -> verdict={:?}, dual-kernel={:?}, sha256={}\n",
                            ev.report.matrix_id,
                            ev.report.overall_verdict,
                            ev.antt_receipt.verdict,
                            ev.evidence_sha256
                        );
                        let md = format!(
                            "# Executable Coverage Matrix `{}`\n\n- **Verdict:** `{:?}`\n- **Dual-Kernel:** `{:?}`\n- **Evidence SHA-256:** `{}`\n",
                            ev.report.matrix_id,
                            ev.report.overall_verdict,
                            ev.antt_receipt.verdict,
                            ev.evidence_sha256
                        );
                        render_output(fmt, cli.quiet, &ev, &human, &md, out);
                        match ev.report.overall_verdict {
                            MatrixVerdict::CompleteProved | MatrixVerdict::CompleteConditional => {
                                ExitCode::Pass
                            }
                            MatrixVerdict::ToolError => ExitCode::ToolOrIntegrityError,
                            _ => ExitCode::GateFailed,
                        }
                    }
                    Err(contracts_exec::ExecError::Matrix(msg)) => {
                        let _ = writeln!(err, "contracts exec matrix: gate failed: {msg}");
                        ExitCode::GateFailed
                    }
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec matrix: {e}");
                        ExitCode::ToolOrIntegrityError
                    }
                }
            }
        }
    }
}
