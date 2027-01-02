//! `contracts exec` — native Rust M2 executable assurance CLI subcommands (#297):
//!   - `contracts exec ir`
//!   - `contracts exec x86`
//!   - `contracts exec conc`
//!   - `contracts exec pilot`
//!   - `contracts exec verify`
//!   - `contracts exec matrix`

mod images;
mod lowering;
mod mir;
mod object;
mod paths;

use contracts_antt::AnTTRunner;
use contracts_exec::concurrency_lowering::run_concurrency_lowering_pipeline;
use contracts_exec::coro_lowering::compile_and_validate_coroutine_source;
use contracts_exec::ebpf::{verify_ebpf_elf_object, EbpfVerifyOptions};
use contracts_exec::llvm_ir::{
    discover_compiler, extract_llvm_ir, extract_validation_fixture, probe_compiler_identity,
    verify_llvm_correspondence_dual_kernel, BuildProfile, SourceFunctionSpec,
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
    extract_x86_64_validation_fixture, parse_elf64_object, verify_asm_abi,
    verify_x86_64_dual_kernel, AsmAbiKind,
};
use contracts_schema::{
    atomic_write_json, discover_config, load_config, read_regular_to_string,
    reject_symlink_ancestors, to_pretty_canonical_json_string, ExitCode, ProjectLanguage,
    ProofStatus,
};
use std::io::Write;
use std::path::{Path, PathBuf};
use tempfile::TempDir;

use crate::cli::{AsmAbiMode, Cli, ExecArgs, ExecCommand, InitLang, OutputFormat};
use crate::container::{build_container_argv_with_overlay, plan_container_execution, ContainerPlan};
use crate::resolve_root;
use crate::verify_cmd::{
    build_host_probe_env, execute_container_plan, map_path_to_container, resolve_toolchain,
};

fn to_asm_abi_kind(mode: AsmAbiMode) -> AsmAbiKind {
    match mode {
        AsmAbiMode::ContextSwitch => AsmAbiKind::ContextSwitch,
        AsmAbiMode::Barrier => AsmAbiKind::MemoryBarrier,
        AsmAbiMode::Atomic => AsmAbiKind::AtomicOp,
        AsmAbiMode::Bitop => AsmAbiKind::BitOp,
    }
}

fn asm_abi_arg_str(mode: AsmAbiMode) -> &'static str {
    match mode {
        AsmAbiMode::ContextSwitch => "context-switch",
        AsmAbiMode::Barrier => "barrier",
        AsmAbiMode::Atomic => "atomic",
        AsmAbiMode::Bitop => "bitop",
    }
}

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
        | ExecCommand::Matrix { json, .. }
        | ExecCommand::Rust { json, .. }
        | ExecCommand::Ebpf { json, .. } => *json,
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
            asm_abi,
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
            if let Some(mode) = asm_abi {
                sub.push("--asm-abi".to_string());
                sub.push(asm_abi_arg_str(*mode).to_string());
            }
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
            source,
            function,
            include_dirs,
            extra_flags,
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
            if let Some(ref s) = source {
                let mapped = map_path_to_container(s, repo_root, "--source")?;
                sub.push("--source".to_string());
                sub.push(mapped);
            }
            if let Some(ref f) = function {
                sub.push("--function".to_string());
                sub.push(f.clone());
            }
            for inc in include_dirs {
                let mapped = map_path_to_container(inc, repo_root, "--include-dir")?;
                sub.push("--include-dir".to_string());
                sub.push(mapped);
            }
            for fl in extra_flags {
                sub.push("--flag".to_string());
                sub.push(fl.clone());
            }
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
        ExecCommand::Rust {
            manifest_path,
            package,
            profiles,
            features,
            no_default_features,
            driver_bin,
            check_mir,
            expected_mir,
            eval_only,
            ..
        } => {
            sub.push("rust".to_string());
            let mapped = map_path_to_container(manifest_path, repo_root, "--manifest-path")?;
            sub.push("--manifest-path".to_string());
            sub.push(mapped);
            sub.push("--package".to_string());
            sub.push(package.clone());
            if !profiles.is_empty() {
                sub.push("--profiles".to_string());
                sub.push(profiles.join(","));
            }
            if !features.is_empty() {
                sub.push("--features".to_string());
                sub.push(features.join(","));
            }
            if *no_default_features {
                sub.push("--no-default-features".to_string());
            }
            if *check_mir {
                sub.push("--check-mir".to_string());
            }
            if let Some(expected) = expected_mir {
                sub.push("--expected-mir".to_string());
                sub.push(map_path_to_container(expected, repo_root, "--expected-mir")?);
            }
            if let Some(ref db) = driver_bin {
                let mapped_db = map_path_to_container(db, repo_root, "--driver-bin")?;
                sub.push("--driver-bin".to_string());
                sub.push(mapped_db);
            }
            if *eval_only {
                sub.push("--eval-only".to_string());
            }
        }
        ExecCommand::Ebpf {
            object,
            program,
            allowed_helpers,
            output,
            ..
        } => {
            sub.push("ebpf".to_string());
            let mapped = map_path_to_container(object, repo_root, "--object")?;
            sub.push("--object".to_string());
            sub.push(mapped);
            if let Some(ref prog) = program {
                sub.push("--program".to_string());
                sub.push(prog.clone());
            }
            for hid in allowed_helpers {
                sub.push("--allowed-helper".to_string());
                sub.push(hid.to_string());
            }
            if let Some(ref out_path) = output {
                let mapped_out = map_path_to_container(out_path, repo_root, "--output")?;
                sub.push("--output".to_string());
                sub.push(mapped_out);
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
            match build_container_argv_with_overlay(
                runtime,
                &image,
                &probe_env.repo_root,
                probe_env.config_path.as_deref(),
                probe_env.contracts_dir.as_deref(),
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
            asm_abi,
            json,
            compiler_bin,
            antt_bin,
            antt_core_bin,
            antt_root,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            if let Some(mode) = asm_abi {
                match maybe_delegate_container(cli, args, &root, false, false, out, err) {
                    Ok(Some(code)) => return code,
                    Ok(None) => {}
                    Err(msg) => {
                        let _ = writeln!(err, "contracts exec x86: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                }
                let Some(obj_path) = object.as_deref() else {
                    let _ = writeln!(
                        err,
                        "contracts exec x86: `--asm-abi {}` requires `--object <path.o>`",
                        asm_abi_arg_str(*mode)
                    );
                    return ExitCode::ToolOrIntegrityError;
                };
                let elf_obj = match parse_elf64_object(obj_path) {
                    Ok(o) => o,
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec x86: {e}");
                        return ExitCode::GateFailed;
                    }
                };
                let abi_kind = to_asm_abi_kind(*mode);
                return match verify_asm_abi(&elf_obj, function, abi_kind) {
                    Ok(witness) => {
                        if let Err(msg) = write_output_artifact(
                            cli.output.as_deref(),
                            "asm-abi-witness.json",
                            &witness,
                        ) {
                            let _ = writeln!(err, "contracts exec x86: {msg}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                        let human = format!(
                            "contracts exec x86 --asm-abi {}: {} -> proved (insns={}, gprs={}, aligned={}, red_zone={}, witness_sha256={})\n",
                            abi_kind.as_str(),
                            witness.symbol_name,
                            witness.instruction_count,
                            witness.preserved_callee_saved_gprs.join(","),
                            witness.stack_alignment_preserved,
                            witness.red_zone_preserved,
                            witness.witness_sha256
                        );
                        let md = format!(
                            "# x86-64 Asm ABI Verification\n\n- **Symbol:** `{}`\n- **Kind:** `{}`\n- **Instructions:** {}\n- **Preserved GPRs:** `{}`\n- **Preserved Control Words:** `{}`\n- **Stack Alignment Preserved:** `{}`\n- **Red-Zone Preserved:** `{}`\n- **Symbol `.text` SHA-256:** `{}`\n- **Witness SHA-256:** `{}`\n",
                            witness.symbol_name,
                            abi_kind.as_str(),
                            witness.instruction_count,
                            witness.preserved_callee_saved_gprs.join(", "),
                            witness.preserved_control_words.join(", "),
                            witness.stack_alignment_preserved,
                            witness.red_zone_preserved,
                            witness.symbol_text_sha256,
                            witness.witness_sha256
                        );
                        render_output(fmt, cli.quiet, &witness, &human, &md, out);
                        ExitCode::Pass
                    }
                    Err(
                        contracts_exec::ExecError::X86Violation(msg)
                        | contracts_exec::ExecError::X86Unsupported(msg)
                        | contracts_exec::ExecError::Elf(msg)
                        | contracts_exec::ExecError::ReceiptIntegrity(msg),
                    ) => {
                        let _ = writeln!(err, "contracts exec x86 --asm-abi: failed: {msg}");
                        ExitCode::GateFailed
                    }
                    Err(contracts_exec::ExecError::Decode { offset, message, .. }) => {
                        let _ = writeln!(
                            err,
                            "contracts exec x86 --asm-abi: decode failed at 0x{offset:x}: {message}"
                        );
                        ExitCode::GateFailed
                    }
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec x86 --asm-abi: {e}");
                        ExitCode::ToolOrIntegrityError
                    }
                };
            }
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
            source,
            function,
            include_dirs,
            extra_flags,
            json,
            compiler_bin,
            antt_bin,
            antt_core_bin,
            antt_root,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            if let Some(src_path) = source.as_deref() {
                match maybe_delegate_container(cli, args, &root, false, false, out, err) {
                    Ok(Some(code)) => return code,
                    Ok(None) => {}
                    Err(msg) => {
                        let _ = writeln!(err, "contracts exec conc: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                }
                let compiler_path = match compiler_bin {
                    Some(p) => p.clone(),
                    None => match discover_compiler("clang++") {
                        Ok(p) => p,
                        Err(e) => {
                            let _ = writeln!(err, "contracts exec conc: {e}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                    },
                };
                let compiler = match probe_compiler_identity(&compiler_path) {
                    Ok(c) => c,
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec conc: {e}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                };
                let opt_flag = match profile.as_str() {
                    "o3" | "O3" | "-O3" => "-O3",
                    _ => "-O2",
                };
                let inc_refs: Vec<&Path> = include_dirs.iter().map(PathBuf::as_path).collect();
                return match compile_and_validate_coroutine_source(
                    &compiler,
                    src_path,
                    opt_flag,
                    extra_flags,
                    &inc_refs,
                    function.as_deref(),
                ) {
                    Ok((report, _, _, _)) => {
                        if let Err(msg) = write_output_artifact(
                            cli.output.as_deref(),
                            "coro-lowering-witness.json",
                            &report,
                        ) {
                            let _ = writeln!(err, "contracts exec conc: {msg}");
                            return ExitCode::ToolOrIntegrityError;
                        }
                        let witness_lines: Vec<String> = report
                            .witnesses
                            .iter()
                            .map(|w| {
                                format!(
                                    "  - {} (suspends={}, slots={}, halo={}, elf_syms={}, witness_sha256={})",
                                    w.coro_name,
                                    w.non_final_suspension_count,
                                    w.spilled_slots.len(),
                                    w.halo_elisions.len(),
                                    w.elf_bindings.len(),
                                    &w.witness_sha256[..16],
                                )
                            })
                            .collect();
                        let human = format!(
                            "contracts exec conc --source {} ({}): {} coroutine(s) verified (all_passed={}, report_sha256={})\n{}\n",
                            report.source_path,
                            report.opt_profile,
                            report.witnesses.len(),
                            report.all_passed,
                            report.report_sha256,
                            witness_lines.join("\n"),
                        );
                        let md = format!(
                            "# LLVM Coroutine Lowering & HALO Preservation\n\n- **Source:** `{}`\n- **Profile:** `{}`\n- **Coroutines Verified:** {}\n- **All Passed:** `{}`\n- **Pre-Split IR SHA-256:** `{}`\n- **Post-Split IR SHA-256:** `{}`\n- **ELF64 Object SHA-256:** `{}`\n- **Report SHA-256:** `{}`\n\n{}\n",
                            report.source_path,
                            report.opt_profile,
                            report.witnesses.len(),
                            report.all_passed,
                            report.pre_split_ir_sha256,
                            report.post_split_ir_sha256,
                            report.object_sha256,
                            report.report_sha256,
                            witness_lines.join("\n"),
                        );
                        render_output(fmt, cli.quiet, &report, &human, &md, out);
                        if report.all_passed {
                            ExitCode::Pass
                        } else {
                            ExitCode::GateFailed
                        }
                    }
                    Err(
                        contracts_exec::ExecError::Concurrency(msg)
                        | contracts_exec::ExecError::X86Violation(msg)
                        | contracts_exec::ExecError::X86Unsupported(msg)
                        | contracts_exec::ExecError::Elf(msg)
                        | contracts_exec::ExecError::ReceiptIntegrity(msg),
                    ) => {
                        let _ = writeln!(err, "contracts exec conc: coroutine lowering check failed: {msg}");
                        ExitCode::GateFailed
                    }
                    Err(contracts_exec::ExecError::Decode { offset, message, .. }) => {
                        let _ = writeln!(
                            err,
                            "contracts exec conc: x86-64 decode failed at 0x{offset:x}: {message}"
                        );
                        ExitCode::GateFailed
                    }
                    Err(e) => {
                        let _ = writeln!(err, "contracts exec conc: {e}");
                        ExitCode::ToolOrIntegrityError
                    }
                };
            }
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
                        "cpp" => MatrixRepoKind::Cpp,
                        "rust" => MatrixRepoKind::Rust,
                        other => {
                            let _ = writeln!(
                                err,
                                "contracts exec matrix: unknown --repo `{other}` (expected `generic`, `cpp`, or `rust`)"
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
        ExecCommand::Rust {
            manifest_path,
            package,
            profiles,
            features,
            no_default_features,
            driver_bin,
            check_mir,
            expected_mir,
            eval_only,
            antt_bin,
            antt_core_bin,
            antt_root,
            json,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            match maybe_delegate_container(cli, args, &root, !*eval_only, true, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec rust: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            let antt_tc = if *eval_only {
                None
            } else {
                match resolve_toolchain(
                    antt_bin.as_deref(),
                    antt_core_bin.as_deref(),
                    antt_root.as_deref(),
                ) {
                    Ok(tc) => Some(tc),
                    Err(msg) => {
                        let _ = writeln!(err, "contracts exec rust: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                }
            };
            let config = match crate::try_load_optional_config(cli, &root) {
                Ok(config) => config.filter(|cfg| {
                    cfg.project.language == contracts_schema::ProjectLanguage::Rust
                }),
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec rust: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            if *check_mir {
                let request = mir::Request {
                    config: config.as_ref(),
                    root: &root,
                    manifest_path,
                    package,
                    profiles,
                    features,
                    no_default_features: *no_default_features,
                    driver_bin: driver_bin.as_deref(),
                    expected: expected_mir.as_deref(),
                };
                let result = request.run(antt_tc).and_then(|receipt| {
                    write_output_artifact(cli.output.as_deref(), "rust-mir-receipt.json", &receipt)?;
                    let summary = receipt.summary();
                    render_output(fmt, cli.quiet, &receipt, &summary, &summary, out);
                    Ok(if receipt.complete {
                        ExitCode::Pass
                    } else {
                        ExitCode::GateFailed
                    })
                });
                return result.unwrap_or_else(|e| {
                    let _ = writeln!(err, "contracts exec rust --check-mir: {e}");
                    ExitCode::ToolOrIntegrityError
                });
            }
            match run_rust_m2_pipeline(
                config.as_ref(),
                &root,
                manifest_path,
                package,
                profiles,
                features,
                *no_default_features,
                driver_bin.as_deref(),
                antt_tc.as_ref(),
            ) {
                Ok(receipt) => {
                    if let Err(msg) = validate_rust_m2_receipt(&receipt) {
                        let _ = writeln!(err, "contracts exec rust: receipt validation failed: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                    if let Err(msg) = write_output_artifact(
                        cli.output.as_deref(),
                        "rust-m2-executable-receipt.json",
                        &receipt,
                    ) {
                        let _ = writeln!(err, "contracts exec rust: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                    let human = format!(
                        "contracts exec rust `{}` -> profiles={}, rlibs={}, llvm_ir_files={}, x86_decoded={}, lsda_tables={}, candidate_ceiling={}, unproved_341={}, antt={}, sha256={}\n",
                        receipt.package,
                        receipt.profiles.len(),
                        receipt.total_rlib_members,
                        receipt.total_llvm_ir_files,
                        receipt.total_x86_decoded_functions,
                        receipt.total_lsda_tables,
                        receipt.total_candidate_ceiling,
                        receipt.total_unproved_341,
                        receipt.antt_receipt.is_some(),
                        receipt.receipt_sha256
                    );
                    let md = format!(
                        "# Rust M2 Artifact Accounting `{}`\n\n- **Profiles:** `{}`\n- **LLVM IR files:** `{}`\n- **x86-64 decoded functions:** `{}`\n- **LSDA unwind tables observed:** `{}`\n- **Candidate ceiling (artifact counts only):** `{}`\n- **Open `#341` (`executable=unproved`):** `{}`\n- **Dual-kernel AnTT certificate:** `{}`\n- **Receipt SHA-256:** `{}`\n",
                        receipt.package,
                        receipt.profiles.len(),
                        receipt.total_llvm_ir_files,
                        receipt.total_x86_decoded_functions,
                        receipt.total_lsda_tables,
                        receipt.total_candidate_ceiling,
                        receipt.total_unproved_341,
                        receipt.antt_receipt.is_some(),
                        receipt.receipt_sha256
                    );
                    render_output(fmt, cli.quiet, &receipt, &human, &md, out);
                    ExitCode::Pass
                }
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec rust: {msg}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }
        ExecCommand::Ebpf {
            object,
            program,
            allowed_helpers,
            output,
            json,
        } => {
            let fmt = if *json { OutputFormat::Json } else { cli.format };
            match maybe_delegate_container(cli, args, &root, false, true, out, err) {
                Ok(Some(code)) => return code,
                Ok(None) => {}
                Err(msg) => {
                    let _ = writeln!(err, "contracts exec ebpf: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            let obj_path = if object.is_absolute() || object.exists() {
                object.clone()
            } else {
                let joined = root.join(object);
                if joined.exists() {
                    joined
                } else {
                    object.clone()
                }
            };
            let opts = EbpfVerifyOptions {
                program_section: program.clone(),
                allowed_helpers: allowed_helpers.iter().copied().collect(),
                ..EbpfVerifyOptions::default()
            };
            match verify_ebpf_elf_object(&obj_path, &opts) {
                Ok(witness) => {
                    let effective_out = output.as_deref().or(cli.output.as_deref());
                    if let Err(msg) = write_output_artifact(
                        effective_out,
                        "ebpf-verification-witness.json",
                        &witness,
                    ) {
                        let _ = writeln!(err, "contracts exec ebpf: {msg}");
                        return ExitCode::ToolOrIntegrityError;
                    }
                    let human = format!(
                        "contracts exec ebpf `{}` (section=`{}`): {} (insns={}, packet_accesses={}, max_pkt_off={}, bounded_loops={}, helpers={:?}, violations={}, bytecode_sha256={}, fingerprint={})\n",
                        witness.object_path,
                        witness.program_section,
                        if witness.passed { "PASSED" } else { "FAILED" },
                        witness.instruction_count,
                        witness.packet_access_count,
                        witness.max_verified_packet_offset,
                        witness.bounded_loop_count,
                        witness.invoked_helpers,
                        witness.violations.len(),
                        &witness.bytecode_sha256[..16],
                        &witness.witness_fingerprint[..16]
                    );
                    let md = format!(
                        "# eBPF Verification Witness (`{}`)\n\n- **Status:** `{}`\n- **Section:** `{}`\n- **Instructions:** `{}`\n- **Packet Accesses:** `{}` (max verified offset `{}`)\n- **Bounded Loops:** `{}`\n- **Invoked Helpers:** `{:?}`\n- **Violations:** `{}`\n- **Bytecode SHA-256:** `{}`\n- **Witness Fingerprint:** `{}`\n",
                        witness.object_path,
                        if witness.passed { "PASSED" } else { "FAILED" },
                        witness.program_section,
                        witness.instruction_count,
                        witness.packet_access_count,
                        witness.max_verified_packet_offset,
                        witness.bounded_loop_count,
                        witness.invoked_helpers,
                        witness.violations.len(),
                        witness.bytecode_sha256,
                        witness.witness_fingerprint
                    );
                    render_output(fmt, cli.quiet, &witness, &human, &md, out);
                    if witness.passed {
                        ExitCode::Pass
                    } else {
                        ExitCode::GateFailed
                    }
                }
                Err(e) => {
                    let _ = writeln!(err, "contracts exec ebpf: {e}");
                    ExitCode::ToolOrIntegrityError
                }
            }
        }
    }
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct RustM2ProfileEvidence {
    profile: String,
    cargo_profile: String,
    cfgs: Vec<String>,
    rustflags: Vec<String>,
    features: Vec<String>,
    target_triple: String,
    compiler_sha256: String,
    extraction_sha256: String,
    package: String,
    no_default_features: bool,
    source_to_optimized: Vec<lowering::Claim>,
    mir_to_llvm: std::collections::BTreeMap<String, paths::Row>,
    llvm_instances: Vec<paths::Instance>,
    llvm_to_machine: Vec<object::Record>,
    codegen_instances_sha256: Option<String>,
    total_mir_functions: usize,
    eligible_acyclic_leaves: usize,
    #[serde(default)]
    eligible_acyclic_unwind_leaves: usize,
    #[serde(default)]
    eligible_bounded_loops: usize,
    #[serde(default)]
    eligible_coroutine_frames: usize,
    llvm_ir_files: usize,
    llvm_partitions: std::collections::BTreeMap<String, String>,
    llvm_defined_functions: usize,
    rlib_path: Option<String>,
    rlib_sha256: Option<String>,
    rlib_object_members: usize,
    elf64_envelopes_verified: usize,
    elf_sections_inspected: usize,
    x86_decoded_functions: usize,
    machine_checksum_sha256: String,
    lsda_tables_observed: usize,
    events_captured: bool,
    candidate_ceiling: usize,
    executable_unproved_341: usize,
    linked_images: images::Images,
}

impl RustM2ProfileEvidence {
    fn total_eligible(&self) -> usize {
        self.eligible_acyclic_leaves
            .saturating_add(self.eligible_acyclic_unwind_leaves)
            .saturating_add(self.eligible_bounded_loops)
            .saturating_add(self.eligible_coroutine_frames)
    }
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct RustM2ExecutableReceipt {
    schema_version: u32,
    kind: String,
    package: String,
    features: Vec<String>,
    no_default_features: bool,
    progress_discharged_by_safety: bool,
    abi_fingerprint: String,
    boundary_assessment_sha256: String,
    codegen_antt_library_count: usize,
    profiles: Vec<RustM2ProfileEvidence>,
    total_rlib_members: usize,
    total_llvm_ir_files: usize,
    total_x86_decoded_functions: usize,
    total_lsda_tables: usize,
    total_candidate_ceiling: usize,
    total_unproved_341: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    antt_receipt: Option<contracts_antt::AnTTReceipt>,
    receipt_sha256: String,
}

pub(crate) fn validate_rust_accounting(value: &serde_json::Value) -> Result<(), String> {
    let receipt: RustM2ExecutableReceipt =
        serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
    validate_rust_m2_receipt(&receipt)
}

/// The checkout determines the packages and profiles to rebuild. A valid
/// certificate with no semantic claims must still match the live extraction.
pub(crate) fn check_rust_matrix(
    root: &Path,
    cfg: &contracts_schema::ContractsConfig,
    matrix: Option<&serde_json::Value>,
) -> Result<Vec<String>, String> {
    let inputs = match matrix {
        None => &[][..],
        Some(m) if m["kind"] == "rust-m2-artifact-accounting-receipt" => std::slice::from_ref(m),
        Some(m) if m["kind"] == "rust-m2-matrix-bundle" => m["receipts"]
            .as_array()
            .filter(|r| !r.is_empty())
            .ok_or("missing Rust artifact receipts")?
            .as_slice(),
        Some(_) => return Err("expected Rust artifact accounting from exec rust".into()),
    };
    let mut receipts = std::collections::BTreeMap::new();
    for value in inputs {
        let package = value["package"]
            .as_str()
            .ok_or("missing Rust artifact package")?;
        if receipts.insert(package, value).is_some() {
            return Err(format!("duplicate Rust artifact package {package}"));
        }
    }
    if !cfg
        .rust_artifacts
        .keys()
        .map(String::as_str)
        .eq(receipts.keys().copied())
    {
        return Err(format!(
            "expected --matrix packages {:?} from rust_artifacts, received {:?}",
            cfg.rust_artifacts.keys(),
            receipts.keys()
        ));
    }
    let profiles = cfg.profiles.keys().cloned().collect::<Vec<_>>();
    let mut failures = Vec::new();
    for (package, policy) in &cfg.rust_artifacts {
        let mut receipt: RustM2ExecutableReceipt =
            serde::Deserialize::deserialize(receipts[package.as_str()])
                .map_err(|e| format!("invalid Rust artifact {package}: {e}"))?;
        validate_rust_m2_receipt(&receipt).map_err(|e| format!("Rust artifact {package}: {e}"))?;
        receipt.profiles.sort_by(|a, b| a.profile.cmp(&b.profile));
        if !receipt.profiles.iter().map(|p| &p.profile).eq(&profiles)
            || !receipt.features.is_empty()
            || receipt.no_default_features
            || receipt.antt_receipt.is_none()
        {
            return Err(format!(
                "Rust artifact {package} requires certified default builds for profiles {profiles:?}"
            ));
        }
        for p in &receipt.profiles {
            if p.total_mir_functions == 0
                || p.llvm_ir_files == 0
                || p.rlib_object_members == 0
                || !p
                    .rlib_sha256
                    .as_deref()
                    .is_some_and(contracts_schema::is_valid_sha256_hex)
            {
                return Err(format!(
                    "missing compiled Rust artifacts for {package} {}",
                    p.profile
                ));
            }
            if p.linked_images.len() != policy.linked_bins.len()
                || !policy.linked_bins.iter().all(|name| p.linked_images.contains_key(name))
            {
                return Err(format!("wrong linked entry set for {package} in {}", p.profile));
            }
            if let Some(min) = policy.min_object_proofs.get(&p.profile) {
                let proved = p
                    .source_to_optimized
                    .iter()
                    .filter(|c| c.has_machine_proof())
                    .count();
                if proved < *min {
                    failures.push(format!(
                        "{package} {} has {proved} object proofs, requires {min}",
                        p.profile
                    ));
                }
            }
        }
        replay_rust_artifact(root, cfg, &profiles, receipt)?;
    }
    Ok(failures)
}

fn replay_rust_artifact(
    root: &Path,
    cfg: &contracts_schema::ContractsConfig,
    profiles: &[String],
    receipt: RustM2ExecutableReceipt,
) -> Result<(), String> {
    let tc = resolve_toolchain(None, None, None)?;
    let fresh = run_rust_m2_pipeline(
        Some(cfg),
        root,
        Path::new("Cargo.toml"),
        &receipt.package,
        profiles,
        &[],
        false,
        None,
        Some(&tc),
    )?;
    validate_rust_m2_receipt(&fresh)?;
    if receipt.abi_fingerprint != fresh.abi_fingerprint
        || receipt.boundary_assessment_sha256 != fresh.boundary_assessment_sha256
        || receipt.codegen_antt_library_count != fresh.codegen_antt_library_count
        || receipt.profiles.len() != fresh.profiles.len()
    {
        return Err("Rust artifact ABI or profile set changed".into());
    }
    for (submitted, live) in receipt.profiles.into_iter().zip(fresh.profiles) {
        for (name, image) in &submitted.linked_images {
            let rebuilt = live.linked_images.get(name).ok_or("missing linked binary")?;
            if image.load != rebuilt.load {
                return Err(format!("changed runtime provider for {name} in {}", live.profile));
            }
            if image.executable_sha256 != rebuilt.executable_sha256 {
                return Err(format!("changed linked image for {name} in {}", live.profile));
            }
        }
        if contracts_schema::canonical_json_sha256(&submitted).map_err(|e| e.to_string())?
            != contracts_schema::canonical_json_sha256(&live).map_err(|e| e.to_string())?
        {
            return Err(format!(
                "stale Rust lowering for {} in {}",
                receipt.package, live.profile
            ));
        }
    }
    if receipt.antt_receipt != fresh.antt_receipt {
        return Err(format!(
            "AnTT evidence for {} differs from fresh artifact replay",
            receipt.package
        ));
    }
    Ok(())
}

fn validate_rust_m2_receipt(receipt: &RustM2ExecutableReceipt) -> Result<(), String> {
    use contracts_schema::canonical_json_sha256;

    if receipt.kind != "rust-m2-artifact-accounting-receipt" || receipt.schema_version != 1 {
        return Err("invalid Rust artifact accounting schema".into());
    }
    if receipt.progress_discharged_by_safety {
        return Err("progress_discharged_by_safety must strictly be false".to_string());
    }
    if receipt.profiles.is_empty() {
        return Err("M2 receipt must contain at least one verified profile".to_string());
    }
    let mut sum_rlib = 0usize;
    let mut sum_llvm = 0usize;
    let mut sum_x86 = 0usize;
    let mut sum_lsda = 0usize;
    let mut seen = std::collections::BTreeSet::new();
    let mut sum_candidates = 0usize;
    let mut sum_unproved = 0usize;
    for p in &receipt.profiles {
        if p.profile.is_empty() || !seen.insert(&p.profile) {
            return Err("invalid or duplicate Rust artifact profile".into());
        }
        if p.package != receipt.package
            || p.no_default_features != receipt.no_default_features
            || !receipt.features.iter().all(|f| p.features.contains(f))
            || !contracts_schema::is_valid_sha256_hex(&p.compiler_sha256)
            || !contracts_schema::is_valid_sha256_hex(&p.extraction_sha256)
            || p.llvm_partitions.is_empty()
            || p.llvm_partitions.len() != p.llvm_ir_files
            || p.llvm_partitions.values().any(|d| !contracts_schema::is_valid_sha256_hex(d))
            || p.target_triple != "x86_64-unknown-linux-gnu"
            || receipt.antt_receipt.is_some() && p.mir_to_llvm.len() != p.total_mir_functions
            || receipt.antt_receipt.is_none()
                && (!p.mir_to_llvm.is_empty()
                    || !p.llvm_instances.is_empty()
                    || !p.llvm_to_machine.is_empty()
                    || !p.linked_images.is_empty()
                    || p.codegen_instances_sha256.is_some())
            || p.source_to_optimized.len() > p.total_mir_functions
            || (!p.source_to_optimized.is_empty() && receipt.antt_receipt.is_none())
        {
            return Err("invalid Rust compiler or lowering evidence".into());
        }
        let eligible_total = p.total_eligible();
        if eligible_total > p.total_mir_functions
            || p.candidate_ceiling
                != eligible_total.min(p.x86_decoded_functions.max(p.llvm_defined_functions))
        {
            return Err(format!(
                "invalid artifact candidate count for {}",
                p.profile
            ));
        }
        if p.eligible_acyclic_unwind_leaves > 0 && p.lsda_tables_observed == 0 {
            return Err(format!(
                "profile `{}` claimed {} LSDA unwind leaves with 0 observed LSDA tables",
                p.profile, p.eligible_acyclic_unwind_leaves
            ));
        }
        if p.eligible_coroutine_frames > 0 && !p.events_captured {
            return Err(format!(
                "profile `{}` claimed {} coroutine frames without captured coroutine events",
                p.profile, p.eligible_coroutine_frames
            ));
        }
        if p.executable_unproved_341 != p.total_mir_functions {
            return Err(format!(
                "aggregate counts cannot establish executable preservation in {}",
                p.profile
            ));
        }
        if p.x86_decoded_functions > 0 && p.machine_checksum_sha256.is_empty() {
            return Err(format!(
                "profile `{}` decoded {} x86-64 functions without machine_checksum_sha256",
                p.profile, p.x86_decoded_functions
            ));
        }
        sum_rlib = sum_rlib
            .checked_add(p.rlib_object_members)
            .ok_or("archive member count overflow")?;
        sum_llvm = sum_llvm
            .checked_add(p.llvm_ir_files)
            .ok_or("LLVM file count overflow")?;
        sum_x86 = sum_x86
            .checked_add(p.x86_decoded_functions)
            .ok_or("decoded function count overflow")?;
        sum_lsda = sum_lsda
            .checked_add(p.lsda_tables_observed)
            .ok_or("LSDA count overflow")?;
        sum_candidates = sum_candidates
            .checked_add(p.candidate_ceiling)
            .ok_or("candidate count overflow")?;
        sum_unproved = sum_unproved
            .checked_add(p.executable_unproved_341)
            .ok_or("MIR count overflow")?;
    }
    if sum_rlib != receipt.total_rlib_members
        || sum_llvm != receipt.total_llvm_ir_files
        || sum_x86 != receipt.total_x86_decoded_functions
        || sum_lsda != receipt.total_lsda_tables
        || sum_candidates != receipt.total_candidate_ceiling
        || sum_unproved != receipt.total_unproved_341
    {
        return Err("M2 receipt aggregate totals disagree with per-profile evidence".to_string());
    }
    if let Some(ref ar) = receipt.antt_receipt {
        ar.verify_integrity().map_err(|e| format!("AnTT receipt integrity failed: {e}"))?;
        let (source, theorems) = rust_accounting_project(&receipt.profiles)?;
        let digest = contracts_schema::sha256_bytes(source.as_bytes());
        if ar.project_name != "rust_m2_cert"
            || !ar.dual_kernel.terminal_passed
            || ar.dual_kernel.shown_theorems != theorems
            || ar.input_digests.get("src/Lib.antt") != Some(&digest)
        {
            return Err("AnTT certificate does not match the Rust artifact counts".into());
        }
        if ar.verdict != contracts_antt::DualKernelVerdict::Passed {
            return Err("M2 AnTT dual-kernel certificate did not pass".to_string());
        }
        if ar.allow_axioms_used || ar.allow_holes_used {
            return Err("M2 AnTT certificate must have zero axioms and zero holes".to_string());
        }
    }
    let mut check = receipt.clone();
    check.receipt_sha256 = String::new();
    let expected = canonical_json_sha256(&check).map_err(|e| e.to_string())?;
    if expected != receipt.receipt_sha256 {
        return Err(format!(
            "M2 receipt SHA-256 tamper detected (expected {expected}, got {})",
            receipt.receipt_sha256
        ));
    }
    Ok(())
}

const RUST_ACCOUNTING_THEOREM: &str = "rust_m2_cert.rust_m2_executable_accounting_ok";

fn rust_accounting_project(
    profiles: &[RustM2ProfileEvidence],
) -> Result<(String, Vec<String>), String> {
    let mut conjuncts = Vec::new();
    let profile_count = profiles.len();
    conjuncts.push(format!("(leb 1 {profile_count})"));
    for p in profiles {
        let eligible_total = p.total_eligible();
        conjuncts.push(format!(
            "(leb {} {})",
            p.candidate_ceiling, eligible_total
        ));
        conjuncts.push(format!(
            "(eqb ({} + {} + {} + {}) {})",
            p.eligible_acyclic_leaves,
            p.eligible_acyclic_unwind_leaves,
            p.eligible_bounded_loops,
            p.eligible_coroutine_frames,
            eligible_total
        ));
        conjuncts.push(format!(
            "(eqb {} {})",
            p.executable_unproved_341, p.total_mir_functions
        ));
        conjuncts.push(format!(
            "(leb {} {})",
            p.elf64_envelopes_verified, p.rlib_object_members
        ));
        if p.eligible_acyclic_unwind_leaves > 0 {
            conjuncts.push(format!("(leb 1 {})", p.lsda_tables_observed));
        }
    }
    let expr = conjuncts.join(" && ");
    let mut source = format!(
        concat!(
            "from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌*◌, ◌/◌, ◌<◌, ◌≤◌, bit_and, bit_xor, bit_or\n",
            "from native.Bool use eqb, leb, ltb\n",
            "from std.Bool use Bool, true, not, beq, cond, ◌&&◌, ◌||◌\n",
            "from std.Path use refl, ◌≡◌\n\n",
            "pub rust_m2_executable_accounting_ok : ({expr}) ≡ true\n",
            "rust_m2_executable_accounting_ok = refl\n",
        ),
        expr = expr
    );
    let mut theorems = vec![RUST_ACCOUNTING_THEOREM.to_owned()];
    theorems.extend(images::append(&mut source, profiles)?);
    theorems.extend(lowering::append(&mut source, profiles)?);
    source.push_str(contracts_exec::rust_m2::paths::OBSERVATIONS);
    theorems.extend(paths::append(&mut source, profiles)?);
    theorems.extend(object::append(&mut source, profiles)?);
    Ok((source, theorems))
}

fn replay_rust_m2_antt_certificate(
    toolchain: &contracts_antt::AnTTToolchain,
    profiles: &[RustM2ProfileEvidence],
) -> Result<contracts_antt::AnTTReceipt, String> {
    let mut project = contracts_antt::AnTTProjectInput::new("rust_m2_cert");
    let (source, theorems) = rust_accounting_project(profiles)?;
    project.add_file("src/Lib.antt", source);
    for name in theorems {
        project.show_theorem(name);
    }

    let runner = contracts_antt::AnTTRunner::new(toolchain.clone());
    let receipt = runner
        .verify_project(&project)
        .map_err(|e| format!("M2 dual-kernel AnTT certificate failed: {e}"))?;
    receipt
        .verify_integrity()
        .map_err(|e| format!("M2 AnTT receipt integrity error: {e}"))?;
    if receipt.verdict != contracts_antt::DualKernelVerdict::Passed {
        return Err("M2 dual-kernel AnTT certificate rejected".to_string());
    }
    Ok(receipt)
}

fn primary_outputs(target: &Path, outputs: &[String]) -> Result<(Vec<PathBuf>, PathBuf), String> {
    let mut llvm = std::collections::BTreeSet::new();
    let mut archive = None;
    for output in outputs {
        let path = PathBuf::from(output);
        let relative = path.strip_prefix(target)
            .map_err(|_| "rustc output outside private build directory")?;
        if relative.components().any(|part| !matches!(part, std::path::Component::Normal(_))) {
            return Err("invalid primary rustc output path".into());
        }
        reject_symlink_ancestors(&path, None).map_err(|e| e.to_string())?;
        match path.extension().and_then(|s| s.to_str()) {
            Some("ll") if llvm.insert(path.clone()) => {}
            Some("rlib") if archive.is_none() => archive = Some(path),
            _ => return Err(format!("unexpected or duplicate primary rustc output {output}")),
        }
    }
    if llvm.is_empty() {
        return Err("missing primary LLVM outputs".into());
    }
    Ok((llvm.into_iter().collect(), archive.ok_or("missing primary rlib")?))
}

#[derive(Default)]
struct RustArchiveInspection {
    sha256: Option<String>,
    object_members: usize,
    elf64_envelopes_verified: usize,
    elf_sections_inspected: usize,
    x86_decoded_functions: usize,
    lsda_tables_observed: usize,
    checksums: String,
}

fn inspect_rust_archive(path: &Path) -> RustArchiveInspection {
    use contracts_exec::rust_m2::events::{extract_event_tables, EventTableIndex};
    use contracts_exec::rust_m2::linkage::{inspect_elf64_envelope, parse_rlib_members};
    use contracts_exec::rust_m2::machine::rattle_checksum;
    use contracts_exec::target_x86_64::{decode_x86_64_function, parse_elf64_object_bytes};
    use contracts_schema::{read_regular_bytes, sha256_bytes};

    let Ok(bytes) = read_regular_bytes(path) else {
        return RustArchiveInspection::default();
    };
    // Hash the same checked bytes we inspect, even if the archive is malformed.
    let mut result = RustArchiveInspection {
        sha256: Some(sha256_bytes(&bytes)),
        ..Default::default()
    };
    let Ok(members) = parse_rlib_members(&bytes) else {
        return result;
    };
    for member in members.values().filter(|m| m.name.ends_with(".rcgu.o")) {
        result.object_members += 1;
        let Some(obj_bytes) = bytes.get(member.offset..member.end) else {
            continue;
        };
        if inspect_elf64_envelope(obj_bytes).is_ok() {
            result.elf64_envelopes_verified += 1;
        }
        let Ok(obj) = parse_elf64_object_bytes(obj_bytes, &member.name) else {
            continue;
        };
        result.elf_sections_inspected += obj.sections.len();
        if obj.functions.is_empty() {
            continue;
        }
        let tables = EventTableIndex::new(&obj, obj_bytes);
        for sym in obj.functions.values() {
            if decode_x86_64_function(&sym.raw_bytes, &sym.relocations, &[], true).is_ok() {
                result.x86_decoded_functions += 1;
                let csum = rattle_checksum(&sym.raw_bytes);
                result
                    .checksums
                    .push_str(&format!("{}:{csum:02x?};", sym.name));
            }
            if let Ok(ev) = extract_event_tables(&tables, sym) {
                if !ev.unwind_pads.is_empty() {
                    result.lsda_tables_observed += 1;
                }
            }
        }
    }
    result
}

// Both preservation checks must compile the same declared Cargo selection.
struct RustArtifactProfile<'a> {
    cargo: &'a str,
    features: Vec<String>,
    cfgs: Vec<String>,
    rustflags: Vec<String>,
    target: Option<&'a str>,
}

impl<'a> RustArtifactProfile<'a> {
    fn resolve(
        config: Option<&'a contracts_schema::ContractsConfig>,
        label: &'a str,
        features: &[String],
    ) -> Result<Self, String> {
        let profile = config.and_then(|c| c.profiles.get(label));
        if profile.is_none() && config.is_some_and(|c| !c.profiles.is_empty()) {
            return Err(format!("undeclared Rust profile {label}"));
        }
        let cargo_profile = profile
            .and_then(|p| p.cargo_profile.as_deref().or(p.mode.as_deref()))
            .unwrap_or_else(|| label.strip_prefix("rust-").unwrap_or(label));
        if !matches!(cargo_profile, "dev" | "release") {
            return Err(format!("unsupported Rust artifact profile {cargo_profile}"));
        }
        let mut selected = profile.map(|p| p.features.clone()).unwrap_or_default();
        selected.extend_from_slice(features);
        selected.sort();
        selected.dedup();
        Ok(Self {
            cargo: cargo_profile,
            features: selected,
            cfgs: profile.map(|p| p.cfgs.clone()).unwrap_or_default(),
            rustflags: profile.map(|p| p.rustflags.clone()).unwrap_or_default(),
            target: profile.and_then(|p| p.target_triple.as_deref()),
        })
    }
}

fn check_artifact_target(label: &str, target: Option<&str>, actual: &str) -> Result<(), String> {
    if target.is_some_and(|t| t != actual) {
        return Err(format!("Rust artifact target differs from {label}"));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn run_rust_m2_pipeline(
    config: Option<&contracts_schema::ContractsConfig>,
    root: &Path,
    manifest_raw: &Path,
    package: &str,
    profiles: &[String],
    features: &[String],
    no_default_features: bool,
    driver_bin: Option<&Path>,
    antt_toolchain: Option<&contracts_antt::AnTTToolchain>,
) -> Result<RustM2ExecutableReceipt, String> {
    use contracts_exec::rust_m2::linkage::{
        assess_composition_boundaries, default_closed_boundaries, AbiProfile, BoundaryCategory,
    };
    use contracts_exec::rust_m2::machine::packaged_codegen_antt_digests;
    use contracts_frontend_rust::{
        build_driver_plan, execute_driver_plan, generate_random_nonce,
        verify_driver_toolchain_match, verify_toolchain, DriverConfig, DriverMode, PinnedDriver,
        PINNED_NIGHTLY,
    };
    use contracts_schema::{canonical_json_sha256, sha256_bytes};

    let manifest_path = if manifest_raw.is_absolute() {
        manifest_raw.to_path_buf()
    } else {
        root.join(manifest_raw)
    };
    reject_symlink_ancestors(&manifest_path, None).map_err(|e| e.to_string())?;
    let driver_path = crate::verify_cmd::resolve_rust_driver_binary(driver_bin, root)?;
    let pinned = PinnedDriver::locate_and_pin(&driver_path, None)
        .map_err(|e| format!("failed to pin rustc driver: {e}"))?;
    let tc_info = verify_toolchain(PINNED_NIGHTLY)
        .map_err(|e| format!("pinned Rust nightly `{PINNED_NIGHTLY}` unavailable: {e}"))?;
    let driver_env = verify_driver_toolchain_match(&pinned, &tc_info)
        .map_err(|e| format!("rustc driver toolchain mismatch: {e}"))?;

    let abi = AbiProfile::linux_x86_64_sysv();
    let boundary_assessment = assess_composition_boundaries(
        &abi,
        &default_closed_boundaries(),
        &[
            BoundaryCategory::Allocation,
            BoundaryCategory::SystemInterfaces,
        ],
        true,
    )
    .map_err(|e| format!("M2 ABI/composition boundary assessment failed: {e}"))?;
    let codegen_antt_digests = packaged_codegen_antt_digests()
        .map_err(|e| format!("failed to load packaged M2 codegen AnTT digests: {e}"))?;

    // OUT_DIR can affect both metadata and emitted object bytes. Reserve the
    // same private path on each clean replay, without reusing existing files.
    let request = canonical_json_sha256(&(&manifest_path, package, features, no_default_features))
        .map_err(|e| e.to_string())?;
    let work_dir = tempfile::Builder::new()
        .prefix(&format!("contracts-m2-{request}"))
        .rand_bytes(0)
        .tempdir()
        .map_err(|e| format!("cannot reserve a fresh Cargo build directory: {e}"))?;
    let mut prof_evidence = Vec::new();
    let mut total_rlib_members = 0usize;
    let mut total_llvm_ir_files = 0usize;
    let mut total_x86_decoded = 0usize;
    let mut total_lsda_tables = 0usize;
    let mut total_candidate_ceiling = 0usize;
    let mut total_unproved_341 = 0usize;

    for prof_label in profiles {
        let selection = RustArtifactProfile::resolve(config, prof_label, features)?;
        let cargo_profile = selection.cargo;
        let profile_key = sha256_bytes(prof_label.as_bytes());
        let target_dir = work_dir.path().join(format!("m2-{profile_key}"));
        let out_file = work_dir.path().join(format!("m2-{profile_key}.json"));
        let nonce = generate_random_nonce().map_err(|e| e.to_string())?;
        let dcfg = DriverConfig {
            manifest_path: manifest_path.clone(),
            packages: vec![package.to_string()],
            profile: cargo_profile.to_string(),
            features: selection.features,
            no_default_features,
            toolchain: Some(PINNED_NIGHTLY.to_string()),
            target_dir: target_dir.clone(),
            mode: DriverMode::Build,
            target_kind: contracts_frontend_rust::RustTargetKind::Lib,
            extra_cfgs: selection.cfgs,
            rustflags: selection.rustflags,
        };
        let mut plan = build_driver_plan(&dcfg, pinned.clone(), out_file, nonce)
            .map_err(|e| format!("M2 driver plan error ({prof_label}): {e}"))?;
        for (k, v) in &driver_env {
            plan.env.insert(k.clone(), v.clone());
        }
        plan.env.insert("CPP_CONTRACTS_RUST_LLVM".to_string(), "1".to_string());
        plan.env.insert("CPP_CONTRACTS_RUST_CODEGEN".to_string(), "1".to_string());
        plan.env
            .insert("CPP_CONTRACTS_RUST_INCLUDE_PROC_MACROS".to_string(), "1".to_string());

        let started = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos();
        let mut extraction = execute_driver_plan(&plan, cargo_profile)
            .map_err(|e| format!("M2 extraction failed ({prof_label}): {e}"))?;

        lowering::relativize_outputs(&mut extraction.extraction, &target_dir)?;
        let raw = &extraction.extraction;
        check_artifact_target(prof_label, selection.target, &raw.target_triple)?;
        let extraction_sha256 = canonical_json_sha256(&raw.functions).map_err(|e| e.to_string())?;
        let compiler_sha256 = lowering::compiler_digest(raw, &pinned.sha256)?;
        let mut source_to_optimized: Vec<_> = if antt_toolchain.is_some() {
            raw.functions
                .iter()
                .filter_map(lowering::Claim::capture)
                .collect()
        } else {
            Vec::new()
        };
        let total_mir_functions = raw.functions.len();
        let is_safe_mir_fn = |f: &contracts_frontend_rust::RawRustFunction| -> bool {
            !f.is_unsafe
                && !f
                    .mir_safety
                    .get("has_unsafe_block")
                    .and_then(|v| v.as_bool())
                    .unwrap_or(false)
                && f.mir_safety
                    .get("inline_asm_blocks")
                    .and_then(|v| v.as_array())
                    .is_none_or(|a| a.is_empty())
                && f.mir_safety
                    .get("other_terminators")
                    .and_then(|v| v.as_array())
                    .is_none_or(|a| a.is_empty())
        };
        let eligible_acyclic_leaves = extraction
            .extraction
            .functions
            .iter()
            .filter(|f| {
                is_safe_mir_fn(f)
                    && !f.is_async
                    && f.mir_safety
                        .get("is_acyclic")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false)
                    && f.mir_safety
                        .get("asserts")
                        .and_then(|v| v.as_array())
                        .is_some_and(|a| a.is_empty())
            })
            .count();
        let candidate_acyclic_unwind_leaves = extraction
            .extraction
            .functions
            .iter()
            .filter(|f| {
                is_safe_mir_fn(f)
                    && !f.is_async
                    && f.mir_safety
                        .get("is_acyclic")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false)
                    && f.mir_safety
                        .get("asserts")
                        .and_then(|v| v.as_array())
                        .is_some_and(|a| !a.is_empty())
            })
            .count();
        let candidate_bounded_loops = extraction
            .extraction
            .functions
            .iter()
            .filter(|f| {
                is_safe_mir_fn(f)
                    && !f.is_async
                    && !f
                        .mir_safety
                        .get("is_acyclic")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false)
                    && f.induction.is_object()
            })
            .count();
        const LOCK_GUARDS: &[&str] = &[
            "std::sync::MutexGuard",
            "std::sync::RwLockReadGuard",
            "std::sync::RwLockWriteGuard",
            "parking_lot::MutexGuard",
            "parking_lot::RwLockReadGuard",
            "parking_lot::RwLockWriteGuard",
            "lock_api::MutexGuard",
            "lock_api::RwLockReadGuard",
            "lock_api::RwLockWriteGuard",
        ];
        let candidate_coroutine_frames = extraction
            .extraction
            .functions
            .iter()
            .filter(|f| {
                is_safe_mir_fn(f)
                    && f.is_async
                    && !f.coroutines.is_empty()
                    && f.coroutines.iter().all(|c| {
                        c.get("poll_blocks")
                            .and_then(|v| v.as_array())
                            .is_some_and(|a| !a.is_empty())
                            && c.get("saved")
                                .and_then(|v| v.as_array())
                                .is_none_or(|saved| {
                                    saved.iter().all(|sf| {
                                        let ty = sf
                                            .get("type")
                                            .and_then(|v| v.as_str())
                                            .unwrap_or("");
                                        !LOCK_GUARDS.iter().any(|g| ty.contains(g))
                                    })
                                })
                    })
            })
            .count();

        let (ll_files, archive) = primary_outputs(&target_dir, &raw.codegen_outputs)?;
        let mut llvm_partitions = std::collections::BTreeMap::new();
        let mut llvm_defined_functions = 0usize;
        for ll in &ll_files {
            let text = contracts_schema::read_regular_to_string(ll).map_err(|e| e.to_string())?;
            llvm_defined_functions += text.lines().filter(|l| l.starts_with("define ")).count();
            let name = ll.strip_prefix(&target_dir).map_err(|e| e.to_string())?;
            llvm_partitions.insert(name.display().to_string(), sha256_bytes(text.as_bytes()));
        }
        lowering::observe(
            &mut source_to_optimized,
            &target_dir,
            &ll_files,
            &archive,
            started,
            prof_label,
        )?;
        let paths::Observed {
            rows: mir_to_llvm,
            extras,
        } = if antt_toolchain.is_some() {
            paths::observe(
                &raw.functions,
                &source_to_optimized,
                &target_dir,
                &ll_files,
                started,
            )?
        } else {
            Default::default()
        };
        let (llvm_instances, codegen_instances_sha256) = if antt_toolchain.is_some() {
            let ids = raw
                .codegen_instances
                .as_ref()
                .ok_or("missing compiler instance inventory")?;
            let digest = canonical_json_sha256(ids).map_err(|e| e.to_string())?;
            let instances =
                paths::instances(ids.iter().cloned(), &mir_to_llvm, &source_to_optimized)?;
            (instances, Some(digest))
        } else {
            (Vec::new(), None)
        };
        let rlib_path_str = archive
            .strip_prefix(&target_dir)
            .map(|p| p.display().to_string())
            .map_err(|e| e.to_string())?;
        let RustArchiveInspection {
            sha256: rlib_sha,
            object_members: rlib_object_members,
            elf64_envelopes_verified,
            elf_sections_inspected,
            x86_decoded_functions,
            lsda_tables_observed,
            checksums,
        } = inspect_rust_archive(&archive);
        if rlib_sha.is_none() || rlib_object_members == 0 {
            return Err(format!("missing or invalid primary rlib for {package} {prof_label}"));
        }
        let llvm_to_machine = object::observe(
            &archive,
            rlib_sha.as_deref().ok_or("missing rlib digest")?,
            &llvm_instances,
            &mir_to_llvm,
            &extras,
            &source_to_optimized,
        )?;
        let machine_checksum_sha256 = sha256_bytes(checksums.as_bytes());
        let events_captured = extraction.extraction.events.is_object();

        // C4-3 honest gating: only admit LSDA unwind leaves when real LSDA tables are observed,
        // bounded loops when x86-64 + LLVM IR definitions are observed, and coroutine frames
        // when real coroutine event tables + x86-64 machine code are observed.
        let eligible_acyclic_unwind_leaves = if lsda_tables_observed > 0 && x86_decoded_functions > 0
        {
            candidate_acyclic_unwind_leaves
        } else {
            0
        };
        let eligible_bounded_loops = if x86_decoded_functions > 0 && llvm_defined_functions > 0 {
            candidate_bounded_loops
        } else {
            0
        };
        let eligible_coroutine_frames = if events_captured && x86_decoded_functions > 0 {
            candidate_coroutine_frames
        } else {
            0
        };
        let eligible_total = eligible_acyclic_leaves
            .saturating_add(eligible_acyclic_unwind_leaves)
            .saturating_add(eligible_bounded_loops)
            .saturating_add(eligible_coroutine_frames);

        let candidate_ceiling =
            eligible_total.min(x86_decoded_functions.max(llvm_defined_functions));
        // A count bound supplies neither a function correspondence nor a
        // translation proof. Keep every executable obligation open.
        let executable_unproved_341 = total_mir_functions;

        total_rlib_members += rlib_object_members;
        total_llvm_ir_files += ll_files.len();
        total_x86_decoded += x86_decoded_functions;
        total_lsda_tables += lsda_tables_observed;
        total_candidate_ceiling += candidate_ceiling;
        total_unproved_341 += executable_unproved_341;

        let mut evidence = RustM2ProfileEvidence {
            profile: prof_label.clone(),
            cargo_profile: cargo_profile.to_string(),
            cfgs: dcfg.extra_cfgs.clone(),
            rustflags: dcfg.rustflags.clone(),
            features: dcfg.features.clone(),
            target_triple: raw.target_triple.clone(),
            compiler_sha256,
            extraction_sha256,
            package: package.to_owned(),
            no_default_features,
            source_to_optimized,
            mir_to_llvm,
            llvm_instances,
            llvm_to_machine,
            codegen_instances_sha256,
            total_mir_functions,
            eligible_acyclic_leaves,
            eligible_acyclic_unwind_leaves,
            eligible_bounded_loops,
            eligible_coroutine_frames,
            llvm_ir_files: ll_files.len(),
            llvm_partitions,
            llvm_defined_functions,
            rlib_path: Some(rlib_path_str),
            rlib_sha256: rlib_sha,
            rlib_object_members,
            elf64_envelopes_verified,
            elf_sections_inspected,
            x86_decoded_functions,
            machine_checksum_sha256,
            lsda_tables_observed,
            events_captured,
            candidate_ceiling,
            executable_unproved_341,
            linked_images: Default::default(),
        };
        if let Some(policy) = config.and_then(|c| c.rust_artifacts.get(package)) {
            for bin in &policy.linked_bins {
                if antt_toolchain.is_none() {
                    return Err("linked Rust images require both kernels".into());
                }
                let image = images::build(&evidence, &dcfg, &plan, &archive, bin)
                    .map_err(|e| format!("Rust image {bin} in {prof_label}: {e}"))?;
                if evidence.linked_images.insert(bin.clone(), image).is_some() {
                    return Err(format!("duplicate linked Rust image {bin}"));
                }
            }
        }
        prof_evidence.push(evidence);
    }

    // A permutation of the profile arguments must yield the same AnTT input.
    prof_evidence.sort_by(|a, b| a.profile.cmp(&b.profile));
    let antt_receipt = match antt_toolchain {
        Some(tc) => Some(replay_rust_m2_antt_certificate(tc, &prof_evidence)?),
        None => None,
    };

    for profile in &prof_evidence {
        images::recheck(profile, work_dir.path())?;
    }
    let mut receipt = RustM2ExecutableReceipt {
        schema_version: 1,
        kind: "rust-m2-artifact-accounting-receipt".to_string(),
        package: package.to_string(),
        features: features.to_vec(),
        no_default_features,
        progress_discharged_by_safety: false,
        abi_fingerprint: boundary_assessment.abi_fingerprint,
        boundary_assessment_sha256: boundary_assessment.assessment_sha256,
        codegen_antt_library_count: codegen_antt_digests.len(),
        profiles: prof_evidence,
        total_rlib_members,
        total_llvm_ir_files,
        total_x86_decoded_functions: total_x86_decoded,
        total_lsda_tables,
        total_candidate_ceiling,
        total_unproved_341,
        antt_receipt,
        receipt_sha256: String::new(),
    };
    receipt.receipt_sha256 = canonical_json_sha256(&receipt).map_err(|e| e.to_string())?;
    Ok(receipt)
}

#[cfg(test)]
mod rust_m2_cli_tests {
    use super::*;
    use contracts_exec::rust_m2::machine::rattle_checksum;
    use contracts_schema::{canonical_json_sha256, sha256_bytes};

    #[test]
    fn exact_rustc_outputs_reject_an_ambiguous_or_missing_archive() {
        let tmp = TempDir::new().unwrap();
        let dir = tmp.path().join("deps");
        std::fs::create_dir(&dir).unwrap();
        let archive = dir.join("libdemo_pkg-123.rlib");
        let llvm = tmp.path().join("other-demo_pkg.ll");
        std::fs::write(&archive, b"bad").unwrap();
        std::fs::write(&llvm, b"").unwrap();
        for file in ["demo_pkg.rlib", "libother.rlib", "other.ll", "demo_pkg.LL"] {
            std::fs::write(dir.join(file), b"").unwrap();
        }
        let outputs = [llvm.display().to_string(), archive.display().to_string()];
        let (ll, rlib) = primary_outputs(tmp.path(), &outputs).unwrap();
        assert_eq!(ll, [llvm]);
        assert_eq!(rlib, archive);
        assert!(primary_outputs(tmp.path(), &outputs[..1]).is_err());
        let mut extra = outputs.to_vec();
        extra.push(dir.join("libother.rlib").display().to_string());
        assert!(primary_outputs(tmp.path(), &extra).is_err());
        let result = inspect_rust_archive(&archive);
        assert_eq!(result.sha256, Some(sha256_bytes(b"bad")));
        assert_eq!(result.object_members, 0);
    }

    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    #[test]
    fn rust_archive_inspection_uses_checked_member_bytes_even_when_decode_fails() {
        let tmp = TempDir::new().unwrap();
        let path = tmp.path().join("libdemo.rlib");
        let src = tmp.path().join("demo.s");
        let obj = tmp.path().join("demo.rcgu.o");
        std::fs::write(
            &src,
            r#"
.text
.type good,@function
good: ret
.size good, .-good
.type bad,@function
bad: .byte 6
.size bad, .-bad
.section .gcc_except_table.bad,"a"
.byte 255,255,1,4,0,1,2,0
.section .note.GNU-stack,"",@progbits
"#,
        )
        .unwrap();
        assert!(std::process::Command::new("as")
            .arg(&src)
            .arg("-o")
            .arg(&obj)
            .status()
            .unwrap()
            .success());
        assert!(std::process::Command::new("ar")
            .arg("cr")
            .arg(&path)
            .arg(&obj)
            .status()
            .unwrap()
            .success());
        let result = inspect_rust_archive(&path);
        assert_eq!(
            result.sha256,
            Some(contracts_schema::sha256_file(&path).unwrap())
        );
        assert_eq!(result.object_members, 1);
        assert_eq!(result.x86_decoded_functions, 1);
        assert_eq!(result.lsda_tables_observed, 1);
        assert_eq!(
            result.checksums,
            format!("good:{:02x?};", rattle_checksum(&[0xc3]))
        );

        let link = tmp.path().join("liblink.rlib");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        let rejected = inspect_rust_archive(&link);
        assert_eq!(rejected.sha256, None);
        assert_eq!(rejected.object_members, 0);
    }

    fn sample_receipt() -> RustM2ExecutableReceipt {
        let p = RustM2ProfileEvidence {
            profile: "rust-release".to_string(),
            cargo_profile: "release".to_string(),
            cfgs: Vec::new(),
            rustflags: Vec::new(),
            features: Vec::new(),
            target_triple: "x86_64-unknown-linux-gnu".to_string(),
            compiler_sha256: sha256_bytes(b"compiler"),
            extraction_sha256: sha256_bytes(b"extraction"),
            package: "demo".into(),
            no_default_features: false,
            source_to_optimized: Vec::new(),
            mir_to_llvm: Default::default(),
            llvm_instances: Vec::new(),
            llvm_to_machine: Vec::new(),
            codegen_instances_sha256: None,
            total_mir_functions: 100,
            eligible_acyclic_leaves: 80,
            eligible_acyclic_unwind_leaves: 0,
            eligible_bounded_loops: 0,
            eligible_coroutine_frames: 0,
            llvm_ir_files: 4,
            llvm_partitions: (0..4).map(|n| (format!("unit-{n}.ll"), sha256_bytes(&[n]))).collect(),
            llvm_defined_functions: 95,
            rlib_path: Some("libdemo.rlib".to_string()),
            rlib_sha256: Some(sha256_bytes(b"rlib-v1")),
            rlib_object_members: 4,
            elf64_envelopes_verified: 4,
            elf_sections_inspected: 120,
            x86_decoded_functions: 90,
            machine_checksum_sha256: sha256_bytes(b"fn_a:123;"),
            lsda_tables_observed: 3,
            events_captured: true,
            candidate_ceiling: 80,
            executable_unproved_341: 100,
            linked_images: Default::default(),
        };
        let mut r = RustM2ExecutableReceipt {
            schema_version: 1,
            kind: "rust-m2-artifact-accounting-receipt".to_string(),
            package: "demo".to_string(),
            features: Vec::new(),
            no_default_features: false,
            progress_discharged_by_safety: false,
            abi_fingerprint: sha256_bytes(b"abi"),
            boundary_assessment_sha256: sha256_bytes(b"bounds"),
            codegen_antt_library_count: 2,
            profiles: vec![p],
            total_rlib_members: 4,
            total_llvm_ir_files: 4,
            total_x86_decoded_functions: 90,
            total_lsda_tables: 3,
            total_candidate_ceiling: 80,
            total_unproved_341: 100,
            antt_receipt: None,
            receipt_sha256: String::new(),
        };
        r.receipt_sha256 = canonical_json_sha256(&r).unwrap();
        r
    }

    #[test]
    fn rust_m2_receipt_validates_positive_and_kills_mutations() {
        let valid = sample_receipt();
        assert!(validate_rust_m2_receipt(&valid).is_ok());

        // Mutant 1: tamper with rlib_sha256 without resealing -> killed
        let mut tampered_rlib = valid.clone();
        tampered_rlib.profiles[0].rlib_sha256 = Some(sha256_bytes(b"rlib-tampered"));
        assert!(validate_rust_m2_receipt(&tampered_rlib).is_err());

        // Mutant 2: progress_discharged_by_safety = true (even if resealed) -> killed
        let mut bad_prog = valid.clone();
        bad_prog.progress_discharged_by_safety = true;
        bad_prog.receipt_sha256 = String::new();
        bad_prog.receipt_sha256 = canonical_json_sha256(&bad_prog).unwrap();
        assert!(validate_rust_m2_receipt(&bad_prog).is_err());

        // Mutant 3: #341 over-promotion (candidate_ceiling > eligible_acyclic_leaves) -> killed
        let mut over_promoted = valid.clone();
        over_promoted.profiles[0].candidate_ceiling = 95;
        over_promoted.profiles[0].executable_unproved_341 = 5;
        over_promoted.total_candidate_ceiling = 95;
        over_promoted.total_unproved_341 = 5;
        over_promoted.receipt_sha256 = String::new();
        over_promoted.receipt_sha256 = canonical_json_sha256(&over_promoted).unwrap();
        assert!(validate_rust_m2_receipt(&over_promoted).is_err());

        // Even a self-consistent accounting sum cannot promote a candidate.
        let mut invented = valid.clone();
        invented.profiles[0].executable_unproved_341 = 20;
        invented.total_unproved_341 = 20;
        invented.receipt_sha256.clear();
        invented.receipt_sha256 = canonical_json_sha256(&invented).unwrap();
        assert!(validate_rust_m2_receipt(&invented).is_err());

        // Mutant 4: x86 machine-code byte mutation changes rattle_checksum
        let c1 = rattle_checksum(&[0x55, 0x48, 0x89, 0xe5, 0x5d, 0xc3]);
        let c2 = rattle_checksum(&[0x55, 0x48, 0x89, 0xe5, 0x90, 0xc3]);
        assert_ne!(c1, c2);

        // Mutant 5: claiming LSDA unwind leaves with 0 observed LSDA tables -> killed
        let mut bad_lsda = valid.clone();
        bad_lsda.profiles[0].eligible_acyclic_unwind_leaves = 5;
        bad_lsda.profiles[0].lsda_tables_observed = 0;
        bad_lsda.total_lsda_tables = 0;
        bad_lsda.receipt_sha256 = String::new();
        bad_lsda.receipt_sha256 = canonical_json_sha256(&bad_lsda).unwrap();
        assert!(validate_rust_m2_receipt(&bad_lsda).is_err());

        // Mutant 6: claiming coroutine frames without captured events -> killed
        let mut bad_coro = valid.clone();
        bad_coro.profiles[0].eligible_coroutine_frames = 3;
        bad_coro.profiles[0].events_captured = false;
        bad_coro.receipt_sha256 = String::new();
        bad_coro.receipt_sha256 = canonical_json_sha256(&bad_coro).unwrap();
        assert!(validate_rust_m2_receipt(&bad_coro).is_err());
    }
}
