//! `contracts kernel-abi validate|export-seccomp|check|audit` (`#595`).
//!
//! Strictly standalone with zero runtime dependency on Clang or AnTT so the
//! `contracts` binary can run directly on any target Linux host or AWS EC2
//! instance via `contracts --container never kernel-abi check ...`.

use contracts_boundaries::kernel_abi::{
    audit_async_buffer_lifetime, export_seccomp_profile, load_async_buffer_evidence,
    load_kernel_abi_contract, run_conformance_check, validate_third_party_kernel_slice,
    AsyncBufferLifetimeAuditReport, ConformanceOptions, KernelAbiValidationSummary,
    KernelConformanceReceipt, ProbeStatus, SeccompProfile, ThirdPartyKernelSliceOptions,
    ThirdPartyKernelSliceReceipt,
};
use contracts_boundaries::{load_registry, BoundaryError};
use contracts_schema::{atomic_write_json, to_pretty_canonical_json_string, ExitCode};
use serde_json::json;
use std::io::Write;
use std::path::PathBuf;

use crate::cli::{Cli, KernelAbiArgs, KernelAbiCommand, OutputFormat, SeccompActionArg};
use crate::resolve_root;

fn boundary_error_exit(err: &BoundaryError) -> ExitCode {
    match err {
        BoundaryError::PolicyFailed { .. } => ExitCode::GateFailed,
        _ => ExitCode::ToolOrIntegrityError,
    }
}

fn write_error<W1: Write, W2: Write>(
    fmt: OutputFormat,
    err: &BoundaryError,
    out: &mut W1,
    err_sink: &mut W2,
) {
    if fmt == OutputFormat::Json {
        let payload = json!({
            "status": "failed",
            "error": err.to_string(),
            "violations": err.violations(),
        });
        if let Ok(s) = to_pretty_canonical_json_string(&payload) {
            let _ = write!(out, "{s}");
        }
    } else {
        let _ = writeln!(err_sink, "error: {err}");
        for v in err.violations() {
            let _ = writeln!(
                err_sink,
                "  - [{}] {}{}{}",
                v.code,
                v.boundary_id
                    .as_deref()
                    .map(|b| format!("({b}) "))
                    .unwrap_or_default(),
                v.target
                    .as_deref()
                    .map(|t| format!("target={t}: "))
                    .unwrap_or_default(),
                v.message
            );
        }
    }
}

fn render_slice_receipt<W: Write>(
    fmt: OutputFormat,
    receipt: &ThirdPartyKernelSliceReceipt,
    dest: Option<&std::path::Path>,
    out: &mut W,
) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(receipt) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => {
            let status = if receipt.passed { "PASSED" } else { "FAILED" };
            let _ = writeln!(out, "## 3rd-Party Kernel Slice Validation: {status}\n");
            let _ = writeln!(out, "| Field | Value |");
            let _ = writeln!(out, "| --- | --- |");
            let _ = writeln!(out, "| Project | `{}` |", receipt.project_name);
            let _ = writeln!(out, "| Overall Verdict | `{}` |", receipt.overall_verdict);
            let _ = writeln!(out, "| Upstream Git Revision | `{}` |", receipt.upstream_git_revision);
            let _ = writeln!(out, "| Verified Targets | `{}` (pure={}, conditional={}) |", receipt.verified_target_count, receipt.proved_pure_targets, receipt.conditional_tcb_targets);
            let _ = writeln!(out, "| Dual-Kernel Axioms / Holes | `{}/{}` |", receipt.dual_kernel_axioms_count, receipt.dual_kernel_holes_count);
            let _ = writeln!(out, "| Unverified TCB Boundaries | `{}` ({}) |", receipt.unverified_tcb_boundaries, receipt.residual_tcb_boundary_ids.join(", "));
            let _ = writeln!(out, "| Live Kernel | `{}` ({}) |", receipt.kernel_release, receipt.kernel_arch);
            let _ = writeln!(out, "| Live Probes Passed | `{}/{}` |", receipt.live_probes_passed, receipt.live_probes_total);
            let _ = writeln!(out, "| Progress Discharged By Safety | `{}` |", receipt.progress_discharged_by_safety);
            let _ = writeln!(out, "| Receipt Fingerprint | `{}` |", receipt.fingerprint);
        }
        _ => {
            let status = if receipt.passed { "PASSED" } else { "FAILED" };
            let dest_note = dest
                .map(|p| format!(" (receipt={})", p.display()))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "3rd-party kernel slice validation {status}: project={} verdict={} rev={} targets={} axioms/holes={}/{} tcb={} kernel={} probes={}/{} fingerprint={}{}",
                receipt.project_name,
                receipt.overall_verdict,
                &receipt.upstream_git_revision[..receipt.upstream_git_revision.len().min(12)],
                receipt.verified_target_count,
                receipt.dual_kernel_axioms_count,
                receipt.dual_kernel_holes_count,
                receipt.unverified_tcb_boundaries,
                receipt.kernel_release,
                receipt.live_probes_passed,
                receipt.live_probes_total,
                &receipt.fingerprint[..receipt.fingerprint.len().min(16)],
                dest_note
            );
            for v in &receipt.violations {
                let _ = writeln!(
                    out,
                    "  - [{}] {}{}",
                    v.code,
                    v.target
                        .as_deref()
                        .map(|t| format!("target={t}: "))
                        .unwrap_or_default(),
                    v.message
                );
            }
        }
    }
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &KernelAbiArgs,
    out: &mut W1,
    err_sink: &mut W2,
) -> ExitCode {
    match &args.command {
        KernelAbiCommand::Validate { contract, format } => {
            let fmt = format.unwrap_or(cli.format);
            match load_kernel_abi_contract(contract) {
                Ok((_parsed, summary)) => {
                    render_validation_summary(fmt, &summary, out);
                    ExitCode::Pass
                }
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    boundary_error_exit(&e)
                }
            }
        }

        KernelAbiCommand::ExportSeccomp {
            contract,
            output,
            default_action,
            format,
        } => {
            let fmt = format.unwrap_or(cli.format);
            let out_path: Option<PathBuf> = output.clone().or_else(|| cli.output.clone());
            let (parsed, _summary) = match load_kernel_abi_contract(contract) {
                Ok(res) => res,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            let action_override = default_action.map(SeccompActionArg::as_scmp_action);
            let profile = match export_seccomp_profile(&parsed, action_override) {
                Ok(p) => p,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            if let Some(ref dest) = out_path {
                if let Err(e) = atomic_write_json(dest, &profile) {
                    let _ = writeln!(
                        err_sink,
                        "contracts kernel-abi export-seccomp: failed to write `{}`: {e}",
                        dest.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            render_seccomp_export(fmt, &profile, out_path.as_deref(), out);
            ExitCode::Pass
        }

        KernelAbiCommand::Check {
            contract,
            output,
            allow_sandbox_skip,
            format,
        } => {
            let fmt = format.unwrap_or(cli.format);
            let out_path: Option<PathBuf> = output.clone().or_else(|| cli.output.clone());
            let (parsed, _summary) = match load_kernel_abi_contract(contract) {
                Ok(res) => res,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            let opts = ConformanceOptions {
                allow_sandbox_skip: *allow_sandbox_skip,
            };
            let receipt = match run_conformance_check(&parsed, &opts) {
                Ok(r) => r,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            if let Some(ref dest) = out_path {
                if let Err(e) = atomic_write_json(dest, &receipt) {
                    let _ = writeln!(
                        err_sink,
                        "contracts kernel-abi check: failed to write receipt `{}`: {e}",
                        dest.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            render_conformance_receipt(fmt, &receipt, out_path.as_deref(), out);
            if receipt.passed {
                ExitCode::Pass
            } else {
                ExitCode::GateFailed
            }
        }

        KernelAbiCommand::Audit {
            contract,
            boundaries,
            evidence,
            no_path_check,
            output,
            format,
        } => {
            let fmt = format.unwrap_or(cli.format);
            let out_path: Option<PathBuf> = output.clone().or_else(|| cli.output.clone());
            let root = match resolve_root(cli) {
                Ok(r) => r,
                Err(msg) => {
                    let _ = writeln!(err_sink, "contracts kernel-abi audit: {msg}");
                    return ExitCode::ToolOrIntegrityError;
                }
            };
            let (parsed, _summary) = match load_kernel_abi_contract(contract) {
                Ok(res) => res,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            let reg = match boundaries {
                Some(path) => match load_registry(path, &root, !no_path_check) {
                    Ok((r, _)) => Some(r),
                    Err(e) => {
                        write_error(fmt, &e, out, err_sink);
                        return boundary_error_exit(&e);
                    }
                },
                None => None,
            };
            let ev = match evidence {
                Some(path) => match load_async_buffer_evidence(path) {
                    Ok(v) => Some(v),
                    Err(e) => {
                        write_error(fmt, &e, out, err_sink);
                        return boundary_error_exit(&e);
                    }
                },
                None => None,
            };
            let report = match audit_async_buffer_lifetime(
                &parsed,
                reg.as_ref(),
                ev.as_ref(),
                Some(&root),
                !*no_path_check,
            ) {
                Ok(r) => r,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            if let Some(ref dest) = out_path {
                if let Err(e) = atomic_write_json(dest, &report) {
                    let _ = writeln!(
                        err_sink,
                        "contracts kernel-abi audit: failed to write report `{}`: {e}",
                        dest.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            render_audit_report(fmt, &report, out_path.as_deref(), out);
            if report.passed {
                ExitCode::Pass
            } else {
                ExitCode::GateFailed
            }
        }

        KernelAbiCommand::ValidateSlice {
            contract,
            static_report,
            live_receipt,
            source_root,
            expected_revision,
            expected_kernel_release,
            output,
            format,
        } => {
            let fmt = format.unwrap_or(cli.format);
            let out_path: Option<PathBuf> = output.clone().or_else(|| cli.output.clone());
            let (parsed, _summary) = match load_kernel_abi_contract(contract) {
                Ok(res) => res,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            let opts = ThirdPartyKernelSliceOptions {
                source_root: source_root.clone().or_else(|| cli.root.clone()),
                contracts_dir: cli.contracts_dir.clone(),
                expected_revision: expected_revision.clone(),
                expected_kernel_release: expected_kernel_release.clone(),
            };
            let receipt = match validate_third_party_kernel_slice(
                &parsed,
                static_report,
                live_receipt,
                &opts,
            ) {
                Ok(r) => r,
                Err(e) => {
                    write_error(fmt, &e, out, err_sink);
                    return boundary_error_exit(&e);
                }
            };
            if let Some(ref dest) = out_path {
                if let Err(e) = atomic_write_json(dest, &receipt) {
                    let _ = writeln!(
                        err_sink,
                        "contracts kernel-abi validate-slice: failed to write receipt `{}`: {e}",
                        dest.display()
                    );
                    return ExitCode::ToolOrIntegrityError;
                }
            }
            render_slice_receipt(fmt, &receipt, out_path.as_deref(), out);
            if receipt.passed {
                ExitCode::Pass
            } else {
                ExitCode::GateFailed
            }
        }
    }
}

fn render_validation_summary<W: Write>(
    fmt: OutputFormat,
    summary: &KernelAbiValidationSummary,
    out: &mut W,
) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(summary) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => {
            let _ = writeln!(out, "## Kernel ABI Contract Validation: PASSED\n");
            let _ = writeln!(out, "| Field | Value |");
            let _ = writeln!(out, "| --- | --- |");
            let _ = writeln!(out, "| Target OS | `{}` |", summary.target_os);
            let _ = writeln!(out, "| Target Arch | `{}` |", summary.target_arch);
            let _ = writeln!(out, "| Syscalls | `{}` |", summary.syscall_count);
            let _ = writeln!(out, "| Async Rings | `{}` |", summary.async_ring_count);
            let _ = writeln!(out, "| Live Probes | `{}` |", summary.probe_count);
            let _ = writeln!(out, "| Contract SHA-256 | `{}` |", summary.contract_sha256);
        }
        _ => {
            let _ = writeln!(
                out,
                "Kernel ABI contract PASSED ({} syscalls, {} async ring(s), {} probe(s), {}/{}, sha256={})",
                summary.syscall_count,
                summary.async_ring_count,
                summary.probe_count,
                summary.target_os,
                summary.target_arch,
                &summary.contract_sha256[..16]
            );
        }
    }
}

fn render_seccomp_export<W: Write>(
    fmt: OutputFormat,
    profile: &SeccompProfile,
    dest: Option<&std::path::Path>,
    out: &mut W,
) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(profile) {
                let _ = write!(out, "{s}");
            }
        }
        _ => {
            let dest_note = dest
                .map(|p| format!(" -> {}", p.display()))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "Exported seccomp allowlist ({} syscalls, defaultAction={}, contract_sha256={}, fingerprint={}){}",
                profile.contracts_metadata.syscall_count,
                profile.default_action,
                &profile.contracts_metadata.contract_sha256[..16],
                &profile.contracts_metadata.profile_fingerprint[..16],
                dest_note
            );
        }
    }
}

fn render_conformance_receipt<W: Write>(
    fmt: OutputFormat,
    receipt: &KernelConformanceReceipt,
    dest: Option<&std::path::Path>,
    out: &mut W,
) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(receipt) {
                let _ = write!(out, "{s}");
            }
        }
        OutputFormat::Markdown => {
            let status = if receipt.passed { "PASSED" } else { "FAILED" };
            let _ = writeln!(out, "## Linux Kernel ABI Conformance: {status}\n");
            let _ = writeln!(out, "- Kernel release: `{}`", receipt.kernel_release);
            let _ = writeln!(out, "- Architecture: `{}`", receipt.arch);
            let _ = writeln!(
                out,
                "- Kernel build ID: `{}`",
                receipt.kernel_build_id.as_deref().unwrap_or("unavailable")
            );
            let _ = writeln!(
                out,
                "- Kernel identity SHA-256: `{}`",
                receipt.kernel_identity_sha256
            );
            let _ = writeln!(out, "- Contract SHA-256: `{}`", receipt.contract_sha256);
            let _ = writeln!(out, "- Receipt fingerprint: `{}`\n", receipt.fingerprint);
            if !receipt.probes.is_empty() {
                let _ = writeln!(out, "| Probe | Syscall | Status | Detail |");
                let _ = writeln!(out, "| --- | --- | --- | --- |");
                for p in &receipt.probes {
                    let st = match p.status {
                        ProbeStatus::Passed => "passed",
                        ProbeStatus::Failed => "failed",
                        ProbeStatus::UnavailableInSandbox => "unavailable-in-sandbox",
                    };
                    let _ = writeln!(
                        out,
                        "| `{}` | `{}` | `{st}` | {} |",
                        p.probe.as_str(),
                        p.syscall_name,
                        p.detail
                    );
                }
            }
        }
        _ => {
            let status = if receipt.passed { "PASSED" } else { "FAILED" };
            let dest_note = dest
                .map(|p| format!(" (receipt={})", p.display()))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "Kernel ABI conformance {status}: kernel={} arch={} probes={} fingerprint={}{}",
                receipt.kernel_release,
                receipt.arch,
                receipt.probes.len(),
                &receipt.fingerprint[..16],
                dest_note
            );
            for check in &receipt.abi_checks {
                let mark = if check.passed { "ok" } else { "FAIL" };
                let _ = writeln!(out, "  [abi:{mark}] {}: {}", check.check, check.detail);
            }
            for p in &receipt.probes {
                let st = match p.status {
                    ProbeStatus::Passed => "passed",
                    ProbeStatus::Failed => "FAILED",
                    ProbeStatus::UnavailableInSandbox => "unavailable-in-sandbox",
                };
                let _ = writeln!(
                    out,
                    "  [probe:{st}] {} ({}): {}",
                    p.probe.as_str(),
                    p.syscall_name,
                    p.detail
                );
            }
        }
    }
}

fn render_audit_report<W: Write>(
    fmt: OutputFormat,
    report: &AsyncBufferLifetimeAuditReport,
    dest: Option<&std::path::Path>,
    out: &mut W,
) {
    match fmt {
        OutputFormat::Json => {
            if let Ok(s) = to_pretty_canonical_json_string(report) {
                let _ = write!(out, "{s}");
            }
        }
        _ => {
            let status = if report.passed { "PASSED" } else { "FAILED" };
            let dest_note = dest
                .map(|p| format!(" (report={})", p.display()))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "Async buffer lifetime audit {status}: rings={} sites={} sidecars={} violations={} fingerprint={}{}",
                report.checked_rings.len(),
                report.checked_site_count,
                report.sidecar_files_checked,
                report.violations.len(),
                &report.fingerprint[..16],
                dest_note
            );
            for v in &report.violations {
                let _ = writeln!(
                    out,
                    "  - [{}] {}{}{}",
                    v.code,
                    v.boundary_id
                        .as_deref()
                        .map(|b| format!("({b}) "))
                        .unwrap_or_default(),
                    v.target
                        .as_deref()
                        .map(|t| format!("target={t}: "))
                        .unwrap_or_default(),
                    v.message
                );
            }
        }
    }
}
