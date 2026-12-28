//! Strict fail-closed parsers for `antt check` and `antt-core --kernel both`
//! CLI arguments and outputs.

use regex::Regex;
use serde::{Deserialize, Serialize};
use std::sync::OnceLock;

use crate::error::AnTTError;

/// CLI flags strictly forbidden in every `antt` and `antt-core` invocation.
pub const FORBIDDEN_ANTT_FLAGS: &[&str] = &[
    "--allow-axioms",
    "--allow-holes",
    "--unproved",
    "--unproved-module",
    "--force",
    "--interfaces",
    "--logic-axiom",
    "--trust",
];

/// Fail closed if any argument contains a forbidden weakening flag, or if
/// `--kernel` is passed with any value other than `"both"` (in either
/// `--kernel=X` or two-token `["--kernel", X]` form, or trailing `--kernel`).
pub fn validate_no_forbidden_flags<S: AsRef<str>>(args: &[S]) -> Result<(), AnTTError> {
    let mut kernel_seen = false;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_ref();
        for forbidden in FORBIDDEN_ANTT_FLAGS {
            if arg == *forbidden
                || arg
                    .strip_prefix(forbidden)
                    .is_some_and(|rest| rest.starts_with('='))
            {
                return Err(AnTTError::ForbiddenFlag {
                    flag: arg.to_string(),
                });
            }
        }
        if arg.starts_with("--kernel=") {
            return Err(AnTTError::ForbiddenFlag {
                flag: arg.to_string(),
            });
        }
        if arg == "--kernel" {
            if kernel_seen {
                return Err(AnTTError::ForbiddenFlag {
                    flag: "--kernel (duplicate)".to_string(),
                });
            }
            kernel_seen = true;
            let Some(next) = args.get(i + 1).map(AsRef::as_ref) else {
                return Err(AnTTError::ForbiddenFlag {
                    flag: "--kernel (missing value)".to_string(),
                });
            };
            if next != "both" {
                return Err(AnTTError::ForbiddenFlag {
                    flag: format!("--kernel {next}"),
                });
            }
            i += 2;
            continue;
        }
        i += 1;
    }
    Ok(())
}

/// Per-module summary parsed from `antt check` stdout.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModuleCheckLine {
    pub path: String,
    pub admitted: u64,
    pub rejected: u64,
    pub with_holes: u64,
}

/// Verified summary of an `antt check` invocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnTTCheckSummary {
    pub exit_code: i32,
    pub modules_checked: usize,
    pub declarations_admitted: u64,
    pub declarations_rejected: u64,
    pub declarations_with_holes: u64,
    pub modules: Vec<ModuleCheckLine>,
}

fn module_line_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"^(?P<path>[^:\n]+\.antt):\s+(?P<admitted>\d+)\s+declaration\(s\)\s+admitted,\s+(?P<rejected>\d+)\s+rejected,\s+(?P<holes>\d+)\s+with holes(?P<tail>.*)$",
        )
        .expect("valid antt check regex")
    })
}

fn benign_fresh_cache_tail_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^;\s+nothing from the cache \(\d+ imported module\(s\) elaborated\)$")
            .expect("valid fresh-cache tail regex")
    })
}

/// Strictly parse and validate `antt check` output fail-closed.
///
/// Requires:
/// - `exit_code == 0`
/// - At least one checked `.antt` module summary line
/// - Every module line reports `0 rejected` and `0 with holes`
/// - No `stopped before the end`, `nothing of it was checked`, or `with errors`
/// - Total admitted declarations > 0
pub fn parse_antt_check_output(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
) -> Result<AnTTCheckSummary, AnTTError> {
    let code = match exit_code {
        Some(0) => 0,
        other => {
            return Err(AnTTError::ElaborationFailed {
                exit_code: other,
                reason: format!("antt check exited with non-zero status {other:?}"),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
    };

    let re = module_line_regex();
    let mut modules = Vec::new();
    let mut total_admitted = 0u64;

    for line in stdout.lines().chain(stderr.lines()) {
        let trimmed = line.trim();
        if trimmed.contains("with errors")
            || trimmed.contains("stopped before the end")
            || trimmed.contains("nothing of it was checked")
        {
            return Err(AnTTError::ElaborationFailed {
                exit_code: Some(code),
                reason: format!("antt check reported elaboration error: `{trimmed}`"),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
        if let Some(caps) = re.captures(trimmed) {
            let path = caps["path"].to_string();
            let admitted: u64 = caps["admitted"].parse().unwrap_or(0);
            let rejected: u64 = caps["rejected"].parse().unwrap_or(u64::MAX);
            let with_holes: u64 = caps["holes"].parse().unwrap_or(u64::MAX);
            let tail = caps["tail"].trim();

            if rejected != 0 {
                return Err(AnTTError::ElaborationFailed {
                    exit_code: Some(code),
                    reason: format!(
                        "antt check rejected {rejected} declaration(s) in `{path}` (must be `0 rejected`)"
                    ),
                    stdout: stdout.to_string(),
                    stderr: stderr.to_string(),
                });
            }
            if with_holes != 0 {
                return Err(AnTTError::ElaborationFailed {
                    exit_code: Some(code),
                    reason: format!(
                        "antt check found {with_holes} declaration(s) with holes in `{path}` (must be `0 with holes`)"
                    ),
                    stdout: stdout.to_string(),
                    stderr: stderr.to_string(),
                });
            }
            if !tail.is_empty() && !benign_fresh_cache_tail_regex().is_match(tail) {
                return Err(AnTTError::ElaborationFailed {
                    exit_code: Some(code),
                    reason: format!(
                        "unexpected trailing diagnostic on module summary for `{path}`: `{tail}`"
                    ),
                    stdout: stdout.to_string(),
                    stderr: stderr.to_string(),
                });
            }
            total_admitted = total_admitted.saturating_add(admitted);
            modules.push(ModuleCheckLine {
                path,
                admitted,
                rejected,
                with_holes,
            });
        }
    }

    if modules.is_empty() {
        return Err(AnTTError::ElaborationFailed {
            exit_code: Some(code),
            reason: "antt check output contained zero verified module summary lines (`0 rejected, 0 with holes`)".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }
    if total_admitted == 0 {
        return Err(AnTTError::ElaborationFailed {
            exit_code: Some(code),
            reason: "antt check admitted 0 declarations across all checked modules".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    Ok(AnTTCheckSummary {
        exit_code: code,
        modules_checked: modules.len(),
        declarations_admitted: total_admitted,
        declarations_rejected: 0,
        declarations_with_holes: 0,
        modules,
    })
}

/// Verified summary of an `antt-core --kernel both` dual-kernel invocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnTTCoreSummary {
    pub exit_code: i32,
    pub saw_kernel_new: bool,
    pub saw_kernel_proved: bool,
    pub items_checked: u64,
    pub shown_theorems: Vec<String>,
    pub axioms_none_count: usize,
    pub terminal_passed: bool,
}

fn checked_items_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^checked:\s+(?P<items>\d+)\s+items$").expect("valid regex"))
}

fn not_checked_files_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"not checked:\s+(?P<stmt_only>\d+)\s+files(?:[^,\n]*,\s+(?P<dups>\d+)\s+second files)?")
            .expect("valid not-checked regex")
    })
}

/// Strictly parse and validate `antt-core --kernel both` output fail-closed.
///
/// Requires ALL of:
/// - `exit_code == 0`
/// - Zero diagnostic lines starting with `antt-core:` or `missing:` on stdout or stderr
/// - Zero `not checked: <M> files` or `<M> second files` with `M > 0`
/// - Unique `kernel: new` < unique `kernel: proved` < unique `checked: <N> items` (`N > 0`)
/// - Terminal non-empty stdout line is EXACTLY `"passed"`
/// - Every requested `shown_theorem` has its own `"<thm>" :` block strictly AFTER `checked:`
///   paired with a `-- ...; axioms: none` witness line within that theorem block
/// - ZERO lines mention `axioms:` without ending in `axioms: none`
pub fn parse_antt_core_output(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
    shown_theorems: &[String],
    require_axioms_none: bool,
) -> Result<AnTTCoreSummary, AnTTError> {
    let code = match exit_code {
        Some(0) => 0,
        other => {
            return Err(AnTTError::DualKernelFailed {
                exit_code: other,
                reason: format!("antt-core exited with non-zero status {other:?}"),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
    };

    let not_checked_re = not_checked_files_regex();
    for line in stdout.lines().chain(stderr.lines()) {
        let trimmed = line.trim();
        if trimmed.starts_with("antt-core:") || trimmed.starts_with("missing:") {
            return Err(AnTTError::DualKernelFailed {
                exit_code: Some(code),
                reason: format!("antt-core emitted error/missing diagnostic: `{trimmed}`"),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
        if trimmed.contains("axioms:") && !trimmed.ends_with("axioms: none") {
            return Err(AnTTError::DualKernelFailed {
                exit_code: Some(code),
                reason: format!("antt-core reported non-empty axioms: `{trimmed}`"),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
        if let Some(caps) = not_checked_re.captures(trimmed) {
            let stmt_only: u64 = caps["stmt_only"].parse().unwrap_or(u64::MAX);
            let dups: u64 = caps
                .name("dups")
                .and_then(|m| m.as_str().parse().ok())
                .unwrap_or(0);
            if stmt_only > 0 || dups > 0 {
                return Err(AnTTError::DualKernelFailed {
                    exit_code: Some(code),
                    reason: format!(
                        "antt-core left files unchecked (`{trimmed}`)"
                    ),
                    stdout: stdout.to_string(),
                    stderr: stderr.to_string(),
                });
            }
        }
    }

    let lines: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if lines.is_empty() {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core produced empty stdout".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    let new_positions: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, &l)| l == "kernel: new")
        .map(|(i, _)| i)
        .collect();
    if new_positions.len() != 1 {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: format!(
                "antt-core output must contain exactly one `kernel: new` phase (found {})",
                new_positions.len()
            ),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }
    let new_idx = new_positions[0];

    let proved_positions: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, &l)| l == "kernel: proved")
        .map(|(i, _)| i)
        .collect();
    if proved_positions.len() != 1 {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: format!(
                "antt-core output must contain exactly one `kernel: proved` phase (found {})",
                proved_positions.len()
            ),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }
    let proved_idx = proved_positions[0];

    if new_idx >= proved_idx {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core `kernel: new` did not precede `kernel: proved`".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    let checked_re = checked_items_regex();
    let checked_matches: Vec<(usize, u64)> = lines
        .iter()
        .enumerate()
        .filter_map(|(idx, l)| {
            checked_re
                .captures(l)
                .and_then(|c| c["items"].parse::<u64>().ok())
                .map(|n| (idx, n))
        })
        .collect();
    if checked_matches.len() != 1 {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: format!(
                "antt-core output must contain exactly one `checked: <N> items` line (found {})",
                checked_matches.len()
            ),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }
    let (checked_idx, items_checked) = checked_matches[0];
    if proved_idx >= checked_idx {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core `checked: <N> items` must appear strictly after `kernel: proved`"
                .to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }
    if items_checked == 0 {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core checked 0 items".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    let terminal_idx = lines.len() - 1;
    if lines[terminal_idx] != "passed" {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: format!(
                "antt-core terminal line must be `passed`, got `{}`",
                lines[terminal_idx]
            ),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    let post_checked = &lines[checked_idx + 1..terminal_idx];

    // Bind each requested shown_theorem to its own `"<thm>" :` block strictly after `checked:`
    // and verify a paired `-- ...axioms: none` witness line within that theorem's block.
    let mut matched_axioms_witnesses = 0usize;
    for thm in shown_theorems {
        let header_prefix = format!("\"{thm}\" :");
        let def_positions: Vec<usize> = post_checked
            .iter()
            .enumerate()
            .filter(|(_, line)| line.starts_with(&header_prefix))
            .map(|(idx, _)| idx)
            .collect();
        if def_positions.is_empty() {
            return Err(AnTTError::DualKernelFailed {
                exit_code: Some(code),
                reason: format!(
                    "antt-core output missing definition block `\"{thm}\" :` after `checked:`"
                ),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
        // Check that the theorem block has a paired `-- ...axioms: none` line before the next `"..." :` block.
        let mut found_paired_witness = false;
        for start in def_positions {
            let mut j = start + 1;
            while j < post_checked.len() {
                let l = post_checked[j];
                if l.starts_with('"') && l.contains("\" :") {
                    break;
                }
                if l.starts_with("-- ") && l.ends_with("axioms: none") {
                    found_paired_witness = true;
                    break;
                }
                j += 1;
            }
            if found_paired_witness {
                break;
            }
        }
        if !found_paired_witness {
            return Err(AnTTError::DualKernelFailed {
                exit_code: Some(code),
                reason: format!(
                    "antt-core definition block for `{thm}` lacks paired `-- ...axioms: none` witness"
                ),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
        matched_axioms_witnesses += 1;
    }

    let total_axioms_none = post_checked
        .iter()
        .filter(|l| l.starts_with("-- ") && l.ends_with("axioms: none"))
        .count();

    if shown_theorems.is_empty() && require_axioms_none && total_axioms_none == 0 {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core output missing required `-- ...axioms: none` witness after `checked:`"
                .to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    let axioms_none_count = if !shown_theorems.is_empty() {
        matched_axioms_witnesses
    } else {
        total_axioms_none
    };

    Ok(AnTTCoreSummary {
        exit_code: code,
        saw_kernel_new: true,
        saw_kernel_proved: true,
        items_checked,
        shown_theorems: shown_theorems.to_vec(),
        axioms_none_count,
        terminal_passed: true,
    })
}
