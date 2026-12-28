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

/// Fail closed if any argument contains a forbidden weakening flag.
pub fn validate_no_forbidden_flags<S: AsRef<str>>(args: &[S]) -> Result<(), AnTTError> {
    for raw in args {
        let arg = raw.as_ref();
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
            if !tail.is_empty() && tail.contains("stopped") {
                return Err(AnTTError::ElaborationFailed {
                    exit_code: Some(code),
                    reason: format!("antt check stopped early in `{path}`: `{tail}`"),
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

/// Strictly parse and validate `antt-core --kernel both` output fail-closed.
///
/// Requires ALL of:
/// - `exit_code == 0`
/// - Zero diagnostic lines starting with `antt-core:` or `missing:` on stdout or stderr
/// - Exact `kernel: new` line AND exact `kernel: proved` line, with `kernel: new` strictly before `kernel: proved`
/// - `checked: <N> items` with `N > 0`
/// - Every requested `shown_theorem` appears quoted (`"<theorem>"`)
/// - When `require_axioms_none` is true (or `shown_theorems` is non-empty): `axioms: none` appears at least `max(1, shown_theorems.len())` times
/// - ZERO lines mention `axioms:` without ending in `axioms: none`
/// - Terminal non-empty stdout line is EXACTLY `"passed"`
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

    let new_idx = lines
        .iter()
        .position(|&l| l == "kernel: new")
        .ok_or_else(|| AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core output missing required `kernel: new` phase".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        })?;
    let proved_idx = lines
        .iter()
        .position(|&l| l == "kernel: proved")
        .ok_or_else(|| AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core output missing required `kernel: proved` phase".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        })?;
    if new_idx >= proved_idx {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core `kernel: new` did not precede `kernel: proved`".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    let checked_re = checked_items_regex();
    let items_checked = lines
        .iter()
        .find_map(|l| {
            checked_re
                .captures(l)
                .and_then(|c| c["items"].parse::<u64>().ok())
        })
        .ok_or_else(|| AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core output missing `checked: <N> items` line".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        })?;
    if items_checked == 0 {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: "antt-core checked 0 items".to_string(),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    if lines.last().copied() != Some("passed") {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: format!(
                "antt-core terminal line must be `passed`, got `{}`",
                lines.last().copied().unwrap_or("")
            ),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

    let axioms_none_count = lines
        .iter()
        .filter(|l| l.ends_with("axioms: none"))
        .count();

    for thm in shown_theorems {
        let quoted = format!("\"{thm}\"");
        if !stdout.contains(&quoted) {
            return Err(AnTTError::DualKernelFailed {
                exit_code: Some(code),
                reason: format!("antt-core output missing shown theorem `{thm}`"),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
            });
        }
    }

    let min_axioms_none = if !shown_theorems.is_empty() {
        shown_theorems.len()
    } else if require_axioms_none {
        1
    } else {
        0
    };
    if axioms_none_count < min_axioms_none {
        return Err(AnTTError::DualKernelFailed {
            exit_code: Some(code),
            reason: format!(
                "antt-core output missing required `axioms: none` witness (expected >= {min_axioms_none}, found {axioms_none_count})"
            ),
            stdout: stdout.to_string(),
            stderr: stderr.to_string(),
        });
    }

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
