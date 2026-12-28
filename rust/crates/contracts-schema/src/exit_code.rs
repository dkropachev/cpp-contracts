//! Deterministic process exit codes for the `contracts` CLI.

use serde::{Deserialize, Serialize};

/// Standardized exit codes across all `contracts` and `cargo-contracts` commands.
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ExitCode {
    /// All checks / gates / validations passed cleanly.
    Pass = 0,
    /// Verification, audit, boundary, or coverage gate failed cleanly.
    GateFailed = 1,
    /// Tool, configuration, symlink, integrity, seal, or usage error.
    ToolOrIntegrityError = 2,
    /// Process interrupted (e.g., SIGINT).
    Interrupted = 130,
}

impl ExitCode {
    /// Return the integer process exit status.
    pub const fn as_i32(self) -> i32 {
        self as i32
    }

    /// Convert a raw integer status into a known `ExitCode`.
    pub const fn from_i32(code: i32) -> Option<Self> {
        match code {
            0 => Some(Self::Pass),
            1 => Some(Self::GateFailed),
            2 => Some(Self::ToolOrIntegrityError),
            130 => Some(Self::Interrupted),
            _ => None,
        }
    }
}

impl From<ExitCode> for std::process::ExitCode {
    fn from(value: ExitCode) -> Self {
        std::process::ExitCode::from(value.as_i32() as u8)
    }
}
