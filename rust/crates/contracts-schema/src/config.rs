//! Declarative `contracts.toml` manifest schema, fail-closed validator,
//! and upward discovery refusing symlinks.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::error::SchemaError;
use crate::fs_safe::{
    is_normalized_relpath, read_regular_to_string, reject_symlink_ancestors,
};

/// Canonical configuration filename.
pub const CONFIG_FILENAME: &str = "contracts.toml";

/// Current `contracts.toml` schema version.
pub const CONFIG_SCHEMA_VERSION: u32 = 1;

/// Supported project languages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ProjectLanguage {
    Cpp,
    Rust,
}

impl std::fmt::Display for ProjectLanguage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Cpp => f.write_str("cpp"),
            Self::Rust => f.write_str("rust"),
        }
    }
}

/// Top-level `contracts.toml` schema (`#[serde(deny_unknown_fields)]`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractsConfig {
    pub schema_version: u32,
    pub project: ProjectConfig,
    pub toolchain: ToolchainConfig,
    pub boundaries: BoundariesConfig,
    #[serde(default)]
    pub profiles: BTreeMap<String, ProfileConfig>,
    #[serde(default)]
    pub budgets: Option<BudgetsConfig>,
    #[serde(default)]
    pub exec: Option<ExecConfig>,
}

/// `[project]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectConfig {
    pub name: String,
    pub language: ProjectLanguage,
    #[serde(default)]
    pub upstream_readonly: Option<String>,
    pub source_roots: Vec<String>,
    #[serde(default)]
    pub exclude_prefixes: Vec<String>,
}

/// `[toolchain]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolchainConfig {
    pub image: String,
    pub lock_file: String,
    pub antt_kernel: String,
    pub allow_axioms: bool,
    pub allow_holes: bool,
}

/// `[boundaries]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundariesConfig {
    pub registry: String,
    #[serde(default = "default_true")]
    pub require_canonical: bool,
}

const fn default_true() -> bool {
    true
}

/// Validate that a container image reference is non-empty, has no leading `-`
/// (preventing CLI option injection such as `--privileged`), and contains no
/// whitespace, NUL, or control characters.
pub fn is_safe_container_image(image: &str) -> bool {
    !image.is_empty()
        && !image.starts_with('-')
        && !image
            .chars()
            .any(|c| c.is_whitespace() || c.is_control() || c == '\0')
}

/// `[profiles.<id>]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileConfig {
    #[serde(default)]
    pub std: Option<String>,
    #[serde(default)]
    pub mode: Option<String>,
    #[serde(default)]
    pub compile_commands: Option<String>,
    #[serde(default)]
    pub target_triple: Option<String>,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default)]
    pub cargo_profile: Option<String>,
}

/// `[budgets]` section.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetsConfig {
    #[serde(default)]
    pub max_cold_elapsed_ms: Option<u64>,
    #[serde(default)]
    pub max_warm_elapsed_ms: Option<u64>,
    #[serde(default)]
    pub min_warm_cache_hit_rate: Option<f64>,
    #[serde(default)]
    pub max_incremental_reverified_ratio: Option<f64>,
    #[serde(default)]
    pub max_peak_memory_kib: Option<u64>,
}

/// `[exec]` section.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecConfig {
    #[serde(default)]
    pub pilots: BTreeMap<String, ExecPilotConfig>,
}

/// `[exec.pilots.<name>]` section.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecPilotConfig {
    pub header: String,
    pub sidecar: String,
    pub harness: String,
    pub models_dir: String,
    pub profiles: Vec<String>,
}

impl ContractsConfig {
    /// Fail-closed validation of every semantic invariant in `contracts.toml`.
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.schema_version != CONFIG_SCHEMA_VERSION {
            return Err(SchemaError::ConfigValidation(format!(
                "unsupported schema_version {} (expected {})",
                self.schema_version, CONFIG_SCHEMA_VERSION
            )));
        }

        // [project]
        if self.project.name.trim().is_empty() {
            return Err(SchemaError::ConfigValidation(
                "project.name must be non-empty".to_string(),
            ));
        }
        if let Some(ref upstream) = self.project.upstream_readonly {
            if upstream.trim().is_empty() {
                return Err(SchemaError::ConfigValidation(
                    "project.upstream_readonly must be non-empty when set".to_string(),
                ));
            }
        }
        if self.project.source_roots.is_empty() {
            return Err(SchemaError::ConfigValidation(
                "project.source_roots must contain at least one relative path".to_string(),
            ));
        }
        for root in &self.project.source_roots {
            if !is_normalized_relpath(root) {
                return Err(SchemaError::ConfigValidation(format!(
                    "project.source_roots entry `{root}` must be a normalized relative POSIX path"
                )));
            }
        }
        for excl in &self.project.exclude_prefixes {
            if !is_normalized_relpath(excl) {
                return Err(SchemaError::ConfigValidation(format!(
                    "project.exclude_prefixes entry `{excl}` must be a normalized relative POSIX path"
                )));
            }
        }

        // [toolchain] — strict verification integrity invariants
        if !is_safe_container_image(&self.toolchain.image) {
            return Err(SchemaError::ConfigValidation(format!(
                "toolchain.image {:?} must be non-empty, must not start with `-`, and must not contain whitespace or control characters",
                self.toolchain.image
            )));
        }
        if !is_normalized_relpath(&self.toolchain.lock_file) {
            return Err(SchemaError::ConfigValidation(format!(
                "toolchain.lock_file `{}` must be a normalized relative POSIX path",
                self.toolchain.lock_file
            )));
        }
        if self.toolchain.antt_kernel != "both" {
            return Err(SchemaError::ConfigValidation(format!(
                "toolchain.antt_kernel must strictly be \"both\" (got {:?})",
                self.toolchain.antt_kernel
            )));
        }
        if self.toolchain.allow_axioms {
            return Err(SchemaError::ConfigValidation(
                "toolchain.allow_axioms must strictly be false; axioms are forbidden".to_string(),
            ));
        }
        if self.toolchain.allow_holes {
            return Err(SchemaError::ConfigValidation(
                "toolchain.allow_holes must strictly be false; proof holes are forbidden"
                    .to_string(),
            ));
        }

        // [boundaries]
        if !is_normalized_relpath(&self.boundaries.registry) {
            return Err(SchemaError::ConfigValidation(format!(
                "boundaries.registry `{}` must be a normalized relative POSIX path",
                self.boundaries.registry
            )));
        }

        // [profiles]
        if self.profiles.is_empty() {
            return Err(SchemaError::ConfigValidation(
                "profiles must declare at least one profile".to_string(),
            ));
        }
        for (id, profile) in &self.profiles {
            if id.trim().is_empty() {
                return Err(SchemaError::ConfigValidation(
                    "profile id must be non-empty".to_string(),
                ));
            }
            if let Some(ref cc) = profile.compile_commands {
                if !is_normalized_relpath(cc) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "profiles.{id}.compile_commands `{cc}` must be a normalized relative POSIX path"
                    )));
                }
            }
            if profile.features.iter().any(|f| f.trim().is_empty()) {
                return Err(SchemaError::ConfigValidation(format!(
                    "profiles.{id}.features must not contain empty feature names"
                )));
            }
        }

        // [budgets]
        if let Some(ref b) = self.budgets {
            if let Some(ms) = b.max_cold_elapsed_ms {
                if ms == 0 {
                    return Err(SchemaError::ConfigValidation(
                        "budgets.max_cold_elapsed_ms must be >= 1".to_string(),
                    ));
                }
            }
            if let Some(ms) = b.max_warm_elapsed_ms {
                if ms == 0 {
                    return Err(SchemaError::ConfigValidation(
                        "budgets.max_warm_elapsed_ms must be >= 1".to_string(),
                    ));
                }
            }
            if let Some(rate) = b.min_warm_cache_hit_rate {
                if !rate.is_finite() || !(0.0..=1.0).contains(&rate) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "budgets.min_warm_cache_hit_rate must be finite and within [0.0, 1.0] (got {rate})"
                    )));
                }
            }
            if let Some(ratio) = b.max_incremental_reverified_ratio {
                if !ratio.is_finite() || !(0.0..=1.0).contains(&ratio) {
                    return Err(SchemaError::ConfigValidation(format!(
                        "budgets.max_incremental_reverified_ratio must be finite and within [0.0, 1.0] (got {ratio})"
                    )));
                }
            }
            if let Some(kib) = b.max_peak_memory_kib {
                if kib == 0 {
                    return Err(SchemaError::ConfigValidation(
                        "budgets.max_peak_memory_kib must be >= 1".to_string(),
                    ));
                }
            }
        }

        // [exec.pilots]
        if let Some(ref exec) = self.exec {
            for (pilot_name, pilot) in &exec.pilots {
                if pilot_name.trim().is_empty() {
                    return Err(SchemaError::ConfigValidation(
                        "exec.pilots name must be non-empty".to_string(),
                    ));
                }
                for (field, val) in [
                    ("header", &pilot.header),
                    ("sidecar", &pilot.sidecar),
                    ("harness", &pilot.harness),
                    ("models_dir", &pilot.models_dir),
                ] {
                    if !is_normalized_relpath(val) {
                        return Err(SchemaError::ConfigValidation(format!(
                            "exec.pilots.{pilot_name}.{field} `{val}` must be a normalized relative POSIX path"
                        )));
                    }
                }
                if pilot.profiles.is_empty() {
                    return Err(SchemaError::ConfigValidation(format!(
                        "exec.pilots.{pilot_name}.profiles must be non-empty"
                    )));
                }
                for prof in &pilot.profiles {
                    if !self.profiles.contains_key(prof) {
                        return Err(SchemaError::ConfigValidation(format!(
                            "exec.pilots.{pilot_name} references undeclared profile `{prof}`"
                        )));
                    }
                }
            }
        }

        Ok(())
    }
}

/// Parse and validate a `contracts.toml` string fail-closed.
pub fn parse_config_str(input: &str) -> Result<ContractsConfig, SchemaError> {
    let config: ContractsConfig = toml::from_str(input)?;
    config.validate()?;
    Ok(config)
}

/// Load and validate `contracts.toml` from `path`, refusing symlinks at `path`
/// or any ancestor directory.
pub fn load_config(path: &Path) -> Result<ContractsConfig, SchemaError> {
    let text = read_regular_to_string(path)?;
    parse_config_str(&text)
}

/// Walk upward from `start_dir` to discover `contracts.toml`, failing closed
/// if any visited directory or candidate `contracts.toml` is a symlink.
pub fn discover_config(start_dir: &Path) -> Result<PathBuf, SchemaError> {
    reject_symlink_ancestors(start_dir, None)?;

    let abs_start = if start_dir.is_absolute() {
        clean_curdir_components(start_dir)
    } else {
        let cwd = std::env::current_dir().map_err(|source| SchemaError::Io {
            path: start_dir.to_path_buf(),
            source,
        })?;
        clean_curdir_components(&cwd.join(start_dir))
    };

    reject_symlink_ancestors(&abs_start, None)?;
    let start_meta = fs::symlink_metadata(&abs_start).map_err(|source| SchemaError::Io {
        path: abs_start.clone(),
        source,
    })?;
    if !start_meta.file_type().is_dir() {
        return Err(SchemaError::ConfigValidation(format!(
            "config discovery start path `{}` is not a directory",
            abs_start.display()
        )));
    }

    let mut cur = abs_start;
    loop {
        let dir_meta = fs::symlink_metadata(&cur).map_err(|source| SchemaError::Io {
            path: cur.clone(),
            source,
        })?;
        if dir_meta.file_type().is_symlink() {
            return Err(SchemaError::SymlinkRejected { path: cur });
        }

        let candidate = cur.join(CONFIG_FILENAME);
        if let Ok(meta) = fs::symlink_metadata(&candidate) {
            if meta.file_type().is_symlink() {
                return Err(SchemaError::SymlinkRejected { path: candidate });
            }
            if meta.file_type().is_file() {
                reject_symlink_ancestors(&candidate, None)?;
                return Ok(candidate);
            }
            return Err(SchemaError::NotRegularFile { path: candidate });
        }

        match cur.parent() {
            Some(parent) if parent != cur => {
                cur = parent.to_path_buf();
            }
            _ => {
                return Err(SchemaError::ConfigNotFound {
                    start_dir: start_dir.to_path_buf(),
                });
            }
        }
    }
}

fn clean_curdir_components(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}
