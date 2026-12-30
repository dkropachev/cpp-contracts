//! Rattle/Bazel backend configuration, scheduling resource bounds, and
//! verdict action-graph validation (ported from `cpp_contracts/verification/{resources,backend}.py`).
//!
//! Presets select the pinned compiler's policy, not an assertion about which
//! optimizations succeeded. Function-level generator fallback remains possible.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_to_string, reject_symlink_ancestors,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::fs;
use std::path::Path;

use crate::error::AnTTError;

/// Default Rattle build file matching `BackendConfig::default()`.
pub const LEGACY_BUILD_FILE: &str = concat!(
    "load(\"@rattle//bazel:rules.bzl\", \"rattle_binary\")\n",
    "rattle_binary(name = \"checked\", deps = [\"@rattle//library/std\"])\n",
);

/// Scheduling limits for ordinary Bazel actions, independent of proof policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BuildResources {
    pub jobs: u32,
    pub memory_mb: u32,
}

impl Default for BuildResources {
    fn default() -> Self {
        Self {
            jobs: 2,
            memory_mb: 12_000,
        }
    }
}

impl BuildResources {
    pub const MIN_JOBS: u32 = 1;
    pub const MAX_JOBS: u32 = 256;
    pub const MIN_MEMORY_MB: u32 = 128;
    pub const MAX_MEMORY_MB: u32 = 1_048_576;

    pub fn new(jobs: u32, memory_mb: u32) -> Result<Self, AnTTError> {
        let res = Self { jobs, memory_mb };
        res.validate()?;
        Ok(res)
    }

    pub fn validate(&self) -> Result<(), AnTTError> {
        if !(Self::MIN_JOBS..=Self::MAX_JOBS).contains(&self.jobs)
            || !(Self::MIN_MEMORY_MB..=Self::MAX_MEMORY_MB).contains(&self.memory_mb)
        {
            return Err(AnTTError::Toolchain(format!(
                "build resources require integer jobs in {}..={} and memory_mb in {}..={} (got jobs={}, memory_mb={})",
                Self::MIN_JOBS,
                Self::MAX_JOBS,
                Self::MIN_MEMORY_MB,
                Self::MAX_MEMORY_MB,
                self.jobs,
                self.memory_mb
            )));
        }
        Ok(())
    }

    /// Return validated Bazel scheduling arguments.
    pub fn bazel_args(&self) -> Result<Vec<String>, AnTTError> {
        self.validate()?;
        Ok(vec![
            format!("--jobs={}", self.jobs),
            format!("--local_resources=memory={}", self.memory_mb),
        ])
    }
}

/// Allowed Rattle compiler optimization presets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum BackendPreset {
    #[default]
    Dev,
    O3,
}

impl BackendPreset {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Dev => "dev",
            Self::O3 => "o3",
        }
    }
}

/// Constrained, source-bound settings for a proved whole-program Rattle verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BackendConfig {
    pub preset: BackendPreset,
    pub whole_program: bool,
    pub fallback: bool,
}

impl BackendConfig {
    pub fn new(
        preset: BackendPreset,
        whole_program: bool,
        fallback: bool,
    ) -> Result<Self, AnTTError> {
        let cfg = Self {
            preset,
            whole_program,
            fallback,
        };
        cfg.validate()?;
        Ok(cfg)
    }

    pub fn validate(&self) -> Result<(), AnTTError> {
        if self.whole_program && self.preset != BackendPreset::O3 {
            return Err(AnTTError::Toolchain(
                "backend requires dev/o3, explicit booleans, and whole_program only with o3"
                    .to_string(),
            ));
        }
        Ok(())
    }

    /// Compute the deterministic canonical backend identity + SHA-256 fingerprint.
    pub fn identity(&self) -> Result<BackendIdentity, AnTTError> {
        self.validate()?;
        let payload = BackendIdentityPayload {
            protocol_version: 1,
            preset: self.preset,
            whole_program: self.whole_program,
            fallback: self.fallback,
            passes: format!("pinned-rattle-{}-preset", self.preset.as_str()),
            pass_selection: "compiler preset only; no arbitrary pass overrides".to_string(),
            compilation: "proved whole-program verdict".to_string(),
            function_codegen_fallback: "permitted by the pinned preset, including baseline"
                .to_string(),
        };
        let fingerprint = canonical_json_sha256(&payload)?;
        Ok(BackendIdentity {
            protocol_version: payload.protocol_version,
            preset: payload.preset,
            whole_program: payload.whole_program,
            fallback: payload.fallback,
            passes: payload.passes,
            pass_selection: payload.pass_selection,
            compilation: payload.compilation,
            function_codegen_fallback: payload.function_codegen_fallback,
            fingerprint,
        })
    }

    /// Emit the canonical Bazel `BUILD.bazel` rule for a checked Rattle binary.
    pub fn rattle_build_file(&self) -> Result<String, AnTTError> {
        self.validate()?;
        let starlark_bool = |b: bool| if b { "True" } else { "False" };
        Ok(format!(
            "load(\"@rattle//bazel:rules.bzl\", \"rattle_binary\")\n\
             rattle_binary(name = \"checked\", deps = [\"@rattle//library/std\"], tags = [\"no-cache\"], \
             o3 = {}, whole_program = {}, fallback = {})\n",
            starlark_bool(self.preset == BackendPreset::O3),
            starlark_bool(self.whole_program),
            starlark_bool(self.fallback),
        ))
    }
}

#[derive(Serialize)]
struct BackendIdentityPayload {
    protocol_version: u32,
    preset: BackendPreset,
    whole_program: bool,
    fallback: bool,
    passes: String,
    pass_selection: String,
    compilation: String,
    function_codegen_fallback: String,
}

/// Deterministic identity for a `BackendConfig`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BackendIdentity {
    pub protocol_version: u32,
    pub preset: BackendPreset,
    pub whole_program: bool,
    pub fallback: bool,
    pub passes: String,
    pub pass_selection: String,
    pub compilation: String,
    pub function_codegen_fallback: String,
    pub fingerprint: String,
}

/// Emit a Bazel `MODULE.bazel` pointing `@rattle` at a canonicalized `rattle_root`.
pub fn rattle_module_file(rattle_root: &Path) -> Result<String, AnTTError> {
    reject_symlink_ancestors(rattle_root, None)?;
    let meta = fs::symlink_metadata(rattle_root).map_err(|source| AnTTError::Io {
        path: rattle_root.to_path_buf(),
        source,
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(AnTTError::Toolchain(format!(
            "rattle_root must be a non-symlink directory: `{}`",
            rattle_root.display()
        )));
    }
    let resolved = fs::canonicalize(rattle_root).map_err(|source| AnTTError::Io {
        path: rattle_root.to_path_buf(),
        source,
    })?;
    let quoted = serde_json::to_string(&resolved.display().to_string())?;
    Ok(format!(
        "bazel_dep(name = \"rattle\")\nlocal_path_override(module_name = \"rattle\", path = {quoted})\n"
    ))
}

/// Validated metadata extracted from a retained Bazel `aquery --output=jsonproto` action graph.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerdictActionSummary {
    pub target: String,
    pub mnemonic: String,
    pub arguments: Vec<String>,
    pub environment_variables: Vec<Value>,
    pub output: String,
    pub configuration_id: Option<Value>,
    pub action_key: Option<Value>,
}

const FORBIDDEN_VERDICT_EXACT: &[&str] = &[
    "--unproved",
    "--axiom",
    "--unproved-module",
    "--baseline",
    "--mir",
];

const FORBIDDEN_VERDICT_PREFIXES: &[&str] = &["--axiom=", "--unproved", "--baseline="];

/// Validate selected compiler options in a retained Bazel action graph JSON file.
///
/// Checks capture association (not a theorem or build verdict). Fails closed on
/// symlinks, missing/duplicate `RattleVerdict` actions, forbidden weakening flags,
/// option mismatches against `config`, missing `no-cache` tags when required, or
/// mismatched `--output` paths.
pub fn validate_verdict_action_graph(
    path: &Path,
    config: &BackendConfig,
    package: &str,
    require_no_cache: bool,
) -> Result<VerdictActionSummary, AnTTError> {
    validate_graph(
        || Ok(read_regular_to_string(path)?),
        config,
        package,
        require_no_cache,
    )
}

/// Apply the same action checks to the exact JSON text measured by the caller.
/// The caller is responsible for validating the file path and reading it safely.
pub fn validate_verdict_action_graph_text(
    text: &str,
    config: &BackendConfig,
    package: &str,
    require_no_cache: bool,
) -> Result<VerdictActionSummary, AnTTError> {
    validate_graph(|| Ok(text), config, package, require_no_cache)
}

fn validate_graph<S: AsRef<str>>(
    read: impl FnOnce() -> Result<S, AnTTError>,
    config: &BackendConfig,
    package: &str,
    require_no_cache: bool,
) -> Result<VerdictActionSummary, AnTTError> {
    config.validate()?;
    if !package.is_empty() && !is_valid_sha256_hex(package) {
        return Err(AnTTError::Toolchain(
            "expected the exact 64-char hex proof binding as the Bazel package".to_string(),
        ));
    }

    let label = format!("//{package}:checked");
    let output_suffix = if package.is_empty() {
        "/bin/checked.verdict".to_string()
    } else {
        format!("/bin/{package}/checked.verdict")
    };

    let raw = read()?;
    let graph: Value = serde_json::from_str(raw.as_ref())?;
    let graph_obj = graph.as_object().ok_or_else(|| {
        AnTTError::Toolchain("Bazel action graph JSON must be an object".to_string())
    })?;

    let mut targets = std::collections::BTreeMap::new();
    if let Some(arr) = graph_obj.get("targets").and_then(Value::as_array) {
        for target in arr {
            if let (Some(id), Some(lbl)) = (
                target.get("id").and_then(value_id_as_string),
                target.get("label").and_then(Value::as_str),
            ) {
                targets.insert(id, lbl.to_string());
            }
        }
    }

    let actions_arr = graph_obj
        .get("actions")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let checked: Vec<&Value> = actions_arr
        .iter()
        .filter(|action| {
            action
                .get("targetId")
                .and_then(value_id_as_string)
                .and_then(|id| targets.get(&id))
                .map(|lbl| lbl == &label)
                .unwrap_or(false)
        })
        .collect();

    if require_no_cache {
        for action in &checked {
            let mnemonic = action
                .get("mnemonic")
                .and_then(Value::as_str)
                .unwrap_or_default();
            if mnemonic.starts_with("Rattle") {
                let has_no_cache = action
                    .get("executionInfo")
                    .and_then(Value::as_array)
                    .map(|items| {
                        items
                            .iter()
                            .any(|item| item.get("key").and_then(Value::as_str) == Some("no-cache"))
                    })
                    .unwrap_or(false);
                if !has_no_cache {
                    return Err(AnTTError::Toolchain(format!(
                        "checked Rattle action lacks no-cache: {mnemonic}"
                    )));
                }
            }
        }
    }

    let verdict_actions: Vec<&Value> = checked
        .into_iter()
        .filter(|a| a.get("mnemonic").and_then(Value::as_str) == Some("RattleVerdict"))
        .collect();
    if verdict_actions.len() != 1 {
        return Err(AnTTError::Toolchain(format!(
            "action graph must contain exactly 1 RattleVerdict action for `{label}` (found {})",
            verdict_actions.len()
        )));
    }

    let action = verdict_actions[0];
    let raw_args = action
        .get("arguments")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            AnTTError::Toolchain("RattleVerdict action missing arguments array".to_string())
        })?;
    let mut arguments = Vec::with_capacity(raw_args.len());
    for arg in raw_args {
        let s = arg.as_str().ok_or_else(|| {
            AnTTError::Toolchain("RattleVerdict action argument must be a string".to_string())
        })?;
        arguments.push(s.to_string());
    }

    if arguments.len() < 2
        || arguments[1] != "verdict"
        || arguments.iter().any(|arg| {
            FORBIDDEN_VERDICT_EXACT.contains(&arg.as_str())
                || FORBIDDEN_VERDICT_PREFIXES
                    .iter()
                    .any(|p| arg.starts_with(p))
        })
    {
        return Err(AnTTError::Toolchain(
            "selected action is not the required proved executable verdict".to_string(),
        ));
    }

    for (flag, expected) in [
        ("-O3", config.preset == BackendPreset::O3),
        ("--whole-program", config.whole_program),
        ("--no-fallback", !config.fallback),
    ] {
        let count = arguments.iter().filter(|a| a.as_str() == flag).count();
        let expected_count = usize::from(expected);
        if count != expected_count {
            return Err(AnTTError::Toolchain(format!(
                "verdict options do not match selected backend: `{flag}` (expected {expected_count}, found {count})"
            )));
        }
    }

    let output_indices: Vec<usize> = arguments
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a == "--output").then_some(i))
        .collect();
    if output_indices.len() != 1 {
        return Err(AnTTError::Toolchain(
            "verdict must identify its executable output with exactly one `--output`".to_string(),
        ));
    }
    let out_idx = output_indices[0] + 1;
    let output_val = arguments
        .get(out_idx)
        .cloned()
        .ok_or_else(|| {
            AnTTError::Toolchain("verdict `--output` flag is missing its path argument".to_string())
        })?;
    if !output_val.starts_with("bazel-out/") || !output_val.ends_with(&output_suffix) {
        return Err(AnTTError::Toolchain(format!(
            "verdict output `{output_val}` does not match expected `bazel-out/*{output_suffix}`"
        )));
    }

    let environment_variables = action
        .get("environmentVariables")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();

    Ok(VerdictActionSummary {
        target: label,
        mnemonic: "RattleVerdict".to_string(),
        arguments,
        environment_variables,
        output: output_val,
        configuration_id: action.get("configurationId").cloned(),
        action_key: action.get("actionKey").cloned(),
    })
}

fn value_id_as_string(v: &Value) -> Option<String> {
    match v {
        Value::String(s) => Some(s.clone()),
        Value::Number(n) => Some(n.to_string()),
        _ => None,
    }
}
