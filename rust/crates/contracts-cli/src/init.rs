//! `contracts init` — scaffold declarative `contracts.toml`,
//! `contracts/boundaries.toml`, and `.github/workflows/contracts.yml`.

use contracts_boundaries::{parse_registry_toml, validate_registry};
use contracts_schema::{
    atomic_write_text, parse_config_str, reject_symlink_ancestors, to_pretty_canonical_json_string,
    ExitCode,
};
use serde_json::json;
use std::fs;
use std::io::Write;
use std::path::Path;

use crate::cli::{Cli, InitArgs, InitBuild, InitLang, OutputFormat};
use crate::resolve_root;

const DEFAULT_TOOLCHAIN_IMAGE: &str = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e";

fn render_contracts_toml(name: &str, lang: InitLang, build: InitBuild) -> String {
    match lang {
        InitLang::Cpp => {
            let compile_commands = match build {
                InitBuild::Cmake => "build/dev/compile_commands.json",
                InitBuild::Cargo => "build/compile_commands.json",
            };
            format!(
                r#"schema_version = 1

[project]
name = "{name}"
language = "cpp"
source_roots = ["include", "src"]
exclude_prefixes = ["build", "third_party"]

[toolchain]
image = "{DEFAULT_TOOLCHAIN_IMAGE}"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles.cpp23-dev]
std = "c++23"
mode = "dev"
compile_commands = "{compile_commands}"

[budgets]
max_cold_elapsed_ms = 600000
max_warm_elapsed_ms = 60000
min_warm_cache_hit_rate = 0.85
max_incremental_reverified_ratio = 0.25
max_peak_memory_kib = 4194304
"#
            )
        }
        InitLang::Rust => {
            let cargo_profile = match build {
                InitBuild::Cargo | InitBuild::Cmake => "dev",
            };
            format!(
                r#"schema_version = 1

[project]
name = "{name}"
language = "rust"
source_roots = ["src"]
exclude_prefixes = ["target"]

[toolchain]
image = "{DEFAULT_TOOLCHAIN_IMAGE}"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles.rust-dev]
mode = "dev"
cargo_profile = "{cargo_profile}"
features = []

[budgets]
max_cold_elapsed_ms = 600000
max_warm_elapsed_ms = 60000
min_warm_cache_hit_rate = 0.85
max_incremental_reverified_ratio = 0.25
max_peak_memory_kib = 4194304
"#
            )
        }
    }
}

fn render_boundaries_toml(name: &str, lang: InitLang) -> String {
    let (compiler_title, pattern, rationale) = match lang {
        InitLang::Cpp => (
            "Ordinary optimizing C++ compiler pipeline",
            "ordinary_optimizing_cpp_executable",
            "Unverified upstream optimizing C++ compiler passes (-O2/-O3, LTO) lie outside source-level contract verification.",
        ),
        InitLang::Rust => (
            "Ordinary optimizing Rust/LLVM codegen pipeline",
            "ordinary_optimizing_rust_executable",
            "Unverified upstream rustc/LLVM optimization passes lie outside source-level contract verification.",
        ),
    };

    format!(
        r#"schema_version = 1
kind = "boundary-registry"
repository = "{name}"

[scope]
policy_statement = "Catalogs explicit trust and impossibility boundaries. Entries never permit unconditional proved verdicts, and safety never discharges progress (progress.discharged_by_safety is always false)."

[[categories]]
id = "impossibility"
title = "Impossible unconditional guarantees"
description = "Environment-dependent or undecidable properties requiring explicit external premises."

[[categories]]
id = "ffi"
title = "External FFI and third-party libraries"
description = "Foreign libraries outside first-party source verification."

[[categories]]
id = "syscall_and_kernel"
title = "OS kernel, syscalls, and hardware"
description = "Kernel syscalls, DMA, and hardware memory-ordering boundaries."

[[categories]]
id = "compiler_and_toolchain"
title = "Optimizing compiler and toolchain"
description = "Unverified compiler lowering and optimization pipelines."

[[categories]]
id = "callback_and_policy"
title = "Arbitrary caller callbacks and policy hooks"
description = "Caller-supplied callbacks or dynamic extension points."

[[entries]]
id = "compiler/ordinary-optimizing-compiler"
category = "compiler_and_toolchain"
title = "{compiler_title}"
boundary_kind = "unverified-toolchain"
target_patterns = ["{pattern}"]
rationale = "{rationale}"
strongest_achievable_guarantee = "Unsupported for ordinary compiled binaries outside checked M2 translation evidence."
allowed_verdicts = ["unsupported"]
forbidden_verdicts = ["proved", "conditional"]

[[entries.sources]]
path = "contracts.toml"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "compiler_translation_soundness"
category = "compiler_translation"
description = "Machine code emitted by the optimizing compiler preserves source contract semantics."
discharge_path = "Run M2 translation-validation and executable assurance checks (contracts exec)."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Compiler preservation of safety never discharges termination or scheduling progress."
"#
    )
}

fn render_workflow_yml(name: &str, lang: InitLang) -> String {
    let setup_step = match lang {
        InitLang::Cpp => "contracts doctor --check-container",
        InitLang::Rust => "cargo contracts doctor --check-container",
    };
    let boundaries_step = match lang {
        InitLang::Cpp => "contracts boundaries validate",
        InitLang::Rust => "cargo contracts boundaries validate",
    };
    format!(
        r#"name: Formal Contracts ({name})

on:
  pull_request:
  push:
    branches: [main]

permissions:
  contents: read

jobs:
  contracts-boundary-and-policy:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v4
        with:
          persist-credentials: false
      - name: Verify contracts toolchain and configuration
        run: {setup_step}
      - name: Validate trust and impossibility boundaries
        run: {boundaries_step}
"#
    )
}

fn validate_project_name(name: &str) -> Result<(), String> {
    if name.is_empty() || name.trim() != name || name.len() > 128 {
        return Err(format!(
            "invalid project name {name:?}: must be 1..=128 characters with no leading/trailing whitespace"
        ));
    }
    if name
        .chars()
        .any(|c| c == '"' || c == '\'' || c == '\\' || c == '\0' || c.is_control())
    {
        return Err(format!(
            "invalid project name {name:?}: quotes, backslashes, and control characters/newlines are forbidden"
        ));
    }
    let valid_chars = name
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'));
    let starts_ok = name
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
    if !valid_chars || !starts_ok {
        return Err(format!(
            "invalid project name {name:?}: must start with an ASCII letter, digit, or `_` and contain only ASCII letters, digits, `-`, `_`, or `.`"
        ));
    }
    Ok(())
}

fn check_target_writable(path: &Path, force: bool) -> Result<(), String> {
    reject_symlink_ancestors(path, None)
        .map_err(|e| format!("refusing symlinked path `{}`: {e}", path.display()))?;
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(format!("refusing to write through symlink `{}`", path.display()));
        }
        if !force {
            return Err(format!(
                "refusing to overwrite existing file `{}` (pass --force to overwrite)",
                path.display()
            ));
        }
    }
    Ok(())
}

pub fn run<W1: Write, W2: Write>(
    cli: &Cli,
    args: &InitArgs,
    out: &mut W1,
    err: &mut W2,
) -> ExitCode {
    let root = match resolve_root(cli) {
        Ok(r) => r,
        Err(msg) => {
            let _ = writeln!(err, "contracts init: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    };

    if let Err(e) = reject_symlink_ancestors(&root, None) {
        let _ = writeln!(err, "contracts init: {e}");
        return ExitCode::ToolOrIntegrityError;
    }

    let build = args.build.unwrap_or(match args.lang {
        InitLang::Cpp => InitBuild::Cmake,
        InitLang::Rust => InitBuild::Cargo,
    });

    let project_name = match &args.name {
        Some(explicit) => {
            if let Err(msg) = validate_project_name(explicit) {
                let _ = writeln!(err, "contracts init: {msg}");
                return ExitCode::ToolOrIntegrityError;
            }
            explicit.clone()
        }
        None => root
            .file_name()
            .and_then(|s| s.to_str())
            .map(|s| s.trim_start_matches(['.', '-']).to_string())
            .filter(|s| validate_project_name(s).is_ok())
            .unwrap_or_else(|| "project".to_string()),
    };

    let contracts_toml_path = root.join("contracts.toml");
    let boundaries_toml_path = root.join("contracts/boundaries.toml");
    let workflow_yml_path = root.join(".github/workflows/contracts.yml");

    // Pre-flight check all targets fail-closed before writing any file.
    for path in [&contracts_toml_path, &boundaries_toml_path, &workflow_yml_path] {
        if let Err(msg) = check_target_writable(path, args.force) {
            let _ = writeln!(err, "contracts init: {msg}");
            return ExitCode::ToolOrIntegrityError;
        }
    }

    let config_text = render_contracts_toml(&project_name, args.lang, build);
    let boundaries_text = render_boundaries_toml(&project_name, args.lang);
    let workflow_text = render_workflow_yml(&project_name, args.lang);

    // Self-check generated artifacts before persisting.
    if let Err(e) = parse_config_str(&config_text) {
        let _ = writeln!(err, "contracts init: internal config validation error: {e}");
        return ExitCode::ToolOrIntegrityError;
    }
    match parse_registry_toml(&boundaries_text) {
        Ok(reg) => {
            if let Err(e) = validate_registry(&reg, &root, false) {
                let _ = writeln!(
                    err,
                    "contracts init: internal boundary registry validation error: {e}"
                );
                return ExitCode::ToolOrIntegrityError;
            }
        }
        Err(e) => {
            let _ = writeln!(err, "contracts init: internal boundary TOML error: {e}");
            return ExitCode::ToolOrIntegrityError;
        }
    }

    for (path, content) in [
        (&contracts_toml_path, &config_text),
        (&boundaries_toml_path, &boundaries_text),
        (&workflow_yml_path, &workflow_text),
    ] {
        if let Err(e) = atomic_write_text(path, content) {
            let _ = writeln!(err, "contracts init: failed to write `{}`: {e}", path.display());
            return ExitCode::ToolOrIntegrityError;
        }
    }

    let files = vec![
        contracts_toml_path.display().to_string(),
        boundaries_toml_path.display().to_string(),
        workflow_yml_path.display().to_string(),
    ];

    if !cli.quiet {
        match cli.format {
            OutputFormat::Json => {
                let payload = json!({
                    "status": "initialized",
                    "project": project_name,
                    "language": format!("{:?}", args.lang).to_lowercase(),
                    "build": format!("{:?}", build).to_lowercase(),
                    "files": files,
                });
                if let Ok(s) = to_pretty_canonical_json_string(&payload) {
                    let _ = write!(out, "{s}");
                }
            }
            _ => {
                let _ = writeln!(out, "Initialized contracts workspace for `{project_name}`:");
                for f in &files {
                    let _ = writeln!(out, "  - {f}");
                }
            }
        }
    }

    ExitCode::Pass
}
