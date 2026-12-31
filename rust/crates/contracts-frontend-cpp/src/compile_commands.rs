//! Strict `compile_commands.json` loader, component-boundary scope filtering,
//! header-check probe detection, and `unobserved_source_files` computation.
//!
//! Enforces fail-closed filesystem hygiene via `contracts_schema::fs_safe`
//! (rejecting symlinks, path traversal, NUL bytes, compiler wrappers, PCH,
//! C++ modules, and response files).

use contracts_schema::{
    is_normalized_relpath, read_regular_to_string, reject_symlink_ancestors, sha256_bytes,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::error::CppFrontendError;

/// Default excluded directory components matching the Python inventory scope policy.
pub const DEFAULT_EXCLUDED_COMPONENTS: &[&str] = &[
    "test",
    "tests",
    "app",
    "apps",
    "vendor",
    "vendored",
    "third_party",
    "third-party",
    "external",
    "generated",
    "build",
    "_build",
    ".git",
];

/// C and C++ source and header extensions tracked for `unobserved_source_files`.
pub const CPP_SOURCE_EXTENSIONS: &[&str] =
    &["hh", "hpp", "h", "hxx", "cc", "cpp", "cxx", "C", "c"];

/// Pure C source extensions (lowercase `.c` only; uppercase `.C` is C++).
pub const C_SOURCE_EXTENSIONS: &[&str] = &["c"];

/// Header extensions used to recognize header-check probes.
pub const CPP_HEADER_EXTENSIONS: &[&str] = &["hh", "hpp", "h", "hxx"];

/// Return `true` when `dialect` names a C standard (e.g. `c89`, `c90`, `c99`,
/// `c11`, `c17`, `c18`, `c23`, `c2x`, `gnu99`, `gnu11`, `gnu17`, `gnu23`, `iso9899:*`),
/// and strictly `false` for C++ standards (`c++*`, `gnu++*`).
pub fn is_c_dialect(dialect: &str) -> bool {
    let low = dialect.trim().to_ascii_lowercase();
    if low.starts_with("c++") || low.starts_with("gnu++") {
        return false;
    }
    matches!(
        low.as_str(),
        "c89"
            | "c90"
            | "c99"
            | "c11"
            | "c17"
            | "c18"
            | "c23"
            | "c2x"
            | "gnu89"
            | "gnu90"
            | "gnu99"
            | "gnu11"
            | "gnu17"
            | "gnu18"
            | "gnu23"
            | "gnu2x"
    ) || low.starts_with("iso9899:")
}

/// Return `true` when a compiler flag is C++-only and must not be injected into
/// pure C99/C11/C17/C23 libclang invocations.
pub fn is_cpp_only_flag(flag: &str) -> bool {
    let trimmed = flag.trim();
    trimmed.starts_with("-std=c++")
        || trimmed.starts_with("-std=gnu++")
        || trimmed.starts_with("--std=c++")
        || trimmed.starts_with("--std=gnu++")
        || trimmed.starts_with("-stdlib=")
        || trimmed.starts_with("-Wc++")
        || trimmed.starts_with("-Wno-c++")
        || matches!(
            trimmed,
            "-fcoroutines"
                | "-fcoroutines-ts"
                | "-fno-rtti"
                | "-frtti"
                | "-fno-exceptions"
                | "-fexceptions"
                | "-fconcepts"
        )
}

/// Return `true` when a compiler flag is a GCC-only (or Kbuild dep/assembler) flag
/// that Clang/libclang rejects or that causes unwanted side-effects during AST extraction
/// of Linux kernel or GNU-C `compile_commands.json` entries.
pub fn is_gcc_only_kernel_flag(flag: &str) -> bool {
    let trimmed = flag.trim();
    matches!(
        trimmed,
        "-fconserve-stack"
            | "-mrecord-mcount"
            | "-mno-fp-ret-in-387"
            | "-mno-80387"
            | "-mskip-rax-setup"
            | "-mno-fdpic"
            | "-fno-allow-store-data-races"
            | "-fno-var-tracking-assignments"
            | "-femit-struct-debug-baseonly"
            | "-fno-ipa-sra"
            | "-fipa-icf"
            | "-fno-reorder-blocks"
            | "-grecord-gcc-switches"
            | "-Wno-maybe-uninitialized"
            | "-Wno-packed-not-aligned"
            | "-Wno-restrict"
            | "-Wno-stringop-truncation"
            | "-Wno-stringop-overflow"
            | "-Wno-zero-length-bounds"
            | "-Wno-dangling-pointer"
            | "-Wno-alloc-size-larger-than"
            | "-Wno-format-overflow"
            | "-Wno-format-truncation"
            | "-Werror=designated-init"
            | "-Wdesignated-init"
            | "-Wno-designated-init"
    ) || trimmed.starts_with("-mindirect-branch")
        || trimmed.starts_with("-mfunction-return")
        || trimmed.starts_with("-ftrivial-auto-var-init")
        || trimmed.starts_with("-falign-jumps")
        || trimmed.starts_with("-falign-loops")
        || trimmed.starts_with("-fmin-function-alignment")
        || trimmed.starts_with("-mpreferred-stack-boundary=")
        || trimmed.starts_with("--param=")
        || trimmed.starts_with("-fplugin=")
        || trimmed.starts_with("-fplugin-arg-")
        || trimmed.starts_with("-fdump-")
        || trimmed.starts_with("-Wa,")
        || trimmed.starts_with("-Wp,-MMD,")
        || trimmed.starts_with("-Wp,-MD,")
        || trimmed.starts_with("-Wp,-MT,")
        || trimmed.starts_with("-Wp,-MP")
        || trimmed.starts_with("-Wp,-MF,")
}

/// Compiler wrapper and shell binaries forbidden in an expanded compilation database.
const FORBIDDEN_WRAPPERS: &[&str] = &[
    "ccache",
    "sccache",
    "env",
    "distcc",
    "sh",
    "bash",
    "dash",
    "zsh",
    "icecc",
    "gomacc",
    "nix-shell",
    "time",
    "nice",
    "timeout",
    "stdbuf",
];

/// Raw JSON entry in a CMake/Clang `compile_commands.json` file.
#[derive(Debug, Clone, Deserialize)]
pub struct RawCompileCommand {
    pub directory: String,
    pub file: String,
    #[serde(default)]
    pub arguments: Option<Vec<String>>,
    #[serde(default)]
    pub command: Option<String>,
    #[serde(default)]
    pub output: Option<String>,
}

/// Component-boundary safe scope filter for C++ source roots.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeFilter {
    pub source_root: PathBuf,
    pub include_prefixes: Vec<String>,
    pub exclude_prefixes: Vec<String>,
    pub excluded_components: BTreeSet<String>,
}

impl ScopeFilter {
    /// Construct and validate a `ScopeFilter`.
    ///
    /// Rejects symlinked `source_root`, empty `include_prefixes`, absolute paths,
    /// backslashes, or `..` components in prefixes.
    pub fn new(
        source_root: &Path,
        include_prefixes: Vec<String>,
        exclude_prefixes: Vec<String>,
    ) -> Result<Self, CppFrontendError> {
        reject_symlink_ancestors(source_root, None)?;
        let meta = fs::symlink_metadata(source_root).map_err(|source| CppFrontendError::Io {
            path: source_root.to_path_buf(),
            source,
        })?;
        if !meta.file_type().is_dir() {
            return Err(CppFrontendError::CompileDatabase(format!(
                "source_root `{}` is not a directory",
                source_root.display()
            )));
        }
        let canonical_root = fs::canonicalize(source_root).map_err(|source| CppFrontendError::Io {
            path: source_root.to_path_buf(),
            source,
        })?;

        if include_prefixes.is_empty() {
            return Err(CppFrontendError::CompileDatabase(
                "include_prefixes must be non-empty".to_string(),
            ));
        }
        for p in include_prefixes.iter().chain(exclude_prefixes.iter()) {
            if p != "." && !is_normalized_relpath(p) {
                return Err(CppFrontendError::CompileDatabase(format!(
                    "prefix `{p}` must be `.` or a normalized repository-relative POSIX path"
                )));
            }
        }

        let excluded_components = DEFAULT_EXCLUDED_COMPONENTS
            .iter()
            .map(|s| (*s).to_string())
            .collect();

        Ok(Self {
            source_root: canonical_root,
            include_prefixes,
            exclude_prefixes,
            excluded_components,
        })
    }

    /// Normalize a path relative to `source_root`, returning `None` if outside `source_root`.
    pub fn relative_posix(&self, path: &Path) -> Option<String> {
        let abs = if path.is_absolute() {
            normalize_lexical(path)
        } else {
            normalize_lexical(&self.source_root.join(path))
        };
        let resolved = fs::canonicalize(&abs).unwrap_or(abs);
        let rel = resolved.strip_prefix(&self.source_root).ok()?;
        let posix = rel
            .components()
            .filter_map(|c| match c {
                Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
                _ => None,
            })
            .collect::<Vec<_>>()
            .join("/");
        if posix.is_empty() {
            None
        } else {
            Some(posix)
        }
    }

    /// Return `Some(reason)` if `path` is excluded from in-scope annotation/inventory,
    /// or `None` if `path` is strictly in scope.
    ///
    /// Uses component-boundary matching (`Path::starts_with`), NEVER raw string
    /// prefix matching, so `include/seastar` never matches `include/seastar_extra`.
    pub fn exclusion_reason(&self, path: &Path) -> Option<&'static str> {
        let Some(rel_str) = self.relative_posix(path) else {
            return Some("outside-source-root");
        };
        let rel = Path::new(&rel_str);
        for comp in rel.components() {
            if let Component::Normal(seg) = comp {
                if self.excluded_components.contains(seg.to_string_lossy().as_ref()) {
                    return Some("tests-apps-vendored-generated");
                }
            }
        }
        if rel_str.ends_with(".contracts.hpp") {
            return Some("contract-sidecar");
        }
        if self
            .exclude_prefixes
            .iter()
            .any(|prefix| prefix_matches_component_boundary(rel, prefix))
        {
            return Some("configured-exclusion");
        }
        if !self
            .include_prefixes
            .iter()
            .any(|prefix| prefix_matches_component_boundary(rel, prefix))
        {
            return Some("outside-library-prefixes");
        }
        None
    }

    /// Check whether a repository-relative POSIX path is in scope.
    pub fn is_rel_in_scope(&self, rel_posix: &str) -> bool {
        if !is_normalized_relpath(rel_posix) {
            return false;
        }
        let rel = Path::new(rel_posix);
        for comp in rel.components() {
            if let Component::Normal(seg) = comp {
                if self.excluded_components.contains(seg.to_string_lossy().as_ref()) {
                    return false;
                }
            }
        }
        if rel_posix.ends_with(".contracts.hpp") {
            return false;
        }
        if self
            .exclude_prefixes
            .iter()
            .any(|prefix| prefix_matches_component_boundary(rel, prefix))
        {
            return false;
        }
        self.include_prefixes
            .iter()
            .any(|prefix| prefix_matches_component_boundary(rel, prefix))
    }
}

/// Component-boundary prefix check: `"."` matches everything; `"include/seastar"`
/// matches `"include/seastar/core/gate.hh"` but NOT `"include/seastar_extra/foo.hh"`.
pub fn prefix_matches_component_boundary(rel: &Path, prefix: &str) -> bool {
    if prefix == "." {
        return true;
    }
    rel.starts_with(Path::new(prefix))
}

/// Profile dialect + build mode specification for C++ extraction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileSpec {
    pub id: String,
    pub dialect: String,
    pub mode: String,
    pub mode_flags: Vec<String>,
    pub target_triple: String,
}

impl ProfileSpec {
    /// Explicit profile settings take priority. A bare mode leaves the
    /// language standard to the translation unit or the compiler default.
    pub fn resolve_settings<'a>(
        profile: &'a str,
        dialect: Option<&str>,
        mode: Option<&'a str>,
    ) -> (String, &'a str) {
        let (raw, fallback) = match profile {
            "dev" | "debug" | "release" => ("", profile),
            _ => profile.rsplit_once('-').unwrap_or((profile, "dev")),
        };
        let inferred = raw.strip_prefix("c-").unwrap_or(raw);
        let standard = match dialect {
            Some(std) => std.to_owned(),
            None if inferred.starts_with("c++") || inferred.starts_with("gnu++")
                || is_c_dialect(inferred) => inferred.to_owned(),
            None => inferred.strip_prefix("cpp")
                .filter(|v| !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()))
                .map(|v| format!("c++{v}"))
                .unwrap_or_default(),
        };
        (standard, mode.unwrap_or(fallback))
    }


    pub fn new(
        id: impl Into<String>,
        dialect: impl Into<String>,
        mode: impl Into<String>,
        mode_flags: Vec<String>,
    ) -> Self {
        Self {
            id: id.into(),
            dialect: dialect.into(),
            mode: mode.into(),
            mode_flags,
            target_triple: "x86_64-unknown-linux-gnu".to_string(),
        }
    }

    /// Build the canonical mode flags for `dev`, `debug`, or `release`.
    pub fn default_mode_flags(mode: &str) -> Vec<String> {
        match mode {
            "debug" => vec!["-O0".to_string(), "-g".to_string()],
            "dev" => vec!["-O1".to_string(), "-g".to_string()],
            "release" => vec!["-O2".to_string(), "-DNDEBUG".to_string()],
            _ => Vec::new(),
        }
    }
}

/// Validated, cleaned compilation unit entry from `compile_commands.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompileCommandEntry {
    pub directory: PathBuf,
    pub file: PathBuf,
    pub rel_path: Option<String>,
    pub cleaned_args: Vec<String>,
    pub is_header_probe: bool,
    #[serde(default)]
    pub is_c_source: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_std: Option<String>,
    pub exclusion_reason: Option<String>,
    pub context_id: String,
}

impl CompileCommandEntry {
    /// Produce the final libclang argument vector for a specific `ProfileSpec`
    /// and optional Clang resource directory.
    ///
    /// Pure C translation units (`.c` files, `-x c` / `-x c-header`, C standard
    /// flags in `compile_commands.json`, or C dialects such as `c99`/`c11`/`gnu11`)
    /// are parsed strictly in C mode without injecting C++-only flags (`-x c++`,
    /// `-std=c++23`, `-fno-rtti`, `-stdlib=*`, etc.).
    pub fn arguments_for_profile(
        &self,
        profile: &ProfileSpec,
        resource_dir: Option<&str>,
    ) -> Vec<String> {
        let use_c = self.is_c_source || is_c_dialect(&profile.dialect);
        let mut args = if use_c {
            let mut filtered = Vec::with_capacity(self.cleaned_args.len());
            let mut skip_next_x = false;
            for arg in &self.cleaned_args {
                if skip_next_x {
                    skip_next_x = false;
                    continue;
                }
                if arg == "-x" {
                    skip_next_x = true;
                    continue;
                }
                if arg.starts_with("-x") || is_cpp_only_flag(arg) {
                    continue;
                }
                filtered.push(arg.clone());
            }
            filtered
        } else {
            self.cleaned_args.clone()
        };

        if let Some(rd) = resource_dir {
            args.push(format!("-resource-dir={rd}"));
        }
        args.push(format!("-working-directory={}", self.directory.display()));
        args.push("-x".to_string());
        if use_c {
            args.push(if self.is_header_probe {
                "c-header".to_string()
            } else {
                "c".to_string()
            });
            let c_std = if is_c_dialect(&profile.dialect) {
                profile.dialect.as_str()
            } else if let Some(ref src_std) = self.source_std {
                if is_c_dialect(src_std) {
                    src_std.as_str()
                } else {
                    "c11"
                }
            } else {
                "c11"
            };
            args.push(format!("-std={c_std}"));
        } else {
            args.push(if self.is_header_probe {
                "c++-header".to_string()
            } else {
                "c++".to_string()
            });
            let dialect = if profile.dialect.is_empty() {
                self.source_std.as_deref()
            } else {
                Some(profile.dialect.as_str())
            };
            if let Some(std) = dialect {
                args.push(format!("-std={std}"));
            }
        }
        if !profile.target_triple.is_empty() {
            args.push(format!("--target={}", profile.target_triple));
        }
        if use_c {
            args.extend(
                profile
                    .mode_flags
                    .iter()
                    .filter(|f| !is_cpp_only_flag(f))
                    .cloned(),
            );
        } else {
            args.extend(profile.mode_flags.iter().cloned());
        }
        args
    }
}

/// Loaded and validated compilation database.
#[derive(Debug, Clone)]
pub struct CompileDatabase {
    pub path: PathBuf,
    pub sha256: String,
    pub entries: Vec<CompileCommandEntry>,
}

impl CompileDatabase {
    /// Return entries that are in scope (not excluded) and optionally exclude header-check probes.
    pub fn selected_entries(&self, include_header_probes: bool) -> Vec<&CompileCommandEntry> {
        self.entries
            .iter()
            .filter(|e| e.exclusion_reason.is_none() && (include_header_probes || !e.is_header_probe))
            .collect()
    }
}

/// Parse a POSIX shell-quoted command string into argv tokens cleanly.
pub fn split_shell_command(cmd: &str) -> Result<Vec<String>, CppFrontendError> {
    let mut args = Vec::new();
    let mut current = String::new();
    let mut in_token = false;
    let mut in_single = false;
    let mut in_double = false;
    let mut chars = cmd.chars().peekable();

    while let Some(c) = chars.next() {
        if in_single {
            if c == '\'' {
                in_single = false;
            } else {
                current.push(c);
            }
            continue;
        }
        if in_double {
            match c {
                '"' => in_double = false,
                '\\' => {
                    if let Some(&next) = chars.peek() {
                        if matches!(next, '"' | '\\' | '$' | '`' | '\n') {
                            chars.next();
                            current.push(next);
                        } else {
                            current.push('\\');
                        }
                    } else {
                        return Err(CppFrontendError::CompileDatabase(
                            "unterminated escape in double-quoted compile command".to_string(),
                        ));
                    }
                }
                _ => current.push(c),
            }
            continue;
        }
        match c {
            '\'' => {
                in_single = true;
                in_token = true;
            }
            '"' => {
                in_double = true;
                in_token = true;
            }
            '\\' => {
                in_token = true;
                if let Some(next) = chars.next() {
                    current.push(next);
                } else {
                    return Err(CppFrontendError::CompileDatabase(
                        "trailing backslash in compile command".to_string(),
                    ));
                }
            }
            c if c.is_whitespace() => {
                if in_token {
                    args.push(std::mem::take(&mut current));
                    in_token = false;
                }
            }
            _ => {
                in_token = true;
                current.push(c);
            }
        }
    }

    if in_single || in_double {
        return Err(CppFrontendError::CompileDatabase(
            "unterminated quote in compile command".to_string(),
        ));
    }
    if in_token {
        args.push(current);
    }
    Ok(args)
}

/// Strictly load and validate `compile_commands.json` using `contracts_schema::fs_safe`.
pub fn load_compile_commands(
    db_path: &Path,
    scope: &ScopeFilter,
) -> Result<CompileDatabase, CppFrontendError> {
    let text = read_regular_to_string(db_path)?;
    let sha256 = sha256_bytes(text.as_bytes());
    let raw_entries: Vec<RawCompileCommand> = serde_json::from_str(&text)?;
    if raw_entries.is_empty() {
        return Err(CppFrontendError::CompileDatabase(
            "compile_commands.json must contain at least one translation unit".to_string(),
        ));
    }

    let mut entries = Vec::with_capacity(raw_entries.len());
    for (idx, raw) in raw_entries.into_iter().enumerate() {
        if raw.directory.trim().is_empty() || raw.file.trim().is_empty() {
            return Err(CppFrontendError::CompileDatabase(format!(
                "entry[{idx}] has empty directory or file"
            )));
        }
        if raw.directory.contains('\0') || raw.file.contains('\0') {
            return Err(CppFrontendError::CompileDatabase(format!(
                "entry[{idx}] contains NUL byte in directory or file"
            )));
        }

        let raw_args = match (raw.arguments, raw.command) {
            (Some(args), _) => args,
            (None, Some(cmd)) => split_shell_command(&cmd)?,
            (None, None) => {
                return Err(CppFrontendError::CompileDatabase(format!(
                    "entry[{idx}] missing both `arguments` and `command`"
                )));
            }
        };
        if raw_args.is_empty() || raw_args[0].trim().is_empty() {
            return Err(CppFrontendError::CompileDatabase(format!(
                "entry[{idx}] has empty compiler executable or arguments"
            )));
        }
        if raw_args.iter().any(|a| a.contains('\0')) {
            return Err(CppFrontendError::CompileDatabase(format!(
                "entry[{idx}] contains NUL byte in compiler arguments"
            )));
        }

        let compiler_name = Path::new(&raw_args[0])
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        if compiler_name.is_empty() || FORBIDDEN_WRAPPERS.contains(&compiler_name.as_str()) {
            return Err(CppFrontendError::CompileDatabase(format!(
                "entry[{idx}] uses forbidden compiler wrapper or shell `{compiler_name}`; supply an unwrapped compiler command"
            )));
        }

        let dir_path = PathBuf::from(&raw.directory);
        let resolved_dir = resolve_and_reject_symlinks_before_normalization(
            &scope.source_root,
            &dir_path,
        )?;

        let file_path = PathBuf::from(&raw.file);
        let resolved_file =
            resolve_and_reject_symlinks_before_normalization(&resolved_dir, &file_path)?;

        // Detect header-check probes (`-x c++-header`, header extensions, or explicit probe paths)
        // and pure C translation units (`.c` extension, `-x c`, `-x c-header`, or `-std=c99`/`c11`/etc.).
        let mut is_header_probe = resolved_file
            .extension()
            .and_then(|e| e.to_str())
            .map(|ext| CPP_HEADER_EXTENSIONS.contains(&ext))
            .unwrap_or(false);
        let has_c_ext = resolved_file
            .extension()
            .and_then(|e| e.to_str())
            .map(|ext| C_SOURCE_EXTENSIONS.contains(&ext))
            .unwrap_or(false);
        let mut explicit_lang: Option<String> = None;
        let mut source_std: Option<String> = None;

        let mut cleaned = Vec::new();
        let mut skip_next = false;
        let mut keep_next_arg = false;
        let mut prev_was_std = false;
        let mut prev_was_x = false;

        for arg in &raw_args[1..] {
            if keep_next_arg {
                keep_next_arg = false;
                cleaned.push(arg.clone());
                continue;
            }
            if prev_was_std {
                prev_was_std = false;
                source_std = Some(arg.clone());
                continue;
            }
            if skip_next {
                skip_next = false;
                continue;
            }
            if prev_was_x {
                prev_was_x = false;
                if matches!(arg.as_str(), "c++-header-unit" | "pcm") {
                    return Err(CppFrontendError::CompileDatabase(format!(
                        "entry[{idx}] uses unsupported language mode `-x {arg}` (header units and PCM require expanded compilation)"
                    )));
                }
                if arg == "c++-header" || arg == "c-header" {
                    is_header_probe = true;
                }
                explicit_lang = Some(arg.clone());
                continue;
            }
            if arg == "-wrapper" {
                return Err(CppFrontendError::CompileDatabase(format!(
                    "entry[{idx}] uses forbidden `-wrapper` flag"
                )));
            }
            if matches!(
                arg.as_str(),
                "-I" | "-isystem"
                    | "-iquote"
                    | "-idirafter"
                    | "-include"
                    | "-imacros"
                    | "-D"
                    | "-U"
                    | "-isysroot"
                    | "--sysroot"
            ) {
                keep_next_arg = true;
                cleaned.push(arg.clone());
                continue;
            }
            if arg == "-x" {
                prev_was_x = true;
                continue;
            }
            if let Some(lang) = arg.strip_prefix("-x") {
                if matches!(lang, "c++-header-unit" | "pcm") {
                    return Err(CppFrontendError::CompileDatabase(format!(
                        "entry[{idx}] uses unsupported language mode `-x{lang}`"
                    )));
                }
                if lang == "c++-header" || lang == "c-header" {
                    is_header_probe = true;
                }
                explicit_lang = Some(lang.to_string());
                continue;
            }
            if matches!(arg.as_str(), "-std" | "--std") {
                prev_was_std = true;
                continue;
            }
            if matches!(
                arg.as_str(),
                "-o" | "-MF" | "-MT" | "-MQ" | "-MJ" | "--param" | "-param"
            ) {
                skip_next = true;
                continue;
            }
            if matches!(
                arg.as_str(),
                "-c" | "-S" | "-E" | "-M" | "-MM" | "-MD" | "-MMD" | "-MP" | "-MG"
            ) {
                continue;
            }
            if let Some(std_val) = arg
                .strip_prefix("-std=")
                .or_else(|| arg.strip_prefix("--std="))
            {
                source_std = Some(std_val.to_string());
                continue;
            }
            if arg.starts_with("-o")
                || arg.starts_with("-MF")
                || arg.starts_with("-MT")
                || arg.starts_with("-MQ")
                || arg.starts_with("-MJ")
                || is_gcc_only_kernel_flag(arg)
            {
                continue;
            }
            if arg.starts_with("-fmodules")
                || arg.starts_with("-fmodule-")
                || arg.starts_with("-fprebuilt-module-path")
                || arg == "-fprebuilt-implicit-modules"
                || arg == "-fimplicit-modules"
                || arg == "-fimplicit-module-maps"
                || arg.starts_with("-fpch-")
                || arg == "-emit-pch"
                || arg.starts_with("-include-pch")
                || arg.starts_with('@')
            {
                return Err(CppFrontendError::CompileDatabase(format!(
                    "entry[{idx}] uses unsupported flag `{arg}` (modules, PCH, and response files require an expanded compilation database)"
                )));
            }
            if !arg.starts_with('-') {
                let candidate = normalize_lexical(&resolved_dir.join(arg));
                if candidate == resolved_file {
                    continue;
                }
            }
            cleaned.push(arg.clone());
        }

        let is_c_source = match explicit_lang.as_deref() {
            Some("c" | "c-header") => true,
            Some("c++" | "c++-header") => false,
            _ => has_c_ext || source_std.as_deref().is_some_and(is_c_dialect),
        };
        if is_c_source {
            cleaned.retain(|a| !is_cpp_only_flag(a));
        }

        // Also detect synthetic CMake header-check probe wrappers (e.g., `header_check_*.cc`).
        if let Some(fname) = resolved_file.file_name().and_then(|s| s.to_str()) {
            if fname.starts_with("header_check_") || fname.contains(".header_probe.") {
                is_header_probe = true;
            }
        }

        let rel_path = scope.relative_posix(&resolved_file);
        let exclusion_reason = scope.exclusion_reason(&resolved_file).map(ToString::to_string);
        let arg_digest = sha256_bytes(cleaned.join("\0").as_bytes());
        let label = rel_path
            .as_deref()
            .unwrap_or_else(|| resolved_file.to_str().unwrap_or("<unknown>"));
        let context_id = format!("{label}#{}", &arg_digest[..16]);

        entries.push(CompileCommandEntry {
            directory: resolved_dir,
            file: resolved_file,
            rel_path,
            cleaned_args: cleaned,
            is_header_probe,
            is_c_source,
            source_std,
            exclusion_reason,
            context_id,
        });
    }

    Ok(CompileDatabase {
        path: db_path.to_path_buf(),
        sha256,
        entries,
    })
}

/// Compute the deterministic sorted list of in-scope C++ source & header files under
/// `scope` that were NOT observed by any parsed TU or its transitive `#include` closure.
///
/// Rejects symlinks encountered during directory traversal fail-closed.
pub fn compute_unobserved_source_files(
    scope: &ScopeFilter,
    observed_rel_paths: &BTreeSet<String>,
) -> Result<Vec<String>, CppFrontendError> {
    let mut all_in_scope = BTreeSet::new();

    for prefix in &scope.include_prefixes {
        let start = if prefix == "." {
            scope.source_root.clone()
        } else {
            scope.source_root.join(prefix)
        };
        if !start.exists() && fs::symlink_metadata(&start).is_err() {
            continue;
        }
        walk_in_scope_sources(&start, scope, &mut all_in_scope)?;
    }

    let unobserved: Vec<String> = all_in_scope
        .difference(observed_rel_paths)
        .cloned()
        .collect();
    Ok(unobserved)
}

fn walk_in_scope_sources(
    dir: &Path,
    scope: &ScopeFilter,
    out: &mut BTreeSet<String>,
) -> Result<(), CppFrontendError> {
    let meta = fs::symlink_metadata(dir).map_err(|source| CppFrontendError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    if meta.file_type().is_symlink() {
        return Err(CppFrontendError::Schema(
            contracts_schema::SchemaError::SymlinkRejected {
                path: dir.to_path_buf(),
            },
        ));
    }
    if meta.file_type().is_file() {
        if let Some(rel) = scope.relative_posix(dir) {
            if scope.is_rel_in_scope(&rel) && is_cpp_source_or_header(&rel) {
                out.insert(rel);
            }
        }
        return Ok(());
    }
    if !meta.file_type().is_dir() {
        return Ok(());
    }

    let mut entries = Vec::new();
    for entry in fs::read_dir(dir).map_err(|source| CppFrontendError::Io {
        path: dir.to_path_buf(),
        source,
    })? {
        let entry = entry.map_err(|source| CppFrontendError::Io {
            path: dir.to_path_buf(),
            source,
        })?;
        entries.push(entry.path());
    }
    entries.sort();

    for path in entries {
        let entry_meta = fs::symlink_metadata(&path).map_err(|source| CppFrontendError::Io {
            path: path.clone(),
            source,
        })?;
        if entry_meta.file_type().is_symlink() {
            return Err(CppFrontendError::Schema(
                contracts_schema::SchemaError::SymlinkRejected { path },
            ));
        }
        if entry_meta.file_type().is_dir() {
            // Prune excluded directory components early (e.g., `.git`, `build`, `tests`).
            if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
                if scope.excluded_components.contains(name) {
                    continue;
                }
            }
            if let Some(rel) = scope.relative_posix(&path) {
                let rel_path = Path::new(&rel);
                if scope
                    .exclude_prefixes
                    .iter()
                    .any(|p| prefix_matches_component_boundary(rel_path, p))
                {
                    continue;
                }
            }
            walk_in_scope_sources(&path, scope, out)?;
        } else if entry_meta.file_type().is_file() {
            if let Some(rel) = scope.relative_posix(&path) {
                if scope.is_rel_in_scope(&rel) && is_cpp_source_or_header(&rel) {
                    out.insert(rel);
                }
            }
        }
    }
    Ok(())
}

fn is_cpp_source_or_header(rel: &str) -> bool {
    if rel.ends_with(".contracts.hpp") {
        return false;
    }
    Path::new(rel)
        .extension()
        .and_then(|e| e.to_str())
        .map(|ext| CPP_SOURCE_EXTENSIONS.contains(&ext))
        .unwrap_or(false)
}

/// Walk every raw prefix component of `raw` (anchored at `base` when relative)
/// and reject any symlink BEFORE collapsing `..`, preventing `symlink_dir/../file`
/// bypasses.
fn resolve_and_reject_symlinks_before_normalization(
    base: &Path,
    raw: &Path,
) -> Result<PathBuf, CppFrontendError> {
    let mut cur = if raw.is_absolute() {
        PathBuf::new()
    } else {
        reject_symlink_ancestors(base, None)?;
        base.to_path_buf()
    };

    for comp in raw.components() {
        match comp {
            Component::RootDir => cur.push(comp.as_os_str()),
            Component::Prefix(p) => cur.push(p.as_os_str()),
            Component::CurDir => {}
            Component::Normal(seg) => {
                cur.push(seg);
                if let Ok(meta) = fs::symlink_metadata(&cur) {
                    if meta.file_type().is_symlink() {
                        return Err(CppFrontendError::Schema(
                            contracts_schema::SchemaError::SymlinkRejected { path: cur },
                        ));
                    }
                }
            }
            Component::ParentDir => {
                if let Ok(meta) = fs::symlink_metadata(&cur) {
                    if meta.file_type().is_symlink() {
                        return Err(CppFrontendError::Schema(
                            contracts_schema::SchemaError::SymlinkRejected { path: cur },
                        ));
                    }
                }
                cur.pop();
            }
        }
    }

    reject_symlink_ancestors(&cur, None)?;
    Ok(cur)
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}
