//! Real `clang++` (`-S -emit-llvm`) and `rustc` (`--emit=llvm-ir`) extraction runner (#201).
//!
//! Enforces `x86_64-unknown-linux-gnu` target triple, pins compiler version and
//! binary SHA-256 digests, refuses symlinks or path traversal on source and
//! output paths, and stamps receipts as `evidence_kind = "llvm-ir-extraction-only"`
//! (artifact identity only — NEVER proof of preservation).

use contracts_schema::{
    atomic_write_text, canonical_json_sha256, read_regular_to_string, reject_symlink_ancestors,
    sha256_file, ProjectLanguage,
};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::error::ExecError;
use crate::llvm_ir::parser::{parse_llvm_ir, LlvmModule};

/// Required target triple for M2 executable assurance.
pub const REQUIRED_TARGET_TRIPLE: &str = "x86_64-unknown-linux-gnu";

/// Built-in C++23 validation fixture covering scalar conversion, slice lookup, and buffer append.
pub const CPP_VALIDATION_FIXTURE: &str = r#"#include <cstdint>
#include <cstddef>

struct SliceView {
    const uint8_t* ptr;
    size_t len;
};

struct ByteBuf {
    uint8_t* ptr;
    size_t len;
    size_t cap;
};

extern "C" uint64_t scalar_convert_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return static_cast<uint64_t>(s);
}

extern "C" int32_t slice_lookup(SliceView s, size_t idx) {
    if (idx < s.len) {
        return static_cast<int32_t>(s.ptr[idx]);
    }
    return -1;
}

extern "C" bool buf_append(ByteBuf* b, uint8_t val) {
    if (b->len < b->cap) {
        b->ptr[b->len] = val;
        b->len = b->len + 1;
        return true;
    }
    return false;
}
"#;

/// Built-in Rust validation fixture covering the same three scenarios.
pub const RUST_VALIDATION_FIXTURE: &str = r#"#[repr(C)]
pub struct ByteBuf {
    pub ptr: *mut u8,
    pub len: usize,
    pub cap: usize,
}

#[no_mangle]
pub extern "C" fn scalar_convert_add(a: u32, b: u32) -> u64 {
    a.wrapping_add(b) as u64
}

#[no_mangle]
pub extern "C" fn slice_lookup(ptr: *const u8, len: usize, idx: usize) -> i32 {
    if idx < len {
        unsafe { *ptr.add(idx) as i32 }
    } else {
        -1
    }
}

#[no_mangle]
pub extern "C" fn buf_append(b: &mut ByteBuf, val: u8) -> bool {
    if b.len < b.cap {
        unsafe { *b.ptr.add(b.len) = val; }
        b.len += 1;
        true
    } else {
        false
    }
}
"#;

/// Compiler build profile for LLVM IR / x86-64 extraction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BuildProfile {
    pub language: ProjectLanguage,
    pub profile_id: String,
    pub opt_level: u8,
    pub overflow_checks: bool,
    pub compiler_bin: PathBuf,
    pub flags: Vec<String>,
}

impl BuildProfile {
    /// Construct a standard C++23 (`dev`/`release`/`o3`) or Rust (`dev`/`release`) build profile.
    pub fn standard(
        language: ProjectLanguage,
        profile_id: &str,
        compiler_override: Option<PathBuf>,
    ) -> Result<Self, ExecError> {
        match language {
            ProjectLanguage::Cpp => {
                let compiler_bin = match compiler_override {
                    Some(p) => p,
                    None => discover_compiler("clang++")?,
                };
                let (opt_level, opt_flag) = match profile_id {
                    "dev" | "c++23-dev" | "debug" | "c++23-debug" => (0u8, "-O0"),
                    "release" | "c++23-release" => (2u8, "-O2"),
                    "o3" | "c++23-o3" => (3u8, "-O3"),
                    other => {
                        return Err(ExecError::Extraction(format!(
                            "unsupported C++ build profile `{other}`"
                        )));
                    }
                };
                Ok(Self {
                    language,
                    profile_id: profile_id.to_string(),
                    opt_level,
                    overflow_checks: false,
                    compiler_bin,
                    flags: vec![
                        "-std=c++23".to_string(),
                        "-target".to_string(),
                        REQUIRED_TARGET_TRIPLE.to_string(),
                        opt_flag.to_string(),
                        "-S".to_string(),
                        "-emit-llvm".to_string(),
                        "-fno-exceptions".to_string(),
                    ],
                })
            }
            ProjectLanguage::Rust => {
                let compiler_bin = match compiler_override {
                    Some(p) => p,
                    None => discover_compiler("rustc")?,
                };
                let (opt_level, overflow_checks, opt_flag) = match profile_id {
                    "dev" => (0u8, true, "opt-level=0"),
                    "release" => (2u8, false, "opt-level=2"),
                    other => {
                        return Err(ExecError::Extraction(format!(
                            "unsupported Rust build profile `{other}`"
                        )));
                    }
                };
                Ok(Self {
                    language,
                    profile_id: profile_id.to_string(),
                    opt_level,
                    overflow_checks,
                    compiler_bin,
                    flags: vec![
                        "--crate-type=lib".to_string(),
                        "--edition=2021".to_string(),
                        "--target".to_string(),
                        REQUIRED_TARGET_TRIPLE.to_string(),
                        "-C".to_string(),
                        opt_flag.to_string(),
                        "-C".to_string(),
                        format!(
                            "overflow-checks={}",
                            if overflow_checks { "on" } else { "off" }
                        ),
                        "--emit=llvm-ir".to_string(),
                    ],
                })
            }
        }
    }
}

/// Locate a compiler binary on `PATH` or standard container locations.
pub fn discover_compiler(name: &str) -> Result<PathBuf, ExecError> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join(name);
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
    }
    for fallback in [format!("/usr/local/bin/{name}"), format!("/usr/bin/{name}")] {
        let p = PathBuf::from(fallback);
        if p.is_file() {
            return Ok(p);
        }
    }
    Err(ExecError::Extraction(format!(
        "compiler `{name}` not found on PATH"
    )))
}

/// Pinned cryptographic identity of an invoked compiler binary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompilerIdentity {
    pub name: String,
    pub binary_path: String,
    pub binary_sha256: String,
    pub version_line: String,
}

/// Build a `Command` that executes the exact canonicalized `compiler.binary_path`
/// whose SHA-256 was pinned in `CompilerIdentity`, while preserving `argv[0]`
/// (`compiler.name`, e.g. `clang++` or `rustc`) for multicall binaries (`clang`, `rustup`).
pub fn compiler_command(compiler: &CompilerIdentity) -> Command {
    let mut cmd = Command::new(&compiler.binary_path);
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        if !compiler.name.is_empty() {
            cmd.arg0(&compiler.name);
        }
    }
    cmd
}

/// Probe compiler version and SHA-256 of the resolved binary.
pub fn probe_compiler_identity(compiler_bin: &Path) -> Result<CompilerIdentity, ExecError> {
    let resolved = std::fs::canonicalize(compiler_bin).map_err(|source| ExecError::Io {
        path: compiler_bin.to_path_buf(),
        source,
    })?;
    let binary_sha256 = sha256_file(&resolved)?;
    let name = compiler_bin
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("compiler")
        .to_string();
    let mut ver_cmd = Command::new(&resolved);
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        ver_cmd.arg0(&name);
    }
    let out = ver_cmd
        .arg("--version")
        .output()
        .map_err(|source| ExecError::Io {
            path: resolved.clone(),
            source,
        })?;
    if !out.status.success() {
        return Err(ExecError::Extraction(format!(
            "compiler `--version` failed for `{}` (exit={:?})",
            resolved.display(),
            out.status.code()
        )));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let version_line = stdout
        .lines()
        .find(|l| !l.trim().is_empty())
        .map(|l| l.trim().to_string())
        .unwrap_or_else(|| "unknown".to_string());
    let name = compiler_bin
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("compiler")
        .to_string();
    Ok(CompilerIdentity {
        name,
        binary_path: resolved.display().to_string(),
        binary_sha256,
        version_line,
    })
}

/// Cryptographically sealed LLVM IR extraction receipt.
///
/// Explicitly tagged `evidence_kind = "llvm-ir-extraction-only"` — extraction
/// proves artifact provenance only, NEVER semantic preservation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LlvmExtractionReceipt {
    pub evidence_kind: String,
    pub language: ProjectLanguage,
    pub profile_id: String,
    pub opt_level: u8,
    pub overflow_checks: bool,
    pub compiler: CompilerIdentity,
    pub flags: Vec<String>,
    pub source_path: String,
    pub source_sha256: String,
    pub llvm_ir_path: String,
    pub llvm_ir_sha256: String,
    pub canonical_module_sha256: String,
    pub target_triple: String,
    pub target_datalayout: String,
    pub receipt_fingerprint: String,
}

#[derive(Serialize)]
struct ReceiptSeal<'a> {
    canonical_module_sha256: &'a str,
    compiler: &'a CompilerIdentity,
    evidence_kind: &'a str,
    flags: &'a [String],
    language: ProjectLanguage,
    llvm_ir_path: &'a str,
    llvm_ir_sha256: &'a str,
    opt_level: u8,
    overflow_checks: bool,
    profile_id: &'a str,
    source_path: &'a str,
    source_sha256: &'a str,
    target_datalayout: &'a str,
    target_triple: &'a str,
}

impl LlvmExtractionReceipt {
    pub fn compute_fingerprint(&self) -> Result<String, ExecError> {
        let seal = ReceiptSeal {
            canonical_module_sha256: &self.canonical_module_sha256,
            compiler: &self.compiler,
            evidence_kind: &self.evidence_kind,
            flags: &self.flags,
            language: self.language,
            llvm_ir_path: &self.llvm_ir_path,
            llvm_ir_sha256: &self.llvm_ir_sha256,
            opt_level: self.opt_level,
            overflow_checks: self.overflow_checks,
            profile_id: &self.profile_id,
            source_path: &self.source_path,
            source_sha256: &self.source_sha256,
            target_datalayout: &self.target_datalayout,
            target_triple: &self.target_triple,
        };
        Ok(canonical_json_sha256(&seal)?)
    }

    pub fn verify_integrity(&self) -> Result<(), ExecError> {
        if self.evidence_kind != "llvm-ir-extraction-only" {
            return Err(ExecError::ReceiptIntegrity(format!(
                "invalid extraction receipt evidence_kind `{}`",
                self.evidence_kind
            )));
        }
        if self.target_triple != REQUIRED_TARGET_TRIPLE {
            return Err(ExecError::ReceiptIntegrity(format!(
                "extraction target triple `{}` != required `{REQUIRED_TARGET_TRIPLE}`",
                self.target_triple
            )));
        }
        let expected = self.compute_fingerprint()?;
        if self.receipt_fingerprint != expected {
            return Err(ExecError::ReceiptIntegrity(format!(
                "extraction receipt_fingerprint mismatch: expected `{expected}`, got `{}`",
                self.receipt_fingerprint
            )));
        }
        Ok(())
    }
}

/// Result of compiling a C++23 or Rust file to LLVM IR.
#[derive(Debug, Clone)]
pub struct LlvmExtractionOutput {
    pub llvm_ir_text: String,
    pub module: LlvmModule,
    pub receipt: LlvmExtractionReceipt,
}

/// Compile a real C++23 or Rust source file to textual LLVM IR (`.ll`) with full receipt.
///
/// Rejects symlinked source/output paths, enforces `x86_64-unknown-linux-gnu` target triple,
/// and parses the emitted LLVM IR immediately.
pub fn extract_llvm_ir(
    source_path: &Path,
    output_ll_path: &Path,
    profile: &BuildProfile,
    extra_flags: &[String],
) -> Result<LlvmExtractionOutput, ExecError> {
    reject_symlink_ancestors(source_path, None)?;
    reject_symlink_ancestors(output_ll_path, None)?;

    let source_sha256 = sha256_file(source_path)?;
    if let Some(parent) = output_ll_path.parent() {
        std::fs::create_dir_all(parent).map_err(|source| ExecError::Io {
            path: parent.to_path_buf(),
            source,
        })?;
        reject_symlink_ancestors(parent, None)?;
    }

    for flag in extra_flags {
        if flag.starts_with("-O")
            || flag == "-target"
            || flag == "--target"
            || flag.starts_with("--target=")
            || flag.starts_with("-target=")
            || flag.starts_with("opt-level=")
            || flag.starts_with("-Copt-level=")
        {
            return Err(ExecError::Extraction(format!(
                "extra_flags cannot override profile optimization or target triple (`{flag}`)"
            )));
        }
    }

    let compiler = probe_compiler_identity(&profile.compiler_bin)?;
    let mut all_flags = profile.flags.clone();
    all_flags.extend(extra_flags.iter().cloned());

    let mut cmd = compiler_command(&compiler);
    cmd.args(&all_flags)
        .arg(source_path)
        .arg("-o")
        .arg(output_ll_path);

    let out = cmd.output().map_err(|source| ExecError::Io {
        path: PathBuf::from(&compiler.binary_path),
        source,
    })?;
    if !out.status.success() {
        return Err(ExecError::Extraction(format!(
            "compiler `{}` failed (exit={:?}): {}",
            profile.compiler_bin.display(),
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }

    let llvm_ir_text = read_regular_to_string(output_ll_path)?;
    let module = parse_llvm_ir(&llvm_ir_text)?;

    let triple = module.target_triple.clone().ok_or_else(|| {
        ExecError::Extraction("emitted LLVM IR missing `target triple`".to_string())
    })?;
    if triple != REQUIRED_TARGET_TRIPLE {
        return Err(ExecError::Extraction(format!(
            "emitted LLVM IR target triple `{triple}` != required `{REQUIRED_TARGET_TRIPLE}`"
        )));
    }
    let target_datalayout = module.target_datalayout.clone().ok_or_else(|| {
        ExecError::Extraction("emitted LLVM IR missing `target datalayout`".to_string())
    })?;
    let canonical_module_sha256 = module.canonical_digest()?;

    let mut receipt = LlvmExtractionReceipt {
        evidence_kind: "llvm-ir-extraction-only".to_string(),
        language: profile.language,
        profile_id: profile.profile_id.clone(),
        opt_level: profile.opt_level,
        overflow_checks: profile.overflow_checks,
        compiler,
        flags: all_flags,
        source_path: source_path.display().to_string(),
        source_sha256,
        llvm_ir_path: output_ll_path.display().to_string(),
        llvm_ir_sha256: module.raw_sha256.clone(),
        canonical_module_sha256,
        target_triple: triple,
        target_datalayout,
        receipt_fingerprint: String::new(),
    };
    receipt.receipt_fingerprint = receipt.compute_fingerprint()?;

    Ok(LlvmExtractionOutput {
        llvm_ir_text,
        module,
        receipt,
    })
}

/// Write and compile the built-in C++23 or Rust validation fixture for a profile.
pub fn extract_validation_fixture(
    work_dir: &Path,
    language: ProjectLanguage,
    profile_id: &str,
    compiler_override: Option<PathBuf>,
) -> Result<LlvmExtractionOutput, ExecError> {
    reject_symlink_ancestors(work_dir, None)?;
    std::fs::create_dir_all(work_dir).map_err(|source| ExecError::Io {
        path: work_dir.to_path_buf(),
        source,
    })?;
    let profile = BuildProfile::standard(language, profile_id, compiler_override)?;
    let (ext, body) = match language {
        ProjectLanguage::Cpp => ("cpp", CPP_VALIDATION_FIXTURE),
        ProjectLanguage::Rust => ("rs", RUST_VALIDATION_FIXTURE),
    };
    let src_path = work_dir.join(format!("m2_fixture_{profile_id}.{ext}"));
    let ll_path = work_dir.join(format!("m2_fixture_{language}_{profile_id}.ll"));
    atomic_write_text(&src_path, body)?;
    extract_llvm_ir(&src_path, &ll_path, &profile, &[])
}
