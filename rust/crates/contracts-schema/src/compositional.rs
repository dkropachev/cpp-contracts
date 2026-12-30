//! Compositional cross-repository FFI proof bundle types, canonical C/C++ ABI
//! signature normalization, ELF/archive artifact inspection, and sealed
//! `DependencyImportReceipt` validation (`#596`).

use serde::{Deserialize, Serialize};
use std::path::Path;

use crate::canonical::{canonical_json_sha256, is_valid_sha256_hex};
use crate::error::SchemaError;
use crate::fs_safe::is_normalized_relpath;
use crate::status::{ProgressRecord, ProofStatus};

/// Schema version for sealed dependency import receipts.
pub const DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for sealed dependency import receipts.
pub const DEPENDENCY_IMPORT_RECEIPT_KIND: &str = "contracts-dependency-import-receipt";

/// Public C/C++ ABI symbol exported from a verified compositional proof bundle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExportedAbiSymbol {
    pub symbol_name: String,
    /// ABI linkage: `"C"` or `"C++"`.
    pub linkage: String,
    /// Canonical return + parameter signature (e.g. `"int(const unsigned char*, unsigned long)"`).
    pub signature: String,
    pub verdict: ProofStatus,
    #[serde(default)]
    pub requires: Vec<String>,
    #[serde(default)]
    pub ensures: Vec<String>,
    pub source_file: String,
    pub source_sha256: String,
    pub antt_receipt_sha256: String,
    #[serde(default)]
    pub residual_boundary_ids: Vec<String>,
}

impl ExportedAbiSymbol {
    /// Validate all structural, cryptographic, and soundness invariants fail-closed.
    ///
    /// - Rejects invalid/missing digests or AnTT receipts.
    /// - Rejects unverified/non-implemented verdicts (`Unproved`, `Unsupported`,
    ///   `Violated`, `ToolError`, `NonCallable`, `InterfaceContract`, `AssumedBoundary`).
    /// - Enforces `#219` boundary non-promotion: `Proved` cannot carry residual boundaries.
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.symbol_name.trim().is_empty() || self.symbol_name.contains('\0') {
            return Err(SchemaError::Validation(
                "abi_exports.symbol_name must be non-empty and contain no NUL bytes".to_string(),
            ));
        }
        if !matches!(self.linkage.as_str(), "C" | "C++") {
            return Err(SchemaError::Validation(format!(
                "abi_exports `{}` has unsupported linkage {:?} (expected \"C\" or \"C++\")",
                self.symbol_name, self.linkage
            )));
        }
        canonicalize_abi_signature(&self.signature).map_err(|e| {
            SchemaError::Validation(format!(
                "abi_exports `{}` has invalid ABI signature {:?}: {e}",
                self.symbol_name, self.signature
            ))
        })?;
        match self.verdict {
            ProofStatus::Proved | ProofStatus::Conditional => {}
            other => {
                return Err(SchemaError::Validation(format!(
                    "abi_exports `{}` has non-importable verdict `{other}`; only `proved` or `conditional` verified symbols may be imported",
                    self.symbol_name
                )));
            }
        }
        if self.verdict == ProofStatus::Proved && !self.residual_boundary_ids.is_empty() {
            return Err(SchemaError::Validation(format!(
                "abi_exports `{}` claims unconditional `proved` despite {} residual boundary ID(s)",
                self.symbol_name,
                self.residual_boundary_ids.len()
            )));
        }
        if !is_normalized_relpath(&self.source_file) {
            return Err(SchemaError::Validation(format!(
                "abi_exports `{}` source_file `{}` must be a normalized relative path",
                self.symbol_name, self.source_file
            )));
        }
        if !is_valid_sha256_hex(&self.source_sha256) {
            return Err(SchemaError::Validation(format!(
                "abi_exports `{}` source_sha256 `{}` is not a valid 64-hex SHA-256",
                self.symbol_name, self.source_sha256
            )));
        }
        if !is_valid_sha256_hex(&self.antt_receipt_sha256) {
            return Err(SchemaError::Validation(format!(
                "abi_exports `{}` antt_receipt_sha256 `{}` is not a valid 64-hex SHA-256",
                self.symbol_name, self.antt_receipt_sha256
            )));
        }
        for (label, list) in [
            ("requires", &self.requires),
            ("ensures", &self.ensures),
            ("residual_boundary_ids", &self.residual_boundary_ids),
        ] {
            if list
                .iter()
                .any(|s| s.trim().is_empty() || s.contains('\0'))
            {
                return Err(SchemaError::Validation(format!(
                    "abi_exports `{}`.{label} must not contain empty or NUL-containing entries",
                    self.symbol_name
                )));
            }
        }
        Ok(())
    }

    /// Return the canonicalized ABI signature for exact compatibility checks.
    pub fn canonical_signature(&self) -> Result<String, SchemaError> {
        canonicalize_abi_signature(&self.signature)
    }

    /// Derive the composed verdict visible to a downstream caller:
    /// - `Conditional` whenever any residual boundary exists or the exported verdict is `Conditional`.
    /// - `Proved` strictly when exported verdict is `Proved` and `residual_boundary_ids` is empty.
    pub fn composed_verdict(&self) -> Result<ProofStatus, SchemaError> {
        self.validate()?;
        if !self.residual_boundary_ids.is_empty() || self.verdict == ProofStatus::Conditional {
            Ok(ProofStatus::Conditional)
        } else {
            Ok(ProofStatus::Proved)
        }
    }
}

/// Pinned compiled library artifact (`.a`, `.so`, or `.o`) inside a compositional proof bundle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedLibraryArtifact {
    pub name: String,
    pub path: String,
    /// 64-hex lowercase SHA-256 digest of the compiled `.a`/`.so`/`.o` bytes.
    pub elf_sha256: String,
    pub arch: String,
}

impl PinnedLibraryArtifact {
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.name.trim().is_empty() || self.name.contains('\0') {
            return Err(SchemaError::Validation(
                "library_artifacts.name must be non-empty and contain no NUL bytes".to_string(),
            ));
        }
        if self.path.trim().is_empty() || self.path.contains('\0') {
            return Err(SchemaError::Validation(format!(
                "library_artifacts `{}` path must be non-empty and contain no NUL bytes",
                self.name
            )));
        }
        if Path::new(&self.path)
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            return Err(SchemaError::Validation(format!(
                "library_artifacts `{}` path `{}` must not contain `..` traversal",
                self.name, self.path
            )));
        }
        if !is_valid_sha256_hex(&self.elf_sha256) {
            return Err(SchemaError::Validation(format!(
                "library_artifacts `{}` elf_sha256 `{}` is not a valid 64-hex SHA-256",
                self.name, self.elf_sha256
            )));
        }
        if self.arch.trim().is_empty() || self.arch.contains('\0') {
            return Err(SchemaError::Validation(format!(
                "library_artifacts `{}` arch must be non-empty",
                self.name
            )));
        }
        Ok(())
    }
}

/// Verified external dependency entry declared under `[[verified_dependencies]]`
/// in `contracts/cpp-project.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerifiedDependencySpec {
    pub name: String,
    pub bundle_path: String,
    pub bundle_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub library_path: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub library_elf_sha256: Option<String>,
}

impl VerifiedDependencySpec {
    pub fn validate(&self) -> Result<(), SchemaError> {
        if self.name.trim().is_empty() || self.name.contains('\0') {
            return Err(SchemaError::Validation(
                "verified_dependencies.name must be non-empty".to_string(),
            ));
        }
        if !is_normalized_relpath(&self.bundle_path) {
            return Err(SchemaError::Validation(format!(
                "verified_dependencies `{}` bundle_path `{}` must be a normalized relative POSIX path",
                self.name, self.bundle_path
            )));
        }
        if !is_valid_sha256_hex(&self.bundle_sha256) {
            return Err(SchemaError::Validation(format!(
                "verified_dependencies `{}` bundle_sha256 `{}` is not a valid 64-hex SHA-256",
                self.name, self.bundle_sha256
            )));
        }
        match (&self.library_path, &self.library_elf_sha256) {
            (Some(lp), Some(sha)) => {
                if lp.trim().is_empty() || lp.contains('\0') {
                    return Err(SchemaError::Validation(format!(
                        "verified_dependencies `{}` library_path must be non-empty",
                        self.name
                    )));
                }
                if Path::new(lp)
                    .components()
                    .any(|c| matches!(c, std::path::Component::ParentDir))
                {
                    return Err(SchemaError::Validation(format!(
                        "verified_dependencies `{}` library_path `{lp}` must not contain `..` traversal",
                        self.name
                    )));
                }
                if !is_valid_sha256_hex(sha) {
                    return Err(SchemaError::Validation(format!(
                        "verified_dependencies `{}` library_elf_sha256 `{sha}` is not a valid 64-hex SHA-256",
                        self.name
                    )));
                }
            }
            (Some(_), None) | (None, Some(_)) => {
                return Err(SchemaError::Validation(format!(
                    "verified_dependencies `{}` must specify both `library_path` and `library_elf_sha256` together (or omit both)",
                    self.name
                )));
            }
            (None, None) => {}
        }
        Ok(())
    }
}

/// Verified library record embedded in a sealed `DependencyImportReceipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerifiedLibraryReceipt {
    pub name: String,
    pub path: String,
    pub elf_sha256: String,
    pub arch: String,
    pub live_verified: bool,
}

/// Verified imported ABI symbol record embedded in a sealed `DependencyImportReceipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ImportedAbiSymbol {
    pub symbol_name: String,
    pub linkage: String,
    pub signature: String,
    pub canonical_signature: String,
    pub exported_verdict: ProofStatus,
    pub composed_verdict: ProofStatus,
    #[serde(default)]
    pub requires: Vec<String>,
    #[serde(default)]
    pub ensures: Vec<String>,
    pub source_file: String,
    pub source_sha256: String,
    pub antt_receipt_sha256: String,
    #[serde(default)]
    pub residual_boundary_ids: Vec<String>,
}

/// Cryptographically sealed receipt emitted by `contracts bundle import`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DependencyImportReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub bundle_path: String,
    pub bundle_sha256: String,
    pub imported_at: String,
    pub overall_verdict: ProofStatus,
    pub unconditional_proved: bool,
    pub progress: ProgressRecord,
    pub verified_symbols: Vec<ImportedAbiSymbol>,
    pub verified_libraries: Vec<VerifiedLibraryReceipt>,
    pub residual_boundary_ids: Vec<String>,
    pub receipt_sha256: String,
}

#[derive(Serialize)]
struct DependencyImportReceiptBody<'a> {
    bundle_path: &'a str,
    bundle_sha256: &'a str,
    imported_at: &'a str,
    kind: &'a str,
    overall_verdict: ProofStatus,
    progress: &'a ProgressRecord,
    residual_boundary_ids: &'a [String],
    schema_version: u32,
    unconditional_proved: bool,
    verified_libraries: &'a [VerifiedLibraryReceipt],
    verified_symbols: &'a [ImportedAbiSymbol],
}

impl DependencyImportReceipt {
    /// Compute canonical SHA-256 over all receipt fields excluding `receipt_sha256`.
    pub fn compute_receipt_sha256(&self) -> Result<String, SchemaError> {
        canonical_json_sha256(&DependencyImportReceiptBody {
            bundle_path: &self.bundle_path,
            bundle_sha256: &self.bundle_sha256,
            imported_at: &self.imported_at,
            kind: &self.kind,
            overall_verdict: self.overall_verdict,
            progress: &self.progress,
            residual_boundary_ids: &self.residual_boundary_ids,
            schema_version: self.schema_version,
            unconditional_proved: self.unconditional_proved,
            verified_libraries: &self.verified_libraries,
            verified_symbols: &self.verified_symbols,
        })
    }

    /// Deterministically sort/dedup lists and seal `receipt_sha256`.
    pub fn seal(&mut self) -> Result<(), SchemaError> {
        self.verified_symbols
            .sort_by(|a, b| (&a.symbol_name, &a.linkage).cmp(&(&b.symbol_name, &b.linkage)));
        for sym in &mut self.verified_symbols {
            sym.residual_boundary_ids.sort();
            sym.residual_boundary_ids.dedup();
        }
        self.verified_libraries
            .sort_by(|a, b| (&a.name, &a.path).cmp(&(&b.name, &b.path)));
        self.residual_boundary_ids.sort();
        self.residual_boundary_ids.dedup();
        self.receipt_sha256 = self.compute_receipt_sha256()?;
        Ok(())
    }

    /// Re-verify receipt cryptographic digest and soundness invariants fail-closed.
    pub fn verify_integrity(&self) -> Result<(), SchemaError> {
        if self.schema_version != DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION {
            return Err(SchemaError::Validation(format!(
                "unsupported DependencyImportReceipt schema_version {} (expected {DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        if self.kind != DEPENDENCY_IMPORT_RECEIPT_KIND {
            return Err(SchemaError::Validation(format!(
                "unsupported DependencyImportReceipt kind {:?} (expected {DEPENDENCY_IMPORT_RECEIPT_KIND:?})",
                self.kind
            )));
        }
        if !is_valid_sha256_hex(&self.bundle_sha256) {
            return Err(SchemaError::Validation(
                "DependencyImportReceipt.bundle_sha256 is not a valid 64-hex SHA-256".to_string(),
            ));
        }
        if !is_valid_sha256_hex(&self.receipt_sha256) {
            return Err(SchemaError::Validation(
                "DependencyImportReceipt.receipt_sha256 is not a valid 64-hex SHA-256".to_string(),
            ));
        }
        let expected = self.compute_receipt_sha256()?;
        if self.receipt_sha256 != expected {
            return Err(SchemaError::Validation(format!(
                "tampered DependencyImportReceipt: receipt_sha256 `{}` != recomputed `{expected}`",
                self.receipt_sha256
            )));
        }
        self.progress.validate()?;
        if self.progress.outcome == ProofStatus::Proved {
            return Err(SchemaError::Validation(
                "DependencyImportReceipt.progress.outcome cannot claim unconditional `proved`"
                    .to_string(),
            ));
        }
        if self.verified_symbols.is_empty() {
            return Err(SchemaError::Validation(
                "DependencyImportReceipt must contain at least one verified ABI symbol".to_string(),
            ));
        }
        for sym in &self.verified_symbols {
            if !matches!(
                sym.composed_verdict,
                ProofStatus::Proved | ProofStatus::Conditional
            ) {
                return Err(SchemaError::Validation(format!(
                    "imported symbol `{}` has non-verified composed_verdict `{}`",
                    sym.symbol_name, sym.composed_verdict
                )));
            }
            if !is_valid_sha256_hex(&sym.source_sha256)
                || !is_valid_sha256_hex(&sym.antt_receipt_sha256)
            {
                return Err(SchemaError::Validation(format!(
                    "imported symbol `{}` has invalid source/AnTT digest",
                    sym.symbol_name
                )));
            }
            for bid in &sym.residual_boundary_ids {
                if !self.residual_boundary_ids.contains(bid) {
                    return Err(SchemaError::Validation(format!(
                        "silent residual boundary drop detected: symbol `{}` boundary `{bid}` missing from receipt residual_boundary_ids",
                        sym.symbol_name
                    )));
                }
            }
        }
        let any_cond = self
            .verified_symbols
            .iter()
            .any(|s| s.composed_verdict == ProofStatus::Conditional);
        if (!self.residual_boundary_ids.is_empty() || any_cond)
            && (self.unconditional_proved || self.overall_verdict == ProofStatus::Proved)
        {
            return Err(SchemaError::Validation(
                "DependencyImportReceipt cannot claim `unconditional_proved` or `proved` while residual boundaries or conditional symbols exist"
                    .to_string(),
            ));
        }
        Ok(())
    }
}

/// Canonicalize a C/C++ ABI function signature (`<ret>(<param1>, <param2>, ...)`)
/// so equivalent formatting across Clang C11 and C++ `extern "C"` declarations
/// compares equal without ever equating distinct types or arities.
///
/// Normalization rules:
/// - Validates balanced parentheses and non-empty return type.
/// - Collapses whitespace and standardizes `*`/`&` spacing.
/// - Strips C99 `restrict` / `__restrict` / `__restrict__` qualifiers (ABI-neutral).
/// - Normalizes single `(void)` parameter list to `()` so C `int(void)` matches C++ `int()`.
/// - Normalizes simple postfix `T const*` to `const T*`.
pub fn canonicalize_abi_signature(sig: &str) -> Result<String, SchemaError> {
    let trimmed = sig.trim();
    if trimmed.is_empty() || trimmed.contains('\0') {
        return Err(SchemaError::Validation(
            "ABI signature must be non-empty".to_string(),
        ));
    }

    // Locate the parameter list `(...)` matching the final `)` (allowing optional trailing qualifiers like `noexcept`).
    let open_idx = trimmed.find('(').ok_or_else(|| {
        SchemaError::Validation(format!(
            "ABI signature `{trimmed}` missing parameter list `(`"
        ))
    })?;
    let mut depth = 0usize;
    let mut close_idx = None;
    for (idx, ch) in trimmed[open_idx..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                if depth == 0 {
                    return Err(SchemaError::Validation(format!(
                        "ABI signature `{trimmed}` has unbalanced `)`"
                    )));
                }
                depth -= 1;
                if depth == 0 {
                    close_idx = Some(open_idx + idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let close_idx = close_idx.ok_or_else(|| {
        SchemaError::Validation(format!(
            "ABI signature `{trimmed}` has unclosed `(`"
        ))
    })?;

    let ret_raw = trimmed[..open_idx].trim();
    if ret_raw.is_empty() {
        return Err(SchemaError::Validation(format!(
            "ABI signature `{trimmed}` missing return type"
        )));
    }
    let params_raw = trimmed[open_idx + 1..close_idx].trim();
    let suffix_raw = trimmed[close_idx + 1..].trim();

    let ret_norm = normalize_abi_type(ret_raw)?;

    let params_norm = if params_raw.is_empty() {
        Vec::new()
    } else {
        let parts = split_top_level_commas(params_raw)?;
        if parts.len() == 1 && normalize_abi_type(&parts[0])? == "void" {
            Vec::new()
        } else {
            let mut out = Vec::with_capacity(parts.len());
            for p in parts {
                out.push(normalize_abi_type(&p)?);
            }
            out
        }
    };

    // Strip C++ `noexcept` trailing qualifier for C ABI compatibility if present, preserve `const`/`volatile`/`&`/`&&` method qualifiers.
    let suffix_norm = normalize_abi_suffix(suffix_raw);
    if suffix_norm.is_empty() {
        Ok(format!("{ret_norm}({})", params_norm.join(",")))
    } else {
        Ok(format!(
            "{ret_norm}({}) {suffix_norm}",
            params_norm.join(",")
        ))
    }
}

/// Compare two ABI signatures for exact canonical compatibility.
pub fn abi_signatures_compatible(caller_sig: &str, callee_sig: &str) -> Result<bool, SchemaError> {
    Ok(canonicalize_abi_signature(caller_sig)? == canonicalize_abi_signature(callee_sig)?)
}

fn split_top_level_commas(s: &str) -> Result<Vec<String>, SchemaError> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut paren = 0usize;
    let mut angle = 0usize;
    let mut bracket = 0usize;
    for ch in s.chars() {
        match ch {
            '(' => {
                paren += 1;
                cur.push(ch);
            }
            ')' => {
                if paren == 0 {
                    return Err(SchemaError::Validation("unbalanced `)` in parameter list".into()));
                }
                paren -= 1;
                cur.push(ch);
            }
            '<' => {
                angle += 1;
                cur.push(ch);
            }
            '>' => {
                angle = angle.saturating_sub(1);
                cur.push(ch);
            }
            '[' => {
                bracket += 1;
                cur.push(ch);
            }
            ']' => {
                if bracket == 0 {
                    return Err(SchemaError::Validation("unbalanced `]` in parameter list".into()));
                }
                bracket -= 1;
                cur.push(ch);
            }
            ',' if paren == 0 && angle == 0 && bracket == 0 => {
                let t = cur.trim();
                if t.is_empty() {
                    return Err(SchemaError::Validation("empty parameter in ABI signature".into()));
                }
                parts.push(t.to_string());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if paren != 0 || bracket != 0 {
        return Err(SchemaError::Validation("unbalanced brackets/parens in parameter list".into()));
    }
    let tail = cur.trim();
    if tail.is_empty() {
        return Err(SchemaError::Validation("trailing comma in ABI signature".into()));
    }
    parts.push(tail.to_string());
    Ok(parts)
}

fn tokenize_abi_type(raw: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut cur = String::new();
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        if ch.is_whitespace() {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
            i += 1;
        } else if ch == ':' && i + 1 < chars.len() && chars[i + 1] == ':' {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
            tokens.push("::".to_string());
            i += 2;
        } else if ch == '&' && i + 1 < chars.len() && chars[i + 1] == '&' {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
            tokens.push("&&".to_string());
            i += 2;
        } else if ch == '.' && i + 2 < chars.len() && chars[i + 1] == '.' && chars[i + 2] == '.' {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
            tokens.push("...".to_string());
            i += 3;
        } else if matches!(ch, '*' | '&' | '(' | ')' | '[' | ']' | '<' | '>' | ',') {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
            tokens.push(ch.to_string());
            i += 1;
        } else {
            cur.push(ch);
            i += 1;
        }
    }
    if !cur.is_empty() {
        tokens.push(cur);
    }
    tokens
}

fn normalize_abi_type(raw: &str) -> Result<String, SchemaError> {
    let mut tokens: Vec<String> = tokenize_abi_type(raw)
        .into_iter()
        .filter(|t| !matches!(t.as_str(), "restrict" | "__restrict" | "__restrict__"))
        .collect();
    if tokens.is_empty() {
        return Err(SchemaError::Validation("empty type in ABI signature".into()));
    }

    // Normalize simple east-const before pointer/ref (e.g. `unsigned char const *` -> `const unsigned char *`)
    // when `const` appears immediately before `*`/`&`/`&&` or at the end of a non-pointer type,
    // without moving a top-level pointer const (`int * const`).
    if let Some(first_ptr_or_end) = tokens
        .iter()
        .position(|t| matches!(t.as_str(), "*" | "&" | "&&" | "(" | "["))
        .or(Some(tokens.len()))
    {
        if first_ptr_or_end >= 2
            && tokens[first_ptr_or_end - 1] == "const"
            && tokens[0] != "const"
        {
            tokens.remove(first_ptr_or_end - 1);
            tokens.insert(0, "const".to_string());
        }
    }

    let mut out = String::new();
    for (idx, tok) in tokens.iter().enumerate() {
        let prev = idx.checked_sub(1).map(|p| tokens[p].as_str());
        let needs_space = match (prev, tok.as_str()) {
            (None, _) => false,
            (_, "*" | "&" | "&&" | "," | ")" | "]" | ">" | "::" | "[") => false,
            (Some("(" | "[" | "<" | "::"), _) => false,
            (Some("*" | "&" | "&&"), _) => tok.as_str() != "*",
            (Some(","), _) => false,
            _ => true,
        };
        if needs_space {
            out.push(' ');
        }
        out.push_str(tok);
    }
    Ok(out)
}

fn normalize_abi_suffix(raw: &str) -> String {
    let tokens = tokenize_abi_type(raw);
    let mut out = Vec::new();
    let mut skip_paren = false;
    let mut depth = 0usize;
    for tok in tokens {
        if skip_paren {
            if tok == "(" {
                depth += 1;
            } else if tok == ")" {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    skip_paren = false;
                }
            }
            continue;
        }
        if tok == "noexcept" {
            // Skip optional `noexcept(...)` for ABI matching; `noexcept` is not part of C ABI.
            continue;
        }
        if tok == "(" && out.is_empty() {
            skip_paren = true;
            depth = 1;
            continue;
        }
        out.push(tok);
    }
    out.join(" ")
}

/// Inspect raw bytes of a compiled `.o`, `.so`, or `.a` library artifact fail-closed.
///
/// Accepts:
/// - ELF binaries/objects/shared libraries (`\x7fELF`), returning the real ELF
///   machine architecture (`x86_64`, `aarch64`, `riscv64`, `x86`, `arm`, or `elf-unknown`).
/// - Unix static archives (`!<arch>\n`), scanning member headers for the first
///   embedded ELF object to determine architecture (or `"archive"` if no ELF member).
///
/// Rejects arbitrary non-ELF / non-archive files fail-closed!
pub fn inspect_library_artifact_bytes(bytes: &[u8]) -> Result<&'static str, SchemaError> {
    if bytes.len() >= 20 && &bytes[0..4] == b"\x7fELF" {
        return Ok(elf_machine_arch(bytes));
    }
    if bytes.len() >= 8 && &bytes[0..8] == b"!<arch>\n" {
        // Scan ar members (60-byte ASCII headers) for the first ELF member.
        let mut offset = 8usize;
        while offset + 60 <= bytes.len() {
            let hdr = &bytes[offset..offset + 60];
            if &hdr[58..60] != b"`\n" {
                break;
            }
            let size_str = std::str::from_utf8(&hdr[48..58]).unwrap_or("").trim();
            let Ok(size) = size_str.parse::<usize>() else {
                break;
            };
            let data_start = offset + 60;
            let Some(data_end) = data_start.checked_add(size) else {
                break;
            };
            if data_end > bytes.len() {
                break;
            }
            let member = &bytes[data_start..data_end];
            if member.len() >= 20 && &member[0..4] == b"\x7fELF" {
                return Ok(elf_machine_arch(member));
            }
            offset = data_end + (size % 2);
        }
        return Ok("archive");
    }
    Err(SchemaError::Validation(
        "library artifact is neither a valid ELF object/shared library (`\\x7fELF`) nor a Unix static archive (`!<arch>\\n`)"
            .to_string(),
    ))
}

fn elf_machine_arch(elf: &[u8]) -> &'static str {
    let little_endian = elf[5] != 2;
    let e_machine = if little_endian {
        u16::from_le_bytes([elf[18], elf[19]])
    } else {
        u16::from_be_bytes([elf[18], elf[19]])
    };
    match e_machine {
        3 => "x86",
        40 => "arm",
        62 => "x86_64",
        183 => "aarch64",
        243 => "riscv64",
        _ => "elf-unknown",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_hex(ch: char) -> String {
        std::iter::repeat_n(ch, 64).collect()
    }

    #[test]
    fn canonicalize_abi_signature_matches_equivalent_c_and_cpp_spellings() {
        assert_eq!(
            canonicalize_abi_signature(
                "int (const unsigned char *restrict, unsigned long, unsigned char *restrict, unsigned long)"
            )
            .unwrap(),
            canonicalize_abi_signature(
                "int(unsigned char const*, unsigned long, unsigned char*, unsigned long)"
            )
            .unwrap()
        );
        assert_eq!(
            canonicalize_abi_signature("int (void)").unwrap(),
            canonicalize_abi_signature("int()").unwrap()
        );
        assert_ne!(
            canonicalize_abi_signature("int(int)").unwrap(),
            canonicalize_abi_signature("int(long)").unwrap()
        );
        assert_ne!(
            canonicalize_abi_signature("int(int)").unwrap(),
            canonicalize_abi_signature("int(int, int)").unwrap()
        );
        assert_ne!(
            canonicalize_abi_signature("int(const unsigned char*)").unwrap(),
            canonicalize_abi_signature("int(unsigned char*)").unwrap()
        );
        assert!(canonicalize_abi_signature("not_a_signature").is_err());
    }

    #[test]
    fn exported_abi_symbol_rejects_unproved_and_boundary_promotion() {
        let mut sym = ExportedAbiSymbol {
            symbol_name: "codec_encode".into(),
            linkage: "C".into(),
            signature: "int(const unsigned char*, unsigned long)".into(),
            verdict: ProofStatus::Proved,
            requires: vec!["src != nullptr".into()],
            ensures: vec!["result >= 0".into()],
            source_file: "src/codec.c".into(),
            source_sha256: valid_hex('a'),
            antt_receipt_sha256: valid_hex('b'),
            residual_boundary_ids: Vec::new(),
        };
        assert_eq!(sym.composed_verdict().unwrap(), ProofStatus::Proved);

        for bad in [
            ProofStatus::Unproved,
            ProofStatus::Unsupported,
            ProofStatus::Violated,
            ProofStatus::ToolError,
            ProofStatus::AssumedBoundary,
        ] {
            let mut s = sym.clone();
            s.verdict = bad;
            assert!(s.validate().is_err(), "must reject {bad}");
        }

        // Proved + residual boundary must fail closed!
        sym.residual_boundary_ids = vec!["compiler/unchecked-codegen".into()];
        assert!(sym.validate().is_err());

        // Conditional + residual boundary succeeds and stays Conditional.
        sym.verdict = ProofStatus::Conditional;
        assert_eq!(sym.composed_verdict().unwrap(), ProofStatus::Conditional);
    }

    #[test]
    fn inspect_library_artifact_detects_elf_and_archive_and_rejects_garbage() {
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[5] = 1; // little endian
        elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // x86_64
        assert_eq!(inspect_library_artifact_bytes(&elf).unwrap(), "x86_64");

        // Minimal ar archive containing that ELF object.
        let mut ar = b"!<arch>\n".to_vec();
        let mut hdr = [b' '; 60];
        hdr[0..7].copy_from_slice(b"test.o/");
        let size_s = format!("{}", elf.len());
        hdr[48..48 + size_s.len()].copy_from_slice(size_s.as_bytes());
        hdr[58..60].copy_from_slice(b"`\n");
        ar.extend_from_slice(&hdr);
        ar.extend_from_slice(&elf);
        assert_eq!(inspect_library_artifact_bytes(&ar).unwrap(), "x86_64");

        assert!(inspect_library_artifact_bytes(b"not an elf or archive").is_err());
    }

    #[test]
    fn dependency_import_receipt_seal_and_tamper_detection() {
        let mut receipt = DependencyImportReceipt {
            schema_version: DEPENDENCY_IMPORT_RECEIPT_SCHEMA_VERSION,
            kind: DEPENDENCY_IMPORT_RECEIPT_KIND.into(),
            bundle_path: "bundles/libcodec".into(),
            bundle_sha256: valid_hex('1'),
            imported_at: "2026-12-30T00:00:00Z".into(),
            overall_verdict: ProofStatus::Conditional,
            unconditional_proved: false,
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: vec!["safety never discharges progress".into()],
            },
            verified_symbols: vec![ImportedAbiSymbol {
                symbol_name: "codec_encode".into(),
                linkage: "C".into(),
                signature: "int(const unsigned char*, unsigned long)".into(),
                canonical_signature: "int(const unsigned char*,unsigned long)".into(),
                exported_verdict: ProofStatus::Conditional,
                composed_verdict: ProofStatus::Conditional,
                requires: Vec::new(),
                ensures: Vec::new(),
                source_file: "src/codec.c".into(),
                source_sha256: valid_hex('a'),
                antt_receipt_sha256: valid_hex('b'),
                residual_boundary_ids: vec!["compiler/unchecked-codegen".into()],
            }],
            verified_libraries: vec![VerifiedLibraryReceipt {
                name: "libcodec.a".into(),
                path: "lib/libcodec.a".into(),
                elf_sha256: valid_hex('c'),
                arch: "x86_64".into(),
                live_verified: true,
            }],
            residual_boundary_ids: vec!["compiler/unchecked-codegen".into()],
            receipt_sha256: String::new(),
        };
        receipt.seal().unwrap();
        receipt.verify_integrity().unwrap();

        // Tampering with unconditional_proved fails closed.
        let mut bad = receipt.clone();
        bad.unconditional_proved = true;
        assert!(bad.verify_integrity().is_err());

        // Even if re-sealed with unconditional_proved=true while residual boundaries exist, fails closed!
        bad.seal().unwrap();
        assert!(bad.verify_integrity().is_err());

        // Silent drop of residual boundary fails closed even if re-sealed!
        let mut dropped = receipt.clone();
        dropped.residual_boundary_ids.clear();
        dropped.seal().unwrap();
        assert!(dropped.verify_integrity().is_err());
    }
}
