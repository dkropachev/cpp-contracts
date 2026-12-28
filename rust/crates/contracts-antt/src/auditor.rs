//! Deterministic constructive `.antt` source auditor and verbatim constructive
//! `seplogic` subset derivers (Issue #18).
//!
//! Rejects `postulate`, `axiom`, `hole`, `trust`, `?` / `{! ... !}` proof holes,
//! and classical/unsafe imports (`Prim.Axiom`, `reals-classical`, `Classical`,
//! `Unsafe`) with exact 1-indexed line/column diagnostics.

use contracts_schema::{atomic_write_text, read_regular_to_string, sha256_bytes, sha256_file};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::error::AnTTError;

/// Category of constructive-subset violation detected in `.antt` source text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AuditViolationKind {
    Postulate,
    Axiom,
    Hole,
    Trust,
    ClassicalImport,
    UnsafeEscape,
}

impl std::fmt::Display for AuditViolationKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Postulate => f.write_str("postulate"),
            Self::Axiom => f.write_str("axiom"),
            Self::Hole => f.write_str("hole"),
            Self::Trust => f.write_str("trust"),
            Self::ClassicalImport => f.write_str("classical-import"),
            Self::UnsafeEscape => f.write_str("unsafe-escape"),
        }
    }
}

/// Exact source-located constructive subset violation (1-indexed line and column).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AuditDiagnostic {
    pub line: usize,
    pub column: usize,
    pub kind: AuditViolationKind,
    pub token: String,
    pub message: String,
}

impl std::fmt::Display for AuditDiagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}:{}: [{}] `{}`: {}",
            self.line, self.column, self.kind, self.token, self.message
        )
    }
}

fn is_ident_start(ch: char) -> bool {
    ch.is_alphabetic() || ch == '_'
}

fn is_ident_continue(ch: char) -> bool {
    ch.is_alphanumeric() || matches!(ch, '_' | '-' | '\'')
}

/// Audit a single `.antt` source string for constructive-subset purity.
///
/// Properly skips `--` line comments, `{- ... -}` nested block comments, and
/// string literals `"..."`, while strictly rejecting `{! ... !}` holes, `?`
/// holes, `postulate`, `axiom`, `hole`, `trust`, and classical/unsafe imports.
pub fn audit_antt_source(source: &str) -> Result<(), Vec<AuditDiagnostic>> {
    let mut diagnostics = Vec::new();
    let chars: Vec<char> = source.chars().collect();
    let len = chars.len();

    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut block_comment_depth = 0usize;
    let mut block_comment_start: Option<(usize, usize)> = None;
    let mut in_line_comment = false;
    let mut in_string = false;
    let mut string_start: Option<(usize, usize)> = None;

    while i < len {
        let ch = chars[i];

        if ch == '\n' {
            if in_string {
                let (sline, scol) = string_start.unwrap_or((line, col));
                diagnostics.push(AuditDiagnostic {
                    line: sline,
                    column: scol,
                    kind: AuditViolationKind::UnsafeEscape,
                    token: "\"".to_string(),
                    message: "unterminated string literal before newline".to_string(),
                });
                in_string = false;
                string_start = None;
            }
            in_line_comment = false;
            line += 1;
            col = 1;
            i += 1;
            continue;
        }

        if in_line_comment {
            col += 1;
            i += 1;
            continue;
        }

        if block_comment_depth > 0 {
            if ch == '{' && i + 1 < len && chars[i + 1] == '-' {
                block_comment_depth += 1;
                col += 2;
                i += 2;
                continue;
            }
            if ch == '-' && i + 1 < len && chars[i + 1] == '}' {
                block_comment_depth -= 1;
                if block_comment_depth == 0 {
                    block_comment_start = None;
                }
                col += 2;
                i += 2;
                continue;
            }
            col += 1;
            i += 1;
            continue;
        }

        if in_string {
            if ch == '\\' && i + 1 < len {
                if chars[i + 1] == '\n' {
                    // Do not swallow newline: emit unterminated string and update line/col accurately.
                    let (sline, scol) = string_start.unwrap_or((line, col));
                    diagnostics.push(AuditDiagnostic {
                        line: sline,
                        column: scol,
                        kind: AuditViolationKind::UnsafeEscape,
                        token: "\\\n".to_string(),
                        message: "unterminated string literal across escaped newline".to_string(),
                    });
                    in_string = false;
                    string_start = None;
                    line += 1;
                    col = 1;
                    i += 2;
                    continue;
                }
                col += 2;
                i += 2;
                continue;
            }
            if ch == '"' {
                in_string = false;
                string_start = None;
            }
            col += 1;
            i += 1;
            continue;
        }

        // Start of `--` line comment
        if ch == '-' && i + 1 < len && chars[i + 1] == '-' {
            in_line_comment = true;
            col += 2;
            i += 2;
            continue;
        }

        // Start of `{-` block comment
        if ch == '{' && i + 1 < len && chars[i + 1] == '-' {
            block_comment_depth = 1;
            block_comment_start = Some((line, col));
            col += 2;
            i += 2;
            continue;
        }

        // `{! ... !}` AnTT/Agda-style hole escape (MUST NOT be skipped as a comment!)
        if ch == '{' && i + 1 < len && chars[i + 1] == '!' {
            diagnostics.push(AuditDiagnostic {
                line,
                column: col,
                kind: AuditViolationKind::Hole,
                token: "{!".to_string(),
                message: "interactive proof hole `{! ... !}` is forbidden in constructive proofs"
                    .to_string(),
            });
            col += 2;
            i += 2;
            continue;
        }

        // `?` hole token
        if ch == '?' {
            diagnostics.push(AuditDiagnostic {
                line,
                column: col,
                kind: AuditViolationKind::Hole,
                token: "?".to_string(),
                message: "proof hole `?` is forbidden in constructive proofs".to_string(),
            });
            col += 1;
            i += 1;
            continue;
        }

        // String literal
        if ch == '"' {
            in_string = true;
            string_start = Some((line, col));
            col += 1;
            i += 1;
            continue;
        }

        // Identifier or dotted module path (e.g. `Prim.Axiom`, `reals-classical`, `postulate`)
        if is_ident_start(ch) {
            let start_col = col;
            let start_idx = i;
            while i < len && (is_ident_continue(chars[i]) || chars[i] == '.') {
                // Stop before a trailing `.` that ends a lambda binder like `λ x. ...`
                if chars[i] == '.' && (i + 1 >= len || !is_ident_start(chars[i + 1])) {
                    break;
                }
                i += 1;
                col += 1;
            }
            let word: String = chars[start_idx..i].iter().collect();
            check_identifier_token(&word, line, start_col, &mut diagnostics);
            continue;
        }

        col += 1;
        i += 1;
    }

    if in_string {
        let (sline, scol) = string_start.unwrap_or((line, col));
        diagnostics.push(AuditDiagnostic {
            line: sline,
            column: scol,
            kind: AuditViolationKind::UnsafeEscape,
            token: "\"".to_string(),
            message: "unterminated string literal at end of file".to_string(),
        });
    }
    if block_comment_depth > 0 {
        let (cline, ccol) = block_comment_start.unwrap_or((line, col));
        diagnostics.push(AuditDiagnostic {
            line: cline,
            column: ccol,
            kind: AuditViolationKind::UnsafeEscape,
            token: "{-".to_string(),
            message: "unterminated block comment at end of file".to_string(),
        });
    }

    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

fn check_identifier_token(
    word: &str,
    line: usize,
    column: usize,
    diagnostics: &mut Vec<AuditDiagnostic>,
) {
    let segments: Vec<&str> = word.split('.').collect();

    // Check segment-bounded classical imports (`Prim.Axiom`, `reals-classical`, `Classical`).
    let has_prim_axiom = segments
        .windows(2)
        .any(|pair| pair[0] == "Prim" && pair[1] == "Axiom");
    let has_classical = has_prim_axiom
        || segments
            .iter()
            .any(|&seg| seg == "reals-classical" || seg == "Classical");
    if has_classical {
        diagnostics.push(AuditDiagnostic {
            line,
            column,
            kind: AuditViolationKind::ClassicalImport,
            token: word.to_string(),
            message: format!(
                "classical/axiom module reference `{word}` is forbidden in the constructive subset"
            ),
        });
        return;
    }

    // Check every `.`-separated segment for unsafe escapes.
    if segments.iter().any(|&seg| {
        matches!(
            seg,
            "Unsafe" | "unsafe" | "unsafe_cast" | "trustMe" | "believe_me" | "sorry" | "admit"
        )
    }) {
        diagnostics.push(AuditDiagnostic {
            line,
            column,
            kind: AuditViolationKind::UnsafeEscape,
            token: word.to_string(),
            message: format!("unsafe/unproved escape `{word}` is forbidden"),
        });
        return;
    }

    // Check EVERY `.`-separated segment for forbidden keywords (`postulate`, `axiom`, `hole`, `trust`)
    // so qualified paths like `Foo.postulate` or `Bar.axiom` cannot bypass auditing.
    for &seg in &segments {
        match seg {
            "postulate" => {
                diagnostics.push(AuditDiagnostic {
                    line,
                    column,
                    kind: AuditViolationKind::Postulate,
                    token: word.to_string(),
                    message: "`postulate` is forbidden; zero axioms allowed".to_string(),
                });
                return;
            }
            "axiom" => {
                diagnostics.push(AuditDiagnostic {
                    line,
                    column,
                    kind: AuditViolationKind::Axiom,
                    token: word.to_string(),
                    message: "`axiom` is forbidden; zero axioms allowed".to_string(),
                });
                return;
            }
            "hole" => {
                diagnostics.push(AuditDiagnostic {
                    line,
                    column,
                    kind: AuditViolationKind::Hole,
                    token: word.to_string(),
                    message: "`hole` is forbidden; zero holes allowed".to_string(),
                });
                return;
            }
            "trust" => {
                diagnostics.push(AuditDiagnostic {
                    line,
                    column,
                    kind: AuditViolationKind::Trust,
                    token: word.to_string(),
                    message: "`trust` escape is forbidden in constructive proofs".to_string(),
                });
                return;
            }
            _ => {}
        }
    }
}

/// Audit `.antt` source and convert failures into `AnTTError::ConstructiveAuditFailed`.
pub fn require_constructive_source(label: &str, source: &str) -> Result<(), AnTTError> {
    audit_antt_source(source).map_err(|diagnostics| {
        let summary = diagnostics
            .iter()
            .take(5)
            .map(|d| format!("{label}:{d}"))
            .collect::<Vec<_>>()
            .join("; ");
        AnTTError::ConstructiveAuditFailed {
            diagnostics,
            summary,
        }
    })
}

/// The three upstream `seplogic` modules declaring unused classical lemmas (`#18`).
pub const UPSTREAM_AXIOM_MODULES: [&str; 3] = [
    "seplogic.Ra.IProd",
    "seplogic.Ra.Constructions.Opt",
    "seplogic.Ra.Share.Defs.PosShare",
];

/// Relative source paths of the three upstream `seplogic` modules inside `antt/port/seplogic`.
pub fn upstream_seplogic_relpath(module: &str) -> Option<&'static str> {
    match module {
        "seplogic.Ra.IProd" => Some("src/Ra/IProd.antt"),
        "seplogic.Ra.Constructions.Opt" => Some("src/Ra/Constructions/Opt.antt"),
        "seplogic.Ra.Share.Defs.PosShare" => Some("src/Ra/Share/Defs/PosShare.antt"),
        _ => None,
    }
}

/// Derive the verbatim constructive prefix of upstream `seplogic.Ra.IProd`
/// (omitting `from Prim.Axiom use ac` and the unused classical section starting
/// at `mod _ (Iset : IsSet I) where`).
pub fn derive_constructive_iprod(source_text: &str) -> Result<String, AnTTError> {
    if source_text.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "empty upstream Ra/IProd.antt".to_string(),
        ));
    }
    let lines: Vec<&str> = source_text.lines().collect();
    let axiom_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.trim() == "from Prim.Axiom use ac")
        .map(|(i, _)| i)
        .collect();
    if axiom_lines.len() != 1 {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/IProd.antt does not contain the exact expected `from Prim.Axiom use ac` import"
                .to_string(),
        ));
    }
    let inst_ura_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.trim().starts_with("pub inst_ura : IsUra (IProd A) op (one ε)"))
        .map(|(i, _)| i)
        .collect();
    let cut_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.trim() == "mod _ (Iset : IsSet I) where")
        .map(|(i, _)| i)
        .collect();
    if inst_ura_lines.len() != 1 || cut_lines.len() != 1 || inst_ura_lines[0] >= cut_lines[0] {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/IProd.antt constructive boundary markers do not match pinned revision"
                .to_string(),
        ));
    }
    let unused_classical_imports = [
        "from Prim.Axiom use ac",
        "from seplogic.Ra.Category use UraHom",
        "from seplogic.Ra.Constructions use UEmb",
        "use seplogic.Ra.Constructions.Opt",
        "from std.Option use Option, none, some",
    ];
    let kept: Vec<&str> = lines[..cut_lines[0]]
        .iter()
        .copied()
        .filter(|line| !unused_classical_imports.contains(&line.trim()))
        .collect();
    let derived = format!("{}\n", kept.join("\n").trim_end());
    if derived.contains("Prim.Axiom") {
        return Err(AnTTError::ConstructiveIsolation(
            "derived constructive Ra/IProd.antt still references Prim.Axiom".to_string(),
        ));
    }
    require_constructive_source("seplogic.Ra.IProd", &derived)?;
    Ok(derived)
}

/// Derive the verbatim constructive subset of upstream `seplogic.Ra.Constructions.Opt`
/// (omitting `from Prim.Axiom use lem` and the classical RA instance block).
pub fn derive_constructive_opt(source_text: &str) -> Result<String, AnTTError> {
    if source_text.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "empty upstream Ra/Constructions/Opt.antt".to_string(),
        ));
    }
    let lines: Vec<&str> = source_text.lines().collect();
    let axiom_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.trim() == "from Prim.Axiom use lem")
        .map(|(i, _)| i)
        .collect();
    if axiom_lines.len() != 1 {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/Constructions/Opt.antt does not contain the exact expected `from Prim.Axiom use lem` import"
                .to_string(),
        ));
    }
    let start_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| **line == "  mod _ (𝓡 : IsRa A ◌·ᴬ◌) where")
        .map(|(i, _)| i)
        .collect();
    let end_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| {
            line.trim()
                .starts_with("-- (the port's) Lemma 14 as the paper proves it, with no axiom:")
        })
        .map(|(i, _)| i)
        .collect();
    if start_lines.len() != 1 || end_lines.len() != 1 || start_lines[0] >= end_lines[0] {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/Constructions/Opt.antt classical block markers do not match pinned revision"
                .to_string(),
        ));
    }
    let omitted = lines[start_lines[0]..end_lines[0]].join("\n");
    if !omitted.contains("lem HasIdem HasIdem-prop") {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/Constructions/Opt.antt omitted block does not contain expected lem use"
                .to_string(),
        ));
    }
    let kept: Vec<&str> = lines
        .iter()
        .enumerate()
        .filter(|(i, line)| {
            line.trim() != "from Prim.Axiom use lem" && !(start_lines[0]..end_lines[0]).contains(i)
        })
        .map(|(_, line)| *line)
        .collect();
    let derived = format!("{}\n", kept.join("\n").trim_end());
    if derived.contains("Prim.Axiom") {
        return Err(AnTTError::ConstructiveIsolation(
            "derived constructive Ra/Constructions/Opt.antt still references Prim.Axiom"
                .to_string(),
        ));
    }
    require_constructive_source("seplogic.Ra.Constructions.Opt", &derived)?;
    Ok(derived)
}

/// Derive the verbatim constructive subset of upstream `seplogic.Ra.Share.Defs.PosShare`
/// (omitting `from Prim.Axiom use lem` and `pub le_iff_le`).
pub fn derive_constructive_pos_share(source_text: &str) -> Result<String, AnTTError> {
    if source_text.is_empty() {
        return Err(AnTTError::ConstructiveIsolation(
            "empty upstream Ra/Share/Defs/PosShare.antt".to_string(),
        ));
    }
    let lines: Vec<&str> = source_text.lines().collect();
    let axiom_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.trim() == "from Prim.Axiom use lem")
        .map(|(i, _)| i)
        .collect();
    if axiom_lines.len() != 1 {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/Share/Defs/PosShare.antt does not contain the exact expected `from Prim.Axiom use lem` import"
                .to_string(),
        ));
    }
    let start_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| {
            line.trim() == "pub le_iff_le : {s t : PosShare} → le op s t ↔ (s.0 ≤ t.0)"
        })
        .map(|(i, _)| i)
        .collect();
    let end_lines: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, line)| line.starts_with("mod _ {ℓ} {S : Type ℓ}"))
        .map(|(i, _)| i)
        .collect();
    if start_lines.len() != 1 || end_lines.len() != 1 || start_lines[0] >= end_lines[0] {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/Share/Defs/PosShare.antt classical block markers do not match pinned revision"
                .to_string(),
        ));
    }
    let omitted = lines[start_lines[0]..end_lines[0]].join("\n");
    if !omitted.contains("lem (s.0 ≡ t.0)") {
        return Err(AnTTError::ConstructiveIsolation(
            "upstream Ra/Share/Defs/PosShare.antt omitted block does not contain expected lem use"
                .to_string(),
        ));
    }
    let kept: Vec<&str> = lines
        .iter()
        .enumerate()
        .filter(|(i, line)| {
            line.trim() != "from Prim.Axiom use lem" && !(start_lines[0]..end_lines[0]).contains(i)
        })
        .map(|(_, line)| *line)
        .collect();
    let derived = format!("{}\n", kept.join("\n").trim_end());
    if derived.contains("Prim.Axiom") {
        return Err(AnTTError::ConstructiveIsolation(
            "derived constructive Ra/Share/Defs/PosShare.antt still references Prim.Axiom"
                .to_string(),
        ));
    }
    require_constructive_source("seplogic.Ra.Share.Defs.PosShare", &derived)?;
    Ok(derived)
}

/// Dispatch constructive derivation for any of the three pinned `seplogic` axiom modules.
pub fn derive_constructive_seplogic_module(
    module_name: &str,
    source_text: &str,
) -> Result<String, AnTTError> {
    match module_name {
        "seplogic.Ra.IProd" => derive_constructive_iprod(source_text),
        "seplogic.Ra.Constructions.Opt" => derive_constructive_opt(source_text),
        "seplogic.Ra.Share.Defs.PosShare" => derive_constructive_pos_share(source_text),
        other => Err(AnTTError::ConstructiveIsolation(format!(
            "unsupported seplogic constructive derivation target `{other}`"
        ))),
    }
}

/// SHA-256 receipt for a staged constructive subset file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StagedConstructiveFile {
    pub relative_path: String,
    pub source_sha256: String,
    pub staged_sha256: String,
    pub derived_from_classical: bool,
}

/// Stage an isolated constructive copy of an `.antt` file with SHA-256 verification
/// and mandatory constructive-subset auditing.
pub fn stage_verified_constructive_file(
    src_path: &Path,
    dest_path: &Path,
    relative_path: &str,
    seplogic_module_override: Option<&str>,
) -> Result<StagedConstructiveFile, AnTTError> {
    let source_text = read_regular_to_string(src_path)?;
    let source_sha256 = sha256_bytes(source_text.as_bytes());
    let (final_text, derived_from_classical) = match seplogic_module_override {
        Some(module_name) => (
            derive_constructive_seplogic_module(module_name, &source_text)?,
            true,
        ),
        None => {
            require_constructive_source(relative_path, &source_text)?;
            (source_text, false)
        }
    };
    let expected_sha = sha256_bytes(final_text.as_bytes());
    atomic_write_text(dest_path, &final_text)?;
    let actual_sha = sha256_file(dest_path)?;
    if actual_sha != expected_sha {
        return Err(AnTTError::ConstructiveIsolation(format!(
            "SHA-256 verification mismatch after staging `{}`",
            dest_path.display()
        )));
    }
    Ok(StagedConstructiveFile {
        relative_path: relative_path.to_string(),
        source_sha256,
        staged_sha256: actual_sha,
        derived_from_classical,
    })
}

/// Stage a verbatim constructive directory tree with SHA-256 verification of every `.antt` file.
pub fn stage_constructive_directory(
    src_dir: &Path,
    dest_dir: &Path,
    seplogic_overrides: &BTreeMap<String, String>,
) -> Result<Vec<StagedConstructiveFile>, AnTTError> {
    contracts_schema::reject_symlink_ancestors(src_dir, None)?;
    contracts_schema::reject_symlink_ancestors(dest_dir, None)?;
    let mut staged = Vec::new();
    stage_dir_recursive(src_dir, src_dir, dest_dir, seplogic_overrides, &mut staged)?;
    staged.sort_by(|a, b| a.relative_path.cmp(&b.relative_path));
    Ok(staged)
}

fn stage_dir_recursive(
    base_src: &Path,
    cur_src: &Path,
    base_dest: &Path,
    seplogic_overrides: &BTreeMap<String, String>,
    out: &mut Vec<StagedConstructiveFile>,
) -> Result<(), AnTTError> {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(cur_src)
        .map_err(|source| AnTTError::Io {
            path: cur_src.to_path_buf(),
            source,
        })?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|source| AnTTError::Io {
            path: cur_src.to_path_buf(),
            source,
        })?
        .into_iter()
        .map(|e| e.path())
        .collect();
    entries.sort();

    for path in entries {
        let meta = std::fs::symlink_metadata(&path).map_err(|source| AnTTError::Io {
            path: path.clone(),
            source,
        })?;
        if meta.file_type().is_symlink() {
            return Err(AnTTError::ConstructiveIsolation(format!(
                "refusing symlink in constructive source tree: `{}`",
                path.display()
            )));
        }
        if meta.file_type().is_dir() {
            stage_dir_recursive(base_src, &path, base_dest, seplogic_overrides, out)?;
        } else if meta.file_type().is_file()
            && path.extension().and_then(|s| s.to_str()) == Some("antt")
        {
            let rel = path
                .strip_prefix(base_src)
                .map_err(|_| {
                    AnTTError::ConstructiveIsolation(format!(
                        "failed to compute relative path for `{}`",
                        path.display()
                    ))
                })?
                .to_string_lossy()
                .replace('\\', "/");
            let dest = base_dest.join(&rel);
            let override_mod = seplogic_overrides.get(&rel).map(String::as_str);
            out.push(stage_verified_constructive_file(
                &path,
                &dest,
                &rel,
                override_mod,
            )?);
        }
    }
    Ok(())
}
