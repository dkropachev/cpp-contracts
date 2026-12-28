//! Fail-closed `.oantt` binary header, magic/version, and axiom/hole inspector.
//!
//! Real `.oantt` files emitted by `antt` consist of UTF-8 `--@ <key> <value>`
//! metadata lines followed immediately by the binary payload (`ATB2...`) whose
//! exact byte length is declared by `--@ body <len>`.

use contracts_schema::{read_regular_bytes, reject_symlink_ancestors, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::error::AnTTError;

/// Required 4-byte binary body magic observed in real `antt` `.oantt` files.
pub const OANTT_BODY_MAGIC: &[u8; 4] = b"ATB2";

/// Minimum supported `--@ antt-checked <version>` format version.
pub const MIN_OANTT_FORMAT_VERSION: u32 = 1;

/// Parsed and validated metadata from a single checked `.oantt` artifact.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OanttInfo {
    pub format_version: u32,
    pub module: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub library: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seal: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel: Option<String>,
    pub digest: String,
    pub imports: Vec<String>,
    pub saw: Vec<String>,
    pub is_part: bool,
    pub declarations: Option<u64>,
    pub axioms: Vec<String>,
    pub holes: Vec<String>,
    pub refused: Vec<String>,
    pub body_offset: usize,
    pub body_len: usize,
    pub total_len: usize,
    pub file_sha256: String,
}

impl OanttInfo {
    /// Fail closed if the artifact records any axioms, holes, or refused declarations.
    pub fn require_clean(&self, path: &Path) -> Result<(), AnTTError> {
        if !self.axioms.is_empty() {
            return Err(AnTTError::OanttHasAxioms {
                path: path.to_path_buf(),
                count: self.axioms.len(),
            });
        }
        if !self.holes.is_empty() {
            return Err(AnTTError::OanttHasHoles {
                path: path.to_path_buf(),
                count: self.holes.len(),
            });
        }
        if !self.refused.is_empty() {
            return Err(AnTTError::OanttHasRefused {
                path: path.to_path_buf(),
                count: self.refused.len(),
            });
        }
        Ok(())
    }
}

fn parse_json_array_items(path: &Path, key: &str, raw: &str) -> Result<Vec<String>, AnTTError> {
    let val: Value = serde_json::from_str(raw.trim()).map_err(|err| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: format!("invalid JSON array in `--@ {key}` header: {err}"),
    })?;
    let arr = val.as_array().ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: format!("`--@ {key}` header must be a JSON array"),
    })?;
    Ok(arr
        .iter()
        .map(|item| match item {
            Value::String(s) => s.clone(),
            other => other.to_string(),
        })
        .collect())
}

fn parse_ascii_digits<T: std::str::FromStr>(
    path: &Path,
    key: &str,
    raw: &str,
) -> Result<T, AnTTError> {
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(AnTTError::InvalidOantt {
            path: path.to_path_buf(),
            reason: format!(
                "`--@ {key}` must be a non-empty unsigned ASCII decimal integer, got `{raw}`"
            ),
        });
    }
    raw.parse::<T>().map_err(|_| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: format!("`--@ {key}` integer overflow/parse error: `{raw}`"),
    })
}

/// Validate a dotted AnTT module identifier (no `/`, `\`, `..`, NUL, or whitespace).
pub fn is_safe_module_name(name: &str) -> bool {
    if name.is_empty()
        || name.contains('/')
        || name.contains('\\')
        || name.contains('\0')
        || name.contains("..")
        || name.chars().any(char::is_whitespace)
    {
        return false;
    }
    name.split('.').all(|seg| {
        !seg.is_empty()
            && seg
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    })
}

fn reject_duplicate<T>(
    slot: &Option<T>,
    path: &Path,
    key: &str,
) -> Result<(), AnTTError> {
    if slot.is_some() {
        return Err(AnTTError::InvalidOantt {
            path: path.to_path_buf(),
            reason: format!("duplicate singleton `--@ {key}` header is forbidden"),
        });
    }
    Ok(())
}

/// Inspect raw `.oantt` bytes fail-closed.
///
/// Validates:
/// - Rejects `--@ antt-source-only`
/// - Rejects duplicate singleton `--@` headers (prevents header-overwrite bypass)
/// - Rejects malformed/tab-padded header keys and non-ASCII-digit counts
/// - Validates `--@ module` is a safe dotted identifier (no path traversal)
/// - Requires valid `--@ antt-checked <version>` (version >= 1)
/// - Requires `--@ module <safe>`, `--@ digest <nonempty>`, `--@ axioms [...]`, `--@ holes [...]`
/// - Requires `--@ body <len>` with exact trailing byte length (`body_offset + len == bytes.len()`)
/// - Requires non-empty binary payload starting with magic `b"ATB2"`
pub fn parse_oantt_bytes(bytes: &[u8], path: &Path) -> Result<OanttInfo, AnTTError> {
    if bytes.is_empty() {
        return Err(AnTTError::InvalidOantt {
            path: path.to_path_buf(),
            reason: "empty .oantt file".to_string(),
        });
    }

    let mut format_version: Option<u32> = None;
    let mut module: Option<String> = None;
    let mut library: Option<String> = None;
    let mut seal: Option<String> = None;
    let mut kernel: Option<String> = None;
    let mut digest: Option<String> = None;
    let mut imports = Vec::new();
    let mut saw = Vec::new();
    let mut is_part = false;
    let mut declarations: Option<u64> = None;
    let mut axioms: Option<Vec<String>> = None;
    let mut holes: Option<Vec<String>> = None;
    let mut refused: Option<Vec<String>> = None;
    let mut declared_body_len: Option<usize> = None;

    let mut pos = 0usize;
    let mut body_offset: Option<usize> = None;

    while pos < bytes.len() {
        if !bytes[pos..].starts_with(b"--@ ") {
            break;
        }
        let rel_nl = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .ok_or_else(|| AnTTError::InvalidOantt {
                path: path.to_path_buf(),
                reason: "truncated header line without newline terminator".to_string(),
            })?;
        let line_bytes = &bytes[pos + 4..pos + rel_nl];
        let line_str = std::str::from_utf8(line_bytes)
            .map_err(|_| AnTTError::InvalidOantt {
                path: path.to_path_buf(),
                reason: "invalid UTF-8 in .oantt header".to_string(),
            })?
            .trim_end_matches('\r');
        pos += rel_nl + 1;

        // Reject extra leading whitespace or tabs before the header key (prevents key-smuggling).
        if line_str.is_empty() || line_str.starts_with(|c: char| c.is_whitespace()) {
            return Err(AnTTError::InvalidOantt {
                path: path.to_path_buf(),
                reason: format!("malformed `--@` header line with leading whitespace: `{line_str}`"),
            });
        }

        let (key, value) = match line_str.split_once(' ') {
            Some((k, v)) => (k, v.trim()),
            None => (line_str, ""),
        };
        if key.is_empty()
            || !key
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        {
            return Err(AnTTError::InvalidOantt {
                path: path.to_path_buf(),
                reason: format!("invalid `--@` header key `{key}`"),
            });
        }

        match key {
            "antt-source-only" => {
                return Err(AnTTError::InvalidOantt {
                    path: path.to_path_buf(),
                    reason: "source-only .oantt artifact cannot supply a checked module"
                        .to_string(),
                });
            }
            "antt-checked" => {
                reject_duplicate(&format_version, path, "antt-checked")?;
                let ver: u32 = parse_ascii_digits(path, "antt-checked", value)?;
                if ver < MIN_OANTT_FORMAT_VERSION {
                    return Err(AnTTError::InvalidOantt {
                        path: path.to_path_buf(),
                        reason: format!("unsupported `--@ antt-checked` version {ver}"),
                    });
                }
                format_version = Some(ver);
            }
            "seal" => {
                reject_duplicate(&seal, path, "seal")?;
                if value.is_empty() {
                    return Err(AnTTError::InvalidOantt {
                        path: path.to_path_buf(),
                        reason: "empty `--@ seal` header".to_string(),
                    });
                }
                seal = Some(value.to_string());
            }
            "kernel" => {
                reject_duplicate(&kernel, path, "kernel")?;
                if value.is_empty() {
                    return Err(AnTTError::InvalidOantt {
                        path: path.to_path_buf(),
                        reason: "empty `--@ kernel` header".to_string(),
                    });
                }
                kernel = Some(value.to_string());
            }
            "module" => {
                reject_duplicate(&module, path, "module")?;
                if !is_safe_module_name(value) {
                    return Err(AnTTError::InvalidOantt {
                        path: path.to_path_buf(),
                        reason: format!(
                            "unsafe or malformed `--@ module` identifier `{value}`"
                        ),
                    });
                }
                module = Some(value.to_string());
            }
            "library" => {
                reject_duplicate(&library, path, "library")?;
                if !is_safe_module_name(value) {
                    return Err(AnTTError::InvalidOantt {
                        path: path.to_path_buf(),
                        reason: format!(
                            "unsafe or malformed `--@ library` identifier `{value}`"
                        ),
                    });
                }
                library = Some(value.to_string());
            }
            "import" => {
                if let Some(target) = value.split_whitespace().next() {
                    if !target.is_empty() {
                        imports.push(target.to_string());
                    }
                }
            }
            "saw" => {
                if let Some(target) = value.split_whitespace().next() {
                    if !target.is_empty() {
                        saw.push(target.to_string());
                    }
                }
            }
            "part" => {
                is_part = true;
            }
            "declarations" => {
                reject_duplicate(&declarations, path, "declarations")?;
                let n: u64 = parse_ascii_digits(path, "declarations", value)?;
                declarations = Some(n);
            }
            "axioms" => {
                reject_duplicate(&axioms, path, "axioms")?;
                axioms = Some(parse_json_array_items(path, "axioms", value)?);
            }
            "holes" => {
                reject_duplicate(&holes, path, "holes")?;
                holes = Some(parse_json_array_items(path, "holes", value)?);
            }
            "refused" => {
                reject_duplicate(&refused, path, "refused")?;
                refused = Some(parse_json_array_items(path, "refused", value)?);
            }
            "digest" => {
                reject_duplicate(&digest, path, "digest")?;
                if value.is_empty() {
                    return Err(AnTTError::InvalidOantt {
                        path: path.to_path_buf(),
                        reason: "empty `--@ digest` header".to_string(),
                    });
                }
                digest = Some(value.to_string());
            }
            "body" => {
                reject_duplicate(&declared_body_len, path, "body")?;
                let len: usize = parse_ascii_digits(path, "body", value)?;
                declared_body_len = Some(len);
                body_offset = Some(pos);
                break;
            }
            _ => {}
        }
    }

    let format_version = format_version.ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: "missing `--@ antt-checked` header".to_string(),
    })?;
    let module = module.ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: "missing `--@ module` header".to_string(),
    })?;
    let digest = digest.ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: "missing `--@ digest` header".to_string(),
    })?;
    let body_offset = body_offset.ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: "missing `--@ body` header".to_string(),
    })?;
    let declared_body_len = declared_body_len.ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: "missing `--@ body` length".to_string(),
    })?;

    let actual_body = &bytes[body_offset..];
    if actual_body.len() != declared_body_len {
        return Err(AnTTError::InvalidOantt {
            path: path.to_path_buf(),
            reason: format!(
                "corrupt or truncated .oantt body: header declares {declared_body_len} bytes, found {} bytes",
                actual_body.len()
            ),
        });
    }
    if actual_body.len() < OANTT_BODY_MAGIC.len() || &actual_body[..4] != OANTT_BODY_MAGIC {
        return Err(AnTTError::InvalidOantt {
            path: path.to_path_buf(),
            reason: format!(
                "bad .oantt binary body magic (expected `ATB2`, found {:?})",
                &actual_body[..actual_body.len().min(4)]
            ),
        });
    }

    // Fail closed if `--@ axioms` or `--@ holes` headers were stripped from a checked artifact.
    let axioms = axioms.ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: "missing `--@ axioms` header (cannot confirm zero axioms)".to_string(),
    })?;
    let holes = holes.ok_or_else(|| AnTTError::InvalidOantt {
        path: path.to_path_buf(),
        reason: "missing `--@ holes` header (cannot confirm zero holes)".to_string(),
    })?;

    Ok(OanttInfo {
        format_version,
        module,
        library,
        seal,
        kernel,
        digest,
        imports,
        saw,
        is_part,
        declarations,
        axioms,
        holes,
        refused: refused.unwrap_or_default(),
        body_offset,
        body_len: actual_body.len(),
        total_len: bytes.len(),
        file_sha256: sha256_bytes(bytes),
    })
}

/// Inspect a regular non-symlink `.oantt` file on disk (header + binary body).
pub fn inspect_oantt_file(path: &Path) -> Result<OanttInfo, AnTTError> {
    let bytes = read_regular_bytes(path)?;
    parse_oantt_bytes(&bytes, path)
}

/// Inspect a regular non-symlink `.oantt` file and fail closed if it has any axioms, holes, or refused items.
pub fn inspect_clean_oantt_file(path: &Path) -> Result<OanttInfo, AnTTError> {
    let info = inspect_oantt_file(path)?;
    info.require_clean(path)?;
    Ok(info)
}

/// Aggregated inspection result over an AnTT cache directory.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CacheInspection {
    pub modules: BTreeMap<String, OanttInfo>,
    pub total_files: usize,
    pub total_axioms: usize,
    pub total_holes: usize,
    pub total_refused: usize,
}

/// Walk a cache directory (refusing all symlinks), inspect every `.oantt` artifact
/// (excluding `records/`), and fail closed on any corrupt file, non-zero axioms,
/// non-zero holes, or refused declarations.
pub fn inspect_oantt_cache_dir(cache_dir: &Path) -> Result<CacheInspection, AnTTError> {
    reject_symlink_ancestors(cache_dir, None)?;
    let meta = fs::symlink_metadata(cache_dir).map_err(|source| AnTTError::Io {
        path: cache_dir.to_path_buf(),
        source,
    })?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return Err(AnTTError::InvalidOantt {
            path: cache_dir.to_path_buf(),
            reason: "cache path must be a regular non-symlink directory".to_string(),
        });
    }

    let mut oantt_paths = Vec::new();
    collect_oantt_files(cache_dir, cache_dir, &mut oantt_paths)?;
    oantt_paths.sort_by(|a, b| a.0.cmp(&b.0));

    if oantt_paths.is_empty() {
        return Err(AnTTError::InvalidOantt {
            path: cache_dir.to_path_buf(),
            reason: "cache directory contains zero .oantt artifacts".to_string(),
        });
    }

    let mut modules = BTreeMap::new();
    let mut total_axioms = 0usize;
    let mut total_holes = 0usize;
    let mut total_refused = 0usize;

    for (rel, full_path) in oantt_paths {
        let info = inspect_clean_oantt_file(&full_path)?;
        total_axioms += info.axioms.len();
        total_holes += info.holes.len();
        total_refused += info.refused.len();
        modules.insert(rel, info);
    }

    Ok(CacheInspection {
        total_files: modules.len(),
        modules,
        total_axioms,
        total_holes,
        total_refused,
    })
}

fn collect_oantt_files(
    base: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), AnTTError> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|source| AnTTError::Io {
            path: dir.to_path_buf(),
            source,
        })?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|source| AnTTError::Io {
            path: dir.to_path_buf(),
            source,
        })?
        .into_iter()
        .map(|e| e.path())
        .collect();
    entries.sort();

    for path in entries {
        let meta = fs::symlink_metadata(&path).map_err(|source| AnTTError::Io {
            path: path.clone(),
            source,
        })?;
        if meta.file_type().is_symlink() {
            return Err(AnTTError::InvalidOantt {
                path,
                reason: "symlinked entry is forbidden in .oantt cache directory".to_string(),
            });
        }
        if meta.file_type().is_dir() {
            if path.file_name().and_then(|s| s.to_str()) == Some("records") {
                continue;
            }
            collect_oantt_files(base, &path, out)?;
        } else if meta.file_type().is_file()
            && path.extension().and_then(|s| s.to_str()) == Some("oantt")
        {
            let rel = path
                .strip_prefix(base)
                .map_err(|_| AnTTError::InvalidOantt {
                    path: path.clone(),
                    reason: "failed to compute cache-relative path".to_string(),
                })?
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, path));
        }
    }
    Ok(())
}
