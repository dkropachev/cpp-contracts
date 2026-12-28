//! Fail-closed filesystem primitives rejecting symlinks, path traversal,
//! special files, and partial writes.

use serde::Serialize;
use sha2::{Digest, Sha256};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};
use tempfile::NamedTempFile;

#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;

use crate::canonical::to_pretty_canonical_json_string;
use crate::error::SchemaError;

/// Return `true` iff `rel` is a normalized repository-relative POSIX path
/// with no NUL bytes, backslashes, leading/trailing slashes, or `.`/`..` segments.
pub fn is_normalized_relpath(rel: &str) -> bool {
    if rel.trim().is_empty()
        || rel.contains('\0')
        || rel.contains('\\')
        || rel.starts_with('/')
        || rel.ends_with('/')
        || rel.contains("//")
    {
        return false;
    }
    let path = Path::new(rel);
    if path.is_absolute() {
        return false;
    }
    let mut has_component = false;
    for comp in path.components() {
        match comp {
            Component::Normal(seg) => {
                if seg.is_empty() {
                    return false;
                }
                has_component = true;
            }
            _ => return false,
        }
    }
    has_component
}

fn check_no_nul(path: &Path) -> Result<(), SchemaError> {
    if path.to_string_lossy().contains('\0') {
        return Err(SchemaError::PathTraversal {
            path: path.display().to_string(),
            reason: "path must not contain NUL bytes".to_string(),
        });
    }
    Ok(())
}

/// Reject any symlink at `path` itself or any ancestor directory.
///
/// When `stop_at` is `Some(base)`, checks `base` itself and every component from
/// `base` down to `path` (failing closed if `path` does not start with `base` or
/// contains `..`). When `stop_at` is `None`, checks every component of `path`
/// from its prefix/root down to `path`.
pub fn reject_symlink_ancestors(path: &Path, stop_at: Option<&Path>) -> Result<(), SchemaError> {
    check_no_nul(path)?;

    if let Some(base) = stop_at {
        check_no_nul(base)?;
        if let Ok(meta) = fs::symlink_metadata(base) {
            if meta.file_type().is_symlink() {
                return Err(SchemaError::SymlinkRejected {
                    path: base.to_path_buf(),
                });
            }
        }
        let suffix = path
            .strip_prefix(base)
            .map_err(|_| SchemaError::PathTraversal {
                path: path.display().to_string(),
                reason: format!("path is not beneath stop_at root `{}`", base.display()),
            })?;
        let mut cur = base.to_path_buf();
        for comp in suffix.components() {
            match comp {
                Component::Normal(seg) => {
                    cur.push(seg);
                    if let Ok(meta) = fs::symlink_metadata(&cur) {
                        if meta.file_type().is_symlink() {
                            return Err(SchemaError::SymlinkRejected { path: cur });
                        }
                    }
                }
                Component::CurDir => {}
                Component::ParentDir => {
                    return Err(SchemaError::PathTraversal {
                        path: path.display().to_string(),
                        reason: "parent directory component `..` is forbidden".to_string(),
                    });
                }
                Component::RootDir | Component::Prefix(_) => {
                    return Err(SchemaError::PathTraversal {
                        path: path.display().to_string(),
                        reason: "unexpected root/prefix component in relative suffix".to_string(),
                    });
                }
            }
        }
        return Ok(());
    }

    let mut cur = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::ParentDir => {
                return Err(SchemaError::PathTraversal {
                    path: path.display().to_string(),
                    reason: "parent directory component `..` is forbidden".to_string(),
                });
            }
            Component::RootDir => {
                cur.push(comp.as_os_str());
            }
            Component::Prefix(prefix) => {
                cur.push(prefix.as_os_str());
            }
            Component::CurDir => {}
            Component::Normal(seg) => {
                cur.push(seg);
                if let Ok(meta) = fs::symlink_metadata(&cur) {
                    if meta.file_type().is_symlink() {
                        return Err(SchemaError::SymlinkRejected { path: cur });
                    }
                }
            }
        }
    }
    Ok(())
}

/// Open a regular file without following symlinks at the leaf or any ancestor.
///
/// Rejects symlinks, directories, FIFOs, sockets, and device nodes.
pub fn open_regular_no_symlink(path: &Path) -> Result<File, SchemaError> {
    reject_symlink_ancestors(path, None)?;

    let meta = fs::symlink_metadata(path).map_err(|source| SchemaError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    if meta.file_type().is_symlink() {
        return Err(SchemaError::SymlinkRejected {
            path: path.to_path_buf(),
        });
    }
    if !meta.file_type().is_file() {
        return Err(SchemaError::NotRegularFile {
            path: path.to_path_buf(),
        });
    }

    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(libc_o_nofollow());
    }
    let file = opts.open(path).map_err(|source| {
        #[cfg(unix)]
        if source.raw_os_error() == Some(ELOOP_ERRNO) {
            return SchemaError::SymlinkRejected {
                path: path.to_path_buf(),
            };
        }
        SchemaError::Io {
            path: path.to_path_buf(),
            source,
        }
    })?;

    let fd_meta = file.metadata().map_err(|source| SchemaError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    if !fd_meta.file_type().is_file() {
        return Err(SchemaError::NotRegularFile {
            path: path.to_path_buf(),
        });
    }
    Ok(file)
}

#[cfg(unix)]
const ELOOP_ERRNO: i32 = 40; // Linux/POSIX ELOOP; fallback check below uses std::io::ErrorKind or symlink_metadata

#[cfg(unix)]
const fn libc_o_nofollow() -> i32 {
    #[cfg(target_os = "linux")]
    {
        0x20000
    }
    #[cfg(target_os = "macos")]
    {
        0x0100
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        0
    }
}

/// Read an entire regular non-symlink file into memory as bytes.
pub fn read_regular_bytes(path: &Path) -> Result<Vec<u8>, SchemaError> {
    let mut file = open_regular_no_symlink(path)?;
    let mut buf = Vec::new();
    file.read_to_end(&mut buf).map_err(|source| SchemaError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    Ok(buf)
}

/// Read an entire regular non-symlink UTF-8 file into a `String`.
pub fn read_regular_to_string(path: &Path) -> Result<String, SchemaError> {
    let bytes = read_regular_bytes(path)?;
    String::from_utf8(bytes).map_err(|err| SchemaError::Io {
        path: path.to_path_buf(),
        source: io::Error::new(io::ErrorKind::InvalidData, err),
    })
}

/// Resolve `rel` strictly beneath `base`, rejecting `..`, absolute paths,
/// NUL bytes, backslashes, symlinks (at `base`, any intermediate segment, or
/// the leaf), and any path escaping `base`.
pub fn strict_contained_path(base: &Path, rel: &str) -> Result<PathBuf, SchemaError> {
    if rel.contains('\0') {
        return Err(SchemaError::PathTraversal {
            path: rel.to_string(),
            reason: "NUL byte in relative path".to_string(),
        });
    }
    if rel.contains('\\') {
        return Err(SchemaError::PathTraversal {
            path: rel.to_string(),
            reason: "backslash separator is forbidden".to_string(),
        });
    }
    if !is_normalized_relpath(rel) {
        return Err(SchemaError::PathTraversal {
            path: rel.to_string(),
            reason: "must be a normalized relative POSIX path without `..`, leading `/`, or trailing `/`".to_string(),
        });
    }

    let base_meta = fs::symlink_metadata(base).map_err(|source| SchemaError::Io {
        path: base.to_path_buf(),
        source,
    })?;
    if base_meta.file_type().is_symlink() {
        return Err(SchemaError::SymlinkRejected {
            path: base.to_path_buf(),
        });
    }
    if !base_meta.file_type().is_dir() {
        return Err(SchemaError::PathTraversal {
            path: base.display().to_string(),
            reason: "base root is not a directory".to_string(),
        });
    }

    let joined = base.join(rel);
    reject_symlink_ancestors(&joined, Some(base))?;

    let canonical_base = fs::canonicalize(base).map_err(|source| SchemaError::Io {
        path: base.to_path_buf(),
        source,
    })?;
    if joined.exists() {
        let canonical_joined = fs::canonicalize(&joined).map_err(|source| SchemaError::Io {
            path: joined.clone(),
            source,
        })?;
        if !canonical_joined.starts_with(&canonical_base) {
            return Err(SchemaError::PathTraversal {
                path: rel.to_string(),
                reason: "resolved path escapes base directory".to_string(),
            });
        }
    }

    Ok(joined)
}

/// Atomically write raw bytes to `path` via a synced sibling temporary file and
/// `rename`, rejecting symlinked ancestors or symlinked targets.
pub fn atomic_write_bytes(path: &Path, bytes: &[u8]) -> Result<(), SchemaError> {
    reject_symlink_ancestors(path, None)?;

    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(SchemaError::SymlinkRejected {
                path: path.to_path_buf(),
            });
        }
        if meta.file_type().is_dir() {
            return Err(SchemaError::NotRegularFile {
                path: path.to_path_buf(),
            });
        }
    }

    let parent = path.parent().ok_or_else(|| SchemaError::PathTraversal {
        path: path.display().to_string(),
        reason: "target path has no parent directory".to_string(),
    })?;
    let parent_dir = if parent.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent
    };

    if !parent_dir.exists() {
        fs::create_dir_all(parent_dir).map_err(|source| SchemaError::Io {
            path: parent_dir.to_path_buf(),
            source,
        })?;
    }
    // Re-verify parent after potential creation.
    reject_symlink_ancestors(parent_dir, None)?;

    let mut tmp = NamedTempFile::new_in(parent_dir).map_err(|source| SchemaError::Io {
        path: parent_dir.to_path_buf(),
        source,
    })?;
    tmp.write_all(bytes).map_err(|source| SchemaError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    tmp.as_file().sync_all().map_err(|source| SchemaError::Io {
        path: path.to_path_buf(),
        source,
    })?;

    // Re-verify target right before rename so a concurrent symlink swap fails closed.
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(SchemaError::SymlinkRejected {
                path: path.to_path_buf(),
            });
        }
    }

    tmp.persist(path).map_err(|err| SchemaError::Io {
        path: path.to_path_buf(),
        source: err.error,
    })?;
    Ok(())
}

/// Atomically write UTF-8 text to `path`, rejecting symlinks.
pub fn atomic_write_text(path: &Path, content: &str) -> Result<(), SchemaError> {
    atomic_write_bytes(path, content.as_bytes())
}

/// Atomically write canonical pretty-printed JSON to `path`, rejecting symlinks.
pub fn atomic_write_json<T: Serialize + ?Sized>(path: &Path, value: &T) -> Result<(), SchemaError> {
    let json = to_pretty_canonical_json_string(value)?;
    atomic_write_text(path, &json)
}

/// Compute lowercase 64-char SHA-256 hex digest of an in-memory byte slice.
pub fn sha256_bytes(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

/// Compute lowercase 64-char SHA-256 hex digest of a regular non-symlink file.
pub fn sha256_file(path: &Path) -> Result<String, SchemaError> {
    let mut file = open_regular_no_symlink(path)?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf).map_err(|source| SchemaError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(hex::encode(hasher.finalize()))
}
