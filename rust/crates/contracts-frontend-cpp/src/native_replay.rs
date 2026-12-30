//! VFS-frozen native replay primitives:
//! - `-ivfsoverlay` JSON overlay generator (`FrozenVfsOverlay`) with `0o400` backing buffers
//! - Volatile preprocessing macro rejection (`__DATE__`, `__TIME__`, `__TIMESTAMP__`)
//! - Prohibited compilation flag guard (`validate_replay_arguments`)
//! - GNU Make `.d` depfile parser (`parse_make_depfile`)
//! - Held-open `O_NOFOLLOW` FD pinning with `st_nlink == 1` unaliased regular-file enforcement (`PinnedFile`, `PinnedFileSet`)
//! - `#embed` raw-token directive guard (`find_embed_candidates`, `check_embed_raw_tokens`, `run_embed_raw_token_guard`)
//! - `clang-query` role & macro-owner matcher validation, packing planner, transport parser, and bounded invocation (`invoke_clang_query`).

use contracts_schema::{canonical_json_sha256, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::CString;
use std::fs;
use std::io::Read;
use std::ops::Range;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::fs::PermissionsExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::error::CppFrontendError;
use crate::libclang::MacroOwner;

/// Volatile preprocessing builtins forbidden during deterministic native replay.
pub const VOLATILE_PREPROCESSING_MACROS: &[&str] = &["__DATE__", "__TIME__", "__TIMESTAMP__"];

/// Fixed GNU Make target name emitted by `-MT cpp-contracts-native-ast`.
pub const NATIVE_AST_DEP_TARGET: &str = "cpp-contracts-native-ast:";

/// Maximum number of matcher commands allowed in a single `clang-query` transaction.
pub const MAX_QUERY_COMMANDS: usize = 128;

/// Maximum length of a single `clang-query` command string in bytes.
pub const MAX_QUERY_COMMAND_CHARS: usize = 65_536;

/// Maximum total length of all `clang-query` commands in a transaction.
pub const MAX_QUERY_TRANSACTION_CHARS: usize = 256 * 1024;

/// Maximum macro-owner selectors planned in one macro-owner packing pass.
pub const MAX_MACRO_OWNERS: usize = 960;

/// Transport flags passed to `clang-query` and `clang++` for uniform diagnostic formatting.
pub const CLANG_QUERY_TRANSPORT_FLAGS: &[&str] = &[
    "-fno-caret-diagnostics",
    "-fno-diagnostics-show-line-numbers",
    "-fmacro-backtrace-limit=0",
    "-fmessage-length=0",
    "-fno-color-diagnostics",
    "-fdiagnostics-absolute-paths",
    "-Xclang",
    "-fno-diagnostics-use-presumed-location",
];

// ============================================================================
// 1. Volatile Macros & Prohibited Compilation Arguments
// ============================================================================

/// Fail closed if any active macro expansion uses `__DATE__`, `__TIME__`, or `__TIMESTAMP__`.
pub fn check_volatile_macros(macro_owners: &[MacroOwner]) -> Result<(), CppFrontendError> {
    for m in macro_owners {
        if VOLATILE_PREPROCESSING_MACROS.contains(&m.name.as_str()) {
            return Err(CppFrontendError::NativeReplay(format!(
                "native AST capture cannot replay active volatile preprocessing builtin `{}` at {}:{}:{}",
                m.name, m.file, m.line, m.column
            )));
        }
    }
    Ok(())
}

/// Fail closed if compilation arguments contain prohibited flags (PCH, modules,
/// VFS overlays, plugins, response files, output/depfile overrides, or raw `-cc1`).
pub fn validate_replay_arguments(arguments: &[String]) -> Result<(), CppFrontendError> {
    const PROHIBITED_PREFIXES: &[&str] = &[
        "-fmodules",
        "-fmodule-",
        "-include-pch",
        "-ivfsoverlay",
        "-vfsoverlay",
        "-fplugin",
        "--config",
        "-save-temps",
        "--save-temps",
        "-ftime-trace",
        "-fprofile",
        "-serialize-diagnostics",
        "-fopenmp",
        "-fsycl",
        "--cuda",
        "--hip",
        "-fembed",
        "-fthinlto",
        "-fpass-plugin",
    ];
    const PROHIBITED_EXACT: &[&str] = &[
        "-Xclang",
        "-Xpreprocessor",
        "-cc1",
        "-cc1as",
        "-###",
        "--help",
        "--version",
        "-load",
        "-plugin",
        "-add-plugin",
        "-o",
        "-MF",
        "-MT",
        "-MQ",
        "-MJ",
        "-M",
        "-MM",
        "-MD",
        "-MMD",
        "-c",
        "-S",
        "-E",
    ];

    for arg in arguments {
        if arg.starts_with('@')
            || PROHIBITED_EXACT.contains(&arg.as_str())
            || PROHIBITED_PREFIXES.iter().any(|p| arg.starts_with(p))
        {
            return Err(CppFrontendError::NativeReplay(format!(
                "native AST capture needs plain, expanded syntax-only compilation arguments (forbidden: `{arg}`)"
            )));
        }
    }
    Ok(())
}

// ============================================================================
// 2. GNU Make `.d` Depfile Parser
// ============================================================================

/// Parse Clang's GNU Make `.d` dependency file emitted with `-MT <target>`.
///
/// Handles line continuations (`\\\n`, `\\\r\n`), escaped whitespace/hash/backslash
/// (`\ `, `\#`, `\\`), and Make `$$` -> `$` unescaping. Fails closed if the
/// target prefix is missing or a trailing unescaped backslash appears.
pub fn parse_make_depfile(
    content: &str,
    target_prefix: &str,
) -> Result<Vec<String>, CppFrontendError> {
    let Some(rest) = content.strip_prefix(target_prefix) else {
        return Err(CppFrontendError::NativeReplay(format!(
            "native AST capture depfile missing expected target prefix `{target_prefix}`"
        )));
    };
    let joined = rest.replace("\\\r\n", "").replace("\\\n", "");
    let chars: Vec<char> = joined.chars().collect();
    let mut paths = Vec::new();
    let mut current = String::new();
    let mut i = 0usize;

    while i < chars.len() {
        let ch = chars[i];
        if ch == '\\' {
            i += 1;
            if i == chars.len() {
                return Err(CppFrontendError::NativeReplay(
                    "native AST capture depfile has malformed trailing escape".to_string(),
                ));
            }
            current.push(chars[i]);
        } else if ch == '$' && i + 1 < chars.len() && chars[i + 1] == '$' {
            current.push('$');
            i += 1;
        } else if ch.is_whitespace() {
            if !current.is_empty() {
                paths.push(std::mem::take(&mut current));
            }
        } else {
            current.push(ch);
        }
        i += 1;
    }
    if !current.is_empty() {
        paths.push(current);
    }
    Ok(paths)
}

// ============================================================================
// 3. Held-Open O_NOFOLLOW FD Pinning (st_nlink == 1)
// ============================================================================

/// Immutable inode + metadata fingerprint captured via `fstat` on a held-open FD.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FileIdentity {
    pub dev: u64,
    pub ino: u64,
    pub mode: u32,
    pub nlink: u64,
    pub size: i64,
    pub mtime_sec: i64,
    pub mtime_nsec: i64,
    pub ctime_sec: i64,
    pub ctime_nsec: i64,
}

impl FileIdentity {
    #[allow(clippy::unnecessary_cast)]
    fn from_stat(st: &libc::stat) -> Self {
        Self {
            dev: st.st_dev as u64,
            ino: st.st_ino as u64,
            mode: st.st_mode as u32,
            nlink: st.st_nlink as u64,
            size: st.st_size as i64,
            mtime_sec: st.st_mtime as i64,
            mtime_nsec: st.st_mtime_nsec as i64,
            ctime_sec: st.st_ctime as i64,
            ctime_nsec: st.st_ctime_nsec as i64,
        }
    }
}

fn fstat_fd(fd: i32, path: &Path) -> Result<libc::stat, CppFrontendError> {
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::fstat(fd, &mut st) };
    if rc != 0 {
        return Err(CppFrontendError::Io {
            path: path.to_path_buf(),
            source: std::io::Error::last_os_error(),
        });
    }
    Ok(st)
}

fn fstatat_nofollow(
    dir_fd: i32,
    leaf: &CString,
    path: &Path,
) -> Result<libc::stat, CppFrontendError> {
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::fstatat(dir_fd, leaf.as_ptr(), &mut st, libc::AT_SYMLINK_NOFOLLOW) };
    if rc != 0 {
        return Err(CppFrontendError::Io {
            path: path.to_path_buf(),
            source: std::io::Error::last_os_error(),
        });
    }
    Ok(st)
}

/// Held-open `O_NOFOLLOW` regular file descriptor enforcing `st_nlink == 1`,
/// zero symlink traversal, and TOCTOU-free content hashing & re-verification.
#[derive(Debug)]
pub struct PinnedFile {
    path: PathBuf,
    leaf: CString,
    parent_fd: OwnedFd,
    file_fd: OwnedFd,
    identity: FileIdentity,
    sha256: String,
    size_bytes: u64,
}

impl PinnedFile {
    /// Open `path` component-by-component with `O_NOFOLLOW`, enforce regular file
    /// with `st_nlink == 1`, hash all bytes through the held-open FD, and verify
    /// the file did not mutate or get replaced during inspection.
    pub fn open(path: &Path) -> Result<Self, CppFrontendError> {
        if !path.is_absolute() {
            return Err(CppFrontendError::NativeReplay(format!(
                "pinned file path must be absolute: `{}`",
                path.display()
            )));
        }
        let mut parts: Vec<String> = Vec::new();
        for comp in path.components() {
            match comp {
                Component::RootDir => {}
                Component::Normal(s) => {
                    let text = s.to_str().ok_or_else(|| {
                        CppFrontendError::NativeReplay(format!(
                            "non-UTF-8 path component in `{}`",
                            path.display()
                        ))
                    })?;
                    parts.push(text.to_string());
                }
                Component::ParentDir | Component::CurDir | Component::Prefix(_) => {
                    return Err(CppFrontendError::NativeReplay(format!(
                        "pinned file path must be normalized without `.` or `..`: `{}`",
                        path.display()
                    )));
                }
            }
        }
        if parts.is_empty() {
            return Err(CppFrontendError::NativeReplay(
                "cannot pin filesystem root directory".to_string(),
            ));
        }

        let root_c = CString::new("/").unwrap();
        let raw_root = unsafe {
            libc::open(
                root_c.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if raw_root < 0 {
            return Err(CppFrontendError::Io {
                path: PathBuf::from("/"),
                source: std::io::Error::last_os_error(),
            });
        }
        let mut cur_dir = unsafe { OwnedFd::from_raw_fd(raw_root) };

        let leaf_name = parts.pop().unwrap();
        for dir_part in &parts {
            let c_part = CString::new(dir_part.as_str()).map_err(|_| {
                CppFrontendError::NativeReplay("path component contains NUL byte".to_string())
            })?;
            let next_raw = unsafe {
                libc::openat(
                    cur_dir.as_raw_fd(),
                    c_part.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            if next_raw < 0 {
                let err = std::io::Error::last_os_error();
                if err.raw_os_error() == Some(libc::ELOOP) {
                    return Err(CppFrontendError::NativeReplay(format!(
                        "symlink directory component rejected while pinning `{}`",
                        path.display()
                    )));
                }
                return Err(CppFrontendError::Io {
                    path: path.to_path_buf(),
                    source: err,
                });
            }
            cur_dir = unsafe { OwnedFd::from_raw_fd(next_raw) };
        }

        let leaf_c = CString::new(leaf_name.as_str()).map_err(|_| {
            CppFrontendError::NativeReplay("filename contains NUL byte".to_string())
        })?;
        let raw_file = unsafe {
            libc::openat(
                cur_dir.as_raw_fd(),
                leaf_c.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
            )
        };
        if raw_file < 0 {
            let err = std::io::Error::last_os_error();
            if err.raw_os_error() == Some(libc::ELOOP) {
                return Err(CppFrontendError::NativeReplay(format!(
                    "symlink file rejected while pinning `{}`",
                    path.display()
                )));
            }
            return Err(CppFrontendError::Io {
                path: path.to_path_buf(),
                source: err,
            });
        }
        let file_fd = unsafe { OwnedFd::from_raw_fd(raw_file) };

        let before_st = fstat_fd(file_fd.as_raw_fd(), path)?;
        if (before_st.st_mode & libc::S_IFMT) != libc::S_IFREG {
            return Err(CppFrontendError::NativeReplay(format!(
                "pinned file must be a regular file: `{}`",
                path.display()
            )));
        }
        if before_st.st_nlink != 1 {
            return Err(CppFrontendError::NativeReplay(format!(
                "pinned file must be unaliased (st_nlink == 1, found {}): `{}`",
                before_st.st_nlink,
                path.display()
            )));
        }
        let before_id = FileIdentity::from_stat(&before_st);

        // Read all bytes directly from the pinned FD and hash them.
        use sha2::{Digest, Sha256};
        let mut hasher = Sha256::new();
        let mut buf = [0u8; 64 * 1024];
        let mut total: i64 = 0;
        loop {
            let n = unsafe {
                libc::read(
                    file_fd.as_raw_fd(),
                    buf.as_mut_ptr().cast(),
                    buf.len(),
                )
            };
            if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(CppFrontendError::Io {
                    path: path.to_path_buf(),
                    source: err,
                });
            }
            if n == 0 {
                break;
            }
            let n_usize = n as usize;
            total += n as i64;
            if total > before_id.size {
                return Err(CppFrontendError::NativeReplay(format!(
                    "pinned file grew during inspection: `{}`",
                    path.display()
                )));
            }
            hasher.update(&buf[..n_usize]);
        }

        let after_fd_id = FileIdentity::from_stat(&fstat_fd(file_fd.as_raw_fd(), path)?);
        let after_named_id =
            FileIdentity::from_stat(&fstatat_nofollow(cur_dir.as_raw_fd(), &leaf_c, path)?);
        if total != before_id.size || after_fd_id != before_id || after_named_id != before_id {
            return Err(CppFrontendError::NativeReplay(format!(
                "pinned file changed or was replaced during inspection: `{}`",
                path.display()
            )));
        }

        Ok(Self {
            path: path.to_path_buf(),
            leaf: leaf_c,
            parent_fd: cur_dir,
            file_fd,
            identity: before_id,
            sha256: hex::encode(hasher.finalize()),
            size_bytes: total as u64,
        })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn identity(&self) -> FileIdentity {
        self.identity
    }

    pub fn sha256(&self) -> &str {
        &self.sha256
    }

    pub fn size_bytes(&self) -> u64 {
        self.size_bytes
    }

    /// Re-verify that the held-open FD and its parent directory entry still refer
    /// to the exact same unaliased (`st_nlink == 1`), unmodified inode.
    pub fn verify_still_pinned(&self) -> Result<(), CppFrontendError> {
        let fd_st = fstat_fd(self.file_fd.as_raw_fd(), &self.path)?;
        let named_st = fstatat_nofollow(self.parent_fd.as_raw_fd(), &self.leaf, &self.path)?;
        let fd_id = FileIdentity::from_stat(&fd_st);
        let named_id = FileIdentity::from_stat(&named_st);
        if fd_id.nlink != 1 || named_id.nlink != 1 {
            return Err(CppFrontendError::NativeReplay(format!(
                "pinned file became hardlinked/aliased (st_nlink={}): `{}`",
                fd_id.nlink,
                self.path.display()
            )));
        }
        if fd_id != self.identity || named_id != self.identity {
            return Err(CppFrontendError::NativeReplay(format!(
                "pinned file mutated or was replaced on disk: `{}`",
                self.path.display()
            )));
        }
        Ok(())
    }
}

/// Collection of held-open `PinnedFile` handles keyed by logical path (e.g., repo-relative path).
#[derive(Debug, Default)]
pub struct PinnedFileSet {
    entries: BTreeMap<String, PinnedFile>,
}

impl PinnedFileSet {
    pub fn new() -> Self {
        Self::default()
    }

    /// Pin `abs_path` under `key`, failing closed if already pinned with a different digest/inode.
    pub fn pin(&mut self, key: impl Into<String>, abs_path: &Path) -> Result<&PinnedFile, CppFrontendError> {
        let key = key.into();
        let pinned = PinnedFile::open(abs_path)?;
        if let Some(existing) = self.entries.get(&key) {
            if existing.sha256() != pinned.sha256() || existing.identity() != pinned.identity() {
                return Err(CppFrontendError::NativeReplay(format!(
                    "file `{key}` mutated between duplicate pin attempts"
                )));
            }
            return Ok(self.entries.get(&key).unwrap());
        }
        self.entries.insert(key.clone(), pinned);
        Ok(self.entries.get(&key).unwrap())
    }

    /// Re-verify every held-open FD in the set fail-closed.
    pub fn verify_all(&self) -> Result<(), CppFrontendError> {
        for pinned in self.entries.values() {
            pinned.verify_still_pinned()?;
        }
        Ok(())
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, key: &str) -> Option<&PinnedFile> {
        self.entries.get(key)
    }
}

// ============================================================================
// 4. VFS-Frozen `-ivfsoverlay` JSON Overlay Generator
// ============================================================================

/// Single virtual -> physical -> SHA-256 entry in a `VfsOverlayReceipt`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VfsFileEntry {
    pub virtual_path: String,
    pub physical_path: String,
    pub sha256: String,
}

/// Sealed provenance receipt describing a generated `-ivfsoverlay` JSON file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VfsOverlayReceipt {
    pub fallthrough: bool,
    pub use_external_names: bool,
    pub case_sensitive: bool,
    pub files: Vec<VfsFileEntry>,
    pub overlay_sha256: String,
}

/// Owned temporary directory holding read-only (`0o400`) frozen source buffers
/// and a Clang `-ivfsoverlay` `overlay.json`.
#[derive(Debug)]
pub struct FrozenVfsOverlay<'a> {
    root_dir: PathBuf,
    overlay_path: PathBuf,
    owned_files: BTreeMap<String, Cow<'a, [u8]>>,
    receipt: VfsOverlayReceipt,
}

impl Drop for FrozenVfsOverlay<'_> {
    fn drop(&mut self) {
        // Restore write bit on 0o400 files so cleanup always succeeds cleanly.
        if let Ok(entries) = fs::read_dir(&self.root_dir) {
            for e in entries.flatten() {
                let _ = fs::set_permissions(e.path(), fs::Permissions::from_mode(0o600));
            }
        }
        let _ = fs::remove_dir_all(&self.root_dir);
    }
}

static OVERLAY_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl FrozenVfsOverlay<'static> {
    /// Materialize a frozen `-ivfsoverlay` JSON overlay from `virtual_to_physical`
    /// mappings and `physical_buffers` byte snapshots.
    ///
    /// Enforces:
    /// - Total frozen buffer size <= `max_bytes`.
    /// - No path contains `\n`, `\r`, or `\0`.
    /// - Every mapped physical path has an explicit byte buffer.
    /// - Backing files are written with mode `0o400` inside an owned temp directory.
    pub fn create(
        virtual_to_physical: &BTreeMap<String, String>,
        physical_buffers: &BTreeMap<String, Vec<u8>>,
        max_bytes: usize,
        fallthrough: bool,
    ) -> Result<Self, CppFrontendError> {
        Self::build(
            virtual_to_physical,
            physical_buffers,
            max_bytes,
            fallthrough,
            |data| Cow::Owned(data.to_vec()),
        )
    }
}

impl<'a> FrozenVfsOverlay<'a> {
    fn build<'b>(
        virtual_to_physical: &BTreeMap<String, String>,
        physical_buffers: &'b BTreeMap<String, Vec<u8>>,
        max_bytes: usize,
        fallthrough: bool,
        snapshot: impl Fn(&'b [u8]) -> Cow<'a, [u8]>,
    ) -> Result<Self, CppFrontendError> {
        let mut total_bytes = 0usize;
        for (phys, data) in physical_buffers {
            if phys.contains(['\n', '\r', '\0']) {
                return Err(CppFrontendError::NativeReplay(
                    "VFS physical path contains control characters".to_string(),
                ));
            }
            total_bytes = total_bytes.saturating_add(data.len());
            if total_bytes > max_bytes {
                return Err(CppFrontendError::NativeReplay(
                    "native parsed and availability files exceed the frozen-buffer bound"
                        .to_string(),
                ));
            }
        }
        for (virt, phys) in virtual_to_physical {
            if virt.contains(['\n', '\r', '\0']) {
                return Err(CppFrontendError::NativeReplay(
                    "VFS virtual path contains control characters".to_string(),
                ));
            }
            if !physical_buffers.contains_key(phys) {
                return Err(CppFrontendError::NativeReplay(format!(
                    "VFS virtual path `{virt}` references unbuffered physical file `{phys}`"
                )));
            }
        }

        let seq = OVERLAY_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let pid = std::process::id();
        let root_dir = std::env::temp_dir().join(format!("cpp-contracts-vfs-{pid}-{seq}"));
        if root_dir.exists() {
            let _ = fs::remove_dir_all(&root_dir);
        }
        fs::create_dir_all(&root_dir).map_err(|source| CppFrontendError::Io {
            path: root_dir.clone(),
            source,
        })?;
        fs::set_permissions(&root_dir, fs::Permissions::from_mode(0o700)).map_err(|source| {
            CppFrontendError::Io {
                path: root_dir.clone(),
                source,
            }
        })?;

        let mut owned_files = BTreeMap::new();
        let mut backing_paths: BTreeMap<String, String> = BTreeMap::new();
        let mut phys_hashes: BTreeMap<String, String> = BTreeMap::new();

        for (idx, (phys, data)) in physical_buffers.iter().enumerate() {
            let fname = format!("buffer-{idx}");
            let backing = root_dir.join(&fname);
            fs::write(&backing, data).map_err(|source| CppFrontendError::Io {
                path: backing.clone(),
                source,
            })?;
            fs::set_permissions(&backing, fs::Permissions::from_mode(0o400)).map_err(|source| {
                CppFrontendError::Io {
                    path: backing.clone(),
                    source,
                }
            })?;
            backing_paths.insert(phys.clone(), backing.to_string_lossy().into_owned());
            phys_hashes.insert(phys.clone(), sha256_bytes(data));
            owned_files.insert(fname, snapshot(data));
        }

        let mut roots = Vec::with_capacity(virtual_to_physical.len());
        let mut receipt_files = Vec::with_capacity(virtual_to_physical.len());
        for (virt, phys) in virtual_to_physical {
            roots.push(json!({
                "type": "file",
                "name": virt,
                "external-contents": backing_paths[phys],
            }));
            receipt_files.push(VfsFileEntry {
                virtual_path: virt.clone(),
                physical_path: phys.clone(),
                sha256: phys_hashes[phys].clone(),
            });
        }

        let overlay_doc = json!({
            "version": 0,
            "case-sensitive": true,
            "use-external-names": false,
            "fallthrough": fallthrough,
            "roots": roots,
        });
        let overlay_bytes = serde_json::to_vec(&overlay_doc)?;
        let overlay_path = root_dir.join("overlay.json");
        fs::write(&overlay_path, &overlay_bytes).map_err(|source| CppFrontendError::Io {
            path: overlay_path.clone(),
            source,
        })?;
        fs::set_permissions(&overlay_path, fs::Permissions::from_mode(0o400)).map_err(
            |source| CppFrontendError::Io {
                path: overlay_path.clone(),
                source,
            },
        )?;
        let overlay_sha256 = sha256_bytes(&overlay_bytes);
        owned_files.insert("overlay.json".to_string(), Cow::Owned(overlay_bytes));

        let receipt = VfsOverlayReceipt {
            fallthrough,
            use_external_names: false,
            case_sensitive: true,
            files: receipt_files,
            overlay_sha256,
        };

        Ok(Self {
            root_dir,
            overlay_path,
            owned_files,
            receipt,
        })
    }

    pub fn root_dir(&self) -> &Path {
        &self.root_dir
    }

    pub fn overlay_path(&self) -> &Path {
        &self.overlay_path
    }

    pub fn receipt(&self) -> &VfsOverlayReceipt {
        &self.receipt
    }

    /// Re-verify that the owned VFS directory and every backing file remain intact,
    /// non-symlinked, and byte-identical.
    pub fn verify_intact(&self) -> Result<(), CppFrontendError> {
        let dir_meta = fs::symlink_metadata(&self.root_dir).map_err(|source| CppFrontendError::Io {
            path: self.root_dir.clone(),
            source,
        })?;
        if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() {
            return Err(CppFrontendError::NativeReplay(
                "frozen VFS overlay directory was replaced or symlinked".to_string(),
            ));
        }
        let mut found_names = BTreeSet::new();
        for entry in fs::read_dir(&self.root_dir).map_err(|source| CppFrontendError::Io {
            path: self.root_dir.clone(),
            source,
        })? {
            let entry = entry.map_err(|source| CppFrontendError::Io {
                path: self.root_dir.clone(),
                source,
            })?;
            let name = entry.file_name().to_string_lossy().into_owned();
            if name == "dependencies.d" {
                let m = fs::symlink_metadata(entry.path()).map_err(|source| CppFrontendError::Io {
                    path: entry.path(),
                    source,
                })?;
                if m.file_type().is_symlink() {
                    return Err(CppFrontendError::NativeReplay(
                        "frozen VFS dependencies.d is a symlink".to_string(),
                    ));
                }
                continue;
            }
            found_names.insert(name);
        }
        let expected_names: BTreeSet<String> = self.owned_files.keys().cloned().collect();
        if found_names != expected_names {
            return Err(CppFrontendError::NativeReplay(
                "frozen VFS overlay directory contents changed during capture".to_string(),
            ));
        }
        for (name, expected_bytes) in &self.owned_files {
            let p = self.root_dir.join(name);
            let m = fs::symlink_metadata(&p).map_err(|source| CppFrontendError::Io {
                path: p.clone(),
                source,
            })?;
            if m.file_type().is_symlink() || !m.is_file() {
                return Err(CppFrontendError::NativeReplay(format!(
                    "frozen VFS backing file `{name}` is not a regular file"
                )));
            }
            let actual = fs::read(&p).map_err(|source| CppFrontendError::Io {
                path: p.clone(),
                source,
            })?;
            if actual.as_slice() != expected_bytes.as_ref() {
                return Err(CppFrontendError::NativeReplay(format!(
                    "frozen VFS backing file `{name}` was mutated during capture"
                )));
            }
        }
        Ok(())
    }
}

// ============================================================================
// 5. `#embed` Raw-Token Guard
// ============================================================================

/// Candidate `#` / `%:` token immediately followed by `embed` in raw source bytes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EmbedCandidate {
    pub file: String,
    pub line: u32,
    pub column: u32,
    pub offset: usize,
    pub introducer: String,
}

/// Verified non-directive `#embed` occurrence (e.g., macro stringification `#embed`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EmbedGuardRecord {
    pub source: String,
    pub line: u32,
    pub column: u32,
    pub start_of_line: bool,
}

/// Receipt emitted by the `#embed` raw-token guard.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EmbedGuardReceipt {
    pub kind: String,
    pub checked_files: usize,
    pub non_directive_candidates: Vec<EmbedGuardRecord>,
}

/// Scan C++ source bytes for `#` or `%:` followed by optional horizontal whitespace
/// and `embed`, skipping comments and string/char literals.
pub fn find_embed_candidates(file: &str, bytes: &[u8]) -> Vec<EmbedCandidate> {
    let mut out = Vec::new();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line: u32 = 1;
    let mut col: u32 = 1;

    let advance = |idx: &mut usize, l: &mut u32, c: &mut u32, data: &[u8]| {
        if data[*idx] == b'\n' {
            *l += 1;
            *c = 1;
        } else {
            *c += 1;
        }
        *idx += 1;
    };

    while i < len {
        // Line comment
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                advance(&mut i, &mut line, &mut col, bytes);
            }
            continue;
        }
        // Block comment
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            advance(&mut i, &mut line, &mut col, bytes);
            advance(&mut i, &mut line, &mut col, bytes);
            while i + 1 < len && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                advance(&mut i, &mut line, &mut col, bytes);
            }
            if i + 1 < len {
                advance(&mut i, &mut line, &mut col, bytes);
                advance(&mut i, &mut line, &mut col, bytes);
            }
            continue;
        }
        // String or char literal
        if bytes[i] == b'"' || bytes[i] == b'\'' {
            let quote = bytes[i];
            advance(&mut i, &mut line, &mut col, bytes);
            while i < len && bytes[i] != quote {
                if bytes[i] == b'\\' && i + 1 < len {
                    advance(&mut i, &mut line, &mut col, bytes);
                }
                if i < len {
                    advance(&mut i, &mut line, &mut col, bytes);
                }
            }
            if i < len {
                advance(&mut i, &mut line, &mut col, bytes);
            }
            continue;
        }

        let intro_len = if bytes[i] == b'#' {
            Some(1usize)
        } else if i + 1 < len && bytes[i] == b'%' && bytes[i + 1] == b':' {
            Some(2usize)
        } else {
            None
        };

        if let Some(ilen) = intro_len {
            let start_offset = i;
            let start_line = line;
            let start_col = col;
            let mut probe = i + ilen;
            while probe < len && (bytes[probe] == b' ' || bytes[probe] == b'\t') {
                probe += 1;
            }
            if probe + 5 <= len && &bytes[probe..probe + 5] == b"embed" {
                let after = probe + 5;
                let boundary = after == len
                    || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_');
                if boundary {
                    out.push(EmbedCandidate {
                        file: file.to_string(),
                        line: start_line,
                        column: start_col,
                        offset: start_offset,
                        introducer: if ilen == 1 { "#" } else { "%:" }.to_string(),
                    });
                }
            }
        }
        advance(&mut i, &mut line, &mut col, bytes);
    }
    out
}

type RawTokenHashes = BTreeMap<(String, u32, u32), Vec<Option<bool>>>;

/// Parse Clang's `-Xclang -dump-raw-tokens` stderr output for `hash '#'` / `hash '%:'`
/// lines, returning a map from `(path, line, col)` to every observed `StartOfLine` flag.
pub fn parse_raw_token_hashes(raw_stderr: &str) -> BTreeMap<(String, u32, u32), Vec<Option<bool>>> {
    let mut hashes = RawTokenHashes::new();
    append_raw_token_hashes(&mut hashes, raw_stderr);
    hashes
}

fn append_raw_token_hashes(map: &mut RawTokenHashes, raw_stderr: &str) {
    for line in raw_stderr.lines() {
        let rest = if let Some(r) = line.strip_prefix("hash '#'") {
            r
        } else if let Some(r) = line.strip_prefix("hash '%:'") {
            r
        } else {
            continue;
        };
        let Some((flags_part, loc_part)) = rest.split_once("\tLoc=<") else {
            continue;
        };
        let Some(loc_inner) = loc_part.strip_suffix('>') else {
            continue;
        };
        // Parse `<path>:<line>:<col>` from the right so colons in paths don't break parsing.
        let mut rsplit = loc_inner.rsplitn(3, ':');
        let Some(col_str) = rsplit.next() else {
            continue;
        };
        let Some(line_str) = rsplit.next() else {
            continue;
        };
        let Some(path_str) = rsplit.next() else {
            continue;
        };
        let (Ok(lnum), Ok(cnum)) = (line_str.parse::<u32>(), col_str.parse::<u32>()) else {
            continue;
        };
        let valid_flags = flags_part
            .split_whitespace()
            .all(|tok| tok == "[StartOfLine]" || tok == "[LeadingSpace]");
        let flag = if valid_flags {
            Some(flags_part.contains("[StartOfLine]"))
        } else {
            None
        };
        map.entry((path_str.to_string(), lnum, cnum))
            .or_default()
            .push(flag);
    }
}

/// Validate candidate `#embed` locations against Clang `-dump-raw-tokens` output.
///
/// Rejects any candidate where:
/// - No unique `hash` token record exists at `(file, line, col)`, or
/// - `StartOfLine` is `true` (active OR inactive `#embed` directive!).
///
/// Permits non-directive macro stringification (`#embed` where `StartOfLine == false`).
pub fn check_embed_raw_tokens(
    candidates: &[EmbedCandidate],
    raw_stderr: &str,
    checked_files: usize,
) -> Result<EmbedGuardReceipt, CppFrontendError> {
    check_embed_hashes(
        candidates,
        &parse_raw_token_hashes(raw_stderr),
        checked_files,
    )
}

fn check_embed_hashes(
    candidates: &[EmbedCandidate],
    hashes: &RawTokenHashes,
    checked_files: usize,
) -> Result<EmbedGuardReceipt, CppFrontendError> {
    let mut records = Vec::new();
    for cand in candidates {
        let key = (cand.file.clone(), cand.line, cand.column);
        let flags = hashes.get(&key).map(Vec::as_slice).unwrap_or(&[]);
        if flags.len() != 1 || flags[0].is_none() {
            return Err(CppFrontendError::NativeReplay(format!(
                "native semantic-read lexer has unresolved or ambiguous #embed ownership at {}:{}:{}",
                cand.file, cand.line, cand.column
            )));
        }
        if flags[0] == Some(true) {
            return Err(CppFrontendError::NativeReplay(format!(
                "unsupported native #embed directive at {}:{}:{}; embedded bytes are absent from original CAPI buffers (inactive directives also unsupported)",
                cand.file, cand.line, cand.column
            )));
        }
        records.push(EmbedGuardRecord {
            source: cand.file.clone(),
            line: cand.line,
            column: cand.column,
            start_of_line: false,
        });
    }
    records.sort();
    Ok(EmbedGuardReceipt {
        kind: "native-raw-lexer-no-embed-v1".to_string(),
        checked_files,
        non_directive_candidates: records,
    })
}

/// Run the live Clang `-fsyntax-only -Xclang -dump-raw-tokens` `#embed` guard
/// across every buffer in `buffers` using a frozen VFS overlay.
pub fn run_embed_raw_token_guard(
    clang_driver: &Path,
    working_dir: &Path,
    arguments: &[String],
    buffers: &BTreeMap<String, Vec<u8>>,
    max_bytes: usize,
    timeout: Duration,
) -> Result<EmbedGuardReceipt, CppFrontendError> {
    validate_replay_arguments(arguments)?;
    let mut all_candidates = Vec::new();
    let mut candidate_files = BTreeSet::new();
    for (path, data) in buffers {
        let cands = find_embed_candidates(path, data);
        if !cands.is_empty() {
            candidate_files.insert(path.clone());
            all_candidates.extend(cands);
        }
    }
    if all_candidates.is_empty() {
        return Ok(EmbedGuardReceipt {
            kind: "native-raw-lexer-no-embed-v1".to_string(),
            checked_files: buffers.len(),
            non_directive_candidates: Vec::new(),
        });
    }

    let virt_map: BTreeMap<String, String> =
        buffers.keys().map(|k| (k.clone(), k.clone())).collect();
    let overlay = FrozenVfsOverlay::build(&virt_map, buffers, max_bytes, false, Cow::Borrowed)?;
    let mut hashes = RawTokenHashes::new();
    for file in &candidate_files {
        let mut args: Vec<String> = arguments.to_vec();
        args.push("-ivfsoverlay".to_string());
        args.push(overlay.overlay_path().to_string_lossy().into_owned());
        args.push("-fsyntax-only".to_string());
        args.push("-Xclang".to_string());
        args.push("-dump-raw-tokens".to_string());
        args.push(file.clone());
        let (stdout, stderr) = run_bounded_command(
            clang_driver,
            &args,
            working_dir,
            timeout,
            65_536,
            max_bytes,
            "native role semantic-read lexer",
        )?;
        if !stdout.is_empty() {
            return Err(CppFrontendError::NativeReplay(
                "native semantic-read lexer emitted unexpected stdout".to_string(),
            ));
        }
        // Treat each dump as LF-terminated, including a possible final CR.
        append_raw_token_hashes(&mut hashes, stderr.strip_suffix('\r').unwrap_or(&stderr));
    }
    overlay.verify_intact()?;
    check_embed_hashes(&all_candidates, &hashes, buffers.len())
}

// ============================================================================
// 6. Bounded Subprocess Runner
// ============================================================================

/// Execute a subprocess with strict timeout and stdout/stderr byte bounds.
pub fn run_bounded_command(
    program: &Path,
    args: &[String],
    working_dir: &Path,
    timeout: Duration,
    stdout_limit: usize,
    stderr_limit: usize,
    phase: &str,
) -> Result<(Vec<u8>, String), CppFrontendError> {
    let mut child = Command::new(program)
        .args(args)
        .current_dir(working_dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|source| CppFrontendError::Io {
            path: program.to_path_buf(),
            source,
        })?;

    let mut out_pipe = child.stdout.take().unwrap();
    let mut err_pipe = child.stderr.take().unwrap();

    let out_handle = std::thread::spawn(move || -> Result<Vec<u8>, String> {
        let mut buf = Vec::new();
        let mut chunk = [0u8; 32 * 1024];
        loop {
            let n = out_pipe.read(&mut chunk).map_err(|e| e.to_string())?;
            if n == 0 {
                break;
            }
            if buf.len().saturating_add(n) > stdout_limit {
                return Err("stdout limit exceeded".to_string());
            }
            buf.extend_from_slice(&chunk[..n]);
        }
        Ok(buf)
    });

    let err_handle = std::thread::spawn(move || -> Result<Vec<u8>, String> {
        let mut buf = Vec::new();
        let mut chunk = [0u8; 32 * 1024];
        loop {
            let n = err_pipe.read(&mut chunk).map_err(|e| e.to_string())?;
            if n == 0 {
                break;
            }
            if buf.len().saturating_add(n) > stderr_limit {
                return Err("stderr limit exceeded".to_string());
            }
            buf.extend_from_slice(&chunk[..n]);
        }
        Ok(buf)
    });

    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(CppFrontendError::NativeReplay(format!(
                        "{phase} exceeded its execution bound ({}s)",
                        timeout.as_secs_f64()
                    )));
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(source) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(CppFrontendError::Io {
                    path: program.to_path_buf(),
                    source,
                });
            }
        }
    };

    let stdout = out_handle
        .join()
        .map_err(|_| CppFrontendError::NativeReplay(format!("{phase} stdout reader panicked")))?
        .map_err(|msg| CppFrontendError::NativeReplay(format!("{phase}: {msg}")))?;
    let stderr_bytes = err_handle
        .join()
        .map_err(|_| CppFrontendError::NativeReplay(format!("{phase} stderr reader panicked")))?
        .map_err(|msg| CppFrontendError::NativeReplay(format!("{phase}: {msg}")))?;
    let stderr = String::from_utf8_lossy(&stderr_bytes).into_owned();

    if !status.success() {
        let snippet: String = stderr.chars().take(2000).collect();
        return Err(CppFrontendError::NativeReplay(format!(
            "{phase} driver failed (exit {:?}): {snippet}",
            status.code()
        )));
    }
    Ok((stdout, stderr))
}

// ============================================================================
// 7. `clang-query` Role / Macro-Owner Matcher Validation, Packing & Parsing
// ============================================================================

const ALLOWED_QUERY_SETTINGS: &[&str] = &[
    "set bind-root false",
    "set traversal AsIs",
    "set traversal IgnoreUnlessSpelledInSource",
    "set output diag",
    "set output print",
    "set output dump",
];

fn is_valid_transport_id(id: &str) -> bool {
    let Some((prefix, ver)) = id.rsplit_once("-v") else {
        return false;
    };
    if prefix.is_empty() || prefix.len() > 96 || ver.is_empty() {
        return false;
    }
    let first = prefix.as_bytes()[0];
    if !first.is_ascii_lowercase() {
        return false;
    }
    if !prefix
        .bytes()
        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    {
        return false;
    }
    let vbytes = ver.as_bytes();
    (b'1'..=b'9').contains(&vbytes[0]) && vbytes.iter().all(u8::is_ascii_digit)
}

/// Validate `clang-query` commands fail-closed before passing them to the driver.
pub fn validate_clang_query_commands(
    queries: &[String],
    transport_id: &str,
) -> Result<usize, CppFrontendError> {
    if !is_valid_transport_id(transport_id)
        || queries.is_empty()
        || queries.len() > MAX_QUERY_COMMANDS
        || queries.iter().any(|q| q.len() > MAX_QUERY_COMMAND_CHARS)
        || queries.iter().map(String::len).sum::<usize>() > MAX_QUERY_TRANSACTION_CHARS
    {
        return Err(CppFrontendError::NativeReplay(
            "native query transport metadata is malformed or unbounded".to_string(),
        ));
    }

    let mut match_count = 0usize;
    for q in queries {
        if ALLOWED_QUERY_SETTINGS.contains(&q.as_str()) {
            continue;
        }
        let Some(body) = q.strip_prefix("match ") else {
            return Err(CppFrontendError::NativeReplay(format!(
                "native query transport command is unsupported: `{q}`"
            )));
        };
        if !body.ends_with(')') {
            return Err(CppFrontendError::NativeReplay(
                "native query transport command must end with `)`".to_string(),
            ));
        }
        let mut quoted = false;
        let mut escaped = false;
        let mut depth: i32 = 0;
        for ch in body.chars() {
            let cp = ch as u32;
            if cp < 32 || cp == 127 {
                return Err(CppFrontendError::NativeReplay(
                    "native query transport contains a control character".to_string(),
                ));
            }
            if quoted {
                if escaped {
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    quoted = false;
                }
            } else if ch == '"' {
                quoted = true;
            } else if ch == '(' {
                depth += 1;
            } else if ch == ')' {
                depth -= 1;
                if depth < 0 {
                    return Err(CppFrontendError::NativeReplay(
                        "native query transport has unbalanced matcher delimiters".to_string(),
                    ));
                }
            } else if !(ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.' | ',' | ' ' | '-')) {
                return Err(CppFrontendError::NativeReplay(format!(
                    "native query transport contains unsupported command token `{ch}`"
                )));
            }
        }
        if quoted || escaped || depth != 0 {
            return Err(CppFrontendError::NativeReplay(
                "native query transport has an incomplete matcher".to_string(),
            ));
        }
        match_count += 1;
    }

    if match_count == 0 {
        return Err(CppFrontendError::NativeReplay(
            "native query transport has no matcher result".to_string(),
        ));
    }
    Ok(match_count)
}

/// Build the canonical associated-role `clang-query` command sequence (8 match sections).
pub fn associated_role_queries() -> Vec<String> {
    let owner_matcher = |lambdas: bool, expr: Option<&str>| -> String {
        if lambdas {
            match expr {
                None => r#"decl(eachOf(cxxMethodDecl(hasOverloadedOperatorName("()"),hasParent(cxxRecordDecl(isLambda())),unless(isTemplateInstantiation())).bind("owner-cxxmethod"),functionTemplateDecl(has(cxxMethodDecl(hasOverloadedOperatorName("()"))),hasParent(cxxRecordDecl(isLambda())),has(functionDecl(unless(isTemplateInstantiation())))).bind("owner-functiontemplate")))"#.to_string(),
                Some(e) => format!(
                    r#"decl(eachOf(cxxMethodDecl(hasOverloadedOperatorName("()"),hasParent(cxxRecordDecl(isLambda())),unless(isTemplateInstantiation()),forEach({e})).bind("owner-cxxmethod"),functionTemplateDecl(has(cxxMethodDecl(hasOverloadedOperatorName("()"))),hasParent(cxxRecordDecl(isLambda())),has(functionDecl(unless(isTemplateInstantiation()),forEach({e})))).bind("owner-functiontemplate")))"#
                ),
            }
        } else {
            match expr {
                None => r#"decl(eachOf(functionDecl(unless(cxxMethodDecl())).bind("owner-functiondecl"),cxxMethodDecl(unless(anyOf(cxxConstructorDecl(),cxxDestructorDecl(),cxxConversionDecl()))).bind("owner-cxxmethod"),cxxConstructorDecl().bind("owner-cxxconstructor"),cxxDestructorDecl().bind("owner-cxxdestructor"),cxxConversionDecl().bind("owner-cxxconversion"),functionTemplateDecl().bind("owner-functiontemplate"),classTemplateDecl().bind("owner-classtemplate"),classTemplatePartialSpecializationDecl().bind("owner-classtemplatepartialspecialization")))"#.to_string(),
                Some(e) => format!(
                    r#"decl(eachOf(functionDecl(unless(cxxMethodDecl()),forEach({e})).bind("owner-functiondecl"),cxxMethodDecl(unless(anyOf(cxxConstructorDecl(),cxxDestructorDecl(),cxxConversionDecl())),forEach({e})).bind("owner-cxxmethod"),cxxConstructorDecl(forEach({e})).bind("owner-cxxconstructor"),cxxDestructorDecl(forEach({e})).bind("owner-cxxdestructor"),cxxConversionDecl(forEach({e})).bind("owner-cxxconversion"),functionTemplateDecl(forEach({e})).bind("owner-functiontemplate"),functionTemplateDecl(forEach(functionDecl(unless(isTemplateInstantiation()),forEach({e})))).bind("owner-functiontemplate"),classTemplateDecl(forEach({e})).bind("owner-classtemplate"),classTemplatePartialSpecializationDecl(forEach({e})).bind("owner-classtemplatepartialspecialization")))"#
                ),
            }
        }
    };

    let root = r#"expr().bind("root")"#;
    let part = r#"expr(eachOf(expr().bind("part"),forEachDescendant(expr().bind("part")),forEachDescendant(typeLoc().bind("part")))).bind("root")"#;

    vec![
        "set bind-root false".to_string(),
        "set traversal IgnoreUnlessSpelledInSource".to_string(),
        "set output diag".to_string(),
        format!("match {}", owner_matcher(false, None)),
        format!("match {}", owner_matcher(false, Some(root))),
        format!("match {}", owner_matcher(false, Some(part))),
        "set output print".to_string(),
        format!("match {}", owner_matcher(false, Some(root))),
        "set traversal AsIs".to_string(),
        "set output diag".to_string(),
        format!("match {}", owner_matcher(true, None)),
        format!("match {}", owner_matcher(true, Some(root))),
        format!("match {}", owner_matcher(true, Some(part))),
        "set output print".to_string(),
        format!("match {}", owner_matcher(true, Some(root))),
    ]
}

/// One packed `eachOf(...)` group in a macro-owner query plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacroOwnerQueryGroup {
    pub labels: Vec<String>,
    pub query: String,
}

/// One bounded `clang-query` transaction in a macro-owner query plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacroOwnerQueryTransaction {
    pub groups: Vec<usize>,
    pub queries: Vec<String>,
}

/// Deterministic packed query plan for intermediate macro owners.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacroOwnerQueryPlan {
    pub kind: String,
    pub schema_version: u32,
    pub groups: Vec<MacroOwnerQueryGroup>,
    pub transactions: Vec<MacroOwnerQueryTransaction>,
    pub selector_count: usize,
    pub command_count: usize,
    pub transaction_count: usize,
    pub fingerprint: String,
}

fn macro_owner_label(mut index: usize) -> String {
    let mut out = Vec::new();
    index += 1;
    while index > 0 {
        let digit = ((index - 1) % 26) as u8;
        index = (index - 1) / 26;
        out.push((b'a' + digit) as char);
    }
    out.reverse();
    let suffix: String = out.into_iter().collect();
    format!("macro-owner-{suffix}")
}

/// Pack sorted, unique `.bind("macro-owner")` selectors into bounded `eachOf(...)`
/// commands and bounded `clang-query` transactions.
pub fn build_macro_owner_query_plan(
    matchers: &[String],
) -> Result<MacroOwnerQueryPlan, CppFrontendError> {
    if matchers.len() > MAX_MACRO_OWNERS {
        return Err(CppFrontendError::NativeReplay(
            "native intermediate macro selector plan exceeds its bound".to_string(),
        ));
    }
    let mut sorted_unique: Vec<String> = matchers.to_vec();
    sorted_unique.sort();
    sorted_unique.dedup();
    if sorted_unique != matchers {
        return Err(CppFrontendError::NativeReplay(
            "native intermediate macro selector plan must be sorted and duplicate-free".to_string(),
        ));
    }
    let suffix = ".bind(\"macro-owner\")";
    let mut entries: Vec<(String, String)> = Vec::with_capacity(matchers.len());
    for (idx, m) in matchers.iter().enumerate() {
        let Some(stem) = m.strip_suffix(suffix) else {
            return Err(CppFrontendError::NativeReplay(
                "native macro selector has no expected outer `.bind(\"macro-owner\")`".to_string(),
            ));
        };
        entries.push((macro_owner_label(idx), stem.to_string()));
    }

    let build_cmd = |items: &[(String, String)]| -> String {
        let branches: Vec<String> = items
            .iter()
            .map(|(lbl, stem)| format!("{stem}.bind(\"{lbl}\")"))
            .collect();
        if branches.len() == 1 {
            format!("match decl({})", branches[0])
        } else {
            format!("match decl(eachOf({}))", branches.join(","))
        }
    };

    let mut groups: Vec<MacroOwnerQueryGroup> = Vec::new();
    let mut pending: Vec<(String, String)> = Vec::new();
    for entry in entries {
        if !pending.is_empty() {
            let mut probe = pending.clone();
            probe.push(entry.clone());
            if build_cmd(&probe).len() > MAX_QUERY_COMMAND_CHARS {
                let query = build_cmd(&pending);
                groups.push(MacroOwnerQueryGroup {
                    labels: pending.iter().map(|(l, _)| l.clone()).collect(),
                    query,
                });
                pending.clear();
            }
        }
        pending.push(entry);
        if build_cmd(&pending).len() > MAX_QUERY_COMMAND_CHARS {
            return Err(CppFrontendError::NativeReplay(
                "native macro selector cannot fit the command character bound".to_string(),
            ));
        }
    }
    if !pending.is_empty() {
        let query = build_cmd(&pending);
        groups.push(MacroOwnerQueryGroup {
            labels: pending.iter().map(|(l, _)| l.clone()).collect(),
            query,
        });
    }

    let settings = [
        "set bind-root false".to_string(),
        "set traversal IgnoreUnlessSpelledInSource".to_string(),
        "set output diag".to_string(),
    ];
    let mut transactions = Vec::new();
    let mut tx_groups: Vec<usize> = Vec::new();

    let make_queries = |idxs: &[usize]| -> Vec<String> {
        let mut q = settings.to_vec();
        for &i in idxs {
            q.push(groups[i].query.clone());
        }
        q
    };

    for idx in 0..groups.len() {
        if !tx_groups.is_empty() {
            let mut probe = tx_groups.clone();
            probe.push(idx);
            let q = make_queries(&probe);
            if q.len() > MAX_QUERY_COMMANDS
                || q.iter().map(String::len).sum::<usize>() > MAX_QUERY_TRANSACTION_CHARS
            {
                let queries = make_queries(&tx_groups);
                validate_clang_query_commands(&queries, "macro-intermediate-owners-v2")?;
                transactions.push(MacroOwnerQueryTransaction {
                    groups: std::mem::take(&mut tx_groups),
                    queries,
                });
            }
        }
        tx_groups.push(idx);
        let q = make_queries(&tx_groups);
        if q.len() > MAX_QUERY_COMMANDS
            || q.iter().map(String::len).sum::<usize>() > MAX_QUERY_TRANSACTION_CHARS
        {
            return Err(CppFrontendError::NativeReplay(
                "native macro command cannot fit transaction bounds".to_string(),
            ));
        }
        validate_clang_query_commands(&q, "macro-intermediate-owners-v2")?;
    }
    if !tx_groups.is_empty() {
        let queries = make_queries(&tx_groups);
        transactions.push(MacroOwnerQueryTransaction {
            groups: tx_groups,
            queries,
        });
    }

    let selector_count = matchers.len();
    let command_count = groups.len();
    let transaction_count = transactions.len();
    let fingerprint = canonical_json_sha256(&(
        "native-macro-owner-query-plan",
        1u32,
        &groups,
        &transactions,
        selector_count,
    ))?;

    Ok(MacroOwnerQueryPlan {
        kind: "native-macro-owner-query-plan".to_string(),
        schema_version: 1,
        groups,
        transactions,
        selector_count,
        command_count,
        transaction_count,
        fingerprint,
    })
}

/// Source coordinate `(file, line, column)` parsed from a `clang-query` diagnostic note.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QueryDiagPoint {
    pub file: Option<String>,
    pub line: u32,
    pub column: u32,
}

/// Validated `clang-query` match sections backed by the original stdout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuerySections {
    raw: String,
    sections: Vec<Vec<Vec<Range<usize>>>>,
}

impl QuerySections {
    /// Exact output bytes as UTF-8, including the original line endings.
    pub fn raw_output(&self) -> &str {
        &self.raw
    }

    pub fn section_count(&self) -> usize {
        self.sections.len()
    }

    pub fn match_count(&self, section: usize) -> Option<usize> {
        self.sections.get(section).map(Vec::len)
    }

    /// Borrow the diagnostic lines of a match, using zero-based indices.
    pub fn match_lines(&self, section: usize, index: usize) -> Option<impl Iterator<Item = &str>> {
        let lines = self.sections.get(section)?.get(index)?;
        Some(lines.iter().map(|range| &self.raw[range.clone()]))
    }
}

/// Parse `clang-query` raw stdout into exact match sections (`Match #1:`..`N matches.`).
pub fn parse_clang_query_sections(
    text: String,
    expected_sections: usize,
) -> Result<QuerySections, CppFrontendError> {
    if text.contains('\0') || text.contains('\x1b') {
        return Err(CppFrontendError::NativeReplay(
            "native role transport contains unsupported control characters".to_string(),
        ));
    }
    let mut sections = Vec::new();
    let mut records = Vec::new();
    let mut current = None;
    let mut cursor = 0;
    for physical in text.split_inclusive('\n') {
        let start = cursor;
        cursor += physical.len();
        // Match str::lines: a lone CR is content.
        let line = physical
            .strip_suffix("\r\n")
            .or_else(|| physical.strip_suffix('\n'))
            .unwrap_or(physical);
        if let Some(rest) = line
            .strip_prefix("Match #")
            .and_then(|s| s.strip_suffix(':'))
        {
            if let Ok(num) = rest.parse::<usize>() {
                if let Some(rec) = current.take() {
                    records.push(rec);
                }
                if num != records.len() + 1 {
                    return Err(CppFrontendError::NativeReplay(format!(
                        "native role transport has nonsequential match record #{num} (expected #{})",
                        records.len() + 1
                    )));
                }
                current = Some(Vec::new());
                continue;
            }
        }
        if let Some(count_str) = line
            .strip_suffix(" matches.")
            .or_else(|| line.strip_suffix(" match."))
        {
            if !count_str.is_empty() && count_str.bytes().all(|b| b.is_ascii_digit()) {
                let count: usize = count_str.parse().unwrap();
                if let Some(rec) = current.take() {
                    records.push(rec);
                }
                if count != records.len() {
                    return Err(CppFrontendError::NativeReplay(format!(
                        "native role transport summary count {count} != observed {}",
                        records.len()
                    )));
                }
                sections.push(std::mem::take(&mut records));
                continue;
            }
        }
        if let Some(ref mut rec) = current {
            rec.push(start..start + line.len());
        } else if !line.is_empty() {
            return Err(CppFrontendError::NativeReplay(format!(
                "native role transport has unexpected output outside a match: `{line}`"
            )));
        }
    }

    if current.is_some() || !records.is_empty() || sections.len() != expected_sections {
        return Err(CppFrontendError::NativeReplay(format!(
            "native role transport expected {expected_sections} complete query sections, got {}",
            sections.len()
        )));
    }
    Ok(QuerySections {
        raw: text,
        sections,
    })
}

fn parse_note_line(line: &str) -> Option<(QueryDiagPoint, &str)> {
    if let Some(msg) = line.strip_prefix("note: ") {
        return Some((
            QueryDiagPoint {
                file: None,
                line: 0,
                column: 0,
            },
            msg,
        ));
    }
    let (loc_part, msg) = line.split_once(": note: ")?;
    let mut rsplit = loc_part.rsplitn(3, ':');
    let col_str = rsplit.next()?;
    let line_str = rsplit.next()?;
    let file_str = rsplit.next()?;
    let lnum = line_str.parse::<u32>().ok()?;
    let cnum = col_str.parse::<u32>().ok()?;
    Some((
        QueryDiagPoint {
            file: Some(file_str.to_string()),
            line: lnum,
            column: cnum,
        },
        msg,
    ))
}

/// Parse diagnostic lines for one `clang-query` match into `binding_name -> expansion stack`.
pub fn parse_clang_query_diagnostic<'a>(
    lines: impl IntoIterator<Item = &'a str>,
    expected_bindings: &[&str],
) -> Result<BTreeMap<String, Vec<QueryDiagPoint>>, CppFrontendError> {
    let expected: BTreeSet<&str> = expected_bindings.iter().copied().collect();
    let mut bindings: BTreeMap<String, Vec<QueryDiagPoint>> = BTreeMap::new();
    let mut active: Option<String> = None;
    let mut continuation = false;

    for line in lines {
        if continuation {
            if line.starts_with("Match #") || line.contains("note:") {
                return Err(CppFrontendError::NativeReplay(
                    "native macro diagnostic has an ambiguous continuation".to_string(),
                ));
            }
            continuation = !line.ends_with('\'');
            continue;
        }
        if line.is_empty() {
            continue;
        }
        let Some((point, message)) = parse_note_line(line) else {
            return Err(CppFrontendError::NativeReplay(format!(
                "native role diagnostic format is unsupported: `{line}`"
            )));
        };
        if let Some(bind_name) = message
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix("\" binds here"))
        {
            if !expected.contains(bind_name) || bindings.contains_key(bind_name) {
                return Err(CppFrontendError::NativeReplay(format!(
                    "native role diagnostic has unexpected or duplicate binding `{bind_name}`"
                )));
            }
            active = Some(bind_name.to_string());
            bindings.insert(bind_name.to_string(), vec![point]);
        } else if message == "expanded from here" || message.starts_with("expanded from macro '") {
            let Some(ref key) = active else {
                return Err(CppFrontendError::NativeReplay(
                    "native macro frame has no bound node".to_string(),
                ));
            };
            bindings.get_mut(key).unwrap().push(point);
            continuation = message.starts_with("expanded from macro '") && !message.ends_with('\'');
        } else {
            return Err(CppFrontendError::NativeReplay(format!(
                "native role diagnostic contains unknown note: `{message}`"
            )));
        }
    }

    let found: BTreeSet<&str> = bindings.keys().map(String::as_str).collect();
    if continuation || found != expected {
        return Err(CppFrontendError::NativeReplay(
            "native role diagnostic is missing a complete binding".to_string(),
        ));
    }
    Ok(bindings)
}

/// Sealed receipt for a `clang-query` invocation against a frozen VFS overlay.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeQueryReceipt {
    pub kind: String,
    pub schema_version: u32,
    pub transport_id: String,
    pub queries: Vec<String>,
    pub source_file: String,
    pub arguments: Vec<String>,
    pub raw_output_sha256: String,
    pub section_count: usize,
    pub vfs: VfsOverlayReceipt,
    pub fingerprint: String,
}

/// Invoke `clang-query` against a `FrozenVfsOverlay`, validate its match sections,
/// and return the parsed sections (including raw stdout) and sealed receipt.
#[allow(clippy::too_many_arguments)]
pub fn invoke_clang_query(
    clang_query_bin: &Path,
    working_dir: &Path,
    source_file: &str,
    arguments: &[String],
    queries: &[String],
    transport_id: &str,
    overlay: &FrozenVfsOverlay<'_>,
    timeout: Duration,
    max_bytes: usize,
) -> Result<(QuerySections, NativeQueryReceipt), CppFrontendError> {
    validate_replay_arguments(arguments)?;
    let expected_sections = validate_clang_query_commands(queries, transport_id)?;
    overlay.verify_intact()?;

    let mut cmd_args: Vec<String> = Vec::new();
    for q in queries {
        cmd_args.push("-c".to_string());
        cmd_args.push(q.clone());
    }
    cmd_args.push(source_file.to_string());
    cmd_args.push("--".to_string());
    cmd_args.extend(arguments.iter().cloned());
    cmd_args.push("-ivfsoverlay".to_string());
    cmd_args.push(overlay.overlay_path().to_string_lossy().into_owned());
    cmd_args.extend(CLANG_QUERY_TRANSPORT_FLAGS.iter().map(|s| (*s).to_string()));

    let (raw_bytes, _stderr) = run_bounded_command(
        clang_query_bin,
        &cmd_args,
        working_dir,
        timeout,
        max_bytes,
        65_536,
        "native associated-role query",
    )?;
    overlay.verify_intact()?;

    let raw_output = String::from_utf8(raw_bytes).map_err(|_| {
        CppFrontendError::NativeReplay("native query transport output is not UTF-8".to_string())
    })?;
    let sections = parse_clang_query_sections(raw_output, expected_sections)?;
    let raw_output_sha256 = sha256_bytes(sections.raw_output().as_bytes());
    let vfs = overlay.receipt().clone();

    let fingerprint = canonical_json_sha256(&(
        "native-query-transaction",
        1u32,
        transport_id,
        queries,
        source_file,
        arguments,
        &raw_output_sha256,
        expected_sections,
        &vfs,
    ))?;

    let receipt = NativeQueryReceipt {
        kind: "native-query-transaction".to_string(),
        schema_version: 1,
        transport_id: transport_id.to_string(),
        queries: queries.to_vec(),
        source_file: source_file.to_string(),
        arguments: arguments.to_vec(),
        raw_output_sha256,
        section_count: expected_sections,
        vfs,
        fingerprint,
    };

    Ok((sections, receipt))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frozen_overlay_borrows_source_but_still_checks_every_byte() {
        let buffers = BTreeMap::from([("/source.cc".to_string(), b"int x;".to_vec())]);
        let mappings = BTreeMap::from([("/source.cc".to_string(), "/source.cc".to_string())]);
        let owned = FrozenVfsOverlay::create(&mappings, &buffers, 1024, false).unwrap();
        {
            let overlay =
                FrozenVfsOverlay::build(&mappings, &buffers, 1024, false, Cow::Borrowed).unwrap();
            assert!(matches!(overlay.owned_files["buffer-0"], Cow::Borrowed(_)));
            assert!(matches!(overlay.owned_files["overlay.json"], Cow::Owned(_)));
            overlay.verify_intact().unwrap();
            let backing = overlay.root_dir().join("buffer-0");
            fs::set_permissions(&backing, fs::Permissions::from_mode(0o600)).unwrap();
            fs::write(backing, b"int y;").unwrap();
            assert!(overlay.verify_intact().is_err());
        }
        drop(buffers);
        owned.verify_intact().unwrap();
    }

    #[test]
    fn token_ownership_is_unique_across_dumps() {
        let candidates = find_embed_candidates("a:b.cc", b"#embed");
        let mut hashes = RawTokenHashes::new();
        append_raw_token_hashes(&mut hashes, "hash '#'\tLoc=<a:b.cc:1:1>");
        check_embed_hashes(&candidates, &hashes, 2).unwrap();
        append_raw_token_hashes(&mut hashes, "hash '%:' [Unknown]\tLoc=<a:b.cc:1:1>\r\n");
        let err = check_embed_hashes(&candidates, &hashes, 2).unwrap_err();
        assert!(err.to_string().contains("ambiguous #embed ownership"));
    }

    #[test]
    fn match_lines_borrow_exact_utf8_spans_across_sections() {
        let text = "0 matches.\r\nMatch #1:\nMatch #2:\r\n\r\nπ\r\r\n  end \n2 matches.";
        let raw = text.to_owned();
        let original = raw.as_ptr();
        let sections = parse_clang_query_sections(raw, 2).unwrap();
        assert_eq!(sections.raw_output().as_ptr(), original);
        assert_eq!(sections.raw_output(), text);
        assert_eq!(sections.section_count(), 2);
        assert_eq!(sections.match_count(0), Some(0));
        assert_eq!(sections.match_count(1), Some(2));
        assert_eq!(sections.match_lines(1, 0).unwrap().count(), 0);
        let lines: Vec<_> = sections.match_lines(1, 1).unwrap().collect();
        assert_eq!(lines, ["", "π\r", "  end "]);
        assert_eq!(
            lines[1].as_ptr(),
            sections.raw_output()[text.find('π').unwrap()..].as_ptr()
        );
        assert!(sections.match_lines(1, 2).is_none());
        for malformed in [
            "0 matches.\r",
            "Match #1:\n0 matches.",
            "Match #1:\na",
            "0 matches.\n\x1b",
        ] {
            assert!(parse_clang_query_sections(malformed.to_owned(), 1).is_err());
        }
    }
}
