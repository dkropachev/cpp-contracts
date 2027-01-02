//! Ask glibc for its eager bindings in trace mode. The loader maps the
//! objects but does not transfer control to the program's entry point.
//! Never invoke the interpreter chosen by arbitrary input bytes.
use super::{check, Result};
use crate::deployment::{inspect_shared_library_elf64, LinkedElf64BinaryInspection};
use contracts_schema::{read_regular_bytes, sha256_bytes};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

pub(super) const INTERPRETER: &str = "/lib64/ld-linux-x86-64.so.2";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Provider {
    pub path: PathBuf,
    pub sha256: String,
    pub direct: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub soname: String,
    pub version: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LoadManifest {
    pub interpreter: Provider,
    pub libraries: BTreeMap<String, Provider>,
    pub bindings: BTreeMap<String, Binding>,
    pub unresolved_global: BTreeSet<String>,
    pub unresolved_weak: BTreeSet<String>,
}

fn canonical(path: &Path) -> Result<PathBuf> {
    path.canonicalize()
        .map_err(|e| format!("cannot resolve {}: {e}", path.display()))
}

fn read(path: &Path) -> Result<Vec<u8>> {
    read_regular_bytes(path).map_err(|e| e.to_string())
}

impl LoadManifest {
    pub fn recheck(&self) -> Result<()> {
        for provider in self.libraries.values().chain([&self.interpreter]) {
            check(
                sha256_bytes(&read(&provider.path)?) == provider.sha256,
                || format!("loaded provider changed: {}", provider.path.display()),
            )?;
        }
        Ok(())
    }
}

// rust-lld writes the dependency file from the actual open inputs.
// The only accepted escaping is the line continuation used by lld.
pub(super) fn dependencies(binary: &Path, makefile: &str) -> Result<BTreeSet<PathBuf>> {
    let (target, rule) = makefile
        .split_once(": ")
        .ok_or("missing lld dependency rule")?;
    check(binary == Path::new(target), || "wrong lld output".into())?;
    let first = rule.split("\n\n").next().unwrap_or_default();
    let mut files = BTreeSet::new();
    for item in first.lines() {
        let path = item.trim_end_matches('\\').trim();
        if path.is_empty() {
            continue;
        }
        check(
            Path::new(path).is_absolute() && !path.contains(['\\', '$']),
            || format!("unsupported lld input {path}"),
        )?;
        files.insert(PathBuf::from(path));
    }
    Ok(files)
}

pub(super) fn observe(
    binary: &Path,
    image: &LinkedElf64BinaryInspection,
    inputs: &BTreeSet<PathBuf>,
) -> Result<LoadManifest> {
    check(
        image.interpreters == [INTERPRETER]
            && image.is_pie
            && !image.has_wx_segment
            && image.has_nonexec_stack
            && image.has_gnu_relro
            && image.entry_in_executable_segment,
        || "expected an x86-64 glibc PIE with NX stack, RELRO and no writable code".into(),
    )?;
    let linked = inputs
        .iter()
        .filter_map(|p| p.canonicalize().ok())
        .collect::<BTreeSet<_>>();
    let path = canonical(Path::new(INTERPRETER))?;
    check(linked.contains(&path), || {
        "loader missing from link inputs".into()
    })?;
    let interpreter = Provider {
        sha256: sha256_bytes(&read(&path)?),
        path,
        direct: true,
    };
    let run = Command::new(INTERPRETER)
        .arg(binary)
        .env_clear()
        .env("LD_TRACE_LOADED_OBJECTS", "1")
        .env("LD_BIND_NOW", "1")
        .env("LD_WARN", "1")
        .env("LD_DEBUG", "bindings")
        .output()
        .map_err(|e| format!("failed to trace linked image: {e}"))?;
    check(run.status.success(), || "glibc trace failed".into())?;
    let libraries = String::from_utf8(run.stdout).map_err(|e| e.to_string())?;
    let log = String::from_utf8(run.stderr).map_err(|e| e.to_string())?;
    let manifest = reconcile(binary, image, &linked, interpreter, &libraries, &log)?;
    check(sha256_bytes(&read(binary)?) == image.sha256, || {
        "executable changed during loader replay".into()
    })?;
    manifest.recheck()?;
    Ok(manifest)
}

fn reconcile(
    binary: &Path,
    image: &LinkedElf64BinaryInspection,
    linked: &BTreeSet<PathBuf>,
    interpreter: Provider,
    listing: &str,
    log: &str,
) -> Result<LoadManifest> {
    let mut libraries = BTreeMap::new();
    let loader =
        inspect_shared_library_elf64(&read(&interpreter.path)?).map_err(|e| e.to_string())?;
    let loader_name = loader
        .soname
        .as_deref()
        .ok_or("missing interpreter SONAME")?;
    check(
        loader.machine == image.machine && canonical(Path::new(INTERPRETER))? == interpreter.path,
        || "wrong loader or loader architecture".into(),
    )?;
    let mut providers = BTreeMap::from([(INTERPRETER, (loader_name, loader.exported_dynsyms))]);
    let mut saw_loader = false;
    for line in listing.lines() {
        let (name, address) = line
            .trim()
            .rsplit_once(" (0x")
            .ok_or_else(|| format!("unexpected glibc mapping: {line}"))?;
        let _ = address
            .strip_suffix(')')
            .and_then(|s| u64::from_str_radix(s, 16).ok())
            .ok_or("invalid glibc mapping")?;
        if name == INTERPRETER && !saw_loader {
            saw_loader = true;
            continue;
        }
        if name == "linux-vdso.so.1" {
            continue;
        }
        let (soname, file) = name.split_once(" => ").ok_or("invalid glibc mapping")?;
        check(Path::new(file).is_absolute(), || {
            "relative provider path".into()
        })?;
        let path = canonical(Path::new(file))?;
        let lib = inspect_shared_library_elf64(&read(&path)?).map_err(|e| e.to_string())?;
        let direct = image.dt_needed.iter().any(|s| s == soname);
        check(
            lib.soname.as_deref() == Some(soname)
                && lib.machine == image.machine
                && (!direct || linked.contains(&path))
                && !libraries.contains_key(soname)
                && !providers.contains_key(file),
            || format!("ambiguous or substituted library {soname} at {file}"),
        )?;
        libraries.insert(
            soname.to_owned(),
            Provider {
                path,
                sha256: lib.elf_sha256,
                direct,
            },
        );
        providers.insert(file, (soname, lib.exported_dynsyms));
    }
    check(
        saw_loader
            && image
                .dt_needed
                .iter()
                .all(|s| s == loader_name || libraries.contains_key(s)),
        || "missing runtime dependency or interpreter".into(),
    )?;
    let prefix = format!("binding file {} [0] to ", binary.display());
    let mut bindings = BTreeMap::new();
    let mut unresolved_weak = image
        .undefined_weak_dynamic_symbols
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>();
    for line in log.lines() {
        let (_, detail) = line
            .trim()
            .split_once(":\t")
            .ok_or("unexpected glibc trace line")?;
        check(detail.starts_with("binding file "), || {
            format!("loader diagnostic: {detail}")
        })?;
        let Some(record) = detail.strip_prefix(&prefix) else {
            continue;
        };
        let (file, symbol) = record
            .split_once(" [0]: normal symbol `")
            .ok_or("unsupported binding kind")?;
        let (name, version) = symbol.split_once("' [").ok_or("missing provider version")?;
        let version = version
            .strip_suffix(']')
            .filter(|v| !v.is_empty())
            .ok_or("invalid provider version")?;
        let (soname, symbols) = providers
            .get(file)
            .ok_or_else(|| format!("unmapped provider of {name}"))?;
        check(symbols.contains(name), || {
            format!("missing {name} from {soname}")
        })?;
        let value = Binding {
            soname: (*soname).to_owned(),
            version: version.to_owned(),
        };
        if bindings
            .insert(name.to_owned(), value.clone())
            .is_some_and(|old| old != value)
        {
            return Err(format!("conflicting providers for {name}"));
        }
        unresolved_weak.remove(name);
    }
    // TLS relaxation can leave an undefined dynamic symbol but no
    // corresponding loader relocation. Retain every unresolved symbol.
    // Each strong global with an actual GLOB_DAT or JUMP_SLOT needs a
    // versioned dynamic binding in this exact process.
    let mut unresolved_global = BTreeSet::new();
    for name in &image.undefined_global_dynamic_symbols {
        if !bindings.contains_key(name) {
            check(!image.plt_imports.contains(name), || {
                format!("missing eager binding for {name}")
            })?;
            unresolved_global.insert(name.clone());
        }
    }
    Ok(LoadManifest {
        interpreter,
        libraries,
        bindings,
        unresolved_global,
        unresolved_weak,
    })
}
