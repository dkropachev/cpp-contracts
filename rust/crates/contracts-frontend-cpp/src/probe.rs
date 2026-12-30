//! Reconstruct the inputs of an isolated C++ include probe. Dependency
//! discovery is repeated to catch new files earlier in the include path.
use crate::{native_replay::parse_make_depfile, CppFrontendError};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, sha256_bytes, sha256_file, strict_contained_path,
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, path::Path, process::Command};

fn fail(message: impl ToString) -> CppFrontendError {
    CppFrontendError::NativeReplay(message.to_string())
}

/// Use the logical include path as key and read the resolved file. Keep system
/// headers in the closure. The generated translation unit is bound separately.
pub fn dependencies(
    root: &Path,
    source: &Path,
    depfile: &Path,
    target: &str,
) -> Result<BTreeMap<String, String>, CppFrontendError> {
    let mut files = BTreeMap::new();
    let mut found = false;
    for file in parse_make_depfile(&read_regular_to_string(depfile)?, target)? {
        let path = Path::new(&file);
        if path == source {
            found = true;
            continue;
        }
        if !path.is_absolute() {
            return Err(fail(format!("relative probe dependency {file}")));
        }
        let name = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let sha = sha256_file(&path.canonicalize().map_err(fail)?)?;
        if files.insert(name, sha).is_some() {
            return Err(fail(format!("duplicate probe dependency {file}")));
        }
    }
    if !found || files.is_empty() {
        return Err(fail("incomplete probe dependencies"));
    }
    Ok(files)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProbeInputs {
    pub dependencies_sha256: String,
    pub preprocessed_sha256: String,
    pub probe_sha256: String,
}

/// A file checked in a particular include context. A private header
/// may need the declarations and macros of an owning translation unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncludeProbe {
    pub probe: String,
    pub probe_inputs: ProbeInputs,
    pub source_sha256: String,
}

/// Select the include context from project data on both extraction and
/// replay. The compiler must actually read both files from the project.
/// For standalone files pass the same path for target and owner.
pub fn snapshot_include(
    root: &Path,
    compiler: &mut Command,
    target: &str,
    owner: &str,
) -> Result<IncludeProbe, CppFrontendError> {
    snapshot_include_with_preamble(root, compiler, target, owner, "")
}

/// Like [`snapshot_include`], prepending a deterministic preprocessor `preamble`
/// (such as a library API compatibility macro) before `#include "{owner}"`.
/// Both `target` and `owner` must still appear in the live dependency closure.
pub fn snapshot_include_with_preamble(
    root: &Path,
    compiler: &mut Command,
    target: &str,
    owner: &str,
    preamble: &str,
) -> Result<IncludeProbe, CppFrontendError> {
    if owner.contains(['"', '\r', '\n']) {
        return Err(fail("invalid include name"));
    }
    let target_path = strict_contained_path(root, target)?;
    let owner_path = strict_contained_path(root, owner)?;
    let probe = format!("{preamble}#include \"{owner}\"\n");
    let (probe_inputs, deps) = snapshot_with_dependencies(root, compiler, &probe)?;
    let source_sha256 = sha256_file(&target_path)?;
    if deps.get(target) != Some(&source_sha256)
        || deps.get(owner) != Some(&sha256_file(&owner_path)?)
    {
        return Err(fail(format!(
            "missing or changed {target} in probe of {owner}"
        )));
    }
    Ok(IncludeProbe {
        probe,
        probe_inputs,
        source_sha256,
    })
}

/// The adapter supplies its pinned compiler command with the same flags
/// and absolute include paths as extraction. Use a stable filename for
/// preprocessor line markers. A change requires a fresh extraction.
pub fn snapshot(
    root: &Path,
    compiler: &mut Command,
    source: &str,
) -> Result<ProbeInputs, CppFrontendError> {
    Ok(snapshot_with_dependencies(root, compiler, source)?.0)
}

fn snapshot_with_dependencies(
    root: &Path,
    compiler: &mut Command,
    source: &str,
) -> Result<(ProbeInputs, BTreeMap<String, String>), CppFrontendError> {
    let work = tempfile::tempdir().map_err(fail)?;
    std::fs::write(work.path().join("probe.cc"), source).map_err(fail)?;
    let out = compiler
        .current_dir(work.path())
        .args(["-E", "-MD", "-MT", "probe", "-MF", "probe.d", "probe.cc"])
        .output()
        .map_err(fail)?;
    if !out.status.success() || out.stdout.is_empty() {
        return Err(fail(format!(
            "probe preprocessing failed: {}",
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    let deps = dependencies(
        root,
        Path::new("probe.cc"),
        &work.path().join("probe.d"),
        "probe:",
    )?;
    let inputs = ProbeInputs {
        dependencies_sha256: canonical_json_sha256(&deps)?,
        preprocessed_sha256: sha256_bytes(&out.stdout),
        probe_sha256: sha256_bytes(source.as_bytes()),
    };
    Ok((inputs, deps))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::write;

    #[test]
    fn require_probe_and_absolute_headers() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let dep = root.join("deps");
        let header = root.join("h.hh");
        write(&header, "").unwrap();
        let read = || dependencies(root, Path::new("probe.cc"), &dep, "probe:");
        for bad in [
            "probe: probe.cc",
            "probe: probe.cc h.hh",
            &format!("probe: {}", header.display()),
        ] {
            write(&dep, bad).unwrap();
            assert!(read().is_err());
        }
        write(&dep, format!("probe: probe.cc {}", header.display())).unwrap();
        assert_eq!(read().unwrap()["h.hh"], sha256_bytes(b""));
    }

    #[test]
    fn private_header_requires_the_selected_owner_and_actual_dependency() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none()
            && Command::new("clang++").arg("--version").output().is_err()
        {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        let header = "using alias = VALUE;\n";
        let context = "#define VALUE int\n#include \"detail.hh\"\n";
        write(root.join("detail.hh"), header).unwrap();
        write(root.join("one.cc"), context).unwrap();
        write(root.join("two.cc"), context).unwrap();
        let read = |owner| {
            snapshot_include(
                &root,
                Command::new("clang++").arg("-I").arg(&root),
                "detail.hh",
                owner,
            )
        };
        let initial = read("one.cc").unwrap();
        assert_eq!(initial.source_sha256, sha256_bytes(header.as_bytes()));
        assert_ne!(initial, read("two.cc").unwrap());
        write(root.join("one.cc"), format!("{context}// changed")).unwrap();
        assert_ne!(initial, read("one.cc").unwrap());
        write(root.join("one.cc"), "// no include").unwrap();
        assert!(read("one.cc").is_err());
        assert!(read("../two.cc").is_err());
        assert!(read("two.cc\"\n").is_err());
    }

    #[test]
    fn replay_tracks_macro_selected_headers_include_precedence_and_expansion() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none()
            && Command::new("clang++").arg("--version").output().is_err()
        {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let first = root.join("first");
        std::fs::create_dir(&first).unwrap();
        let header = root.join("h.hh");
        write(&header, "int n = VALUE;\n").unwrap();
        let source = "#define HEADER <h.hh>\n#include HEADER\n";
        let read = |value| {
            snapshot(
                root,
                Command::new("clang++")
                    .arg("-I")
                    .arg(&first)
                    .arg("-isystem")
                    .arg(root)
                    .arg(format!("-DVALUE={value}")),
                source,
            )
        };
        let initial = read(1).unwrap();
        write(root.join("unrelated.hh"), "").unwrap();
        assert_eq!(initial, read(1).unwrap());
        let expanded = read(2).unwrap();
        assert_eq!(initial.dependencies_sha256, expanded.dependencies_sha256);
        assert_ne!(initial.preprocessed_sha256, expanded.preprocessed_sha256);
        write(first.join("h.hh"), "int n = VALUE;\n").unwrap();
        assert_ne!(
            initial.dependencies_sha256,
            read(1).unwrap().dependencies_sha256
        );
        std::fs::remove_file(first.join("h.hh")).unwrap();
        write(&header, "int m = VALUE;\n").unwrap();
        assert_ne!(
            initial.dependencies_sha256,
            read(1).unwrap().dependencies_sha256
        );
        std::fs::remove_file(header).unwrap();
        assert!(read(1).is_err());
    }
}
