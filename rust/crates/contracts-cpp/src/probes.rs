//! Bind isolated Clang probes to their live preprocessor inputs.

use crate::project::CppProjectConfig;
use crate::CppError;
use contracts_exec::llvm_ir::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::probe::{snapshot, ProbeInputs};
use serde_json::Value;
use std::path::Path;

pub(crate) fn batch_header<'a>(
    project: &'a CppProjectConfig,
    header: &'a str,
    generated: bool,
) -> Option<&'a str> {
    if !generated
        && project
            .probes
            .generated_dependent_headers
            .iter()
            .any(|h| h == header)
    {
        return None;
    }
    if let Some(redirect) = project.probes.header_redirects.get(header) {
        return Some(redirect.as_str());
    }
    Some(header)
}

pub(crate) struct Batch<'a> {
    pub profile: &'a str,
    pub flags: Vec<String>,
    pub generated: bool,
}

impl<'a> Batch<'a> {
    /// Include generated-dependent headers even if no supported equation was
    /// selected in one of those headers, binding real generated dependencies
    /// into the replay fingerprint without adding any target credit.
    pub fn headers(&self, project: &CppProjectConfig) -> std::collections::BTreeSet<String> {
        project
            .probes
            .generated_dependent_headers
            .iter()
            .filter(|_| self.generated)
            .map(|h| format!("#include <{h}>\n"))
            .collect()
    }

    pub fn new(
        contracts_root: &Path,
        project: &CppProjectConfig,
        profile: &'a str,
        builds: Option<&Path>,
    ) -> Result<Self, CppError> {
        let mut flags = project.profile_flags(contracts_root, profile)?;
        if let Some(path) = builds {
            let mut dirs = Vec::new();
            for spec in &project.probes.generated_build_dirs {
                let dir_rel = format!("{profile}/{}", spec.subdir);
                let dir = contracts_schema::strict_contained_path(path, &dir_rel)?;
                let dir = dir
                    .canonicalize()
                    .map_err(|e| CppError::FullVerify(e.to_string()))?;
                for req in &spec.required_files {
                    let header = contracts_schema::strict_contained_path(&dir, req)?;
                    contracts_schema::sha256_file(&header)?;
                }
                dirs.push(dir);
            }
            // Reverse order preserves earlier `-idirafter` search precedence
            // (later dirs like gen/src before gen/include as configured).
            for dir in dirs.into_iter().rev() {
                flags.push("-idirafter".into());
                flags.push(
                    dir.to_str()
                        .ok_or_else(|| {
                            CppError::FullVerify("non-UTF8 generated include path".into())
                        })?
                        .into(),
                );
            }
        }
        Ok(Self {
            profile,
            flags,
            generated: builds.is_some(),
        })
    }
}

pub(crate) fn inputs(
    root: &Path,
    compiler: &CompilerIdentity,
    flags: &[String],
    source: &str,
) -> Result<ProbeInputs, CppError> {
    Ok(snapshot(
        root,
        compiler_command(compiler)
            .args(flags)
            .arg("-I")
            .arg(root.join("include")),
        source,
    )?)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn replay(
    root: &Path,
    contracts_root: &Path,
    project: &CppProjectConfig,
    batch: &Batch<'_>,
    gate: Option<&Value>,
    member: &Value,
    deleted: Option<&Value>,
    deleted_batch: &Value,
    decisions: Option<&Value>,
) -> Result<(), CppError> {
    let profile = batch.profile;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    let flags = project.profile_flags(contracts_root, profile)?;
    let fail = || {
        CppError::FullVerify(format!(
            "compiler or preprocessor inputs changed in {profile}, repeat extraction"
        ))
    };
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail());
    }
    crate::dispatch::replay(&member["evidence"])?;
    let mut sha_cache = std::collections::BTreeMap::new();
    let live_tree = crate::exits::include_tree_sha256(root, &batch.flags)?;
    for evidence in [&member["evidence"], &deleted_batch["evidence"]] {
        if evidence.is_null() {
            continue;
        }
        let source = evidence["probe"].as_str().ok_or_else(fail)?;
        if evidence["flags"] != serde_json::json!(batch.flags) {
            return Err(fail());
        }
        if let (Some(saved_tree), Some(dep_paths_v)) = (
            evidence.get("include_tree_sha256").and_then(Value::as_str),
            evidence.get("dep_paths").and_then(Value::as_array),
        ) {
            if saved_tree != live_tree
                || evidence["probe_inputs"]["probe_sha256"].as_str()
                    != Some(contracts_schema::sha256_bytes(source.as_bytes()).as_str())
            {
                return Err(fail());
            }
            let dep_paths: Vec<&str> = dep_paths_v
                .iter()
                .map(|v| v.as_str().ok_or_else(fail))
                .collect::<Result<Vec<_>, _>>()?;
            let expected_deps_sha = evidence["probe_inputs"]["dependencies_sha256"]
                .as_str()
                .ok_or_else(fail)?;
            crate::exits::verify_dep_paths_replay(
                root,
                &dep_paths,
                expected_deps_sha,
                &mut sha_cache,
                &format!("batch probe in {profile}"),
            )?;
        } else if serde_json::to_value(inputs(root, &compiler, &batch.flags, source)?)?
            != evidence["probe_inputs"]
        {
            return Err(fail());
        }
    }
    if let Some(gate) = gate {
        let source = gate["evidence"]["deleted_copy"]["probe"]
            .as_str()
            .ok_or_else(fail)?;
        let fresh = inputs(root, &compiler, &flags, source)?;
        if serde_json::to_value(fresh)? != gate["evidence"]["probe_inputs"] {
            return Err(fail());
        }
    }
    if let Some(deleted) = deleted {
        for (key, saved) in [
            ("positive_probe", &deleted["positive_inputs"]),
            ("negative_probe", &deleted["negative_inputs"]),
        ] {
            let source = deleted[key].as_str().ok_or_else(fail)?;
            let fresh = inputs(root, &compiler, &flags, source)?;
            if serde_json::to_value(fresh)? != *saved {
                return Err(fail());
            }
        }
    }
    let spec = contracts_root.join("contracts/decisions.json");
    if spec.try_exists().map_err(|_| fail())? != decisions.is_some() {
        return Err(fail());
    }
    if let Some(report) = decisions {
        if report["rules_sha256"] != contracts_schema::sha256_file(&spec)? {
            return Err(fail());
        }
        for result in report["checks"].as_object().ok_or_else(fail)?.values() {
            let binding = &result["binding"];
            let source = binding["probe"].as_str().ok_or_else(fail)?;
            if serde_json::to_value(inputs(root, &compiler, &flags, source)?)?
                != binding["probe_inputs"]
            {
                return Err(fail());
            }
        }
    }
    Ok(())
}

#[test]
fn generated_batch_needs_the_selected_profile_and_all_required_headers() {
    let work = tempfile::tempdir().unwrap();
    let root = work.path();
    let mut project = CppProjectConfig::default();
    project.coverage.declared_profiles = vec!["c++23-dev".into(), "c++26-dev".into()];
    project.probes.generated_dependent_headers = vec!["demo/a.hh".into(), "demo/b.hh".into()];
    project
        .probes
        .header_redirects
        .insert("demo/impl.hh".into(), "demo/public.hh".into());
    project
        .probes
        .generated_build_dirs
        .push(crate::project::GeneratedBuildDirSpec {
            subdir: "gen/include".into(),
            required_files: vec!["demo/gen1.hh".into(), "demo/gen2.hh".into()],
        });
    project
        .probes
        .generated_build_dirs
        .push(crate::project::GeneratedBuildDirSpec {
            subdir: "gen/src".into(),
            required_files: vec!["proto/msg.pb.h".into()],
        });

    let generated = root.join("c++23-dev/gen/include/demo");
    std::fs::create_dir_all(&generated).unwrap();
    for name in ["gen1", "gen2"] {
        assert!(Batch::new(root, &project, "c++23-dev", Some(root)).is_err());
        std::fs::write(generated.join(format!("{name}.hh")), "// generated").unwrap();
    }
    assert!(Batch::new(root, &project, "c++23-dev", Some(root)).is_err());
    let proto = root.join("c++23-dev/gen/src/proto");
    std::fs::create_dir_all(&proto).unwrap();
    std::fs::write(proto.join("msg.pb.h"), "// generated").unwrap();
    let batch = Batch::new(root, &project, "c++23-dev", Some(root)).unwrap();
    assert!(batch.flags.contains(
        &proto
            .parent()
            .unwrap()
            .canonicalize()
            .unwrap()
            .display()
            .to_string()
    ));
    assert!(batch.generated);
    assert_eq!(batch.headers(&project).len(), 2);
    assert!(Batch::new(root, &project, "c++23-dev", None)
        .unwrap()
        .headers(&project)
        .is_empty());
    assert!(Batch::new(root, &project, "c++26-dev", Some(root)).is_err());
    assert_eq!(batch_header(&project, "demo/a.hh", false), None);
    assert_eq!(
        batch_header(&project, "demo/a.hh", true),
        Some("demo/a.hh")
    );
    assert_eq!(
        batch_header(&project, "demo/impl.hh", true),
        Some("demo/public.hh")
    );
}
