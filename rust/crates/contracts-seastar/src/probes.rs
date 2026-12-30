//! Bind isolated Clang probes to their live preprocessor inputs.
use crate::SeastarError;
use contracts_exec::llvm_ir::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::probe::{snapshot, ProbeInputs};
use serde_json::Value;
use std::path::Path;

// Generated HTTP parser headers are absent in a source-only checkout.
// Include the implementation fragment through its owning public header.
// Other headers can depend on the surrounding batch for declarations.
const GENERATED_DEPENDENTS: &[&str] = &[
    "seastar/core/prometheus.hh",
    "seastar/http/httpd.hh",
    "seastar/http/internal/content_source.hh",
    "seastar/websocket/server.hh",
];

pub(crate) fn batch_header(header: &str, generated: bool) -> Option<&str> {
    match header {
        h if !generated && GENERATED_DEPENDENTS.contains(&h) => None,
        "seastar/core/iostream-impl.hh" => Some("seastar/core/iostream.hh"),
        _ => Some(header),
    }
}

pub(crate) struct Batch<'a> {
    pub profile: &'a str,
    pub flags: Vec<String>,
    pub generated: bool,
}

impl<'a> Batch<'a> {
    // Include the generated context even if no supported equation was
    // selected in one of those headers. That makes the real dependencies
    // part of the replay fingerprint without adding any target credit.
    pub fn headers(&self) -> std::collections::BTreeSet<String> {
        GENERATED_DEPENDENTS
            .iter()
            .filter(|_| self.generated)
            .map(|h| format!("#include <{h}>\n"))
            .collect()
    }
    pub fn new(profile: &'a str, builds: Option<&Path>) -> Result<Self, SeastarError> {
        let mut flags = crate::gate::flags(profile)?;
        if let Some(path) = builds {
            let generated =
                contracts_schema::strict_contained_path(path, &format!("{profile}/gen/include"))?;
            let generated = generated
                .canonicalize()
                .map_err(|e| SeastarError::FullVerify(e.to_string()))?;
            for name in ["chunk_parsers", "request_parser", "response_parser"] {
                let header = contracts_schema::strict_contained_path(
                    &generated,
                    &format!("seastar/http/{name}.hh"),
                )?;
                contracts_schema::sha256_file(&header)?;
            }
            let proto =
                contracts_schema::strict_contained_path(path, &format!("{profile}/gen/src"))?;
            let proto = proto
                .canonicalize()
                .map_err(|e| SeastarError::FullVerify(e.to_string()))?;
            contracts_schema::sha256_file(&contracts_schema::strict_contained_path(
                &proto,
                "proto/metrics2.pb.h",
            )?)?;
            for dir in [proto, generated] {
                flags.push("-idirafter".into());
                flags.push(
                    dir.to_str()
                        .ok_or_else(|| {
                            SeastarError::FullVerify("non-UTF8 generated include path".into())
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
) -> Result<ProbeInputs, SeastarError> {
    Ok(snapshot(
        root,
        compiler_command(compiler)
            .args(flags)
            .arg("-I")
            .arg(root.join("include")),
        source,
    )?)
}

pub(crate) fn replay(
    root: &Path,
    batch: &Batch<'_>,
    gate: &Value,
    member: &Value,
    deleted: &Value,
    deleted_batch: &Value,
    decisions: Option<&Value>,
) -> Result<(), SeastarError> {
    let profile = batch.profile;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    let flags = crate::gate::flags(profile)?;
    let fail = || {
        SeastarError::FullVerify(format!(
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
    for (report, key, saved) in [
        (
            &gate["evidence"]["deleted_copy"],
            "probe",
            &gate["evidence"]["probe_inputs"],
        ),
        (deleted, "positive_probe", &deleted["positive_inputs"]),
        (deleted, "negative_probe", &deleted["negative_inputs"]),
    ] {
        let source = report[key].as_str().ok_or_else(fail)?;
        let fresh = inputs(root, &compiler, &flags, source)?;
        if serde_json::to_value(fresh)? != *saved {
            return Err(fail());
        }
    }
    let spec = root.join("contracts/decisions.json");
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
fn generated_batch_needs_the_selected_profile_and_all_parser_headers() {
    let work = tempfile::tempdir().unwrap();
    let root = work.path();
    let generated = root.join("c++23-dev/gen/include/seastar/http");
    std::fs::create_dir_all(&generated).unwrap();
    for name in ["chunk_parsers", "response_parser", "request_parser"] {
        assert!(Batch::new("c++23-dev", Some(root)).is_err());
        std::fs::write(generated.join(format!("{name}.hh")), "// generated").unwrap();
    }
    assert!(Batch::new("c++23-dev", Some(root)).is_err());
    let proto = root.join("c++23-dev/gen/src/proto");
    std::fs::create_dir_all(&proto).unwrap();
    std::fs::write(proto.join("metrics2.pb.h"), "// generated").unwrap();
    let batch = Batch::new("c++23-dev", Some(root)).unwrap();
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
    assert_eq!(batch.headers().len(), 4);
    assert!(Batch::new("c++23-dev", None).unwrap().headers().is_empty());
    assert!(Batch::new("c++26-dev", Some(root)).is_err());
    assert_eq!(batch_header("seastar/http/httpd.hh", false), None);
    assert_eq!(
        batch_header("seastar/http/httpd.hh", true),
        Some("seastar/http/httpd.hh")
    );
    assert_eq!(
        batch_header("seastar/core/iostream-impl.hh", true),
        Some("seastar/core/iostream.hh")
    );
}
