//! Explicit build manifests keep ordinary protocol checks compiler-free.
use contracts_exec::llvm_ir::{
    extract_llvm_ir, scalar::ScalarFunction, BuildProfile, CompilerIdentity,
};
use contracts_schema::{
    read_regular_to_string, reject_symlink_ancestors, sha256_file, strict_contained_path,
    ProjectLanguage, ProofStatus,
};
use contracts_verify::protocol::{check_protocol, Finding, Protocol, Report, TransitionDomain};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    model: String,
    events: Vec<String>,
    implementations: Vec<Implementation>,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Implementation {
    name: String,
    language: ProjectLanguage,
    source: String,
    profile: String,
    initial: String,
    step: String,
}

#[derive(Debug, Serialize)]
struct Evidence {
    compiler: CompilerIdentity,
    flags: Vec<String>,
    source_sha256: String,
    llvm_ir_sha256: String,
    #[serde(flatten)]
    binding: Implementation,
}

#[derive(Debug, Serialize)]
pub(crate) struct ProtocolReport {
    #[serde(flatten)]
    pub model: Report,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    events: Vec<String>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub builds: BTreeMap<String, Finding>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    llvm_inputs: BTreeMap<String, Evidence>,
}

fn read<T: DeserializeOwned>(root: &Path, file: &str) -> Result<T, String> {
    let path = strict_contained_path(root, file).map_err(|e| e.to_string())?;
    let data = read_regular_to_string(&path).map_err(|e| e.to_string())?;
    serde_json::from_str(&data).map_err(|e| format!("{file}: {e}"))
}

pub(crate) fn check(root: &Path, file: &Path, build: bool) -> Result<ProtocolReport, String> {
    reject_symlink_ancestors(root, None).map_err(|e| e.to_string())?;
    let root = root.canonicalize().map_err(|e| e.to_string())?;
    let file = file.to_str().ok_or("expected UTF-8 model path")?;
    let manifest: Option<Manifest> = if build {
        Some(read(&root, file)?)
    } else {
        None
    };
    let spec: Protocol = read(&root, manifest.as_ref().map_or(file, |m| &m.model))?;
    let mut report = ProtocolReport {
        model: check_protocol(&spec).map_err(|e| e.to_string())?,
        events: vec![],
        builds: BTreeMap::new(),
        llvm_inputs: BTreeMap::new(),
    };
    let Some(manifest) = manifest else {
        return Ok(report);
    };
    let domain = TransitionDomain::new(&spec, &manifest.events).map_err(|e| e.to_string())?;
    if !(1..=32).contains(&manifest.implementations.len()) {
        return Err("expected 1 to 32 protocol implementations".into());
    }
    report.events = manifest.events;
    report.model.scope = "model-and-llvm-transitions";
    let mut names = BTreeSet::new();
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for binding in manifest.implementations {
        if binding.name.trim().is_empty() || !names.insert(binding.name.clone()) {
            return Err("invalid or duplicate implementation name".into());
        }
        let path = strict_contained_path(&root, &binding.source).map_err(|e| e.to_string())?;
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
        if !matches!(
            (binding.language, ext),
            (ProjectLanguage::Cpp, "cpp" | "cc" | "cxx") | (ProjectLanguage::Rust, "rs")
        ) {
            return Err(format!(
                "unexpected {} source extension: {ext}",
                binding.language
            ));
        }
        groups
            .entry((path, binding.profile.clone()))
            .or_default()
            .push(binding);
    }
    let temp = tempfile::tempdir().map_err(|e| e.to_string())?;
    for ((path, profile), bindings) in groups {
        let profile = BuildProfile::standard(bindings[0].language, &profile, None)
            .map_err(|e| e.to_string())?;
        let output = extract_llvm_ir(&path, &temp.path().join("module.ll"), &profile, &[])
            .map_err(|e| e.to_string())?;
        let receipt = output.receipt;
        if sha256_file(&path).map_err(|e| e.to_string())? != receipt.source_sha256 {
            return Err(format!("{} changed during compilation", path.display()));
        }
        for binding in bindings {
            let mut budget = 2_000_000;
            let init = (|| {
                let start = ScalarFunction::new(&output.module, &binding.initial, 0)?;
                let step = ScalarFunction::new(&output.module, &binding.step, 2)?;
                Ok::<_, contracts_exec::ExecError>((start.eval(&[], &mut budget)?, step))
            })();
            let finding = match init {
                Err(e) => Finding::unsupported(e.to_string()),
                Ok((initial, step)) => domain.compare(initial, |state, input| {
                    step.eval(&[state, input], &mut budget)
                        .map(|to| (to != u32::MAX).then_some(to))
                        .map_err(|e| e.to_string())
                }),
            };
            report.model.passed &= finding.outcome == ProofStatus::Conditional;
            report.builds.insert(binding.name.clone(), finding);
            report.llvm_inputs.insert(
                binding.name.clone(),
                Evidence {
                    compiler: receipt.compiler.clone(),
                    flags: receipt.flags.clone(),
                    source_sha256: receipt.source_sha256.clone(),
                    llvm_ir_sha256: receipt.llvm_ir_sha256.clone(),
                    binding,
                },
            );
        }
    }
    Ok(report)
}
