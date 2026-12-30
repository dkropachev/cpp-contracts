//! Compile a header probe with the adapter's trusted driver invocation.
//! Only Clang output is read. No project executable is run.
use super::{bad, check, Rule};
use crate::VerifyError;
use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_exec::{
    bitfield::{compile_decision, Decision},
    llvm_ir::CompilerIdentity,
};
use contracts_frontend_cpp::probe::{dependencies, snapshot};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, sha256_file, strict_contained_path,
};
use contracts_sidecar::{scan_and_parse, ScanOptions, SidecarFile, TargetBlock};
use serde_json::{json, Value};
use std::{path::Path, process::Command};

#[derive(serde::Deserialize)]
#[serde(untagged)]
enum Request {
    Boolean(Rule),
    Count(super::zeros::Rule),
    Reverse(super::reverse::Rule),
}

pub struct Probe<'a> {
    pub root: &'a Path,
    pub include: &'a Path,
    pub profile: &'a str,
    pub compiler: &'a Value,
    pub flags: &'a [String],
}

impl Probe<'_> {
    pub fn verify_file(
        &self,
        command: impl Fn() -> Command,
        lowering: Option<&CompilerIdentity>,
    ) -> Result<Value, VerifyError> {
        let spec = strict_contained_path(self.root, "contracts/decisions.json")?;
        let text = read_regular_to_string(&spec)?;
        let rules: Vec<Request> = serde_json::from_str(&text)?;
        if rules.is_empty() {
            return Err(bad("empty decisions file"));
        }
        let (sidecars, _) = scan_and_parse(
            self.root,
            &ScanOptions {
                source_roots: vec!["include".into()],
                exclude_prefixes: vec![],
                paths: vec![],
                sidecar_root: None,
            },
        )?;
        let mut reports = std::collections::BTreeMap::new();
        let mut groups = std::collections::BTreeMap::new();
        for rule in rules {
            let id = match &rule {
                Request::Boolean(r) => &r.target_id,
                Request::Count(r) => &r.target_id,
                Request::Reverse(r) => &r.target_id,
            };
            let mut targets = sidecars
                .iter()
                .flat_map(|sc| sc.target_blocks.iter().map(move |t| (sc, t)))
                .filter(|(_, t)| {
                    &t.bind.id == id && t.effective_profiles.iter().any(|p| p == self.profile)
                });
            let (sc, t) = targets
                .next()
                .ok_or_else(|| bad("missing decision target"))?;
            if targets.next().is_some() || reports.contains_key(id) {
                return Err(bad("ambiguous or duplicate decision target"));
            }
            let report = match rule {
                Request::Boolean(rule) => self.run(&command, sc, t, rule, lowering)?,
                Request::Reverse(rule) => {
                    if lowering.is_some() {
                        return Err(bad("byte reversal requires a source probe"));
                    }
                    let (_, batch) = groups
                        .entry(&sc.source_relpath)
                        .or_insert_with(|| (sc, Vec::new()));
                    batch.push((rule, t));
                    continue;
                }
                Request::Count(rule) => {
                    if lowering.is_some() {
                        return Err(bad("zero count lowering is not supported"));
                    }
                    let target = command()
                        .args(self.flags)
                        .arg("-print-target-triple")
                        .output()?;
                    if !target.status.success() || target.stdout != b"x86_64-unknown-linux-gnu\n" {
                        return Err(bad("zero count needs the x86-64 Linux LP64 target"));
                    }
                    let (scope, _) = t
                        .qualified_name
                        .rsplit_once("::")
                        .ok_or_else(|| bad("missing count namespace"))?;
                    self.inspect(&command, sc, t, scope, |header, ast, binding| {
                        rule.prove(t, header, ast, binding)
                    })?
                }
            };
            reports.insert(t.bind.id.clone(), report);
        }
        for (sc, batch) in groups.into_values() {
            let target = command()
                .args(self.flags)
                .arg("-print-target-triple")
                .output()?;
            if !target.status.success() || target.stdout != b"x86_64-unknown-linux-gnu\n" {
                return Err(bad("byte reversal needs x86-64 Linux LP64"));
            }
            // Keep the complete translation unit so declaration IDs can
            // connect the C++ call to a definition or C linkage boundary.
            self.inspect_scope(&command, sc, batch[0].1, None, |header, ast, binding| {
                let unit: Value = serde_json::from_str(ast)?;
                let defs = super::reverse::Definitions::parse(header, &unit)?;
                for (rule, t) in batch {
                    if t.bind.owner.file != sc.source_relpath || reports.contains_key(&t.bind.id) {
                        return Err(bad("invalid or duplicate byte reversal target"));
                    }
                    let mut b = binding.clone();
                    b["target_id"] = json!(t.bind.id);
                    b["owner"] = json!(t.bind.owner);
                    b["name"] = json!(t.qualified_name);
                    b["block_sha256"] = json!(t.block_sha256);
                    let report = rule.prove(t, &defs, b)?;
                    reports.insert(t.bind.id.clone(), report);
                }
                Ok(Value::Null)
            })?;
        }
        if read_regular_to_string(&spec)? != text {
            return Err(bad("decision rules changed"));
        }
        Ok(
            json!({"profile":self.profile,"checks":reports,"rules_sha256":contracts_schema::sha256_bytes(text.as_bytes()),"whole_project_complete":false}),
        )
    }

    fn run(
        &self,
        command: impl Fn() -> Command,
        sidecar: &SidecarFile,
        t: &TargetBlock,
        rule: Rule,
        lowering: Option<&CompilerIdentity>,
    ) -> Result<Value, VerifyError> {
        let (scope, _) = t
            .qualified_name
            .rsplit_once("::")
            .and_then(|(owner, _)| owner.rsplit_once("::"))
            .ok_or_else(|| bad("missing namespace"))?;
        self.inspect(command, sidecar, t, scope, |header, ast, binding| {
            self.prove(header, ast, binding, t, rule, lowering)
        })
    }

    fn prove(
        &self,
        header: &Path,
        ast: &str,
        mut binding: Value,
        t: &TargetBlock,
        rule: Rule,
        lowering: Option<&CompilerIdentity>,
    ) -> Result<Value, VerifyError> {
        let proof = check(rule, t, header, ast)?;
        let mut premises = vec![
            "The selected Clang definition and field layout apply to this call.",
            "The receiver is live with initialized storage and no interfering writes.",
        ];
        if proof.rule.field.contains('.') {
            premises.push(
                "A live variant of the anonymous union is active and its common first field is initialized.",
            );
        }
        binding["premises"] = json!(premises);
        let mut report = json!({"binding":binding,"check":proof,"status":"violated","executable_outcome":"unproved"});
        if proof.counterexamples.is_empty() {
            let project = proof.project(&binding)?;
            let receipt = AnTTRunner::discover()?.verify_project(&project)?;
            receipt.verify_integrity()?;
            if receipt.verdict != DualKernelVerdict::Passed
                || receipt.allow_axioms_used
                || receipt.allow_holes_used
                || receipt.dual_kernel.shown_theorems != project.shown_theorems
                || receipt.dual_kernel.axioms_none_count != proof.cases * 4
            {
                return Err(bad(&format!(
                    "kernel rejected finite proof: {:?}",
                    receipt.elaboration
                )));
            }
            report["antt_receipt"] = json!(receipt);
            if let Some(compiler) = lowering {
                if json!(compiler) != *self.compiler {
                    return Err(bad("different lowering compiler"));
                }
                let name = header
                    .strip_prefix(self.include)
                    .ok()
                    .and_then(Path::to_str)
                    .ok_or_else(|| bad("invalid decision header"))?;
                let dir = tempfile::tempdir()?;
                let policy = Decision {
                    field: &proof.rule.field,
                    width: proof.rule.bits.into(),
                    accepted: &proof.rule.accepted,
                };
                let mut compiled = compile_decision(
                    dir.path(),
                    compiler,
                    self.flags,
                    self.include,
                    name,
                    &t.qualified_name,
                    policy,
                )
                .map_err(|e| bad(&e.to_string()))?;
                compiled["source_receipt_sha256"] = json!(canonical_json_sha256(&receipt)?);
                report["linked_probe"] = compiled;
            }
            report["status"] = json!("conditional");
        }
        Ok(report)
    }

    pub(crate) fn inspect(
        &self,
        command: impl Fn() -> Command,
        sidecar: &SidecarFile,
        t: &TargetBlock,
        scope: &str,
        check: impl FnOnce(&Path, &str, Value) -> Result<Value, VerifyError>,
    ) -> Result<Value, VerifyError> {
        self.inspect_scope(command, sidecar, t, Some(scope), check)
    }

    fn inspect_scope(
        &self,
        command: impl Fn() -> Command,
        sidecar: &SidecarFile,
        t: &TargetBlock,
        scope: Option<&str>,
        check: impl FnOnce(&Path, &str, Value) -> Result<Value, VerifyError>,
    ) -> Result<Value, VerifyError> {
        if sidecar.source_relpath != t.bind.owner.file
            || !t.effective_profiles.iter().any(|p| p == self.profile)
        {
            return Err(bad("target outside selected header or profile"));
        }
        let header = strict_contained_path(self.root, &sidecar.source_relpath)?;
        let input = strict_contained_path(self.root, &sidecar.relpath)?;
        let digest = sha256_file(&header)?;
        let name = header
            .strip_prefix(self.include)
            .ok()
            .and_then(|p| p.to_str())
            .ok_or_else(|| bad("outside include root"))?;
        if !name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_./-".contains(&c))
        {
            return Err(bad("unsupported include spelling"));
        }
        if scope.is_some_and(str::is_empty) {
            return Err(bad("empty namespace"));
        }
        let source = format!("#include <{name}>\n");
        let new_command = || {
            let mut c = command();
            c.args(self.flags).arg("-I").arg(self.include);
            c
        };
        let before = snapshot(self.root, &mut new_command(), &source)?;
        let temp = tempfile::tempdir()?;
        let unit = temp.path().join("probe.cc");
        let dep = temp.path().join("probe.d");
        std::fs::write(&unit, &source)?;
        let mut compiler = new_command();
        compiler.args(["-Xclang", "-ast-dump=json"]);
        if let Some(scope) = scope {
            compiler
                .arg("-Xclang")
                .arg(format!("-ast-dump-filter={scope}"));
        }
        let output = compiler
            .args(["-fsyntax-only", "-MD", "-MT", "decision", "-MF"])
            .arg(&dep)
            .arg(&unit)
            .output()?;
        if !output.status.success() {
            return Err(bad(&String::from_utf8_lossy(&output.stderr)));
        }
        let deps = dependencies(self.root, &unit, &dep, "decision:")?;
        if deps.get(&sidecar.source_relpath) != Some(&digest)
            || canonical_json_sha256(&deps)? != before.dependencies_sha256
        {
            return Err(bad("unexpected compiler dependencies"));
        }
        let ast = std::str::from_utf8(&output.stdout).map_err(|_| bad("malformed Clang output"))?;
        let binding = json!({"profile":self.profile,"target_id":t.bind.id,"name":t.qualified_name,
            "owner":t.bind.owner,"block_sha256":t.block_sha256,"sidecar_sha256":sidecar.sha256,
            "source_sha256":digest,"compiler":self.compiler,"flags":self.flags,"probe":source,"probe_inputs":before});

        let report = check(&header, ast, binding)?;
        if sha256_file(&input)? != sidecar.sha256
            || sha256_file(&header)? != digest
            || before != snapshot(self.root, &mut new_command(), &source)?
        {
            return Err(bad("source or dependency changed during verification"));
        }
        Ok(report)
    }
}
