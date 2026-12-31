//! Bind semantic operations to live in-class definitions. This inventory
//! deliberately retains unmodeled calls and exceptional paths as proof gaps.
use super::*;
use contracts_frontend_cpp::transitions::{Flow, Receiver};

pub struct Record {
    targets: Vec<TargetBlock>,
    flows: BTreeMap<String, Flow>,
    definitions: Vec<(String, Value)>,
    pub text: String,
    pub source_sha256: String,
    pub inputs: String,
    pub compiled: BTreeMap<(String, mutations::Edit), Value>,
}

fn collect(
    record: &Value,
    scope: &str,
    out: &mut Vec<(String, Value)>,
    flows: &mut BTreeMap<String, Flow>,
) {
    let receiver = Receiver::extract(record);
    for member in record["inner"].as_array().into_iter().flatten() {
        if member["isImplicit"] == true {
            continue;
        }
        let Some(name) = member["name"].as_str() else {
            continue;
        };
        let qualified = format!("{scope}::{name}");
        if member["kind"] == "CXXRecordDecl" && member["completeDefinition"] == true {
            collect(member, &qualified, out, flows);
        } else if member["mangledName"].is_string()
            && member["inner"]
                .as_array()
                .is_some_and(|body| body.iter().any(|node| node["kind"] == "CompoundStmt"))
        {
            if let Some(id) = member["id"].as_str() {
                flows.insert(id.to_owned(), receiver.lower(member));
            }
            out.push((qualified, member.clone()));
        }
    }
}

impl CompilationInputs {
    pub fn record_methods(
        &mut self,
        root: &Path,
        binding: &Implementation,
        profile: &str,
        flags: &[String],
        edit: Option<&str>,
    ) -> Result<Record, ScalarError> {
        contracts_frontend_cpp::exits::check_streamed_abi(flags)
            .map_err(|e| ScalarError::Unsupported(e.to_string()))?;
        let root = std::path::absolute(root).map_err(|e| e.to_string())?;
        let src = strict_contained_path(&root, &binding.source).map_err(|e| e.to_string())?;
        let spec = strict_contained_path(&root, &binding.sidecar).map_err(|e| e.to_string())?;
        let read = |path: &Path| read_regular_to_string(path).map_err(|e| e.to_string());
        let sc = parse_sidecar_str(&binding.sidecar, &read(&spec)?, Some(&binding.source))
            .map_err(|e| e.to_string())?;
        self.record(&spec, &sc.sha256)?;
        let text = read(&src)?;
        self.record(&src, &contracts_schema::sha256_bytes(text.as_bytes()))?;
        let ((definitions, flows), source_sha256, inputs) = ast(
            Compile {
                inputs: self,
                root: &root,
                src: &src,
                profile,
                flags,
                sidecar_sha: &sc.sha256,
            },
            edit,
            Some(&binding.record),
            |reader| {
                let mut definitions = vec![];
                let mut flows = BTreeMap::new();
                for node in serde_json::Deserializer::from_reader(reader).into_iter::<Value>() {
                    let node = node.map_err(|e| e.to_string())?;
                    if node["kind"] == "CXXRecordDecl"
                        && node["completeDefinition"] == true
                        && node["loc"]["file"].as_str() == src.to_str()
                        && node["name"].as_str() == binding.record.rsplit("::").next()
                    {
                        collect(&node, &binding.record, &mut definitions, &mut flows);
                    }
                }
                Ok((definitions, flows))
            },
        )?;
        let targets = sc
            .target_blocks
            .into_iter()
            .filter(|t| {
                t.bind.owner.file == binding.source
                    && t.effective_profiles.iter().any(|p| p == profile)
            })
            .collect();
        Ok(Record {
            compiled: BTreeMap::new(),
            targets,
            flows,
            definitions,
            text: edit.map(str::to_owned).unwrap_or(text),
            source_sha256,
            inputs,
        })
    }
}

impl Record {
    pub fn sites(&self, method: &Method) -> Result<mutations::Sites, String> {
        let definition = self.definition(method)?;
        let mut sites = mutations::Sites::discover(&self.text, definition);
        sites.constructors(&self.text, definition, &self.definitions);
        Ok(sites)
    }

    pub fn definition(&self, method: &Method) -> Result<&Value, String> {
        let mut targets = self
            .targets
            .iter()
            .filter(|t| t.bind.id == method.target_id);
        let target = targets
            .next()
            .filter(|t| {
                t.status == contracts_schema::AnnotationStatus::Ready && targets.next().is_none()
            })
            .ok_or_else(|| format!("missing or ambiguous ready target {}", method.target_id))?;
        let owner = &target.bind.owner;
        let offset = owner.offset.ok_or("missing owner offset")?;
        let column = owner.column.ok_or("missing owner column")?;
        let mut matches = self.definitions.iter().filter(|(qualified, node)| {
            let loc = &node["loc"];
            qualified == target.qualified_name.trim_start_matches("::")
                && node["mangledName"] == method.symbol
                && node["type"]["qualType"] == method.signature
                && loc["offset"] == offset
                && loc["line"] == owner.line
                && loc["col"] == column
                && loc.get("file").is_none()
                && loc.get("includedFrom").is_none()
                && self
                    .text
                    .get(offset as usize..)
                    .is_some_and(|s| s.starts_with(node["name"].as_str().unwrap()))
        });
        matches
            .next()
            .filter(|_| matches.next().is_none())
            .map(|(_, node)| node)
            .ok_or_else(|| format!("missing or ambiguous live definition {}", method.target_id))
    }

    pub fn flow(&self, method: &Method) -> Result<&Flow, String> {
        let node = self.definition(method)?;
        node["id"]
            .as_str()
            .and_then(|id| self.flows.get(id))
            .ok_or_else(|| format!("missing control flow for {}", method.target_id))
    }

    fn flow_receipt(&self, method: &Method) -> Result<Value, String> {
        let flow = self.flow(method)?;
        let digest = contracts_schema::canonical_json_sha256(&(
            &self.inputs,
            &self.source_sha256,
            method,
            flow,
        ))
        .map_err(|err| err.to_string())?;
        Ok(json!({"cfg_sha256":digest,"graph":flow}))
    }

    pub fn evidence(&self, binding: &Implementation) -> Result<Value, String> {
        let mut methods = BTreeMap::new();
        for (op, method) in &binding.methods {
            let node = self.definition(method)?;
            let ast = describe(node);
            let digest =
                contracts_schema::canonical_json_sha256(&ast).map_err(|e| e.to_string())?;
            methods.insert(
                op,
                json!({"declaration":method,"ast_sha256":digest,"ast":ast,"flow":self.flow_receipt(method)?}),
            );
        }
        Ok(json!({"source_sha256":self.source_sha256,"inputs":self.inputs,"methods":methods}))
    }
}

// Exclude process-local Clang IDs. Preserve ordered children, types, ranges,
// operators, resolved names, guards and explicit exits including throws.
fn describe(node: &Value) -> Value {
    let mut out = json!({});
    for key in [
        "kind",
        "name",
        "opcode",
        "value",
        "castKind",
        "isPostfix",
        "hasElse",
        "range",
    ] {
        if let Some(value) = node.get(key) {
            out[key] = value.clone();
        }
    }
    if let Some(ty) = node["type"].get("qualType") {
        out["type"] = ty.clone();
    }
    if let Some(name) = node["referencedDecl"].get("name") {
        out["reference"] = name.clone();
    }
    if let Some(children) = node["inner"].as_array() {
        out["children"] = Value::Array(children.iter().map(describe).collect());
    }
    out
}

impl Record {
    /// Compile distinct edits once per extraction, even when several
    /// expectations observe the same operation. These are source receipts.
    /// Only an independent postcondition check can establish a violation.
    pub fn compile_sites(
        &mut self,
        inputs: &mut CompilationInputs,
        root: &Path,
        binding: &Implementation,
        profile: &str,
        flags: &[String],
    ) -> Result<(), ScalarError> {
        let mut work = vec![];
        for method in binding.methods.values() {
            for edit in self.sites(method)?.edits {
                if !self
                    .compiled
                    .contains_key(&(method.symbol.clone(), edit.clone()))
                {
                    work.push((method, edit));
                }
            }
        }
        let width = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(4);
        let text = &self.text;
        for batch in work.chunks(width) {
            let results = std::thread::scope(|scope| {
                let tasks = batch
                    .iter()
                    .map(|(method, edit)| {
                        scope.spawn(move || -> Result<_, ScalarError> {
                            let changed = edit.apply(text)?;
                            let mut local = CompilationInputs::default();
                            let digest = contracts_schema::sha256_bytes(changed.as_bytes());
                            let mut receipt = json!({"source_sha256":digest});
                            match local.record_methods(
                                root,
                                binding,
                                profile,
                                flags,
                                Some(&changed),
                            ) {
                                Ok(record) => {
                                    let node = record.definition(method)?;
                                    receipt["ast_sha256"] = json!(
                                        contracts_schema::canonical_json_sha256(&describe(node))
                                            .map_err(|e| e.to_string())?
                                    );
                                    receipt["flow"] = record.flow_receipt(method)?;
                                    receipt["inputs"] = json!(record.inputs);
                                    receipt["compiled"] = json!(true);
                                }
                                Err(ScalarError::Failed(reason)) => {
                                    receipt["compiled"] = json!(false);
                                    receipt["reason"] = json!(reason);
                                }
                                Err(ScalarError::Invalid(reason))
                                    if reason == "Clang timed out" =>
                                {
                                    receipt["reason"] = json!(reason);
                                }
                                Err(err) => return Err(err),
                            }
                            Ok((local, receipt))
                        })
                    })
                    .collect::<Vec<_>>();
                tasks
                    .into_iter()
                    .map(|task| {
                        task.join()
                            .map_err(|_| ScalarError::Invalid("compiler worker stopped".into()))?
                    })
                    .collect::<Result<Vec<_>, ScalarError>>()
            })?;
            for ((method, edit), (local, receipt)) in batch.iter().zip(results) {
                for (path, (resolved, digest)) in local.files {
                    if path.canonicalize().map_err(|e| e.to_string())? != resolved {
                        return Err(ScalarError::Invalid("dependency path changed".into()));
                    }
                    inputs.record(&path, &digest)?;
                }
                self.compiled
                    .insert((method.symbol.clone(), edit.clone()), receipt);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, process::Command};

    #[test]
    fn constructor_edits_follow_the_copy_overload_and_const_queries() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("resource.cc");
        let source = r#"struct Resource {
    bool busy() const noexcept { return true; }
    bool write() { return true; }
    bool check(int) const { return true; }
    struct Ref {
        Resource *ptr;
        Ref(const Ref& other) : ptr(other.ptr) {}
        Ref(Ref&& previous) noexcept : ptr(previous.ptr) { previous.ptr = nullptr; }
    };
};"#;
        fs::write(&file, source).unwrap();
        let output = Command::new("clang++")
            .args([
                "-std=c++20",
                "-fsyntax-only",
                "-Xclang",
                "-ast-dump=json",
                "-Xclang",
                "-ast-dump-filter=Resource",
            ])
            .arg(&file)
            .output()
            .unwrap();
        assert!(output.status.success());
        let root = serde_json::from_slice(&output.stdout).unwrap();
        let mut methods = vec![];
        collect(&root, "Resource", &mut methods, &mut BTreeMap::new());
        let mut sites = mutations::Sites::default();
        for (_, method) in &methods {
            sites.constructors(source, method, &methods);
        }
        assert_eq!(sites.edits.len(), 2, "{sites:?}");
        for edit in sites.edits {
            match edit.operator {
                "guard-pointer-copy" => assert!(edit.after.contains("->busy()")),
                "delegate-move-to-copy" => assert_eq!(edit.after, ": Ref(previous) {}"),
                other => panic!("unexpected operator {other}"),
            }
            let changed = dir.path().join("mutant.cc");
            fs::write(&changed, edit.apply(source).unwrap()).unwrap();
            assert!(Command::new("clang++")
                .args(["-std=c++20", "-fsyntax-only"])
                .arg(changed)
                .status()
                .unwrap()
                .success());
        }
    }
}
