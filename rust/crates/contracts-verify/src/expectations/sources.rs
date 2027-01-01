//! Bind semantic operations to live in-class definitions. This inventory
//! deliberately retains unmodeled calls and exceptional paths as proof gaps.
use super::*;
use contracts_frontend_cpp::transitions::{
    effects::{Index, Program},
    Flow, Receiver,
};

pub struct Record {
    targets: Vec<TargetBlock>,
    programs: BTreeMap<String, Program>,
    pub(super) edited_programs: BTreeMap<(String, mutations::Edit), BTreeMap<String, Program>>,
    model: Option<String>,
    flows: BTreeMap<String, Flow>,
    definitions: Vec<(String, Value)>,
    pub(super) text: String,
    pub(super) source_sha256: String,
    pub(super) inputs: String,
    pub(super) profile: String,
    source: String,
    sidecar: String,
    scope: String,
    flags: Vec<String>,
    edited: bool,
    pub(super) compiled: BTreeMap<(String, mutations::Edit), Value>,
}

// Resolve reference utilities in the very translation unit supplying the
// methods. Appending the probe in the overlay keeps every source offset
// intact. No generated declarations are used as implementation bodies.
fn provider_probe(scope: &str) -> Result<(String, String), String> {
    let mut segments = scope.split("::").collect::<Vec<_>>();
    if segments
        .iter()
        .any(|s| s.is_empty() || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
    {
        return Err("invalid resource scope".into());
    }
    let probe = format!(
        "{}_contracts_providers",
        segments.pop().ok_or("missing scope")?
    );
    let mut suffix =
        String::from("\n#include <utility>\n#include <optional>\n#include <exception>\n");
    for part in &segments {
        suffix.push_str(&format!("namespace {part} {{ "));
    }
    suffix.push_str(&format!(
        "namespace {probe} {{ using ::std::move; using ::std::exchange; using ::std::make_optional; using ::std::nullopt; using ::std::rethrow_exception; }}"
    ));
    suffix.push_str(&"}".repeat(segments.len()));
    suffix.push('\n');
    Ok((probe, suffix))
}

fn standard_providers(probe: &Value) -> Result<BTreeSet<(String, String)>, String> {
    let mut current = None;
    let mut ids = BTreeSet::new();
    for n in probe["inner"].as_array().into_iter().flatten() {
        match n["kind"].as_str() {
            Some("UsingDecl") => {
                current = n["name"].as_str().and_then(|s| s.strip_prefix("::std::"))
            }
            Some("UsingShadowDecl") => {
                let target = &n["target"];
                let name = target["name"].as_str().ok_or("unresolved provider")?;
                if current != Some(name)
                    || target["kind"]
                        != match name {
                            "move" | "exchange" | "make_optional" => "FunctionTemplateDecl",
                            "nullopt" => "VarDecl",
                            "rethrow_exception" => "FunctionDecl",
                            _ => return Err("unknown standard role".into()),
                        }
                {
                    return Err("unrecognized resource provider".into());
                }
                ids.insert((
                    name.into(),
                    target["id"]
                        .as_str()
                        .ok_or("missing provider ID")?
                        .to_owned(),
                ));
            }
            _ => return Err("unexpected provider declaration".into()),
        }
    }
    if !["move", "exchange"]
        .iter()
        .all(|name| ids.iter().any(|(n, _)| n == name))
    {
        return Err("missing standard reference providers".into());
    }
    Ok(ids)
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
        let original = edit.unwrap_or(&text);
        let probe = binding
            .resource_model
            .as_ref()
            .map(|_| provider_probe(&binding.record))
            .transpose()?;
        let input = probe
            .as_ref()
            .map(|(_, suffix)| format!("{original}{suffix}"));
        let ((definitions, flows, programs), extracted_sha256, inputs) = ast(
            Compile {
                inputs: self,
                root: &root,
                src: &src,
                profile,
                flags,
                sidecar_sha: &sc.sha256,
            },
            input.as_deref().or(edit),
            Some(&binding.record),
            |reader| {
                let mut definitions = vec![];
                let mut flows = BTreeMap::new();
                let mut programs = BTreeMap::new();
                let mut records = vec![];
                let mut provider = None;
                for node in serde_json::Deserializer::from_reader(reader).into_iter::<Value>() {
                    let node = node.map_err(|e| e.to_string())?;
                    if node["kind"] == "CXXRecordDecl"
                        && node["completeDefinition"] == true
                        && node["loc"]["file"].as_str() == src.to_str()
                        && node["name"].as_str() == binding.record.rsplit("::").next()
                    {
                        records.push(node);
                    } else if node["kind"] == "NamespaceDecl"
                        && probe
                            .as_ref()
                            .is_some_and(|(name, _)| node["name"] == *name)
                    {
                        if node["loc"]["offset"]
                            .as_u64()
                            .is_none_or(|o| o < original.len() as u64)
                            || provider.is_some()
                        {
                            return Err("ambiguous resource provider namespace".into());
                        }
                        provider = Some(node);
                    }
                }
                let providers = match provider {
                    Some(n) => standard_providers(&n)?,
                    None if probe.is_some() => {
                        return Err("missing resource provider namespace".into())
                    }
                    None => BTreeSet::new(),
                };
                for node in &records {
                    let first = definitions.len();
                    collect(node, &binding.record, &mut definitions, &mut flows);
                    let index = Index::new(node, &binding.record, providers.clone());
                    for (_, method) in &definitions[first..] {
                        if let Some(id) = method["id"].as_str() {
                            programs.insert(id.into(), index.program(method));
                        }
                    }
                }
                Ok((definitions, flows, programs))
            },
        )?;
        let source_sha256 = contracts_schema::sha256_bytes(original.as_bytes());
        let inputs = if let Some((_, suffix)) = probe {
            contracts_schema::canonical_json_sha256(&(inputs, suffix))
                .map_err(|err| err.to_string())?
        } else {
            if source_sha256 != extracted_sha256 {
                return Err("mismatched extraction".to_owned().into());
            }
            inputs
        };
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
            edited_programs: BTreeMap::new(),
            model: binding.resource_model.clone(),
            programs,
            profile: profile.to_owned(),
            source: binding.source.clone(),
            sidecar: binding.sidecar.clone(),
            scope: binding.record.clone(),
            flags: flags.to_vec(),
            edited: edit.is_some(),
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
    pub(super) fn check_binding(&self, binding: &Implementation) -> Result<(), String> {
        if self.source != binding.source
            || self.sidecar != binding.sidecar
            || self.scope != binding.record
            || self.model != binding.resource_model
        {
            return Err("receiver binding differs from extracted source".into());
        }
        Ok(())
    }

    pub(super) fn check_profile(&self, e: &Expectation) -> Result<(), String> {
        if self.edited || !e.profiles.contains(&self.profile) {
            return Err("receiver proof requires a live source and a declared profile".into());
        }
        Ok(())
    }

    pub(super) fn check_baseline(&self, profile: &str, flags: &[String]) -> Result<(), String> {
        if self.edited || self.profile != profile || self.flags != flags {
            return Err("edited source or changed receiver compilation profile".into());
        }
        Ok(())
    }

    pub fn compiled(&self) -> &BTreeMap<(String, mutations::Edit), Value> {
        &self.compiled
    }

    pub fn sites(&self, method: &Method) -> Result<mutations::Sites, String> {
        let definition = self.definition(method)?;
        let mut sites = mutations::Sites::discover(&self.text, definition);
        sites.constructors(&self.text, definition, &self.definitions);
        Ok(sites)
    }

    pub(super) fn target(&self, method: &Method) -> Result<&TargetBlock, String> {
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
        Ok(target)
    }

    pub fn definition(&self, method: &Method) -> Result<&Value, String> {
        let target = self.target(method)?;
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

    pub fn program(&self, method: &Method) -> Result<&Program, String> {
        self.definition(method)?["id"]
            .as_str()
            .and_then(|id| self.programs.get(id))
            .ok_or_else(|| format!("missing object program for {}", method.target_id))
    }

    fn flow_receipt(&self, method: &Method) -> Result<Value, String> {
        let flow = self.flow(method)?;
        let effects = self.program(method)?;
        let digest = contracts_schema::canonical_json_sha256(&(
            &self.inputs,
            &self.source_sha256,
            method,
            flow,
            effects,
        ))
        .map_err(|err| err.to_string())?;
        Ok(json!({"cfg_sha256":digest,"graph":flow,"effects":effects}))
    }

    pub fn evidence(&self, binding: &Implementation) -> Result<Value, String> {
        self.check_binding(binding)?;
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
    // A witness can involve a constructor or another method outside the
    // mutated class. Re-resolve all uniquely defined symbols in this AST.
    fn program_image(&self) -> Result<BTreeMap<String, Program>, String> {
        let mut image = BTreeMap::new();
        for (_, decl) in &self.definitions {
            let Some(p) = decl["id"].as_str().and_then(|id| self.programs.get(id)) else {
                continue;
            };
            if image.insert(p.entry.clone(), p.clone()).is_some() {
                return Err("ambiguous operation in edited translation unit".into());
            }
        }
        Ok(image)
    }

    // Earlier edits move later declarations. Rebind each sibling in the
    // new AST by ABI identity, type, scope and the adjusted source offset.
    fn edited_peers(
        &self,
        original: &Record,
        method: &Method,
        edit: &mutations::Edit,
    ) -> Result<Value, String> {
        let mut peers = BTreeMap::new();
        for symbol in &original.flow(method)?.methods {
            if symbol == &method.symbol {
                continue;
            }
            let mut prior = original
                .definitions
                .iter()
                .filter(|(_, n)| n["mangledName"] == *symbol);
            let Some((name, node)) = prior.next().filter(|_| prior.next().is_none()) else {
                continue;
            };
            let Some(old) = node["loc"]["offset"]
                .as_u64()
                .and_then(|n| usize::try_from(n).ok())
            else {
                continue;
            };
            let offset = if old < edit.offset {
                old
            } else {
                let Some(adjusted) = old
                    .checked_sub(edit.before.len())
                    .and_then(|x| x.checked_add(edit.after.len()))
                else {
                    continue;
                };
                adjusted
            };
            let mut matches = self.definitions.iter().filter(|(q, n)| {
                q == name
                    && n["mangledName"] == *symbol
                    && n["type"] == node["type"]
                    && n["loc"]["offset"] == offset
                    && n["loc"].get("includedFrom").is_none()
                    && n["loc"].get("file").is_none()
            });
            if let Some((_, decl)) = matches.next().filter(|_| matches.next().is_none()) {
                if let Some(flow) = decl["id"].as_str().and_then(|id| self.flows.get(id)) {
                    peers.insert(symbol, flow);
                }
            }
        }
        Ok(json!(peers))
    }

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
        self.check_binding(binding)?;
        self.check_baseline(profile, flags)?;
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
            let baseline = &*self;
            let results = std::thread::scope(|scope| {
                let tasks = batch
                    .iter()
                    .map(|(method, edit)| {
                        scope.spawn(move || -> Result<_, ScalarError> {
                            let changed = edit.apply(text)?;
                            let mut local = CompilationInputs::default();
                            let digest = contracts_schema::sha256_bytes(changed.as_bytes());
                            let mut receipt = json!({"source_sha256":digest});
                            let mut image = None;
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
                                    if binding.resource_model.is_some() {
                                        image = Some(record.program_image()?);
                                    }
                                    if record.flow(method)?.gaps.is_empty() {
                                        receipt["peers"] =
                                            record.edited_peers(baseline, method, edit)?;
                                    }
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
                            Ok((local, receipt, image))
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
            for ((method, edit), (local, receipt, image)) in batch.iter().zip(results) {
                for (path, (resolved, digest)) in local.files {
                    if path.canonicalize().map_err(|e| e.to_string())? != resolved {
                        return Err(ScalarError::Invalid("dependency path changed".into()));
                    }
                    inputs.record(&path, &digest)?;
                }
                if let Some(programs) = image {
                    self.edited_programs
                        .insert((method.symbol.clone(), edit.clone()), programs);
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
