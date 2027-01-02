//! Inventory validation and review bindings. Evidence changes invalidate approval.
use crate::{parse_contract_expr, ClausePhase, ContractEnv};
use contracts_ir::SharedType;
use contracts_schema::{
    canonical_json_sha256, expectations::*, read_regular_to_string, sha256_file,
    strict_contained_path,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

pub fn inventory(root: &Path) -> Result<Inventory, String> {
    ReviewBindings::default().inventory(root)
}

fn parse_inventory(data: &str) -> Result<Inventory, String> {
    let inv: Inventory = serde_json::from_str(data).map_err(|e| e.to_string())?;
    let mut ids = BTreeSet::new();
    if inv.expectations.is_empty()
        || inv.repository.split('/').count() != 2
        || inv.repository.split('/').any(|p| {
            p.is_empty()
                || p == ".."
                || !p
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b))
        })
    {
        return Err("invalid repository or empty expectation inventory".into());
    }
    for e in &inv.expectations {
        if !ids.insert(&e.id)
            || [&e.id, &e.behavior, &e.trigger, &e.property]
                .iter()
                .any(|v| v.trim().is_empty())
            || e.profiles.is_empty()
            || e.evidence.is_empty()
        {
            return Err(format!("incomplete or duplicate expectation {}", e.id));
        }
        if let Binding::RustBoolean {
            source,
            qualified_name,
            parameters,
            targets,
        }
        | Binding::RustRollback {
            source,
            qualified_name,
            parameters,
            targets,
        }
        | Binding::RustScalar {
            source,
            qualified_name,
            parameters,
            targets,
            ..
        } = &e.binding
        {
            if let Binding::RustScalar { activation, .. } = &e.binding {
                if parameters.len() != activation.len()
                    || parameters.iter().any(|p| !activation.contains_key(p))
                {
                    return Err(format!("incomplete Rust activation for {}", e.id));
                }
            }
            if !source.ends_with(".rs")
                || e.evidence.contains(source)
                || qualified_name.trim().is_empty()
                || parameters.len() > 10
                || parameters
                    .iter()
                    .any(|s| s.trim().is_empty() || s == "result")
                || parameters.iter().collect::<BTreeSet<_>>().len() != parameters.len()
                || targets.len() != e.profiles.len()
                || !e.profiles.iter().all(|p| {
                    targets
                        .get(p)
                        .and_then(|id| id.strip_prefix("rustc:"))
                        .is_some_and(contracts_schema::is_valid_sha256_hex)
                })
            {
                return Err(format!("invalid Rust binding {}", e.id));
            }
        }
        for list in [
            &e.profiles,
            &e.evidence,
            &e.assumptions,
            &e.exclusions,
        ] {
            if list.iter().any(|v| v.trim().is_empty())
                || list.iter().collect::<BTreeSet<_>>().len() != list.len()
            {
                return Err(format!("empty or duplicate entry in {}", e.id));
            }
        }
    }
    Ok(inv)
}

/// One index per Git revision, or per live checkout for one assessment.
/// Keep only the API fields used in the digest, without the proof bodies.
#[derive(Default)]
pub struct ReviewBindings {
    sidecars: BTreeMap<String, SidecarBindings>,
    inputs: BTreeMap<String, String>,
}

struct SidecarBindings {
    source: String,
    sha256: String,
    targets: Vec<(String, serde_json::Value)>,
    by_profile: BTreeMap<(String, String), Option<usize>>,
}

impl SidecarBindings {
    fn parse(sidecar: &str, source: &str, text: &str) -> Result<Self, String> {
        let sc =
            crate::parse_sidecar_str(sidecar, text, Some(source)).map_err(|err| err.to_string())?;
        let mut targets = Vec::with_capacity(sc.target_blocks.len());
        let mut by_profile = BTreeMap::new();
        for target in sc.target_blocks {
            let bind = target.bind;
            let index = targets.len();
            for profile in target.effective_profiles {
                // Ambiguous targets cannot be selected. Leave unrelated
                // targets usable when only another profile is ambiguous.
                by_profile
                    .entry((bind.id.clone(), profile))
                    .and_modify(|prior| *prior = None)
                    .or_insert(Some(index));
            }
            // A body can move within the source. Its qualified identity,
            // signature and argument names must retain the reviewed meaning.
            let fields = serde_json::to_value((
                target.qualified_name,
                target.selector,
                bind.canonical_signature,
                bind.qualifiers,
                bind.ownership,
                bind.template_context,
                bind.template_parameters,
                target.stub.return_type,
                target.stub.params,
            ))
            .map_err(|err| err.to_string())?;
            targets.push((bind.owner.file, fields));
        }
        Ok(Self {
            source: source.to_owned(),
            sha256: sc.sha256,
            targets,
            by_profile,
        })
    }
}

impl ReviewBindings {
    pub fn inventory(&mut self, root: &Path) -> Result<Inventory, String> {
        parse_inventory(&self.read_input(root, MANIFEST)?)
    }

    /// Pin the same bytes the caller parses, and compare them with the
    /// checkout again after proof and review.
    pub fn read_input(&mut self, root: &Path, file: &str) -> Result<String, String> {
        let path = strict_contained_path(root, file).map_err(|err| err.to_string())?;
        let text = read_regular_to_string(&path).map_err(|err| err.to_string())?;
        self.record(file, contracts_schema::sha256_bytes(text.as_bytes()))?;
        Ok(text)
    }

    pub fn record(&mut self, file: &str, hash: String) -> Result<(), String> {
        if self.inputs.get(file).is_some_and(|prior| *prior != hash) {
            return Err(format!("{file} changed during assessment"));
        }
        self.inputs.insert(file.to_owned(), hash);
        Ok(())
    }

    pub fn function_identity(
        &mut self,
        e: &Expectation,
        read: impl FnOnce(&str) -> Result<String, String>,
    ) -> Result<String, String> {
        use std::collections::btree_map::Entry;
        let Binding::Function {
            source,
            sidecar,
            target_id,
        } = &e.binding
        else {
            return Err("expected a function binding".into());
        };
        let sc = match self.sidecars.entry(sidecar.clone()) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                entry.insert(SidecarBindings::parse(sidecar, source, &read(sidecar)?)?)
            }
        };
        let mut bindings = BTreeMap::new();
        for profile in &e.profiles {
            let Some(Some(index)) = sc.by_profile.get(&(target_id.clone(), profile.clone())) else {
                return Err(format!("expected one target {target_id} in {profile}"));
            };
            let (file, identity) = &sc.targets[*index];
            if &sc.source != source || file != source {
                return Err(format!("wrong source for {target_id}"));
            }
            bindings.insert(profile, identity);
        }
        canonical_json_sha256(&bindings).map_err(|err| err.to_string())
    }

    pub fn digest(
        &mut self,
        root: &Path,
        repo: &str,
        e: &Expectation,
    ) -> Result<(String, Option<String>), String> {
        let mut graph = BTreeMap::new();
        for file in review_files(e) {
            if file == MANIFEST
                || matches!(&e.binding, Binding::Function{source,sidecar,..} if file==source || file==sidecar)
            {
                return Err(format!("{} requires independent evidence", e.id));
            }
            use std::collections::btree_map::Entry;
            let hash = match self.inputs.entry(file.clone()) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let path = strict_contained_path(root, file).map_err(|err| err.to_string())?;
                    entry.insert(sha256_file(&path).map_err(|err| err.to_string())?)
                }
            };
            graph.insert(file, hash.clone());
        }
        let identity = if matches!(e.binding, Binding::Function { .. }) {
            Some(self.function_identity(e, |sidecar| {
                let path = strict_contained_path(root, sidecar).map_err(|err| err.to_string())?;
                read_regular_to_string(&path).map_err(|err| err.to_string())
            })?)
        } else {
            None
        };
        let digest =
            canonical_json_sha256(&(repo, e, graph, &identity)).map_err(|err| err.to_string())?;
        Ok((digest, identity))
    }

    /// Export the files behind this inventory node, including function
    /// sources whose contents can change without invalidating API approval.
    /// Keep every edge in the live recheck set until the inventory is emitted.
    pub fn evidence_graph(
        &mut self,
        root: &Path,
        e: &Expectation,
    ) -> Result<serde_json::Value, String> {
        let mut files = BTreeMap::new();
        let mut add = |file: &str, role: &str| -> Result<(), String> {
            if file == MANIFEST || files.contains_key(file) {
                return Err(format!(
                    "{} has a circular or ambiguous evidence link to {file}",
                    e.id
                ));
            }
            let path = strict_contained_path(root, file).map_err(|err| err.to_string())?;
            let hash = sha256_file(&path).map_err(|err| err.to_string())?;
            self.record(file, hash.clone())?;
            files.insert(
                file.to_owned(),
                serde_json::json!({"role":role,"sha256":hash}),
            );
            Ok(())
        };
        for file in &e.evidence {
            add(file, "evidence")?;
        }
        match &e.binding {
            Binding::RustBoolean { source, .. }
            | Binding::RustScalar { source, .. }
            | Binding::RustRollback { source, .. } => add(source, "source")?,
            Binding::Function {
                source, sidecar, ..
            } => {
                add(source, "source")?;
                add(sidecar, "sidecar")?;
            }
            Binding::Transition {
                implementation: Some(i),
                ..
            } => {
                add(&i.source, "source")?;
                add(&i.sidecar, "sidecar")?;
            }
            Binding::Transition {
                implementation: None,
                ..
            } => {}
        }
        Ok(serde_json::json!({"manifest":MANIFEST,"expectation":e.id,"files":files}))
    }

    /// Recheck every live file after extraction and review, before reporting.
    pub fn verify_live(&self, root: &Path) -> Result<(), String> {
        let bindings = self
            .sidecars
            .iter()
            .map(|(file, parsed)| (file, &parsed.sha256));
        for (file, hash) in bindings.chain(&self.inputs) {
            let path = strict_contained_path(root, file).map_err(|err| err.to_string())?;
            if sha256_file(&path).map_err(|err| err.to_string())? != *hash {
                return Err(format!("{file} changed during assessment"));
            }
        }
        Ok(())
    }
}

pub fn digest(root: &Path, repo: &str, e: &Expectation) -> Result<String, String> {
    ReviewBindings::default()
        .digest(root, repo, e)
        .map(|(digest, _)| digest)
}

pub fn transition_env(e: &Expectation) -> Result<ContractEnv, String> {
    let Binding::Transition {
        variables,
        operations,
        fairness,
        implementation,
    } = &e.binding
    else {
        return Err("expected transition".into());
    };
    if operations.iter().collect::<BTreeSet<_>>().len() != operations.len()
        || fairness.iter().collect::<BTreeSet<_>>().len() != fairness.len()
        || operations.is_empty()
        || variables.is_empty()
        || operations
            .iter()
            .chain(fairness)
            .any(|v| v.trim().is_empty())
    {
        return Err("missing transition scope".into());
    }
    if let Some(i) = implementation {
        if i.source.trim().is_empty()
            || i.sidecar.trim().is_empty()
            || i.resource_model.as_ref().is_some_and(|path| !e.evidence.contains(path))
            || i.record.split("::").any(|part| {
                part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            })
            || i.methods.keys().collect::<BTreeSet<_>>() != operations.iter().collect()
            || i.methods
                .values()
                .map(|m| &m.target_id)
                .collect::<BTreeSet<_>>()
                .len()
                != operations.len()
            || i.methods
                .values()
                .map(|m| &m.symbol)
                .collect::<BTreeSet<_>>()
                .len()
                != operations.len()
            || i.methods.values().any(|m| {
                [&m.target_id, &m.symbol, &m.signature]
                    .iter()
                    .any(|v| v.trim().is_empty())
            })
            || e.evidence.contains(&i.source)
            || e.evidence.contains(&i.sidecar)
        {
            return Err("incomplete or ambiguous transition implementation".into());
        }
    }
    let mut env = ContractEnv::default();
    for (name, ty) in variables {
        env.variables.insert(
            name.clone(),
            match ty {
                Sort::Integer => SharedType::MathematicalInteger,
                Sort::Bool => SharedType::bool_type(),
            },
        );
    }
    for p in e
        .assumptions
        .iter()
        .chain([&e.trigger, &e.property])
        .chain(fairness)
    {
        let expr =
            parse_contract_expr(p, ClausePhase::Ensures, &env).map_err(|err| err.to_string())?;
        if !matches!(expr.ty(), SharedType::Bool { .. }) {
            return Err(format!("non-boolean predicate {p}"));
        }
    }
    Ok(env)
}

pub fn review_files(e: &Expectation) -> impl Iterator<Item = &String> {
    let bindings = match &e.binding {
        Binding::RustBoolean { source, .. }
        | Binding::RustScalar { source, .. }
        | Binding::RustRollback { source, .. } => vec![source],
        Binding::Transition {
            implementation: Some(i),
            ..
        } => vec![&i.source, &i.sidecar],
        _ => vec![],
    };
    e.evidence.iter().chain(bindings)
}

/// Discover independently attributed clauses before looking for a matching
/// expectation. The matches are review leads and never source proof evidence.
pub fn discover(
    root: &Path,
    project: &contracts_schema::ProjectConfig,
) -> Result<Vec<serde_json::Value>, String> {
    let files = crate::scanner::scan_files(
        root,
        &crate::ScanOptions {
            source_roots: project.source_roots.clone(),
            exclude_prefixes: project.exclude_prefixes.clone(),
            paths: Vec::new(),
            sidecar_root: None,
        },
    )
    .map_err(|err| err.to_string())?;
    let mut candidates = Vec::new();
    for file in files {
        for t in &file.target_blocks {
            if !t.provenance.is_some_and(|p| p.is_independent()) || t.ensures().is_empty() {
                continue;
            }
            let mut lead = serde_json::json!({
                "provenance":t.provenance,"source":file.source_relpath,"sidecar":file.relpath,
                "sidecar_sha256":file.sha256,"binding":t.bind,"profiles":t.effective_profiles,
                "requires":t.requires(),"ensures":t.ensures(),
            });
            // The revision covers the full independent clause and its input
            // digest. Updating the manifest cannot change the discovery ID.
            let revision = canonical_json_sha256(&lead).map_err(|err| err.to_string())?;
            lead["revision"] = serde_json::json!(revision);
            lead["related_expectations"] = serde_json::json!([]);
            lead["unmatched_profiles"] = serde_json::json!(t.effective_profiles);
            candidates.push(lead);
        }
    }
    Ok(candidates)
}

/// Order has no significance for a set of applicable operations, services
/// or assumptions. Compare the actual implementations and sorts as well.
fn transition_scope(e: &Expectation) -> Binding {
    let mut scope = e.binding.clone();
    if let Binding::Transition {
        operations,
        fairness,
        ..
    } = &mut scope
    {
        operations.sort();
        fairness.sort();
    }
    scope
}

/// Flag directly contradictory observations over the same transition scope.
/// This check is deliberately incomplete. No consistency credit follows from
/// failing to find a pair.
pub fn conflicting_transitions(inv: &Inventory) -> Result<Vec<String>, String> {
    use contracts_ir::SharedExpr;
    let mut results = vec![];
    let mut seen = Vec::new();
    for e in &inv.expectations {
        if !matches!(e.binding, Binding::Transition { .. }) {
            continue;
        }
        let env = transition_env(e)?;
        let property = parse_contract_expr(&e.property, ClausePhase::Ensures, &env)
            .map_err(|err| err.to_string())?;
        let opposite = |a: &SharedExpr, b: &SharedExpr| matches!(a,SharedExpr::Unary{operator,operand,..} if operator=="!" && operand.as_ref()==b);
        let scope = transition_scope(e);
        let assumptions = e.assumptions.iter().collect::<BTreeSet<_>>();
        for &(prior, ref previous_scope, ref previous_assumptions, ref observation) in &seen {
            let prior: &Expectation = prior;
            if previous_scope == &scope
                && prior.trigger == e.trigger
                && previous_assumptions == &assumptions
                && prior.profiles.iter().any(|p| e.profiles.contains(p))
                && (opposite(&property, observation) || opposite(observation, &property))
            {
                results.push(format!(
                    "conflicting observations {} and {}",
                    prior.id, e.id
                ));
            }
        }
        seen.push((e, scope, assumptions, property));
    }
    Ok(results)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_sidecar_index_is_scoped_to_one_revision_and_rechecked() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let sidecar = "sum.cc.contracts.hpp";
        let text = r#"
//@ target first(int)
//@ bind {"canonical_signature":"int (int)","id":"clang:first","owner":{"column":5,"file":"sum.cc","line":1,"offset":4},"ownership":"definition","profiles":{"dev":{}},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ ensures result == x
//@ throws false
int c_first(int x);
"#;
        let contents = format!(
            "{text}{}",
            text.replace("first", "second")
                .replace("\"line\":1", "\"line\":2")
                .replace("\"offset\":4", "\"offset\":35")
        );
        std::fs::write(root.join(sidecar), &contents).unwrap();
        let entry = |id: &str| Expectation {
            id: id.into(),
            behavior: "preserve input".into(),
            profiles: vec!["dev".into()],
            evidence: vec![],
            assumptions: vec![],
            exclusions: vec![],
            trigger: "true".into(),
            property: "result == x".into(),
            binding: Binding::Function {
                source: "sum.cc".into(),
                sidecar: sidecar.into(),
                target_id: format!("clang:{id}"),
            },
            require_executable: false,
        };
        let mut index = ReviewBindings::default();
        let first = entry("first");
        let (hash, identity) = index.digest(root, "org/project", &first).unwrap();
        let mut node = first.clone();
        node.evidence.push("spec.md".into());
        std::fs::write(root.join("spec.md"), "retain input").unwrap();
        assert!(index.evidence_graph(root, &node).is_err());
        std::fs::write(root.join("sum.cc"), "int first(int x) { return x; }").unwrap();
        let graph = index.evidence_graph(root, &node).unwrap();
        assert_eq!(graph["files"]["sum.cc"]["role"], "source");
        assert_eq!(graph["files"][sidecar]["role"], "sidecar");
        assert_eq!(
            graph["files"]["spec.md"]["sha256"],
            sha256_file(&root.join("spec.md")).unwrap()
        );
        node.evidence.push(MANIFEST.into());
        assert!(index.evidence_graph(root, &node).is_err());
        let second = index
            .function_identity(&entry("second"), |_| panic!("parsed sidecar twice"))
            .unwrap();
        assert_ne!(identity.unwrap(), second);
        index.verify_live(root).unwrap();
        std::fs::write(
            root.join(sidecar),
            contents.replace("target first(", "target other("),
        )
        .unwrap();
        assert!(index.verify_live(root).is_err());
        assert_ne!(digest(root, "org/project", &first).unwrap(), hash);
    }
    #[test]
    fn rust_activation_covers_every_argument_once_and_is_reviewed() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::write(root.join("lib.rs"), "pub fn f(x: u8) -> u8 { x }").unwrap();
        std::fs::write(root.join("requirement.md"), "Keep every value.").unwrap();
        let mut manifest = serde_json::json!({
            "repository":"org/project","expectations":[{
                "id":"keep","behavior":"Keep input","profiles":["dev"],"evidence":["requirement.md"],
                "assumptions":[],"exclusions":[],"trigger":"true","property":"result == x",
                "binding":{"kind":"rust-scalar","source":"lib.rs","qualified_name":"f","parameters":["x"],
                    "targets":{"dev":format!("rustc:{}", "a".repeat(64))},"activation":{"x":1}},
                "require_executable":false
            }]
        });
        let original = manifest.to_string();
        let before = parse_inventory(&original).unwrap().expectations.remove(0);
        assert!(parse_inventory(&original.replace(r#""x":1"#, r#""x":0,"x":1"#)).is_err());
        assert!(parse_inventory(&original.replace(r#""x":1"#, r#""y":1"#)).is_err());
        manifest["expectations"][0]["binding"]["activation"]["x"] = serde_json::json!(2);
        let after = parse_inventory(&manifest.to_string())
            .unwrap()
            .expectations
            .remove(0);
        let reviewed = digest(root, "org/project", &before).unwrap();
        assert_ne!(reviewed, digest(root, "org/project", &after).unwrap());
        std::fs::write(root.join("lib.rs"), "pub fn f(x: u8) -> u8 { 0 }").unwrap();
        assert_ne!(reviewed, digest(root, "org/project", &before).unwrap());
    }

    #[test]
    fn manifest_and_config_are_rechecked_after_reading() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir(root.join("contracts")).unwrap();
        let config = "contracts.toml";
        let manifest = serde_json::json!({
            "repository":"org/project","expectations":[{
                "id":"retain","behavior":"retain input","profiles":["dev"],"evidence":["spec.md"],
                "assumptions":[],"exclusions":[],"trigger":"true","property":"result == x",
                "binding":{"kind":"function","source":"sum.cc","sidecar":"sum.cc.contracts.hpp","target_id":"clang:first"},
                "require_executable":false
            }]
        }).to_string();
        std::fs::write(root.join(MANIFEST), &manifest).unwrap();
        std::fs::write(root.join(config), "schema_version=1").unwrap();
        let mut live = ReviewBindings::default();
        live.inventory(root).unwrap();
        live.read_input(root, config).unwrap();
        live.verify_live(root).unwrap();
        std::fs::write(root.join(MANIFEST), format!("{manifest} ")).unwrap();
        assert!(live.verify_live(root).is_err());
        std::fs::write(root.join(MANIFEST), manifest).unwrap();
        std::fs::write(root.join(config), "schema_version=2").unwrap();
        assert!(live.verify_live(root).is_err());
    }
}
