//! Derive the dependency graph independently from the retained rustc inventory.
//! The listing is a serialization of this graph, never an authority on reachability.

use super::{array, object, string};
use crate::Result;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(super) struct Node<'a> {
    pub category: &'static str,
    pub raw: &'a Value,
    pub edges: BTreeSet<&'a str>,
    pub boundaries: BTreeSet<(&'a str, &'a str)>,
}

impl<'a> Node<'a> {
    fn new(category: &'static str, raw: &'a Value) -> Self {
        Self {
            category,
            raw,
            edges: BTreeSet::new(),
            boundaries: BTreeSet::new(),
        }
    }
}

pub(super) struct Graph<'a> {
    pub nodes: BTreeMap<&'a str, Node<'a>>,
    pub roots: BTreeSet<&'a str>,
    pub parents: BTreeMap<&'a str, Option<&'a str>>,
}

#[derive(Default, Serialize)]
struct Counts {
    definitions: usize,
    function_bodies: usize,
    expanded: usize,
    public: usize,
    reachable: usize,
    unsupported: usize,
    unproved: usize,
    ready: usize,
    proved: usize,
    instances: usize,
    drop_glue: usize,
}

impl<'a> Graph<'a> {
    pub fn build(profile: &'a Value, specs: &Value) -> Result<Self> {
        let definitions = object(profile, "definitions")?;
        let instances = object(profile, "instances")?;
        let mut nodes = BTreeMap::new();
        let mut roots = BTreeSet::new();
        let mut implementations: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (key, raw) in definitions {
            nodes.insert(key.as_str(), Node::new("definition", raw));
            if let Some(target) = raw["implements"].as_str() {
                implementations.entry(target).or_default().push(key);
            }
            if raw["visibility"].is_string() {
                roots.insert(key.as_str());
            }
        }
        let mut exports = BTreeMap::<&str, Vec<&Value>>::new();
        for export in array(profile, "reexports")? {
            let key = string(export, "target")?;
            roots.insert(key);
            exports.entry(key).or_default().push(export);
            if !definitions.contains_key(key) {
                nodes
                    .entry(key)
                    .or_insert_with(|| Node::new("alias", export))
                    .boundaries
                    .insert(("reexport", string(export, "name")?));
            }
        }
        for (key, raw) in definitions {
            let node = nodes.get_mut(key.as_str()).unwrap();
            if let Some(overrides) = implementations.get(key.as_str()) {
                node.edges.extend(overrides);
            }
            for edge in array(raw, "uses")? {
                let target = edge["target"].as_str().unwrap_or_default();
                if definitions.contains_key(target) {
                    node.edges.insert(target);
                } else {
                    node.boundaries
                        .insert((string(edge, "kind")?, string(edge, "detail")?));
                }
                if let Some(overrides) = implementations.get(target) {
                    node.edges.extend(overrides);
                }
            }
            for expansion in array(raw, "expansion")? {
                let target = expansion["macro"].as_str().unwrap_or_default();
                if definitions.contains_key(target) {
                    node.edges.insert(target);
                } else {
                    node.boundaries
                        .insert(("expansion", string(expansion, "kind")?));
                }
            }
        }
        for (key, raw) in instances {
            let mut node = Node::new("instance", raw);
            for target in array(raw, "uses")? {
                let id = target
                    .as_str()
                    .filter(|k| instances.contains_key(*k))
                    .ok_or_else(|| format!("missing codegen dependency of {key}"))?;
                node.edges.insert(id);
            }
            let definition = raw["definition"].as_str().unwrap_or_default();
            if definitions.contains_key(definition) {
                nodes.get_mut(definition).unwrap().edges.insert(key);
                node.edges.insert(definition);
            } else {
                node.boundaries
                    .insert((string(raw, "kind")?, string(raw, "name")?));
            }
            if nodes.insert(key.as_str(), node).is_some() {
                return Err(format!("ambiguous compiler identity {key}"));
            }
        }

        let contracts = object(specs, "roots")?;
        if roots.is_empty()
            || profile["roots"] != json!(roots)
            || !contracts
                .keys()
                .map(String::as_str)
                .eq(roots.iter().copied())
        {
            return Err("public specifications or roots differ from rustc".into());
        }
        for (&key, node) in nodes.iter().filter(|(k, _)| roots.contains(**k)) {
            let spec = &contracts[key];
            if spec["exports"] != json!(exports.get(key).map_or(&[][..], Vec::as_slice))
                || (node.category == "alias" && spec["mode"] != "alias")
                || (node.category == "definition"
                    && ["unit", "name", "source"]
                        .iter()
                        .any(|f| spec[*f] != node.raw[*f]))
            {
                return Err(format!("wrong public specification for {key}"));
            }
        }
        // Multi-source breadth-first search in sorted order gives a deterministic
        // shortest witness, including when a recursive component has many entries.
        let mut queue = VecDeque::from_iter(roots.iter().copied());
        let mut parents: BTreeMap<_, _> = roots.iter().map(|&key| (key, None)).collect();
        while let Some(owner) = queue.pop_front() {
            for &target in &nodes[owner].edges {
                if let std::collections::btree_map::Entry::Vacant(entry) = parents.entry(target) {
                    entry.insert(Some(owner));
                    queue.push_back(target);
                }
            }
        }
        let graph = Self {
            nodes,
            roots,
            parents,
        };
        graph.check_counts(profile, specs)?;
        Ok(graph)
    }

    fn check_counts(&self, profile: &Value, specs: &Value) -> Result<()> {
        let invocations = object(profile, "invocations")?;
        let mut counts = BTreeMap::new();
        let mut units = json!({});
        let mut selected = Vec::new();
        for (unit, invocation) in invocations {
            counts.insert(unit.as_str(), Counts::default());
            let name = string(invocation, "crate_name")?;
            let features = array(invocation, "features")?;
            units[unit] = json!({"crate_name":name,"features":features,"target_triple":string(invocation,"target_triple")?});
            selected.push((name, features));
        }
        for artifact in array(profile, "artifacts")?
            .iter()
            .filter(|a| a["selected"] == true)
        {
            let item = (string(artifact, "crate")?, array(artifact, "features")?);
            let i = selected
                .iter()
                .position(|x| *x == item)
                .ok_or("unexpected selected artifact")?;
            selected.swap_remove(i);
        }
        if !selected.is_empty() || units != specs["units"] {
            return Err("missing or changed compiler invocation".into());
        }
        let mut boundaries = 0;
        let mut edges = 0;
        for (&key, node) in &self.nodes {
            let raw = node.raw;
            let reached = self.parents.contains_key(key);
            edges += node.edges.len();
            if reached {
                boundaries += node.boundaries.len();
            }
            if node.category == "alias" {
                continue;
            }
            let unit = counts
                .get_mut(string(raw, "unit")?)
                .ok_or("unknown compiler unit")?;
            if node.category == "instance" {
                unit.instances += 1;
                unit.drop_glue += usize::from(raw["kind"] == "drop-glue");
                continue;
            }
            unit.definitions += 1;
            unit.function_bodies += usize::from(
                matches!(string(raw, "kind")?, "Fn" | "AssocFn") && raw["stage"] != "declaration",
            );
            unit.expanded += usize::from(!array(raw, "expansion")?.is_empty());
            unit.public += usize::from(self.roots.contains(key));
            unit.reachable += usize::from(reached);
            unit.ready += usize::from(!raw["annotation"].is_null());
            match (raw["lowering_error"].is_null(), raw["outcome"].as_str()) {
                (true, Some("unproved")) => unit.unproved += 1,
                (false, Some("unsupported")) => unit.unsupported += 1,
                _ => return Err(format!("unexpected inventory outcome for {key}")),
            }
        }
        if profile["counts"] != json!(counts)
            || profile["reachable_nodes"] != self.parents.len()
            || profile["reachable_boundaries"] != boundaries
            || profile["edges"] != edges
        {
            return Err("operation counts or reachable boundaries differ from rustc".into());
        }
        Ok(())
    }
}
