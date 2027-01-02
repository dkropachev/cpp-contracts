//! Match unresolved generic poll sites with concrete compiler selections.
//! This is a dispatch proof, not a proof that the selected bodies are safe.
//! Never edit the unspecialized call graph or its unwind boundaries.
mod box_cleanup;
mod proof;

pub use box_cleanup::BoxCleanup;

use super::check_project;
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::model::TargetVerdict;
use contracts_frontend_rust::{RawDriverExtraction, RawRustFunction, RustExtractionReport};
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instance {
    pub definition: String,
    pub provider: String,
    pub symbol: String,
    pub substitution: String,
    pub emitted: bool,
    pub trait_item: Option<String>,
}

/// One initially open trait call or drop, including cleanup blocks. Retain
/// the actual edge so consumers can distinguish a shim from an empty drop.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Mapping {
    pub source_block: usize,
    pub cleanup: bool,
    pub origin: Value,
    pub candidates: Vec<Selection>,
    pub diagnostic: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Report {
    pub caller: String,
    pub await_theorem: String,
    pub poll_block: usize,
    pub symbol: String,
    pub coroutine: Option<Instance>,
    pub wrapper: Option<Instance>,
    pub inner: Option<Instance>,
    pub template_sha256: Option<String>,
    pub concrete_sha256: Option<String>,
    pub sites: Vec<Mapping>,
    /// Includes the recursive drop and call shims, even when their
    /// callees remain unknown. Local selection does not close those edges.
    pub interactions: Vec<Value>,
    pub box_cleanup: Vec<BoxCleanup>,
    pub open_dispatch: bool,
    pub unknown_drop: bool,
    pub theorem: Option<String>,
    pub diagnostic: Option<String>,
}

pub(super) struct Request<'a> {
    pub owner: &'a str,
    pub child: &'a str,
    pub instances: &'a Inventory<'a>,
    pub provider: &'a str,
    pub block: usize,
    pub wrapper: &'a str,
    pub dependency: &'a str,
    pub mir: &'a Value,
    pub inventory: &'a RawDriverExtraction,
    pub proof: &'a str,
}

// Index the compiler's rows once, independent of the number of awaits.
// Missing, duplicate and unexpected symbols prevent a complete mapping.
pub(super) struct Inventory<'a> {
    expected: BTreeSet<&'a str>,
    records: BTreeMap<&'a str, &'a Value>,
    digest: String,
    exact: bool,
}

impl<'a> Inventory<'a> {
    pub(super) fn new(
        inv: &'a RawDriverExtraction,
        child: &str,
        mir: &'a Value,
    ) -> Result<Self, VerifyError> {
        let expected = inv
            .instance_ids
            .iter()
            .flatten()
            .filter(|(_, def)| def == child)
            .map(|(symbol, _)| symbol.as_str())
            .collect::<BTreeSet<_>>();
        let mut records = BTreeMap::new();
        let rows = &mir["poll_instances"];
        let exact = rows.as_array().is_some_and(|all| {
            all.iter().all(|r| {
                r["coroutine"]["symbol"]
                    .as_str()
                    .is_some_and(|s| records.insert(s, r).is_none())
            })
        }) && records.keys().copied().eq(expected.iter().copied());
        Ok(Self {
            expected,
            records,
            digest: canonical_json_sha256(rows)?,
            exact,
        })
    }
}

pub(super) struct Definitions<'a>(BTreeMap<&'a str, &'a RawRustFunction>);

type Check<T> = Result<T, &'static str>;

fn text<'a>(value: &'a Value, key: &str) -> Check<&'a str> {
    value[key]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or("missing compiler identity")
}

fn unique<T>(mut rows: impl Iterator<Item = T>) -> Check<T> {
    let row = rows.next().ok_or("missing site or instance")?;
    if rows.next().is_some() {
        return Err("ambiguous site or instance");
    }
    Ok(row)
}

fn array<'a>(value: &'a Value, key: &str) -> Check<&'a [Value]> {
    value[key]
        .as_array()
        .map(Vec::as_slice)
        .ok_or("missing compiler inventory")
}

fn origin<'a>(body: &'a Value, field: &str, block: usize) -> Check<&'a Value> {
    unique(array(body, field)?.iter().filter(|s| s["block"] == block))
}

// A span alone can be shared by macro expansions or multiple drops.
// Match the declaration, operation and cleanup path too. Never pair
// blocks by ordinal between different MIR stages.
fn same_site(a: &Value, b: &Value) -> bool {
    a["span"].is_object()
        && a["span"] == b["span"]
        && a["kind"] == b["kind"]
        && a["cleanup"] == b["cleanup"]
        && a["method"] == b["method"]
}

fn emitted(inv: &RawDriverExtraction, symbol: &str, def: &str) -> bool {
    let Some(ids) = &inv.instance_ids else {
        return false;
    };
    ids.binary_search_by(|(s, _)| s.as_str().cmp(symbol))
        .is_ok_and(|idx| ids[idx].1 == def)
}

impl Request<'_> {
    fn instance(&self, row: &Value, def: &str, provider: &str) -> Check<Instance> {
        let item: Instance =
            Instance::deserialize(row).map_err(|_| "missing instance selection")?;
        if item.definition != def
            || item.provider != provider
            || item.substitution.is_empty()
            || !item.emitted
            || !emitted(self.inventory, &item.symbol, def)
        {
            return Err("unbound or non-emitted poll instance");
        }
        Ok(item)
    }
}

impl<'a> Definitions<'a> {
    pub(super) fn new(
        reports: &'a [RustExtractionReport],
        dependencies: &BTreeSet<String>,
    ) -> Self {
        // The workspace graph has already rejected duplicate definitions.
        let mut defs = BTreeMap::new();
        for report in reports {
            for unit in &report.units {
                if dependencies.contains(&unit.id) {
                    let raw = &report.extraction.functions[unit.function_index];
                    defs.insert(raw.def_hash.as_str(), raw);
                }
            }
        }
        Self(defs)
    }

    pub(super) fn check<E: AnTTExecutor>(
        &self,
        request: Request<'_>,
        v: &mut TargetVerdict,
        engine: &VerificationEngine<E>,
    ) -> Result<Vec<Report>, VerifyError> {
        let mut results = Vec::new();
        let Some(wrapper) = self.0.get(request.wrapper) else {
            return Ok(results);
        };
        let forward = &wrapper.mir_safety["poll_forward"];
        let Some(inner) = forward["callee"].as_str().and_then(|hash| self.0.get(hash)) else {
            return Ok(results);
        };
        let source = &inner.mir_safety;
        let open: Vec<_> = source["interaction_sites"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|s| {
                s["caller"] == inner.def_hash
                    && matches!(s["kind"].as_str(), Some("open" | "unknown-drop"))
            })
            .collect();
        if open.is_empty() {
            return Ok(results);
        }
        // Iterate the independently collected emitted inventory, never just
        // the rows for which the compiler succeeded in resolving a call.
        for &symbol in &request.instances.expected {
            let mut report = Report {
                caller: request.owner.to_owned(),
                await_theorem: request.proof.to_owned(),
                poll_block: request.block,
                symbol: symbol.to_owned(),
                coroutine: None,
                wrapper: None,
                inner: None,
                template_sha256: None,
                concrete_sha256: None,
                sites: Vec::new(),
                interactions: Vec::new(),
                box_cleanup: Vec::new(),
                open_dispatch: true,
                unknown_drop: true,
                theorem: None,
                diagnostic: None,
            };
            match report.resolve(&request, wrapper, inner, &open) {
                Ok(concrete) => {
                    let digest = canonical_json_sha256(&(
                        &report,
                        &request.instances.digest,
                        &wrapper.mir_safety["mir_sha256"],
                        &source["mir_sha256"],
                    ))?;
                    let project = proof::project(&report.sites, &digest).ok_or_else(|| {
                        VerifyError::RustMir("invalid concrete poll mapping".into())
                    })?;
                    let receipt = engine.executor().execute(&project)?;
                    check_project(&receipt, &project)?;
                    report.theorem = project.shown_theorems.first().cloned();
                    v.theorem_names.extend(project.shown_theorems);
                    v.conjunct_receipts.push(receipt);
                    box_cleanup::check(&mut report, concrete, request.inventory, v, engine)?;
                }
                Err(reason) => report.diagnostic = Some(reason.into()),
            }
            results.push(report);
        }
        Ok(results)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Selection {
    pub block: usize,
    /// Type of the instantiated MIR place before looking up its glue.
    pub drop_type: Option<String>,
    pub edge: Value,
}

fn block(value: &Value, field: &str) -> Check<usize> {
    value[field]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or("missing block")
}

fn link(pre: &Value, block_id: usize, optimized: &Value, target: &Instance) -> Check<()> {
    let site = origin(pre, "poll_origins", block_id)?;
    let method = text(site, "method")?;
    if !same_site(site, optimized)
        || site["kind"] != "call"
        || site["cleanup"] != false
        || target.trait_item.as_deref() != Some(method)
        || array(pre, "poll_origins")?
            .iter()
            .filter(|s| same_site(s, site))
            .count()
            != 1
    {
        return Err("missing or ambiguous poll origin");
    }
    Ok(())
}

impl Report {
    fn resolve<'a>(
        &mut self,
        r: &Request<'a>,
        wrapper: &RawRustFunction,
        inner: &RawRustFunction,
        open: &[&Value],
    ) -> Check<&'a Value> {
        if !r.instances.exact {
            return Err("incomplete poll instance inventory");
        }
        let instance = r
            .instances
            .records
            .get(self.symbol.as_str())
            .ok_or("missing emitted coroutine")?;
        self.coroutine = Some(r.instance(&instance["coroutine"], r.child, r.provider)?);
        let site = origin(instance, "sites", r.block)?;
        let outer = r.instance(&site["wrapper"], r.wrapper, r.dependency)?;
        let state = r.instance(&site["inner"], &inner.def_hash, r.dependency)?;
        if wrapper.mir_safety["provider_hash"] != r.dependency
            || inner.mir_safety["provider_hash"] != r.dependency
            || site["wrapper_origin"]["block"] != site["wrapper_block"]
            || site["inner_origin"]["block"] != site["inner_block"]
            || !site["wrapper_block"].is_u64()
            || !site["inner_block"].is_u64()
        {
            return Err("wrong poll provider or block");
        }
        link(r.mir, r.block, &site["wrapper_origin"], &outer)?;
        let poll = block(&wrapper.mir_safety["poll_forward"], "poll_block")?;
        link(&wrapper.mir_safety, poll, &site["inner_origin"], &state)?;
        self.wrapper = Some(outer);
        self.inner = Some(state);
        let template = &site["generic"];
        let concrete = &site["concrete"];
        let template_sha = text(template, "mir_sha256")?;
        let concrete_sha = text(concrete, "mir_sha256")?;
        if !is_valid_sha256_hex(template_sha)
            || !is_valid_sha256_hex(concrete_sha)
            || block(template, "block_count")? != block(concrete, "block_count")?
        {
            return Err("inconsistent specialized MIR");
        }
        self.template_sha256 = Some(template_sha.to_owned());
        self.concrete_sha256 = Some(concrete_sha.to_owned());
        self.interactions = array(concrete, "interaction_sites")?.to_vec();
        self.open_dispatch = concrete["open"] != false;
        self.unknown_drop = concrete["unknown_drop"] != false;
        let bodies = Bodies::compare(template, concrete, &inner.def_hash)?;
        let mut covered = BTreeSet::new();
        for source in open {
            let bb = block(source, "block")?;
            let pre = origin(&inner.mir_safety, "poll_origins", bb)?;
            let mut row = Mapping {
                source_block: bb,
                cleanup: source["cleanup"].as_bool().ok_or("missing cleanup role")?,
                origin: pre.clone(),
                candidates: Vec::new(),
                diagnostic: None,
            };
            if let Err(reason) = bodies.select(&mut row, source, &inner.mir_safety, r.inventory) {
                row.diagnostic = Some(reason.to_owned());
            } else {
                covered.extend(row.candidates.iter().map(|c| c.block));
            }
            self.sites.push(row);
        }
        if self.sites.iter().any(|row| row.diagnostic.is_some()) {
            return Err("unresolved concrete poll obligations");
        }
        if bodies.template.iter().any(|(bb, s)| {
            matches!(s["kind"].as_str(), Some("open" | "unknown-drop")) && !covered.contains(bb)
        }) {
            return Err("additional open optimized poll site");
        }
        Ok(concrete)
    }
}

type Edges<'a> = BTreeMap<usize, &'a Value>;
struct Bodies<'a> {
    template: Edges<'a>,
    concrete: Edges<'a>,
    origins: Edges<'a>,
    instantiated: Edges<'a>,
}

fn index<'a>(rows: impl Iterator<Item = &'a Value>, n: usize) -> Check<Edges<'a>> {
    let mut by_block = BTreeMap::new();
    for row in rows {
        let bb = block(row, "block")?;
        if bb >= n || by_block.insert(bb, row).is_some() {
            return Err("invalid specialized block inventory");
        }
    }
    Ok(by_block)
}

impl<'a> Bodies<'a> {
    fn compare(generic: &'a Value, concrete: &'a Value, def: &str) -> Check<Self> {
        let n = block(generic, "block_count")?;
        let root = |body: &'a Value| {
            index(
                array(body, "interaction_sites")?
                    .iter()
                    .filter(|e| e["caller"] == def),
                n,
            )
        };
        let before = root(generic)?;
        let after = root(concrete)?;
        let source = index(array(generic, "origins")?.iter(), n)?;
        let applied = index(array(concrete, "origins")?.iter(), n)?;
        // These are the same optimized body before and after substituting
        // the selected arguments. No intervening optimization is allowed.
        if before.keys().ne(after.keys())
            || source.keys().ne(applied.keys())
            || before.iter().any(|(bb, a)| {
                ["normal", "unwind", "cleanup"]
                    .iter()
                    .any(|key| a[key] != after[bb][key])
            })
            || source.iter().any(|(bb, a)| {
                ["span", "method", "cleanup", "kind"]
                    .iter()
                    .any(|key| a[key] != applied[bb][key])
            })
        {
            return Err("substitution changed the poll control flow");
        }
        Ok(Self {
            template: before,
            concrete: after,
            origins: source,
            instantiated: applied,
        })
    }

    fn select(
        &self,
        row: &mut Mapping,
        source: &Value,
        mir: &Value,
        inv: &RawDriverExtraction,
    ) -> Check<()> {
        let pre = &row.origin;
        let kind = text(pre, "kind")?;
        let ty = text(pre, "generic_type")?;
        if pre["cleanup"] != source["cleanup"]
            || !matches!(
                (kind, source["kind"].as_str()),
                ("call", Some("open")) | ("drop", Some("unknown-drop"))
            )
        {
            return Err("unexpected generic site");
        }
        let matches = |o: &Value| same_site(pre, o) && o["generic_type"] == ty;
        let expected = array(mir, "poll_origins")?
            .iter()
            .filter(|o| matches(o))
            .count();
        for (&bb, origin) in &self.origins {
            if !matches(origin) {
                continue;
            }
            let before = self
                .template
                .get(&bb)
                .ok_or("missing template call or drop")?;
            if before["kind"] != source["kind"] || before["cleanup"] != source["cleanup"] {
                return Err("generic call or drop changed before substitution");
            }
            let edge = self.concrete[&bb];
            let site = self.instantiated[&bb];
            let drop_type = if kind == "drop" {
                Some(text(site, "drop_type")?.to_owned())
            } else {
                None
            };
            let choice = Selection {
                block: bb,
                drop_type,
                edge: edge.clone(),
            };
            choice.validate(inv, pre)?;
            row.candidates.push(choice);
        }
        let first = row
            .candidates
            .first()
            .ok_or("no matching optimized call or drop")?;
        // One source operation may occur on multiple branches with the
        // same span. Retain the whole equivalence class only when every
        // possible pairing selects the exact same instance.
        if row.candidates.len() != expected || row.candidates.iter().any(|c| !c.same_target(first))
        {
            return Err("ambiguous specialized poll selection");
        }
        Ok(())
    }
}

impl Selection {
    fn same_target(&self, other: &Self) -> bool {
        self.drop_type == other.drop_type
            && [
                "callee",
                "provider",
                "kind",
                "symbol",
                "substitution",
                "trait_item",
                "shim",
                "emitted",
                "drop_type",
            ]
            .iter()
            .all(|k| self.edge[k] == other.edge[k])
    }

    fn validate(&self, inv: &RawDriverExtraction, pre: &Value) -> Check<()> {
        let edge = &self.edge;
        if let Some(ty) = &self.drop_type {
            if edge["kind"] == "noop-drop"
                && text(edge, "drop_type")? == ty
                && edge["callee"].is_null()
                && edge["shim"].is_null()
            {
                return Ok(());
            }
            if edge["kind"] != "glue"
                || text(edge, "drop_type")? != ty
                || !is_valid_sha256_hex(text(edge, "shim")?)
            {
                return Err("wrong or unresolved drop glue");
            }
        } else if edge["kind"] != "call" || text(edge, "trait_item")? != text(pre, "method")? {
            return Err("unresolved or mismatched trait item");
        }
        let callee = text(edge, "callee")?;
        let symbol = text(edge, "symbol")?;
        text(edge, "substitution")?;
        text(edge, "provider")?;
        if edge["emitted"] != emitted(inv, symbol, callee) {
            return Err("mismatched codegen identity");
        }
        Ok(())
    }
}
