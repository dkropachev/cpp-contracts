//! A separate build-wide memory check. Neither source verification nor
//! progress gets credit from this report. Every input to the kernel project
//! is recovered from the live rustc invocation on each scorecard replay.
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::evidence::RustBuild;
use contracts_antt::{AnTTProjectInput, AnTTReceipt};
use contracts_frontend_rust::RustExtractionReport;
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, ProofStatus};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Report {
    pub obligations: BTreeMap<String, Obligation>,
    pub inventory_sha256: String,
    pub external_definitions: BTreeSet<String>,
    pub bound_instances: BTreeMap<String, String>,
    /// Generated code, shims and other emitted definitions which cannot
    /// be mapped to a supported monomorphic body cannot just disappear.
    pub unbound_instances: BTreeMap<String, String>,
    pub proof: Option<AnTTReceipt>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    pub definition: String,
    pub mir_sha256: Option<String>,
    pub trace: Value,
    pub status: ProofStatus,
    pub diagnostic: Option<String>,
    pub related_definition: Option<String>,
    pub theorem: Option<String>,
}

impl Report {
    // Check the internal join and every theorem again after deserialization.
    // Live replay is still required to authenticate the compiler observations.
    pub(crate) fn verify_integrity(&self, build: &RustBuild) -> Result<(), VerifyError> {
        let invalid =
            || VerifyError::IntegrityViolation("inconsistent Rust memory evidence".into());
        let instances = build.instance_ids.as_ref().ok_or_else(invalid)?;
        let bodies = self
            .obligations
            .values()
            .map(|row| (row.definition.as_str(), &row.trace))
            .collect::<BTreeMap<_, _>>();
        if build.cargo_check
            || !is_valid_sha256_hex(&self.inventory_sha256)
            || !is_valid_sha256_hex(&build.compiler_sha256)
            || build.target_ids.len() != self.obligations.len()
            || bodies.len() != self.obligations.len()
            || !build
                .target_ids
                .iter()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .eq(self.obligations.keys())
            || self.bound_instances.iter().any(|(s, id)| {
                !bodies.contains_key(id.as_str()) || self.unbound_instances.contains_key(s)
            })
            || instances.iter().any(|(s, id)| {
                self.bound_instances
                    .get(s)
                    .or_else(|| self.unbound_instances.get(s))
                    != Some(id)
            })
        {
            return Err(invalid());
        }
        let mut rows = self.obligations.clone();
        let regenerated = project(
            &build.compiler_sha256,
            &self.inventory_sha256,
            &bodies,
            &mut rows,
        )?;
        if rows != self.obligations {
            return Err(invalid());
        }
        match &self.proof {
            Some(proof) if !regenerated.shown_theorems.is_empty() => {
                super::check_project(proof, &regenerated)
            }
            None if regenerated.shown_theorems.is_empty() => Ok(()),
            _ => Err(invalid()),
        }
    }

    // Only meaningful on a fresh build (or after comparison with one).
    pub fn complete(&self) -> bool {
        self.proof.is_some() && !self.obligations.is_empty() && self.unresolved() == 0
    }

    pub fn unresolved(&self) -> usize {
        self.external_definitions.len()
            + self.unbound_instances.len()
            + self
                .obligations
                .values()
                .filter(|o| o.status != ProofStatus::Proved)
                .count()
    }

    pub fn first_open(&self) -> String {
        if let Some((id, row)) = self
            .obligations
            .iter()
            .find(|(_, x)| x.status != ProofStatus::Proved)
        {
            return format!(
                "{id} {}",
                row.diagnostic
                    .as_deref()
                    .unwrap_or("unproved memory operation")
            );
        }
        if let Some(id) = self.external_definitions.first() {
            return format!("unresolved external instantiations of {id}");
        }
        self.unbound_instances.keys().next().map_or_else(
            || "missing compiled memory inventory".into(),
            |s| format!("unmodelled codegen instance {s}"),
        )
    }
}

struct Goal {
    status: ProofStatus,
    diagnostic: Option<String>,
    related: Option<String>,
    proposition: String,
    witness: String,
}

fn order(access: &Value) -> Option<&'static str> {
    Some(match access["ordering"].as_str()? {
        "Relaxed" => "relaxed",
        "Release" => "release",
        "Acquire" => "acquire",
        "SeqCst" => "seq",
        _ => return None,
    })
}

fn synchronization(trace: &Value, bodies: &BTreeMap<&str, &Value>) -> Option<Goal> {
    let sending = trace["kind"] == "publish";
    let opposite = if sending { "consume" } else { "publish" };
    let mut peers = bodies.iter().filter(|(_, other)| {
        other["kind"] == opposite
            && trace["object"] == other["object"]
            && ["payload", "flag"].iter().all(|&k| {
                trace[k]["field"] == other[k]["field"] && trace[k]["ty"] == other[k]["ty"]
            })
    });
    let (peer, other) = peers.next()?;
    if peers.next().is_some() || trace["flag"]["field"] == trace["payload"]["field"] {
        return None;
    }
    let (send, read) = if sending {
        (trace, *other)
    } else {
        (*other, trace)
    };
    let w = order(&send["payload"])?;
    let f = order(&send["flag"])?;
    let g = order(&read["flag"])?;
    let r = order(&read["payload"])?;
    let check = format!("linked {w} {f} {g} {r}");
    let related = Some((*peer).into());
    if w == "acquire"
        || !matches!(f, "release" | "seq")
        || !matches!(g, "acquire" | "seq")
        || r == "release"
    {
        return Some(Goal {
            status: ProofStatus::Violated,
            diagnostic: Some(format!(
                "no release/acquire publication edge ({w}, {f}, {g}, {r})"
            )),
            related,
            proposition: format!("{check} ≡ false"),
            witness: "refl".into(),
        });
    }
    Some(Goal {
        status: ProofStatus::Conditional,
        diagnostic: Some("requires the same live object, an initially false flag, a read from this publication and no competing writes".into()),
        related,
        proposition: format!("(seen : Bool) → seen ≡ true → Edge ({check}) seen 0 3"),
        witness: "λ seen h. chain 0 1 3 (writes true seen) (chain 1 2 3 (sync seen h) (reads true seen))".into(),
    })
}

struct Access {
    term: String,
    proof: String,
}

impl Access {
    fn store(trace: &Value) -> Option<Self> {
        let w = trace["layout"]["size"].as_u64()?;
        let a = trace["layout"]["align"].as_u64()?;
        let p = trace["pointer"].as_u64()?;
        let mut access = Self {
            term: format!("writeAt {p} {w} {a}"),
            proof: format!("put {w} {a} {p} omega omega"),
        };
        match trace["kind"].as_str()? {
            "store" if p == 1 => {}
            "raw" if p > 1 => access = access.observe(p).lend(1, p),
            "destructor" if p > 1 => access = access.lend(1, p),
            _ => return None,
        }
        Some(access)
    }

    fn lend(self, from: u64, to: u64) -> Self {
        Self {
            term: format!("derive {from} {to} ({})", self.term),
            proof: format!("lend {from} {to} ({})", self.proof),
        }
    }

    fn observe(self, p: u64) -> Self {
        Self {
            term: format!("readBack ({}) {p}", self.term),
            proof: format!("observe {p} ({})", self.proof),
        }
    }

    fn call(trace: &Value, callee: &Value) -> Option<Self> {
        let target = Self::store(callee)?;
        let arg = trace["argument"].as_u64()?;
        let mut access = Self {
            term: format!("invoke {arg} ({})", target.term),
            proof: format!("call {arg} ({})", target.proof),
        };
        let mut seen = BTreeSet::from([1]);
        let loans = trace["loans"].as_array()?;
        let mut current = arg;
        for loan in loans.iter().rev() {
            let from = loan["parent"].as_u64()?;
            let to = loan["child"].as_u64()?;
            if to != current || !seen.insert(to) {
                return None;
            }
            current = from;
            access = access.lend(from, to);
        }
        let read = trace["read"].as_u64()?;
        if current != 1 || read != 1 {
            return None;
        }
        Some(access.observe(read))
    }
}

fn cleanup(trace: &Value, destructor: Option<&Value>) -> Option<Access> {
    let normal = trace["normal"]["block"].as_u64()?;
    let unwind = trace["unwind"]["block"].as_u64()?;
    let owner = trace["normal"]["owner"].as_u64()?;
    if trace["unwind"]["owner"].as_u64()? != owner || normal == unwind {
        return None;
    }
    let (mut result, movement_rule) = if let Some(callee) = destructor {
        let drop = Access::store(callee)?;
        (
            Access {
                term: format!("split {normal} {owner} {unwind} {owner} ({})", drop.term),
                proof: format!("both {owner} {normal} {unwind} ({})", drop.proof),
            },
            "moved",
        )
    } else {
        let pinned = trace["pinned"].as_bool()?;
        (
            Access {
                term: format!("retire {normal} {owner} addr {unwind} {owner} addr {pinned}"),
                proof: format!("dispose {owner} {normal} {unwind} addr {pinned}"),
            },
            "carry",
        )
    };
    let mut current = owner;
    for movement in trace["moves"].as_array()?.iter().rev() {
        let from = movement["from"].as_u64()?;
        let to = movement["to"].as_u64()?;
        if to != current || from == to {
            return None;
        }
        current = from;
        result = Access {
            term: format!("transfer {from} {to} ({})", result.term),
            proof: format!("{movement_rule} {from} {to} ({})", result.proof),
        };
    }
    (current == trace["owner"].as_u64()?).then_some(result)
}

fn goal(trace: &Value, bodies: &BTreeMap<&str, &Value>) -> Option<Goal> {
    let kind = trace["kind"].as_str()?;
    if matches!(kind, "publish" | "consume") {
        return synchronization(trace, bodies);
    }
    let w = trace["layout"]["size"].as_u64()?;
    let a = trace["layout"]["align"].as_u64()?;
    if w == 0 || !a.is_power_of_two() {
        return None;
    }
    if kind == "heap" {
        let pinned = trace["pinned"].as_bool()?;
        let owner = trace["owner"].as_u64()?;
        let path = cleanup(trace, None)?;
        return Some(Goal {
            status: ProofStatus::Conditional,
            diagnostic: Some("requires successful initialized allocation, callback isolation and sysroot destruction/deallocation".into()),
            related: Some(trace["constructor"].as_str()?.into()),
            proposition: format!("(addr capacity : ℕ) → addr + {w} ≤ capacity → (Stable addr {owner} {pinned} ({})) × ((i : ℕ) → i < {w} → addr + i < capacity)", path.term),
            witness: format!("λ addr capacity fits. ({}, within {w} addr capacity fits)", path.proof),
        });
    }
    let mut related = None;
    let mut relation = "Exclusive";
    let mut holder = 1;
    let mut diagnostic = None;
    let mut status = ProofStatus::Proved;
    let access = match kind {
        "call" | "guard" => {
            let (field, expected) = if kind == "call" {
                ("callee", "store")
            } else {
                ("destructor", "destructor")
            };
            let id = trace[field].as_str()?;
            let callee = bodies.get(id)?;
            if callee["kind"] != expected || trace["layout"] != callee["layout"] {
                return None;
            }
            related = Some(id.into());
            if kind == "call" {
                Access::call(trace, callee)?
            } else {
                relation = "Once";
                holder = trace["owner"].as_u64()?;
                diagnostic =
                    Some("cleanup on return and unwind depends on callback isolation".into());
                status = ProofStatus::Conditional;
                cleanup(trace, Some(callee))?
            }
        }
        _ => Access::store(trace)?,
    };
    Some(Goal {
        status, diagnostic, related,
        proposition: format!("({relation} {w} {a} {holder} ({})) × ((base capacity : ℕ) → base + {w} ≤ capacity → (i : ℕ) → i < {w} → base + i < capacity)", access.term),
        witness: format!("({}, within {w})", access.proof),
    })
}

fn project(
    compiler: &str,
    inventory_sha256: &str,
    bodies: &BTreeMap<&str, &Value>,
    obligations: &mut BTreeMap<String, Obligation>,
) -> Result<AnTTProjectInput, VerifyError> {
    let mut project = AnTTProjectInput::new("obligations");
    let mut text = String::from(include_str!("memory.antt"));
    for (id, row) in obligations {
        let Some(g) = goal(&row.trace, bodies) else {
            row.status = ProofStatus::Unsupported;
            row.diagnostic =
                Some("unsupported memory operation, lifetime, dispatch or cleanup path".into());
            row.theorem = None;
            row.related_definition = None;
            continue;
        };
        let digest = canonical_json_sha256(&(
            compiler,
            inventory_sha256,
            id,
            &row.definition,
            &row.mir_sha256,
            &row.trace,
            &g.related,
        ))?;
        let name = format!("memory_{digest}");
        writeln!(
            text,
            "\npub {name} : {}\n{name} = {}",
            g.proposition, g.witness
        )
        .unwrap();
        let theorem = format!("obligations.{name}");
        project.show_theorem(theorem.clone());
        row.theorem = Some(theorem);
        row.status = g.status;
        row.diagnostic = g.diagnostic;
        row.related_definition = g.related;
    }
    project.add_file("src/Lib.antt", text);
    Ok(project)
}

pub fn verify<E: AnTTExecutor>(
    extraction: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    compiler: &str,
) -> Result<Report, VerifyError> {
    let raw = &extraction.extraction;
    let missing =
        || VerifyError::IntegrityViolation("incomplete compiled Rust memory inventory".into());
    let instances = raw.instance_ids.as_ref().ok_or_else(missing)?;
    let inventory = raw.specializations.as_ref().ok_or_else(missing)?;
    let inventory_sha256 = canonical_json_sha256(inventory)?;
    let functions = raw
        .functions
        .iter()
        .map(|f| (f.def_hash.as_str(), f))
        .collect::<BTreeMap<_, _>>();
    if !functions
        .keys()
        .copied()
        .eq(inventory.definitions.keys().map(String::as_str))
    {
        return Err(missing());
    }
    if extraction.units.len() != raw.functions.len() || !is_valid_sha256_hex(compiler) {
        return Err(missing());
    }
    let mut bodies = BTreeMap::new();
    let mut obligations = BTreeMap::new();
    for def in &extraction.units {
        let f = raw.functions.get(def.function_index).ok_or_else(missing)?;
        let trace = &f.mir_safety["memory_trace"];
        let mir = f.mir_safety["mir_sha256"].as_str();
        let usable = !f.is_unsafe
            && !f.is_async
            && !f.is_generic
            && def
                .source_sha256
                .as_deref()
                .is_some_and(is_valid_sha256_hex)
            && mir.is_some_and(is_valid_sha256_hex)
            && (trace["kind"] == "raw" || f.mir_safety["has_unsafe_syntax"] == false)
            && ["closures", "coroutine_bodies"]
                .iter()
                .all(|&key| f.mir_safety[key].as_array().is_some_and(Vec::is_empty));
        let trace = if usable { trace } else { &Value::Null };
        if bodies.insert(f.def_hash.as_str(), trace).is_some() {
            return Err(missing());
        }
        let row = Obligation {
            definition: f.def_hash.clone(),
            mir_sha256: mir.map(str::to_owned),
            trace: trace.clone(),
            status: ProofStatus::Unsupported,
            diagnostic: None,
            related_definition: None,
            theorem: None,
        };
        if obligations.insert(def.id.clone(), row).is_some() {
            return Err(missing());
        }
    }
    // Use the pre-inline graph as well as emitted symbols. In particular,
    // never bind compiler-generated shims by a matching DefPathHash alone.
    let mut emitted = instances
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect::<BTreeMap<_, _>>();
    let mut unbound_instances = BTreeMap::new();
    let mut bound_instances = BTreeMap::new();
    for (symbol, instance) in &inventory.instances {
        let id = instance["definition"].as_str().ok_or_else(missing)?;
        let present = emitted.remove(symbol.as_str());
        if instance["emitted"] != present.is_some() || present.is_some_and(|actual| actual != id) {
            return Err(missing());
        }
        let bound = functions.get(id).is_some_and(|f| {
            !f.is_generic
                && instance["calls"].is_array()
                && super::specialization::compiled_body(
                    symbol,
                    f,
                    &inventory.definitions[id],
                    instance,
                )
                .is_ok()
        });
        let group = if bound {
            &mut bound_instances
        } else {
            &mut unbound_instances
        };
        group.insert(symbol.clone(), id.to_owned());
    }
    if !emitted.is_empty() {
        return Err(missing());
    }
    let project = project(compiler, &inventory_sha256, &bodies, &mut obligations)?;
    let proof = if project.shown_theorems.is_empty() {
        None
    } else {
        let receipt = engine.executor().execute(&project)?;
        super::check_project(&receipt, &project)?;
        Some(receipt)
    };
    Ok(Report {
        obligations,
        inventory_sha256,
        external_definitions: inventory.external.keys().cloned().collect(),
        bound_instances,
        unbound_instances,
        proof,
    })
}
