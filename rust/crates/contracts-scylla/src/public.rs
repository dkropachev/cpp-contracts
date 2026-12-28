//! Bind the public API laws to qualified Rust methods. The selector table
//! identifies the surface of the API. Only compiler evidence can establish
//! which operations are present in a particular build.

use crate::Result;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalog {
    state: BTreeMap<String, String>,
    progress: BTreeMap<String, String>,
    laws: Vec<Binding>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    families: String,
    methods: String,
    law: Law,
}

#[derive(Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Law {
    result: String,
    #[serde(default)]
    writes: String,
    #[serde(default)]
    requires: String,
    #[serde(default)]
    failure: String,
}

impl Law {
    fn result(result: impl Into<String>) -> Self {
        Self {
            result: result.into(),
            ..Self::default()
        }
    }

    fn constant(owner: &str, item: &str) -> Result<Self> {
        if item == "OPCODE" {
            return Ok(Self::result("Opcode for the serialized message. Startup 1, Options 5, Query 7, Prepare 9, Execute 10, Register 11, Batch 13, AuthResponse 15."));
        }
        let value = match owner {
            "scylla_cql::frame::flag" => match item {
                "COMPRESSION" => "1",
                "TRACING" => "2",
                "CUSTOM_PAYLOAD" => "4",
                "WARNING" => "8",
                _ => return Err(format!("unknown frame flag {item}")),
            },
            "scylla_cql::frame::request::options" => {
                let value = if item == "DEFAULT_CQL_PROTOCOL_VERSION" {
                    "4.0.0"
                } else {
                    item
                };
                return Ok(Self::result(format!(
                    "Compile-time value equals '{value}'."
                )));
            }
            _ => match item {
                "EMPTY" => "zero encoded cells and zero payload bytes",
                "DEFAULT_MAX_CAPACITY" => "128",
                "EPHEMERAL_PORT_RANGE" => "49152 through 65535 inclusive",
                "MIN" => "i64::MIN milliseconds",
                "MAX" => "i64::MAX milliseconds",
                "SCYLLA_LWT_ADD_METADATA_MARK_EXTENSION" => "'SCYLLA_LWT_ADD_METADATA_MARK'",
                "LWT_OPTIMIZATION_META_BIT_MASK_KEY" => "'LWT_OPTIMIZATION_META_BIT_MASK'",
                _ => return Err(format!("unknown public constant {owner}::{item}")),
            },
        };
        Ok(Self::result(format!("Compile-time value equals {value}.")))
    }
}

impl Catalog {
    fn index(&self) -> Result<BTreeMap<(&str, &str), &Law>> {
        let mut laws = BTreeMap::new();
        for binding in &self.laws {
            let law = &binding.law;
            if law.result.trim().is_empty()
                || !law
                    .writes
                    .split_whitespace()
                    .all(|w| self.state.contains_key(w))
            {
                return Err(format!(
                    "missing outcome or state transition for {}",
                    binding.families
                ));
            }
            for family in binding.families.split_whitespace() {
                for method in binding.methods.split_whitespace() {
                    if laws.insert((family, method), law).is_some() {
                        return Err(format!("overlapping API laws for {family}::{method}"));
                    }
                }
            }
        }
        Ok(laws)
    }

    // Progress premises describe the environment. The effect frame applies
    // even on a prefix that ends in cancellation or failure.
    fn lifecycle(&self, mode: &str, effects: &str, method: &str) -> Value {
        let mut writes: BTreeSet<_> = effects.split_whitespace().collect();
        let mut premises = BTreeSet::from(["local"]);
        premises.extend(
            writes
                .iter()
                .copied()
                .filter(|w| self.progress.contains_key(*w)),
        );
        if matches!(mode, "future" | "stream") {
            premises.insert("scheduling");
        }
        if writes.contains("attempts") {
            if writes.contains("wire") || writes.contains("connections") {
                premises.extend(["transport", "callbacks", "timeout"]);
            }
            writes.extend(["callbacks", "policy", "timer"]);
        }
        if writes.contains("wire") || writes.contains("pager") {
            premises.insert("transport");
        }
        if writes.contains("timer") {
            writes.insert("clock");
            premises.insert("clock");
        }
        if method == "read_response_frame" {
            writes.insert("callbacks");
            premises.insert("callbacks");
        }
        let shutdown = matches!(method, "shutdown" | "shutdown_timeout" | "shutdown_forced");
        if shutdown {
            premises.insert("callbacks");
        }
        if method == "shutdown" {
            premises.insert("drain");
        }
        let mut cancellation = match mode {
            "future" => "Drop before first poll abandons captures only. Drop after Pending gives no result and releases caller ownership. Completed effects persist.",
            "stream" => "Drop between polls stops consumer delivery. Already submitted page fetches can outlive the consumer.",
            _ => "No caller cancellation point within this synchronous operation.",
        }.to_owned();
        let mut cleanup = "Drop untransferred owned values once on exit. Borrowed outputs retain their declared lifetimes.".to_owned();
        if writes.contains("attempts") || writes.contains("pager") {
            cleanup.push_str(" Release admissions and queued permits. Outstanding generations remain reserved until safe matching retirement or connection destruction. Never infer server rollback.");
        }
        if writes.contains("transport") {
            cancellation.push_str(" A partial read can advance the reader. Discard the connection or resume with the consumed prefix accounted for.");
        }
        if writes.contains("workers") {
            if writes.contains("pager") {
                cleanup.push_str(concat!(
                    " The receiver owns the untracked continuation worker, if any. Dropping the pager or stream ",
                    "aborts that worker without joining it. Session shutdown does not join this worker. ",
                    "Page requests still require admission, released before waiting to hand off a fetched page."
                ));
            } else {
                cleanup.push_str(" Signal owned tasks on teardown. A stop request alone does not establish completed joins.");
            }
        }
        if shutdown {
            cancellation.push_str(" Once closed, admission stays closed. Call shutdown again to finish interrupted teardown.");
        }
        if matches!(method, "query_iter" | "execute_iter" | "execute_bound_iter") {
            cancellation.push_str(" Drop before handoff aborts any spawned page worker still owned by the constructor.");
        }
        if writes.contains("cache") {
            cleanup.push_str(" Release cache guards before waiting for network service.");
        }
        let transitions: BTreeMap<_, _> =
            writes.iter().map(|&key| (key, &self.state[key])).collect();
        json!({"effects":writes,"transitions":transitions,"progress_if":premises,
               "cancellation":cancellation,"cleanup":cleanup})
    }
}

/// Return the reviewed law, expected error and return shape, and each mode's
/// effects and progress obligations for every qualified selector in `selectors`.
pub fn declarations_from_str(selectors: &str) -> Result<Value> {
    let catalog: Catalog =
        serde_json::from_str(include_str!("public/laws.json")).map_err(|e| e.to_string())?;
    let laws = catalog.index()?;
    let mut output =
        json!({"state":catalog.state,"progress":catalog.progress,"selectors":{},"lifecycle":{}});
    for (index, line) in selectors.lines().enumerate() {
        let mut parts = line.split('\t');
        let [Some(family), Some(owner), Some(methods), Some(shape), None] =
            std::array::from_fn(|_| parts.next())
        else {
            return Err(format!("malformed public selector on line {}", index + 1));
        };
        if [family, owner, methods, shape]
            .iter()
            .any(|s| s.trim().is_empty())
        {
            return Err(format!("empty public selector field on line {}", index + 1));
        }
        for method in methods.split_whitespace() {
            // A trailing bang with no type names a fallible operation with
            // no named driver error. An absent bang means infallible.
            let (name, error) = method
                .split_once('!')
                .map_or((method, None), |(name, error)| (name, Some(error)));
            let key = format!("{owner}::{name}");
            if output["selectors"].get(&key).is_some() {
                return Err(format!("overlapping API selector: {key}"));
            }
            if (shape == "-") != matches!(family, "constant" | "constructor") {
                return Err(format!("missing or unexpected return type: {key}"));
            }
            let generated;
            let law = match family {
                "constructor" => {
                    generated = Law::result(format!("Construct {key} with exactly the supplied fields in declaration order. Projecting them recovers the moved arguments."));
                    &generated
                }
                "constant" => {
                    generated = Law::constant(owner, name)?;
                    &generated
                }
                _ => laws
                    .get(&(family, name))
                    .copied()
                    .ok_or_else(|| format!("missing API law for {family}::{name}"))?,
            };
            output["selectors"][&key] = json!([family, law, error, shape]);
            for mode in ["synchronous", "future", "stream"] {
                output["lifecycle"][&key][mode] = catalog.lifecycle(mode, &law.writes, name);
            }
        }
    }
    if selectors.is_empty() {
        return Err("empty public selector table".into());
    }
    Ok(output)
}

/// Return declarations parsed from the embedded `public_selectors.tsv` asset.
pub fn embedded_declarations() -> Result<Value> {
    declarations_from_str(crate::assets::PUBLIC_SELECTORS_TSV)
}

/// Return the reviewed law, expected error and return shape, and each mode's
/// effects and progress obligations for every qualified selector.
///
/// Reads the embedded `public_selectors.tsv` asset by default; if the caller's
/// checkout provides a local override at `contracts/public_selectors.tsv`, uses it.
pub fn declarations(driver: &Path) -> Result<Value> {
    let path = driver.join("contracts/public_selectors.tsv");
    if path.is_file() {
        let selectors =
            fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        declarations_from_str(&selectors)
    } else {
        embedded_declarations()
    }
}
