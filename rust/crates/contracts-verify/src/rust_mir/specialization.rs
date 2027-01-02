//! Check each specialized MIR body separately. Neither a generic source
//! verdict nor a count of emitted symbols proves a particular substitution.
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::shared_scalar::{generate_shared_scalar_artifacts, SharedVerificationVerdict};
use contracts_frontend_rust::{
    driver::{specialized_unit, Specializations},
    RawRustFunction, RustDefinition, RustExtractionReport,
};
use contracts_schema::{canonical_json_sha256, ProofStatus};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Report {
    pub compiler: Specializations,
    /// Union of emitted symbols and the reachable specialized pre-inline graph.
    pub obligations: BTreeMap<String, Obligation>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    pub definition: String,
    pub target_id: Option<String>,
    pub diagnostic: Option<String>,
    /// One proof for a leaf or one caller proof per distinct selected target.
    pub proofs: BTreeMap<String, SharedVerificationVerdict>,
}

impl Obligation {
    fn proved(&self) -> bool {
        self.diagnostic.is_none()
            && !self.proofs.is_empty()
            && self
                .proofs
                .values()
                .all(|p| p.proof_status == ProofStatus::Proved)
    }
}

impl Report {
    /// Only use this result after generation or comparison with live evidence.
    pub fn complete(&self) -> bool {
        !self.obligations.is_empty()
            && self.compiler.external.is_empty()
            && self.obligations.values().all(Obligation::proved)
    }

    pub fn unresolved(&self) -> usize {
        self.compiler.external.len() + self.obligations.values().filter(|o| !o.proved()).count()
    }

    pub fn first_open(&self) -> String {
        if let Some(id) = self.compiler.external.keys().next() {
            return format!("unknown external instantiations of {id}");
        }
        self.obligations
            .iter()
            .find(|(_, o)| !o.proved())
            .map_or_else(
                || "no specialized bodies".to_owned(),
                |(symbol, o)| {
                    format!(
                        "{symbol} {}",
                        o.diagnostic.as_deref().unwrap_or("contract not proved")
                    )
                },
            )
    }

    /// Locate the first changed obligation instead of just reporting a digest.
    pub fn difference(&self, live: &Report) -> Option<String> {
        for (id, item) in &live.compiler.definitions {
            let Some(old) = self.compiler.definitions.get(id) else {
                return Some(format!("missing declaration {id}"));
            };
            if old != item {
                return Some(format!("changed HIR, macro expansion or contract for {id}"));
            }
        }
        for (symbol, row) in &live.compiler.instances {
            let Some(old) = self.compiler.instances.get(symbol) else {
                return Some(format!("missing specialization {symbol}"));
            };
            if old["calls"] != row["calls"] {
                return Some(format!("changed dispatch set for {symbol}"));
            }
            if old["binding"] != row["binding"] {
                return Some(format!("changed substitution or signature for {symbol}"));
            }
            if old != row {
                return Some(format!("changed specialized MIR for {symbol}"));
            }
        }
        for (symbol, obligation) in &live.obligations {
            if self.obligations.get(symbol) != Some(obligation) {
                return Some(format!("changed specialization proof for {symbol}"));
            }
        }
        (self != live).then(|| "unexpected specialization or external boundary".into())
    }
}

// Shared with memory verification. A source-level binding does not
// establish a functional contract or confer specialization proof credit.
pub(super) fn compiled_body(
    symbol: &str,
    raw: &RawRustFunction,
    declaration: &Value,
    row: &Value,
) -> Result<(), &'static str> {
    let formal = &declaration["parameters"];
    let binding = &row["binding"];
    let check = &binding["selection"];
    let sig = &check["signature"];
    let selected = &check["selected"];
    if declaration["owner"]["id"] != raw.def_hash
        || !declaration["owner"]["hir"].is_string()
        || declaration["source"] != serde_json::to_value(&raw.source).map_err(|_| "source")?
        || !declaration["expansion"].as_array().is_some_and(|chain| {
            chain.iter().all(|frame| {
                frame["site"].is_string()
                    && frame["macro"].is_string()
                    && frame["provider_hash"].is_string()
                    && frame["call"].is_object()
            })
        })
    {
        return Err("missing HIR owner, source or expansion");
    }
    let map = binding["map"].as_array().ok_or("missing substitution")?;
    let kinds = formal["kinds"]
        .as_array()
        .ok_or("missing generic signature")?;
    if map.len() != kinds.len()
        || !map.iter().enumerate().all(|(i, arg)| {
            arg["kind"] == kinds[i]
                && arg["index"] == i
                && arg["identity"].is_string()
                && arg["parameter"].is_string()
                && arg["argument"].is_string()
        })
        || check["concrete"] != true
        || check["instantiable"] != true
        || !check["schema"].is_string()
        || check["schema"] != formal["schema"]
        || check["kinds"] != formal["kinds"]
        || check["bounds"] != row["bounds"]
        || !check["substitution"].is_string()
        || check["substitution"] != binding["substitution"]
        || selected["symbol"] != symbol
        || selected["args"] != row["args"]
        || selected["definition"] != raw.def_hash
        || sig["body"] != raw.def_hash
        || sig["equal"] != true
        || !sig["mir"].is_array()
        || sig["declaration"] != sig["mir"]
    {
        return Err("unbound substitution or mismatched specialized signature");
    }
    Ok(())
}

fn valid_binding(
    symbol: &str,
    raw: &RawRustFunction,
    declaration: &Value,
    row: &Value,
) -> Result<(), &'static str> {
    compiled_body(symbol, raw, declaration, row)?;
    if raw.contract_docs.is_empty()
        || declaration["contract"]
            != serde_json::to_value(&raw.contract_docs).map_err(|_| "contract")?
    {
        return Err("missing or conflicting definition and trait contract");
    }
    if !row["references"].as_array().is_some_and(Vec::is_empty) {
        return Err("missing MIR or unresolved function reference");
    }
    Ok(())
}

type Bodies<'a> = BTreeMap<&'a str, &'a Value>;

/// Only direct return forwarding is supported here. The compiler establishes
/// the argument transport. The kernel checks the caller's own contract on
/// each target body, even when all the implementations have the same name.
fn bodies<'a>(
    symbol: &'a str,
    row: &'a Value,
    report: &'a Report,
) -> Result<Bodies<'a>, &'static str> {
    let calls = row["calls"].as_array().ok_or("missing dispatch graph")?;
    if calls.is_empty() {
        return row
            .get("model")
            .map(|m| BTreeMap::from([(symbol, m)]))
            .ok_or("unsupported specialized body");
    }
    let [call] = calls.as_slice() else {
        return Err("non-forwarding calls");
    };
    if !matches!(call["kind"].as_str(), Some("static" | "vtable")) {
        return Err("open dispatch");
    }
    let targets = call["targets"].as_array().ok_or("missing targets")?;
    if !row["forward"].is_array()
        || targets.is_empty()
        || (call["kind"] == "static" && targets.len() != 1)
        || (call["kind"] == "vtable" && !call["slot"].is_u64())
        || !call["associated_types"]
            .as_array()
            .is_some_and(|types| types.iter().all(|t| t["value"].is_string()))
    {
        return Err("unsupported forwarding or incomplete dispatch");
    }
    let mut out = Bodies::new();
    for target in targets {
        let name = target["symbol"]
            .as_str()
            .ok_or("unresolved dispatch symbol")?;
        let Some(callee) = report.compiler.instances.get(name) else {
            return Err("external dispatch target");
        };
        let def = target["definition"]
            .as_str()
            .ok_or("missing dispatch definition")?;
        let Some(decl) = report.compiler.definitions.get(def) else {
            return Err("missing dispatch declaration");
        };
        if !report.obligations.get(name).is_some_and(Obligation::proved)
            || decl["item"] != call["item"]
            || callee["definition"] != def
            || callee["args"] != target["args"]
            || callee["binding"]["substitution"] != target["substitution"]
            || callee["model"]["result_type"] != call["signature"]["result_type"]
            || callee["model"]["parameters"] != call["signature"]["parameters"]
            || !callee["model"].is_object()
            || out.insert(name, &callee["model"]).is_some()
        {
            return Err("unproved or mismatched dispatch target");
        }
    }
    Ok(out)
}

fn prove<E: AnTTExecutor>(
    extraction: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    compiler: &str,
    symbol: &str,
    def: &RustDefinition,
    report: &Report,
) -> Result<Obligation, VerifyError> {
    let row = &report.compiler.instances[symbol];
    let raw = &extraction.extraction.functions[def.function_index];
    let mut obligation = Obligation {
        definition: raw.def_hash.clone(),
        target_id: Some(def.id.clone()),
        diagnostic: None,
        proofs: BTreeMap::new(),
    };
    let models = valid_binding(
        symbol,
        raw,
        &report.compiler.definitions[&raw.def_hash],
        row,
    )
    .and_then(|_| bodies(symbol, row, report));
    let models = match models {
        Ok(value) => value,
        Err(reason) => {
            obligation.diagnostic = Some(reason.to_owned());
            return Ok(obligation);
        }
    };
    for (target, model) in models {
        let identity = canonical_json_sha256(&(compiler, symbol, target))?;
        let forwarded = row["forward"].as_array().map(Vec::as_slice);
        let Some(unit) = specialized_unit(extraction, def, model, forwarded, &identity)? else {
            obligation.diagnostic = Some("unsupported specialized contract or signature".into());
            break;
        };
        let proof = engine.verify_shared_unit(&unit, None)?;
        proof.verify_integrity()?;
        if proof.proof_status.is_discharged() {
            let receipt = proof.antt_receipt.as_ref().ok_or_else(|| {
                VerifyError::IntegrityViolation(format!("missing scalar proof for {symbol}"))
            })?;
            super::check_project(receipt, &generate_shared_scalar_artifacts(&unit)?.project)?;
        }
        obligation.proofs.insert(target.to_owned(), proof);
    }
    Ok(obligation)
}

pub fn verify<E: AnTTExecutor>(
    extraction: &RustExtractionReport,
    engine: &VerificationEngine<E>,
    compiler_sha256: &str,
) -> Result<Report, VerifyError> {
    let raw = &extraction.extraction;
    let missing = || VerifyError::IntegrityViolation("missing compiled specializations".into());
    let compiler = raw.specializations.as_ref().ok_or_else(missing)?;
    let emitted: BTreeMap<_, _> = raw
        .instance_ids
        .as_ref()
        .ok_or_else(missing)?
        .iter()
        .map(|(s, d)| (s.as_str(), d.as_str()))
        .collect();
    let definitions = extraction
        .units
        .iter()
        .map(|def| (raw.functions[def.function_index].def_hash.as_str(), def))
        .collect::<BTreeMap<_, _>>();
    if !definitions
        .keys()
        .copied()
        .eq(compiler.definitions.keys().map(String::as_str))
    {
        return Err(VerifyError::IntegrityViolation(
            "specialization declaration inventory differs".into(),
        ));
    }
    let digest = canonical_json_sha256(&(compiler_sha256, compiler))?;
    let mut result = Report {
        compiler: compiler.clone(),
        obligations: BTreeMap::new(),
    };
    if emitted
        .keys()
        .any(|&symbol| !compiler.instances.contains_key(symbol))
    {
        return Err(VerifyError::IntegrityViolation(
            "missing emitted specialization".into(),
        ));
    }
    // Check all leaf contracts before admitting any dispatch alternatives.
    for forwarding in [false, true] {
        for (symbol, row) in &compiler.instances {
            if row["forward"].is_array() != forwarding {
                continue;
            }
            let hash = row["definition"].as_str().ok_or_else(missing)?;
            if row["emitted"] != emitted.contains_key(symbol.as_str())
                || emitted.get(symbol.as_str()).is_some_and(|&id| id != hash)
            {
                return Err(VerifyError::IntegrityViolation(format!(
                    "wrong emission mapping for {symbol}"
                )));
            }
            let obligation = match definitions.get(hash) {
                Some(def) => prove(extraction, engine, &digest, symbol, def, &result)?,
                None => Obligation {
                    definition: hash.to_owned(),
                    target_id: None,
                    diagnostic: Some(
                        row["unsupported"]
                            .as_str()
                            .unwrap_or("missing function declaration")
                            .to_owned(),
                    ),
                    proofs: BTreeMap::new(),
                },
            };
            result.obligations.insert(symbol.clone(), obligation);
        }
    }
    Ok(result)
}
