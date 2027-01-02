//! The pinned driver emits one primary crate, with typed observations even for
//! definitions it cannot lower. Retain those records regardless of translation.

mod compiler_item;
pub use compiler_item::CompilerItem;
use super::lowering;
use crate::{RustFrontendError as Error, SharedVerificationUnit, SourceLocation, SourceSpan};
use base64::{engine::general_purpose::STANDARD, Engine};
use contracts_schema::{canonical_json_sha256, sha256_bytes, ProofStatus};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawDriverExtraction {
    pub schema_version: u32,
    pub kind: String,
    pub driver_version: String,
    pub mir_stage: String,
    pub nonce: String,
    pub crate_name: String,
    pub target_triple: String,
    pub opt_level: String,
    pub panic: String,
    pub cfg: Vec<(String, Option<String>)>,
    pub overflow_checks: bool,
    pub debug_assertions: bool,
    pub features: Vec<String>,
    pub source_files: Vec<String>,
    pub pointer_width: u16,
    pub rustc_args: Vec<String>,
    pub functions: Vec<RawRustFunction>,
    pub events: Value,
    #[serde(default, skip_serializing_if = "Value::is_null")]
    pub mir_inventory: Value,
    /// Exact rustc output paths for the selected crate, independent of claims.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub codegen_outputs: Vec<String>,
    /// LLVM codegen unit, symbol and DefPathHash for every compiler item.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub codegen_instances: Option<Vec<(String, String, String)>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proc_macros: Vec<Value>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub missing_error_sources: Vec<Value>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub compiler_items: Vec<CompilerItem>,
    /// Crate names and rustc hashes loaded while checking dependency imports.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub resolved_providers: Vec<(String, String)>,
    /// Every definition from the compiler inventory, before proof lowering.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub definition_ids: Option<BTreeMap<String, String>>,
    /// Symbol and DefPathHash pairs observed in this rustc session.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub instance_ids: Option<Vec<(String, String)>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub specializations: Option<Specializations>,
}

/// The pinned compiler's declaration and specialized pre-inline MIR inventories.
/// Only the live verifier can turn these observations into obligations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Specializations {
    pub external: BTreeMap<String, Value>,
    pub definitions: BTreeMap<String, Value>,
    pub instances: BTreeMap<String, Value>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Parameter {
    pub id: String,
    pub name: String,
    #[serde(rename = "type")]
    pub ty: Value,
    pub source: SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dependency {
    pub callee_path: String,
    pub crate_name: String,
    pub def_hash: String,
    pub kind: String,
}

/// Non-scalar subgraphs are retained as JSON. Their presence cannot justify
/// discarding an operation or assigning it a simpler, pure scalar semantics.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawRustFunction {
    pub crate_name: String,
    pub def_path: String,
    pub qualified_name: String,
    pub def_hash: String,
    pub source: SourceSpan,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub source_text: Option<String>,
    pub contract_docs: Vec<String>,
    pub parameters: Vec<Parameter>,
    pub projections: Vec<Value>,
    pub mutable_parameters: Vec<String>,
    pub atomic_event: Value,
    pub cursor_split: Value,
    pub cleanups: Vec<Value>,
    pub induction: Value,
    pub unrolled_backedges: u32,
    pub result_type: Value,
    pub result_variants: Value,
    pub synchronization: Value,
    pub constructor: Value,
    pub guarded_take: Value,
    pub reader_paths: Value,
    pub effects: Value,
    pub preservation: Value,
    pub exits: Value,
    pub coroutines: Vec<Value>,
    pub extraction_status: String,
    #[serde(deserialize_with = "Deserialize::deserialize")]
    pub unsupported_reason: Option<String>,
    pub body: Value,
    pub dependencies: Vec<Dependency>,
    pub is_unsafe: bool,
    #[serde(default, skip_serializing_if = "Value::is_null")]
    pub mir_safety: Value,
    pub is_async: bool,
    pub is_generic: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnsafeBoundarySpec {
    pub id: String,
    pub safety: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExcludedDeriveSpec {
    pub trait_name: String,
    pub reason: String,
    pub fix: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgressClauseSpec {
    #[serde(default)]
    pub assumes: Vec<String>,
    pub eventually: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractMetadata {
    pub schema_version: u32,
    pub macro_version: String,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub modifies: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ordering: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exits: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decreases: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub progress: Option<ProgressClauseSpec>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unsafe_boundary: Option<UnsafeBoundarySpec>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub excluded_derives: Vec<ExcludedDeriveSpec>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum Translation {
    Shared { unit: Box<SharedVerificationUnit> },
    Unsupported { reason: String },
}

#[derive(Debug, Clone, Serialize)]
pub struct RustDefinition {
    /// Position in the unchanged compiler listing, including unsupported rows.
    pub function_index: usize,
    pub id: String,
    pub source_sha256: Option<String>,
    pub annotation: Option<ContractMetadata>,
    pub translation: Translation,
}

/// A parsed receipt is evidence of extraction only. Import it through
/// `parse_driver_output` so no input can dictate a computed verdict.
#[derive(Debug, Clone)]
pub struct RustExtractionReport {
    pub schema_version: u32,
    pub kind: String,
    pub profile: String,
    pub proof_status: ProofStatus,
    pub receipt_sha256: String,
    pub extraction: RawDriverExtraction,
    pub units: Vec<RustDefinition>,
}

/// Inventory publishes one aggregate fingerprint alongside the extraction.
/// Verification uses the report directly and does not need this digest.
#[derive(Serialize)]
pub struct RustInventoryArtifact<'a> {
    schema_version: u32,
    kind: &'a str,
    profile: &'a str,
    proof_status: ProofStatus,
    receipt_sha256: &'a str,
    extraction: &'a RawDriverExtraction,
    units: &'a [RustDefinition],
    fingerprint: String,
}

impl RustInventoryArtifact<'_> {
    pub fn fingerprint(&self) -> &str {
        &self.fingerprint
    }
}

impl RustExtractionReport {
    /// Bind this report and its summary row to the same inventory fingerprint.
    pub fn inventory_artifact(&self) -> Result<RustInventoryArtifact<'_>> {
        let fingerprint = canonical_json_sha256(&(
            self.schema_version,
            &self.kind,
            &self.profile,
            self.proof_status,
            &self.receipt_sha256,
            &self.units,
        ))?;
        Ok(RustInventoryArtifact {
            schema_version: self.schema_version,
            kind: &self.kind,
            profile: &self.profile,
            proof_status: self.proof_status,
            receipt_sha256: &self.receipt_sha256,
            extraction: &self.extraction,
            units: &self.units,
            fingerprint,
        })
    }
}

fn valid_hash(hash: &str) -> bool {
    let part = |s: &str| {
        !s.is_empty()
            && s.len() <= 16
            && s.bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    };
    hash.split_once('-')
        .is_some_and(|(a, b)| part(a) && part(b))
}

fn valid_name(s: &str) -> bool {
    !s.trim().is_empty() && !s.chars().any(char::is_control)
}

fn check_envelope(raw: &RawDriverExtraction, nonce: &str, profile: &str) -> Result<()> {
    if nonce.trim().is_empty() || nonce.contains('\0') || raw.nonce != nonce {
        return Err(Error::Driver("missing or stale extraction nonce".into()));
    }
    if raw.schema_version != 1
        || raw.kind != "rust-mir-extraction"
        || raw.driver_version != "0.1.0"
        || raw.mir_stage != "mir_drops_elaborated_and_const_checked"
    {
        return Err(Error::Driver(
            "unknown rustc driver schema, version or MIR stage".into(),
        ));
    }
    if let Some(instances) = &raw.codegen_instances {
        if instances.iter().any(|(unit, symbol, def)| {
            !valid_name(unit) || !valid_name(symbol) || !valid_hash(def)
        }) || !instances.windows(2).all(|p| (&p[0].0, &p[0].1) < (&p[1].0, &p[1].1))
        {
            return Err(Error::Driver("invalid or duplicate LLVM instance identity".into()));
        }
    }
    if let Some(instances) = &raw.instance_ids {
        if instances.iter().any(|(symbol, def)| !valid_name(symbol) || !valid_hash(def))
            || !instances.windows(2).all(|pair| pair[0].0 < pair[1].0)
        {
            return Err(Error::Driver("invalid or duplicate rustc instance identity".into()));
        }
    }
    let args = &raw.rustc_args;
    let mut names = args.iter().enumerate().filter_map(|(i, s)| {
        s.strip_prefix("--crate-name=")
            .or_else(|| (s == "--crate-name").then(|| args.get(i + 1).map_or("", String::as_str)))
    });
    let flags: BTreeSet<_> = raw
        .cfg
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_deref()))
        .collect();
    let features: Vec<_> = raw
        .cfg
        .iter()
        .filter(|(k, _)| k == "feature")
        .filter_map(|(_, v)| v.as_ref())
        .collect();
    let argument_features: BTreeSet<_> = args
        .windows(2)
        .filter(|pair| pair[0] == "--cfg")
        .filter_map(|pair| pair[1].strip_prefix("feature=\"")?.strip_suffix('"'))
        .collect();
    let width = raw.pointer_width.to_string();
    let singleton = |key: &str, value: &str| {
        let mut iter = raw.cfg.iter().filter(|(k, _)| k == key);
        iter.next().and_then(|(_, v)| v.as_deref()) == Some(value) && iter.next().is_none()
    };
    if !super::is_safe_cargo_identifier(profile)
        || !valid_name(&raw.crate_name)
        || !raw
            .crate_name
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_')
        || names.next() != Some(raw.crate_name.as_str())
        || names.next().is_some()
        || !valid_name(&raw.target_triple)
        || !matches!(raw.pointer_width, 16 | 32 | 64)
        || !matches!(
            raw.opt_level.as_str(),
            "No" | "Less" | "More" | "Aggressive" | "Size" | "SizeMin"
        )
        || !matches!(raw.panic.as_str(), "abort" | "unwind")
        || !singleton("panic", &raw.panic)
        || !singleton("target_pointer_width", &width)
        || !raw.cfg.windows(2).all(|pair| pair[0] < pair[1])
        || !(raw.events.is_null() || raw.events.is_object())
        || flags.contains(&("debug_assertions", None)) != raw.debug_assertions
        || flags.contains(&("overflow_checks", None)) != raw.overflow_checks
        || !argument_features
            .into_iter()
            .eq(raw.features.iter().map(String::as_str))
        || !features.into_iter().eq(&raw.features)
        || raw.source_files.is_empty()
        || raw.source_files.iter().any(|s| !valid_name(s))
        || !raw.source_files.windows(2).all(|p| p[0] < p[1])
    {
        return Err(Error::Driver(
            "inconsistent compiler configuration or crate identity".into(),
        ));
    }
    Ok(())
}

// Observation paths are already owned by the JSON tree. Borrow both endpoints
// while enforcing the same wire schema and coordinate checks as owned spans.
#[derive(Deserialize)]
#[serde(rename = "SourceLocation", deny_unknown_fields)]
struct LocationRef<'a> {
    file: &'a str,
    line: u32,
    column: u32,
    offset: u32,
}

impl<'a> From<&'a SourceLocation> for LocationRef<'a> {
    fn from(location: &'a SourceLocation) -> Self {
        Self {
            file: &location.file,
            line: location.line,
            column: location.column,
            offset: location.offset,
        }
    }
}

#[derive(Deserialize)]
#[serde(rename = "SourceSpan", deny_unknown_fields)]
struct SpanRef<'a> {
    #[serde(borrow)]
    begin: LocationRef<'a>,
    #[serde(borrow)]
    end: LocationRef<'a>,
}

pub(super) fn observation_file(value: &Value) -> Result<&str> {
    let span = SpanRef::deserialize(value)?;
    coordinates(&span.begin, &span.end)?;
    Ok(span.begin.file)
}

pub(super) fn span(span: &SourceSpan) -> Result<()> {
    span.validate("rustc source")?;
    coordinates(
        &LocationRef::from(&span.begin),
        &LocationRef::from(&span.end),
    )
}

fn coordinates(b: &LocationRef<'_>, e: &LocationRef<'_>) -> Result<()> {
    if b.file != e.file
        || b.offset > e.offset
        || b.line == 0
        || b.column == 0
        || e.column == 0
        || (b.line, b.column) > (e.line, e.column)
        || ((b.line, b.column) == (e.line, e.column)) != (b.offset == e.offset)
    {
        return Err(Error::Driver("inconsistent rustc source span".into()));
    }
    Ok(())
}

pub(crate) fn metadata(docs: &[String]) -> Result<Option<ContractMetadata>> {
    let doc = match docs {
        [] => return Ok(None),
        [doc] => doc,
        _ => return Err(Error::Driver("duplicate contract metadata".into())),
    };
    let encoded = doc
        .strip_prefix("cpp-contracts:v1:")
        .ok_or_else(|| Error::Driver("unknown contract encoding".into()))?;
    let bytes = STANDARD
        .decode(encoded)
        .map_err(|e| Error::Driver(format!("invalid contract encoding: {e}")))?;
    let data: ContractMetadata = serde_json::from_slice(&bytes)?;
    if data.schema_version != 1
        || !valid_name(&data.macro_version)
        || data.requires.len() > 1
        || data.ensures.len() > 1
        || (data.requires.is_empty() && data.ensures.is_empty() && data.exits.is_none())
        || data
            .exits
            .as_deref()
            .is_some_and(|s| s != "unwind")
        || data
            .requires
            .iter()
            .chain(&data.ensures)
            .chain(&data.modifies)
            .any(|s| s.trim().is_empty())
        || data.modifies.iter().collect::<BTreeSet<_>>().len() != data.modifies.len()
        || data
            .ordering
            .as_deref()
            .is_some_and(|s| !matches!(s, "Relaxed" | "Acquire" | "Release" | "AcqRel" | "SeqCst"))
        || data
            .decreases
            .as_deref()
            .is_some_and(|s| s.trim().is_empty())
        || data
            .progress
            .as_ref()
            .is_some_and(|p| !valid_name(&p.eventually) || p.assumes.iter().any(|a| !valid_name(a)))
        || data
            .unsafe_boundary
            .as_ref()
            .is_some_and(|ub| !valid_name(&ub.id) || !valid_name(&ub.safety))
        || data
            .excluded_derives
            .iter()
            .any(|ex| !valid_name(&ex.trait_name) || !valid_name(&ex.reason) || !valid_name(&ex.fix))
    {
        return Err(Error::Driver("invalid contract metadata".into()));
    }
    Ok(Some(data))
}

// An expansion in imported code can point into an absolute sysroot path.
// These locations are identities only. Never use them to open files.
fn observations(value: &Value, files: &[String]) -> Result<()> {
    match value {
        Value::Array(items) => {
            for item in items {
                observations(item, files)?;
            }
        }
        Value::Object(map) if map.contains_key("begin") || map.contains_key("end") => {
            let file = observation_file(value)?;
            if files
                .binary_search_by(|path| path.as_str().cmp(file))
                .is_err()
            {
                return Err(Error::Driver(
                    "unbound compiler observation location".into(),
                ));
            }
        }
        Value::Object(map) => {
            for item in map.values() {
                observations(item, files)?;
            }
        }
        _ => (),
    }
    Ok(())
}

/// Use the same compiler identity in the coverage graph and the proof report.
/// A display path by itself cannot distinguish two impls of the same trait.
pub fn rust_definition_id(
    crate_name: &str,
    def_hash: &str,
    qualified_name: &str,
) -> Result<String> {
    #[derive(Serialize)]
    struct DefinitionIdentity<'a> {
        crate_name: &'a str,
        def_hash: &'a str,
        def_path: &'a str,
    }
    let def_path = qualified_name
        .strip_prefix(crate_name)
        .and_then(|rest| rest.strip_prefix("::"))
        .filter(|path| valid_name(path) && valid_name(crate_name) && valid_hash(def_hash))
        .ok_or_else(|| Error::Driver(format!("invalid rustc identity for {qualified_name}")))?;
    let identity = DefinitionIdentity {
        crate_name,
        def_hash,
        def_path,
    };
    Ok(format!("rustc:{}", canonical_json_sha256(&identity)?))
}

// Only literal arithmetic and comparisons can be independent of every
// substitution. An overflow check still requires a separate proof.
fn constant_expression(expr: &Value) -> bool {
    let ty = &expr["type"];
    if !matches!(ty["kind"].as_str(), Some("integer" | "bool")) {
        return false;
    }
    if expr["op"] == "literal" {
        return true;
    }
    let left = &expr["left"];
    let right = &expr["right"];
    expr["op"] == "binary"
        && left["type"] == right["type"]
        && match expr["operator"].as_str() {
            Some("==" | "!=" | "<" | "<=" | ">" | ">=") => ty["kind"] == "bool",
            Some("+" | "-" | "*") => ty["kind"] == "integer" && ty == &left["type"],
            _ => false,
        }
        && constant_expression(left)
        && constant_expression(right)
}

fn constant_return(mut stmt: &Value, ty: &Value) -> bool {
    while stmt["op"] == "assert" {
        let check = &stmt["condition"];
        if check["op"] != "fits"
            || check["type"]["kind"] != "bool"
            || check["machine"]["kind"] != "integer"
            || !matches!(check["operator"].as_str(), Some("+" | "-" | "*"))
            || !["left", "right"].iter().all(|&side| {
                check[side]["type"] == check["machine"] && constant_expression(&check[side])
            })
        {
            return false;
        }
        stmt = &stmt["then"];
    }
    stmt["op"] == "return"
        && &stmt["type"] == ty
        && &stmt["value"]["type"] == ty
        && constant_expression(&stmt["value"])
}

fn check_function(f: &RawRustFunction, raw: &RawDriverExtraction) -> Result<()> {
    let bad = || Error::Driver(format!("malformed definition {}", f.qualified_name));
    if f.crate_name != raw.crate_name
        || !valid_name(&f.def_path)
        || !valid_hash(&f.def_hash)
        || f.qualified_name != format!("{}::{}", f.crate_name, f.def_path)
        || raw
            .source_files
            .binary_search(&f.source.begin.file)
            .is_err()
    {
        return Err(bad());
    }
    span(&f.source)?;
    if let Some(text) = &f.source_text {
        let (b, e) = (&f.source.begin, &f.source.end);
        let lines = text.matches('\n').count();
        let column = match text.rsplit_once('\n') {
            Some((_, last)) => 1 + last.chars().count(),
            None => b.column as usize + text.chars().count(),
        };
        if text.len() != (e.offset - b.offset) as usize
            || b.line as usize + lines != e.line as usize
            || column != e.column as usize
        {
            return Err(bad());
        }
    }
    let mut params = BTreeSet::new();
    for (index, p) in f.parameters.iter().enumerate() {
        if !valid_name(&p.id)
            || !params.insert(&p.id)
            || (f.projections.is_empty() && p.id != format!("p{index}"))
        {
            return Err(bad());
        }
        span(&p.source)?;
        if raw
            .source_files
            .binary_search(&p.source.begin.file)
            .is_err()
        {
            return Err(bad());
        }
        lowering::ty(&p.ty, raw.pointer_width)?;
    }
    lowering::ty(&f.result_type, raw.pointer_width)?;
    if f.mutable_parameters.iter().any(|id| !params.contains(id)) {
        return Err(bad());
    }
    let mut deps = BTreeSet::new();
    for d in &f.dependencies {
        if !valid_hash(&d.def_hash)
            || !valid_name(&d.callee_path)
            || !valid_name(&d.crate_name)
            || !matches!(d.kind.as_str(), "internal" | "external")
            || !deps.insert(&d.def_hash)
            || (d.kind == "internal" && d.crate_name != raw.crate_name)
        {
            return Err(bad());
        }
    }
    for item in [
        &f.atomic_event,
        &f.cursor_split,
        &f.induction,
        &f.constructor,
        &f.guarded_take,
        &f.effects,
        &f.preservation,
        &f.exits,
        &f.body,
    ] {
        if !item.is_null() && !item.is_object() {
            return Err(bad());
        }
        observations(item, &raw.source_files)?;
    }
    for item in [&f.synchronization, &f.reader_paths, &f.result_variants] {
        if !item.is_null() && !item.is_array() {
            return Err(bad());
        }
        observations(item, &raw.source_files)?;
    }
    for item in f.projections.iter().chain(&f.cleanups).chain(&f.coroutines) {
        if !item.is_object() {
            return Err(bad());
        }
        observations(item, &raw.source_files)?;
    }
    // Validate the type-independent generic fragments before translation.
    let constant_result = || {
        f.dependencies.is_empty()
            && f.mutable_parameters.is_empty()
            && f.projections.is_empty()
            && f.cleanups.is_empty()
            && f.parameters.iter().all(|p| p.ty["kind"] == "reference")
            && matches!(f.result_type["kind"].as_str(), Some("integer" | "bool"))
            && constant_return(&f.body["statements"][0], &f.result_type)
    };
    let scalar_record = || {
        let [projection] = f.projections.as_slice() else { return false };
        let Some(bindings) = projection["bindings"].as_array() else { return false };
        projection["argument"] == 0
            && projection["record"] == true
            && projection["shared"] == false
            && projection["exclusive"] == false
            && f.dependencies.is_empty()
            && f.mutable_parameters.is_empty()
            && f.cleanups.is_empty()
            && matches!(f.result_type["kind"].as_str(), Some("integer" | "bool"))
            && !bindings.is_empty()
            && bindings.len() == f.parameters.len()
            && bindings.iter().zip(&f.parameters).all(|(b, p)| {
                b["parameter"] == p.id && b["name"] == p.name && b["type"] == p.ty
                    && matches!(p.ty["kind"].as_str(), Some("integer" | "bool"))
            })
    };
    match f.extraction_status.as_str() {
        "unsupported"
            if f.body.is_null()
                && f.unsupported_reason
                    .as_deref()
                    .is_some_and(|s| !s.trim().is_empty()) => {}
        "extracted"
            if f.body["op"] == "scope"
                && f.unsupported_reason.is_none()
                && !f.is_async
                && (!f.is_generic || constant_result() || scalar_record())
                && !f.is_unsafe
                && f.body["id"] == "m0"
                && f.body["type"] == f.result_type
                && SourceSpan::deserialize(&f.body["source"])? == f.source
                && f.body["statements"]
                    .as_array()
                    .is_some_and(|s| s.len() == 1) => {}
        _ => return Err(bad()),
    }
    let mut frames = BTreeSet::new();
    for frame in &f.coroutines {
        if !frame["def_hash"]
            .as_str()
            .is_some_and(|s| valid_hash(s) && frames.insert(s))
            || !frame["closures"].is_array()
            || !frame["blocks"].is_array()
            || !frame["poll_blocks"].is_array()
            || !frame["await_locals"].is_array()
            || !frame["def_path"].as_str().is_some_and(valid_name)
        {
            return Err(bad());
        }
        span(&SourceSpan::deserialize(&frame["source"])?)?;
    }
    Ok(())
}

/// A nested safety summary belongs to exactly one compiler definition.
/// Never recover a missing edge by matching display paths.
fn check_nested_bodies<'a>(f: &'a RawRustFunction, seen: &mut BTreeSet<&'a str>) -> Result<()> {
    let bad = || {
        Error::Driver(format!(
            "invalid nested MIR identity in {}",
            f.qualified_name
        ))
    };
    let mut pending = vec![(f.def_hash.as_str(), &f.mir_safety)];
    while let Some((owner, summary)) = pending.pop() {
        for key in ["closures", "coroutine_bodies"] {
            let Some(children) = summary.get(key) else {
                continue;
            };
            for child in children.as_array().ok_or_else(bad)? {
                let hash = child["def_hash"].as_str().ok_or_else(bad)?;
                if !valid_hash(hash)
                    || hash.split_once('-').map(|p| p.0) != owner.split_once('-').map(|p| p.0)
                    || child["parent_hash"].as_str() != Some(owner)
                    || !child["def_path"].as_str().is_some_and(valid_name)
                    || !seen.insert(hash)
                {
                    return Err(bad());
                }
                span(&SourceSpan::deserialize(&child["source"])?)?;
                if child["missing"] == true && child.get("mir_safety").is_none() {
                    continue;
                }
                if child.get("missing").is_some()
                    || !child["mir_safety"].is_object()
                    || !matches!(
                        child["stage"].as_str(),
                        Some("mir_drops_elaborated_and_const_checked" | "optimized_mir")
                    )
                {
                    return Err(bad());
                }
                pending.push((hash, &child["mir_safety"]));
            }
        }
    }
    Ok(())
}

/// Parse one ordinary (non-coverage) pinned compiler receipt. A definition
/// remains in the inventory even if no shared IR can represent its behavior.
pub fn parse_driver_output(
    raw_json: &str,
    expected_nonce: &str,
    profile: &str,
) -> Result<RustExtractionReport> {
    let mut de = serde_json::Deserializer::from_str(raw_json);
    de.disable_recursion_limit();
    let extraction = <RawDriverExtraction as serde::Deserialize>::deserialize(&mut de)?;
    de.end()?;
    check_envelope(&extraction, expected_nonce, profile)?;
    let receipt_sha256 = sha256_bytes(raw_json.as_bytes());
    let mut seen_hashes = BTreeSet::new();
    for item in &extraction.compiler_items {
        rust_definition_id(&extraction.crate_name, &item.def_hash, &item.qualified_name)?;
        span(&item.source)?;
        let first = extraction
            .functions
            .first()
            .map_or(&extraction.compiler_items[0].def_hash, |f| &f.def_hash);
        if first.split('-').next() != item.def_hash.split('-').next()
            || !seen_hashes.insert(item.def_hash.as_str())
        {
            return Err(Error::Driver(format!(
                "invalid or duplicate compiler item {}",
                item.def_hash
            )));
        }
    }
    let mut staged: Vec<(usize, String, Option<String>, Option<ContractMetadata>)> =
        Vec::with_capacity(extraction.functions.len());
    for (function_index, f) in extraction.functions.iter().enumerate() {
        check_function(f, &extraction)?;
        if f.def_hash.split('-').next() != extraction.functions[0].def_hash.split('-').next() {
            return Err(Error::Driver(format!(
                "wrong rustc crate hash for {}",
                f.qualified_name
            )));
        }
        // Key uniqueness on rustc's canonical `DefPathHash`: two trait impls over
        // distinct major versions of the same Cargo dependency (e.g. `num-bigint` 0.3
        // and 0.4) legitimately share a pretty-printed `def_path` while carrying
        // distinct `def_hash` identities.
        check_nested_bodies(f, &mut seen_hashes)?;
        if !seen_hashes.insert(f.def_hash.as_str()) {
            return Err(Error::Driver(format!(
                "duplicate rustc definition {}",
                f.qualified_name
            )));
        }
        let id = rust_definition_id(&f.crate_name, &f.def_hash, &f.qualified_name)?;
        let annotation = metadata(&f.contract_docs)?;
        let source_sha256 = f
            .source_text
            .as_ref()
            .map(|text| sha256_bytes(text.as_bytes()));
        staged.push((function_index, id, source_sha256, annotation));
    }

    // Topological fixed-point lowering (bounded to 8 passes): pure leaf functions
    // lower first, then pure callers with internal-only dependencies inline those
    // exact compiler-extracted callee bodies (zero axioms, cycle-free by construction).
    // Slots own the final translations. Callers borrow published units while
    // later passes fill only the slots still waiting for dependencies.
    let translations = vec![OnceCell::new(); staged.len()];
    let mut pure_callees = BTreeMap::new();
    const MAX_PASSES: usize = 8;
    for pass in 1..=MAX_PASSES {
        let mut waiting = false;
        let mut newly_lowered = Vec::new();
        for (idx, (function_index, id, source_sha256, annotation)) in staged.iter().enumerate() {
            let slot = &translations[idx];
            if slot.get().is_some() {
                continue;
            }
            let f = &extraction.functions[*function_index];
            let Some(tr) = lowering::translate(
                f,
                id,
                source_sha256.as_deref(),
                annotation.as_ref(),
                profile,
                &receipt_sha256,
                extraction.pointer_width,
                &pure_callees,
            )?
            else {
                waiting = true;
                continue;
            };
            if let Translation::Shared { unit } = slot.get_or_init(|| tr) {
                newly_lowered.push((f.def_hash.as_str(), unit.as_ref()));
            }
        }
        if !waiting || newly_lowered.is_empty() || pass == MAX_PASSES {
            break;
        }
        pure_callees.extend(newly_lowered);
    }

    let mut units = Vec::with_capacity(staged.len());
    for ((function_index, id, source_sha256, annotation), translation) in
        staged.into_iter().zip(translations)
    {
        units.push(RustDefinition {
            function_index,
            id,
            source_sha256,
            annotation,
            translation: translation
                .into_inner()
                .unwrap_or_else(lowering::needs_separate_verification),
        });
    }
    Ok(RustExtractionReport {
        schema_version: 1,
        kind: "rust-driver-extraction".into(),
        profile: profile.into(),
        proof_status: ProofStatus::Unproved,
        receipt_sha256,
        extraction,
        units,
    })
}
