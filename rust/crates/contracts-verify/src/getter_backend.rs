//! Build closed Rattle projections. Reference getters receive an integer
//! address and compute the checked displacement without accessing memory.
use crate::VerifyError;
use contracts_antt::{rattle_module_file, validate_verdict_action_graph, BackendConfig};
use contracts_schema::{
    atomic_write_bytes, canonical_json_sha256, read_regular_bytes, reject_symlink_ancestors,
    sha256_bytes, sha256_file, strict_contained_path,
};
use contracts_sidecar::TargetBlock;
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs, path::Path, process::Command};

fn fail(reason: impl Into<String>) -> VerifyError {
    VerifyError::IntegrityViolation(reason.into())
}

const IDENTITY:&str="from Prim.Native.Nat use ℕ\n\nabbrev pub source : ℕ → ℕ\nsource p0 = p0\n\nabbrev pub entry_status : ℕ\nentry_status = source 1\n";

fn project(
    binding: &str,
    config: &BackendConfig,
) -> Result<BTreeMap<&'static str, String>, VerifyError> {
    if !contracts_schema::is_valid_sha256_hex(binding) {
        return Err(fail("invalid projection binding"));
    }
    Ok(BTreeMap::from([
        (
            "MODULE.bazel",
            rattle_module_file(Path::new("/opt/rattle/rattle"))?,
        ),
        (
            "MODULE.bazel.lock",
            include_str!("../rattle/MODULE.bazel.lock").into(),
        ),
        ("BUILD.bazel", config.rattle_build_file()?),
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound source equation {binding}
#[total]
pub fn verified(p0: u8) -> u8
    ensures {{ result ≡ specs.source p0 }}
{{
    return p0;
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    return verified(1u8);
}}
"#
            ),
        ),
        ("specs/Lib.antt", IDENTITY.into()),
        (
            "proofs/Lib.antt",
            "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n".into(),
        ),
    ]))
}

const BAZEL: &str = "/usr/local/bin/bazel";
const COMPILER: &str = "/opt/rattle/rattle/build/rattle";

/// Reconstruct the exact source kernel input before generating the model.
pub fn binding(target: &TargetBlock, source_report: &Value) -> Result<String, VerifyError> {
    let receipt: contracts_antt::AnTTReceipt =
        serde_json::from_value(source_report["antt_receipt"].clone())?;
    receipt.verify_integrity()?;
    let evidence = &source_report["evidence"];
    let targets = evidence["targets"]
        .as_array()
        .ok_or_else(|| fail("missing source equations"))?;
    let mut code = String::new();
    for (index, item) in targets.iter().enumerate() {
        let eq: crate::members::Equation = serde_json::from_value(item["equation"].clone())?;
        if item["theorem"] != format!("member_equations.member_{index}") {
            return Err(fail("wrong member theorem index"));
        }
        code.push_str(&eq.theorem(index));
    }
    let program = crate::members::source_text(evidence, &code)?;
    if receipt.input_digests.get("src/Lib.antt") != Some(&sha256_bytes(program.as_bytes()))
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.dual_kernel.axioms_none_count != targets.len()
        || !receipt.dual_kernel.terminal_passed
    {
        return Err(fail("source equations differ from kernel inputs"));
    }
    // This accepts only the single-cell projection. An adapter must provide
    // its live compiler and dual-kernel result, never an imported report.
    let selected = source_report["evidence"]["targets"]
        .as_array()
        .ok_or_else(|| fail("missing live equations"))?
        .iter()
        .filter(|t| t["target_id"] == target.bind.id)
        .collect::<Vec<_>>();
    let [equation] = selected.as_slice() else {
        return Err(fail("expected exactly one live projection"));
    };
    let field = equation["member"]["Getter"]["Field"]
        .as_str()
        .ok_or_else(|| fail("expected direct getter"))?;
    let clause = format!("result == self.{field}");
    if !target
        .bind
        .canonical_signature
        .starts_with("unsigned char ()")
        || !crate::members::pure_projection(target, field)
        || equation["pure_projection"] != true
        || equation["contract_sha256"] != target.block_sha256
        || equation["equation"]["clause"] != clause
        || equation["equation"]["code"] != "finish 1 (cell (literal 4)) (literal 0)"
        || equation["equation"]["fields"] != json!([field])
        || source_report["antt_receipt"]["verdict"] != "passed"
        || !source_report["antt_receipt"]["dual_kernel"]["shown_theorems"]
            .as_array()
            .is_some_and(|names| names.contains(&equation["theorem"]))
    {
        return Err(fail("missing source proof for byte getter"));
    }
    Ok(canonical_json_sha256(&(
        target.bind.id.as_str(),
        source_report,
    ))?)
}

/// Requires a fresh project and the accepted container. Cache directories
/// may be primed with the ordinary Bazel repository downloads.
pub fn build(
    target: &TargetBlock,
    source_report: &Value,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding(target, source_report)?, Model::Byte, work, cache)
}

pub(crate) fn nullable(
    binding: String,
    fallback: u8,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Nullable(fallback), work, cache)
}

pub(crate) fn scalar(binding: String, work: &Path, cache: &Path) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Scalar, work, cache)
}

pub(crate) fn constant(
    binding: String,
    value: u8,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Constant(value), work, cache)
}

pub(super) fn constant_sources(binding: &str, value: u8) -> [(&'static str, String); 2] {
    [
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound constant implementation {binding}
#[total]
pub fn verified() -> u8
    ensures {{ result ≡ specs.source }}
{{
    return {value}u8;
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    return verified();
}}
"#
            ),
        ),
        (
            "specs/Lib.antt",
            format!(
                "from Prim.Native.Nat use ℕ

abbrev pub source : ℕ
source = {value}

abbrev pub entry_status : ℕ
entry_status = source
"
            ),
        ),
    ]
}

pub(crate) fn pair(
    binding: String,
    table: [bool; 4],
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Pair(table), work, cache)
}

pub(super) fn pair_sources(binding: &str, table: [bool; 4]) -> [(&'static str, String); 2] {
    let [a, b, c, d] = table.map(u8::from);
    [
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound Boolean pair {binding}
#[total]
pub fn verified(p0: u8, p1: u8) -> u8
    ensures {{ result ≡ specs.source p0 p1 }}
{{
    if p0 == 0u8 {{
        if p1 == 0u8 {{ {a}u8 }} else {{ {b}u8 }}
    }} else {{
        if p1 == 0u8 {{ {c}u8 }} else {{ {d}u8 }}
    }}
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    return verified(1u8, 1u8);
}}
"#
            ),
        ),
        (
            "specs/Lib.antt",
            format!(
                "from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use cond

abbrev pub source : ℕ → ℕ → ℕ
source p0 p1 = cond (eqb p0 0) (cond (eqb p1 0) {a} {b}) (cond (eqb p1 0) {c} {d})

abbrev pub entry_status : ℕ
entry_status = source 1 1
"
            ),
        ),
    ]
}

pub(crate) fn reflection(
    binding: String,
    top: u8,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Reflection(top), work, cache)
}

pub(crate) fn count(
    binding: String,
    top: Option<u8>,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Count(top), work, cache)
}

pub(super) fn index_sources(binding: &str, top: Option<u8>) -> [(&'static str, String); 2] {
    let (expression, spec) = match top {
        Some(n) => (
            format!("{n}u64.wrapping_sub(p0)"),
            format!("({n} + 18446744073709551616 - p0) % 18446744073709551616"),
        ),
        None => ("p0".into(), "p0".into()),
    };
    [
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound index transformation {binding}
#[total]
pub fn verified(p0: u64) -> u64
    ensures {{ result ≡ specs.source p0 }}
{{
    return {expression};
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    return (verified(1u64) % 256u64) as u8;
}}
"#
            ),
        ),
        (
            "specs/Lib.antt",
            format!(
                "from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌%◌

abbrev pub source : ℕ → ℕ
source p0 = {spec}

abbrev pub entry_status : ℕ
entry_status = (source 1) % 256
"
            ),
        ),
    ]
}

pub(crate) fn reference(
    binding: String,
    offset: u32,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Reference(offset), work, cache)
}

pub(super) fn reference_sources(binding: &str, offset: u32) -> [(&'static str, String); 2] {
    [
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound subobject address {binding}
#[total]
pub fn verified(p0: u64) -> u64
    ensures {{ result ≡ specs.source p0 }}
{{
    return p0.wrapping_add({offset}u64);
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    return (verified(1u64) % 256u64) as u8;
}}
"#
            ),
        ),
        (
            "specs/Lib.antt",
            format!(
                "from Prim.Native.Nat use ℕ, ◌+◌, ◌%◌

abbrev pub source : ℕ → ℕ
source p0 = (p0 + {offset}) % 18446744073709551616

abbrev pub entry_status : ℕ
entry_status = (source 1) % 256
"
            ),
        ),
    ]
}

pub(crate) fn pointer(
    binding: String,
    address: u32,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, Model::Pointer(address), work, cache)
}

pub(super) fn pointer_sources(binding: &str, address: u32) -> [(&'static str, String); 2] {
    let present = u8::from(address != 0);
    [
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound pointer return {binding}
#[total]
pub fn verified() -> u64
    ensures {{ result ≡ specs.source }}
{{
    return {address}u64;
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    if verified() == 0u64 {{
        return 0u8;
    }}
    return 1u8;
}}
"#
            ),
        ),
        (
            "specs/Lib.antt",
            format!(
                "from Prim.Native.Nat use ℕ

abbrev pub source : ℕ
source = {address}

abbrev pub entry_status : ℕ
entry_status = {present}
"
            ),
        ),
    ]
}

enum Model {
    Count(Option<u8>),
    Reflection(u8),
    Pointer(u32),
    Reference(u32),
    Pair([bool; 4]),
    Constant(u8),
    Byte,
    Nullable(u8),
    Scalar,
}

pub(super) fn scalar_sources(binding: &str) -> [(&'static str, String); 2] {
    [
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound scalar projections {binding}
#[total]
pub fn verified(p0: u64) -> u64
    ensures {{ result ≡ specs.source p0 }}
{{
    return p0;
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    return verified(1u64) as u8;
}}
"#
            ),
        ),
        ("specs/Lib.antt", IDENTITY.into()),
    ]
}

fn build_bound(
    binding: String,
    model: Model,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    reject_symlink_ancestors(work, None)?;
    reject_symlink_ancestors(cache, None)?;
    let ToolDigests { bazel, compiler } = ToolDigests::read()?;
    if bazel != "7f775b54bbec487efaf0f49ccda1d2ed02cd34f582edfdd6aeeec76e39ef585c"
        || compiler != "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0"
    {
        return Err(fail("unreviewed Rattle or Bazel executable"));
    }
    let config = BackendConfig::default();
    let mut files = project(&binding, &config)?;
    let scope = match model {
        Model::Nullable(value) => {
            files.extend(nullable_sources(&binding, value));
            "generated-nullable-projection"
        }
        Model::Pointer(address) => {
            files.extend(pointer_sources(&binding, address));
            "generated-pointer-projection"
        }
        Model::Reflection(top) => {
            files.extend(index_sources(&binding, Some(top)));
            "generated-byte-index"
        }
        Model::Count(top) => {
            files.extend(index_sources(&binding, top));
            "generated-zero-count"
        }
        Model::Reference(offset) => {
            files.extend(reference_sources(&binding, offset));
            "generated-reference-projection"
        }
        Model::Scalar => {
            files.extend(scalar_sources(&binding));
            "generated-scalar-projection"
        }
        Model::Pair(table) => {
            files.extend(pair_sources(&binding, table));
            "generated-boolean-pair"
        }
        Model::Constant(value) => {
            files.extend(constant_sources(&binding, value));
            "generated-constant-projection"
        }
        Model::Byte => "generated-byte-getter",
    };
    fs::create_dir_all(cache)?;
    fs::create_dir(work)?;
    let cache = cache.canonicalize()?;
    let work = work.canonicalize()?;
    for (path, source) in &files {
        atomic_write_bytes(&work.join(path), source.as_bytes())?;
    }
    let args = [
        "--define=checked=off",
        "--lockfile_mode=error",
        "--jobs=1",
        "--local_resources=memory=3500",
    ];
    let invoke = |step: &str, extra: &[&str]| -> Result<Vec<u8>, VerifyError> {
        let output = Command::new(BAZEL)
            .current_dir(&work)
            .args(["--batch", "--ignore_all_rc_files"])
            .arg(format!("--output_user_root={}", cache.display()))
            .args(["--host_jvm_args=-Xmx1g", step])
            .args(args)
            .args(extra)
            .arg("//:checked")
            .output()?;
        atomic_write_bytes(&work.join(format!("{step}.log")), &output.stderr)?;
        if !output.status.success() {
            return Err(fail(format!(
                "Rattle {step} failed. See {}/{step}.log",
                work.display()
            )));
        }
        Ok(output.stdout)
    };
    invoke("build", &[])?;
    let graph = invoke("aquery", &["--output=jsonproto"])?;
    let query = work.join("actions.json");
    atomic_write_bytes(&query, &graph)?;
    let action = validate_verdict_action_graph(&query, &config, "", true)?;
    let bin = work.join("bazel-bin").canonicalize()?;
    if action.arguments.first().map(String::as_str)
        != Some("bazel-out/k8-fastbuild/bin/external/rattle+/rattle")
        || !bin.starts_with(&cache)
        || !bin.ends_with("bazel-out/k8-fastbuild/bin")
        || action.output != "bazel-out/k8-fastbuild/bin/checked.verdict"
        || sha256_file(&strict_contained_path(&bin, "external/rattle+/rattle")?)? != compiler
    {
        return Err(fail("Rattle action and materialized compiler disagree"));
    }
    let mut inputs = BTreeMap::new();
    for (path, source) in files {
        let sha = sha256_file(&strict_contained_path(&work, path)?)?;
        if sha != sha256_bytes(source.as_bytes()) {
            return Err(fail("generated source changed during build"));
        }
        inputs.insert(path, sha);
    }
    let out = work.join("checked-artifacts");
    fs::create_dir(&out)?;
    let mut retained = BTreeMap::new();
    for path in ["checked", "checked.verdict", "checked.theorem"] {
        let bytes = read_regular_bytes(&strict_contained_path(&bin, path)?)?;
        if bytes.is_empty() {
            return Err(fail("missing Rattle artifact"));
        }
        retained.insert(path, sha256_bytes(&bytes));
        atomic_write_bytes(&out.join(path), &bytes)?;
    }
    if retained["checked"] != retained["checked.verdict"] {
        return Err(fail("binary differs from verdict"));
    }
    let evidence = json!({"projection_binding":binding,"config":config.identity()?,"inputs":inputs,
        "compiler_sha256":compiler,"bazel_sha256":bazel,"action":action,"actions_sha256":sha256_bytes(&graph),
        "actions_bytes":graph.len(),"artifacts":retained,"build_log_sha256":sha256_file(&work.join("build.log"))?});
    Ok(
        json!({"scope":scope,"evidence_sha256":canonical_json_sha256(&evidence)?,
        "evidence":evidence,"whole_project_complete":false,"executable_outcome":"unproved"}),
    )
}

pub(super) fn nullable_sources(binding: &str, value: u8) -> [(&'static str, String); 2] {
    [
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound nullable projection {binding}
#[total]
pub fn verified(p0: u8, p1: u8) -> u8
    ensures {{ result ≡ specs.source p0 p1 }}
{{
    if p0 == 0u8 {{ {value}u8 }} else {{ p1 }}
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
    return verified(1u8, 1u8);
}}
"#
            ),
        ),
        (
            "specs/Lib.antt",
            format!(
                "from Prim.Native.Nat use ℕ
from native.Bool use eqb
from std.Bool use cond

abbrev pub source : ℕ → ℕ → ℕ
source p0 p1 = cond (eqb p0 0) {value} p1

abbrev pub entry_status : ℕ
entry_status = source 1 1
"
            ),
        ),
    ]
}

#[derive(PartialEq, Eq)]
pub(super) struct ToolDigests {
    bazel: String,
    compiler: String,
}

impl ToolDigests {
    pub(super) fn read() -> Result<Self, VerifyError> {
        Ok(Self {
            bazel: sha256_file(Path::new(BAZEL))?,
            compiler: sha256_file(Path::new(COMPILER))?,
        })
    }
}

pub(super) struct ValidatedAction {
    digest: String,
    summary: Value,
}

/// Validate the live tool identities and re-read the bound action without
/// invoking Bazel or depending on the old server's mutable output tree.
pub(super) fn replay_tools(
    project: &Path,
    evidence: &Value,
    tools: &ToolDigests,
    last: &mut Option<ValidatedAction>,
) -> Result<(), VerifyError> {
    let config = BackendConfig::default();
    let query = strict_contained_path(project, "actions.json")?;
    if tools.bazel != evidence["bazel_sha256"]
        || tools.compiler != evidence["compiler_sha256"]
        || json!(config.identity()?) != evidence["config"]
    {
        return Err(fail("stale production tool or verdict action"));
    }

    // Only share a validation under this fixed policy, keyed by the freshly
    // measured graph. Each report must still match its own action and digest.
    // Bound the read by the captured size. One extra byte detects growth
    // without allocating for a potentially much larger replacement.
    use std::io::Read;
    let size = evidence["actions_bytes"]
        .as_u64()
        .ok_or_else(|| fail("missing verdict action graph size"))?;
    let mut graph = Vec::new();
    contracts_schema::open_regular_no_symlink(&query)?
        .take(size.saturating_add(1))
        .read_to_end(&mut graph)
        .map_err(|source| contracts_schema::SchemaError::Io {
            path: query.clone(),
            source,
        })?;
    if graph.len() as u64 != size {
        return Err(fail("changed verdict action graph size"));
    }
    let digest = sha256_bytes(&graph);
    if digest != evidence["actions_sha256"] {
        return Err(fail("stale production tool or verdict action"));
    }
    if let Some(action) = last.as_ref().filter(|action| action.digest == digest) {
        if action.summary != evidence["action"] {
            return Err(fail("stale production tool or verdict action"));
        }
        return Ok(());
    }

    let text = std::str::from_utf8(&graph).map_err(|err| contracts_schema::SchemaError::Io {
        path: query,
        source: std::io::Error::new(std::io::ErrorKind::InvalidData, err),
    })?;
    let summary = json!(contracts_antt::backend::validate_verdict_action_graph_text(
        text, &config, "", true
    )?);
    if summary != evidence["action"] {
        return Err(fail("stale production tool or verdict action"));
    }
    *last = Some(ValidatedAction { digest, summary });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_requires_live_graph_and_matching_summary_for_each_proof() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("actions.json");
        let config = BackendConfig::default();
        let tools = ToolDigests {
            bazel: "bazel".into(),
            compiler: "compiler".into(),
        };
        let mut graph = json!({
            "targets":[{"id":1,"label":"//:checked"}],
            "actions":[{"targetId":1,"mnemonic":"RattleVerdict","executionInfo":[{"key":"no-cache"}],
                "arguments":["rattle","verdict","--no-fallback","--output","bazel-out/dev/bin/checked.verdict"]}]
        });
        fs::write(&path, graph.to_string()).unwrap();
        let mut evidence = json!({
            "bazel_sha256":tools.bazel,"compiler_sha256":tools.compiler,
            "config":config.identity().unwrap(),"actions_sha256":sha256_file(&path).unwrap(),
            "actions_bytes":fs::metadata(&path).unwrap().len(),
            "action":validate_verdict_action_graph(&path, &config, "", true).unwrap()
        });
        let mut last = None;
        let mut replay = |data: &Value| replay_tools(dir.path(), data, &tools, &mut last);
        replay(&evidence).unwrap();
        replay(&evidence).unwrap();
        for field in [
            "action",
            "config",
            "compiler_sha256",
            "bazel_sha256",
            "actions_sha256",
            "actions_bytes",
        ] {
            let mut changed = evidence.clone();
            changed[field] = Value::Null;
            assert!(replay(&changed).is_err());
        }
        // Retain the original valid prefix. Reading only the expected bytes
        // would overlook the appended data and accept a cached action.
        fs::OpenOptions::new()
            .write(true)
            .open(&path)
            .unwrap()
            .set_len(8 * 1024 * 1024)
            .unwrap();
        assert!(replay(&evidence)
            .unwrap_err()
            .to_string()
            .contains("changed verdict action graph size"));
        graph["actions"][0]["executionInfo"] = json!([]);
        fs::write(&path, graph.to_string()).unwrap();
        assert!(replay(&evidence).is_err());
        evidence["actions_bytes"] = json!(fs::metadata(&path).unwrap().len());
        evidence["actions_sha256"] = json!(sha256_file(&path).unwrap());
        assert!(replay(&evidence)
            .unwrap_err()
            .to_string()
            .contains("no-cache"));
        fs::write(&path, [0xff]).unwrap();
        evidence["actions_bytes"] = json!(fs::metadata(&path).unwrap().len());
        evidence["actions_sha256"] = json!(sha256_file(&path).unwrap());
        assert!(replay(&evidence).is_err());
        fs::remove_file(&path).unwrap();
        assert!(replay(&evidence).is_err());
    }
}
