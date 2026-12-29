//! Build a closed byte-valued field projection with Rattle. The projection
//! receives the field value, never an address or a modeled object layout.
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

fn project(
    binding: &str,
    config: &BackendConfig,
) -> Result<BTreeMap<&'static str, String>, VerifyError> {
    if !contracts_schema::is_valid_sha256_hex(binding) {
        return Err(fail("invalid projection binding"));
    }
    Ok(BTreeMap::from([
        ("MODULE.bazel",rattle_module_file(Path::new("/opt/rattle/rattle"))?),
        ("MODULE.bazel.lock",include_str!("../rattle/MODULE.bazel.lock").into()),
        ("BUILD.bazel",config.rattle_build_file()?),
        ("src/main.rt",format!(r#"#![targets("x86_64-linux")]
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
"#)),
        ("specs/Lib.antt","from Prim.Native.Nat use ℕ\n\nabbrev pub source : ℕ → ℕ\nsource p0 = p0\n\nabbrev pub entry_status : ℕ\nentry_status = source 1\n".into()),
        ("proofs/Lib.antt","pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n".into())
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

pub(crate) fn nullable(
    binding: String,
    fallback: u8,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, BoundKind::Nullable(fallback), work, cache)
}

pub(crate) fn direct_scalar(
    binding: String,
    bits: u32,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(binding, BoundKind::DirectScalar(bits), work, cache)
}

enum BoundKind {
    ByteGetter,
    Nullable(u8),
    DirectScalar(u32),
}

/// Requires a fresh project and the accepted container. Cache directories
/// may be primed with the ordinary Bazel repository downloads.
pub fn build(
    target: &TargetBlock,
    source_report: &Value,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    build_bound(
        binding(target, source_report)?,
        BoundKind::ByteGetter,
        work,
        cache,
    )
}

fn build_bound(
    binding: String,
    kind: BoundKind,
    work: &Path,
    cache: &Path,
) -> Result<Value, VerifyError> {
    reject_symlink_ancestors(work, None)?;
    reject_symlink_ancestors(cache, None)?;
    let bazel = sha256_file(Path::new(BAZEL))?;
    let compiler = sha256_file(Path::new(COMPILER))?;
    if bazel != "7f775b54bbec487efaf0f49ccda1d2ed02cd34f582edfdd6aeeec76e39ef585c"
        || compiler != "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0"
    {
        return Err(fail("unreviewed Rattle or Bazel executable"));
    }
    let config = BackendConfig::default();
    let mut files = project(&binding, &config)?;
    let scope = match kind {
        BoundKind::Nullable(value) => {
            files.extend(nullable_sources(&binding, value));
            "generated-nullable-projection"
        }
        BoundKind::DirectScalar(bits) => {
            files.extend(direct_scalar_sources(&binding, bits)?);
            "generated-direct-projection"
        }
        BoundKind::ByteGetter => "generated-byte-getter",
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
        "artifacts":retained,"build_log_sha256":sha256_file(&work.join("build.log"))?});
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

pub(super) fn direct_scalar_sources(
    binding: &str,
    bits: u32,
) -> Result<[(&'static str, String); 2], VerifyError> {
    let ty = match bits {
        8 => "u8",
        16 => "u16",
        32 => "u32",
        64 => "u64",
        _ => return Err(fail("unsupported direct scalar width")),
    };
    let main_body = if bits == 8 {
        "    return verified(1u8);".to_string()
    } else {
        format!("    if verified(1{ty}) == 1{ty} {{ 1u8 }} else {{ 0u8 }}")
    };
    Ok([
        (
            "src/main.rt",
            format!(
                r#"#![targets("x86_64-linux")]
// Bound direct scalar projection {binding}
#[total]
pub fn verified(p0: {ty}) -> {ty}
    ensures {{ result ≡ specs.source p0 }}
{{
    return p0;
}}

#[total]
fn main() -> u8
    ensures {{ result ≡ specs.entry_status }}
{{
{main_body}
}}
"#
            ),
        ),
        (
            "specs/Lib.antt",
            "from Prim.Native.Nat use ℕ\n\nabbrev pub source : ℕ → ℕ\nsource p0 = p0\n\nabbrev pub entry_status : ℕ\nentry_status = source 1\n".into(),
        ),
    ])
}

/// Validate the live tool identities and re-read the bound action without
/// invoking Bazel or depending on the old server's mutable output tree.
pub(super) fn replay_tools(project: &Path, evidence: &Value) -> Result<(), VerifyError> {
    let config = BackendConfig::default();
    let query = strict_contained_path(project, "actions.json")?;
    if sha256_file(Path::new(BAZEL))? != evidence["bazel_sha256"]
        || sha256_file(Path::new(COMPILER))? != evidence["compiler_sha256"]
        || json!(config.identity()?) != evidence["config"]
        || sha256_file(&query)? != evidence["actions_sha256"]
        || json!(validate_verdict_action_graph(&query, &config, "", true)?) != evidence["action"]
    {
        return Err(fail("stale production tool or verdict action"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_scalar_sources_accepts_standard_widths_only() {
        let binding = "a".repeat(64);
        for (bits, ty) in [(8, "u8"), (16, "u16"), (32, "u32"), (64, "u64")] {
            let [(_, main), (_, spec)] = direct_scalar_sources(&binding, bits).unwrap();
            assert!(main.contains(&format!("pub fn verified(p0: {ty}) -> {ty}")));
            assert!(main.contains(&binding));
            assert!(spec.contains("source p0 = p0"));
        }
        for bad in [0, 1, 7, 24, 128] {
            assert!(direct_scalar_sources(&binding, bad).is_err());
        }
    }
}
