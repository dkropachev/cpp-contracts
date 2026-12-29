//! Check the concrete callback routing selected by the gate wrapper and
//! both future::finally specializations. The scheduler and the effects of
//! invoked user code remain premises.
use super::{fail, owner, Result};
use contracts_exec::llvm_ir::{compiler_command, CompilerIdentity};
use contracts_schema::{read_regular_to_string, sha256_file, strict_contained_path};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

pub(super) const HEADER: &str = "include/seastar/core/future.hh";
pub(super) const SIDECAR: &str = "include/seastar/core/future.hh.contracts.hpp";

pub(super) fn verify(
    root: &Path,
    profile: &str,
    compiler: &CompilerIdentity,
    flags: &[String],
    gate: &contracts_sidecar::SidecarFile,
    programs: &mut BTreeMap<String, String>,
) -> Result<Value> {
    let path = strict_contained_path(root, HEADER)?;
    let sidecar = strict_contained_path(root, SIDECAR)?;
    let header_sha = sha256_file(&path)?;
    let sidecar_sha = sha256_file(&sidecar)?;
    if header_sha != "80642f8952f65b270e61c3c770fa6f04c9cf4e11e648b5acc847232098b0f30c"
        || sidecar_sha != "67d89a227524ebb775977c0c2e9d817151ceaeb65e7dbe8367823d7a67182b08"
    {
        return Err(fail("unreviewed future finally source or contracts"));
    }
    let future = contracts_sidecar::parse_sidecar_str(
        SIDECAR,
        &read_regular_to_string(&sidecar)?,
        Some(HEADER),
    )?;
    let tmp = tempfile::tempdir().map_err(|e| fail(e.to_string()))?;
    let probe = tmp.path().join("probe.cc");
    std::fs::write(&probe, super::GATE_PROBE).map_err(|e| fail(e.to_string()))?;
    let output = compiler_command(compiler)
        .args(flags)
        .arg("-I")
        .arg(root.join("include"))
        .args([
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=finally",
            "-fsyntax-only",
        ])
        .arg(&probe)
        .output()
        .map_err(|e| fail(e.to_string()))?;
    if !output.status.success() {
        return Err(fail(String::from_utf8_lossy(&output.stderr)));
    }
    let mut shapes: BTreeMap<usize, String> =
        serde_json::from_str(include_str!("finalizer-shapes.json"))?;
    for node in serde_json::Deserializer::from_slice(&output.stdout).into_iter::<Value>() {
        let node = node?;
        if node["loc"]["file"].as_str().map(Path::new) != Some(&path) {
            continue;
        }
        let Some(line) = node["loc"]["line"].as_u64() else {
            continue;
        };
        if !matches!(line, 1908 | 1923 | 1943) {
            continue;
        }
        if shapes.remove(&(line as usize)) != Some(owner::shape(&node)?) {
            return Err(fail(format!("unexpected finalizer AST at {line}")));
        }
    }
    if !shapes.is_empty()
        || sha256_file(&path)? != header_sha
        || sha256_file(&sidecar)? != sidecar_sha
    {
        return Err(fail("missing or stale finalizer definition"));
    }

    // Cells 4 and 5 represent the opaque original result and a callback
    // failure. Cell 3 selects forwarding (0) or rethrow_with_nested (1).
    let forward = "finish 1 (cell (literal 4)) (literal 0)";
    let nest = "finish 1 (cell (literal 4)) (literal 1)";
    programs.insert("sync_finally".into(),format!("recover (branch (cell (literal 5)) (finish 2 (literal 0) (literal 1)) ({forward})) ({nest})"));
    programs.insert(
        "async_finally".into(),
        format!("branch (negate (cell (literal 5))) ({forward}) ({nest})"),
    );
    let model = serde_json::from_str(include_str!(
        "../../../../../examples/protocol/finally.json"
    ))?;
    let report = contracts_verify::protocol::check_protocol(&model)?;
    if !report.passed {
        return Err(fail("finalizer lifetime or progress failed"));
    }
    let mut targets = Vec::new();
    for (line, thms) in [
        (
            1908,
            &[
                "sync_forward",
                "sync_nested",
                "async_forward",
                "async_nested",
            ][..],
        ),
        (1931, &["async_forward", "async_nested"]),
        (1932, &["async_forward", "async_nested"]),
        (1949, &["sync_forward", "sync_nested"]),
        (357, &["transfer_243", "transfer_248", "sync_forward"]),
        (
            374,
            &[
                "transfer_293",
                "transfer_243",
                "transfer_248",
                "sync_forward",
            ],
        ),
        (
            392,
            &[
                "transfer_293",
                "transfer_243",
                "transfer_248",
                "sync_forward",
            ],
        ),
    ] {
        let block = owner::block_at(if line >= 1908 { &future } else { gate }, profile, line)?;
        targets.push(
            json!({"target_id":block.bind.id,"name":block.qualified_name,"owner":block.bind.owner,
              "contract_sha256":block.block_sha256,"theorems":thms}),
        );
    }
    Ok(
        json!({"header":HEADER,"header_sha256":header_sha,"sidecar_sha256":sidecar_sha,
        "model":model,"report":report,"targets":targets,
        "premises":[
            "Clang template selection, forwarding and invocation preserve the checked paths.",
            "then_wrapped retains the continuation until settlement and invokes it once on a ready input.",
            "futurize_invoke converts synchronous exceptions to failed futures. Cancellation here means an exceptional completion.",
            "failed reports the callback outcome. rethrow_with_nested implements the declared exception policy.",
            "Callback safety, owner-shard execution, nonthrowing cleanup and sufficient resources for setup are required."
        ]}),
    )
}

pub(super) fn emit(
    programs: &BTreeMap<String, String>,
    input: &mut contracts_antt::AnTTProjectInput,
    src: &mut String,
) -> Result<()> {
    for path in ["sync", "async"] {
        let name = format!("{path}_finally");
        let code = programs
            .get(&name)
            .ok_or_else(|| fail("missing finalizer program"))?;
        src.push_str(&format!("\nabbrev {name} : Code\n{name} = {code}\n"));
        for (case, bit) in [("forward", 0), ("nested", 1)] {
            let thm = format!("{path}_{case}");
            src.push_str(&format!("pub {thm} : (v : ℕ) →\n    let start = put (put (λ _. 0) 4 v) 5 {bit} in\n    let result = exec {name} start in\n    (result 0 ≡ 1) × (result 1 ≡ v) × (result 3 ≡ {bit})\n{thm} v = (refl, refl, refl)\n"));
            input.show_theorem(format!("gate_methods.{thm}"));
        }
    }
    Ok(())
}
