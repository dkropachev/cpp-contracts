//! Checked projection for the observer's five outputs and gate state.
//! All IR templates, binary body descriptions, and AnTT theorems are loaded
//! dynamically from `<repo>` via `[matrix.gate_observer]` in `contracts/cpp-project.toml`.
use super::{fail, Result};
use crate::project::CppProjectConfig;
use contracts_exec::linked::{check_ir, check_pie, Body};
use contracts_exec::target_x86_64::parse_elf64_object;
use contracts_schema::{
    read_regular_bytes, read_regular_to_string, sha256_bytes, strict_contained_path,
};
use serde_json::{json, Value};
use std::path::Path;

fn patterns(root: &Path, project: &CppProjectConfig, release: bool) -> Result<(String, Vec<Body>)> {
    let obs = project.matrix.gate_observer.as_ref().ok_or_else(|| {
        fail("contracts/cpp-project.toml does not configure [matrix.gate_observer]")
    })?;
    let (ir_rel, bodies_rel) = if release {
        (&obs.release_ir, &obs.release_bodies)
    } else {
        (&obs.dev_ir, &obs.dev_bodies)
    };
    let ir = read_regular_to_string(&strict_contained_path(root, ir_rel)?)?;
    let bodies_raw = read_regular_to_string(&strict_contained_path(root, bodies_rel)?)?;
    Ok((ir, serde_json::from_str(&bodies_raw)?))
}

pub(crate) fn verify(
    root: &Path,
    project: &CppProjectConfig,
    run: &crate::CppPilotRunResult,
) -> Result<Value> {
    let obs = project.matrix.gate_observer.as_ref().ok_or_else(|| {
        fail("contracts/cpp-project.toml does not configure [matrix.gate_observer]")
    })?;
    let r = &run.receipt;
    if run.pilot != obs.pilot
        || r.stage1_source.harness_sha256 != obs.harness_sha256
        || r.toolchain.compiler.binary_sha256 != crate::CLANG_SHA256
    {
        return Err(fail("unexpected gate observer or compiler"));
    }
    let ir = read_regular_to_string(Path::new(&r.stage2_llvm_ir.llvm_ir_path))?;
    let obj = parse_elf64_object(Path::new(&r.stage3_x86_64.object_path))?;
    if obj.object_sha256 != r.stage3_x86_64.object_sha256
        || sha256_bytes(ir.as_bytes()) != r.stage2_llvm_ir.llvm_ir_sha256
    {
        return Err(fail("gate observer build changed"));
    }
    let (expected, bodies) = patterns(root, project, r.profile_id.ends_with("-release"))?;
    check_ir(&ir, &expected)?;
    for body in &bodies {
        body.check_object(&obj)?;
    }
    let linked = match (
        run.pilot_config.link_pie_executable,
        &r.stage3_x86_64.executable_inspection,
    ) {
        (true, Some(image)) => Some(check_pie(
            &read_regular_bytes(Path::new(&image.file_path))?,
            &image.sha256,
            &bodies,
        )?),
        (false, None) => None,
        _ => return Err(fail("inconsistent gate observer link request")),
    };
    let evidence = json!({
        "pilot_receipt_sha256": r.receipt_sha256,
        "profile": r.profile_id,
        "llvm_ir_sha256": r.stage2_llvm_ir.llvm_ir_sha256,
        "object_sha256": obj.object_sha256,
        "instructions": expected,
        "functions": bodies,
        "linked_image": linked,
        "premises": [
            "The reviewed LLVM and x86-64 instruction patterns implement the stated loads, branch, modular increment and stores.",
            "System V AMD64 entry, private stack, normal return and disjoint 24-byte output buffer.",
            "Live gate with count at offset 8 and canonical optional tag at offset 48. No interference during observation.",
            "The loader preserves the checked bytes and entry point."
        ]
    });
    let proof = super::verify_source(root, &r.profile_id, Some(&evidence))?;
    let anchors = &proof["evidence"]["anchors"];
    if anchors["header_sha256"] != r.stage1_source.header_sha256
        || anchors["sidecar_sha256"] != r.stage1_source.sidecar_sha256
    {
        return Err(fail("observer source and pilot disagree"));
    }
    Ok(json!({
        "kind": "gate-observer",
        "outcome": "conditional",
        "executable_outcome": "unproved",
        "proof": proof
    }))
}

#[cfg(test)]
pub(crate) fn test_link(
    root: &Path,
    project: &CppProjectConfig,
    report: &Value,
    file: &Path,
    release: bool,
) {
    let image = &report["proof"]["evidence"]["observer"]["linked_image"];
    let bytes = std::fs::read(file).unwrap();
    let (_, bodies) = patterns(root, project, release).unwrap();
    for loc in image["locations"].as_array().unwrap() {
        let mut changed = bytes.clone();
        let start = loc["file_offset"].as_u64().unwrap() as usize;
        let operand = loc["calls"]
            .as_object()
            .unwrap()
            .keys()
            .next()
            .map(|o| o.parse::<usize>().unwrap())
            .unwrap_or(0);
        changed[start + operand] ^= 1;
        assert!(check_pie(&changed, &sha256_bytes(&changed), &bodies).is_err());
    }
}

#[test]
fn reject_changed_branch_and_count() {
    let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
        return;
    };
    let root = std::path::PathBuf::from(root_os);
    let project = CppProjectConfig::load(&root).unwrap();
    for release in [false, true] {
        let (ir, _) = patterns(&root, &project, release).unwrap();
        check_ir(&ir, &ir).unwrap();
        for op in ["add i64", "br i1", "ret void", "target datalayout"] {
            assert!(check_ir(&ir.replacen(op, "changed", 1), &ir).is_err());
        }
    }
}
