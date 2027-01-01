//! Check the concrete callback routing selected by the gate wrapper and
//! both future::finally specializations. All shape and protocol assets are
//! loaded dynamically from `<repo>` via `contracts/cpp-project.toml`.
use super::{fail, owner, Result};
use crate::project::GateMethodsCheckConfig;
use contracts_exec::llvm_ir::{compiler_command, CompilerIdentity};
use contracts_schema::{read_regular_to_string, sha256_file, strict_contained_path};
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

fn child<'a>(node: &'a Value, kind: &str) -> Result<&'a Value> {
    let mut found = owner::children(node).filter(|c| c["kind"] == kind);
    match (found.next(), found.next()) {
        (Some(v), None) => Ok(v),
        _ => Err(fail(format!("missing or ambiguous {kind} in finalizer"))),
    }
}

fn target(
    sidecar: &contracts_sidecar::SidecarFile,
    profile: &str,
    src: &[u8],
    loc: &Value,
    theorems: &[String],
) -> Result<Value> {
    let offset = loc["offset"]
        .as_u64()
        .ok_or_else(|| fail("missing finalizer offset"))?;
    // Nested declarations and lambda expressions can elide Clang's line field.
    let prefix = src
        .get(..offset as usize)
        .filter(|_| offset < src.len() as u64)
        .ok_or_else(|| fail("finalizer offset outside source"))?;
    let line = prefix.iter().filter(|&&b| b == b'\n').count() + 1;
    let column = prefix.iter().rev().take_while(|&&b| b != b'\n').count() + 1;
    let block = owner::block_at(sidecar, profile, line)?;
    if block.bind.owner.offset != Some(offset)
        || loc["col"].as_u64() != Some(column as u64)
        || block.bind.owner.column != Some(column as u64)
        || loc["line"].as_u64().is_some_and(|n| n != line as u64)
    {
        return Err(fail("stale finalizer source coordinates"));
    }
    Ok(json!({
        "target_id": block.bind.id,
        "name": block.qualified_name,
        "owner": block.bind.owner,
        "contract_sha256": block.block_sha256,
        "theorems": theorems
    }))
}

// A normal return forwards the input value. A call on that value in
// the exceptional path attaches the nested error. Match the precise
// expressions in the reviewed tree before translating either outcome.
fn outcome(body: &Value) -> Result<(String, &str)> {
    let ret = child(body, "ReturnStmt")?;
    let call = child(ret, "CallExpr")?;
    let callee = owner::children(call)
        .next()
        .ok_or_else(|| fail("missing return callee"))?;
    let (bit, input) = match callee["kind"].as_str() {
        Some("UnresolvedLookupExpr") if callee["name"] == "move" => {
            (0, child(call, "DeclRefExpr")?)
        }
        Some("CXXDependentScopeMemberExpr" | "UnresolvedMemberExpr") => {
            (1, child(callee, "DeclRefExpr")?)
        }
        _ => return Err(fail("unsupported finalizer return")),
    };
    let id = input["referencedDecl"]["id"]
        .as_str()
        .ok_or_else(|| fail("missing finalizer input"))?;
    Ok((format!("finish 1 (cell (literal 4)) (literal {bit})"), id))
}

fn routes<'a>(yes: &'a Value, no: &'a Value) -> Result<(String, String, &'a str)> {
    let (success, input) = outcome(yes)?;
    let (failure, other) = outcome(no)?;
    if input != other {
        return Err(fail("finalizer branches use different inputs"));
    }
    Ok((success, failure, input))
}

fn specialization(node: &Value) -> Result<(&'static str, String, Vec<&Value>)> {
    let method = child(node, "CXXMethodDecl")?;
    let param = child(method, "ParmVarDecl")?["id"]
        .as_str()
        .ok_or_else(|| fail("missing callback parameter"))?;
    let body = child(method, "CompoundStmt")?;
    let mut locations = vec![&method["loc"]];
    let mut statements = owner::children(body);
    match (statements.next(), statements.next()) {
        (Some(stmt), None) if stmt["kind"] == "CXXTryStmt" => {
            let normal = child(stmt, "CompoundStmt")?;
            child(normal, "CallExpr")?;
            let handler = child(child(stmt, "CXXCatchStmt")?, "CompoundStmt")?;
            let (success, failure, input) = routes(normal, handler)?;
            if input != param {
                return Err(fail("finalizer does not return its input"));
            }
            let invoke =
                format!("branch (cell (literal 5)) (finish 2 (literal 0) (literal 1)) ({success})");
            Ok(("sync", format!("recover ({invoke}) ({failure})"), locations))
        }
        (Some(stmt), None) if stmt["kind"] == "ReturnStmt" => {
            let lambda = child(child(stmt, "CallExpr")?, "LambdaExpr")?;
            locations.push(&lambda["range"]["begin"]);
            let branch = child(child(lambda, "CompoundStmt")?, "IfStmt")?;
            let parts = owner::children(branch).collect::<Vec<_>>();
            let [cond, yes, no] = parts.as_slice() else {
                return Err(fail("incomplete finalizer branch"));
            };
            if cond["kind"] != "UnaryOperator"
                || cond["opcode"] != "!"
                || child(cond, "CallExpr").is_err()
            {
                return Err(fail("unsupported continuation guard"));
            }
            let (success, failure, input) = routes(yes, no)?;
            let capture = child(child(lambda, "CallExpr")?, "DeclRefExpr")?;
            if capture["referencedDecl"]["id"] != param || input == param {
                return Err(fail("invalid finalizer capture"));
            }
            Ok((
                "async",
                format!("branch (negate (cell (literal 5))) ({success}) ({failure})"),
                locations,
            ))
        }
        _ => Err(fail("unsupported finalizer definition")),
    }
}

pub(super) fn verify(
    root: &Path,
    cfg: &GateMethodsCheckConfig,
    profile: &str,
    compiler: &CompilerIdentity,
    flags: &[String],
    gate: &contracts_sidecar::SidecarFile,
    lowered: &mut super::lower::Lowered,
) -> Result<Value> {
    let path = strict_contained_path(root, &cfg.finalizer_header)?;
    let sidecar = strict_contained_path(root, &cfg.finalizer_sidecar)?;
    let src = read_regular_to_string(&path)?;
    let gate_src = read_regular_to_string(&strict_contained_path(root, &cfg.header_relpath)?)?;
    let header_sha = contracts_schema::sha256_bytes(src.as_bytes());
    let sidecar_sha = sha256_file(&sidecar)?;
    if header_sha != cfg.finalizer_header_sha256 {
        return Err(fail("unreviewed future finally source or contracts"));
    }
    let future = contracts_sidecar::parse_sidecar_str(
        &cfg.finalizer_sidecar,
        &read_regular_to_string(&sidecar)?,
        Some(&cfg.finalizer_header),
    )?;
    let tmp = tempfile::tempdir().map_err(|e| fail(e.to_string()))?;
    let probe = tmp.path().join("probe.cc");
    std::fs::write(&probe, &cfg.probe).map_err(|e| fail(e.to_string()))?;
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
    let shapes_raw = read_regular_to_string(&strict_contained_path(root, &cfg.finalizer_shapes)?)?;
    let shapes: BTreeMap<usize, String> = serde_json::from_str(&shapes_raw)?;
    let mut seen = std::collections::BTreeSet::new();
    let mut targets = Vec::new();
    let mut paths = std::collections::BTreeSet::new();
    let mut dispatch = false;
    for node in serde_json::Deserializer::from_slice(&output.stdout).into_iter::<Value>() {
        let node = node?;
        if node["loc"]["file"].as_str().map(Path::new) != Some(&path) {
            continue;
        }
        let Some(line) = node["loc"]["line"].as_u64().map(|n| n as usize) else {
            continue;
        };
        let Some(expected) = shapes.get(&line) else {
            continue;
        };
        if !seen.insert(line) || &owner::shape(&node)? != expected {
            return Err(fail(format!(
                "unexpected or ambiguous finalizer AST at {line}"
            )));
        }
        match node["kind"].as_str() {
            Some("FunctionTemplateDecl") if !dispatch => {
                let method = child(&node, "CXXMethodDecl")?;
                child(child(method, "CompoundStmt")?, "IfStmt")?;
                dispatch = true;
                targets.push(target(
                    &future,
                    profile,
                    src.as_bytes(),
                    &method["loc"],
                    &[
                        "sync_forward".into(),
                        "sync_nested".into(),
                        "async_forward".into(),
                        "async_nested".into(),
                    ],
                )?);
            }
            Some("ClassTemplatePartialSpecializationDecl") => {
                let (kind, term, locations) = specialization(&node)?;
                #[cfg(test)]
                {
                    let mut missing = node.clone();
                    missing["inner"]
                        .as_array_mut()
                        .unwrap()
                        .retain(|n| n["kind"] != "CXXMethodDecl");
                    assert!(specialization(&missing).is_err());
                    let mut stale = locations[0].clone();
                    stale["offset"] = json!(stale["offset"].as_u64().unwrap() + 1);
                    assert!(target(&future, profile, src.as_bytes(), &stale, &[]).is_err());
                }
                if !paths.insert(kind) {
                    return Err(fail("duplicate finalizer path"));
                }
                lowered.programs.insert(format!("{kind}_finally"), term);
                let thms = [format!("{kind}_forward"), format!("{kind}_nested")];
                for loc in locations {
                    targets.push(target(&future, profile, src.as_bytes(), loc, &thms)?);
                }
            }
            _ => return Err(fail("unexpected finalizer selector")),
        }
    }
    if !dispatch
        || paths.len() != 2
        || seen.len() != shapes.len()
        || sha256_file(&path)? != header_sha
        || sha256_file(&sidecar)? != sidecar_sha
        || read_regular_to_string(&strict_contained_path(root, &cfg.finalizer_shapes)?)?
            != shapes_raw
    {
        return Err(fail("missing or stale finalizer definition"));
    }
    for callback in &lowered.callbacks {
        let mut thms = callback
            .transfers
            .iter()
            .map(|line| format!("transfer_{line}"))
            .collect::<Vec<_>>();
        thms.push("sync_forward".into());
        targets.push(target(
            gate,
            profile,
            gate_src.as_bytes(),
            &callback.location,
            &thms,
        )?);
    }
    let model_raw = read_regular_to_string(&strict_contained_path(root, &cfg.finalizer_protocol)?)?;
    let model = serde_json::from_str(&model_raw)?;
    let report = contracts_verify::protocol::check_protocol(&model)?;
    if !report.passed {
        return Err(fail("finalizer lifetime or progress failed"));
    }
    Ok(json!({
        "header": cfg.finalizer_header,
        "header_sha256": header_sha,
        "sidecar_sha256": sidecar_sha,
        "model": model,
        "report": report,
        "targets": targets,
        "premises": [
            "Clang template selection, forwarding and invocation preserve the checked paths.",
            "then_wrapped retains the continuation until settlement and invokes it once on a ready input.",
            "futurize_invoke converts synchronous exceptions to failed futures. Cancellation here means an exceptional completion.",
            "failed reports the callback outcome. rethrow_with_nested implements the declared exception policy.",
            "Callback safety, owner-shard execution, nonthrowing cleanup and sufficient resources for setup are required."
        ]
    }))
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
