//! Compile-time API restrictions have no executable body. Keep the inventory
//! row and its full proof obligation separate from compiler declaration probes.

use crate::project::{CppProjectConfig, DeletedOverloadCheckConfig};
use crate::CppError;
use contracts_exec::declaration::{check_restrictions, Rejection, Restriction};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity,
};
use contracts_frontend_cpp::{deleted::extract_from_reader, probe::dependencies};
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, sha256_file, strict_contained_path,
    AnnotationStatus,
};
use contracts_sidecar::{parse_sidecar_str, SidecarFile};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufReader;
use std::path::Path;
use std::process::Stdio;

fn expected_rejection(cfg: &DeletedOverloadCheckConfig, stderr: &str, header: &Path) -> bool {
    let diagnostic = format!(
        "probe.cc:{}:{}: error: {}",
        cfg.call_line, cfg.call_column, cfg.error
    );
    let note = format!(
        "{}:{}:{}: note: candidate function has been explicitly deleted",
        header.display(),
        cfg.line,
        cfg.column
    );
    let mut lines = stderr.lines();
    lines.next() == Some(diagnostic.as_str())
        && lines.next().is_some_and(|s| {
            s.starts_with(&format!(
                "{}:{}:{}: note: candidate function [with T = ",
                header.display(),
                cfg.overload_candidate_line,
                cfg.overload_candidate_column
            ))
        })
        && lines.next() == Some(note.as_str())
        && lines.next().is_none()
}

fn fail(message: impl Into<String>) -> CppError {
    CppError::FullVerify(message.into())
}

pub(crate) fn verify(
    root: &Path,
    project: &CppProjectConfig,
    profile: &str,
) -> Result<Option<Value>, CppError> {
    let Some(cfg) = project.reviewed_checks.deleted_overload.as_ref() else {
        return Ok(None);
    };
    let args = project.profile_flags(root, profile)?;
    let header = strict_contained_path(root, &cfg.header_relpath)?;
    let sidecar = strict_contained_path(root, &cfg.sidecar_relpath)?;
    let header_sha256 = sha256_file(&header)?;
    let parsed = parse_sidecar_str(
        &cfg.sidecar_relpath,
        &read_regular_to_string(&sidecar)?,
        Some(&cfg.header_relpath),
    )?;
    let (block, _) = parsed.target_review(&cfg.target_id, profile)?;
    if header_sha256 != cfg.header_sha256
        || block.block_sha256 != cfg.block_sha256
        || block.bind.owner.file != cfg.header_relpath
        || block.bind.owner.line != cfg.line
        || block.bind.owner.column != Some(cfg.column)
        || block.status != AnnotationStatus::Ready
        || !contracts_frontend_cpp::deleted::contract_excludes_call(block)
    {
        return Err(fail("review the changed deleted overload or contract"));
    }
    let sidecar_sha256 = &parsed.sha256;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("deleted overload call probes require pinned Clang"));
    }
    let positive_inputs = crate::probes::inputs(root, &compiler, &args, &cfg.positive_probe)?;
    let negative_inputs = crate::probes::inputs(root, &compiler, &args, &cfg.negative_probe)?;
    let diagnostics = check_restrictions(
        &compiler,
        &args,
        &root.join("include"),
        &cfg.positive_probe,
        &cfg.negative_probe,
        &[Rejection {
            call: (cfg.call_line, cfg.call_column),
            header: &header,
            declaration: (cfg.line, cfg.column as usize),
            error: &cfg.error,
            restriction: Restriction::Deleted,
        }],
    )?;
    if !expected_rejection(cfg, &diagnostics, &header) {
        return Err(fail(format!(
            "unexpected deleted-call candidates in {profile}: {diagnostics}"
        )));
    }
    if sha256_file(&header)? != header_sha256 || sha256_file(&sidecar)? != *sidecar_sha256 {
        return Err(fail(
            "deleted overload header or sidecar changed during verification",
        ));
    }
    Ok(Some(json!({
        "profile": profile,
        "target_id": cfg.target_id,
        "name": block.qualified_name,
        "owner": block.bind.owner,
        "header_sha256": header_sha256,
        "sidecar_sha256": sidecar_sha256,
        "contract_sha256": block.block_sha256,
        "compiler_sha256": compiler.binary_sha256,
        "flags": args,
        "positive_probe": cfg.positive_probe,
        "negative_probe": cfg.negative_probe,
        "positive_inputs": positive_inputs,
        "negative_inputs": negative_inputs,
        "contract_excludes_call": contracts_frontend_cpp::deleted::contract_excludes_call(block),
        "positive_control": "accepted",
        "deleted_call": "rejected",
        "diagnostics": diagnostics,
        "executable_outcome": "unproved"
    })))
}

/// Extract and bind all explicitly deleted C++ declarations (`= delete`) across
/// project headers in the batch in `profile` using streaming Clang AST.
pub(crate) fn verify_batch(
    root: &Path,
    contracts_root: &Path,
    project: &CppProjectConfig,
    sidecars: &[SidecarFile],
    profile: &str,
    entries: &mut Vec<Evidence>,
    builds: Option<&Path>,
) -> Result<Value, CppError> {
    if crate::project::is_c_profile(profile) {
        return Ok(json!({
            "status": "checked",
            "executable_outcome": "unproved",
            "whole_project_complete": false,
            "evidence": Value::Null,
        }));
    }
    let batch = crate::probes::Batch::new(contracts_root, project, profile, builds)?;
    let known: BTreeSet<_> = entries
        .iter()
        .filter(|e| e.profile_id == profile)
        .map(|e| e.target_id.clone())
        .collect();
    let mut headers = batch.headers(project);
    let mut targets = BTreeMap::new();
    for sc in sidecars {
        let Some(header) = sc.source_relpath.strip_prefix("include/") else {
            continue;
        };
        if !(header.ends_with(".hh") || header.ends_with(".hpp") || header.ends_with(".h"))
            || header.contains(['>', '\n', '\r'])
        {
            continue;
        }
        let Some(header) = crate::probes::batch_header(project, header, batch.generated) else {
            continue;
        };
        let mut lines_cache: Option<Vec<String>> = None;
        for t in &sc.target_blocks {
            if t.status != AnnotationStatus::Ready
                || !t.effective_profiles.iter().any(|p| p == profile)
                || known.contains(&t.bind.id)
                || t.bind.owner.file != sc.source_relpath
            {
                continue;
            }
            if lines_cache.is_none() {
                let raw =
                    read_regular_to_string(&strict_contained_path(root, &sc.source_relpath)?)?;
                lines_cache = Some(raw.lines().map(ToString::to_string).collect());
            }
            let lines = lines_cache.as_deref().unwrap_or_default();
            let tail = crate::sources::definition_lines(lines, t.bind.owner.line)?;
            if contracts_frontend_cpp::deleted::candidate(tail) {
                headers.insert(format!("#include <{header}>\n"));
                targets.insert(t.bind.id.clone(), (t, sc));
            }
        }
    }

    let source = headers.into_iter().collect::<String>();
    if source.is_empty() || targets.is_empty() {
        return Ok(json!({
            "status": "checked",
            "executable_outcome": "unproved",
            "whole_project_complete": false,
            "evidence": Value::Null,
        }));
    }
    let tmp = tempfile::tempdir().map_err(|e| fail(e.to_string()))?;
    let probe = tmp.path().join("deleted.cc");
    let dep = tmp.path().join("deleted.d");
    let stderr_path = tmp.path().join("deleted.stderr");
    std::fs::write(&probe, &source).map_err(|e| fail(e.to_string()))?;

    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("deleted declaration extraction requires pinned Clang"));
    }
    let flags = batch.flags;
    let probe_inputs = crate::probes::inputs(root, &compiler, &flags, &source)?;
    let stderr_file = std::fs::File::create(&stderr_path).map_err(|e| fail(e.to_string()))?;

    let mut cmd = compiler_command(&compiler);
    cmd.args(&flags)
        .arg("-I")
        .arg(root.join("include"))
        .args(["-Xclang", "-ast-dump=json"]);
    if !project.probes.primary_namespace_filter.is_empty() {
        cmd.args([
            "-Xclang",
            &format!("-ast-dump-filter={}", project.probes.primary_namespace_filter),
        ]);
    }
    let mut child = cmd
        .args(["-fsyntax-only", "-MD", "-MT", "deleted", "-MF"])
        .arg(&dep)
        .arg(&probe)
        .stdout(Stdio::piped())
        .stderr(Stdio::from(stderr_file))
        .spawn()
        .map_err(|e| fail(e.to_string()))?;

    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| fail("failed to capture Clang AST stdout"))?;
    let target_refs: Vec<_> = targets.values().map(|v| v.0).collect();
    let found = extract_from_reader(root, BufReader::new(stdout), &target_refs)?;
    let status = child.wait().map_err(|e| fail(e.to_string()))?;
    if !status.success() {
        let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
        return Err(fail(format!(
            "Clang deleted declaration extraction failed in {profile}: {stderr}"
        )));
    }

    let deps = dependencies(root, &probe, &dep, "deleted:")?;
    if probe_inputs.dependencies_sha256 != canonical_json_sha256(&deps)? {
        return Err(fail(
            "deleted declaration probe dependencies changed during extraction",
        ));
    }
    if found.is_empty() {
        return Err(fail(format!(
            "no explicitly deleted declarations verified in {profile}"
        )));
    }

    let premises = BTreeSet::from([
        "The include probe and Clang AST explicitlyDeleted attribute represent the bound declaration in this profile."
            .to_string(),
    ]);
    let mut verified_targets = Vec::with_capacity(found.len());
    let mut rows = Vec::with_capacity(found.len());
    for (id, decl) in found {
        let (t, sc) = targets[&id];
        let header_sha = deps
            .get(&sc.source_relpath)
            .ok_or_else(|| fail("deleted declaration header missing from probe dependencies"))?;
        let excludes_call = contracts_frontend_cpp::deleted::contract_excludes_call(t);
        let decl_sha = canonical_json_sha256(&decl)?;
        verified_targets.push(json!({
            "target_id": id,
            "name": t.qualified_name,
            "owner": t.bind.owner,
            "declaration": decl,
            "contract_excludes_call": excludes_call,
            "contract_sha256": t.block_sha256,
            "sidecar_sha256": sc.sha256,
            "header_sha256": header_sha,
        }));
        rows.push((t, sc, header_sha.clone(), excludes_call, decl_sha));
    }

    let inc_tree_sha = crate::exits::include_tree_sha256(root, &flags)?;
    let dep_paths: Vec<String> = deps.keys().cloned().collect();
    let evidence = json!({
        "profile": profile,
        "compiler": compiler,
        "flags": flags,
        "include_tree_sha256": inc_tree_sha,
        "dep_paths": dep_paths,
        "probe": source,
        "probe_inputs": probe_inputs,
        "candidates": targets.len(),
        "targets": verified_targets,
        "premises": premises,
    });
    let report = json!({
        "status": "checked",
        "executable_outcome": "unproved",
        "whole_project_complete": false,
        "evidence": evidence,
    });
    let receipt_sha256 = canonical_json_sha256(&report)?;

    for (t, sc, header_sha, excludes_call, decl_sha) in rows {
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != header_sha
            || sha256_file(&strict_contained_path(contracts_root, &sc.relpath)?)? != sc.sha256
        {
            return Err(fail("deleted declaration source or sidecar changed"));
        }
        let mut claims = BTreeSet::from([
            "explicitly deleted C++ declaration".to_string(),
            "decl-kind:deleted".to_string(),
            format!("ast-sha256:{decl_sha}"),
        ]);
        if excludes_call {
            claims.insert("contract excludes calls and runtime effects".to_string());
        }
        entries.push(Evidence {
            profile_id: profile.to_owned(),
            target_id: t.bind.id.clone(),
            qualified_name: t.qualified_name.clone(),
            source_file: sc.source_relpath.clone(),
            source_sha256: header_sha,
            sidecar_sha256: sc.sha256.clone(),
            block_sha256: t.block_sha256.clone(),
            facts: BTreeMap::from([(
                Kind::Declaration,
                Fact {
                    receipt_sha256: receipt_sha256.clone(),
                    claims,
                    premises: premises.clone(),
                },
            )]),
        });
    }

    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unrelated_errors_or_another_declaration_do_not_count() {
        let cfg = DeletedOverloadCheckConfig {
            header_relpath: "include/demo/exc.hh".into(),
            sidecar_relpath: "include/demo/exc.hh.contracts.hpp".into(),
            header_sha256: "0".repeat(64),
            target_id: "clang:0".into(),
            block_sha256: "0".repeat(64),
            line: 127,
            column: 11,
            call_line: 3,
            call_column: 12,
            overload_candidate_line: 118,
            overload_candidate_column: 11,
            error: "call to deleted function 'bad_fn'".into(),
            negative_probe: String::new(),
            positive_probe: String::new(),
        };
        let h = Path::new(&cfg.header_relpath);
        let log = format!(
            "probe.cc:3:12: error: call to deleted function 'bad_fn'\n{}:118:11: note: candidate function [with T = int &]\n{}:127:11: note: candidate function has been explicitly deleted\n",
            cfg.header_relpath, cfg.header_relpath
        );
        assert!(expected_rejection(&cfg, &log, h));
        for bad in [
            log.replace("127:11", "128:11"),
            log.replace("bad_fn", "other"),
            format!("{log}fatal error: header missing\n"),
            String::new(),
        ] {
            assert!(!expected_rejection(&cfg, &bad, h));
        }
    }

    #[test]
    fn paired_call_probes() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os);
        let project = CppProjectConfig::load(&root).unwrap();
        let cfg = contracts_schema::load_config(&root.join("contracts.toml")).unwrap();
        for profile in project.declared_profiles(&cfg) {
            let check = verify(&root, &project, &profile).unwrap().unwrap();
            assert_eq!(check["executable_outcome"], "unproved");
            assert_eq!(check["profile"], profile);
        }
    }

    #[test]
    fn batch_deleted_declarations_and_negative_controls() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os).canonicalize().unwrap();
        let project = CppProjectConfig::load(&root).unwrap();
        let (sidecars, _) = contracts_sidecar::scan_and_parse(
            &root,
            &contracts_sidecar::ScanOptions {
                source_roots: vec!["include".into()],
                exclude_prefixes: vec![],
                paths: vec![],
                sidecar_root: None,
            },
        )
        .unwrap();
        let mut entries = Vec::new();
        let report =
            verify_batch(&root, &root, &project, &sidecars, "c++23-dev", &mut entries, None).unwrap();
        assert_eq!(report["status"], "checked");
        assert_eq!(report["executable_outcome"], "unproved");
        assert_eq!(report["whole_project_complete"], false);
        assert!(
            entries.len() >= 100,
            "expected >=100 deleted declarations, got {}",
            entries.len()
        );
        assert!(entries
            .iter()
            .all(|e| e.facts.len() == 1 && e.facts.contains_key(&Kind::Declaration)));
    }
}
