//! Compile-time API restrictions have no executable body. Keep the inventory
//! row and its full proof obligation separate from compiler declaration probes.
use crate::SeastarError;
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

const HEADER: &str = "include/seastar/coroutine/exception.hh";
const SIDECAR: &str = "include/seastar/coroutine/exception.hh.contracts.hpp";
pub(crate) const ID: &str =
    "clang:2debf0de1018d6387754dddf5687bc86171a12fba8b1bdeb506b8bc6ca3e55ca";
const PROBE: &str = "#include <seastar/coroutine/exception.hh>\nvoid probe(std::exception_ptr p) {\n    (void) seastar::coroutine::return_exception(p);\n}\n";

fn expected_rejection(stderr: &str, header: &Path) -> bool {
    let diagnostic = "probe.cc:3:12: error: call to deleted function 'return_exception'";
    let note = format!(
        "{}:127:11: note: candidate function has been explicitly deleted",
        header.display()
    );
    let mut lines = stderr.lines();
    lines.next() == Some(diagnostic)
        && lines.next().is_some_and(|s| {
            s.starts_with(&format!(
                "{}:118:11: note: candidate function [with T = ",
                header.display()
            ))
        })
        && lines.next() == Some(note.as_str())
        && lines.next().is_none()
}

fn fail(message: impl Into<String>) -> SeastarError {
    SeastarError::FullVerify(message.into())
}

pub(crate) fn verify(root: &Path, profile: &str) -> Result<Value, SeastarError> {
    let args = crate::gate::flags(profile)?;
    let header = strict_contained_path(root, HEADER)?;
    let sidecar = strict_contained_path(root, SIDECAR)?;
    let header_sha256 = sha256_file(&header)?;
    let sidecar_sha256 = sha256_file(&sidecar)?;
    if header_sha256 != "305ac1ffa2e1497e6b98bb2353eaf75e960ead99dcba5c15c3fea5c72dcfe891"
        || sidecar_sha256 != "a87ba09c912f612257c49f89f108a685ab405d34acb30ea7ac802d271986381f"
    {
        return Err(fail("review the changed exception overload and sidecar"));
    }
    let parsed = parse_sidecar_str(SIDECAR, &read_regular_to_string(&sidecar)?, Some(HEADER))?;
    let block = parsed
        .target_blocks
        .iter()
        .find(|b| {
            b.bind.id == ID
                && b.bind.owner.file == HEADER
                && b.bind.owner.line == 127
                && b.bind.owner.column == Some(11)
                && b.effective_profiles.iter().any(|p| p == profile)
                && b.status == AnnotationStatus::Ready
        })
        .ok_or_else(|| fail(format!("missing deleted exception overload in {profile}")))?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("exception call probes require pinned Clang"));
    }
    let positive = PROBE.replace("return_exception(", "return_exception_ptr(");
    let positive_inputs = crate::probes::inputs(root, &compiler, &args, &positive)?;
    let negative_inputs = crate::probes::inputs(root, &compiler, &args, PROBE)?;
    let diagnostics = check_restrictions(
        &compiler,
        &args,
        &root.join("include"),
        &positive,
        PROBE,
        &[Rejection {
            call: (3, 12),
            header: &header,
            declaration: (127, 11),
            error: "call to deleted function 'return_exception'",
            restriction: Restriction::Deleted,
        }],
    )?;
    // This reviewed overload set also pins the other candidate's location.
    if !expected_rejection(&diagnostics, &header) {
        return Err(fail(format!(
            "unexpected deleted-call candidates in {profile}: {diagnostics}"
        )));
    }
    Ok(
        json!({"profile":profile,"target_id":ID,"name":block.qualified_name,"owner":block.bind.owner,
        "header_sha256":header_sha256,"sidecar_sha256":sidecar_sha256,"contract_sha256":block.block_sha256,
        "compiler_sha256":compiler.binary_sha256,"flags":args,"positive_probe":positive,"negative_probe":PROBE,
        "positive_inputs":positive_inputs,"negative_inputs":negative_inputs,
        "positive_control":"accepted","deleted_call":"rejected","diagnostics":diagnostics,
        "executable_outcome":"unproved"}),
    )
}

const EXCLUDED_BATCH_HEADERS: &[&str] = &[
    "seastar/core/internal/io_desc.hh",
    "seastar/core/internal/poll.hh",
    "seastar/core/iostream-impl.hh",
    "seastar/core/prometheus.hh",
    "seastar/http/httpd.hh",
    "seastar/http/internal/content_source.hh",
    "seastar/rpc/rpc_impl.hh",
    "seastar/util/integrated-length.hh",
    "seastar/util/internal/iovec_utils.hh",
    "seastar/websocket/server.hh",
];

/// Extract and bind all explicitly deleted C++ declarations (`= delete`) across
/// standalone-compilable Seastar headers in `profile` using streaming Clang AST.
pub(crate) fn verify_batch(
    root: &Path,
    sidecars: &[SidecarFile],
    profile: &str,
    entries: &mut Vec<Evidence>,
) -> Result<Value, SeastarError> {
    let known: BTreeSet<_> = entries
        .iter()
        .filter(|e| e.profile_id == profile)
        .map(|e| e.target_id.clone())
        .collect();
    let mut headers = BTreeSet::new();
    let mut targets = BTreeMap::new();
    for sc in sidecars {
        let Some(header) = sc.source_relpath.strip_prefix("include/") else {
            continue;
        };
        if !header.ends_with(".hh")
            || header.contains(['>', '\n', '\r'])
            || EXCLUDED_BATCH_HEADERS.contains(&header)
        {
            continue;
        }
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
            let start = t.bind.owner.line.saturating_sub(1);
            let end = (start + 4).min(lines.len());
            if lines[start..end].iter().any(|l| l.contains("= delete")) {
                headers.insert(format!("#include <{header}>\n"));
                targets.insert(t.bind.id.clone(), (t, sc));
            }
        }
    }

    let source = headers.into_iter().collect::<String>();
    if source.is_empty() {
        return Err(fail(format!(
            "no deleted declaration candidates found in {profile}"
        )));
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
    let flags = crate::gate::flags(profile)?;
    let probe_inputs = crate::probes::inputs(root, &compiler, &flags, &source)?;
    let stderr_file = std::fs::File::create(&stderr_path).map_err(|e| fail(e.to_string()))?;

    let mut child = compiler_command(&compiler)
        .args(&flags)
        .arg("-I")
        .arg(root.join("include"))
        .args([
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=seastar::",
            "-fsyntax-only",
            "-MD",
            "-MT",
            "deleted",
            "-MF",
        ])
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
        let ensures_false = matches!(t.ensures().as_slice(), [c] if c.text == "false");
        verified_targets.push(json!({
            "target_id": id,
            "name": t.qualified_name,
            "owner": t.bind.owner,
            "declaration": decl,
            "contract_ensures_false": ensures_false,
            "contract_sha256": t.block_sha256,
            "sidecar_sha256": sc.sha256,
            "header_sha256": header_sha,
        }));
        rows.push((t, sc, header_sha.clone(), ensures_false));
    }

    let evidence = json!({
        "profile": profile,
        "compiler": compiler,
        "flags": flags,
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

    for (t, sc, header_sha, ensures_false) in rows {
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != header_sha
            || sha256_file(&strict_contained_path(root, &sc.relpath)?)? != sc.sha256
        {
            return Err(fail("deleted declaration source or sidecar changed"));
        }
        let mut claims = BTreeSet::from(["explicitly deleted C++ declaration".to_string()]);
        if ensures_false {
            claims.insert("contract ensures false".to_string());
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
        let h = Path::new(HEADER);
        let log = format!("probe.cc:3:12: error: call to deleted function 'return_exception'\n{HEADER}:118:11: note: candidate function [with T = std::exception_ptr &]\n{HEADER}:127:11: note: candidate function has been explicitly deleted\n");
        assert!(expected_rejection(&log, h));
        for bad in [
            log.replace("127:11", "128:11"),
            log.replace("return_exception", "other"),
            format!("{log}fatal error: header missing\n"),
            String::new(),
        ] {
            assert!(!expected_rejection(&bad, h));
        }
    }

    #[test]
    fn paired_call_probes() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
        for profile in crate::SEASTAR_DECLARED_PROFILES {
            let check = verify(&root, profile).unwrap();
            assert_eq!(check["executable_outcome"], "unproved");
            assert_eq!(check["profile"], *profile);
        }
    }

    #[test]
    fn batch_deleted_declarations_and_negative_controls() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap())
            .canonicalize()
            .unwrap();
        let (sidecars, _) = contracts_sidecar::scan_and_parse(
            &root,
            &contracts_sidecar::ScanOptions {
                source_roots: vec!["include".into()],
                exclude_prefixes: vec![],
                paths: vec![],
            },
        )
        .unwrap();
        let mut entries = Vec::new();
        let report = verify_batch(&root, &sidecars, "c++23-dev", &mut entries).unwrap();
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
        let cv_waiter = entries
            .iter()
            .find(|e| {
                e.qualified_name == "seastar::condition_variable::waiter::waiter"
                    && e.source_file == "include/seastar/core/condition-variable.hh"
            })
            .expect("expected deleted condition_variable::waiter copy ctor");
        let waiter_id = cv_waiter.target_id.clone();

        // Negative control: mutate `waiter(const waiter&) = delete;` to `= default;`
        // in an isolated copy of the Seastar include tree; that target must vanish.
        let tmp = tempfile::tempdir().unwrap();
        let dest = tmp.path();
        assert!(std::process::Command::new("cp")
            .arg("-R")
            .arg(root.join("include"))
            .arg(dest)
            .status()
            .unwrap()
            .success());
        let cv_path = dest.join("include/seastar/core/condition-variable.hh");
        let orig = std::fs::read_to_string(&cv_path).unwrap();
        let mutated = orig.replacen(
            "waiter(const waiter&) = delete;",
            "waiter(const waiter&) = default;",
            1,
        );
        assert_ne!(orig, mutated);
        std::fs::write(&cv_path, mutated).unwrap();
        let (mut_sidecars, _) = contracts_sidecar::scan_and_parse(
            dest,
            &contracts_sidecar::ScanOptions {
                source_roots: vec!["include".into()],
                exclude_prefixes: vec![],
                paths: vec![],
            },
        )
        .unwrap();
        let mut mut_entries = Vec::new();
        let _ = verify_batch(dest, &mut_sidecars, "c++23-dev", &mut mut_entries).unwrap();
        assert!(
            !mut_entries.iter().any(|e| e.target_id == waiter_id),
            "mutated non-deleted declaration must not be admitted"
        );
    }
}
