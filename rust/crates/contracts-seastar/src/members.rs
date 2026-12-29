//! Batched include probe. It checks only the equations extracted from this
//! context. Whole-target coverage needs every relevant instantiation.
use crate::SeastarError;
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity,
};
use contracts_frontend_cpp::{members::extract, native_replay::parse_make_depfile};
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, sha256_file, strict_contained_path,
    AnnotationStatus,
};
use contracts_sidecar::SidecarFile;
use contracts_verify::members::{candidate, equation};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

fn fail(s: impl ToString) -> SeastarError {
    SeastarError::FullVerify(s.to_string())
}

pub fn verify(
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
        if !header.ends_with(".hh") || header.contains(['>', '\n', '\r']) {
            continue;
        }
        let mut text = None;
        for t in &sc.target_blocks {
            if t.status == AnnotationStatus::Ready
                && t.effective_profiles.iter().any(|p| p == profile)
                && !known.contains(&t.bind.id)
                && t.bind.owner.file == sc.source_relpath
                && candidate(t)
            {
                if t.qualified_name.contains("::~") {
                    // Exclude out-of-line and defaulted declarations from
                    // this probe. Their headers can require generated files.
                    if text.is_none() {
                        text = Some(read_regular_to_string(&strict_contained_path(
                            root,
                            &sc.source_relpath,
                        )?)?);
                    }
                    if !text
                        .as_deref()
                        .and_then(|s| s.lines().nth(t.bind.owner.line.saturating_sub(1)))
                        .is_some_and(|line| line.contains('{'))
                    {
                        continue;
                    }
                }
                headers.insert(format!("#include <{header}>\n"));
                targets.insert(t.bind.id.clone(), (t, sc));
            }
        }
    }
    let source = headers.into_iter().collect::<String>();
    let tmp = tempfile::tempdir().map_err(fail)?;
    let probe = tmp.path().join("members.cc");
    let dep = tmp.path().join("members.d");
    std::fs::write(&probe, &source).map_err(fail)?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("member compiler changed"));
    }
    let flags = crate::gate::flags(profile)?;
    let output = compiler_command(&compiler)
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
            "members",
            "-MF",
        ])
        .arg(&dep)
        .arg(&probe)
        .output()
        .map_err(fail)?;
    if !output.status.success() {
        return Err(fail(String::from_utf8_lossy(&output.stderr)));
    }
    let ast = String::from_utf8(output.stdout).map_err(fail)?;
    let found = extract(
        root,
        &ast,
        &targets.values().map(|v| v.0).collect::<Vec<_>>(),
    )?;
    drop(ast);
    let mut deps = BTreeMap::new();
    for file in parse_make_depfile(&read_regular_to_string(&dep)?, "members:")? {
        let path = Path::new(&file);
        if path != probe {
            deps.insert(
                path.strip_prefix(root)
                    .unwrap_or(path)
                    .display()
                    .to_string(),
                sha256_file(&path.canonicalize().map_err(fail)?)?,
            );
        }
    }
    let mut proofs = Vec::new();
    let mut rows = Vec::new();
    let mut project = AnTTProjectInput::new("member_equations");
    let mut code = String::new();
    let premises = BTreeSet::from([
        "The include probe, Clang field identities and selected scalar translations represent the bound definition in this profile.".to_string(),
        "The selected definition applies. The equation covers neither an overriding body nor an unchecked template substitution.".to_string(),
        "Initialized scalar fields of a live object, or distinct writable fields during construction, with no interference.".to_string(),
        "For cleanup only, the observed callee must release the represented resource without throwing, -1 denotes an empty handle and implicit member teardown preserves release.".to_string(),
        "For constructors, initialized fields are distinct non-bitfields and all stored values fit.".to_string(),
        "Arithmetic uses the unsigned LP64 word width. Mathematical interpretations require no wraparound.".to_string()
    ]);
    for (id, member) in found {
        let (t, sc) = targets[&id];
        let Some(eq) = t
            .ensures()
            .into_iter()
            .find_map(|c| equation(&member, &c.text))
        else {
            continue;
        };
        let index = proofs.len();
        let theorem = format!("member_equations.member_{index}");
        code.push_str(&eq.theorem(index));
        project.show_theorem(&theorem);
        let sha = deps
            .get(&sc.source_relpath)
            .ok_or_else(|| fail("member dependency missing"))?;
        proofs.push(json!({"target_id":id,"name":t.qualified_name,"owner":t.bind.owner,"contract_sha256":t.block_sha256,
            "sidecar_sha256":sc.sha256,"header_sha256":sha,"member":member,"equation":eq,"theorem":theorem}));
        rows.push((t, sc, sha, theorem));
    }
    if proofs.is_empty() {
        return Err(fail(format!(
            "no member proofs in {profile} for {} targets",
            targets.len()
        )));
    }
    let evidence = json!({"profile":profile,"compiler":compiler,"flags":flags,"probe":source,"dependencies_sha256":canonical_json_sha256(&deps)?,
        "candidates":targets.len(),"targets":proofs,"premises":premises});
    project.add_file(
        "src/Lib.antt",
        contracts_verify::members::source_text(&evidence, &code)?,
    );
    let receipt = AnTTRunner::discover()?.verify_project(&project)?;
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != proofs.len()
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
    {
        return Err(fail(format!(
            "member equation proof failed: {:?}",
            receipt.elaboration
        )));
    }
    let report = json!({"status":"conditional","evidence":evidence,"antt_receipt":receipt});
    let receipt_sha256 = canonical_json_sha256(&report)?;
    for (t, sc, source_sha, theorem) in rows {
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != *source_sha
            || sha256_file(&strict_contained_path(root, &sc.relpath)?)? != sc.sha256
        {
            return Err(fail("member source or sidecar changed"));
        }
        entries.push(Evidence {
            profile_id: profile.into(),
            target_id: t.bind.id.clone(),
            qualified_name: t.qualified_name.clone(),
            source_file: sc.source_relpath.clone(),
            source_sha256: source_sha.clone(),
            sidecar_sha256: sc.sha256.clone(),
            block_sha256: t.block_sha256.clone(),
            facts: BTreeMap::from([(
                Kind::MemberEquation,
                Fact {
                    receipt_sha256: receipt_sha256.clone(),
                    claims: BTreeSet::from([theorem]),
                    premises: premises.clone(),
                },
            )]),
        });
    }
    Ok(report)
}

pub fn getter_backend(
    root: &Path,
    profile: &str,
    id: &str,
    work: &Path,
    cache: &Path,
) -> Result<Value, SeastarError> {
    let flags = crate::gate::flags(profile)?;
    if flags.iter().any(|arg| arg.starts_with("-fsanitize=")) {
        return Err(fail("unsupported getter probe: sanitizer callbacks and shadow memory require additional instruction and runtime checks"));
    }
    let root = root.canonicalize().map_err(fail)?;
    let (sidecars, _) = contracts_sidecar::scan_and_parse(
        &root,
        &contracts_sidecar::ScanOptions {
            source_roots: vec!["include".into()],
            exclude_prefixes: vec![],
            paths: vec![],
        },
    )?;
    let mut found = sidecars
        .iter()
        .flat_map(|sc| sc.target_blocks.iter())
        .filter(|t| t.bind.id == id && t.effective_profiles.iter().any(|p| p == profile));
    let t = found
        .next()
        .ok_or_else(|| fail("unknown profile or target"))?;
    if found.next().is_some() {
        return Err(fail("ambiguous target"));
    }
    let mut entries = Vec::new();
    let source = verify(&root, &sidecars, profile, &mut entries)?;
    let entry = entries
        .iter()
        .find(|e| e.target_id == id)
        .ok_or_else(|| fail("no live member equation for this target"))?;
    let backend = contracts_verify::getter_backend::build(t, &source, work, cache)?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("getter compiler changed"));
    }
    let field = source["evidence"]["targets"]
        .as_array()
        .and_then(|ts| ts.iter().find(|v| v["target_id"] == id))
        .and_then(|t| t["member"]["Getter"]["Field"].as_str())
        .ok_or_else(|| fail("missing field identity"))?;
    let header = entry
        .source_file
        .strip_prefix("include/")
        .ok_or_else(|| fail("invalid getter header"))?;
    let image = contracts_exec::bitfield::compile(
        work,
        &compiler,
        &flags,
        &root.join("include"),
        header,
        &t.qualified_name,
        field,
    )?;
    for (path, digest) in [
        (&entry.source_file, &entry.source_sha256),
        (
            &format!("{}.contracts.hpp", entry.source_file),
            &entry.sidecar_sha256,
        ),
    ] {
        if sha256_file(&strict_contained_path(&root, path)?)? != *digest {
            return Err(fail("getter input changed during build"));
        }
    }
    let result = json!({"profile":profile,"target_id":id,"source":source,"backend":backend,
        "bitfield":image,"scope":"isolated-bitfield-getter","executable_outcome":"unproved","whole_project_complete":false});
    contracts_schema::atomic_write_json(&work.join("getter.json"), &result)?;
    Ok(result)
}

#[test]
fn real_member_batch() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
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
    let r = verify(&root, &sidecars, "c++23-dev", &mut entries).unwrap();
    eprintln!(
        "{} candidates, {} member equations",
        r["evidence"]["candidates"],
        entries.len()
    );
    let proofs = r["evidence"]["targets"].as_array().unwrap();
    assert!(entries.len() >= 10);
    for name in [
        "seastar::http::client::connections_nr",
        "seastar::json::json_base_element::is_verify",
        "seastar::coroutine::experimental::internal::buffered::generator_promise_base::yield_awaiter::await_ready",
    ] {
        assert!(entries.iter().any(|e| e.qualified_name == name), "missing {name}");
    }
    let target = sidecars
        .iter()
        .flat_map(|sc| sc.target_blocks.iter())
        .find(|t| t.qualified_name.ends_with("::frame_header::get_fin"))
        .unwrap();
    let binding = contracts_verify::getter_backend::binding(target, &r).unwrap();
    let mut changed = r.clone();
    changed["evidence"]["profile"] = json!("another");
    assert!(contracts_verify::getter_backend::binding(target, &changed).is_err());
    assert_eq!(binding.len(), 64);
    for kind in ["Getter", "Constructor", "Cleanup"] {
        assert!(
            proofs.iter().any(|p| !p["member"][kind].is_null()),
            "missing {kind}"
        );
    }
}

#[test]
fn instrumented_getters_do_not_start_a_standalone_backend() {
    let absent = Path::new("unused");
    for profile in ["c++23-debug", "c++26-debug"] {
        let error = getter_backend(absent, profile, "getter", absent, absent).unwrap_err();
        assert!(error.to_string().contains("sanitizer callbacks"));
    }
}
