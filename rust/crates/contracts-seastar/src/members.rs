//! Batched include probe for member equations and pure virtual declarations.
//! Whole-target coverage needs every relevant instantiation and dispatch target.
use crate::SeastarError;
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity,
};
use contracts_frontend_cpp::{
    members::{extract_with_primary_methods, Member, Read},
    probe::dependencies,
};
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, sha256_file, strict_contained_path,
    AnnotationStatus,
};
use contracts_sidecar::SidecarFile;
use contracts_verify::members::{candidate, member_equation, pure_source_contract};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::BufReader,
    path::Path,
    process::Stdio,
};

fn fail(s: impl ToString) -> SeastarError {
    SeastarError::FullVerify(s.to_string())
}

pub(crate) const MEMBER_EFFECTS: &str = "Copy construction preserves value equality without side effects. Unmodeled base or sibling initializers and constructor argument teardown do not throw, change values used later, or interfere with the tracked fields. Preserved fields are initialized and equality is reflexive. A receiver predicate repeated on exit depends only on the stable modeled state.";

pub fn verify(
    root: &Path,
    sidecars: &[SidecarFile],
    profile: &str,
    entries: &mut Vec<Evidence>,
    builds: Option<&Path>,
) -> Result<Value, SeastarError> {
    let batch = crate::probes::Batch::new(profile, builds)?;
    let known: BTreeSet<_> = entries
        .iter()
        .filter(|e| e.profile_id == profile)
        .map(|e| e.target_id.clone())
        .collect();
    let mut headers = batch.headers();
    let mut targets = BTreeMap::new();
    for sc in sidecars {
        let Some(header) = sc.source_relpath.strip_prefix("include/") else {
            continue;
        };
        if !header.ends_with(".hh") || header.contains(['>', '\n', '\r']) {
            continue;
        }
        let Some(header) = crate::probes::batch_header(header, batch.generated) else {
            continue;
        };
        let mut text = None;
        for t in &sc.target_blocks {
            if t.status == AnnotationStatus::Ready
                && t.effective_profiles.iter().any(|p| p == profile)
                && !known.contains(&t.bind.id)
                && t.bind.owner.file == sc.source_relpath
                && (candidate(t) || t.bind.ownership.as_deref() == Some("declaration"))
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
                        .is_some_and(|line| line.contains('{') || line.contains("= default"))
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
    let flags = batch.flags;
    let probe_inputs = crate::probes::inputs(root, &compiler, &flags, &source)?;
    let stderr_path = tmp.path().join("members.stderr");
    let stderr_file = std::fs::File::create(&stderr_path).map_err(fail)?;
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
            "members",
            "-MF",
        ])
        .arg(&dep)
        .arg(&probe)
        .stdout(Stdio::piped())
        .stderr(Stdio::from(stderr_file))
        .spawn()
        .map_err(fail)?;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| fail("failed to capture Clang member AST stdout"))?;
    let mut found = extract_with_primary_methods(
        root,
        BufReader::new(stdout),
        &targets.values().map(|v| v.0).collect::<Vec<_>>(),
    )
    .map_err(fail)?;
    let status = child.wait().map_err(fail)?;
    if !status.success() {
        let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
        return Err(fail(stderr));
    }
    let deps = dependencies(root, &probe, &dep, "members:")?;
    if probe_inputs.dependencies_sha256 != canonical_json_sha256(&deps)? {
        return Err(fail("member probe dependencies changed during extraction"));
    }
    crate::dispatch::resolve(&mut found, root, &probe, profile, &flags, &["include"], &deps)?;
    let mut proofs = Vec::new();
    let mut rows = Vec::new();
    let mut project = AnTTProjectInput::new("member_equations");
    let mut code = String::new();
    let premises = BTreeSet::from([
        "The include probe, Clang field identities and selected scalar/pointer translations represent the bound definition in this profile.".to_string(),
        "The selected definition applies. The equation covers neither an overriding body nor an unchecked template substitution.".to_string(),
        "Initialized scalar or pointer fields of a live object, or distinct writable fields during construction or setter execution, with no interference.".to_string(),
        "A pointer tested for null has a stable valid value. Its modeled word is zero exactly for a null pointer. The test makes no claim about dereferenceability.".to_string(),
        "For cleanup only, the observed callee must release the represented resource without throwing, -1 denotes an empty handle and implicit member teardown preserves release.".to_string(),
        "For constructors and setters, written fields are distinct non-bitfields and all stored values fit; pointer values preserve identity without dereference.".to_string(),
        "A reference returned through a pointer requires a live, initialized, nonvolatile referent with stable identity and no interference. The caller keeps it alive throughout use. The modeled nonzero pointer denotes that referent.".to_string(),
        MEMBER_EFFECTS.to_string(),
        "Arithmetic, zero-comparisons and power-of-two bitmasks use the unsigned LP64 word width. Mathematical interpretations require no wraparound.".to_string()
    ]);
    for (id, member) in found.members {
        let (t, sc) = targets[&id];
        let Some(eq) = member_equation(t, &member) else {
            continue;
        };
        let index = proofs.len();
        let theorem = format!("member_equations.member_{index}");
        code.push_str(&eq.theorem(index));
        project.show_theorem(&theorem);
        let sha = deps
            .get(&sc.source_relpath)
            .ok_or_else(|| fail("member dependency missing"))?;
        let pure = matches!(&member, Member::Getter(Read::Field(field))
            if contracts_verify::members::pure_projection(t, field));
        let model = contracts_verify::members::field_model(t, &member, &eq, found.primary.get(&id));
        let primary = found
            .primary
            .get(&id)
            .filter(|read| {
                model.is_some() || contracts_verify::members::primary_read_contract(t, &member, &eq, read)
            });
        let empty = found
            .empty
            .get(&id)
            .filter(|method| contracts_verify::members::primary_empty_contract(t, &member, &eq, method));
        let boolean = found.boolean.get(&id).filter(|method| {
            contracts_verify::members::primary_boolean_contract(t, &member, &eq, method)
        });
        let template = primary.is_some() || empty.is_some() || boolean.is_some();
        let constructor = found.constructors.get(&id).filter(|c| {
            contracts_verify::members::constructor_contract(t, &member, &eq, c)
        });
        let full_source = pure || pure_source_contract(t, &member, &eq)
            || template || constructor.is_some() || model.is_some();
        proofs.push(json!({"target_id":id,"name":t.qualified_name,"owner":t.bind.owner,"contract_sha256":t.block_sha256,
            "sidecar_sha256":sc.sha256,"header_sha256":sha,"member":member,"pure_projection":pure,"pure_source_contract":full_source,"caller_precondition":caller_precondition(t, full_source),"equation":eq,"theorem":theorem}));
        if let Some(expansion) = model {
            proofs[index]["field_model"] = json!(expansion);
        }
        if let Some(c) = constructor {
            proofs[index]["complete_constructor"] = json!(c);
        }
        if let Some(read) = primary {
            proofs[index]["primary_read"] = json!(read);
        }
        if let Some(method) = boolean {
            proofs[index]["primary_boolean"] = json!(method);
        }
        if let Some(method) = empty {
            proofs[index]["primary_empty"] = json!(method);
        }
        rows.push((t, sc, sha, theorem, full_source, template));
    }
    if proofs.is_empty() {
        return Err(fail(format!(
            "no member proofs in {profile} for {} targets",
            targets.len()
        )));
    }
    let mut declarations = Vec::new();
    for (id, method) in &found.dispatch {
        let (t, sc) = targets[id];
        let sha = deps
            .get(&sc.source_relpath)
            .ok_or_else(|| fail("dispatch header missing from probe dependencies"))?;
        declarations.push(crate::dispatch::Binding {
            target: t,
            sidecar: sc,
            source_sha: sha,
            declaration: method,
        });
    }
    let dispatch_rows: Vec<_> = declarations.iter().map(|d| d.record()).collect();
    let inc_tree_sha = crate::exits::include_tree_sha256(root, &flags)?;
    let dep_paths: Vec<String> = deps.keys().cloned().collect();
    let evidence = json!({"profile":profile,"compiler":compiler,"flags":flags,"include_tree_sha256":inc_tree_sha,
        "dep_paths":dep_paths,"probe":source,"probe_inputs":probe_inputs,
        "candidates":targets.len(),"targets":proofs,"pure_virtual_declarations":dispatch_rows,"premises":premises});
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
    for (t, sc, source_sha, theorem, pure, primary) in rows {
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != *source_sha
            || sha256_file(&strict_contained_path(root, &sc.relpath)?)? != sc.sha256
        {
            return Err(fail("member source or sidecar changed"));
        }
        let mut premises = premises.clone();
        if primary {
            premises.insert("The selected primary template definition applies. Explicit or partial specializations and overrides require separate checks.".into());
        }
        if let Some(condition) = caller_precondition(t, pure) {
            premises.insert(format!("The caller must establish {condition} at entry."));
        }
        let fact = Fact {
            receipt_sha256: receipt_sha256.clone(),
            claims: BTreeSet::from([theorem]),
            premises,
        };
        let mut facts = BTreeMap::from([(Kind::MemberEquation, fact.clone())]);
        if pure {
            facts.insert(Kind::SourceContract, fact);
        }
        entries.push(Evidence {
            profile_id: profile.into(),
            target_id: t.bind.id.clone(),
            qualified_name: t.qualified_name.clone(),
            source_file: sc.source_relpath.clone(),
            source_sha256: source_sha.clone(),
            sidecar_sha256: sc.sha256.clone(),
            block_sha256: t.block_sha256.clone(),
            facts,
        });
    }
    for declaration in declarations {
        entries.push(declaration.evidence(root, profile, &receipt_sha256)?);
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
    let source = verify(&root, &sidecars, profile, &mut entries, None)?;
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
    let r = verify(&root, &sidecars, "c++23-dev", &mut entries, None).unwrap();
    let proofs = r["evidence"]["targets"].as_array().unwrap();
    eprintln!(
        "{} candidates, {} member equations",
        r["evidence"]["candidates"],
        proofs.len()
    );
    assert!(proofs.len() >= 50, "expected >=50 member equations, got {}", proofs.len());
    crate::dispatch::check_entries(&entries, &r["evidence"], proofs.len());
    for name in [
        "seastar::internal::shard_aware_token_bucket::consumer::is_active",
        "seastar::http::client::connections_nr",
        "seastar::json::json_base_element::is_verify",
        "seastar::coroutine::experimental::internal::buffered::generator_promise_base::yield_awaiter::await_ready",
        "seastar::net::ethernet_address::size",
        "seastar::ipv4_addr::is_ip_unspecified",
        "seastar::rpc::connection_id::shard",
        "seastar::http::reply::skip_body",
        "seastar::net::packet::pseudo_vector::begin",
        "seastar::rpc::connection_id::operator==",
        "seastar::shared_mutex::try_lock",
    ] {
        assert!(entries.iter().any(|e| e.qualified_name == name), "missing {name}");
    }
    let target = sidecars
        .iter()
        .flat_map(|sc| sc.target_blocks.iter())
        .find(|t| t.qualified_name.ends_with("::frame_header::get_fin"))
        .unwrap();
    let binding = contracts_verify::getter_backend::binding(target, &r).unwrap();
    let pure =
        |t: &contracts_sidecar::TargetBlock| contracts_verify::members::pure_projection(t, "fin");
    assert!(pure(target));
    assert!(entries
        .iter()
        .any(|e| e.target_id == target.bind.id && e.facts.contains_key(&Kind::SourceContract)));
    assert!(entries.iter().any(|e| {
        e.qualified_name == "seastar::shared_mutex::try_lock"
            && e.facts.contains_key(&Kind::SourceContract)
    }));
    eprintln!(
        "{} pure projections",
        entries
            .iter()
            .filter(|e| e.facts.contains_key(&Kind::SourceContract))
            .count()
    );
    for i in 0..target.clauses.len() {
        let mut changed = target.clone();
        changed.clauses[i].text = "changed".into();
        assert!(!pure(&changed));
        changed.clauses.remove(i);
        assert!(!pure(&changed));
    }
    let mut changed = target.clone();
    changed.clauses.push(target.clauses[0].clone());
    assert!(!pure(&changed));
    assert!(contracts_verify::getter_backend::binding(&changed, &r).is_err());
    changed = target.clone();
    changed.is_pure = false;
    assert!(!pure(&changed));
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

pub(crate) fn caller_precondition(
    t: &contracts_sidecar::TargetBlock,
    complete: bool,
) -> Option<String> {
    if !complete {
        return None;
    }
    let clauses = t.requires();
    if clauses.is_empty() || matches!(clauses.as_slice(), [req] if req.text == "true") {
        return None;
    }
    Some(
        clauses
            .iter()
            .map(|c| c.text.as_str())
            .collect::<Vec<_>>()
            .join(" && "),
    )
}
