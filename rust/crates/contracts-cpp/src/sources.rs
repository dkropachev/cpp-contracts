//! Source-linked verification of C++ implementation files and private headers.
//!
//! Each candidate translation unit is parsed independently with the pinned
//! Clang profile flags (`-I <root> -I <root>/include -I <root>/src`), streaming
//! its AST into the `deleted` and `members` extractors. All extracted
//! member/function equations for a profile are discharged together in a single
//! dual-kernel AnTT project (`antt` + `antt-core`, zero axioms/holes).

use crate::project::CppProjectConfig;
use crate::CppError;
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::{
    deleted::{DeletedDeclaration, DeletedExtractor},
    members::{Member, MemberBatch, MemberExtractor, PureVirtual, Read},
    probe::{dependencies, snapshot_include, IncludeProbe},
};
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, sha256_file, strict_contained_path,
    AnnotationStatus,
};
use contracts_sidecar::{SidecarFile, TargetBlock};
use contracts_verify::members::{
    candidate, member_equation, pure_projection, pure_source_contract,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    io::{BufRead, BufReader},
    path::Path,
    process::Stdio,
    sync::Mutex,
};

fn fail(s: impl ToString) -> CppError {
    CppError::FullVerify(s.to_string())
}

fn probe_relpath<'a>(project: &'a CppProjectConfig, rel: &'a str) -> &'a str {
    project
        .probes
        .private_header_owners
        .get(rel)
        .map(String::as_str)
        .unwrap_or(rel)
}

pub(crate) fn definition_lines(lines: &[String], line: usize) -> Result<&[String], CppError> {
    line.checked_sub(1)
        .and_then(|i| lines.get(i..))
        .filter(|tail| !tail.is_empty())
        .ok_or_else(|| fail(format!("source owner line {line} outside translation unit")))
}

fn likely_member_candidate(t: &TargetBlock, lines: &[String]) -> bool {
    if !candidate(t) {
        return false;
    }
    let ensures = t.ensures();
    let only_cleanup = ensures
        .iter()
        .all(|c| c.text.trim() == "resources_released(self)");
    if only_cleanup {
        return lines
            .iter()
            .take(10)
            .any(|l| l.contains("close(") || l.contains("destroy(") || l.contains('{'));
    }
    true
}

fn source_probe_inputs(
    root: &Path,
    project: &CppProjectConfig,
    compiler: &CompilerIdentity,
    flags: &[String],
    rel: &str,
) -> Result<IncludeProbe, CppError> {
    let mut cmd = compiler_command(compiler);
    cmd.args(flags)
        .arg("-I")
        .arg(root)
        .arg("-I")
        .arg(root.join("include"))
        .arg("-I")
        .arg(root.join("src"));
    Ok(snapshot_include(
        root,
        &mut cmd,
        rel,
        probe_relpath(project, rel),
    )?)
}

struct TuTask<'a> {
    sc: &'a SidecarFile,
    del_targets: Vec<&'a TargetBlock>,
    mem_targets: Vec<&'a TargetBlock>,
}

struct TuOutput {
    relpath: String,
    include: IncludeProbe,
    deps: BTreeMap<String, String>,
    deleted: BTreeMap<String, DeletedDeclaration>,
    members: BTreeMap<String, Member>,
    constructors: BTreeMap<String, contracts_frontend_cpp::members::CompleteConstructor>,
    dispatch: BTreeMap<String, PureVirtual>,
}

/// Stream a single Clang `-ast-dump=json` output once and feed each top-level
/// declaration chunk to both the deleted-declaration and member extractors when
/// a translation unit has targets of both kinds.
fn extract_tu_ast_stream<R: BufRead>(
    root: &Path,
    mut reader: R,
    del_targets: &[&TargetBlock],
    mem_targets: &[&TargetBlock],
) -> Result<(BTreeMap<String, DeletedDeclaration>, MemberBatch), CppError> {
    let mut del_ext = (!del_targets.is_empty()).then(|| DeletedExtractor::new(root, del_targets));
    let mut mem_ext = (!mem_targets.is_empty()).then(|| MemberExtractor::new(root, mem_targets));
    let mut chunk = String::new();
    loop {
        let start = chunk.len();
        if reader.read_line(&mut chunk).map_err(fail)? == 0 {
            break;
        }
        let line = &chunk[start..];
        if line == "}\n" || line == "}" {
            if let Some(ext) = del_ext.as_mut() {
                ext.feed_chunk(&chunk)?;
            }
            if let Some(ext) = mem_ext.as_mut() {
                ext.feed_chunk(&chunk).map_err(fail)?;
            }
            chunk.clear();
        }
    }
    if !chunk.trim().is_empty() {
        if let Some(ext) = del_ext.as_mut() {
            ext.feed_chunk(&chunk)?;
        }
        if let Some(ext) = mem_ext.as_mut() {
            ext.feed_chunk(&chunk).map_err(fail)?;
        }
    }
    let deleted = del_ext.map(DeletedExtractor::finish).unwrap_or_default();
    let batch = mem_ext.map(MemberExtractor::finish).unwrap_or_default();
    Ok((deleted, batch))
}

fn run_tu(
    root: &Path,
    project: &CppProjectConfig,
    compiler: &CompilerIdentity,
    flags: &[String],
    profile: &str,
    task: TuTask<'_>,
) -> Result<TuOutput, CppError> {
    let rel = &task.sc.source_relpath;
    let include = source_probe_inputs(root, project, compiler, flags, rel)?;

    let mut deleted = BTreeMap::new();
    let mut batch = MemberBatch::default();
    let mut tu_deps = BTreeMap::new();

    if !task.del_targets.is_empty() || !task.mem_targets.is_empty() {
        let tmp = tempfile::tempdir().map_err(fail)?;
        let tag = "src_tu";
        let probe = tmp.path().join(format!("{tag}.cc"));
        let dep = tmp.path().join(format!("{tag}.d"));
        let stderr_path = tmp.path().join(format!("{tag}.stderr"));
        std::fs::write(&probe, &include.probe).map_err(fail)?;
        let stderr_file = std::fs::File::create(&stderr_path).map_err(fail)?;
        let mut cmd = compiler_command(compiler);
        cmd.args(flags)
            .arg("-I")
            .arg(root)
            .arg("-I")
            .arg(root.join("include"))
            .arg("-I")
            .arg(root.join("src"))
            .args(["-Xclang", "-ast-dump=json"]);
        if !project.probes.primary_namespace_filter.is_empty() {
            cmd.args([
                "-Xclang",
                &format!("-ast-dump-filter={}", project.probes.primary_namespace_filter),
            ]);
        }
        let mut child = cmd
            .args(["-fsyntax-only", "-MD", "-MT", tag, "-MF"])
            .arg(&dep)
            .arg(&probe)
            .stdout(Stdio::piped())
            .stderr(Stdio::from(stderr_file))
            .spawn()
            .map_err(fail)?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| fail("failed to capture source TU Clang AST stdout"))?;
        let extraction = extract_tu_ast_stream(
            root,
            BufReader::new(stdout),
            &task.del_targets,
            &task.mem_targets,
        );
        let status = child.wait().map_err(fail)?;
        let (del_out, mem_out) = extraction?;
        if !status.success() {
            let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
            return Err(fail(format!(
                "Clang extraction failed for {rel} in {profile}: {stderr}"
            )));
        }
        let deps = dependencies(root, &probe, &dep, &format!("{tag}:"))?;
        if include.probe_inputs.dependencies_sha256 != canonical_json_sha256(&deps)? {
            return Err(fail(format!(
                "dependencies changed during extraction of {rel} in {profile}"
            )));
        }
        deleted = del_out;
        batch = mem_out;
        if !task.mem_targets.is_empty() {
            crate::dispatch::resolve(
                &mut batch,
                root,
                &probe,
                profile,
                flags,
                &["", "include", "src"],
                &deps,
            )?;
        }
        tu_deps = deps;
    }

    Ok(TuOutput {
        relpath: rel.clone(),
        include,
        deps: tu_deps,
        deleted,
        members: batch.members,
        constructors: batch.constructors,
        dispatch: batch.dispatch,
    })
}

pub(crate) fn verify(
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
            "status": "conditional",
            "executable_outcome": "unproved",
            "whole_project_complete": false,
            "evidence": Value::Null,
            "antt_receipt": Value::Null,
        }));
    }
    let batch = crate::probes::Batch::new(contracts_root, project, profile, builds)?;
    let known: BTreeSet<_> = entries
        .iter()
        .filter(|e| e.profile_id == profile)
        .map(|e| e.target_id.clone())
        .collect();

    let mut tasks = Vec::new();
    let mut target_index: BTreeMap<String, (&TargetBlock, &SidecarFile)> = BTreeMap::new();
    for sc in sidecars {
        let rel = &sc.source_relpath;
        if !rel.starts_with("src/")
            || !(rel.ends_with(".cc") || rel.ends_with(".cpp") || rel.ends_with(".hh") || rel.ends_with(".hpp"))
            || rel.contains(['"', '\n', '\r'])
            || (!batch.generated
                && project
                    .probes
                    .generated_dependent_sources
                    .iter()
                    .any(|s| s == rel))
        {
            continue;
        }
        let mut lines_cache: Option<Vec<String>> = None;
        let mut del_targets = Vec::new();
        let mut mem_targets = Vec::new();
        for t in &sc.target_blocks {
            if t.status != AnnotationStatus::Ready
                || !t.effective_profiles.iter().any(|p| p == profile)
                || known.contains(&t.bind.id)
                || t.bind.owner.file != *rel
            {
                continue;
            }
            if lines_cache.is_none() {
                let raw = read_regular_to_string(&strict_contained_path(root, rel)?)?;
                lines_cache = Some(raw.lines().map(ToString::to_string).collect());
            }
            let lines =
                definition_lines(lines_cache.as_deref().unwrap_or_default(), t.bind.owner.line)?;
            if contracts_frontend_cpp::deleted::candidate(lines) {
                del_targets.push(t);
                target_index.insert(t.bind.id.clone(), (t, sc));
            } else if likely_member_candidate(t, lines)
                || (t.bind.ownership.as_deref() == Some("declaration")
                    && !t.qualified_name.contains("::~"))
            {
                mem_targets.push(t);
                target_index.insert(t.bind.id.clone(), (t, sc));
            }
        }
        if !del_targets.is_empty() || !mem_targets.is_empty() {
            tasks.push(TuTask {
                sc,
                del_targets,
                mem_targets,
            });
        }
    }

    if tasks.is_empty() {
        return Ok(json!({
            "status": "conditional",
            "executable_outcome": "unproved",
            "whole_project_complete": false,
            "evidence": Value::Null,
            "antt_receipt": Value::Null,
        }));
    }

    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("source TU verification requires pinned Clang"));
    }
    let flags = batch.flags;

    let queue = Mutex::new(VecDeque::from(tasks));
    let results: Mutex<Vec<Result<TuOutput, CppError>>> = Mutex::new(Vec::new());
    let worker_count = 4usize.min(
        std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1),
    );
    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| loop {
                let next = { queue.lock().expect("source TU queue").pop_front() };
                let Some(task) = next else {
                    break;
                };
                let res = run_tu(root, project, &compiler, &flags, profile, task);
                results.lock().expect("source TU results").push(res);
            });
        }
    });

    let mut outputs = Vec::new();
    for res in results.into_inner().expect("source TU results") {
        outputs.push(res?);
    }
    outputs.sort_by(|a, b| a.relpath.cmp(&b.relpath));

    let mut probes_map = BTreeMap::new();
    let mut dep_path_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut dep_path_table: Vec<String> = Vec::new();
    let mut source_dep_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut del_verified = Vec::new();
    let mut del_rows = Vec::new();
    let mut mem_proofs = Vec::new();
    let mut mem_rows = Vec::new();
    let mut declarations = Vec::new();
    let mut antt_project = AnTTProjectInput::new("source_tu_equations");
    let mut code = String::new();

    for out in &outputs {
        let before_del = del_verified.len();
        let before_mem = mem_proofs.len();
        for (id, decl) in &out.deleted {
            let (t, sc) = target_index[id];
            let excludes_call = contracts_frontend_cpp::deleted::contract_excludes_call(t);
            let decl_sha = canonical_json_sha256(decl)?;
            del_verified.push(json!({
                "target_id": id,
                "name": t.qualified_name,
                "owner": t.bind.owner,
                "declaration": decl,
                "contract_excludes_call": excludes_call,
                "contract_sha256": t.block_sha256,
                "sidecar_sha256": sc.sha256,
                "source_sha256": out.include.source_sha256,
            }));
            del_rows.push((
                t,
                sc,
                out.include.source_sha256.clone(),
                excludes_call,
                decl_sha,
            ));
        }
        for (id, member) in &out.members {
            let (t, sc) = target_index[id];
            let Some(eq) = member_equation(t, member) else {
                continue;
            };
            let index = mem_proofs.len();
            let theorem = format!("source_tu_equations.member_{index}");
            code.push_str(&eq.theorem(index));
            antt_project.show_theorem(&theorem);
            let pure_proj =
                matches!(member, Member::Getter(Read::Field(field)) if pure_projection(t, field));
            let constructor = out.constructors.get(id).filter(|c| {
                contracts_verify::members::constructor_contract(t, member, &eq, c)
            });
            let model = contracts_verify::members::field_model(t, member, &eq, None);
            let full_source = pure_proj
                || pure_source_contract(t, member, &eq)
                || constructor.is_some()
                || model.is_some();
            mem_proofs.push(json!({
                "target_id": id,
                "name": t.qualified_name,
                "owner": t.bind.owner,
                "contract_sha256": t.block_sha256,
                "sidecar_sha256": sc.sha256,
                "source_sha256": out.include.source_sha256,
                "member": member,
                "pure_projection": pure_proj,
                "pure_source_contract": full_source,
                "caller_precondition": crate::members::caller_precondition(t, full_source),
                "equation": eq,
                "theorem": theorem,
            }));
            if let Some(expansion) = model {
                mem_proofs[index]["field_model"] = json!(expansion);
            }
            if let Some(c) = constructor {
                mem_proofs[index]["complete_constructor"] = json!(c);
            }
            mem_rows.push((t, sc, out.include.source_sha256.clone(), theorem, full_source));
        }
        for (id, method) in &out.dispatch {
            let (target, sidecar) = target_index[id];
            declarations.push(crate::dispatch::Binding {
                target,
                sidecar,
                source_sha: &out.include.source_sha256,
                declaration: method,
            });
        }
        if del_verified.len() > before_del
            || mem_proofs.len() > before_mem
            || !out.dispatch.is_empty()
        {
            let indices = out
                .deps
                .keys()
                .map(|key| {
                    if let Some(&idx) = dep_path_to_idx.get(key) {
                        idx
                    } else {
                        let idx = dep_path_table.len();
                        dep_path_table.push(key.clone());
                        dep_path_to_idx.insert(key.clone(), idx);
                        idx
                    }
                })
                .collect();
            source_dep_indices.insert(out.relpath.clone(), indices);
            probes_map.insert(out.relpath.clone(), &out.include);
        }
    }

    if del_verified.is_empty() && mem_proofs.is_empty() && declarations.is_empty() {
        return Err(fail(format!(
            "no source TU targets verified in {profile}"
        )));
    }

    let del_premises = BTreeSet::from([
        "The translation-unit probe and Clang AST explicitlyDeleted attribute represent the bound declaration in this profile."
            .to_string(),
    ]);
    let mem_premises = BTreeSet::from([
        crate::members::MEMBER_EFFECTS.to_string(),
        "The translation-unit probe, Clang field identities and selected scalar/pointer translations represent the bound definition in this profile."
            .to_string(),
        "The selected definition applies. The equation covers neither an overriding body nor an unchecked template substitution."
            .to_string(),
        "Initialized scalar or pointer fields of a live object, or distinct writable fields during construction or setter execution, with no interference."
            .to_string(),
        "For cleanup only, the observed callee must release the represented resource without throwing, -1 denotes an empty handle and implicit member teardown preserves release."
            .to_string(),
        "For constructors and setters, written fields are distinct non-bitfields and all stored values fit; pointer values preserve identity without dereference."
            .to_string(),
        "Arithmetic, zero-comparisons and power-of-two bitmasks use the unsigned LP64 word width. Mathematical interpretations require no wraparound."
            .to_string(),
    ]);

    let inc_tree_sha = crate::exits::include_tree_sha256(root, &flags)?;
    let evidence = json!({
        "profile": profile,
        "compiler": compiler,
        "flags": flags,
        "include_tree_sha256": inc_tree_sha,
        "probes": probes_map,
        "dep_path_table": dep_path_table,
        "source_dep_indices": source_dep_indices,
        "deleted_targets": del_verified,
        "pure_virtual_declarations": declarations.iter().map(|d| d.record()).collect::<Vec<_>>(),
        "member_targets": mem_proofs,
        "deleted_premises": del_premises,
        "member_premises": mem_premises,
    });

    let antt_receipt = if !mem_proofs.is_empty() {
        antt_project.add_file(
            "src/Lib.antt",
            contracts_verify::members::source_text(&evidence, &code)?,
        );
        let receipt = AnTTRunner::discover()?.verify_project(&antt_project)?;
        receipt.verify_integrity()?;
        if receipt.verdict != DualKernelVerdict::Passed
            || receipt.tools.antt_sha256 != crate::ANTT_SHA256
            || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
            || receipt.dual_kernel.shown_theorems != antt_project.shown_theorems
            || receipt.dual_kernel.axioms_none_count != mem_proofs.len()
            || receipt.allow_axioms_used
            || receipt.allow_holes_used
        {
            return Err(fail(format!(
                "source TU equation proof failed: {:?}",
                receipt.elaboration
            )));
        }
        Some(serde_json::to_value(receipt)?)
    } else {
        None
    };

    let report = json!({
        "status": "conditional",
        "executable_outcome": "unproved",
        "whole_project_complete": false,
        "evidence": evidence,
        "antt_receipt": antt_receipt,
    });
    let receipt_sha256 = canonical_json_sha256(&report)?;

    for declaration in declarations {
        entries.push(declaration.evidence(root, profile, &receipt_sha256)?);
    }
    for (t, sc, src_sha, excludes_call, decl_sha) in del_rows {
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != src_sha
            || sha256_file(&strict_contained_path(contracts_root, &sc.relpath)?)? != sc.sha256
        {
            return Err(fail("source TU file or sidecar changed during verification"));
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
            source_sha256: src_sha,
            sidecar_sha256: sc.sha256.clone(),
            block_sha256: t.block_sha256.clone(),
            facts: BTreeMap::from([(
                Kind::Declaration,
                Fact {
                    receipt_sha256: receipt_sha256.clone(),
                    claims,
                    premises: del_premises.clone(),
                },
            )]),
        });
    }

    for (t, sc, src_sha, theorem, full_source) in mem_rows {
        if sha256_file(&strict_contained_path(root, &sc.source_relpath)?)? != src_sha
            || sha256_file(&strict_contained_path(contracts_root, &sc.relpath)?)? != sc.sha256
        {
            return Err(fail("source TU file or sidecar changed during verification"));
        }
        let mut premises = mem_premises.clone();
        if let Some(condition) = crate::members::caller_precondition(t, full_source) {
            premises.insert(format!("The caller must establish {condition} at entry."));
        }
        let fact = Fact {
            receipt_sha256: receipt_sha256.clone(),
            claims: BTreeSet::from([theorem]),
            premises,
        };
        let mut facts = BTreeMap::from([(Kind::MemberEquation, fact.clone())]);
        if full_source {
            facts.insert(Kind::SourceContract, fact);
        }
        entries.push(Evidence {
            profile_id: profile.to_owned(),
            target_id: t.bind.id.clone(),
            qualified_name: t.qualified_name.clone(),
            source_file: sc.source_relpath.clone(),
            source_sha256: src_sha,
            sidecar_sha256: sc.sha256.clone(),
            block_sha256: t.block_sha256.clone(),
            facts,
        });
    }

    Ok(report)
}

fn checked_probes(evidence: &Value) -> Result<&serde_json::Map<String, Value>, CppError> {
    let probes = evidence["probes"]
        .as_object()
        .ok_or_else(|| fail("missing source TU probes"))?;
    let mut files = BTreeSet::new();
    for kind in ["deleted_targets", "member_targets", "pure_virtual_declarations"] {
        for target in evidence[kind]
            .as_array()
            .ok_or_else(|| fail(format!("missing source TU {kind}")))?
        {
            let file = target["owner"]["file"]
                .as_str()
                .ok_or_else(|| fail("missing source TU owner"))?;
            let digest = target["source_sha256"]
                .as_str()
                .ok_or_else(|| fail("missing source TU digest"))?;
            if probes
                .get(file)
                .is_none_or(|probe| probe["source_sha256"] != digest)
            {
                return Err(fail(format!(
                    "missing or mismatched source TU probe for {file}"
                )));
            }
            files.insert(file);
        }
    }
    if files.is_empty() || files.len() != probes.len() {
        return Err(fail("source TU probe set differs from verified files"));
    }
    Ok(probes)
}

pub(crate) fn replay(
    root: &Path,
    project: &CppProjectConfig,
    batch: &crate::probes::Batch<'_>,
    report: &Value,
) -> Result<(), CppError> {
    let ev = &report["evidence"];
    if ev.is_null() {
        return Ok(());
    }
    let profile = batch.profile;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("source TU replay requires pinned Clang"));
    }
    if ev["flags"] != json!(batch.flags) {
        return Err(fail(format!(
            "source TU flags changed in {profile}, repeat extraction"
        )));
    }
    let flags = &batch.flags;
    crate::dispatch::replay(ev)?;
    let probes = checked_probes(ev)?;
    if let (Some(saved_tree), Some(dep_table_v), Some(dep_indices_v)) = (
        ev.get("include_tree_sha256").and_then(Value::as_str),
        ev.get("dep_path_table").and_then(Value::as_array),
        ev.get("source_dep_indices").and_then(Value::as_object),
    ) {
        let live_tree = crate::exits::include_tree_sha256(root, flags)?;
        if saved_tree != live_tree {
            return Err(fail(format!(
                "source TU include tree changed in {profile}, repeat extraction"
            )));
        }
        let dep_table: Vec<&str> = dep_table_v
            .iter()
            .map(|v| {
                v.as_str()
                    .ok_or_else(|| fail("invalid source TU dep_path_table entry"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        if probes.len() != dep_indices_v.len() {
            return Err(fail(format!(
                "source TU probes/dep_indices mismatch in {profile}"
            )));
        }
        let mut sha_cache: BTreeMap<String, String> = BTreeMap::new();
        for (rel, entry) in probes {
            let expected_probe = format!("#include \"{}\"\n", probe_relpath(project, rel));
            if entry["probe"].as_str() != Some(expected_probe.as_str())
                || entry["probe_inputs"]["probe_sha256"].as_str()
                    != Some(contracts_schema::sha256_bytes(expected_probe.as_bytes()).as_str())
            {
                return Err(fail(format!(
                    "source TU probe mismatch for {rel} in {profile}"
                )));
            }
            let live_src = match sha_cache.get(rel) {
                Some(sha) => sha.clone(),
                None => {
                    let sha = sha256_file(&strict_contained_path(root, rel)?)?;
                    sha_cache.insert(rel.clone(), sha.clone());
                    sha
                }
            };
            if entry["source_sha256"].as_str() != Some(live_src.as_str()) {
                return Err(fail(format!(
                    "source TU file changed for {rel} in {profile}, repeat extraction"
                )));
            }
            let indices = dep_indices_v
                .get(rel)
                .and_then(Value::as_array)
                .ok_or_else(|| fail(format!("missing source TU dep indices for {rel}")))?;
            let mut paths = Vec::with_capacity(indices.len());
            for idx_val in indices {
                let idx = idx_val
                    .as_u64()
                    .ok_or_else(|| fail("invalid source TU dep index"))? as usize;
                let key = *dep_table
                    .get(idx)
                    .ok_or_else(|| fail("out-of-bounds source TU dep index"))?;
                paths.push(key);
            }
            let expected_deps_sha = entry["probe_inputs"]["dependencies_sha256"]
                .as_str()
                .ok_or_else(|| fail(format!("missing source TU dependencies_sha256 for {rel}")))?;
            crate::exits::verify_dep_paths_replay(
                root,
                &paths,
                expected_deps_sha,
                &mut sha_cache,
                &format!("source TU {rel} in {profile}"),
            )?;
        }
        return Ok(());
    }
    let work: Vec<(&str, &Value)> = probes.iter().map(|(k, v)| (k.as_str(), v)).collect();
    let queue = Mutex::new(VecDeque::from(work));
    let err: Mutex<Option<CppError>> = Mutex::new(None);
    let worker_count = 4usize.min(
        std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1),
    );
    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| loop {
                if err.lock().expect("err lock").is_some() {
                    break;
                }
                let next = { queue.lock().expect("replay queue").pop_front() };
                let Some((rel, entry)) = next else {
                    break;
                };
                let check = || -> Result<(), CppError> {
                    let fresh = source_probe_inputs(root, project, &compiler, flags, rel)?;
                    if serde_json::to_value(fresh)? != *entry {
                        return Err(fail(format!(
                            "source TU inputs changed for {rel} in {profile}, repeat extraction"
                        )));
                    }
                    Ok(())
                };
                if let Err(e) = check() {
                    let mut slot = err.lock().expect("err lock");
                    if slot.is_none() {
                        *slot = Some(e);
                    }
                    break;
                }
            });
        }
    });
    if let Some(e) = err.into_inner().expect("err lock") {
        return Err(e);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_stale_or_invalid_owner_lines() {
        let lines = ["one".to_string(), "two".to_string()];
        assert_eq!(definition_lines(&lines, 2).unwrap(), &lines[1..]);
        for n in [0, 3, usize::MAX] {
            assert!(definition_lines(&lines, n).is_err());
        }
    }

    #[test]
    fn probes_must_cover_each_target_file_and_match_its_digest() {
        let report = json!({
            "pure_virtual_declarations":[{"owner":{"file":"b.cc"},"source_sha256":"second"}],
            "deleted_targets":[{"owner":{"file":"a.hh"},"source_sha256":"first"}],
            "member_targets":[{"owner":{"file":"b.cc"},"source_sha256":"second"}],
            "probes":{"a.hh":{"source_sha256":"first"}, "b.cc":{"source_sha256":"second"}}
        });
        checked_probes(&report).unwrap();
        let mut bad = report.clone();
        bad["pure_virtual_declarations"][0]["source_sha256"] = json!("wrong");
        assert!(checked_probes(&bad).is_err());
        bad = report.clone();
        bad.as_object_mut().unwrap().remove("pure_virtual_declarations");
        assert!(checked_probes(&bad).is_err());
        bad = report.clone();
        bad["probes"].as_object_mut().unwrap().remove("a.hh");
        assert!(checked_probes(&bad).is_err());
        bad = report.clone();
        bad["probes"]["b.cc"]["source_sha256"] = json!("first");
        assert!(checked_probes(&bad).is_err());
        bad = report;
        bad["deleted_targets"] = json!([]);
        assert!(checked_probes(&bad).is_err());
    }

    #[test]
    fn mixed_tu_ast_stream_extracts_deleted_and_members_in_single_pass() {
        let root = Path::new("/repo");
        let file = "src/mixed.cc";
        let abs_file = root.join(file).display().to_string();

        let sidecar_src = format!(
            r#"// generated
#pragma once
namespace cpp_contract_sidecars {{

//@ target demo::box::box(const box&)
//@ status ready
//@ bind {{"id":"clang:del1","canonical_signature":"void (const demo::box &)","owner":{{"file":"{file}","line":5,"column":3,"offset":100}},"ownership":"definition","qualifiers":{{"const":false,"static":false,"ref":"none","exception_specification":0}},"template_context":[],"template_parameters":[],"profiles":{{"c++23-dev":{{"signature":"void (const demo::box &)"}}}}}}
//@ requires false
//@ ensures false
//@ throws false
//@ modifies nothing
void del_contract();

//@ target demo::box::value() const
//@ status ready
//@ bind {{"id":"clang:mem1","canonical_signature":"int () const","owner":{{"file":"{file}","line":6,"column":7,"offset":200}},"ownership":"definition","qualifiers":{{"const":true,"static":false,"ref":"none","exception_specification":0}},"template_context":[],"template_parameters":[],"profiles":{{"c++23-dev":{{"signature":"int () const"}}}}}}
//@ pure
//@ requires true
//@ ensures result == self._v
//@ throws false
//@ modifies nothing
int mem_contract();

}}
"#
        );
        let sidecar = contracts_sidecar::parse_sidecar_str(
            "src/mixed.cc.contracts.hpp",
            &sidecar_src,
            Some(file),
        )
        .unwrap();
        let del_target = &sidecar.target_blocks[0];
        let mem_target = &sidecar.target_blocks[1];

        let ast_stream = format!(
            "{{\n  \"id\": \"0x1\",\n  \"kind\": \"CXXRecordDecl\",\n  \"name\": \"box\",\n  \"loc\": {{ \"file\": \"{abs_file}\", \"line\": 4, \"col\": 8, \"offset\": 50 }},\n  \"inner\": [\n    {{\n      \"id\": \"0x2\",\n      \"kind\": \"FieldDecl\",\n      \"name\": \"_v\",\n      \"type\": {{ \"qualType\": \"int\" }}\n    }},\n    {{\n      \"id\": \"0x3\",\n      \"kind\": \"CXXConstructorDecl\",\n      \"name\": \"box\",\n      \"explicitlyDeleted\": true,\n      \"type\": {{ \"qualType\": \"void (const box &)\" }},\n      \"loc\": {{ \"line\": 5, \"col\": 3, \"offset\": 100 }}\n    }},\n    {{\n      \"id\": \"0x4\",\n      \"kind\": \"CXXMethodDecl\",\n      \"name\": \"value\",\n      \"type\": {{ \"qualType\": \"int () const\" }},\n      \"loc\": {{ \"line\": 6, \"col\": 7, \"offset\": 200 }},\n      \"inner\": [\n        {{\n          \"id\": \"0x5\",\n          \"kind\": \"CompoundStmt\",\n          \"inner\": [\n            {{\n              \"id\": \"0x6\",\n              \"kind\": \"ReturnStmt\",\n              \"inner\": [\n                {{\n                  \"id\": \"0x7\",\n                  \"kind\": \"ImplicitCastExpr\",\n                  \"castKind\": \"LValueToRValue\",\n                  \"type\": {{ \"qualType\": \"int\" }},\n                  \"inner\": [\n                    {{\n                      \"id\": \"0x8\",\n                      \"kind\": \"MemberExpr\",\n                      \"name\": \"_v\",\n                      \"isArrow\": true,\n                      \"type\": {{ \"qualType\": \"const int\" }},\n                      \"referencedMemberDecl\": \"0x2\",\n                      \"inner\": [\n                        {{\n                          \"id\": \"0x9\",\n                          \"kind\": \"CXXThisExpr\",\n                          \"type\": {{ \"qualType\": \"const demo::box *\" }}\n                        }}\n                      ]\n                    }}\n                  ]\n                }}\n              ]\n            }}\n          ]\n        }}\n      ]\n    }}\n  ]\n}}\n"
        );

        let (deleted, batch) = extract_tu_ast_stream(
            root,
            std::io::Cursor::new(ast_stream.as_bytes()),
            &[del_target],
            &[mem_target],
        )
        .unwrap();

        let sep_deleted = contracts_frontend_cpp::deleted::extract_from_reader(
            root,
            std::io::Cursor::new(ast_stream.as_bytes()),
            &[del_target],
        )
        .unwrap();
        let sep_batch = contracts_frontend_cpp::members::extract_with_primary_methods(
            root,
            std::io::Cursor::new(ast_stream.as_bytes()),
            &[mem_target],
        )
        .unwrap();

        assert_eq!(deleted.len(), 1);
        assert_eq!(deleted, sep_deleted);
        assert_eq!(batch.members.len(), 1);
        assert_eq!(batch.members, sep_batch.members);
    }

    #[test]
    fn replay_detects_regenerated_protobuf_header() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        let mut project = CppProjectConfig::default();
        project.coverage.declared_profiles = vec!["c++23-dev".into()];
        project
            .probes
            .generated_build_dirs
            .push(crate::project::GeneratedBuildDirSpec {
                subdir: "gen/src".into(),
                required_files: vec!["proto/metrics2.pb.h".into()],
            });
        let proto = root.join("c++23-dev/gen/src/proto");
        std::fs::create_dir_all(&proto).unwrap();
        let header = proto.join("metrics2.pb.h");
        std::fs::write(&header, "struct Example {};").unwrap();
        let batch = crate::probes::Batch::new(&root, &project, "c++23-dev", Some(&root)).unwrap();
        let compiler = probe_compiler_identity(&discover_compiler("clang++").unwrap()).unwrap();
        let src = "#include <proto/metrics2.pb.h>\n";
        std::fs::write(root.join("test.cc"), src).unwrap();
        std::fs::write(root.join("other.cc"), src).unwrap();
        let inputs = source_probe_inputs(&root, &project, &compiler, &batch.flags, "test.cc").unwrap();
        let report = json!({"evidence":{
            "flags":batch.flags, "probes":{"test.cc":inputs}, "deleted_targets":[], "pure_virtual_declarations":[],
            "member_targets":[{"owner":{"file":"test.cc"},"source_sha256":inputs.source_sha256}]
        }});
        replay(&root, &project, &batch, &report).unwrap();
        let mut swapped = report.clone();
        swapped["evidence"]["probes"]["test.cc"] = json!(
            source_probe_inputs(&root, &project, &compiler, &batch.flags, "other.cc").unwrap()
        );
        assert!(replay(&root, &project, &batch, &swapped).is_err());
        std::fs::write(&header, "struct Example {}; // regenerated").unwrap();
        assert!(replay(&root, &project, &batch, &report).is_err());
    }
}
