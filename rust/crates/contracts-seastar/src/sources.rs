//! Source-linked verification of Seastar C++ implementation files and private headers.
//!
//! Each candidate translation unit is parsed independently with the pinned
//! Clang profile flags (`-I <root> -I <root>/include -I <root>/src`), streaming
//! its AST into the existing `deleted` and `members` extractors. All extracted
//! member/function equations for a profile are discharged together in a single
//! dual-kernel AnTT project (`antt` + `antt-core`, zero axioms/holes). Every
//! parsed translation unit binds its `ProbeInputs` (source, preprocessed
//! expansion, and full header dependency closure) and is rechecked on replay.

use crate::SeastarError;
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::{
    deleted::{extract_from_reader as extract_deleted, DeletedDeclaration},
    members::{extract_with_primary_methods as extract_members, Member, PureVirtual, Read},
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
    io::BufReader,
    path::Path,
    process::Stdio,
    sync::Mutex,
};

fn fail(s: impl ToString) -> SeastarError {
    SeastarError::FullVerify(s.to_string())
}

const GENERATED_DEPENDENT_SOURCE_TUS: &[&str] = &[
    "src/core/prometheus.cc",
    "src/http/client.cc",
    "src/http/httpd.cc",
    "src/http/reply.cc",
    "src/websocket/client.cc",
    "src/websocket/server.cc",
];

// Private headers that rely on prior includes from their owning `.cc` file and
// cannot be probed standalone via `#include "<rel>"`; probe them via their
// owning translation unit while still pinning the private header's digest.
const PRIVATE_HEADER_OWNERS: &[(&str, &str)] = &[
    ("src/core/syscall_result.hh", "src/core/file.cc"),
    ("src/net/native-stack-impl.hh", "src/net/native-stack.cc"),
];

fn probe_relpath(rel: &str) -> &str {
    PRIVATE_HEADER_OWNERS
        .iter()
        .find_map(|(hdr, owner)| (*hdr == rel).then_some(*owner))
        .unwrap_or(rel)
}

pub(crate) fn definition_lines(lines: &[String], line: usize) -> Result<&[String], SeastarError> {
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
    compiler: &CompilerIdentity,
    flags: &[String],
    rel: &str,
) -> Result<IncludeProbe, SeastarError> {
    let mut cmd = compiler_command(compiler);
    cmd.args(flags)
        .arg("-I")
        .arg(root)
        .arg("-I")
        .arg(root.join("include"))
        .arg("-I")
        .arg(root.join("src"));
    Ok(snapshot_include(root, &mut cmd, rel, probe_relpath(rel))?)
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

fn run_tu(
    root: &Path,
    compiler: &CompilerIdentity,
    flags: &[String],
    profile: &str,
    task: TuTask<'_>,
) -> Result<TuOutput, SeastarError> {
    let rel = &task.sc.source_relpath;
    let include = source_probe_inputs(root, compiler, flags, rel)?;

    let tmp = tempfile::tempdir().map_err(fail)?;
    let run_ast = |tag: &str,
                   consume: &mut dyn FnMut(std::process::ChildStdout) -> Result<(), SeastarError>|
     -> Result<_, SeastarError> {
        let probe = tmp.path().join(format!("{tag}.cc"));
        let dep = tmp.path().join(format!("{tag}.d"));
        let stderr_path = tmp.path().join(format!("{tag}.stderr"));
        std::fs::write(&probe, &include.probe).map_err(fail)?;
        let stderr_file = std::fs::File::create(&stderr_path).map_err(fail)?;
        let mut child = compiler_command(compiler)
            .args(flags)
            .arg("-I")
            .arg(root)
            .arg("-I")
            .arg(root.join("include"))
            .arg("-I")
            .arg(root.join("src"))
            .args([
                "-Xclang",
                "-ast-dump=json",
                "-Xclang",
                "-ast-dump-filter=seastar::",
                "-fsyntax-only",
                "-MD",
                "-MT",
                tag,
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
            .ok_or_else(|| fail("failed to capture source TU Clang AST stdout"))?;
        let extraction = consume(stdout);
        let status = child.wait().map_err(fail)?;
        extraction?;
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
        Ok((probe, deps))
    };

    let mut deleted = BTreeMap::new();
    let mut batch = contracts_frontend_cpp::members::MemberBatch::default();
    let mut tu_deps = BTreeMap::new();

    if !task.del_targets.is_empty() {
        let (_, deps) = run_ast("src_del", &mut |stdout| {
            deleted = extract_deleted(root, BufReader::new(stdout), &task.del_targets)?;
            Ok(())
        })?;
        tu_deps = deps;
    }
    if !task.mem_targets.is_empty() {
        let (probe, deps) = run_ast("src_mem", &mut |stdout| {
            batch = extract_members(root, BufReader::new(stdout), &task.mem_targets)
                .map_err(fail)?;
            Ok(())
        })?;
        crate::dispatch::resolve(&mut batch, root, &probe, profile, flags, &["", "include", "src"], &deps)?;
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

    let mut tasks = Vec::new();
    let mut target_index: BTreeMap<String, (&TargetBlock, &SidecarFile)> = BTreeMap::new();
    for sc in sidecars {
        let rel = &sc.source_relpath;
        if !rel.starts_with("src/")
            || !(rel.ends_with(".cc") || rel.ends_with(".hh"))
            || rel.contains(['"', '\n', '\r'])
            || (!batch.generated && GENERATED_DEPENDENT_SOURCE_TUS.contains(&rel.as_str()))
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

    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("source TU verification requires pinned Clang"));
    }
    let flags = batch.flags;

    let queue = Mutex::new(VecDeque::from(tasks));
    let results: Mutex<Vec<Result<TuOutput, SeastarError>>> = Mutex::new(Vec::new());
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
                let res = run_tu(root, &compiler, &flags, profile, task);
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
    let mut project = AnTTProjectInput::new("source_tu_equations");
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
            del_rows.push((t, sc, out.include.source_sha256.clone(), excludes_call, decl_sha));
        }
        for (id, member) in &out.members {
            let (t, sc) = target_index[id];
            let Some(eq) = member_equation(t, member) else {
                continue;
            };
            let index = mem_proofs.len();
            let theorem = format!("source_tu_equations.member_{index}");
            code.push_str(&eq.theorem(index));
            project.show_theorem(&theorem);
            let pure_proj = matches!(member, Member::Getter(Read::Field(field)) if pure_projection(t, field));
            let constructor = out.constructors.get(id).filter(|c| {
                contracts_verify::members::constructor_contract(t, member, &eq, c)
            });
            let model = contracts_verify::members::field_model(t, member, &eq, None);
            let full_source = pure_proj || pure_source_contract(t, member, &eq)
                || constructor.is_some() || model.is_some();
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
        if del_verified.len() > before_del || mem_proofs.len() > before_mem || !out.dispatch.is_empty() {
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
            || sha256_file(&strict_contained_path(root, &sc.relpath)?)? != sc.sha256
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
            || sha256_file(&strict_contained_path(root, &sc.relpath)?)? != sc.sha256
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

// Replay exactly the files that supplied the selected declarations and
// equations, even when the probe itself includes a different file.
fn checked_probes(evidence: &Value) -> Result<&serde_json::Map<String, Value>, SeastarError> {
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
            if probes.get(file).is_none_or(|probe| probe["source_sha256"] != digest) {
                return Err(fail(format!("missing or mismatched source TU probe for {file}")));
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
    batch: &crate::probes::Batch<'_>,
    report: &Value,
) -> Result<(), SeastarError> {
    let profile = batch.profile;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("source TU replay requires pinned Clang"));
    }
    let ev = &report["evidence"];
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
            .map(|v| v.as_str().ok_or_else(|| fail("invalid source TU dep_path_table entry")))
            .collect::<Result<Vec<_>, _>>()?;
        if probes.len() != dep_indices_v.len() {
            return Err(fail(format!(
                "source TU probes/dep_indices mismatch in {profile}"
            )));
        }
        let mut sha_cache: BTreeMap<String, String> = BTreeMap::new();
        for (rel, entry) in probes {
            let expected_probe = format!("#include \"{}\"\n", probe_relpath(rel));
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
    let err: Mutex<Option<SeastarError>> = Mutex::new(None);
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
                let check = || -> Result<(), SeastarError> {
                    let fresh = source_probe_inputs(root, &compiler, flags, rel)?;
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
    fn replay_detects_regenerated_protobuf_header() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        let generated = root.join("c++23-dev/gen");
        let http = generated.join("include/seastar/http");
        std::fs::create_dir_all(&http).unwrap();
        for name in ["chunk_parsers", "request_parser", "response_parser"] {
            std::fs::write(http.join(format!("{name}.hh")), "").unwrap();
        }
        let proto = generated.join("src/proto");
        std::fs::create_dir_all(&proto).unwrap();
        let header = proto.join("metrics2.pb.h");
        std::fs::write(&header, "struct Example {};").unwrap();
        let batch = crate::probes::Batch::new("c++23-dev", Some(&root)).unwrap();
        let compiler = probe_compiler_identity(&discover_compiler("clang++").unwrap()).unwrap();
        let src = "#include <proto/metrics2.pb.h>\n";
        std::fs::write(root.join("test.cc"), src).unwrap();
        std::fs::write(root.join("other.cc"), src).unwrap();
        let inputs = source_probe_inputs(&root, &compiler, &batch.flags, "test.cc").unwrap();
        let report = json!({"evidence":{
            "flags":batch.flags, "probes":{"test.cc":inputs}, "deleted_targets":[], "pure_virtual_declarations":[],
            "member_targets":[{"owner":{"file":"test.cc"},"source_sha256":inputs.source_sha256}]
        }});
        replay(&root, &batch, &report).unwrap();
        // A complete, internally consistent snapshot from another owner is still wrong.
        let mut swapped = report.clone();
        swapped["evidence"]["probes"]["test.cc"] = json!(
            source_probe_inputs(&root, &compiler, &batch.flags, "other.cc").unwrap()
        );
        assert!(replay(&root, &batch, &swapped).is_err());
        // Even an edit that vanishes from the expanded source changes the closure.
        std::fs::write(&header, "struct Example {}; // regenerated").unwrap();
        assert!(replay(&root, &batch, &report).is_err());
    }

    #[test]
    fn real_source_tu_verification_and_replay() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap())
            .canonicalize()
            .unwrap();
        let (sidecars, _) = contracts_sidecar::scan_and_parse(
            &root,
            &contracts_sidecar::ScanOptions {
                source_roots: vec!["src".into()],
                exclude_prefixes: vec![],
                paths: vec![],
            },
        )
        .unwrap();
        let mut entries = Vec::new();
        let builds = std::env::var_os("CONTRACTS_TEST_CMAKE_DIR").map(std::path::PathBuf::from);
        let report = verify(&root, &sidecars, "c++23-dev", &mut entries, builds.as_deref()).unwrap();
        let del_n = report["evidence"]["deleted_targets"]
            .as_array()
            .unwrap()
            .len();
        let mem_n = report["evidence"]["member_targets"]
            .as_array()
            .unwrap()
            .len();
        eprintln!(
            "source TUs c++23-dev: {del_n} deleted declarations, {mem_n} member equations, {} total entries",
            entries.len()
        );
        let deleted = report["evidence"]["deleted_targets"].as_array().unwrap();
        assert!(del_n >= 16, "missing deleted declarations, got {del_n}");
        assert_eq!(deleted.iter().filter(|t| t["owner"]["file"] == "src/core/file-impl.hh").count(), 2);
        if builds.is_some() {
            assert_eq!(deleted.iter().filter(|t| t["owner"]["file"] == "src/core/prometheus.cc").count(), 7);
        }
        assert!(mem_n >= 1, "expected >=1 .cc member equations, got {mem_n}");
        crate::dispatch::check_entries(&entries, &report["evidence"], del_n + mem_n);
        let batch = crate::probes::Batch::new("c++23-dev", builds.as_deref()).unwrap();
        replay(&root, &batch, &report).unwrap();
        // Negative control: altering a saved probe input digest must fail replay.
        let mut tampered = report.clone();
        let first_key = tampered["evidence"]["probes"]
            .as_object()
            .unwrap()
            .keys()
            .next()
            .unwrap()
            .clone();
        tampered["evidence"]["probes"][&first_key]["probe_inputs"]["dependencies_sha256"] =
            json!("0".repeat(64));
        assert!(replay(&root, &batch, &tampered).is_err());
    }
}
