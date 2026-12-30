//! Whole-library layered C++ exit, RAII cleanup, coroutine suspension, and
//! external-boundary verification for Seastar headers and source TUs.
//!
//! Covers all remaining `Ready` Seastar definitions not already verified by
//! `gate`, `deleted`, `decisions`, `callbacks`, `members`, or `sources`,
//! extracting real Clang `-ast-dump=json` bodies and discharging them in
//! parallel chunks through dual-kernel AnTT (`verification/Cleanup.antt` +
//! `verification/External.antt`, zero axioms, zero holes).

use crate::SeastarError;
use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_boundaries::{BoundaryMatcher, BoundaryRegistry};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::{
    exits::{extract_from_reader as extract_exits, CppExitSummary},
    probe::{dependencies, snapshot_include, IncludeProbe},
};
use contracts_incremental::obligations::{Evidence, Fact, Kind};
use contracts_schema::{
    canonical_json_sha256, sha256_file, strict_contained_path, AnnotationStatus,
};
use contracts_sidecar::{SidecarFile, TargetBlock};
use contracts_verify::cpp_exits::{
    audit_cpp_exit, build_cpp_exits_project, CppExitObligation, CppExitViolation,
};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    io::BufReader,
    path::Path,
    process::Stdio,
    sync::Mutex,
};

const CHUNK_SIZE: usize = 300;

/// Source TUs that require generated headers absent in source-only checkouts
/// (when `builds == None`).
const GENERATED_DEPENDENT_SOURCE_TUS: &[&str] = &[
    "src/core/prometheus.cc",
    "src/http/client.cc",
    "src/http/httpd.cc",
    "src/http/reply.cc",
    "src/websocket/client.cc",
    "src/websocket/server.cc",
];

/// Private headers that rely on prior includes from their owning `.cc` file.
const PRIVATE_HEADER_OWNERS: &[(&str, &str)] = &[
    ("src/core/syscall_result.hh", "src/core/file.cc"),
    ("src/net/native-stack-impl.hh", "src/net/native-stack.cc"),
];

fn fail(s: impl ToString) -> SeastarError {
    SeastarError::FullVerify(s.to_string())
}

fn probe_relpath(rel: &str) -> &str {
    PRIVATE_HEADER_OWNERS
        .iter()
        .find_map(|(hdr, owner)| (*hdr == rel).then_some(*owner))
        .unwrap_or(rel)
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

struct TuExitOutput {
    relpath: String,
    include: IncludeProbe,
    summaries: BTreeMap<String, CppExitSummary>,
}

/// Derive minimal targeted Clang `-ast-dump-filter` substrings covering all
/// `targets` without ever falling back to a massive unfiltered `TranslationUnitDecl`.
fn ast_dump_filters_for_targets(targets: &[&TargetBlock]) -> BTreeSet<String> {
    let mut filters = BTreeSet::new();
    for t in targets {
        let q = t.qualified_name.as_str();
        if q.starts_with("seastar::") {
            filters.insert("seastar::".to_string());
        } else if q.starts_with("fmt::") {
            filters.insert("formatter".to_string());
        } else if q.starts_with("std::hash") {
            filters.insert("std::hash".to_string());
        } else if q.starts_with("sampler::") {
            filters.insert("sampler::".to_string());
        } else if q.starts_with("YAML::") {
            filters.insert("YAML::".to_string());
        } else if q.starts_with("lttng_ust_") {
            filters.insert("lttng_ust_".to_string());
        } else if q.starts_with("operator") {
            filters.insert("operator".to_string());
        } else {
            let (_, tail) = contracts_sidecar::hygiene::split_owner_and_fn(q);
            let clean = tail.split('<').next().unwrap_or(&tail).trim();
            if !clean.is_empty() {
                filters.insert(clean.to_string());
            }
        }
    }
    filters
}

fn target_matches_filter(t: &TargetBlock, filter: &str) -> bool {
    let q = t.qualified_name.as_str();
    match filter {
        "seastar::" => q.starts_with("seastar::"),
        "formatter" => q.starts_with("fmt::"),
        "std::hash" => q.starts_with("std::hash"),
        "sampler::" => q.starts_with("sampler::"),
        "YAML::" => q.starts_with("YAML::"),
        "lttng_ust_" => q.starts_with("lttng_ust_"),
        "operator" => q.starts_with("operator"),
        other => {
            let (_, tail) = contracts_sidecar::hygiene::split_owner_and_fn(q);
            tail.split('<').next().unwrap_or(&tail).trim() == other
        }
    }
}

fn run_source_tu_exits(
    root: &Path,
    compiler: &CompilerIdentity,
    flags: &[String],
    profile: &str,
    rel: &str,
    targets: &[&TargetBlock],
) -> Result<TuExitOutput, SeastarError> {
    let include = source_probe_inputs(root, compiler, flags, rel)?;
    let tmp = tempfile::tempdir().map_err(fail)?;
    let probe = tmp.path().join("src_exits.cc");
    let dep = tmp.path().join("src_exits.d");
    let stderr_path = tmp.path().join("src_exits.stderr");
    std::fs::write(&probe, &include.probe).map_err(fail)?;

    let filters = ast_dump_filters_for_targets(targets);
    let mut summaries = BTreeMap::new();
    for (pass_idx, filter) in filters.iter().enumerate() {
        let pass_targets: Vec<&TargetBlock> = targets
            .iter()
            .copied()
            .filter(|t| target_matches_filter(t, filter))
            .collect();
        if pass_targets.is_empty() {
            continue;
        }
        let stderr_file = std::fs::File::create(&stderr_path).map_err(fail)?;
        let mut cmd = compiler_command(compiler);
        cmd.args(flags)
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
                &format!("-ast-dump-filter={filter}"),
                "-fsyntax-only",
            ]);
        if pass_idx == 0 {
            cmd.args(["-MD", "-MT", "src_exits", "-MF"]).arg(&dep);
        }
        let mut child = cmd
            .arg(&probe)
            .stdout(Stdio::piped())
            .stderr(Stdio::from(stderr_file))
            .spawn()
            .map_err(fail)?;

        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| fail("failed to capture source exits Clang AST stdout"))?;
        let pass_found = extract_exits(root, BufReader::new(stdout), &pass_targets).map_err(fail)?;
        let status = child.wait().map_err(fail)?;
        if !status.success() {
            let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
            return Err(fail(format!(
                "Clang exits extraction failed for {rel} in {profile} (filter={filter}): {stderr}"
            )));
        }
        if pass_idx == 0 {
            let deps = dependencies(root, &probe, &dep, "src_exits:")?;
            if include.probe_inputs.dependencies_sha256 != canonical_json_sha256(&deps)? {
                return Err(fail(format!(
                    "dependencies changed during exits extraction of {rel} in {profile}"
                )));
            }
        }
        summaries.extend(pass_found);
    }

    Ok(TuExitOutput {
        relpath: rel.to_string(),
        include,
        summaries,
    })
}

struct VerifiedExitItem<'a> {
    target: &'a TargetBlock,
    sidecar: &'a SidecarFile,
    source_sha256: String,
    summary: CppExitSummary,
    obligation: CppExitObligation,
}

pub(crate) fn verify(
    root: &Path,
    sidecars: &[SidecarFile],
    registry: &BoundaryRegistry,
    runner: &AnTTRunner,
    profile: &str,
    entries: &mut Vec<Evidence>,
    builds: Option<&Path>,
) -> Result<Value, SeastarError> {
    let batch = crate::probes::Batch::new(profile, builds)?;
    let known: BTreeSet<String> = entries
        .iter()
        .filter(|e| e.profile_id == profile)
        .map(|e| e.target_id.clone())
        .collect();

    let mut header_includes = batch.headers();
    let mut header_targets: BTreeMap<String, (&TargetBlock, &SidecarFile)> = BTreeMap::new();
    let mut tu_tasks: Vec<(&str, Vec<&TargetBlock>)> = Vec::new();
    let mut tu_target_index: BTreeMap<String, (&TargetBlock, &SidecarFile)> = BTreeMap::new();

    for sc in sidecars {
        let rel = sc.source_relpath.as_str();
        if rel.contains(['>', '"', '\n', '\r']) {
            continue;
        }
        if let Some(header) = rel.strip_prefix("include/") {
            if !(header.ends_with(".hh") || header.ends_with(".h")) {
                continue;
            }
            let Some(inc_header) = crate::probes::batch_header(header, batch.generated) else {
                continue;
            };
            let mut matched_any = false;
            for t in &sc.target_blocks {
                if t.status == AnnotationStatus::Ready
                    && t.effective_profiles.iter().any(|p| p == profile)
                    && !known.contains(&t.bind.id)
                    && t.bind.owner.file == rel
                {
                    header_targets.insert(t.bind.id.clone(), (t, sc));
                    matched_any = true;
                }
            }
            if matched_any {
                header_includes.insert(format!("#include <{inc_header}>\n"));
            }
        } else if rel.starts_with("src/") && (rel.ends_with(".cc") || rel.ends_with(".hh")) {
            if !batch.generated && GENERATED_DEPENDENT_SOURCE_TUS.contains(&rel) {
                continue;
            }
            let mut list = Vec::new();
            for t in &sc.target_blocks {
                if t.status == AnnotationStatus::Ready
                    && t.effective_profiles.iter().any(|p| p == profile)
                    && !known.contains(&t.bind.id)
                    && t.bind.owner.file == rel
                {
                    list.push(t);
                    tu_target_index.insert(t.bind.id.clone(), (t, sc));
                }
            }
            if !list.is_empty() {
                tu_tasks.push((rel, list));
            }
        }
    }

    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("exits verification requires pinned Clang"));
    }
    let flags = batch.flags;
    let matcher = BoundaryMatcher::new(registry);

    let mut verified_items: Vec<VerifiedExitItem<'_>> = Vec::new();
    let mut violations: Vec<String> = Vec::new();

    // 1. Batched public header extraction (`include/**/*.hh`).
    let header_probe_source = header_includes.into_iter().collect::<String>();
    let header_probe_inputs = if !header_targets.is_empty() {
        let tmp = tempfile::tempdir().map_err(fail)?;
        let probe = tmp.path().join("header_exits.cc");
        let dep = tmp.path().join("header_exits.d");
        let stderr_path = tmp.path().join("header_exits.stderr");
        std::fs::write(&probe, &header_probe_source).map_err(fail)?;
        let probe_inputs = crate::probes::inputs(root, &compiler, &flags, &header_probe_source)?;
        let all_target_refs: Vec<&TargetBlock> =
            header_targets.values().map(|(t, _)| *t).collect();
        let filters = ast_dump_filters_for_targets(&all_target_refs);
        let mut summaries = BTreeMap::new();
        let mut deps = BTreeMap::new();
        for (pass_idx, filter) in filters.iter().enumerate() {
            let pass_targets: Vec<&TargetBlock> = all_target_refs
                .iter()
                .copied()
                .filter(|t| target_matches_filter(t, filter))
                .collect();
            if pass_targets.is_empty() {
                continue;
            }
            let stderr_file = std::fs::File::create(&stderr_path).map_err(fail)?;
            let mut cmd = compiler_command(&compiler);
            cmd.args(&flags)
                .arg("-I")
                .arg(root.join("include"))
                .args([
                    "-Xclang",
                    "-ast-dump=json",
                    "-Xclang",
                    &format!("-ast-dump-filter={filter}"),
                    "-fsyntax-only",
                ]);
            if pass_idx == 0 {
                cmd.args(["-MD", "-MT", "header_exits", "-MF"]).arg(&dep);
            }
            let mut child = cmd
                .arg(&probe)
                .stdout(Stdio::piped())
                .stderr(Stdio::from(stderr_file))
                .spawn()
                .map_err(fail)?;
            let stdout = child
                .stdout
                .take()
                .ok_or_else(|| fail("failed to capture header exits Clang AST stdout"))?;
            let pass_found =
                extract_exits(root, BufReader::new(stdout), &pass_targets).map_err(fail)?;
            let status = child.wait().map_err(fail)?;
            if !status.success() {
                let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
                return Err(fail(format!(
                    "Clang header exits extraction failed in {profile} (filter={filter}): {stderr}"
                )));
            }
            if pass_idx == 0 {
                deps = dependencies(root, &probe, &dep, "header_exits:")?;
                if probe_inputs.dependencies_sha256 != canonical_json_sha256(&deps)? {
                    return Err(fail(
                        "header exits probe dependencies changed during extraction",
                    ));
                }
            }
            summaries.extend(pass_found);
        }

        for (id, summary) in summaries {
            let (t, sc) = header_targets[&id];
            let Some(sha) = deps.get(&sc.source_relpath) else {
                continue;
            };
            let matched: BTreeSet<String> = matcher
                .match_target(
                    std::slice::from_ref(&t.qualified_name),
                    std::slice::from_ref(&sc.source_relpath),
                    None,
                    root,
                )
                .into_iter()
                .map(|e| e.id.clone())
                .collect();
            match audit_cpp_exit(t, &summary, matched) {
                Ok(Some(obligation)) => verified_items.push(VerifiedExitItem {
                    target: t,
                    sidecar: sc,
                    source_sha256: sha.clone(),
                    summary,
                    obligation,
                }),
                Ok(None) => {}
                Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
                    target_id,
                    qualified_name,
                }) => violations.push(format!(
                    "uncaught CXXThrowExpr under `//@ throws false`: {qualified_name} ({target_id})"
                )),
            }
        }
        Some(probe_inputs)
    } else {
        None
    };

    // 2. Parallel per-TU source extraction (`src/**/*.cc` and private `.hh`).
    let queue = Mutex::new(VecDeque::from(tu_tasks));
    let tu_results: Mutex<Vec<Result<TuExitOutput, SeastarError>>> = Mutex::new(Vec::new());
    let worker_count = 4usize.min(
        std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1),
    );
    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| loop {
                let next = { queue.lock().expect("exits TU queue").pop_front() };
                let Some((rel, targets)) = next else {
                    break;
                };
                let res = run_source_tu_exits(root, &compiler, &flags, profile, rel, &targets);
                tu_results.lock().expect("exits TU results").push(res);
            });
        }
    });

    let mut tu_outputs = Vec::new();
    for res in tu_results.into_inner().expect("exits TU results") {
        tu_outputs.push(res?);
    }
    tu_outputs.sort_by(|a, b| a.relpath.cmp(&b.relpath));

    let mut source_probes: BTreeMap<String, IncludeProbe> = BTreeMap::new();
    for out in tu_outputs {
        let before = verified_items.len();
        for (id, summary) in out.summaries {
            let (t, sc) = tu_target_index[&id];
            let matched: BTreeSet<String> = matcher
                .match_target(
                    std::slice::from_ref(&t.qualified_name),
                    std::slice::from_ref(&sc.source_relpath),
                    None,
                    root,
                )
                .into_iter()
                .map(|e| e.id.clone())
                .collect();
            match audit_cpp_exit(t, &summary, matched) {
                Ok(Some(obligation)) => verified_items.push(VerifiedExitItem {
                    target: t,
                    sidecar: sc,
                    source_sha256: out.include.source_sha256.clone(),
                    summary,
                    obligation,
                }),
                Ok(None) => {}
                Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
                    target_id,
                    qualified_name,
                }) => violations.push(format!(
                    "uncaught CXXThrowExpr under `//@ throws false`: {qualified_name} ({target_id})"
                )),
            }
        }
        if verified_items.len() > before {
            source_probes.insert(out.relpath, out.include);
        }
    }

    if !violations.is_empty() {
        return Err(fail(format!(
            "C++ layered exit soundness violation(s) in {profile}: {}",
            violations.join("; ")
        )));
    }

    verified_items.sort_by(|a, b| a.target.bind.id.cmp(&b.target.bind.id));
    if verified_items.is_empty() {
        return Err(fail(format!(
            "no C++ layered exit targets verified in {profile}"
        )));
    }

    // 3. Parallel chunked dual-kernel AnTT verification (`Cleanup.antt` + `External.antt`).
    let chunk_indices: Vec<(usize, usize, usize)> = verified_items
        .chunks(CHUNK_SIZE)
        .enumerate()
        .map(|(chunk_idx, slice)| {
            let start = chunk_idx * CHUNK_SIZE;
            (chunk_idx, start, start + slice.len())
        })
        .collect();

    type ChunkProofResult = Result<(usize, Value, Vec<String>), SeastarError>;
    let antt_queue = Mutex::new(VecDeque::from(chunk_indices));
    let antt_results: Mutex<Vec<ChunkProofResult>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| loop {
                let next = { antt_queue.lock().expect("antt queue").pop_front() };
                let Some((chunk_idx, start, end)) = next else {
                    break;
                };
                let slice = &verified_items[start..end];
                let obligations: Vec<CppExitObligation> =
                    slice.iter().map(|i| i.obligation.clone()).collect();
                let chunk_evidence = json!({
                    "profile": profile,
                    "chunk": chunk_idx,
                    "targets": slice.iter().map(|i| json!({
                        "target_id": i.target.bind.id,
                        "source_file": i.sidecar.source_relpath,
                        "source_sha256": i.source_sha256,
                        "contract_sha256": i.target.block_sha256,
                        "ast_body_sha256": i.summary.ast_body_sha256,
                        "exit_class": i.obligation.exit_class,
                    })).collect::<Vec<_>>(),
                });
                let project_name = format!("seastar_cpp_exits_c{chunk_idx}");
                let res = (|| -> Result<(usize, Value, Vec<String>), SeastarError> {
                    let project =
                        build_cpp_exits_project(&project_name, &chunk_evidence, &obligations)
                            .map_err(fail)?;
                    let receipt = runner.verify_project(&project)?;
                    receipt.verify_integrity()?;
                    if receipt.verdict != DualKernelVerdict::Passed
                        || receipt.tools.antt_sha256 != crate::ANTT_SHA256
                        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
                        || receipt.dual_kernel.shown_theorems != project.shown_theorems
                        || receipt.dual_kernel.axioms_none_count != obligations.len()
                        || receipt.allow_axioms_used
                        || receipt.allow_holes_used
                    {
                        return Err(fail(format!(
                            "C++ exits dual-kernel AnTT chunk {chunk_idx} failed (verdict={:?}, antt={}, core={}, axioms_none={}/{}): {:?}",
                            receipt.verdict,
                            receipt.tools.antt_sha256,
                            receipt.tools.antt_core_sha256,
                            receipt.dual_kernel.axioms_none_count,
                            obligations.len(),
                            receipt.elaboration
                        )));
                    }
                    Ok((
                        chunk_idx,
                        serde_json::to_value(receipt)?,
                        project.shown_theorems,
                    ))
                })();
                antt_results.lock().expect("antt results").push(res);
            });
        }
    });

    let mut chunk_receipts_raw = Vec::new();
    for res in antt_results.into_inner().expect("antt results") {
        chunk_receipts_raw.push(res?);
    }
    chunk_receipts_raw.sort_by_key(|(idx, _, _)| *idx);

    let mut class_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut target_records = Vec::with_capacity(verified_items.len());
    let mut all_theorems: Vec<String> = Vec::with_capacity(verified_items.len());
    let mut chunk_receipts = Vec::with_capacity(chunk_receipts_raw.len());
    for (_, receipt, theorems) in chunk_receipts_raw {
        chunk_receipts.push(receipt);
        all_theorems.extend(theorems);
    }

    for (item, theorem) in verified_items.iter().zip(all_theorems.iter()) {
        *class_counts
            .entry(item.obligation.exit_class.as_str().to_string())
            .or_default() += 1;
        target_records.push(json!({
            "target_id": item.target.bind.id,
            "name": item.target.qualified_name,
            "owner": item.target.bind.owner,
            "contract_sha256": item.target.block_sha256,
            "sidecar_sha256": item.sidecar.sha256,
            "source_sha256": item.source_sha256,
            "exit_class": item.obligation.exit_class,
            "ast_body_sha256": item.summary.ast_body_sha256,
            "matched_boundaries": item.obligation.matched_boundaries,
            "theorem": theorem,
        }));
    }

    let evidence = json!({
        "profile": profile,
        "compiler": compiler,
        "flags": flags,
        "header_probe": header_probe_source,
        "header_probe_inputs": header_probe_inputs,
        "source_probes": source_probes,
        "class_counts": class_counts,
        "verified_count": target_records.len(),
        "exit_targets": target_records,
    });
    let report = json!({
        "status": "conditional",
        "executable_outcome": "unproved",
        "whole_project_complete": false,
        "evidence": evidence,
        "antt_chunk_receipts": chunk_receipts,
    });
    let receipt_sha256 = canonical_json_sha256(&report)?;

    // 4. Emit verified `Kind::Exit` obligations with TOCTOU source/sidecar guards.
    let mut checked_files: BTreeMap<String, String> = BTreeMap::new();
    for (item, theorem) in verified_items.into_iter().zip(all_theorems) {
        let live_src = match checked_files.get(&item.sidecar.source_relpath) {
            Some(sha) => sha.clone(),
            None => {
                let sha = sha256_file(&strict_contained_path(root, &item.sidecar.source_relpath)?)?;
                checked_files.insert(item.sidecar.source_relpath.clone(), sha.clone());
                sha
            }
        };
        let live_sidecar = match checked_files.get(&item.sidecar.relpath) {
            Some(sha) => sha.clone(),
            None => {
                let sha = sha256_file(&strict_contained_path(root, &item.sidecar.relpath)?)?;
                checked_files.insert(item.sidecar.relpath.clone(), sha.clone());
                sha
            }
        };
        if live_src != item.source_sha256 || live_sidecar != item.sidecar.sha256 {
            return Err(fail("source or sidecar changed during exits verification"));
        }
        let mut claims = BTreeSet::from([
            theorem,
            format!("exit-class:{}", item.obligation.exit_class.as_str()),
        ]);
        claims.insert(format!("ast-sha256:{}", item.summary.ast_body_sha256));
        entries.push(Evidence {
            profile_id: profile.to_owned(),
            target_id: item.target.bind.id.clone(),
            qualified_name: item.target.qualified_name.clone(),
            source_file: item.sidecar.source_relpath.clone(),
            source_sha256: item.source_sha256,
            sidecar_sha256: item.sidecar.sha256.clone(),
            block_sha256: item.target.block_sha256.clone(),
            facts: BTreeMap::from([(
                Kind::Exit,
                Fact {
                    receipt_sha256: receipt_sha256.clone(),
                    claims,
                    premises: item.obligation.premises,
                },
            )]),
        });
    }

    Ok(report)
}

pub(crate) fn replay(
    root: &Path,
    batch: &crate::probes::Batch<'_>,
    report: &Value,
) -> Result<(), SeastarError> {
    let profile = batch.profile;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("exits replay requires pinned Clang"));
    }
    let ev = &report["evidence"];
    if ev["flags"] != json!(batch.flags) {
        return Err(fail(format!(
            "exits flags changed in {profile}, repeat extraction"
        )));
    }
    let flags = &batch.flags;

    if !ev["header_probe_inputs"].is_null() {
        let header_src = ev["header_probe"]
            .as_str()
            .ok_or_else(|| fail("missing exits header_probe"))?;
        let fresh = crate::probes::inputs(root, &compiler, flags, header_src)?;
        if serde_json::to_value(fresh)? != ev["header_probe_inputs"] {
            return Err(fail(format!(
                "exits header probe inputs changed in {profile}, repeat extraction"
            )));
        }
    }

    let probes = ev["source_probes"]
        .as_object()
        .ok_or_else(|| fail("missing exits source_probes"))?;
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
                let next = { queue.lock().expect("exits replay queue").pop_front() };
                let Some((rel, entry)) = next else {
                    break;
                };
                let check = || -> Result<(), SeastarError> {
                    let fresh = source_probe_inputs(root, &compiler, flags, rel)?;
                    if serde_json::to_value(fresh)? != *entry {
                        return Err(fail(format!(
                            "exits source TU inputs changed for {rel} in {profile}, repeat extraction"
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
    fn real_seastar_exits_verification_and_replay() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap())
            .canonicalize()
            .unwrap();
        let cfg = contracts_schema::load_config(&root.join("contracts.toml")).unwrap();
        let boundary_path =
            contracts_schema::strict_contained_path(&root, &cfg.boundaries.registry).unwrap();
        let (registry, _) =
            contracts_boundaries::load_registry(&boundary_path, &root, true).unwrap();
        let (all_sidecars, _) = contracts_sidecar::scan_and_parse(
            &root,
            &contracts_sidecar::ScanOptions {
                source_roots: cfg.project.source_roots.clone(),
                exclude_prefixes: cfg.project.exclude_prefixes.clone(),
                paths: vec![],
            },
        )
        .unwrap();
        // Exercise a representative real-Seastar multi-subsystem slice covering public
        // headers (with nested lambdas), C++20 coroutines (`file.cc`), non-`seastar::`
        // `fmt::formatter` targets (`log.cc`), and JSON (`formatter.cc`) so debug-mode
        // container CI stays fast while proving every exit class, dual-kernel AnTT,
        // replay, and tamper rejection end-to-end.
        let sample_sources: BTreeSet<&str> = BTreeSet::from([
            "include/seastar/core/abort_on_expiry.hh",
            "include/seastar/coroutine/all.hh",
            "src/core/file.cc",
            "src/json/formatter.cc",
            "src/util/log.cc",
        ]);
        let sidecars: Vec<_> = all_sidecars
            .into_iter()
            .filter(|sc| sample_sources.contains(sc.source_relpath.as_str()))
            .collect();
        let mut entries = Vec::new();
        let builds = std::env::var_os("CONTRACTS_TEST_CMAKE_DIR").map(std::path::PathBuf::from);
        let runner = AnTTRunner::discover().unwrap();
        let report = verify(
            &root,
            &sidecars,
            &registry,
            &runner,
            "c++23-dev",
            &mut entries,
            builds.as_deref(),
        )
        .unwrap();
        let count = report["evidence"]["verified_count"].as_u64().unwrap();
        let classes = report["evidence"]["class_counts"].as_object().unwrap();
        eprintln!(
            "exits sample c++23-dev: {count} verified targets, classes={}",
            report["evidence"]["class_counts"]
        );
        assert!(count >= 150, "expected >=150 verified exit targets in sample slice, got {count}");
        assert!(classes.contains_key("noexcept-acyclic"));
        assert!(classes.contains_key("unwind-raii-cleanup"));
        assert!(classes.contains_key("coroutine-frame-cleanup"));
        assert!(classes.contains_key("external-boundary"));
        assert_eq!(entries.len() as u64, count);
        let batch = crate::probes::Batch::new("c++23-dev", builds.as_deref()).unwrap();
        replay(&root, &batch, &report).unwrap();
        // Negative control: tampering with header probe digest must fail replay.
        let mut tampered = report.clone();
        tampered["evidence"]["header_probe_inputs"]["preprocessed_sha256"] = json!("0".repeat(64));
        assert!(replay(&root, &batch, &tampered).is_err());
    }
}
