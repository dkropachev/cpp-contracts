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
use contracts_incremental::obligations::{
    DeclarationKind, DeclarationWitness, Evidence, Fact, Kind,
};
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, sha256_bytes, sha256_file, strict_contained_path,
    AnnotationStatus,
};
use contracts_sidecar::{SidecarFile, TargetBlock};
use contracts_verify::{
    closure::{compute_acyclic_closure, CallGraphNode},
    cpp_exits::{
        audit_cpp_exit, build_cpp_declarations_project, build_cpp_exits_project,
        CppDeclarationHygieneKind, CppDeclarationHygieneObligation, CppExitObligation,
        CppExitViolation,
    },
    cpp_progress::{
        build_cpp_progress_project, classify_cpp_progress, CppProgressObligation, CppProgressTier,
    },
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    io::BufReader,
    path::Path,
    process::Stdio,
    sync::Mutex,
};

const CHUNK_SIZE: usize = 300;

/// Hash the canonical JSON array in theorem order without retaining its records.
struct ExitTargetDigest {
    digest: Sha256,
    count: usize,
}

impl ExitTargetDigest {
    fn new() -> Self {
        Self {
            digest: Sha256::new_with_prefix(b"["),
            count: 0,
        }
    }

    fn push(&mut self, mut record: Value) -> Result<(), contracts_schema::SchemaError> {
        if self.count != 0 {
            self.digest.update(b",");
        }
        record.sort_all_objects();
        serde_json::to_writer(&mut self.digest, &record)?;
        self.count += 1;
        Ok(())
    }

    fn finish(mut self) -> (usize, String) {
        self.digest.update(b"]");
        (self.count, format!("{:x}", self.digest.finalize()))
    }
}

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
    deps: BTreeMap<String, String>,
    summaries: BTreeMap<String, CppExitSummary>,
}

/// Hash the sorted directory tree of all project & generated include directories
/// (`root/include`, `root/src`, and any `-idirafter <dir>` in `flags`) so replay
/// catches any added, removed, or shadowing header file in O(files) without
/// re-invoking Clang on 100+ individual translation units.
fn include_tree_sha256(root: &Path, flags: &[String]) -> Result<String, SeastarError> {
    let mut roots = vec![root.join("include"), root.join("src")];
    let mut it = flags.iter();
    while let Some(arg) = it.next() {
        if arg == "-idirafter" {
            if let Some(dir) = it.next() {
                roots.push(std::path::PathBuf::from(dir));
            }
        }
    }
    let mut entries = Vec::new();
    for base in roots {
        if !base.exists() {
            continue;
        }
        let mut stack = vec![base.clone()];
        while let Some(dir) = stack.pop() {
            let mut children = Vec::new();
            for entry in std::fs::read_dir(&dir).map_err(fail)? {
                let entry = entry.map_err(fail)?;
                children.push(entry.path());
            }
            children.sort();
            for path in children {
                let rel = path
                    .strip_prefix(root)
                    .unwrap_or(&path)
                    .display()
                    .to_string();
                let meta = std::fs::symlink_metadata(&path).map_err(fail)?;
                if meta.is_dir() {
                    entries.push(format!("d:{rel}"));
                    stack.push(path);
                } else {
                    entries.push(format!("f:{rel}"));
                }
            }
        }
    }
    entries.sort();
    Ok(canonical_json_sha256(&entries)?)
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
    let mut tu_deps = BTreeMap::new();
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
            tu_deps = deps;
        }
        summaries.extend(pass_found);
    }

    Ok(TuExitOutput {
        relpath: rel.to_string(),
        include,
        deps: tu_deps,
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

struct VerifiedDeclItem<'a> {
    target: &'a TargetBlock,
    sidecar: &'a SidecarFile,
    source_sha256: String,
    summary: CppExitSummary,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify(
    root: &Path,
    sidecars: &[SidecarFile],
    registry: &BoundaryRegistry,
    runner: &AnTTRunner,
    profile: &str,
    entries: &mut Vec<Evidence>,
    declaration_witnesses: &mut Vec<DeclarationWitness>,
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
    let mut decl_items: Vec<VerifiedDeclItem<'_>> = Vec::new();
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
                Ok(None) => decl_items.push(VerifiedDeclItem {
                    target: t,
                    sidecar: sc,
                    source_sha256: sha.clone(),
                    summary,
                }),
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
    let mut dep_path_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut dep_path_table: Vec<String> = Vec::new();
    let mut source_dep_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for out in tu_outputs {
        let before = verified_items.len();
        let before_decl = decl_items.len();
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
                Ok(None) => decl_items.push(VerifiedDeclItem {
                    target: t,
                    sidecar: sc,
                    source_sha256: out.include.source_sha256.clone(),
                    summary,
                }),
                Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
                    target_id,
                    qualified_name,
                }) => violations.push(format!(
                    "uncaught CXXThrowExpr under `//@ throws false`: {qualified_name} ({target_id})"
                )),
            }
        }
        if verified_items.len() > before || decl_items.len() > before_decl {
            let indices = out
                .deps
                .into_keys()
                .map(|key| {
                    if let Some(&idx) = dep_path_to_idx.get(&key) {
                        idx
                    } else {
                        let idx = dep_path_table.len();
                        dep_path_table.push(key.clone());
                        dep_path_to_idx.insert(key, idx);
                        idx
                    }
                })
                .collect();
            source_dep_indices.insert(out.relpath.clone(), indices);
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
    let mut all_theorems: Vec<String> = Vec::with_capacity(verified_items.len());
    let mut chunk_receipts = Vec::with_capacity(chunk_receipts_raw.len());
    for (_, receipt, theorems) in chunk_receipts_raw {
        chunk_receipts.push(receipt);
        all_theorems.extend(theorems);
    }

    // 3b. Interprocedural Tarjan SCC + bottom-up acyclic closure across verified targets.
    // Over-approximate bare callee names across ALL sidecar targets in `profile` so that
    // closure is strictly sound (never misses a recursive cycle or unverified overload).
    let mut name_to_ids: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for sc in sidecars {
        for t in &sc.target_blocks {
            if t.effective_profiles.iter().any(|p| p == profile) {
                let (_, tail) =
                    contracts_sidecar::hygiene::split_owner_and_fn(&t.qualified_name);
                let bare = tail.split('<').next().unwrap_or(&tail).trim().to_string();
                if !bare.is_empty() {
                    name_to_ids.entry(bare).or_default().push(t.bind.id.clone());
                }
            }
        }
    }
    let initially_closed: BTreeSet<String> = entries
        .iter()
        .filter(|e| {
            e.profile_id == profile
                && e.facts.keys().any(|k| {
                    matches!(
                        k,
                        Kind::Declaration | Kind::MemberEquation | Kind::FiniteDecision
                    )
                })
        })
        .map(|e| e.target_id.clone())
        .collect();
    let cg_nodes: Vec<CallGraphNode> = verified_items
        .iter()
        .map(|item| {
            let mut local_callees = BTreeSet::new();
            for callee_name in &item.summary.first_party_callees {
                let bare = callee_name
                    .split('<')
                    .next()
                    .unwrap_or(callee_name)
                    .trim();
                if let Some(ids) = name_to_ids.get(bare) {
                    for id in ids {
                        local_callees.insert(id.clone());
                    }
                } else {
                    local_callees.insert(format!("unresolved::{bare}"));
                }
            }
            CallGraphNode {
                id: item.target.bind.id.clone(),
                is_acyclic: !item.summary.has_loops
                    && !item.summary.has_goto
                    && !item.summary.has_inline_asm
                    && !item.summary.has_coroutine,
                has_external_callees: !item.summary.external_callees.is_empty()
                    || !item.summary.std_callees.is_empty(),
                has_external_destructor: item.summary.raii_local_count > 0,
                local_callees,
                destructor_callees: BTreeSet::new(),
            }
        })
        .collect();
    let closure = compute_acyclic_closure(&cg_nodes, &initially_closed);

    // 3c. Independent three-tier C++ progress verification via `asynchronous/Temporal.antt`
    // (`progress.discharged_by_safety == false` enforced everywhere).
    let mut progress_obligations: Vec<Option<CppProgressObligation>> =
        Vec::with_capacity(verified_items.len());
    let mut tier0_count = 0usize;
    let mut tier1_count = 0usize;
    let mut unproved_progress_count = 0usize;
    let mut closed_verified_count = 0usize;
    let mut cyclic_verified_count = 0usize;

    let mut target_records = ExitTargetDigest::new();
    for (item, theorem) in verified_items.iter().zip(all_theorems.iter()) {
        *class_counts
            .entry(item.obligation.exit_class.as_str().to_string())
            .or_default() += 1;
        let is_cyclic = closure.cyclic_nodes.contains(&item.target.bind.id);
        let is_closed = closure.closed_acyclic_nodes.contains(&item.target.bind.id);
        if is_closed {
            closed_verified_count += 1;
        }
        if is_cyclic {
            cyclic_verified_count += 1;
        }
        let prog = classify_cpp_progress(
            &item.target.bind.id,
            &item.target.qualified_name,
            &item.summary,
            is_cyclic,
            is_closed,
        );
        match prog.as_ref().map(|p| p.tier) {
            Some(CppProgressTier::AcyclicSyncTermination) => tier0_count += 1,
            Some(CppProgressTier::CoroutineFairResumption) => tier1_count += 1,
            None => unproved_progress_count += 1,
        }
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
            "closure_verified": is_closed,
            "progress_tier": prog.as_ref().map(|p| p.tier.as_str()),
            "theorem": theorem,
        }))?;
        progress_obligations.push(prog);
    }
    let (verified_count, exit_targets_sha256) = target_records.finish();

    let progress_summary = json!({
        "discharged_by_safety": false,
        "tier0_count": tier0_count,
        "tier1_count": tier1_count,
        "unproved_progress_count": unproved_progress_count,
        "total_progress_checked": tier0_count + tier1_count,
    });
    let closure_summary = json!({
        "closed_acyclic_count": closed_verified_count,
        "cyclic_count": cyclic_verified_count,
        "initially_closed_seed_count": initially_closed.len(),
    });
    let progress_project = build_cpp_progress_project(
        "seastar_cpp_progress",
        &json!({
            "profile": profile,
            "progress_summary": &progress_summary,
            "closure_summary": &closure_summary,
            "verified_count": verified_count,
        }),
    )
    .map_err(fail)?;
    let progress_receipt = runner.verify_project(&progress_project)?;
    progress_receipt.verify_integrity()?;
    if progress_receipt.verdict != DualKernelVerdict::Passed
        || progress_receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || progress_receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
        || progress_receipt.dual_kernel.shown_theorems != progress_project.shown_theorems
        || progress_receipt.dual_kernel.axioms_none_count != 3
        || progress_receipt.allow_axioms_used
        || progress_receipt.allow_holes_used
    {
        return Err(fail(format!(
            "C++ progress dual-kernel AnTT verification failed in {profile} (verdict={:?}, axioms_none={}/3): {:?}",
            progress_receipt.verdict,
            progress_receipt.dual_kernel.axioms_none_count,
            progress_receipt.elaboration
        )));
    }

    let inc_tree_sha = include_tree_sha256(root, &flags)?;
    let evidence = json!({
        "profile": profile,
        "compiler": compiler,
        "flags": flags,
        "include_tree_sha256": inc_tree_sha,
        "header_probe": header_probe_source,
        "header_probe_inputs": header_probe_inputs,
        "source_probes": source_probes,
        "dep_path_table": dep_path_table,
        "source_dep_indices": source_dep_indices,
        "class_counts": class_counts,
        "closure_summary": closure_summary,
        "progress_summary": progress_summary,
        "verified_count": verified_count,
        "exit_targets_sha256": exit_targets_sha256,
    });
    let report = json!({
        "status": "conditional",
        "executable_outcome": "unproved",
        "whole_project_complete": false,
        "evidence": evidence,
        "antt_chunk_receipts": chunk_receipts,
        "progress_antt_receipt": progress_receipt,
    });
    let receipt_sha256 = canonical_json_sha256(&report)?;

    // 4. Emit verified `Kind::Exit` (and independent `Kind::Progress`) obligations
    //    with TOCTOU source/sidecar guards.
    let mut checked_files: BTreeMap<String, String> = BTreeMap::new();
    for ((item, theorem), prog) in verified_items
        .into_iter()
        .zip(all_theorems)
        .zip(progress_obligations)
    {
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
        let is_closed = closure.closed_acyclic_nodes.contains(&item.target.bind.id);
        let mut claims = BTreeSet::from([
            theorem,
            format!("exit-class:{}", item.obligation.exit_class.as_str()),
        ]);
        claims.insert(format!("ast-sha256:{}", item.summary.ast_body_sha256));
        if is_closed {
            claims.insert("interprocedural-closure-verified".to_string());
        }
        let mut facts = BTreeMap::from([(
            Kind::Exit,
            Fact {
                receipt_sha256: receipt_sha256.clone(),
                claims,
                premises: item.obligation.premises,
            },
        )]);
        if let Some(p) = prog {
            let mut p_claims = BTreeSet::from([format!("progress-tier:{}", p.tier.as_str())]);
            match p.tier {
                CppProgressTier::AcyclicSyncTermination => {
                    p_claims.insert("seastar_cpp_progress.tier0_acyclic_descends".to_string());
                    if p.closure_verified {
                        p_claims.insert("interprocedural-closure-verified".to_string());
                    }
                }
                CppProgressTier::CoroutineFairResumption => {
                    p_claims.insert("seastar_cpp_progress.tier1_coroutine_leads".to_string());
                    p_claims.insert("seastar_cpp_progress.tier1_omission_refutes".to_string());
                }
            }
            facts.insert(
                Kind::Progress,
                Fact {
                    receipt_sha256: receipt_sha256.clone(),
                    claims: p_claims,
                    premises: p.premises,
                },
            );
        }
        entries.push(Evidence {
            profile_id: profile.to_owned(),
            target_id: item.target.bind.id.clone(),
            qualified_name: item.target.qualified_name.clone(),
            source_file: item.sidecar.source_relpath.clone(),
            source_sha256: item.source_sha256,
            sidecar_sha256: item.sidecar.sha256.clone(),
            block_sha256: item.target.block_sha256.clone(),
            facts,
        });
    }

    // 4b. Emit honest `Kind::Declaration` entries for remaining bodyless,
    //     explicitly-deleted, or pure-virtual declarations not already covered
    //     by `deleted.rs` or `members.rs` (never mixed with `Kind::Exit`).
    let decl_premises = BTreeSet::from([
        "The Clang AST confirms this target is a bodyless, deleted, or pure-virtual declaration in this profile."
            .to_string(),
    ]);
    let mut existing_ids: BTreeSet<String> = entries
        .iter()
        .filter(|e| e.profile_id == profile)
        .map(|e| e.target_id.clone())
        .collect();
    for item in decl_items {
        if !existing_ids.insert(item.target.bind.id.clone()) {
            continue;
        }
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
            return Err(fail("source or sidecar changed during declaration verification"));
        }
        let (decl_kind_claim, decl_kind_tag) = if item.summary.is_deleted {
            ("explicitly deleted C++ declaration", "decl-kind:deleted")
        } else if item.summary.is_pure_virtual {
            ("pure virtual C++ declaration", "decl-kind:pure-virtual")
        } else {
            (
                "bodyless out-of-line or extern C++ declaration",
                "decl-kind:extern-boundary",
            )
        };
        let claims = BTreeSet::from([
            decl_kind_claim.to_string(),
            decl_kind_tag.to_string(),
            format!("ast-sha256:{}", item.summary.ast_body_sha256),
        ]);
        entries.push(Evidence {
            profile_id: profile.to_owned(),
            target_id: item.target.bind.id.clone(),
            qualified_name: item.target.qualified_name.clone(),
            source_file: item.sidecar.source_relpath.clone(),
            source_sha256: item.source_sha256,
            sidecar_sha256: item.sidecar.sha256.clone(),
            block_sha256: item.target.block_sha256.clone(),
            facts: BTreeMap::from([(
                Kind::Declaration,
                Fact {
                    receipt_sha256: receipt_sha256.clone(),
                    claims,
                    premises: decl_premises.clone(),
                },
            )]),
        });
    }

    // 4c. Emit authentic `DeclarationWitness` entries for ALL `Kind::Declaration`
    //     targets in `profile` (`obligations.rs`, `deleted.rs`, `members.rs`,
    //     `sources.rs`, and `exits.rs`), backed by real dual-kernel AnTT
    //     declaration-hygiene receipts (0 axioms, 0 holes).
    let mut decl_obligations: Vec<(DeclarationKind, CppDeclarationHygieneObligation)> = Vec::new();
    for e in entries.iter() {
        if e.profile_id != profile {
            continue;
        }
        let Some(fact) = e.facts.get(&Kind::Declaration) else {
            continue;
        };
        let (decl_kind, antt_kind) = if fact.claims.contains("decl-kind:deleted") {
            (DeclarationKind::Deleted, CppDeclarationHygieneKind::Deleted)
        } else if fact.claims.contains("decl-kind:pure-virtual") {
            (
                DeclarationKind::PureVirtual,
                CppDeclarationHygieneKind::PureVirtual,
            )
        } else if fact.claims.contains("decl-kind:extern-boundary") {
            (
                DeclarationKind::ExternBoundary,
                CppDeclarationHygieneKind::ExternBoundary,
            )
        } else {
            return Err(fail(format!(
                "Kind::Declaration target {} in {profile} missing explicit decl-kind claim",
                e.target_id
            )));
        };
        let ast_body_sha256 = fact
            .claims
            .iter()
            .find_map(|c| c.strip_prefix("ast-sha256:"))
            .filter(|s| is_valid_sha256_hex(s))
            .ok_or_else(|| {
                fail(format!(
                    "Kind::Declaration target {} in {profile} missing valid ast-sha256 claim",
                    e.target_id
                ))
            })?
            .to_string();
        decl_obligations.push((
            decl_kind,
            CppDeclarationHygieneObligation {
                target_id: e.target_id.clone(),
                qualified_name: e.qualified_name.clone(),
                decl_kind: antt_kind,
                ast_body_sha256,
                block_sha256: e.block_sha256.clone(),
            },
        ));
    }
    decl_obligations.sort_by(|a, b| a.1.target_id.cmp(&b.1.target_id));

    if !decl_obligations.is_empty() {
        let decl_chunk_indices: Vec<(usize, usize, usize)> = decl_obligations
            .chunks(CHUNK_SIZE)
            .enumerate()
            .map(|(chunk_idx, slice)| {
                let start = chunk_idx * CHUNK_SIZE;
                (chunk_idx, start, start + slice.len())
            })
            .collect();
        type DeclChunkResult = Result<(usize, String, String), SeastarError>;
        let decl_queue = Mutex::new(VecDeque::from(decl_chunk_indices));
        let decl_results: Mutex<Vec<DeclChunkResult>> = Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(|| loop {
                    let next = { decl_queue.lock().expect("decl antt queue").pop_front() };
                    let Some((chunk_idx, start, end)) = next else {
                        break;
                    };
                    let slice = &decl_obligations[start..end];
                    let obligations: Vec<CppDeclarationHygieneObligation> =
                        slice.iter().map(|(_, o)| o.clone()).collect();
                    let chunk_evidence = json!({
                        "profile": profile,
                        "chunk": chunk_idx,
                        "declarations": obligations,
                    });
                    let project_name = format!("seastar_cpp_declarations_c{chunk_idx}");
                    let res = (|| -> Result<(usize, String, String), SeastarError> {
                        let project = build_cpp_declarations_project(
                            &project_name,
                            &chunk_evidence,
                            &obligations,
                        )
                        .map_err(fail)?;
                        let lib_sha = sha256_bytes(project.files["src/Lib.antt"].as_bytes());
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
                                "C++ declaration-hygiene dual-kernel AnTT chunk {chunk_idx} failed: {:?}",
                                receipt.elaboration
                            )));
                        }
                        Ok((chunk_idx, lib_sha, receipt.receipt_sha256))
                    })();
                    decl_results.lock().expect("decl antt results").push(res);
                });
            }
        });
        let mut decl_chunks = Vec::new();
        for res in decl_results.into_inner().expect("decl antt results") {
            decl_chunks.push(res?);
        }
        decl_chunks.sort_by_key(|(idx, _, _)| *idx);
        for ((_, lib_sha, chunk_receipt_sha), slice) in
            decl_chunks.into_iter().zip(decl_obligations.chunks(CHUNK_SIZE))
        {
            for (decl_kind, obl) in slice {
                declaration_witnesses.push(DeclarationWitness {
                    profile_id: profile.to_owned(),
                    target_id: obl.target_id.clone(),
                    decl_kind: *decl_kind,
                    ast_body_sha256: obl.ast_body_sha256.clone(),
                    block_sha256: obl.block_sha256.clone(),
                    antt_lib_sha256: lib_sha.clone(),
                    antt_receipt_sha256: chunk_receipt_sha.clone(),
                });
            }
        }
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
    let live_tree_sha = include_tree_sha256(root, flags)?;
    if ev["include_tree_sha256"].as_str() != Some(live_tree_sha.as_str()) {
        return Err(fail(format!(
            "exits include tree changed in {profile}, repeat extraction"
        )));
    }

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
    let dep_table: Vec<&str> = ev["dep_path_table"]
        .as_array()
        .ok_or_else(|| fail("missing exits dep_path_table"))?
        .iter()
        .map(|v| v.as_str().ok_or_else(|| fail("invalid exits dep_path_table entry")))
        .collect::<Result<Vec<_>, _>>()?;
    let dep_indices = ev["source_dep_indices"]
        .as_object()
        .ok_or_else(|| fail("missing exits source_dep_indices"))?;
    if probes.len() != dep_indices.len() {
        return Err(fail(format!(
            "exits source_probes/source_dep_indices mismatch in {profile}"
        )));
    }

    // Verify every probed source TU's live source SHA-256, probe text SHA-256,
    // and full transitive dependency closure SHA-256 (caching each unique file
    // hash once per profile replay).
    let mut sha_cache: BTreeMap<String, String> = BTreeMap::new();
    for (rel, entry) in probes {
        let expected_probe = format!("#include \"{}\"\n", probe_relpath(rel));
        if entry["probe"].as_str() != Some(expected_probe.as_str())
            || entry["probe_inputs"]["probe_sha256"].as_str()
                != Some(sha256_bytes(expected_probe.as_bytes()).as_str())
        {
            return Err(fail(format!(
                "exits source probe mismatch for {rel} in {profile}"
            )));
        }
        let live_src_sha = match sha_cache.get(rel) {
            Some(sha) => sha.clone(),
            None => {
                let sha = sha256_file(&strict_contained_path(root, rel)?)?;
                sha_cache.insert(rel.clone(), sha.clone());
                sha
            }
        };
        if entry["source_sha256"].as_str() != Some(live_src_sha.as_str()) {
            return Err(fail(format!(
                "exits source file changed for {rel} in {profile}, repeat extraction"
            )));
        }
        let indices = dep_indices
            .get(rel)
            .and_then(Value::as_array)
            .ok_or_else(|| fail(format!("missing exits dep indices for {rel} in {profile}")))?;
        let mut live_deps = BTreeMap::new();
        for idx_val in indices {
            let idx = idx_val
                .as_u64()
                .ok_or_else(|| fail("invalid exits dep index"))? as usize;
            let key = *dep_table
                .get(idx)
                .ok_or_else(|| fail("out-of-bounds exits dep index"))?;
            let dep_sha = match sha_cache.get(key) {
                Some(sha) => sha.clone(),
                None => {
                    let path = if Path::new(key).is_absolute() {
                        Path::new(key).canonicalize().map_err(fail)?
                    } else {
                        let canon = root.join(key).canonicalize().map_err(fail)?;
                        if !canon.starts_with(root) {
                            return Err(fail(format!("exits dep path escapes root: {key}")));
                        }
                        canon
                    };
                    let sha = sha256_file(&path)?;
                    sha_cache.insert(key.to_string(), sha.clone());
                    sha
                }
            };
            live_deps.insert(key.to_string(), dep_sha);
        }
        let live_deps_sha = canonical_json_sha256(&live_deps)?;
        if entry["probe_inputs"]["dependencies_sha256"].as_str() != Some(live_deps_sha.as_str()) {
            return Err(fail(format!(
                "exits source TU dependencies changed for {rel} in {profile}, repeat extraction"
            )));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streamed_target_digest_matches_canonical_arrays() {
        let records = [
            json!({"z": [{"b": 1, "a": 2}], "a": null}),
            json!({"name": "λ\n\"", "flags": [true, false]}),
            json!({"empty": []}),
        ];
        for len in 0..=records.len() {
            let mut digest = ExitTargetDigest::new();
            for record in &records[..len] {
                digest.push(record.clone()).unwrap();
            }
            assert_eq!(
                digest.finish(),
                (len, canonical_json_sha256(&records[..len]).unwrap())
            );
        }
    }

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
        let mut declaration_witnesses = Vec::new();
        let builds = std::env::var_os("CONTRACTS_TEST_CMAKE_DIR").map(std::path::PathBuf::from);
        let runner = AnTTRunner::discover().unwrap();
        let report = verify(
            &root,
            &sidecars,
            &registry,
            &runner,
            "c++23-dev",
            &mut entries,
            &mut declaration_witnesses,
            builds.as_deref(),
        )
        .unwrap();
        let count = report["evidence"]["verified_count"].as_u64().unwrap();
        let decl_count = entries
            .iter()
            .filter(|e| e.facts.contains_key(&Kind::Declaration))
            .count() as u64;
        let classes = report["evidence"]["class_counts"].as_object().unwrap();
        eprintln!(
            "exits sample c++23-dev: {count} verified targets + {decl_count} decl ({} decl witnesses), classes={}",
            declaration_witnesses.len(),
            report["evidence"]["class_counts"]
        );
        assert_eq!(declaration_witnesses.len() as u64, decl_count);
        let mut catalog = contracts_incremental::obligations::Catalog::new(entries.clone()).unwrap();
        for w in declaration_witnesses {
            catalog.add_declaration_witness(w).unwrap();
        }
        assert!(count >= 150, "expected >=150 verified exit targets in sample slice, got {count}");
        assert!(classes.contains_key("noexcept-acyclic"));
        assert!(classes.contains_key("unwind-raii-cleanup"));
        assert!(classes.contains_key("coroutine-frame-cleanup"));
        assert!(classes.contains_key("external-boundary"));
        assert_eq!(entries.len() as u64, count + decl_count);
        let prog_summary = &report["evidence"]["progress_summary"];
        assert_eq!(prog_summary["discharged_by_safety"], json!(false));
        assert!(prog_summary["tier0_count"].as_u64().unwrap() > 0);
        assert!(prog_summary["tier1_count"].as_u64().unwrap() > 0);
        assert!(report["evidence"]["closure_summary"]["closed_acyclic_count"]
            .as_u64()
            .unwrap()
            > 0);
        let progress_facts: Vec<_> = entries
            .iter()
            .filter_map(|e| e.facts.get(&Kind::Progress))
            .collect();
        assert!(!progress_facts.is_empty());
        assert!(progress_facts.iter().all(|f| !f.premises.is_empty()));
        assert!(progress_facts.iter().any(|f| {
            f.claims
                .contains("progress-tier:tier0-acyclic-sync-termination")
        }));
        assert!(progress_facts.iter().any(|f| {
            f.claims
                .contains("progress-tier:tier1-coroutine-fair-resumption")
                && f.claims
                    .contains("seastar_cpp_progress.tier1_omission_refutes")
        }));
        assert!(entries.iter().any(|e| {
            e.facts[&Kind::Exit]
                .claims
                .contains("interprocedural-closure-verified")
        }));
        let batch = crate::probes::Batch::new("c++23-dev", builds.as_deref()).unwrap();
        replay(&root, &batch, &report).unwrap();
        // Negative controls: tampering with header probe digest, include tree digest,
        // or source TU dependency closure digest must all fail replay.
        let mut tampered = report.clone();
        tampered["evidence"]["header_probe_inputs"]["preprocessed_sha256"] = json!("0".repeat(64));
        assert!(replay(&root, &batch, &tampered).is_err());
        let mut tampered_tree = report.clone();
        tampered_tree["evidence"]["include_tree_sha256"] = json!("0".repeat(64));
        assert!(replay(&root, &batch, &tampered_tree).is_err());
        let mut tampered_src = report.clone();
        tampered_src["evidence"]["source_probes"]["src/core/file.cc"]["probe_inputs"]
            ["dependencies_sha256"] = json!("0".repeat(64));
        assert!(replay(&root, &batch, &tampered_src).is_err());
    }
}
