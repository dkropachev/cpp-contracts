//! Whole-library layered C++ exit, RAII cleanup, coroutine suspension, and
//! external-boundary verification for C++ headers and source TUs.
//!
//! Covers all remaining `Ready` C++ definitions not already verified by
//! `gate`, `deleted`, `decisions`, `callbacks`, `members`, or `sources`,
//! extracting real Clang `-ast-dump=json` bodies and discharging them in
//! parallel chunks through dual-kernel AnTT (`verification/Cleanup.antt` +
//! `verification/External.antt`, zero axioms, zero holes).

use crate::project::CppProjectConfig;
use crate::CppError;
use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_boundaries::{BoundaryMatcher, BoundaryRegistry};
use contracts_exec::{
    cpp_m2::{
        build_cpp_m2_preservation_project, compile_and_inspect_tu, CompiledTuSummary,
        CppM2PreservationObligation, SymbolBindingKind,
    },
    llvm_ir::extract::{
        compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
    },
};
use contracts_frontend_cpp::{
    compile_commands::{load_compile_commands, CompileCommandEntry, ProfileSpec, ScopeFilter},
    exits::{
        extract_from_reader_with_defs as extract_exits_with_defs,
        normalize_qualified_name_for_cross_tu, normalize_signature_for_cross_tu, CppExitSummary,
        CrossTuDefIndex, CrossTuDefinition,
    },
    native_replay::parse_make_depfile,
    probe::{dependencies, snapshot_include_with_preamble, IncludeProbe, ProbeInputs},
};
use contracts_incremental::obligations::{
    DeclarationKind, DeclarationWitness, Evidence, Fact, Kind, M2PreservationWitness,
};
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, sha256_bytes, sha256_file, strict_contained_path,
    AnnotationStatus, ProofStatus, TheoremStrength,
};
use contracts_sidecar::{SidecarFile, TargetBlock};
use contracts_verify::{
    closure::{compute_acyclic_closure, CallGraphNode},
    cpp_exits::{
        audit_cpp_exit, build_cpp_declarations_project, build_cpp_exits_project,
        CppDeclarationHygieneKind, CppDeclarationHygieneObligation, CppExitObligation,
        CppExitViolation,
    },
    cpp_functional::{
        audit_cpp_functional, build_cpp_functional_project, verify_live_cpp_functional,
        CppFunctionalAuditOutcome, CppFunctionalObligation, CppFunctionalUnverified,
        CppFunctionalViolation,
    },
    cpp_progress::{
        build_cpp_progress_project, classify_cpp_progress_with_clauses, premise_temporal_formula,
        validate_decreases_against_ast, CppProgressObligation, CppProgressTier,
    },
    cpp_stdlib::{
        is_audited_terminating_std_callee, is_concurrent_sync_std_callee, normalize_cpp_type_name,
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
const SCHEDULER_STARVATION_BOUNDARY_ID: &str = "environment/scheduler-and-resource-starvation";

/// Determine whether a C++ target carrying explicit Tier 2 C-3 `//@ progress`
/// clauses and active `#219` boundaries is eligible for Tier 2 protocol closure
/// (`closed_concurrent_protocol_nodes`, strictly disjoint from `closed_acyclic_nodes`,
/// capped at `Conditional`, `unconditional_proved == false`).
///
/// Enforces fail-closed requirements:
/// - Blocking thread sync (`std::thread::join` / `std::barrier::arrive_and_wait`)
///   REQUIRES BOTH `peer_eventually_signals_or_drops` AND `#219`
///   `environment/scheduler-and-resource-starvation`.
/// - Blocking process/signal syscalls (`fork`, `execve`, `waitpid`, `kill`, `raise`)
///   REQUIRE BOTH `external_call_eventually_completes` AND an active `#219` boundary.
/// - Unbounded event/service/spin/protocol loops without AST-validated `//@ decreases`
///   REQUIRE BOTH a valid canonical C-3 `//@ progress` clause AND an active `#219` boundary.
///
/// Returns `(has_concurrent_protocol_sync, has_unmodeled_std, has_unmodeled_process_ext, has_protocol_quiescence_loop)`.
fn classify_protocol_closure_eligibility(
    target: &TargetBlock,
    summary: &CppExitSummary,
    matched_boundaries: &BTreeSet<String>,
) -> Result<(bool, bool, bool, bool), CppError> {
    let has_concurrent_sync_std = summary
        .std_callees
        .iter()
        .any(|c| is_concurrent_sync_std_callee(c));
    let has_other_unmodeled_std = summary
        .std_callees
        .iter()
        .any(|c| !is_audited_terminating_std_callee(c) && !is_concurrent_sync_std_callee(c));
    let has_blocking_process_ext = summary
        .external_callees
        .iter()
        .any(|c| matches!(c.as_str(), "fork" | "execve" | "waitpid" | "kill" | "raise"));

    let parsed_progress = target
        .parsed_progress_clauses()
        .map_err(|msg| fail(format!("invalid //@ progress on {}: {msg}", target.qualified_name)))?;
    let mut has_any_valid_progress = false;
    let mut has_peer_signal_premise = false;
    let mut has_external_complete_premise = false;
    for spec in &parsed_progress {
        for p in &spec.assumes {
            if premise_temporal_formula(p).is_none() {
                return Err(fail(format!(
                    "unknown C-3 progress premise `{p}` on {}",
                    target.qualified_name
                )));
            }
            has_any_valid_progress = true;
            if p == "peer_eventually_signals_or_drops" {
                has_peer_signal_premise = true;
            }
            if p == "external_call_eventually_completes" {
                has_external_complete_premise = true;
            }
        }
    }

    let has_any_boundary = !matched_boundaries.is_empty();
    let has_scheduler_boundary = matched_boundaries.contains(SCHEDULER_STARVATION_BOUNDARY_ID);

    let concurrent_sync_verified =
        has_concurrent_sync_std && has_peer_signal_premise && has_scheduler_boundary;
    let process_ext_verified =
        has_blocking_process_ext && has_external_complete_premise && has_any_boundary;
    let protocol_quiescence_verified = has_any_valid_progress && has_any_boundary;

    let unmodeled_std = if concurrent_sync_verified {
        has_other_unmodeled_std
    } else {
        has_other_unmodeled_std || has_concurrent_sync_std
    };
    let unmodeled_process_ext = has_blocking_process_ext && !process_ext_verified;
    let has_concurrent_protocol_sync =
        concurrent_sync_verified || process_ext_verified || protocol_quiescence_verified;

    Ok((
        has_concurrent_protocol_sync,
        unmodeled_std,
        unmodeled_process_ext,
        protocol_quiescence_verified,
    ))
}

#[cfg(test)]
fn classify_concurrent_sync_closure_eligibility(
    target: &TargetBlock,
    summary: &CppExitSummary,
    matched_boundaries: &BTreeSet<String>,
) -> Result<(bool, bool), CppError> {
    let (concurrent, unmod_std, _, _) =
        classify_protocol_closure_eligibility(target, summary, matched_boundaries)?;
    Ok((concurrent, unmod_std))
}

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

fn fail(s: impl ToString) -> CppError {
    CppError::FullVerify(s.to_string())
}

fn is_tracepoint_header(project: &CppProjectConfig, rel: &str) -> bool {
    project.probes.tracepoint_header_owners.contains_key(rel)
}

fn probe_relpath<'a>(project: &'a CppProjectConfig, rel: &'a str) -> &'a str {
    project
        .probes
        .private_header_owners
        .get(rel)
        .or_else(|| project.probes.tracepoint_header_owners.get(rel))
        .map(String::as_str)
        .unwrap_or(rel)
}

fn source_probe_preamble<'a>(
    project: &'a CppProjectConfig,
    rel: &str,
    targets: &[&TargetBlock],
) -> &'a str {
    for spec in &project.probes.source_preambles {
        if spec.file == rel
            && targets
                .iter()
                .any(|t| t.qualified_name.ends_with(&spec.when_target_suffix))
        {
            return spec.preamble.as_str();
        }
    }
    ""
}

fn is_allowed_source_probe(project: &CppProjectConfig, rel: &str, probe: &str) -> bool {
    if probe == format!("/* compile-db */ {rel}\n") {
        return true;
    }
    let base = format!("#include \"{}\"\n", probe_relpath(project, rel));
    if probe == base {
        return true;
    }
    project
        .probes
        .source_preambles
        .iter()
        .any(|spec| spec.file == rel && probe == format!("{}{base}", spec.preamble))
}

fn source_probe_inputs(
    root: &Path,
    project: &CppProjectConfig,
    compiler: &CompilerIdentity,
    flags: &[String],
    rel: &str,
    preamble: &str,
) -> Result<IncludeProbe, CppError> {
    let mut cmd = compiler_command(compiler);
    cmd.args(flags)
        .arg("-I")
        .arg(root)
        .arg("-I")
        .arg(root.join("include"))
        .arg("-I")
        .arg(root.join("src"));
    Ok(snapshot_include_with_preamble(
        root,
        &mut cmd,
        rel,
        probe_relpath(project, rel),
        preamble,
    )?)
}

struct TuExitOutput {
    relpath: String,
    include: IncludeProbe,
    deps: BTreeMap<String, String>,
    summaries: BTreeMap<String, CppExitSummary>,
    target_mangled_names: BTreeMap<String, String>,
    cross_tu_defs: CrossTuDefIndex,
    compile_db_args: Option<Vec<String>>,
}

/// Hash the sorted directory tree of all project & generated include directories
/// (`root/include`, `root/src`, and any `-idirafter <dir>` in `flags`) so replay
/// catches any added, removed, or shadowing header file in O(files) without
/// re-invoking Clang on 100+ individual translation units.
pub(crate) fn include_tree_sha256(root: &Path, flags: &[String]) -> Result<String, CppError> {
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

/// Verify a recorded transitive dependency closure digest in O(files) using a
/// shared `sha_cache` without re-invoking Clang `-E`.
pub(crate) fn verify_dep_paths_replay(
    root: &Path,
    dep_paths: &[&str],
    expected_deps_sha256: &str,
    sha_cache: &mut BTreeMap<String, String>,
    context: &str,
) -> Result<(), CppError> {
    let mut live_deps = BTreeMap::new();
    for &key in dep_paths {
        let dep_sha = match sha_cache.get(key) {
            Some(sha) => sha.clone(),
            None => {
                let path = if Path::new(key).is_absolute() {
                    Path::new(key).canonicalize().map_err(fail)?
                } else {
                    let canon = root.join(key).canonicalize().map_err(fail)?;
                    if !canon.starts_with(root) {
                        return Err(fail(format!("{context} dep path escapes root: {key}")));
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
    if expected_deps_sha256 != live_deps_sha {
        return Err(fail(format!(
            "{context} dependencies changed, repeat extraction"
        )));
    }
    Ok(())
}

/// Semantic proofs need the complete lexical context. An empty filter streams
/// the TU once, still parsing only matching top-level declaration chunks.
/// Keep the narrower exit-only probes for translation units without postconditions.
fn ast_dump_filters_for_targets(
    project: &CppProjectConfig,
    targets: &[&TargetBlock],
) -> BTreeSet<String> {
    if targets.iter().any(|t| !t.ensures().is_empty() || !t.ensures_on_throw().is_empty()) {
        return BTreeSet::from([String::new()]);
    }
    let primary = project.probes.primary_namespace_filter.as_str();
    let mut filters = BTreeSet::new();
    for t in targets {
        let q = t.qualified_name.as_str();
        let q_no_anon = q.strip_prefix("(anonymous)::").unwrap_or(q);
        if !primary.is_empty() && q.starts_with(primary) {
            filters.insert(primary.to_string());
        } else if q.starts_with("fmt::") {
            if q.contains("formatter") {
                filters.insert("formatter".to_string());
            } else {
                let (_, tail) = contracts_sidecar::hygiene::split_owner_and_fn(q);
                let clean = tail.split('<').next().unwrap_or(&tail).trim();
                if !clean.is_empty() {
                    filters.insert(clean.to_string());
                }
            }
        } else if q.starts_with("std::hash") {
            filters.insert("std::hash".to_string());
        } else if q.starts_with("std::") {
            filters.insert("std::".to_string());
        } else if let Some(extra) = project
            .probes
            .extra_namespace_filters
            .iter()
            .find(|prefix| !prefix.is_empty() && q.starts_with(prefix.as_str()))
        {
            filters.insert(extra.clone());
        } else if q_no_anon.starts_with("operator") {
            filters.insert("operator".to_string());
        } else {
            let (_, tail) = contracts_sidecar::hygiene::split_owner_and_fn(q_no_anon);
            let clean = tail.split('<').next().unwrap_or(&tail).trim();
            if !clean.is_empty() {
                filters.insert(clean.to_string());
            }
        }
    }
    filters
}

fn target_matches_filter(project: &CppProjectConfig, t: &TargetBlock, filter: &str) -> bool {
    if filter.is_empty() {
        return true;
    }
    let primary = project.probes.primary_namespace_filter.as_str();
    let q = t.qualified_name.as_str();
    let q_no_anon = q.strip_prefix("(anonymous)::").unwrap_or(q);
    if !primary.is_empty() && filter == primary {
        return q.starts_with(primary);
    }
    match filter {
        "formatter" => q.starts_with("fmt::") && q.contains("formatter"),
        "std::hash" => q.starts_with("std::hash"),
        "std::" => q.starts_with("std::") && !q.starts_with("std::hash"),
        "operator" => q_no_anon.starts_with("operator"),
        other => {
            if project
                .probes
                .extra_namespace_filters
                .iter()
                .any(|p| p == other)
            {
                return q.starts_with(other);
            }
            let (_, tail) = contracts_sidecar::hygiene::split_owner_and_fn(q_no_anon);
            tail.split('<').next().unwrap_or(&tail).trim() == other
        }
    }
}

fn run_source_tu_exits(
    root: &Path,
    project: &CppProjectConfig,
    compiler: &CompilerIdentity,
    flags: &[String],
    profile: &str,
    rel: &str,
    targets: &[&TargetBlock],
) -> Result<TuExitOutput, CppError> {
    let preamble = source_probe_preamble(project, rel, targets);
    let include = source_probe_inputs(root, project, compiler, flags, rel, preamble)?;
    let tmp = tempfile::tempdir().map_err(fail)?;
    let probe = tmp.path().join("src_exits.cc");
    let dep = tmp.path().join("src_exits.d");
    let stderr_path = tmp.path().join("src_exits.stderr");
    std::fs::write(&probe, &include.probe).map_err(fail)?;

    let filters = ast_dump_filters_for_targets(project, targets);
    let collect_defs_rel = (rel.ends_with(".cc") || rel.ends_with(".cpp")).then_some(rel);
    let mut summaries = BTreeMap::new();
    let mut target_mangled_names = BTreeMap::new();
    let mut cross_tu_defs = CrossTuDefIndex::default();
    let mut tu_deps = BTreeMap::new();
    for (pass_idx, filter) in filters.iter().enumerate() {
        let pass_targets: Vec<&TargetBlock> = targets
            .iter()
            .copied()
            .filter(|t| target_matches_filter(project, t, filter))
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
        let pass_out = extract_exits_with_defs(
            root,
            BufReader::new(stdout),
            &pass_targets,
            collect_defs_rel,
        )
        .map_err(fail)?
        .with_streamed_abi(flags);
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
        summaries.extend(pass_out.summaries);
        target_mangled_names.extend(pass_out.target_mangled_names);
        cross_tu_defs.merge(pass_out.cross_tu_defs);
    }

    Ok(TuExitOutput {
        relpath: rel.to_string(),
        include,
        deps: tu_deps,
        summaries,
        target_mangled_names,
        cross_tu_defs,
        compile_db_args: None,
    })
}

fn unique_tu_command<'a>(
    source: &str,
    entries: Option<&[&'a CompileCommandEntry]>,
) -> Result<Option<&'a CompileCommandEntry>, CppError> {
    match entries {
        None => Ok(None),
        Some([command]) => Ok(Some(*command)),
        Some(_) => Err(fail(format!("ambiguous compilation commands for {source}"))),
    }
}

/// Clang writes relative dependencies against the command's working directory.
pub(crate) fn compile_db_dependencies(
    root: &Path,
    work_dir: &Path,
    dep: &Path,
    target: &str,
) -> Result<BTreeMap<String, String>, CppError> {
    let mut tu_deps = BTreeMap::new();
    let dep_text = contracts_schema::read_regular_to_string(dep)?;
    for raw_dep in parse_make_depfile(&dep_text, target).map_err(fail)? {
        let p = Path::new(&raw_dep);
        let resolved = if p.is_absolute() {
            p.canonicalize().map_err(fail)?
        } else {
            work_dir.join(p).canonicalize().map_err(fail)?
        };
        let key = resolved
            .strip_prefix(root)
            .unwrap_or(&resolved)
            .display()
            .to_string();
        let sha = sha256_file(&resolved)?;
        tu_deps.insert(key, sha);
    }
    Ok(tu_deps)
}

/// Extract AST exit & functional summaries directly for a C / `compile_commands.json`
/// translation unit (such as a Linux kernel `.c` file with `-std=gnu11`, `-nostdinc`,
/// `-D__KERNEL__`, `-isystem`, `-include`, and stripped GCC-only Kbuild flags).
#[allow(clippy::too_many_arguments)]
fn run_compile_db_tu_exits(
    root: &Path,
    project: &CppProjectConfig,
    compiler: &CompilerIdentity,
    entry: Option<&CompileCommandEntry>,
    profile_spec: &ProfileSpec,
    fallback_flags: &[String],
    profile: &str,
    rel: &str,
    targets: &[&TargetBlock],
) -> Result<TuExitOutput, CppError> {
    let abs_file = strict_contained_path(root, rel)?;
    let source_sha256 = sha256_file(&abs_file)?;
    let tu_args: Vec<String> = match entry {
        Some(e) => e.arguments_for_profile(profile_spec, None),
        None => {
            let mut a: Vec<String> = fallback_flags
                .iter()
                .filter(|f| !contracts_frontend_cpp::is_cpp_only_flag(f))
                .cloned()
                .collect();
            a.push("-x".to_string());
            a.push(if rel.ends_with(".h") {
                "c-header".to_string()
            } else {
                "c".to_string()
            });
            a.push("-I".to_string());
            a.push(root.display().to_string());
            a.push("-I".to_string());
            a.push(root.join("include").display().to_string());
            a
        }
    };
    let work_dir = entry
        .map(|e| e.directory.as_path())
        .unwrap_or(root);
    let tmp = tempfile::tempdir().map_err(fail)?;
    let dep = tmp.path().join("c_exits.d");
    let stderr_path = tmp.path().join("c_exits.stderr");

    let filters = ast_dump_filters_for_targets(project, targets);
    let collect_defs_rel = (rel.ends_with(".c") || rel.ends_with(".cc") || rel.ends_with(".cpp"))
        .then_some(rel);
    let mut summaries = BTreeMap::new();
    let mut target_mangled_names = BTreeMap::new();
    let mut cross_tu_defs = CrossTuDefIndex::default();
    let mut tu_deps = BTreeMap::new();
    tu_deps.insert(rel.to_string(), source_sha256.clone());

    for (pass_idx, filter) in filters.iter().enumerate() {
        let pass_targets: Vec<&TargetBlock> = targets
            .iter()
            .copied()
            .filter(|t| target_matches_filter(project, t, filter))
            .collect();
        if pass_targets.is_empty() {
            continue;
        }
        let stderr_file = std::fs::File::create(&stderr_path).map_err(fail)?;
        let mut cmd = compiler_command(compiler);
        cmd.args(&tu_args).args([
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            &format!("-ast-dump-filter={filter}"),
            "-fsyntax-only",
        ]);
        if pass_idx == 0 {
            cmd.args(["-MD", "-MT", "c_exits", "-MF"]).arg(&dep);
        }
        let mut child = cmd
            .arg(&abs_file)
            .stdout(Stdio::piped())
            .stderr(Stdio::from(stderr_file))
            .spawn()
            .map_err(fail)?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| fail("failed to capture C exits Clang AST stdout"))?;
        let pass_out = extract_exits_with_defs(
            root,
            BufReader::new(stdout),
            &pass_targets,
            collect_defs_rel,
        )
        .map_err(fail)?
        .with_streamed_abi(&tu_args);
        let status = child.wait().map_err(fail)?;
        if !status.success() {
            let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
            return Err(fail(format!(
                "Clang C/compile-db exits extraction failed for {rel} in {profile} (filter={filter}): {stderr}"
            )));
        }
        if pass_idx == 0 {
            tu_deps.extend(compile_db_dependencies(root, work_dir, &dep, "c_exits:")?);
        }
        summaries.extend(pass_out.summaries);
        target_mangled_names.extend(pass_out.target_mangled_names);
        cross_tu_defs.merge(pass_out.cross_tu_defs);
    }

    let probe_marker = format!("/* compile-db */ {rel}\n");
    let include = IncludeProbe {
        probe: probe_marker.clone(),
        probe_inputs: ProbeInputs {
            dependencies_sha256: canonical_json_sha256(&tu_deps)?,
            preprocessed_sha256: source_sha256.clone(),
            probe_sha256: sha256_bytes(probe_marker.as_bytes()),
        },
        source_sha256,
    };

    Ok(TuExitOutput {
        relpath: rel.to_string(),
        include,
        deps: tu_deps,
        summaries,
        target_mangled_names,
        cross_tu_defs,
        compile_db_args: Some(tu_args),
    })
}

struct CrossTuLink {
    def_file: String,
    def_line: u64,
    def_source_sha256: String,
}

/// Preserve the concrete model separately from the human-facing diagnostic.
/// A refuted target earns no functional or executable proof.
pub(crate) fn refuted_target(
    target_id: String,
    qualified_name: String,
    counterexample: Box<contracts_verify::vc::ConcreteCounterexample>,
    counterexamples: &mut BTreeMap<String, Box<contracts_verify::vc::ConcreteCounterexample>>,
) -> CppFunctionalUnverified {
    let diagnostic = format!(
        "semantic VC {} refuted for {qualified_name}: {}",
        counterexample.vc_id, counterexample.explanation
    );
    counterexamples.insert(target_id.clone(), counterexample);
    CppFunctionalUnverified {
        target_id,
        qualified_name,
        proof_status: ProofStatus::Violated,
        lowering_report: Default::default(),
        unlowered_clause_count: 0,
        diagnostic,
    }
}

pub(crate) fn replay_refutations(
    status: &Value,
    count: &Value,
    counterexamples: &Value,
    unverified: &Value,
) -> Result<(), CppError> {
    let models: BTreeMap<String, contracts_verify::vc::ConcreteCounterexample> =
        serde_json::from_value(counterexamples.clone())?;
    let targets = unverified
        .as_array()
        .ok_or_else(|| fail("missing unverified targets"))?;
    let ids: BTreeSet<_> = targets
        .iter()
        .filter(|t| t["proof_status"] == "violated")
        .map(|t| {
            t["target_id"]
                .as_str()
                .ok_or_else(|| fail("missing refuted target ID"))
        })
        .collect::<Result<_, _>>()?;
    if count != ids.len()
        || !models.keys().map(String::as_str).eq(ids)
        || status
            != if models.is_empty() {
                "conditional"
            } else {
                "violated"
            }
    {
        return Err(fail("inconsistent functional refutations"));
    }
    Ok(())
}

struct VerifiedExitItem<'a> {
    target: &'a TargetBlock,
    sidecar: &'a SidecarFile,
    source_sha256: String,
    summary: CppExitSummary,
    obligation: CppExitObligation,
    cross_tu_def: Option<CrossTuLink>,
}

struct VerifiedDeclItem<'a> {
    target: &'a TargetBlock,
    sidecar: &'a SidecarFile,
    source_sha256: String,
    summary: CppExitSummary,
    mangled_name: Option<String>,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify(
    root: &Path,
    contracts_root: &Path,
    project: &CppProjectConfig,
    sidecars: &[SidecarFile],
    registry: &BoundaryRegistry,
    runner: &AnTTRunner,
    profile: &str,
    entries: &mut Vec<Evidence>,
    declaration_witnesses: &mut Vec<DeclarationWitness>,
    m2_witnesses: &mut Vec<(M2PreservationWitness, Fact)>,
    builds: Option<&Path>,
    compile_commands: Option<&Path>,
    source_roots: &[String],
    exclude_prefixes: &[String],
) -> Result<Value, CppError> {
    let batch = crate::probes::Batch::new(contracts_root, project, profile, builds)?;
    let is_c_prof = crate::project::is_c_profile(profile);
    let loaded_compile_db = match compile_commands {
        Some(db_path) => {
            let roots_vec = if source_roots.is_empty() {
                vec![".".to_string()]
            } else {
                source_roots.to_vec()
            };
            let scope = ScopeFilter::new(root, roots_vec, exclude_prefixes.to_vec())?;
            Some(load_compile_commands(db_path, &scope)?)
        }
        None => None,
    };
    let compile_db_sha256 = loaded_compile_db.as_ref().map(|db| db.sha256.clone());
    let mut profile_spec = crate::project::profile_spec(contracts_root, profile)?;
    if profile_spec.target_triple.is_empty() {
        profile_spec.target_triple = "x86_64-unknown-linux-gnu".to_string();
    }
    let mut cdb_entries_by_rel = BTreeMap::<&str, Vec<&CompileCommandEntry>>::new();
    if let Some(db) = &loaded_compile_db {
        for command in db.selected_entries(false) {
            if let Some(rel) = command.rel_path.as_deref() {
                cdb_entries_by_rel.entry(rel).or_default().push(command);
            }
        }
    }
    // Skip only declaration-only targets (`Kind::Declaration`); targets that
    // already carry implementation facts (`MemberEquation`, `SourceContract`,
    // `FiniteDecision`, `Ownership`, etc.) still need `Kind::Exit`, `Kind::Progress`,
    // and full participation in the interprocedural closure call graph!
    let declaration_known: BTreeSet<String> = entries
        .iter()
        .filter(|e| e.profile_id == profile && e.facts.contains_key(&Kind::Declaration))
        .map(|e| e.target_id.clone())
        .collect();
    let existing_non_decl: BTreeSet<String> = entries
        .iter()
        .filter(|e| e.profile_id == profile && !e.facts.contains_key(&Kind::Declaration))
        .map(|e| e.target_id.clone())
        .collect();

    let mut header_includes = batch.headers(project);
    let mut header_targets: BTreeMap<String, (&TargetBlock, &SidecarFile)> = BTreeMap::new();
    let mut tu_tasks: Vec<(&str, Vec<&TargetBlock>)> = Vec::new();
    let mut c_tu_tasks = Vec::new();
    let mut tu_target_index: BTreeMap<String, (&TargetBlock, &SidecarFile)> = BTreeMap::new();

    for sc in sidecars {
        let rel = sc.source_relpath.as_str();
        if rel.contains(['>', '"', '\n', '\r']) {
            continue;
        }
        let has_cdb_entry = cdb_entries_by_rel.contains_key(rel);
        let is_c_tu = rel.ends_with(".c")
            || has_cdb_entry
            || (is_c_prof && (rel.ends_with(".h") || rel.ends_with(".c")));
        if is_c_tu {
            let mut list = Vec::new();
            for t in &sc.target_blocks {
                if t.status == AnnotationStatus::Ready
                    && t.effective_profiles.iter().any(|p| p == profile)
                    && !declaration_known.contains(&t.bind.id)
                    && t.bind.owner.file == rel
                {
                    list.push(t);
                    tu_target_index.insert(t.bind.id.clone(), (t, sc));
                }
            }
            if !list.is_empty() {
                let command =
                    unique_tu_command(rel, cdb_entries_by_rel.get(rel).map(Vec::as_slice))?;
                c_tu_tasks.push((rel, list, command));
            }
            continue;
        }
        if is_tracepoint_header(project, rel) {
            let mut list = Vec::new();
            for t in &sc.target_blocks {
                if t.status == AnnotationStatus::Ready
                    && t.effective_profiles.iter().any(|p| p == profile)
                    && !declaration_known.contains(&t.bind.id)
                    && t.bind.owner.file == rel
                {
                    list.push(t);
                    tu_target_index.insert(t.bind.id.clone(), (t, sc));
                }
            }
            if !list.is_empty() {
                tu_tasks.push((rel, list));
            }
        } else if let Some(header) = rel.strip_prefix("include/") {
            if !(header.ends_with(".hh") || header.ends_with(".hpp") || header.ends_with(".h")) {
                continue;
            }
            let Some(inc_header) = crate::probes::batch_header(project, header, batch.generated)
            else {
                continue;
            };
            let mut matched_any = false;
            for t in &sc.target_blocks {
                if t.status == AnnotationStatus::Ready
                    && t.effective_profiles.iter().any(|p| p == profile)
                    && !declaration_known.contains(&t.bind.id)
                    && t.bind.owner.file == rel
                {
                    header_targets.insert(t.bind.id.clone(), (t, sc));
                    matched_any = true;
                }
            }
            if matched_any {
                header_includes.insert(format!("#include <{inc_header}>\n"));
            }
        } else if rel.starts_with("src/")
            && (rel.ends_with(".cc")
                || rel.ends_with(".cpp")
                || rel.ends_with(".hh")
                || rel.ends_with(".hpp")
                || rel.ends_with(".h"))
        {
            if !batch.generated
                && project
                    .probes
                    .generated_dependent_sources
                    .iter()
                    .any(|s| s == rel)
            {
                continue;
            }
            let mut list = Vec::new();
            for t in &sc.target_blocks {
                if t.status == AnnotationStatus::Ready
                    && t.effective_profiles.iter().any(|p| p == profile)
                    && !declaration_known.contains(&t.bind.id)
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
    let c_compiler = if !c_tu_tasks.is_empty() {
        let cc = probe_compiler_identity(&discover_compiler("clang")?)?;
        if cc.binary_sha256 != crate::CLANG_SHA256 {
            return Err(fail("C exits verification requires pinned Clang"));
        }
        Some(cc)
    } else {
        None
    };
    let flags = batch.flags;
    let matcher = BoundaryMatcher::new(registry);

    let mut verified_items: Vec<VerifiedExitItem<'_>> = Vec::new();
    let mut decl_items: Vec<VerifiedDeclItem<'_>> = Vec::new();
    let mut violations: Vec<String> = Vec::new();
    let mut dep_path_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut dep_path_table: Vec<String> = Vec::new();
    let mut intern_deps = |deps: &BTreeMap<String, String>| -> Vec<usize> {
        deps.keys()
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
            .collect()
    };

    // 1. Batched public header extraction (`include/**/*.hh` and `.h`).
    let header_probe_source = header_includes.into_iter().collect::<String>();
    let mut header_dep_indices: Vec<usize> = Vec::new();
    let mut header_deps: BTreeMap<String, String> = BTreeMap::new();
    let header_probe_inputs = if !header_targets.is_empty() {
        let tmp = tempfile::tempdir().map_err(fail)?;
        let probe = tmp.path().join("header_exits.cc");
        let dep = tmp.path().join("header_exits.d");
        let stderr_path = tmp.path().join("header_exits.stderr");
        std::fs::write(&probe, &header_probe_source).map_err(fail)?;
        let probe_inputs = crate::probes::inputs(root, &compiler, &flags, &header_probe_source)?;
        let all_target_refs: Vec<&TargetBlock> =
            header_targets.values().map(|(t, _)| *t).collect();
        let filters = ast_dump_filters_for_targets(project, &all_target_refs);
        let mut summaries = BTreeMap::new();
        let mut header_mangled_names = BTreeMap::new();
        let mut deps = BTreeMap::new();
        for (pass_idx, filter) in filters.iter().enumerate() {
            let pass_targets: Vec<&TargetBlock> = all_target_refs
                .iter()
                .copied()
                .filter(|t| target_matches_filter(project, t, filter))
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
            let pass_out =
                extract_exits_with_defs(root, BufReader::new(stdout), &pass_targets, None)
                    .map_err(fail)?
                    .with_streamed_abi(&flags);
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
            summaries.extend(pass_out.summaries);
            header_mangled_names.extend(pass_out.target_mangled_names);
        }
        header_dep_indices = intern_deps(&deps);
        header_deps = deps;

        for (id, summary) in summaries {
            let (t, sc) = header_targets[&id];
            let Some(sha) = header_deps.get(&sc.source_relpath) else {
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
                    cross_tu_def: None,
                }),
                Ok(None) => {
                    if !existing_non_decl.contains(&id) {
                        decl_items.push(VerifiedDeclItem {
                            target: t,
                            sidecar: sc,
                            source_sha256: sha.clone(),
                            summary,
                            mangled_name: header_mangled_names.remove(&id),
                        });
                    }
                }
                Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
                    target_id,
                    qualified_name,
                }) => violations.push(format!(
                    "uncaught CXXThrowExpr under `//@ throws false`: {qualified_name} ({target_id})"
                )),
                Err(CppExitViolation::FsmViolation { detail, .. }) => violations.push(detail),
            }
        }
        Some(probe_inputs)
    } else {
        None
    };

    // 2. Parallel per-TU source extraction (`src/**/*.cc`, private `.hh`, and C / compile-DB TUs).
    let semantic_names: BTreeSet<_> = sidecars.iter()
        .flat_map(|sc| &sc.target_blocks)
        .filter(|t| t.effective_profiles.iter().any(|p| p == profile))
        .filter(|t| !t.ensures().is_empty() || !t.ensures_on_throw().is_empty())
        .map(|t| normalize_qualified_name_for_cross_tu(&t.qualified_name))
        .collect();
    let queue = Mutex::new(VecDeque::from(tu_tasks));
    let c_queue = Mutex::new(VecDeque::from(c_tu_tasks));
    let tu_results: Mutex<Vec<Result<TuExitOutput, CppError>>> = Mutex::new(Vec::new());
    // Drop unused bodies before queuing results from all translation units.
    let collect = |mut result: Result<TuExitOutput, CppError>| {
        if let Ok(output) = &mut result {
            output.cross_tu_defs.retain_live_bodies(&semantic_names);
        }
        tu_results.lock().expect("exits TU results").push(result);
    };
    // Keep in-process Clang JSON AST streaming bounded to 4 threads so peak RSS
    // stays safely under the 4.0 GiB Seastar CI memory budget (`ru_maxrss`).
    let worker_count = 4usize.min(
        std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1),
    );
    // External subprocesses (`antt`, `clang++` M2 codegen) run in separate OS
    // address spaces and do not inflate `contracts`'s own `ru_maxrss`.
    let subprocess_worker_count = 8usize.min(
        std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1),
    );
    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| loop {
                let next_cpp = queue.lock().expect("exits TU queue").pop_front();
                if let Some((rel, targets)) = next_cpp {
                    let res =
                        run_source_tu_exits(root, project, &compiler, &flags, profile, rel, &targets);
                    collect(res);
                    continue;
                }
                let next_c = c_queue.lock().expect("C exits TU queue").pop_front();
                if let Some((rel, targets, cdb_entry)) = next_c {
                    let cc = c_compiler.as_ref().unwrap_or(&compiler);
                    let res = run_compile_db_tu_exits(
                        root,
                        project,
                        cc,
                        cdb_entry,
                        &profile_spec,
                        &flags,
                        profile,
                        rel,
                        &targets,
                    );
                    collect(res);
                    continue;
                }
                break;
            });
        }
    });

    let mut tu_outputs = Vec::new();
    for res in tu_results.into_inner().expect("exits TU results") {
        tu_outputs.push(res?);
    }
    tu_outputs.sort_by(|a, b| a.relpath.cmp(&b.relpath));

    let compiled_tu_count = tu_outputs.len();
    let mut source_probes: BTreeMap<String, IncludeProbe> = BTreeMap::new();
    let mut source_dep_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut compile_db_tu_args: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut cross_tu_index = CrossTuDefIndex::default();
    let mut tu_probe_cache: BTreeMap<String, (IncludeProbe, BTreeMap<String, String>)> =
        BTreeMap::new();
    for mut out in tu_outputs {
        if let Some(c_args) = out.compile_db_args.take() {
            compile_db_tu_args.insert(out.relpath.clone(), c_args);
        }
        cross_tu_index.merge(out.cross_tu_defs);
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
                    cross_tu_def: None,
                }),
                Ok(None) => {
                    if !existing_non_decl.contains(&id) {
                        decl_items.push(VerifiedDeclItem {
                            target: t,
                            sidecar: sc,
                            source_sha256: out.include.source_sha256.clone(),
                            summary,
                            mangled_name: out.target_mangled_names.remove(&id),
                        });
                    }
                }
                Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
                    target_id,
                    qualified_name,
                }) => violations.push(format!(
                    "uncaught CXXThrowExpr under `//@ throws false`: {qualified_name} ({target_id})"
                )),
                Err(CppExitViolation::FsmViolation { detail, .. }) => violations.push(detail),
            }
        }
        if verified_items.len() > before || decl_items.len() > before_decl {
            let indices = intern_deps(&out.deps);
            source_dep_indices.insert(out.relpath.clone(), indices);
            source_probes.insert(out.relpath.clone(), out.include.clone());
        }
        tu_probe_cache.insert(out.relpath, (out.include, out.deps));
    }

    // 2b. Cross-TU & cross-header bodyless forward-declaration linking (#574 / U-3):
    //     Index all verified header and TU definitions alongside compiled `.cc` TU
    //     definitions, and promote bodyless declarations whose real implementation
    //     body exists uniquely in a verified header or compiled `.cc` TU.
    for item in &verified_items {
        if item.summary.has_body && !item.summary.is_deleted && !item.summary.is_pure_virtual {
            let norm_q = normalize_qualified_name_for_cross_tu(&item.target.qualified_name);
            let norm_sig = normalize_signature_for_cross_tu(&item.target.bind.canonical_signature);
            cross_tu_index.insert(
                CrossTuDefinition {
                    def_file: item.sidecar.source_relpath.clone(),
                    def_line: item.summary.line,
                    def_col: item.summary.column,
                    def_offset: item.summary.offset,
                    normalized_qualified_name: norm_q,
                    canonical_signature: norm_sig,
                    mangled_name: None,
                    internal_linkage: false,
                    summary: item.summary.clone(),
                },
                true,
            );
        }
    }
    let mut remaining_decls: Vec<VerifiedDeclItem<'_>> = Vec::with_capacity(decl_items.len());
    let mut cross_tu_links: BTreeMap<String, Value> = BTreeMap::new();
    for item in decl_items {
        let is_bodyless = !item.summary.has_body
            && !item.summary.is_defaulted
            && !item.summary.is_deleted
            && !item.summary.is_pure_virtual
            && item.summary.kind != "CXXDeductionGuideDecl";
        if is_bodyless {
            if let Some(def) = cross_tu_index.resolve(
                item.target,
                &item.summary,
                item.mangled_name.as_deref(),
            ) {
                let resolved_def_sha =
                    if let Some((def_include, def_deps)) = tu_probe_cache.get(&def.def_file) {
                        Some((def_include.source_sha256.clone(), Some((def_include, def_deps))))
                    } else {
                        header_deps
                            .get(&def.def_file)
                            .map(|sha| (sha.clone(), None))
                    };
                if let Some((def_source_sha, maybe_tu_probe)) = resolved_def_sha {
                    let def_files = [
                        item.sidecar.source_relpath.clone(),
                        def.def_file.clone(),
                    ];
                    let matched: BTreeSet<String> = matcher
                        .match_target(
                            std::slice::from_ref(&item.target.qualified_name),
                            &def_files,
                            None,
                            root,
                        )
                        .into_iter()
                        .map(|e| e.id.clone())
                        .collect();
                    match audit_cpp_exit(item.target, &def.summary, matched) {
                        Ok(Some(obligation)) => {
                            if let Some((def_include, def_deps)) = maybe_tu_probe {
                                if !source_probes.contains_key(&def.def_file) {
                                    let indices = intern_deps(def_deps);
                                    source_dep_indices.insert(def.def_file.clone(), indices);
                                    source_probes.insert(def.def_file.clone(), def_include.clone());
                                }
                            }
                            cross_tu_links.insert(
                                item.target.bind.id.clone(),
                                json!({
                                    "decl_file": item.sidecar.source_relpath,
                                    "decl_source_sha256": item.source_sha256,
                                    "def_file": def.def_file,
                                    "def_line": def.def_line,
                                    "def_col": def.def_col,
                                    "def_offset": def.def_offset,
                                    "def_source_sha256": def_source_sha,
                                }),
                            );
                            verified_items.push(VerifiedExitItem {
                                target: item.target,
                                sidecar: item.sidecar,
                                source_sha256: item.source_sha256,
                                summary: def.summary.clone(),
                                obligation,
                                cross_tu_def: Some(CrossTuLink {
                                    def_file: def.def_file.clone(),
                                    def_line: def.def_line,
                                    def_source_sha256: def_source_sha,
                                }),
                            });
                            continue;
                        }
                        Ok(None) => {}
                        Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
                            target_id,
                            qualified_name,
                        }) => {
                            violations.push(format!(
                                "uncaught CXXThrowExpr under `//@ throws false` (cross-TU {}): {qualified_name} ({target_id})",
                                def.def_file
                            ));
                            continue;
                        }
                        Err(CppExitViolation::FsmViolation { detail, .. }) => {
                            violations.push(detail);
                            continue;
                        }
                    }
                }
            }
        }
        remaining_decls.push(item);
    }
    let mut decl_items = remaining_decls;
    let cross_tu_linked_count = cross_tu_links.len();
    drop(header_deps);
    drop(tu_probe_cache);
    drop(cross_tu_index);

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

    type ChunkProofResult = Result<(usize, Value, Vec<String>), CppError>;
    // 3. Parallel chunked dual-kernel AnTT verification (`Cleanup.antt` + `External.antt`).
    let chunk_indices: Vec<(usize, usize, usize)> = verified_items
        .chunks(CHUNK_SIZE)
        .enumerate()
        .map(|(chunk_idx, slice)| {
            let start = chunk_idx * CHUNK_SIZE;
            (chunk_idx, start, start + slice.len())
        })
        .collect();

    let antt_queue = Mutex::new(VecDeque::from(chunk_indices));
    let antt_results: Mutex<Vec<ChunkProofResult>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..subprocess_worker_count {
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
                        "cross_tu_def_file": i.cross_tu_def.as_ref().map(|d| d.def_file.as_str()),
                        "cross_tu_def_line": i.cross_tu_def.as_ref().map(|d| d.def_line),
                        "cross_tu_def_sha256": i.cross_tu_def.as_ref().map(|d| d.def_source_sha256.as_str()),
                        "contract_sha256": i.target.block_sha256,
                        "ast_body_sha256": i.summary.ast_body_sha256,
                        "exit_class": i.obligation.exit_class,
                    })).collect::<Vec<_>>(),
                });
                let project_name = format!("cpp_exits_c{chunk_idx}");
                let res = (|| -> Result<(usize, Value, Vec<String>), CppError> {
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

    // 3b. Interprocedural Tarjan SCC + bottom-up well-founded closure across verified targets (#538).
    // Resolve exact owner-qualified callees (`Owner::method`) and real RAII destructors (`Owner::~Class`)
    // first, falling back to bare names only for genuinely unqualified dependent calls, while admitting
    // explicitly audited terminating C++ standard-library primitives (`cpp_stdlib`).
    // Preserve pointer/reference/const qualifiers when comparing C++ overload
    // parameter types so `T&&`, `const T&`, `T&`, and `const T&&` (e.g.
    // `make_exception_future` overloads) resolve unambiguously without fake cliques.
    fn normalize_overload_param_type(raw: &str) -> String {
        let trimmed = raw.trim();
        let ref_suffix = if trimmed.ends_with("&&") {
            "&&"
        } else if trimmed.ends_with('&') {
            "&"
        } else if trimmed.ends_with('*') {
            "*"
        } else {
            ""
        };
        let is_const = trimmed.starts_with("const ")
            || trimmed.contains(" const&")
            || trimmed.contains(" const &")
            || trimmed.contains(" const&&")
            || trimmed.contains(" const &&")
            || trimmed.contains(" const*");
        let base = normalize_cpp_type_name(trimmed);
        match (is_const, ref_suffix) {
            (true, "") => format!("const {base}"),
            (true, s) => format!("const {base}{s}"),
            (false, "") => base,
            (false, s) => format!("{base}{s}"),
        }
    }

    fn extract_param_types_and_arity(sig: &str) -> (Vec<String>, usize) {
        if let Some(arity_str) = sig.strip_prefix("@arity:") {
            let n = arity_str.trim().parse::<usize>().unwrap_or(0);
            return (Vec::new(), n);
        }
        let Some(open) = sig.find('(') else {
            return (Vec::new(), 0);
        };
        let mut depth = 0usize;
        let mut close = None;
        for (idx, ch) in sig[open..].char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        close = Some(open + idx);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(close) = close else {
            return (Vec::new(), 0);
        };
        let inside = sig[open + 1..close].trim();
        if inside.is_empty() || inside == "void" {
            return (Vec::new(), 0);
        }
        let mut params = Vec::new();
        let mut cur = String::new();
        let mut ang = 0usize;
        let mut par = 0usize;
        for ch in inside.chars() {
            match ch {
                '<' => {
                    ang += 1;
                    cur.push(ch);
                }
                '>' => {
                    ang = ang.saturating_sub(1);
                    cur.push(ch);
                }
                '(' => {
                    par += 1;
                    cur.push(ch);
                }
                ')' => {
                    par = par.saturating_sub(1);
                    cur.push(ch);
                }
                ',' if ang == 0 && par == 0 => {
                    params.push(normalize_overload_param_type(&cur));
                    cur.clear();
                }
                _ => cur.push(ch),
            }
        }
        if !cur.trim().is_empty() {
            params.push(normalize_overload_param_type(&cur));
        }
        let arity = params.len();
        (params, arity)
    }

    struct OverloadCandidate {
        id: String,
        params: Vec<String>,
        arity: usize,
        has_variadic: bool,
        is_member: bool,
    }

    fn resolve_overloads(
        cands: &[OverloadCandidate],
        call_sigs: Option<&BTreeSet<String>>,
        self_id: &str,
        free_only: bool,
        verified_ids: &BTreeSet<String>,
        initially_closed: &BTreeSet<String>,
        out: &mut BTreeSet<String>,
    ) {
        let eligible: Vec<&OverloadCandidate> = cands
            .iter()
            .filter(|c| {
                c.id != self_id
                    && (!free_only || !c.is_member)
                    && (verified_ids.contains(&c.id) || initially_closed.contains(&c.id))
            })
            .collect();
        if eligible.is_empty() {
            return;
        }
        if call_sigs.is_none_or(BTreeSet::is_empty) {
            for c in eligible {
                out.insert(c.id.clone());
            }
            return;
        }
        for sig in call_sigs.unwrap() {
            let (call_params, call_arity) = extract_param_types_and_arity(sig);
            // Tier 1: Exact cv/ref-preserving parameter-type vector match.
            let mut tier_hits: Vec<&str> = Vec::new();
            if !call_params.is_empty() || !sig.starts_with("@arity:") {
                for c in &eligible {
                    if c.params == call_params {
                        tier_hits.push(&c.id);
                    }
                }
            }
            // Tier 2: Same arity (or variadic) with non-conflicting concrete parameter types.
            if tier_hits.is_empty() {
                for c in &eligible {
                    let arity_ok =
                        c.arity == call_arity || (c.has_variadic && call_arity + 1 >= c.arity);
                    if !arity_ok {
                        continue;
                    }
                    let types_ok = call_params.is_empty()
                        || c.params.iter().zip(call_params.iter()).all(|(dp, cp)| {
                            dp == cp
                                || dp.contains("type-parameter-")
                                || cp.contains("type-parameter-")
                                || dp.is_empty()
                                || cp.is_empty()
                        });
                    if types_ok {
                        tier_hits.push(&c.id);
                    }
                }
            }
            // Note: do NOT blindly wire incompatible arities (e.g. a 2-arg base-class call
            // `future_base::schedule(tws, state)` must never falsely connect to a 4-arg
            // derived `future::schedule(pr, func, wrapper, sl)`).
            for id in tier_hits {
                out.insert(id.to_string());
            }
        }
    }

    let mut qualified_to_ids: BTreeMap<String, Vec<OverloadCandidate>> = BTreeMap::new();
    let mut dtor_to_ids: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut verified_ids: BTreeSet<String> = BTreeSet::new();
    let mut sig_by_id: BTreeMap<&str, &str> = BTreeMap::new();
    let mut is_member_by_id: BTreeMap<&str, bool> = BTreeMap::new();
    for item in &verified_items {
        verified_ids.insert(item.target.bind.id.clone());
        sig_by_id.insert(item.target.bind.id.as_str(), item.summary.signature.as_str());
        is_member_by_id.insert(
            item.target.bind.id.as_str(),
            matches!(
                item.summary.kind.as_str(),
                "CXXMethodDecl" | "CXXConstructorDecl" | "CXXDestructorDecl" | "CXXConversionDecl"
            ),
        );
    }
    for sc in sidecars {
        for t in &sc.target_blocks {
            if t.effective_profiles.iter().any(|p| p == profile) {
                let norm_q = normalize_cpp_type_name(&t.qualified_name);
                if !norm_q.is_empty() {
                    let sig = sig_by_id
                        .get(t.bind.id.as_str())
                        .copied()
                        .unwrap_or(t.bind.canonical_signature.as_str());
                    let (params, arity) = extract_param_types_and_arity(sig);
                    let has_variadic = sig.contains("...");
                    let is_member = is_member_by_id
                        .get(t.bind.id.as_str())
                        .copied()
                        .unwrap_or(false);
                    qualified_to_ids
                        .entry(norm_q.clone())
                        .or_default()
                        .push(OverloadCandidate {
                            id: t.bind.id.clone(),
                            params,
                            arity,
                            has_variadic,
                            is_member,
                        });
                }
                let (owner, tail) =
                    contracts_sidecar::hygiene::split_owner_and_fn(&t.qualified_name);
                let norm_owner = normalize_cpp_type_name(&owner);
                let bare = tail.split('<').next().unwrap_or(&tail).trim().to_string();
                if bare.starts_with('~') && !norm_owner.is_empty() {
                    dtor_to_ids
                        .entry(norm_owner.clone())
                        .or_default()
                        .push(t.bind.id.clone());
                }
            }
        }
    }
    let mut initially_closed: BTreeSet<String> = entries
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
    for decl in &decl_items {
        initially_closed.insert(decl.target.bind.id.clone());
    }
    let cg_nodes: Vec<CallGraphNode> = verified_items
        .iter()
        .map(|item| {
            let mut local_callees = BTreeSet::new();
            let self_id = item.target.bind.id.as_str();
            if item.summary.is_directly_self_recursive {
                local_callees.insert(self_id.to_string());
            }
            // 1. Exact owner-qualified callees (`Owner::method`) with Clang AST
            // signature/arity overload resolution — avoids cross-class collisions
            // and fake mutual-cycle cliques among delegating C++ overloads.
            for qcallee in &item.summary.qualified_first_party_callees {
                let norm = normalize_cpp_type_name(qcallee);
                let call_sigs = item.summary.callee_signatures.get(qcallee);
                if let Some(cands) = qualified_to_ids.get(&norm) {
                    resolve_overloads(
                        cands,
                        call_sigs,
                        self_id,
                        false,
                        &verified_ids,
                        &initially_closed,
                        &mut local_callees,
                    );
                }
            }
            // 2. Unqualified C++ scope-chain lookup (`[basic.lookup.unqual]`):
            // Walk from caller's innermost enclosing class/namespace outward
            // (`A::B::C::bare`, `A::B::bare`, `A::bare`, `bare`), resolving exact
            // overloads by call-site Clang signature/arity.
            let (caller_owner, _) =
                contracts_sidecar::hygiene::split_owner_and_fn(&item.target.qualified_name);
            let norm_caller_owner = normalize_cpp_type_name(&caller_owner);
            for (callee_name, free_only) in item
                .summary
                .first_party_callees
                .iter()
                .map(|c| (c, false))
                .chain(item.summary.free_first_party_callees.iter().map(|c| (c, true)))
            {
                let bare = callee_name
                    .split('<')
                    .next()
                    .unwrap_or(callee_name)
                    .trim();
                if bare.is_empty() || is_audited_terminating_std_callee(bare) {
                    continue;
                }
                let call_sigs = item.summary.callee_signatures.get(callee_name);
                let mut scope = norm_caller_owner.as_str();
                let mut resolved = false;
                while !scope.is_empty() {
                    let cand = format!("{scope}::{bare}");
                    if let Some(cands) = qualified_to_ids.get(&cand) {
                        let has_matching_kind =
                            !free_only || cands.iter().any(|c| !c.is_member);
                        if has_matching_kind {
                            resolve_overloads(
                                cands,
                                call_sigs,
                                self_id,
                                free_only,
                                &verified_ids,
                                &initially_closed,
                                &mut local_callees,
                            );
                            resolved = true;
                            break;
                        }
                    }
                    scope = match scope.rsplit_once("::") {
                        Some((parent, _)) => parent,
                        None => "",
                    };
                }
                if !resolved {
                    if let Some(cands) = qualified_to_ids.get(bare) {
                        resolve_overloads(
                            cands,
                            call_sigs,
                            self_id,
                            free_only,
                            &verified_ids,
                            &initially_closed,
                            &mut local_callees,
                        );
                    }
                }
            }
            // 3. Real non-trivial RAII destructor callees (`Owner::~Class`).
            let mut destructor_callees = BTreeSet::new();
            for dty in &item.summary.destructor_types {
                let norm_dty = normalize_cpp_type_name(dty);
                if let Some(ids) = dtor_to_ids.get(&norm_dty) {
                    for id in ids {
                        if verified_ids.contains(id) || initially_closed.contains(id) {
                            destructor_callees.insert(id.clone());
                        }
                    }
                }
            }
            let (
                has_concurrent_protocol_sync,
                has_unmodeled_std,
                has_unmodeled_process_ext,
                has_protocol_quiescence_loop,
            ) = classify_protocol_closure_eligibility(
                item.target,
                &item.summary,
                &item.obligation.matched_boundaries,
            )?;
            let has_valid_loop_decreases = item
                .target
                .decreases()
                .iter()
                .any(|c| validate_decreases_against_ast(&c.text, &item.summary, false));
            let has_valid_rec_decreases = item
                .target
                .decreases()
                .iter()
                .any(|c| validate_decreases_against_ast(&c.text, &item.summary, true));
            let loops_well_founded = !item.summary.has_loops
                || (item.summary.bounded_loop_count > 0 && item.summary.unbounded_loop_count == 0)
                || has_valid_loop_decreases
                || has_protocol_quiescence_loop;
            let fsm_well_founded = item
                .summary
                .fsm
                .as_ref()
                .is_some_and(|f| f.bounds_verified && f.termination_verified);
            Ok(CallGraphNode {
                id: item.target.bind.id.clone(),
                is_acyclic: loops_well_founded
                    && (!item.summary.has_goto
                        || fsm_well_founded
                        || has_valid_loop_decreases
                        || has_protocol_quiescence_loop)
                    && (!item.summary.has_control_flow_asm || has_protocol_quiescence_loop),
                has_external_callees: has_unmodeled_process_ext || has_unmodeled_std,
                has_external_destructor: !item.summary.external_destructors.is_empty(),
                has_concurrent_protocol_sync,
                has_well_founded_measure: has_valid_rec_decreases,
                local_callees,
                destructor_callees,
            })
        })
        .collect::<Result<Vec<_>, CppError>>()?;
    let closure = compute_acyclic_closure(&cg_nodes, &initially_closed);

    // 3c. Independent three-tier C++ progress verification via `asynchronous/Temporal.antt`
    // (`progress.discharged_by_safety == false` enforced everywhere).
    let mut progress_obligations: Vec<Option<CppProgressObligation>> =
        Vec::with_capacity(verified_items.len());
    let mut tier0_count = 0usize;
    let mut tier1_count = 0usize;
    let mut tier2_count = 0usize;
    let mut unproved_progress_count = 0usize;
    let mut closed_verified_count = 0usize;
    let mut closed_well_founded_verified_count = 0usize;
    let mut closed_concurrent_protocol_verified_count = 0usize;
    let mut cyclic_verified_count = 0usize;

    let mut target_records = ExitTargetDigest::new();
    for (item, theorem) in verified_items.iter().zip(all_theorems.iter()) {
        *class_counts
            .entry(item.obligation.exit_class.as_str().to_string())
            .or_default() += 1;
        let is_cyclic = closure.cyclic_nodes.contains(&item.target.bind.id);
        let is_closed_acyclic = closure.closed_acyclic_nodes.contains(&item.target.bind.id);
        let is_closed_well_founded = closure
            .closed_well_founded_recursive_nodes
            .contains(&item.target.bind.id);
        let is_closed_concurrent = closure
            .closed_concurrent_protocol_nodes
            .contains(&item.target.bind.id);
        if is_closed_acyclic {
            closed_verified_count += 1;
        }
        if is_closed_well_founded {
            closed_well_founded_verified_count += 1;
        }
        if is_closed_concurrent {
            closed_concurrent_protocol_verified_count += 1;
        }
        if is_cyclic {
            cyclic_verified_count += 1;
        }
        let dec_clauses: Vec<&str> = item
            .target
            .decreases()
            .iter()
            .map(|c| c.text.as_str())
            .collect();
        let prog_clauses: Vec<&str> = item
            .target
            .progress_clauses()
            .iter()
            .map(|c| c.text.as_str())
            .collect();
        let prog = classify_cpp_progress_with_clauses(
            &item.target.bind.id,
            &item.target.qualified_name,
            &item.summary,
            is_cyclic,
            is_closed_acyclic || is_closed_well_founded,
            is_closed_concurrent,
            &dec_clauses,
            &prog_clauses,
        )
        .map_err(fail)?;
        match prog.as_ref().map(|p| p.tier) {
            Some(
                CppProgressTier::AcyclicSyncTermination
                | CppProgressTier::BoundedLoopTermination
                | CppProgressTier::WellFoundedRecursionTermination
                | CppProgressTier::FsmMonotonicCursorTermination,
            ) => tier0_count += 1,
            Some(
                CppProgressTier::CoroutineFairResumption
                | CppProgressTier::FutureContinuationFairResumption,
            ) => tier1_count += 1,
            Some(
                CppProgressTier::ConcurrentSyncProtocol
                | CppProgressTier::ProtocolEventualQuiescence,
            ) => tier2_count += 1,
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
            "closure_verified": is_closed_acyclic,
            "closure_well_founded_recursive_verified": is_closed_well_founded,
            "closure_concurrent_protocol_verified": is_closed_concurrent,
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
        "tier2_count": tier2_count,
        "unproved_progress_count": unproved_progress_count,
        "total_progress_checked": tier0_count + tier1_count + tier2_count,
    });
        let mut sample_unmodeled_std = BTreeSet::new();
        let mut unclosed_loop = 0usize;
        let mut unclosed_std = 0usize;
        let mut unclosed_dtor = 0usize;
        let mut unclosed_trans = 0usize;
        for (item, node) in verified_items.iter().zip(cg_nodes.iter()) {
            if closure.is_closed(&node.id) || closure.cyclic_nodes.contains(&node.id) {
                continue;
            }
            if !node.is_acyclic {
                unclosed_loop += 1;
            }
            let unmod_std: Vec<&String> = item
                .summary
                .std_callees
                .iter()
                .filter(|c| !is_audited_terminating_std_callee(c))
                .collect();
            if !unmod_std.is_empty() {
                unclosed_std += 1;
                for s in unmod_std {
                    sample_unmodeled_std.insert(s.clone());
                }
            }
            if !item.summary.external_destructors.is_empty() {
                unclosed_dtor += 1;
            }
            if node.is_acyclic && !node.has_external_callees && !node.has_external_destructor {
                unclosed_trans += 1;
            }
        }
        let mut rev_graph: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for node in &cg_nodes {
            for c in node.local_callees.iter().chain(&node.destructor_callees) {
                rev_graph.entry(c.as_str()).or_default().push(node.id.as_str());
            }
        }
        let mut root_blockers: Vec<(usize, String, &'static str)> = Vec::new();
        for (item, node) in verified_items.iter().zip(cg_nodes.iter()) {
            if closure.is_closed(&node.id) {
                continue;
            }
            let reason = if closure.cyclic_nodes.contains(&node.id) {
                Some("cycle")
            } else if !node.is_acyclic {
                Some("loop_or_asm")
            } else if node.has_external_callees {
                Some("ext_or_std")
            } else if node.has_external_destructor {
                Some("ext_dtor")
            } else {
                None
            };
            if let Some(r) = reason {
                let mut visited: BTreeSet<&str> = BTreeSet::from([node.id.as_str()]);
                let mut q = VecDeque::from([node.id.as_str()]);
                while let Some(cur) = q.pop_front() {
                    if let Some(callers) = rev_graph.get(cur) {
                        for &caller in callers {
                            if visited.insert(caller) {
                                q.push_back(caller);
                            }
                        }
                    }
                }
                root_blockers.push((
                    visited.len().saturating_sub(1),
                    format!("{} ({})", item.target.qualified_name, item.sidecar.source_relpath),
                    r,
                ));
            }
        }
        root_blockers.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let top_blockers: Vec<String> = root_blockers
            .into_iter()
            .take(15)
            .map(|(n, name, r)| format!("{n} callers <- [{r}] {name}"))
            .collect();
        let closure_summary = json!({
            "closed_acyclic_count": closed_verified_count,
            "closed_well_founded_recursive_count": closed_well_founded_verified_count,
            "closed_concurrent_protocol_count": closed_concurrent_protocol_verified_count,
            "total_closed_count": closed_verified_count
                + closed_well_founded_verified_count
                + closed_concurrent_protocol_verified_count,
            "cyclic_count": cyclic_verified_count,
            "initially_closed_seed_count": initially_closed.len(),
            "unclosed_loop": unclosed_loop,
            "unclosed_unmodeled_std": unclosed_std,
            "unclosed_ext_dtor": unclosed_dtor,
            "unclosed_transitive": unclosed_trans,
            "sample_unmodeled_std": sample_unmodeled_std.into_iter().take(25).collect::<Vec<_>>(),
            "top_blockers": top_blockers,
        });
    let progress_project = build_cpp_progress_project(
        "cpp_progress",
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
    let expected_progress_theorems = progress_project.shown_theorems.len();
    if progress_receipt.verdict != DualKernelVerdict::Passed
        || progress_receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || progress_receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
        || progress_receipt.dual_kernel.shown_theorems != progress_project.shown_theorems
        || progress_receipt.dual_kernel.axioms_none_count != expected_progress_theorems
        || progress_receipt.allow_axioms_used
        || progress_receipt.allow_holes_used
    {
        return Err(fail(format!(
            "C++ progress dual-kernel AnTT verification failed in {profile} (verdict={:?}, axioms_none={}/{}): {:?}",
            progress_receipt.verdict,
            progress_receipt.dual_kernel.axioms_none_count,
            expected_progress_theorems,
            progress_receipt.elaboration
        )));
    }

    // 3d. General L3 source contracts. Keep semantic proofs distinct from
    // structural audits, including isolated headers without a selected TU.
    let existing_source_contract: BTreeSet<String> = entries
        .iter()
        .filter(|e| e.profile_id == profile && e.facts.contains_key(&Kind::SourceContract))
        .map(|e| e.target_id.clone())
        .collect();
    let mut func_items: Vec<(usize, CppFunctionalObligation)> = Vec::new();
    let mut func_unverified: Vec<CppFunctionalUnverified> = Vec::new();
    let mut func_violations: Vec<String> = Vec::new();
    let mut counterexamples = BTreeMap::new();
    let mut func_family_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, item) in verified_items.iter().enumerate() {
        if existing_source_contract.contains(&item.target.bind.id) {
            continue;
        }
        let is_closed = closure.closed_acyclic_nodes.contains(&item.target.bind.id);
        let (file, digest) = item
            .cross_tu_def
            .as_ref()
            .map_or((&item.sidecar.source_relpath, &item.source_sha256), |d| {
                (&d.def_file, &d.def_source_sha256)
            });
        let result =
            if loaded_compile_db.is_some() && !cdb_entries_by_rel.contains_key(file.as_str()) {
                let mut audit = audit_cpp_functional(
                    item.target,
                    &item.summary,
                    is_closed,
                    &item.obligation.matched_boundaries,
                );
                if let Ok(CppFunctionalAuditOutcome::Audited(obl)) = &mut audit {
                    obl.premises.insert(format!(
                        "semantic-unsupported:no compilation command for {file}"
                    ));
                }
                audit
            } else {
                verify_live_cpp_functional(
                    item.target,
                    &item.summary,
                    is_closed,
                    &item.obligation.matched_boundaries,
                    profile,
                    digest,
                )
            };
        match result {
            Ok(CppFunctionalAuditOutcome::Audited(obl)) => {
                *func_family_counts
                    .entry(obl.family.as_str().to_string())
                    .or_default() += 1;
                func_items.push((idx, obl));
            }
            Ok(CppFunctionalAuditOutcome::Unverified(unv)) => {
                if unv.proof_status == ProofStatus::ToolError {
                    return Err(fail(unv.diagnostic));
                }
                func_unverified.push(unv);
            }
            Ok(CppFunctionalAuditOutcome::NotApplicable) => {}
            Err(CppFunctionalViolation::NullReturnUnderNonnullEnsures {
                target_id,
                qualified_name,
            }) => func_violations.push(format!(
                "return nullptr contradicts `ensures result != nullptr`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::MutationUnderUnchangedSelf {
                target_id,
                qualified_name,
            }) => func_violations.push(format!(
                "receiver mutation contradicts `ensures self == old(self)`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::ReturnFieldMismatch {
                target_id,
                qualified_name,
                expected_field,
                observed_field,
            }) => func_violations.push(format!(
                "getter field mismatch ({observed_field} != {expected_field}): {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::ReturnParamMismatch {
                target_id,
                qualified_name,
                expected_param,
                observed_param,
            }) => func_violations.push(format!(
                "return parameter mismatch ({observed_param} != {expected_param}): {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::PreservedFieldMutated {
                target_id,
                qualified_name,
                field,
            }) => func_violations.push(format!(
                "preserved field `{field}` mutated despite `self.{field} == old(self.{field})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::UnwrittenFieldEnsures {
                target_id,
                qualified_name,
                expected_field,
                observed_fields,
            }) => func_violations.push(format!(
                "ensures field `{expected_field}` was not written/initialized (observed {:?}): {qualified_name} ({target_id})",
                observed_fields
            )),
            Err(CppFunctionalViolation::FsmSafetyViolation { detail, .. }) => {
                func_violations.push(detail)
            }
            Err(CppFunctionalViolation::MissingBitmaskBounds {
                target_id,
                qualified_name,
                expected_mask,
            }) => func_violations.push(format!(
                "missing bitwise mask bounds on `{expected_mask}` required by `bounded_by_mask({expected_mask})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::MissingAcquireBarrier {
                target_id,
                qualified_name,
                expected_target,
            }) => func_violations.push(format!(
                "missing acquire memory barrier on `{expected_target}` required by `acquire_load({expected_target})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::MissingReleaseBarrier {
                target_id,
                qualified_name,
                expected_target,
            }) => func_violations.push(format!(
                "missing release memory barrier on `{expected_target}` required by `release_store({expected_target})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::MissingEmittedValue {
                target_id,
                qualified_name,
                target,
                expected_value,
            }) => func_violations.push(format!(
                "missing emitted value `{expected_value}` on `{target}` required by `emits_value({target}, {expected_value})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::ExcessiveSequentialCalls {
                target_id,
                qualified_name,
                callee,
                observed_max_calls,
            }) => func_violations.push(format!(
                "callee `{callee}` invoked {observed_max_calls} times on a single path, violating `calls_at_most_once({callee})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::MissingRequiredCall {
                target_id,
                qualified_name,
                callee,
            }) => func_violations.push(format!(
                "required callee `{callee}` never invoked, violating `calls_at_least_once({callee})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::ForbiddenPostCallAccess {
                target_id,
                qualified_name,
                callee,
                accessed_target,
            }) => func_violations.push(format!(
                "forbidden post-call access to `{accessed_target}` after `{callee}`, violating `no_access_after({callee}, {accessed_target})`: {qualified_name} ({target_id})"
            )),
            Err(CppFunctionalViolation::VcRefuted {
                target_id,
                qualified_name,
                counterexample,
            }) => func_unverified.push(refuted_target(
                target_id,
                qualified_name,
                counterexample,
                &mut counterexamples,
            )),
        }
    }
    if !func_violations.is_empty() {
        return Err(fail(format!(
            "C++ L3 functional contract contradiction(s) in {profile}: {}",
            func_violations.join("; ")
        )));
    }

    // Keep same-strength obligations adjacent even when target IDs alternate.
    // Retain the original item index for attaching each theorem to its target.
    func_items.sort_by_key(|(_, o)| o.theorem_strength);
    let mut func_targets = Vec::with_capacity(func_items.len());
    for (idx, o) in &func_items {
        let item = &verified_items[*idx];
        func_targets.push(json!({
            "target_id": item.target.bind.id,
            "qualified_name": item.target.qualified_name,
            "source_file": item.sidecar.source_relpath,
            "source_sha256": item.source_sha256,
            "cross_tu_def_file": item.cross_tu_def.as_ref().map(|d| &d.def_file),
            "cross_tu_def_sha256": item.cross_tu_def.as_ref().map(|d| &d.def_source_sha256),
            "contract_sha256": item.target.block_sha256,
            "ast_body_sha256": item.summary.ast_body_sha256,
            "theorem_strength": o.theorem_strength,
            "functional_sha256": canonical_json_sha256(o)?,
        }));
    }
    let command_digests = compile_db_tu_args
        .iter()
        .map(|(file, args)| Ok((file, canonical_json_sha256(args)?)))
        .collect::<Result<BTreeMap<_, _>, CppError>>()?;
    let compilation_sha256 = canonical_json_sha256(&(
        crate::CLANG_SHA256,
        &flags,
        &compile_db_sha256,
        &command_digests,
        &header_probe_inputs,
        &source_probes,
    ))?;
    let mut func_chunk_indices = Vec::new();
    let mut start = 0;
    for group in func_items.chunk_by(|a, b| a.1.theorem_strength == b.1.theorem_strength) {
        for chunk in group.chunks(CHUNK_SIZE) {
            func_chunk_indices.push((func_chunk_indices.len(), start, start + chunk.len()));
            start += chunk.len();
        }
    }
    let func_queue = Mutex::new(VecDeque::from(func_chunk_indices));
    let func_results: Mutex<Vec<ChunkProofResult>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..subprocess_worker_count {
            scope.spawn(|| loop {
                let next = { func_queue.lock().expect("func queue").pop_front() };
                let Some((chunk_idx, start, end)) = next else {
                    break;
                };
                let slice = &func_items[start..end];
                let obligations: Vec<CppFunctionalObligation> =
                    slice.iter().map(|(_, o)| o.clone()).collect();
                let chunk_evidence = json!({
                    "profile": profile,
                    "chunk": chunk_idx,
                    "compilation_sha256": compilation_sha256,
                    "targets": &func_targets[start..end],
                });
                let project_name = format!("cpp_func_c{chunk_idx}");
                let res = (|| -> Result<(usize, Value, Vec<String>), CppError> {
                    let project =
                        build_cpp_functional_project(&project_name, &chunk_evidence, &obligations)
                            .map_err(fail)?;
                    let receipt = runner.verify_project(&project)?;
                    receipt.verify_integrity()?;
                    if receipt.verdict != DualKernelVerdict::Passed
                        || receipt.tools.antt_sha256 != crate::ANTT_SHA256
                        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
                        || receipt.dual_kernel.shown_theorems != project.shown_theorems
                        || receipt.dual_kernel.axioms_none_count != project.shown_theorems.len()
                        || receipt.allow_axioms_used
                        || receipt.allow_holes_used
                    {
                        return Err(fail(format!(
                            "C++ L3 functional dual-kernel AnTT chunk {chunk_idx} failed (verdict={:?}, axioms_none={}/{}): {:?}",
                            receipt.verdict,
                            receipt.dual_kernel.axioms_none_count,
                            project.shown_theorems.len(),
                            receipt.elaboration
                        )));
                    }
                    Ok((
                        chunk_idx,
                        json!({"receipt": receipt, "inputs": chunk_evidence, "obligations": obligations}),
                        project.shown_theorems,
                    ))
                })();
                func_results.lock().expect("func results").push(res);
            });
        }
    });
    let mut func_receipts_raw = Vec::new();
    for res in func_results.into_inner().expect("func results") {
        func_receipts_raw.push(res?);
    }
    func_receipts_raw.sort_by_key(|(idx, _, _)| *idx);
    let mut func_chunk_receipts = Vec::with_capacity(func_receipts_raw.len());
    let mut func_theorems: Vec<String> = Vec::with_capacity(func_items.len());
    for (_, receipt, theorems) in func_receipts_raw {
        func_chunk_receipts.push(receipt);
        func_theorems.extend(theorems);
    }
    let mut func_by_item_idx = BTreeMap::new();
    let mut names = func_theorems.into_iter();
    for (item_idx, obl) in func_items {
        let count = obl.vc_results.len().max(1);
        let theorems = names.by_ref().take(count).collect::<Vec<_>>();
        if theorems.len() != count {
            return Err(fail("incomplete functional theorem set"));
        }
        func_by_item_idx.insert(item_idx, (obl, theorems));
    }
    if names.next().is_some() {
        return Err(fail("unexpected functional theorem"));
    }
    let structural_ast_audit_count = func_by_item_idx
        .values()
        .filter(|(o, _)| o.theorem_strength == TheoremStrength::StructuralAstAudit)
        .count();
    let semantic_vc_proved_count = func_by_item_idx
        .values()
        .filter(|(o, _)| o.theorem_strength == TheoremStrength::SemanticVcProved)
        .count();
    let unlowered_clause_count: usize = func_unverified
        .iter()
        .map(|u| u.unlowered_clause_count)
        .sum();
    let functional_summary = json!({
        "targets": func_targets,
        "verified_count": func_by_item_idx.len(),
        "structural_ast_audit_count": structural_ast_audit_count,
        "semantic_vc_proved_count": semantic_vc_proved_count,
        "unverified_target_count": func_unverified.len(),
        "refuted_count": counterexamples.len(),
        "counterexamples": counterexamples,
        "unlowered_clause_count": unlowered_clause_count,
        "family_counts": func_family_counts,
        "unverified_targets": func_unverified,
    });

    // 3e. General L4 M2 executable preservation (`#542`):
    // Compile the batched header probe and every unique verified source TU via
    // pinned Clang 22.1.8 into authentic LLVM IR (`.ll`) + x86-64 ELF64 (`.o`)
    // objects, then discharge batched constructive dual-kernel
    // `verification/Preservation.antt::refines` proofs (0 axioms, 0 holes)
    // for all L3 `Kind::SourceContract` targets.
    let existing_sc_receipts: BTreeMap<String, String> = entries
        .iter()
        .filter(|e| e.profile_id == profile)
        .filter_map(|e| {
            e.facts
                .get(&Kind::SourceContract)
                .map(|f| (e.target_id.clone(), f.receipt_sha256.clone()))
        })
        .collect();
    type M2UnitSpec = (String, Vec<std::path::PathBuf>, Option<Vec<String>>);
    let mut m2_compile_units: BTreeMap<String, M2UnitSpec> = BTreeMap::new();
    if header_probe_inputs.is_some() {
        m2_compile_units.insert(
            "__headers__".to_string(),
            (header_probe_source.clone(), vec![root.join("include")], None),
        );
    }
    for (rel, probe) in &source_probes {
        let unit = probe_relpath(project, rel).to_string();
        if let Some(c_args) = compile_db_tu_args.get(rel) {
            let abs_path = strict_contained_path(root, rel)?;
            // For M2 LLVM IR / ELF64 object compilation, compile `-x c-header` / `-x c++-header`
            // entries as translation units (`-x c` / `-x c++`) so Clang emits IR/ELF rather than PCH.
            let m2_args: Vec<String> = c_args
                .iter()
                .map(|arg| match arg.as_str() {
                    "c-header" => "c".to_string(),
                    "c++-header" => "c++".to_string(),
                    _ => arg.clone(),
                })
                .collect();
            m2_compile_units.entry(unit).or_insert_with(|| {
                (
                    format!("#include \"{}\"\n", abs_path.display()),
                    Vec::new(),
                    Some(m2_args),
                )
            });
        } else {
            m2_compile_units.entry(unit).or_insert_with(|| {
                (
                    probe.probe.clone(),
                    vec![root.to_path_buf(), root.join("include"), root.join("src")],
                    None,
                )
            });
        }
    }
    // Pre-group L3 functional targets by M2 compilation unit so each worker can
    // compile one TU, immediately resolve per-target DWARF/ELF symbol bindings,
    // seal a compact `CompiledTuSummary`, and drop the full DWARF/ELF tables
    // before moving on — keeping peak RSS well below the 4.0 GiB Seastar budget!
    let func_summary_sha = canonical_json_sha256(&functional_summary)?;
    let mut m2_targets_by_unit: BTreeMap<String, Vec<(usize, String)>> = BTreeMap::new();
    for (idx, item) in verified_items.iter().enumerate() {
        let sc_receipt = if let Some(r) = existing_sc_receipts.get(&item.target.bind.id) {
            r.clone()
        } else if func_by_item_idx.contains_key(&idx) {
            func_summary_sha.clone()
        } else {
            continue;
        };
        let unit_key = if let Some(link) = &item.cross_tu_def {
            if source_probes.contains_key(&link.def_file) {
                probe_relpath(project, &link.def_file)
            } else {
                "__headers__"
            }
        } else if source_probes.contains_key(&item.sidecar.source_relpath) {
            probe_relpath(project, &item.sidecar.source_relpath)
        } else {
            "__headers__"
        };
        m2_targets_by_unit
            .entry(unit_key.to_string())
            .or_default()
            .push((idx, sc_receipt));
    }

    let m2_unit_queue = Mutex::new(VecDeque::from(
        m2_compile_units
            .into_iter()
            .collect::<Vec<(String, M2UnitSpec)>>(),
    ));
    type M2UnitResult =
        Result<(String, CompiledTuSummary, Vec<(usize, CppM2PreservationObligation)>), CppError>;
    let m2_unit_results: Mutex<Vec<M2UnitResult>> = Mutex::new(Vec::new());
    // Cap concurrent heavy Clang LLVM IR + ELF compilations at `worker_count` (4)
    // to keep simultaneous debug-mode (-O0 -fsanitize=address,undefined) Clang
    // subprocess memory and in-process ELF/DWARF working set bounded.
    let m2_worker_count = worker_count;
    std::thread::scope(|scope| {
        for _ in 0..m2_worker_count {
            scope.spawn(|| loop {
                let next = { m2_unit_queue.lock().expect("m2 unit queue").pop_front() };
                let Some((unit_name, (probe_src, inc_dirs, custom_flags))) = next else {
                    break;
                };
                let inc_refs: Vec<&Path> =
                    inc_dirs.iter().map(std::path::PathBuf::as_path).collect();
                let res = (|| -> M2UnitResult {
                    let (unit_compiler, unit_flags): (&CompilerIdentity, &[String]) =
                        match custom_flags.as_deref() {
                            Some(cf) => (c_compiler.as_ref().unwrap_or(&compiler), cf),
                            None => (&compiler, &flags),
                        };
                    let tu_arts = compile_and_inspect_tu(
                        unit_compiler,
                        unit_flags,
                        &inc_refs,
                        &unit_name,
                        &probe_src,
                    )
                    .map_err(fail)?;
                    let mut unit_obligations = Vec::new();
                    if let Some(unit_targets) = m2_targets_by_unit.get(&unit_name) {
                        unit_obligations.reserve(unit_targets.len());
                        for (idx, sc_receipt) in unit_targets {
                            let item = &verified_items[*idx];
                            let sym_source_file = item
                                .cross_tu_def
                                .as_ref()
                                .map(|d| d.def_file.as_str())
                                .unwrap_or(&item.sidecar.source_relpath);
                            let binding = tu_arts.resolve_symbol_binding(
                                sym_source_file,
                                item.summary.line,
                                &item.target.qualified_name,
                            );
                            let mut premises = BTreeSet::from([
                                project.boundaries.compiler_boundary_id.clone(),
                                format!(
                                    "Authentic pinned Clang LLVM IR ({}) and x86-64 ELF64 object ({}) verified via dual-kernel Preservation.antt::refines [symbol-binding={}].",
                                    &tu_arts.llvm_ir_sha256[..16],
                                    &tu_arts.object_sha256[..16],
                                    binding.kind.as_str(),
                                ),
                            ]);
                            for b in &item.obligation.matched_boundaries {
                                premises.insert(format!("boundary:{b}"));
                            }
                            if let Some(ref w) = binding.asm_witness {
                                premises.insert(format!(
                                    "Verified x86-64 ELF64 AsmPreservationWitness (kind={}, sha256={}).",
                                    w.abi_kind.as_str(),
                                    &w.witness_sha256[..16],
                                ));
                            }
                            if let Some(ref cw) = binding.coro_witness {
                                premises.insert(format!(
                                    "Verified LLVM coro-split/HALO CoroLoweringPreservationWitness (opt={}, sha256={}).",
                                    cw.opt_profile,
                                    &cw.witness_sha256[..16],
                                ));
                            }
                            unit_obligations.push((
                                *idx,
                                CppM2PreservationObligation {
                                    profile_id: profile.to_owned(),
                                    target_id: item.target.bind.id.clone(),
                                    qualified_name: item.target.qualified_name.clone(),
                                    source_file: item.sidecar.source_relpath.clone(),
                                    ast_body_sha256: item.summary.ast_body_sha256.clone(),
                                    block_sha256: item.target.block_sha256.clone(),
                                    source_contract_receipt_sha256: sc_receipt.clone(),
                                    llvm_ir_sha256: tu_arts.llvm_ir_sha256.clone(),
                                    object_sha256: tu_arts.object_sha256.clone(),
                                    symbol_binding_kind: Some(binding.kind),
                                    elf_symbol_name: binding.elf_symbol_name,
                                    elf_symbol_sha256: binding.elf_symbol_sha256,
                                    asm_witness: binding.asm_witness,
                                    coro_witness: binding.coro_witness,
                                    tracked_raii_slots: item.summary.destructor_types.len(),
                                    has_coroutine: item.summary.has_coroutine,
                                    matched_boundaries: item.obligation.matched_boundaries.clone(),
                                    premises,
                                },
                            ));
                        }
                    }
                    let summary = tu_arts.summarize().map_err(fail)?;
                    drop(tu_arts);
                    Ok((unit_name, summary, unit_obligations))
                })();
                m2_unit_results.lock().expect("m2 unit results").push(res);
            });
        }
    });
    let mut m2_tu_artifacts: BTreeMap<String, CompiledTuSummary> = BTreeMap::new();
    let mut m2_items: Vec<(usize, CppM2PreservationObligation)> = Vec::new();
    for res in m2_unit_results.into_inner().expect("m2 unit results") {
        let (unit_name, summary, unit_obligations) = res?;
        m2_tu_artifacts.insert(unit_name, summary);
        m2_items.extend(unit_obligations);
    }
    m2_items.sort_by_key(|(idx, _)| *idx);
    drop(m2_targets_by_unit);
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        unsafe extern "C" {
            fn malloc_trim(pad: usize) -> i32;
        }
        unsafe {
            let _ = malloc_trim(0);
        }
    }

    let m2_chunk_indices: Vec<(usize, usize, usize)> = m2_items
        .chunks(CHUNK_SIZE)
        .enumerate()
        .map(|(chunk_idx, slice)| {
            let start = chunk_idx * CHUNK_SIZE;
            (chunk_idx, start, start + slice.len())
        })
        .collect();
    type M2ChunkProofResult = Result<(usize, Value, Vec<String>, String, String), CppError>;
    let m2_queue = Mutex::new(VecDeque::from(m2_chunk_indices));
    let m2_results: Mutex<Vec<M2ChunkProofResult>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..subprocess_worker_count {
            scope.spawn(|| loop {
                let next = { m2_queue.lock().expect("m2 queue").pop_front() };
                let Some((chunk_idx, start, end)) = next else {
                    break;
                };
                let slice = &m2_items[start..end];
                let obligations: Vec<CppM2PreservationObligation> =
                    slice.iter().map(|(_, o)| o.clone()).collect();
                let chunk_evidence = json!({
                    "profile": profile,
                    "chunk": chunk_idx,
                    "compiler_sha256": compiler.binary_sha256,
                    "targets": slice.iter().map(|(_, o)| json!({
                        "target_id": o.target_id,
                        "source_file": o.source_file,
                        "ast_body_sha256": o.ast_body_sha256,
                        "block_sha256": o.block_sha256,
                        "llvm_ir_sha256": o.llvm_ir_sha256,
                        "object_sha256": o.object_sha256,
                        "symbol_binding_kind": o.symbol_binding_kind,
                        "elf_symbol_name": o.elf_symbol_name,
                        "elf_symbol_sha256": o.elf_symbol_sha256,
                        "asm_witness_sha256": o.asm_witness.as_ref().map(|w| &w.witness_sha256),
                        "coro_witness_sha256": o.coro_witness.as_ref().map(|w| &w.witness_sha256),
                    })).collect::<Vec<_>>(),
                });
                let res = (|| -> Result<(usize, Value, Vec<String>, String, String), CppError> {
                    let project =
                        build_cpp_m2_preservation_project(&chunk_evidence, &obligations)
                            .map_err(fail)?;
                    let lib_src = project
                        .files
                        .get("src/Lib.antt")
                        .ok_or_else(|| fail("missing M2 Preservation src/Lib.antt"))?;
                    let lib_sha256 = sha256_bytes(lib_src.as_bytes());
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
                            "C++ L4 M2 preservation dual-kernel AnTT chunk {chunk_idx} failed (verdict={:?}, axioms_none={}/{}): {:?}",
                            receipt.verdict,
                            receipt.dual_kernel.axioms_none_count,
                            obligations.len(),
                            receipt.elaboration
                        )));
                    }
                    let receipt_val = serde_json::to_value(&receipt)?;
                    let chunk_receipt_sha256 = canonical_json_sha256(&receipt_val)?;
                    Ok((
                        chunk_idx,
                        receipt_val,
                        project.shown_theorems,
                        lib_sha256,
                        chunk_receipt_sha256,
                    ))
                })();
                m2_results.lock().expect("m2 results").push(res);
            });
        }
    });
    let mut m2_receipts_raw = Vec::new();
    for res in m2_results.into_inner().expect("m2 results") {
        m2_receipts_raw.push(res?);
    }
    m2_receipts_raw.sort_by_key(|(idx, _, _, _, _)| *idx);
    let mut m2_chunk_receipts = Vec::with_capacity(m2_receipts_raw.len());
    let mut m2_theorems: Vec<(String, String, String)> = Vec::with_capacity(m2_items.len());
    for (_, receipt, theorems, lib_sha256, chunk_receipt_sha256) in m2_receipts_raw {
        m2_chunk_receipts.push(receipt);
        for thm in theorems {
            m2_theorems.push((thm, lib_sha256.clone(), chunk_receipt_sha256.clone()));
        }
    }
    let direct_elf_symbols = m2_items
        .iter()
        .filter(|(_, o)| o.symbol_binding_kind == Some(SymbolBindingKind::DirectElfSymbol))
        .count();
    let inlined_dwarf_subprograms = m2_items
        .iter()
        .filter(|(_, o)| o.symbol_binding_kind == Some(SymbolBindingKind::InlinedDwarfSubprogram))
        .count();
    let uninstantiated_template_units = m2_items
        .iter()
        .filter(|(_, o)| {
            o.symbol_binding_kind == Some(SymbolBindingKind::UninstantiatedTemplateUnit)
        })
        .count();
    let m2_summary = json!({
        "compiled_units": m2_tu_artifacts.len(),
        "verified_targets": m2_items.len(),
        "direct_elf_symbols": direct_elf_symbols,
        "inlined_dwarf_subprograms": inlined_dwarf_subprograms,
        "uninstantiated_template_units": uninstantiated_template_units,
        "total_llvm_defined_functions": m2_tu_artifacts.values().map(|a| a.llvm_defined_functions).sum::<usize>(),
        "total_elf_symbols": m2_tu_artifacts.values().map(|a| a.elf_symbol_count).sum::<usize>(),
        "total_elf_text_bytes": m2_tu_artifacts.values().map(|a| a.elf_text_bytes).sum::<usize>(),
    });

    let inc_tree_sha = include_tree_sha256(root, &flags)?;
    decl_items.sort_by(|a, b| a.target.bind.id.cmp(&b.target.bind.id));
    let decl_count = decl_items.len();
    let evidence = json!({
        "profile": profile,
        "compiler": compiler,
        "flags": flags,
        "compile_commands_sha256": compile_db_sha256,
        "effective_command_digests": command_digests,
        "include_tree_sha256": inc_tree_sha,
        "header_probe": header_probe_source,
        "header_probe_inputs": header_probe_inputs,
        "header_dep_indices": header_dep_indices,
        "source_probes": source_probes,
        "dep_path_table": dep_path_table,
        "source_dep_indices": source_dep_indices,
        "class_counts": class_counts,
        "closure_summary": closure_summary,
        "progress_summary": progress_summary,
        "functional_summary": functional_summary,
        "m2_summary": m2_summary,
        "m2_tu_artifacts": m2_tu_artifacts,
        "cross_tu_links": cross_tu_links,
        "cross_tu_linked_count": cross_tu_linked_count,
        "verified_count": verified_count,
        "declaration_only_count": decl_count,
        "exit_targets_sha256": exit_targets_sha256,
    });
    let report = json!({
        "status": if counterexamples.is_empty() { "conditional" } else { "violated" },
        "executable_outcome": "unproved",
        "whole_project_complete": false,
        "evidence": evidence,
        "antt_chunk_receipts": chunk_receipts,
        "functional_antt_chunk_receipts": func_chunk_receipts,
        "m2_antt_chunk_receipts": m2_chunk_receipts,
        "progress_antt_receipt": progress_receipt,
    });
    let receipt_sha256 = canonical_json_sha256(&report)?;

    for ((item_idx, obl), (thm, lib_sha256, chunk_receipt_sha256)) in
        m2_items.into_iter().zip(m2_theorems)
    {
        let mut claims = BTreeSet::from([
            thm.clone(),
            format!("llvm-ir-sha256:{}", obl.llvm_ir_sha256),
            format!("elf64-object-sha256:{}", obl.object_sha256),
        ]);
        if let Some(kind) = obl.symbol_binding_kind {
            claims.insert(format!("symbol-binding:{}", kind.as_str()));
        }
        if let Some(sym) = &obl.elf_symbol_name {
            claims.insert(format!("elf64-symbol:{sym}"));
        }
        if let Some(sym_sha) = &obl.elf_symbol_sha256 {
            claims.insert(format!("elf64-symbol-sha256:{sym_sha}"));
        }
        if let Some(link) = &verified_items[item_idx].cross_tu_def {
            claims.insert(format!(
                "cross-tu-definition:{}:{}",
                link.def_file, link.def_line
            ));
        }
        let witness = M2PreservationWitness {
            profile_id: obl.profile_id,
            target_id: obl.target_id,
            ast_body_sha256: obl.ast_body_sha256,
            block_sha256: obl.block_sha256,
            llvm_ir_sha256: obl.llvm_ir_sha256,
            object_sha256: obl.object_sha256,
            symbol_binding_kind: obl.symbol_binding_kind.map(|k| k.as_str().to_string()),
            elf_symbol_name: obl.elf_symbol_name,
            elf_symbol_sha256: obl.elf_symbol_sha256,
            antt_lib_sha256: lib_sha256,
            antt_receipt_sha256: chunk_receipt_sha256,
            theorem_name: thm,
        };
        let fact = Fact {
            receipt_sha256: receipt_sha256.clone(),
            claims,
            premises: obl.premises,
        };
        m2_witnesses.push((witness, fact));
    }

    // 4. Emit verified `Kind::Exit`, `Kind::Progress`, and `Kind::SourceContract`
    //    obligations with TOCTOU source/sidecar guards, merging onto existing
    //    implementation entries from `members`/`sources`/`gate`/`decisions`/`callbacks`.
    let mut existing_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, e) in entries.iter().enumerate() {
        if e.profile_id == profile {
            existing_idx.insert(e.target_id.clone(), idx);
        }
    }
    let mut checked_files: BTreeMap<String, String> = BTreeMap::new();
    for (item_idx, ((item, theorem), prog)) in verified_items
        .into_iter()
        .zip(all_theorems)
        .zip(progress_obligations)
        .enumerate()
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
                let sha =
                    sha256_file(&strict_contained_path(contracts_root, &item.sidecar.relpath)?)?;
                checked_files.insert(item.sidecar.relpath.clone(), sha.clone());
                sha
            }
        };
        if live_src != item.source_sha256 || live_sidecar != item.sidecar.sha256 {
            return Err(fail("source or sidecar changed during exits verification"));
        }
        if let Some(link) = &item.cross_tu_def {
            let live_def = match checked_files.get(&link.def_file) {
                Some(sha) => sha.clone(),
                None => {
                    let sha = sha256_file(&strict_contained_path(root, &link.def_file)?)?;
                    checked_files.insert(link.def_file.clone(), sha.clone());
                    sha
                }
            };
            if live_def != link.def_source_sha256 {
                return Err(fail(format!(
                    "cross-TU defining source {} changed during exits verification",
                    link.def_file
                )));
            }
        }
        let is_closed_acyclic = closure.closed_acyclic_nodes.contains(&item.target.bind.id);
        let is_closed_well_founded = closure
            .closed_well_founded_recursive_nodes
            .contains(&item.target.bind.id);
        let is_closed_concurrent = closure
            .closed_concurrent_protocol_nodes
            .contains(&item.target.bind.id);
        let mut claims = BTreeSet::from([
            theorem,
            format!("exit-class:{}", item.obligation.exit_class.as_str()),
        ]);
        claims.insert(format!("ast-sha256:{}", item.summary.ast_body_sha256));
        if let Some(link) = &item.cross_tu_def {
            claims.insert(format!(
                "cross-tu-definition:{}:{}",
                link.def_file, link.def_line
            ));
        }
        if is_closed_acyclic {
            claims.insert("interprocedural-closure-verified".to_string());
        } else if is_closed_well_founded {
            claims.insert("interprocedural-well-founded-recursive-closure-verified".to_string());
        } else if is_closed_concurrent {
            claims.insert("interprocedural-concurrent-protocol-closure-verified".to_string());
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
                CppProgressTier::AcyclicSyncTermination
                | CppProgressTier::BoundedLoopTermination => {
                    p_claims.insert("cpp_progress.tier0_acyclic_descends".to_string());
                    if p.closure_verified {
                        p_claims.insert("interprocedural-closure-verified".to_string());
                    }
                }
                CppProgressTier::WellFoundedRecursionTermination => {
                    p_claims.insert(
                        "cpp_progress.tier0_well_founded_recursion_descends".to_string(),
                    );
                    if p.closure_verified {
                        p_claims.insert(
                            "interprocedural-well-founded-recursive-closure-verified".to_string(),
                        );
                    }
                }
                CppProgressTier::FsmMonotonicCursorTermination => {
                    p_claims.insert("cpp_progress.tier0_fsm_cursor_descends".to_string());
                    if p.closure_verified {
                        p_claims.insert("interprocedural-closure-verified".to_string());
                    }
                }
                CppProgressTier::CoroutineFairResumption
                | CppProgressTier::FutureContinuationFairResumption => {
                    p_claims.insert("cpp_progress.tier1_coroutine_leads".to_string());
                    p_claims.insert("cpp_progress.tier1_omission_refutes".to_string());
                }
                CppProgressTier::ConcurrentSyncProtocol => {
                    p_claims.insert(
                        "cpp_progress.tier2_concurrent_sync_leads".to_string(),
                    );
                    p_claims.insert(
                        "cpp_progress.tier2_concurrent_sync_omission_refutes".to_string(),
                    );
                    if p.closure_verified {
                        p_claims.insert(
                            "interprocedural-concurrent-protocol-closure-verified".to_string(),
                        );
                    }
                }
                CppProgressTier::ProtocolEventualQuiescence => {
                    p_claims.insert(
                        "cpp_progress.tier2_protocol_quiescence_leads".to_string(),
                    );
                    p_claims.insert(
                        "cpp_progress.tier2_protocol_quiescence_omission_refutes"
                            .to_string(),
                    );
                    if p.closure_verified {
                        p_claims.insert(
                            "interprocedural-concurrent-protocol-closure-verified".to_string(),
                        );
                    }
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
        if let Some((f_obl, f_thm)) = func_by_item_idx.remove(&item_idx) {
            let mut f_claims = BTreeSet::from([
                format!("functional-family:{}", f_obl.family.as_str()),
                format!("theorem-strength:{}", f_obl.theorem_strength.as_str()),
                format!("ast-sha256:{}", f_obl.ast_body_sha256),
            ]);
            f_claims.extend(f_thm);
            if let Some(link) = &item.cross_tu_def {
                f_claims.insert(format!(
                    "cross-tu-definition:{}:{}",
                    link.def_file, link.def_line
                ));
            }
            facts.insert(
                Kind::SourceContract,
                Fact {
                    receipt_sha256: receipt_sha256.clone(),
                    claims: f_claims,
                    premises: f_obl.premises,
                },
            );
        }
        if let Some(&idx) = existing_idx.get(&item.target.bind.id) {
            let existing = &mut entries[idx];
            if existing.qualified_name != item.target.qualified_name
                || existing.source_file != item.sidecar.source_relpath
                || existing.source_sha256 != item.source_sha256
                || existing.sidecar_sha256 != item.sidecar.sha256
                || existing.block_sha256 != item.target.block_sha256
                || existing.facts.contains_key(&Kind::Declaration)
            {
                return Err(fail(format!(
                    "exits merge metadata mismatch for {} in {profile}",
                    item.target.bind.id
                )));
            }
            for (k, v) in facts {
                existing.facts.entry(k).or_insert(v);
            }
        } else {
            let new_idx = entries.len();
            existing_idx.insert(item.target.bind.id.clone(), new_idx);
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
    }

    // 4b. Emit honest `Kind::Declaration` entries for remaining bodyless,
    //     explicitly-deleted, or pure-virtual declarations not already covered
    //     by `deleted.rs` or `members.rs` (never mixed with `Kind::Exit`).
    let decl_premises = BTreeSet::from([
        "The Clang AST confirms this target is a bodyless, deleted, or pure-virtual declaration in this profile."
            .to_string(),
    ]);
    let composed_deps = if project.verified_dependencies.is_empty() {
        None
    } else {
        Some(crate::dependencies::ComposedDependencySet::load(
            root,
            &project.verified_dependencies,
        )?)
    };
    let whole_library_scan = compiled_tu_count >= 50 && header_probe_inputs.is_some();
    for item in decl_items {
        if existing_idx.contains_key(&item.target.bind.id) {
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
                let sha =
                    sha256_file(&strict_contained_path(contracts_root, &item.sidecar.relpath)?)?;
                checked_files.insert(item.sidecar.relpath.clone(), sha.clone());
                sha
            }
        };
        if live_src != item.source_sha256 || live_sidecar != item.sidecar.sha256 {
            return Err(fail("source or sidecar changed during declaration verification"));
        }
        if item.summary.is_extern_decl {
            if let Some(ref deps) = composed_deps {
                let sym_name = item
                    .target
                    .qualified_name
                    .rsplit("::")
                    .next()
                    .unwrap_or(&item.target.qualified_name);
                let linkage = if item.target.qualified_name.contains("::") {
                    "C++"
                } else {
                    "C"
                };
                if let Some(composed) = deps.resolve_extern_symbol(
                    sym_name,
                    linkage,
                    &item.target.bind.canonical_signature,
                )? {
                    let residual_premises: BTreeSet<String> = composed
                        .residual_boundary_ids
                        .iter()
                        .map(|bid| format!("dependency-residual-boundary:{bid}"))
                        .collect();
                    let composed_claims = BTreeSet::from([
                        format!("compositional-dependency:{}", composed.dependency_name),
                        format!("bundle-sha256:{}", composed.bundle_sha256),
                        format!("abi-symbol:{}", composed.symbol.symbol_name),
                        format!("abi-signature:{}", composed.symbol.canonical_signature),
                    ]);
                    existing_idx.insert(item.target.bind.id.clone(), entries.len());
                    entries.push(Evidence {
                        profile_id: profile.to_owned(),
                        target_id: item.target.bind.id.clone(),
                        qualified_name: item.target.qualified_name.clone(),
                        source_file: item.sidecar.source_relpath.clone(),
                        source_sha256: item.source_sha256,
                        sidecar_sha256: item.sidecar.sha256.clone(),
                        block_sha256: item.target.block_sha256.clone(),
                        facts: BTreeMap::from([(
                            Kind::SourceContract,
                            Fact {
                                receipt_sha256: composed.symbol.antt_receipt_sha256.clone(),
                                claims: composed_claims.clone(),
                                premises: residual_premises.clone(),
                            },
                        )]),
                    });
                    m2_witnesses.push((
                        M2PreservationWitness {
                            profile_id: profile.to_owned(),
                            target_id: item.target.bind.id.clone(),
                            ast_body_sha256: item.summary.ast_body_sha256.clone(),
                            block_sha256: item.target.block_sha256.clone(),
                            llvm_ir_sha256: composed.bundle_sha256.clone(),
                            object_sha256: composed.symbol.source_sha256.clone(),
                            symbol_binding_kind: None,
                            elf_symbol_name: None,
                            elf_symbol_sha256: None,
                            antt_lib_sha256: composed.bundle_sha256.clone(),
                            antt_receipt_sha256: composed.symbol.antt_receipt_sha256.clone(),
                            theorem_name: format!(
                                "compositional_ffi_{}",
                                composed.symbol.symbol_name
                            ),
                        },
                        Fact {
                            receipt_sha256: composed.symbol.antt_receipt_sha256.clone(),
                            claims: composed_claims,
                            premises: residual_premises,
                        },
                    ));
                    continue;
                }
            }
        }
        let (decl_kind_claim, decl_kind_tag) = if item.summary.is_deleted
            || item.summary.kind == "CXXDeductionGuideDecl"
        {
            (
                "explicitly deleted or compile-time deduction-guide C++ declaration",
                "decl-kind:deleted",
            )
        } else if item.summary.is_pure_virtual {
            ("pure virtual C++ declaration", "decl-kind:pure-virtual")
        } else if !item.summary.is_extern_decl && whole_library_scan {
            (
                "whole-library verified unimplemented non-extern C++ declaration (link-time non-callable)",
                "decl-kind:unimplemented-in-library",
            )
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
        existing_idx.insert(item.target.bind.id.clone(), entries.len());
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
        } else if fact.claims.contains("decl-kind:unimplemented-in-library") {
            (
                DeclarationKind::UnimplementedInLibrary,
                CppDeclarationHygieneKind::UnimplementedInLibrary,
            )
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
        type DeclChunkResult = Result<(usize, String, String), CppError>;
        let decl_queue = Mutex::new(VecDeque::from(decl_chunk_indices));
        let decl_results: Mutex<Vec<DeclChunkResult>> = Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for _ in 0..subprocess_worker_count {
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
                    let project_name = format!("cpp_declarations_c{chunk_idx}");
                    let res = (|| -> Result<(usize, String, String), CppError> {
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

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        unsafe extern "C" {
            fn malloc_trim(pad: usize) -> i32;
        }
        unsafe {
            let _ = malloc_trim(0);
        }
    }

    Ok(report)
}

pub(crate) fn replay(
    root: &Path,
    project: &CppProjectConfig,
    batch: &crate::probes::Batch<'_>,
    report: &Value,
    compile_commands: Option<&Path>,
) -> Result<(), CppError> {
    let profile = batch.profile;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("exits replay requires pinned Clang"));
    }
    let ev = &report["evidence"];
    if report["executable_outcome"] != "unproved" || report["whole_project_complete"] != false {
        return Err(fail(
            "source exit evidence cannot establish executable completeness",
        ));
    }
    let summary = &ev["functional_summary"];
    replay_refutations(
        &report["status"],
        &summary["refuted_count"],
        &summary["counterexamples"],
        &summary["unverified_targets"],
    )?;
    let db_sha256 = compile_commands.map(sha256_file).transpose()?;
    let compilation_sha256 = canonical_json_sha256(&(
        crate::CLANG_SHA256,
        &batch.flags,
        &db_sha256,
        &ev["effective_command_digests"],
        &ev["header_probe_inputs"],
        &ev["source_probes"],
    ))?;
    replay_functional_batches(
        &report["functional_antt_chunk_receipts"],
        &summary["targets"],
        [
            &summary["verified_count"],
            &summary["structural_ast_audit_count"],
            &summary["semantic_vc_proved_count"],
        ],
        profile,
        &compilation_sha256,
        false,
    )?;

    if ev["profile"] != profile || ev["flags"] != json!(batch.flags) {
        return Err(fail(format!(
            "exits flags changed in {profile}, repeat extraction"
        )));
    }
    if ev["compile_commands_sha256"] != json!(db_sha256) {
        return Err(fail(format!(
            "compile_commands.json changed during exits replay in {profile}"
        )));
    }
    let flags = &batch.flags;
    let live_tree_sha = include_tree_sha256(root, flags)?;
    if ev["include_tree_sha256"].as_str() != Some(live_tree_sha.as_str()) {
        return Err(fail(format!(
            "exits include tree changed in {profile}, repeat extraction"
        )));
    }

    let dep_table: Vec<&str> = ev["dep_path_table"]
        .as_array()
        .ok_or_else(|| fail("missing exits dep_path_table"))?
        .iter()
        .map(|v| v.as_str().ok_or_else(|| fail("invalid exits dep_path_table entry")))
        .collect::<Result<Vec<_>, _>>()?;
    let mut sha_cache: BTreeMap<String, String> = BTreeMap::new();

    if !ev["header_probe_inputs"].is_null() {
        let header_src = ev["header_probe"]
            .as_str()
            .ok_or_else(|| fail("missing exits header_probe"))?;
        if ev["header_probe_inputs"]["probe_sha256"].as_str()
            != Some(sha256_bytes(header_src.as_bytes()).as_str())
        {
            return Err(fail(format!(
                "exits header probe digest mismatch in {profile}, repeat extraction"
            )));
        }
        let header_indices = ev["header_dep_indices"]
            .as_array()
            .ok_or_else(|| fail("missing exits header_dep_indices"))?;
        let mut hpaths = Vec::with_capacity(header_indices.len());
        for idx_val in header_indices {
            let idx = idx_val
                .as_u64()
                .ok_or_else(|| fail("invalid exits header dep index"))? as usize;
            let key = *dep_table
                .get(idx)
                .ok_or_else(|| fail("out-of-bounds exits header dep index"))?;
            hpaths.push(key);
        }
        let expected_deps_sha = ev["header_probe_inputs"]["dependencies_sha256"]
            .as_str()
            .ok_or_else(|| fail("missing exits header dependencies_sha256"))?;
        verify_dep_paths_replay(
            root,
            &hpaths,
            expected_deps_sha,
            &mut sha_cache,
            &format!("exits header probe in {profile}"),
        )?;
    }

    let probes = ev["source_probes"]
        .as_object()
        .ok_or_else(|| fail("missing exits source_probes"))?;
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
    for (rel, entry) in probes {
        let probe_str = entry["probe"]
            .as_str()
            .ok_or_else(|| fail(format!("missing exits source probe for {rel} in {profile}")))?;
        if !is_allowed_source_probe(project, rel, probe_str)
            || entry["probe_inputs"]["probe_sha256"].as_str()
                != Some(sha256_bytes(probe_str.as_bytes()).as_str())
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
        let mut paths = Vec::with_capacity(indices.len());
        for idx_val in indices {
            let idx = idx_val
                .as_u64()
                .ok_or_else(|| fail("invalid exits dep index"))? as usize;
            let key = *dep_table
                .get(idx)
                .ok_or_else(|| fail("out-of-bounds exits dep index"))?;
            paths.push(key);
        }
        let expected_deps_sha = entry["probe_inputs"]["dependencies_sha256"]
            .as_str()
            .ok_or_else(|| fail(format!("missing exits dependencies_sha256 for {rel}")))?;
        verify_dep_paths_replay(
            root,
            &paths,
            expected_deps_sha,
            &mut sha_cache,
            &format!("exits source TU {rel} in {profile}"),
        )?;
    }

    // Verify every cross-TU declaration-to-definition link binds to a verified
    // defining `.cc` TU probe and matching live SHA-256 for both files (#574).
    if let Some(links) = ev.get("cross_tu_links").and_then(Value::as_object) {
        for (target_id, link) in links {
            let decl_file = link["decl_file"].as_str().ok_or_else(|| {
                fail(format!(
                    "missing cross-TU decl_file for {target_id} in {profile}"
                ))
            })?;
            let decl_sha = link["decl_source_sha256"].as_str().ok_or_else(|| {
                fail(format!(
                    "missing cross-TU decl_source_sha256 for {target_id} in {profile}"
                ))
            })?;
            let def_file = link["def_file"].as_str().ok_or_else(|| {
                fail(format!(
                    "missing cross-TU def_file for {target_id} in {profile}"
                ))
            })?;
            let def_sha = link["def_source_sha256"].as_str().ok_or_else(|| {
                fail(format!(
                    "missing cross-TU def_source_sha256 for {target_id} in {profile}"
                ))
            })?;
            if !probes.contains_key(def_file) && !dep_table.contains(&def_file) {
                return Err(fail(format!(
                    "cross-TU defining file {def_file} for {target_id} missing from verified probes/headers in {profile}"
                )));
            }
            let live_decl_sha = match sha_cache.get(decl_file) {
                Some(sha) => sha.clone(),
                None => {
                    let sha = sha256_file(&strict_contained_path(root, decl_file)?)?;
                    sha_cache.insert(decl_file.to_string(), sha.clone());
                    sha
                }
            };
            if live_decl_sha != decl_sha {
                return Err(fail(format!(
                    "cross-TU declaration file {decl_file} changed for {target_id} in {profile}, repeat extraction"
                )));
            }
            let live_def_sha = match sha_cache.get(def_file) {
                Some(sha) => sha.clone(),
                None => {
                    let sha = sha256_file(&strict_contained_path(root, def_file)?)?;
                    sha_cache.insert(def_file.to_string(), sha.clone());
                    sha
                }
            };
            if live_def_sha != def_sha {
                return Err(fail(format!(
                    "cross-TU defining file {def_file} changed for {target_id} in {profile}, repeat extraction"
                )));
            }
        }
    }
    for target in summary["targets"]
        .as_array()
        .expect("checked during batch replay")
    {
        let file = target["source_file"]
            .as_str()
            .ok_or_else(|| fail("missing functional source file"))?;
        if !sha_cache.contains_key(file) {
            sha_cache.insert(
                file.to_string(),
                sha256_file(&strict_contained_path(root, file)?)?,
            );
        }
        let id = target["target_id"]
            .as_str()
            .expect("checked during batch replay");
        let link = &ev["cross_tu_links"][id];
        if target["source_sha256"] != sha_cache[file]
            || target["cross_tu_def_file"] != link["def_file"]
            || target["cross_tu_def_sha256"] != link["def_source_sha256"]
        {
            return Err(fail(format!("functional source binding mismatch for {id}")));
        }
    }
    Ok(())
}

/// A cached receipt is usable only for the exact project rebuilt from live
/// inputs. Replay applies the same checks to projects rebuilt from sealed CFGs.
pub(crate) fn verify_functional_receipt(
    receipt: &contracts_antt::AnTTReceipt,
    expected: &contracts_antt::AnTTProjectInput,
) -> Result<(), CppError> {
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.project_name != expected.project_name
        || receipt.native_extensions != expected.native_extensions
        || receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.dual_kernel.shown_theorems != expected.shown_theorems
        || receipt.dual_kernel.axioms_none_count != expected.shown_theorems.len()
        || receipt.input_digests.len() != expected.files.len() + 1
        || !receipt.input_digests.contains_key("antt-project.json")
        || expected.files.iter().any(|(file, src)| {
            receipt.input_digests.get(file) != Some(&sha256_bytes(src.as_bytes()))
        })
    {
        return Err(fail("functional kernel receipt does not match obligations"));
    }
    Ok(())
}

/// Recompute the exact proposition set from each sealed CFG and require a
/// bijection with the enclosing report's independently recorded target evidence.
pub(crate) fn replay_functional_batches(
    batches: &Value,
    targets: &Value,
    [total, structural, semantic]: [&Value; 3],
    profile: &str,
    compilation_sha256: &str,
    generated: bool,
) -> Result<(), CppError> {
    let mut remaining = BTreeMap::new();
    for target in targets
        .as_array()
        .ok_or_else(|| fail("missing functional targets"))?
    {
        if generated && target["theorem_strength"].is_null() {
            continue;
        }
        let id = target["target_id"]
            .as_str()
            .ok_or_else(|| fail("missing functional target ID"))?;
        if remaining.insert(id, target).is_some() {
            return Err(fail(format!("duplicate functional target {id}")));
        }
    }
    let count = remaining.len();
    let mut proved = 0usize;
    for (chunk, batch) in batches
        .as_array()
        .ok_or_else(|| fail("missing functional batches"))?
        .iter()
        .enumerate()
    {
        let receipt: contracts_antt::AnTTReceipt =
            serde_json::from_value(batch["receipt"].clone())?;
        let obligations: Vec<CppFunctionalObligation> =
            serde_json::from_value(batch["obligations"].clone())?;
        let inputs = &batch["inputs"];
        let records = inputs["targets"]
            .as_array()
            .ok_or_else(|| fail("missing functional batch targets"))?;
        if inputs["profile"] != profile
            || inputs["compilation_sha256"] != compilation_sha256
            || inputs["chunk"] != chunk
            || records.len() != obligations.len()
        {
            return Err(fail("functional batch identity mismatch"));
        }
        for (index, (record, o)) in records.iter().zip(&obligations).enumerate() {
            let target = remaining.remove(o.target_id.as_str()).ok_or_else(|| {
                fail(format!(
                    "unexpected or repeated functional proof for {}",
                    o.target_id
                ))
            })?;
            let source = if generated {
                for key in [
                    "generated_path",
                    "generated_output_sha256",
                    "dual_binding_sha256",
                    "deps_sha256",
                    "proof_input_key",
                ] {
                    if !target[key].is_string() || record[key] != target[key] {
                        return Err(fail(format!(
                            "generated functional binding mismatch for {}",
                            o.target_id
                        )));
                    }
                }
                &target["generated_output_sha256"]
            } else {
                if target != record {
                    return Err(fail(format!(
                        "functional target evidence mismatch for {}",
                        o.target_id
                    )));
                }
                if target["cross_tu_def_sha256"].is_null() {
                    &target["source_sha256"]
                } else {
                    &target["cross_tu_def_sha256"]
                }
            };
            if batch["obligations"][index] != json!(o)
                || record["target_id"] != o.target_id
                || record["qualified_name"] != o.qualified_name
                || record["contract_sha256"] != o.block_sha256
                || record["theorem_strength"] != o.theorem_strength.as_str()
                || record["functional_sha256"] != canonical_json_sha256(o)?
                || !record["ast_body_sha256"].is_string()
                || record.as_object().is_none_or(|fields| {
                    fields
                        .iter()
                        .any(|(key, value)| target.get(key) != Some(value))
                })
                || match &o.vc_cfg {
                    Some(cfg) => {
                        o.theorem_strength != TheoremStrength::SemanticVcProved
                            || cfg.metadata.profile.as_deref() != Some(profile)
                            || cfg.metadata.source_sha256.as_deref() != source.as_str()
                    }
                    None => {
                        o.theorem_strength != TheoremStrength::StructuralAstAudit
                            || record["ast_body_sha256"] != o.ast_body_sha256
                    }
                }
            {
                return Err(fail(format!(
                    "functional obligation mismatch for {}",
                    o.target_id
                )));
            }
            proved += usize::from(o.theorem_strength == TheoremStrength::SemanticVcProved);
        }
        let prefix = if generated {
            "cpp_gen_func_c"
        } else {
            "cpp_func_c"
        };
        let expected =
            build_cpp_functional_project(&format!("{prefix}{chunk}"), inputs, &obligations)
                .map_err(fail)?;
        verify_functional_receipt(&receipt, &expected)?;
    }
    if !remaining.is_empty() || total != count || semantic != proved || structural != count - proved
    {
        return Err(fail("functional theorem totals mismatch"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_target_cannot_choose_between_distinct_compile_commands() {
        let repo = tempfile::tempdir().unwrap();
        let root = repo.path();
        std::fs::write(root.join("sample.cc"), "int sample() { return VALUE; }").unwrap();
        let db_file = root.join("compile_commands.json");
        let entries = [1, 2].map(|value| {
            json!({
                "directory": root,
                "file": "sample.cc",
                "arguments": ["clang++", format!("-DVALUE={value}"), "-c", "sample.cc"],
            })
        });
        std::fs::write(&db_file, serde_json::to_vec(&entries).unwrap()).unwrap();
        let scope = ScopeFilter::new(root, vec![".".to_owned()], vec![]).unwrap();
        let db = load_compile_commands(&db_file, &scope).unwrap();
        let mut selected = db.selected_entries(false);
        assert_eq!(selected.len(), 2);
        assert_eq!(
            unique_tu_command("sample.cc", Some(&selected[..1])).unwrap(),
            Some(selected[0])
        );
        assert!(unique_tu_command("sample.cc", Some(&selected)).is_err());
        selected.reverse();
        assert!(unique_tu_command("sample.cc", Some(&selected)).is_err());
    }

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
    fn concurrent_sync_requires_both_c3_progress_and_scheduler_boundary() {
        let bind = json!({
            "id": "clang:1111111111111111111111111111111111111111111111111111111111111111",
            "canonical_signature": "void ()",
            "owner": { "file": "src/core/smp.cc", "line": 42 },
            "profiles": { "c++23-dev": {} }
        });
        let make_target = |extra_clauses: &str| {
            let text = format!(
                "#pragma once\nnamespace cpp_contract_sidecars {{\n\
                 //@ target seastar::smp::join_all()\n\
                 //@ bind {bind}\n\
                 //@ status ready\n\
                 {extra_clauses}\
                 //@ throws false\n\
                 void join_all() noexcept;\n}}\n"
            );
            contracts_sidecar::parse_sidecar_str(
                "src/core/smp.cc.contracts.hpp",
                &text,
                Some("src/core/smp.cc"),
            )
            .unwrap()
            .target_blocks
            .remove(0)
        };

        let mut summary = CppExitSummary {
            kind: "CXXMethodDecl".into(),
            name: "join_all".into(),
            signature: "void ()".into(),
            owner_file: "src/core/smp.cc".into(),
            line: 42,
            column: 1,
            offset: 100,
            has_body: true,
            is_defaulted: false,
            is_deleted: false,
            is_pure_virtual: false,
            is_extern_decl: false,
            is_noexcept: true,
            stmt_count: 2,
            branch_count: 0,
            raii_local_count: 0,
            has_loops: false,
            bounded_loop_count: 0,
            unbounded_loop_count: 0,
            has_goto: false,
            has_throw_expr: false,
            has_uncaught_throw: false,
            has_try_catch: false,
            has_inline_asm: false,
            has_control_flow_asm: false,
            has_raw_cast: false,
            has_new_delete: false,
            has_coroutine: false,
            returns_future: false,
            is_directly_self_recursive: false,
            has_base_case_return: true,
            suspension_points: 0,
            loop_modified_vars: BTreeSet::new(),
            recursive_call_arg_exprs: BTreeSet::new(),
            first_party_callees: BTreeSet::new(),
            free_first_party_callees: BTreeSet::new(),
            qualified_first_party_callees: BTreeSet::new(),
            callee_signatures: BTreeMap::new(),
            destructor_types: BTreeSet::new(),
            external_destructors: BTreeSet::new(),
            std_callees: BTreeSet::from(["join".to_string(), "arrive_and_wait".to_string()]),
            external_callees: BTreeSet::new(),
            functional: Default::default(),
            fsm: None,
            ast_body_sha256: "a".repeat(64),
        };

        let no_boundaries = BTreeSet::new();
        let with_scheduler = BTreeSet::from([SCHEDULER_STARVATION_BOUNDARY_ID.to_string()]);
        let t_no_prog = make_target("");
        let t_with_prog = make_target(
            "//@ progress assumes(peer_eventually_signals_or_drops) eventually(threads_joined)\n",
        );

        // 1. Neither progress nor boundary -> stays unclosed (has_unmodeled_std = true).
        assert_eq!(
            classify_concurrent_sync_closure_eligibility(&t_no_prog, &summary, &no_boundaries)
                .unwrap(),
            (false, true)
        );
        // 2. Boundary only, no progress -> stays unclosed!
        assert_eq!(
            classify_concurrent_sync_closure_eligibility(&t_no_prog, &summary, &with_scheduler)
                .unwrap(),
            (false, true)
        );
        // 3. Progress only, no #219 scheduler boundary -> stays unclosed!
        assert_eq!(
            classify_concurrent_sync_closure_eligibility(&t_with_prog, &summary, &no_boundaries)
                .unwrap(),
            (false, true)
        );
        // 4. Both verified C-3 progress AND #219 scheduler boundary -> admitted ONLY to concurrent-protocol tier!
        assert_eq!(
            classify_concurrent_sync_closure_eligibility(&t_with_prog, &summary, &with_scheduler)
                .unwrap(),
            (true, false)
        );
        // 5. If it ALSO calls an unrelated unmodeled blocking op (`wait`), stays unclosed!
        summary.std_callees.insert("wait".into());
        assert_eq!(
            classify_concurrent_sync_closure_eligibility(&t_with_prog, &summary, &with_scheduler)
                .unwrap(),
            (true, true)
        );

        // 6. Blocking process syscall (`waitpid`) requires BOTH `external_call_eventually_completes`
        //    AND an active `#219` boundary; missing either keeps it strictly unclosed.
        let mut s_proc = summary.clone();
        s_proc.std_callees.clear();
        s_proc.external_callees.insert("waitpid".into());
        let t_ext_prog = make_target(
            "//@ progress assumes(external_call_eventually_completes) eventually(child_polled)\n",
        );
        let with_kernel = BTreeSet::from(["kernel/reactor-syscalls-and-async-io".to_string()]);
        assert_eq!(
            classify_protocol_closure_eligibility(&t_no_prog, &s_proc, &with_kernel).unwrap(),
            (false, false, true, false)
        );
        assert_eq!(
            classify_protocol_closure_eligibility(&t_ext_prog, &s_proc, &no_boundaries).unwrap(),
            (false, false, true, false)
        );
        assert_eq!(
            classify_protocol_closure_eligibility(&t_ext_prog, &s_proc, &with_kernel).unwrap(),
            (true, false, false, true)
        );
    }

    #[test]
    fn real_cpp_exits_verification_and_replay() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os)
            .canonicalize()
            .unwrap();
        let project = CppProjectConfig::load(&root).unwrap();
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
                sidecar_root: None,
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
            "include/seastar/core/condition-variable.hh",
            "include/seastar/core/internal/io_trace_tp.h",
            "include/seastar/core/unaligned.hh",
            "include/seastar/coroutine/all.hh",
            "src/core/condition-variable.cc",
            "src/core/file.cc",
            "src/json/formatter.cc",
            "src/util/log.cc",
        ]);
        let sidecars: Vec<_> = if std::env::var_os("SEASTAR_EXITS_ALL").is_some() {
            all_sidecars
        } else {
            all_sidecars
                .into_iter()
                .filter(|sc| sample_sources.contains(sc.source_relpath.as_str()))
                .collect()
        };
        let mut entries = Vec::new();
        let mut declaration_witnesses = Vec::new();
        let mut m2_witnesses = Vec::new();
        let builds = std::env::var_os("CONTRACTS_TEST_CMAKE_DIR").map(std::path::PathBuf::from);
        let runner = AnTTRunner::discover().unwrap();
        let report = verify(
            &root,
            &root,
            &project,
            &sidecars,
            &registry,
            &runner,
            "c++23-dev",
            &mut entries,
            &mut declaration_witnesses,
            &mut m2_witnesses,
            builds.as_deref(),
            None,
            &cfg.project.source_roots,
            &cfg.project.exclude_prefixes,
        )
        .unwrap();
        let count = report["evidence"]["verified_count"].as_u64().unwrap();
        let decl_count = report["evidence"]["declaration_only_count"].as_u64().unwrap();
        let cross_tu_linked = report["evidence"]["cross_tu_linked_count"]
            .as_u64()
            .unwrap();
        let classes = report["evidence"]["class_counts"].as_object().unwrap();
        let expected_ids: BTreeMap<String, (String, String)> = sidecars
            .iter()
            .flat_map(|sc| {
                sc.target_blocks
                    .iter()
                    .filter(|t| {
                        t.status == AnnotationStatus::Ready
                            && t.effective_profiles.iter().any(|p| p == "c++23-dev")
                            && t.bind.owner.file == sc.source_relpath
                    })
                    .map(|t| {
                        (
                            t.bind.id.clone(),
                            (sc.source_relpath.clone(), t.qualified_name.clone()),
                        )
                    })
            })
            .collect();
        let covered_ids: BTreeSet<&str> = entries.iter().map(|e| e.target_id.as_str()).collect();
        let missing: Vec<(&String, &(String, String))> = expected_ids
            .iter()
            .filter(|(id, _)| !covered_ids.contains(id.as_str()))
            .collect();
        let func_summary = &report["evidence"]["functional_summary"];
        eprintln!(
            "exits c++23-dev: {count} verified + {decl_count} decl ({} decl witnesses, {cross_tu_linked} cross-TU linked), missing={}/{}, classes={}, closure={}, progress={}, functional={{verified={}, structural_ast_audit={}, semantic_vc_proved={}, unverified_targets={}, unlowered_clauses={}}}, m2={}",
            declaration_witnesses.len(),
            missing.len(),
            expected_ids.len(),
            report["evidence"]["class_counts"],
            report["evidence"]["closure_summary"],
            report["evidence"]["progress_summary"],
            func_summary["verified_count"],
            func_summary["structural_ast_audit_count"],
            func_summary["semantic_vc_proved_count"],
            func_summary["unverified_target_count"],
            func_summary["unlowered_clause_count"],
            report["evidence"]["m2_summary"]
        );
        assert_eq!(declaration_witnesses.len() as u64, decl_count);
        let func_verified = func_summary["verified_count"].as_u64().unwrap();
        let func_unlowered = func_summary["unlowered_clause_count"].as_u64().unwrap();
        if !missing.is_empty() {
            for (id, (file, name)) in missing.iter().take(60) {
                eprintln!("  MISSING: {file} :: {name} ({id})");
            }
        }
        let bodyless_decls_count = entries
            .iter()
            .filter(|e| {
                e.facts.get(&Kind::Declaration).is_some_and(|f| {
                    f.claims
                        .contains("bodyless out-of-line or extern C++ declaration")
                })
            })
            .count();
        eprintln!(
            "  bodyless_decls remaining = {bodyless_decls_count} (total decl_count = {decl_count}, cross_tu_linked = {cross_tu_linked})"
        );
        assert!(
            cross_tu_linked > 0,
            "expected cross-TU linked declarations in c++23-dev"
        );
        assert!(entries.iter().any(|e| {
            e.facts
                .get(&Kind::Exit)
                .is_some_and(|f| f.claims.iter().any(|c| c.starts_with("cross-tu-definition:")))
        }));
        assert!(entries.iter().any(|e| {
            e.source_file == "include/seastar/core/internal/io_trace_tp.h"
                && e.facts.contains_key(&Kind::Exit)
        }));
        assert!(entries.iter().any(|e| {
            e.source_file == "include/seastar/core/unaligned.hh"
                && e.qualified_name.contains("::operator ")
                && e.facts.contains_key(&Kind::Exit)
        }));
        // Only the full inventory needs a build directory for generated files.
        if std::env::var_os("SEASTAR_EXITS_ALL").is_none() || builds.is_some() {
            assert_eq!(
                missing.len(),
                0,
                "expected 0 missing Breadth targets in c++23-dev, got {}",
                missing.len()
            );
        }
        // Each lowered target carries exactly the strength that its source
        // contract fact claims, independently of its position in the batch.
        assert!(
            func_verified >= 1,
            "expected >=1 verified L3 functional target in sample slice, got {func_verified}"
        );
        let mut counts = BTreeMap::new();
        let facts: BTreeMap<_, _> = entries
            .iter()
            .filter_map(|entry| {
                entry
                    .facts
                    .get(&Kind::SourceContract)
                    .map(|fact| (entry.target_id.as_str(), fact))
            })
            .collect();
        for target in func_summary["targets"].as_array().unwrap() {
            let id = target["target_id"].as_str().unwrap();
            let strength = target["theorem_strength"].as_str().unwrap();
            assert!(facts[id]
                .claims
                .contains(&format!("theorem-strength:{strength}")));
            *counts.entry(strength).or_insert(0u64) += 1;
        }
        let structural = counts.get("structural-ast-audit").copied().unwrap_or(0);
        let semantic = counts.get("semantic-vc-proved").copied().unwrap_or(0);
        assert_eq!(structural + semantic, func_verified);
        assert_eq!(func_summary["structural_ast_audit_count"], structural);
        assert_eq!(func_summary["semantic_vc_proved_count"], semantic);
        assert!(
            func_unlowered > 0,
            "expected unlowered clauses in Seastar sample slice to be explicitly flagged rather than silently dropped"
        );
        assert_eq!(
            m2_witnesses.len() as u64,
            func_verified,
            "expected 100% of verified L3 functional targets to carry M2 witnesses"
        );
        let mut catalog = contracts_incremental::obligations::Catalog::new(entries.clone()).unwrap();
        for w in declaration_witnesses {
            catalog.add_declaration_witness(w).unwrap();
        }
        for (w, f) in m2_witnesses {
            catalog.add_m2_preservation(w, f).unwrap();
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
        let closed = report["evidence"]["closure_summary"]["total_closed_count"]
            .as_u64()
            .unwrap();
        assert!(closed > 0);
        if std::env::var_os("SEASTAR_EXITS_ALL").is_some() {
            assert!(
                closed * 100 >= count * 95,
                "expected >=95% closure on full profile, got {closed}/{count}"
            );
        }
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
                    .contains("cpp_progress.tier1_omission_refutes")
        }));
        assert!(entries.iter().any(|e| {
            e.facts
                .get(&Kind::Exit)
                .is_some_and(|f| f.claims.contains("interprocedural-closure-verified"))
        }));
        let batch = crate::probes::Batch::new(&root, &project, "c++23-dev", builds.as_deref()).unwrap();
        replay(&root, &project, &batch, &report, None).unwrap();
        assert_eq!(report["executable_outcome"], "unproved");
        let mut promoted = report.clone();
        promoted["executable_outcome"] = json!("conditional");
        assert!(replay(&root, &project, &batch, &promoted, None).is_err());
        let mut changed_flags = report.clone();
        let mut other_batch =
            crate::probes::Batch::new(&root, &project, "c++23-dev", builds.as_deref()).unwrap();
        other_batch.flags.push("-DNEW_PROFILE=1".to_owned());
        changed_flags["evidence"]["flags"] = json!(other_batch.flags);
        let error = replay(&root, &project, &other_batch, &changed_flags, None).unwrap_err();
        assert!(error
            .to_string()
            .contains("functional batch identity mismatch"));
        let mut wrong_target = report.clone();
        wrong_target["evidence"]["functional_summary"]["targets"][0]["target_id"] =
            json!("unrelated-target");
        assert!(replay(&root, &project, &batch, &wrong_target, None).is_err());
        let mut wrong_strength = report.clone();
        wrong_strength["evidence"]["functional_summary"]["targets"][0]["theorem_strength"] =
            json!("unknown");
        assert!(replay(&root, &project, &batch, &wrong_strength, None).is_err());
        // Negative controls: tampering with header probe dependency digest, include tree digest,
        // source TU dependency closure digest, or a cross-TU defining `.cc` digest must all fail replay.
        let mut tampered = report.clone();
        tampered["evidence"]["header_probe_inputs"]["dependencies_sha256"] = json!("0".repeat(64));
        assert!(replay(&root, &project, &batch, &tampered, None).is_err());
        let mut tampered_tree = report.clone();
        tampered_tree["evidence"]["include_tree_sha256"] = json!("0".repeat(64));
        assert!(replay(&root, &project, &batch, &tampered_tree, None).is_err());
        let mut tampered_src = report.clone();
        tampered_src["evidence"]["source_probes"]["src/core/file.cc"]["probe_inputs"]
            ["dependencies_sha256"] = json!("0".repeat(64));
        assert!(replay(&root, &project, &batch, &tampered_src, None).is_err());
        let first_link_id = report["evidence"]["cross_tu_links"]
            .as_object()
            .unwrap()
            .keys()
            .next()
            .unwrap()
            .clone();
        let mut tampered_def = report.clone();
        tampered_def["evidence"]["cross_tu_links"][&first_link_id]["def_source_sha256"] =
            json!("0".repeat(64));
        assert!(replay(&root, &project, &batch, &tampered_def, None).is_err());
        let def_file = report["evidence"]["cross_tu_links"][&first_link_id]["def_file"]
            .as_str()
            .unwrap()
            .to_string();
        let mut tampered_def_tu = report.clone();
        tampered_def_tu["evidence"]["source_probes"][&def_file]["source_sha256"] =
            json!("0".repeat(64));
        assert!(replay(&root, &project, &batch, &tampered_def_tu, None).is_err());
    }
}
