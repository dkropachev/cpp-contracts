//! Generic build-generated C++ verification (`[[generated_sources]]` in
//! `contracts/cpp-project.toml`), dual-SHA binding (`generator_input_sha256` +
//! `generated_output_sha256`), Clang AST + FSM bounds/termination audit,
//! L1/L3/L4 dual-kernel AnTT discharge, incremental cache keying, and fail-closed
//! replay verification.
//!
//! Strictly repository-agnostic: contains no target-repository paths, class names,
//! or generator-specific assumptions.

use crate::project::{CppProjectConfig, GeneratedSourceSpec};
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
    compile_commands::{load_compile_commands, ScopeFilter},
    exits::{extract_generated_from_reader, CppExitSummary},
    probe::dependencies,
};
use contracts_incremental::{
    CacheEntry, CacheKeyInputs, CacheStore, CheckReceipt, PreparedCacheKey, ProofScope,
};
use contracts_schema::{
    canonical_json_sha256, is_normalized_relpath, is_valid_sha256_hex, load_config,
    read_regular_to_string, reject_symlink_ancestors, sha256_bytes, sha256_file,
    strict_contained_path, AnnotationStatus, ProgressRecord, ProofStatus,
};
use contracts_sidecar::{lint_sidecars, parse_sidecar_str, LintOptions, SidecarFile, TargetBlock};
use contracts_verify::{
    cpp_exits::{
        audit_cpp_exit, build_cpp_declarations_project, build_cpp_exits_project,
        CppDeclarationHygieneKind, CppDeclarationHygieneObligation, CppExitObligation,
        CppExitViolation,
    },
    cpp_fsm::{audit_cpp_fsm, build_cpp_fsm_project, CppFsmObligation},
    cpp_functional::{
        build_cpp_functional_project, verify_live_cpp_functional, CppFunctionalAuditOutcome,
        CppFunctionalObligation, CppFunctionalUnverified, CppFunctionalViolation,
    },
    cpp_progress::{
        build_cpp_progress_project, classify_cpp_progress_with_clauses, CppProgressObligation,
        CppProgressTier,
    },
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::Stdio;

const GENERATED_CHUNK_SIZE: usize = 300;

fn fail(msg: impl ToString) -> CppError {
    CppError::FullVerify(msg.to_string())
}

/// Cryptographically resolved `[[generated_sources]]` entry for one build profile,
/// binding BOTH the generator input (`.rl`/`.proto`) and the resolved generated C++
/// output (`.hh`/`.cc`) via SHA-256.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResolvedGeneratedSource {
    pub profile_id: String,
    pub generator: String,
    pub generator_input: String,
    pub generator_input_sha256: String,
    pub generated_path: String,
    pub generated_abs_path: PathBuf,
    pub generated_output_sha256: String,
    pub sidecar_path: String,
    pub sidecar_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub translation_unit_anchor: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub translation_unit_anchor_sha256: Option<String>,
    /// Canonical SHA-256 over generator metadata + BOTH `generator_input_sha256`
    /// and `generated_output_sha256` + sidecar + optional TU anchor digests.
    pub dual_binding_sha256: String,
}

impl ResolvedGeneratedSource {
    /// Compact JSON record (excluding host-local absolute path) suitable for
    /// deterministic profile configuration fingerprints and reports.
    pub fn digest_record(&self) -> Value {
        json!({
            "profile_id": self.profile_id,
            "generator": self.generator,
            "generator_input": self.generator_input,
            "generator_input_sha256": self.generator_input_sha256,
            "generated_path": self.generated_path,
            "generated_output_sha256": self.generated_output_sha256,
            "sidecar_path": self.sidecar_path,
            "sidecar_sha256": self.sidecar_sha256,
            "translation_unit_anchor": self.translation_unit_anchor,
            "translation_unit_anchor_sha256": self.translation_unit_anchor_sha256,
            "dual_binding_sha256": self.dual_binding_sha256,
        })
    }
}

/// Validate and resolve every `[[generated_sources]]` declaration in `project`
/// for `profile` against `<cmake_build_dir>/<profile>/<generated_path>`.
///
/// Fails closed if any generator input, generated C++ file, sidecar, or optional
/// translation unit anchor is missing, symlinked, escapes containment, or unreadable.
pub fn resolve_generated_sources(
    repo_root: &Path,
    project: &CppProjectConfig,
    profile: &str,
    cmake_build_dir: &Path,
) -> Result<Vec<ResolvedGeneratedSource>, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    reject_symlink_ancestors(cmake_build_dir, None)?;
    let profile_dir = strict_contained_path(cmake_build_dir, profile)?;

    let mut seen_gen_paths = BTreeSet::new();
    let mut seen_sidecars = BTreeSet::new();
    let mut resolved = Vec::with_capacity(project.generated_sources.len());

    for spec in &project.generated_sources {
        validate_spec_fields(spec)?;
        if !seen_gen_paths.insert(spec.generated_path.as_str()) {
            return Err(fail(format!(
                "duplicate [[generated_sources]] generated_path `{}`",
                spec.generated_path
            )));
        }
        if !seen_sidecars.insert(spec.sidecar_path.as_str()) {
            return Err(fail(format!(
                "duplicate [[generated_sources]] sidecar_path `{}`",
                spec.sidecar_path
            )));
        }

        let input_abs = strict_contained_path(repo_root, &spec.generator_input).map_err(|e| {
            fail(format!(
                "missing or invalid generator_input `{}`: {e}",
                spec.generator_input
            ))
        })?;
        let generator_input_sha256 = sha256_file(&input_abs).map_err(|e| {
            fail(format!(
                "unreadable generator_input `{}`: {e}",
                spec.generator_input
            ))
        })?;

        let sidecar_abs = strict_contained_path(repo_root, &spec.sidecar_path).map_err(|e| {
            fail(format!(
                "missing or invalid generated sidecar `{}`: {e}",
                spec.sidecar_path
            ))
        })?;
        let sidecar_sha256 = sha256_file(&sidecar_abs).map_err(|e| {
            fail(format!(
                "unreadable generated sidecar `{}`: {e}",
                spec.sidecar_path
            ))
        })?;

        let gen_checked =
            strict_contained_path(&profile_dir, &spec.generated_path).map_err(|e| {
                fail(format!(
                    "missing or invalid generated output `{}` for profile `{profile}` under `{}`: {e}",
                    spec.generated_path,
                    profile_dir.display()
                ))
            })?;
        let generated_output_sha256 = sha256_file(&gen_checked).map_err(|e| {
            fail(format!(
                "unreadable generated output `{}` for profile `{profile}`: {e}",
                spec.generated_path
            ))
        })?;
        let generated_abs_path = gen_checked.canonicalize().map_err(|e| {
            fail(format!(
                "failed to canonicalize generated output `{}`: {e}",
                gen_checked.display()
            ))
        })?;

        let translation_unit_anchor_sha256 = match &spec.translation_unit_anchor {
            Some(tu_rel) => {
                let tu_abs = strict_contained_path(repo_root, tu_rel).map_err(|e| {
                    fail(format!(
                        "missing or invalid translation_unit_anchor `{tu_rel}`: {e}"
                    ))
                })?;
                Some(sha256_file(&tu_abs).map_err(|e| {
                    fail(format!(
                        "unreadable translation_unit_anchor `{tu_rel}`: {e}"
                    ))
                })?)
            }
            None => None,
        };

        let dual_binding_sha256 = canonical_json_sha256(&json!({
            "generator": spec.generator,
            "generator_input": spec.generator_input,
            "generator_input_sha256": generator_input_sha256,
            "generated_path": spec.generated_path,
            "generated_output_sha256": generated_output_sha256,
            "sidecar_path": spec.sidecar_path,
            "sidecar_sha256": sidecar_sha256,
            "translation_unit_anchor": spec.translation_unit_anchor,
            "translation_unit_anchor_sha256": translation_unit_anchor_sha256,
        }))?;

        resolved.push(ResolvedGeneratedSource {
            profile_id: profile.to_string(),
            generator: spec.generator.clone(),
            generator_input: spec.generator_input.clone(),
            generator_input_sha256,
            generated_path: spec.generated_path.clone(),
            generated_abs_path,
            generated_output_sha256,
            sidecar_path: spec.sidecar_path.clone(),
            sidecar_sha256,
            translation_unit_anchor: spec.translation_unit_anchor.clone(),
            translation_unit_anchor_sha256,
            dual_binding_sha256,
        });
    }

    Ok(resolved)
}

fn validate_spec_fields(spec: &GeneratedSourceSpec) -> Result<(), CppError> {
    if spec.generator.trim().is_empty() {
        return Err(fail("[[generated_sources]] generator must be non-empty"));
    }
    for (label, path) in [
        ("generator_input", spec.generator_input.as_str()),
        ("generated_path", spec.generated_path.as_str()),
        ("sidecar_path", spec.sidecar_path.as_str()),
    ] {
        if !is_normalized_relpath(path) {
            return Err(fail(format!(
                "[[generated_sources]] {label} `{path}` must be a normalized relative path"
            )));
        }
    }
    if let Some(ref tu) = spec.translation_unit_anchor {
        if !is_normalized_relpath(tu) {
            return Err(fail(format!(
                "[[generated_sources]] translation_unit_anchor `{tu}` must be a normalized relative path"
            )));
        }
    }
    Ok(())
}

/// Parse and lint all `[[generated_sources]]` sidecars fail-closed (zero errors,
/// zero pending targets).
pub fn load_and_lint_generated_sidecars(
    repo_root: &Path,
    project: &CppProjectConfig,
    registry: &BoundaryRegistry,
) -> Result<BTreeMap<String, SidecarFile>, CppError> {
    let mut parsed_vec = Vec::with_capacity(project.generated_sources.len());
    for spec in &project.generated_sources {
        validate_spec_fields(spec)?;
        let sc_path = strict_contained_path(repo_root, &spec.sidecar_path)?;
        let raw = read_regular_to_string(&sc_path)?;
        let parsed = parse_sidecar_str(&spec.sidecar_path, &raw, Some(&spec.generated_path))?;
        if parsed.target_blocks.is_empty() {
            return Err(fail(format!(
                "generated source sidecar `{}` defines 0 targets",
                spec.sidecar_path
            )));
        }
        parsed_vec.push(parsed);
    }
    if !parsed_vec.is_empty() {
        let lint = lint_sidecars(
            &parsed_vec,
            Vec::new(),
            Some(registry),
            &LintOptions {
                strict_hygiene: false,
                fail_on_pending: true,
            },
        );
        if lint.error_count > 0 || lint.pending_targets > 0 {
            let details: Vec<String> = lint
                .diagnostics
                .iter()
                .take(10)
                .map(|d| format!("{}:{}: {}", d.file, d.line, d.message))
                .collect();
            return Err(fail(format!(
                "generated source sidecar lint failed fail-closed ({} error(s), {} pending): {}",
                lint.error_count,
                lint.pending_targets,
                details.join("; ")
            )));
        }
    }
    let mut by_gen_path = BTreeMap::new();
    for sc in parsed_vec {
        by_gen_path.insert(sc.source_relpath.clone(), sc);
    }
    Ok(by_gen_path)
}

/// Build the dual-SHA incremental cache key (`pik:v1:...`) for one generated target,
/// explicitly binding BOTH `generator_input_sha256` AND `generated_output_sha256`.
#[allow(clippy::too_many_arguments)]
pub fn build_generated_cache_key(
    resolved: &ResolvedGeneratedSource,
    target: &TargetBlock,
    profile_configuration_fingerprint: &str,
    transitive_headers_sha256: &str,
    boundary_registry_sha256: &str,
    toolchain_digest: &str,
    assumptions: &[String],
    progress_premises: &[String],
) -> Result<PreparedCacheKey, CppError> {
    let theorem_digest = canonical_json_sha256(&json!({
        "profile_id": resolved.profile_id,
        "target_id": target.bind.id,
        "qualified_name": target.qualified_name,
        "block_sha256": target.block_sha256,
        "generator": resolved.generator,
        "generator_input": resolved.generator_input,
        "generator_input_sha256": resolved.generator_input_sha256,
        "generated_path": resolved.generated_path,
        "generated_output_sha256": resolved.generated_output_sha256,
        "assumptions": assumptions,
        "progress_premises": progress_premises,
    }))?;

    let prepared = CacheKeyInputs {
        profile_id: resolved.profile_id.clone(),
        profile_configuration_fingerprint: profile_configuration_fingerprint.to_string(),
        target_id: target.bind.id.clone(),
        qualified_name: target.qualified_name.clone(),
        strategy: "modular".to_string(),
        proof_scope: ProofScope::Full,
        source_sha256: resolved.generated_output_sha256.clone(),
        sidecar_sha256: resolved.sidecar_sha256.clone(),
        transitive_headers_sha256: transitive_headers_sha256.to_string(),
        dependency_fingerprint: resolved.dual_binding_sha256.clone(),
        boundary_registry_sha256: boundary_registry_sha256.to_string(),
        toolchain_digest: toolchain_digest.to_string(),
        theorem_digest,
        assumptions: assumptions.to_vec(),
        progress_premises: progress_premises.to_vec(),
        generator_input_sha256: Some(resolved.generator_input_sha256.clone()),
        generated_output_sha256: Some(resolved.generated_output_sha256.clone()),
    }
    .prepare()?;
    Ok(prepared)
}

fn verify_antt_receipt_strict(
    receipt: &contracts_antt::AnTTReceipt,
    expected_theorems: &[String],
    label: &str,
) -> Result<(), CppError> {
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
        || receipt.dual_kernel.shown_theorems != expected_theorems
        || receipt.dual_kernel.axioms_none_count != expected_theorems.len()
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
    {
        return Err(fail(format!(
            "{label} dual-kernel AnTT verification failed (verdict={:?}, axioms_none={}/{}): {:?}",
            receipt.verdict,
            receipt.dual_kernel.axioms_none_count,
            expected_theorems.len(),
            receipt.elaboration
        )));
    }
    Ok(())
}

struct GeneratedTargetItem<'a> {
    resolved: &'a ResolvedGeneratedSource,
    sidecar: &'a SidecarFile,
    target: &'a TargetBlock,
    summary: CppExitSummary,
    exit_obligation: CppExitObligation,
    fsm_obligation: Option<CppFsmObligation>,
    progress_obligation: Option<CppProgressObligation>,
    functional_obligation: Option<CppFunctionalObligation>,
    functional_sha256: String,
    functional_unverified: Option<CppFunctionalUnverified>,
    unit_key: String,
    deps_sha256: String,
    cache_key: PreparedCacheKey,
    assumptions: Vec<String>,
    matched_boundaries: Vec<String>,
}

struct GeneratedDeclItem<'a> {
    resolved: &'a ResolvedGeneratedSource,
    target: &'a TargetBlock,
    summary: CppExitSummary,
    decl_kind: CppDeclarationHygieneKind,
    cache_key: PreparedCacheKey,
}

fn source_record(item: &GeneratedTargetItem<'_>, outcome: ProofStatus) -> Value {
    json!({
        "target_id": item.target.bind.id,
        "qualified_name": item.target.qualified_name,
        "generator": item.resolved.generator,
        "generator_input": item.resolved.generator_input,
        "generator_input_sha256": item.resolved.generator_input_sha256,
        "generated_path": item.resolved.generated_path,
        "generated_output_sha256": item.resolved.generated_output_sha256,
        "sidecar_path": item.sidecar.relpath,
        "dual_binding_sha256": item.resolved.dual_binding_sha256,
        "proof_input_key": item.cache_key.key(),
        "outcome": outcome,
        "exit_class": item.exit_obligation.exit_class,
        "progress_tier": item.progress_obligation.as_ref().map(|p| p.tier.as_str()),
        "progress_discharged_by_safety": false,
        "contract_sha256": item.target.block_sha256,
        "functional_sha256": item.functional_sha256,
        "functional_family": item.functional_obligation.as_ref().map(|f| f.family.as_str()),
        "theorem_strength": item.functional_obligation.as_ref().map(|f| f.theorem_strength.as_str()),
        "unlowered_clause_count": item.functional_unverified.as_ref().map_or(0, |u| u.unlowered_clause_count),
        "unlowered_clauses": item.functional_unverified.as_ref().map(|u| &u.lowering_report.unlowered),
        "functional_diagnostic": item.functional_unverified.as_ref().map(|u| u.diagnostic.as_str()),
        "fsm": item.summary.fsm,
        "ast_body_sha256": item.summary.ast_body_sha256,
        "deps_sha256": item.deps_sha256,
        "matched_boundaries": item.matched_boundaries,
        "assumptions": item.assumptions,
    })
}

fn declaration_record(d: &GeneratedDeclItem<'_>) -> Value {
    json!({
        "target_id": d.target.bind.id,
        "qualified_name": d.target.qualified_name,
        "generator": d.resolved.generator,
        "generator_input": d.resolved.generator_input,
        "generator_input_sha256": d.resolved.generator_input_sha256,
        "generated_path": d.resolved.generated_path,
        "generated_output_sha256": d.resolved.generated_output_sha256,
        "dual_binding_sha256": d.resolved.dual_binding_sha256,
        "proof_input_key": d.cache_key.key(),
        "decl_kind": d.decl_kind,
        "ast_body_sha256": d.summary.ast_body_sha256,
    })
}

/// Effective command for a declared generated implementation or its owning
/// source TU. Keep the same arguments for Clang extraction and M2 codegen.
#[derive(Serialize)]
struct GeneratedCommand {
    source: PathBuf,
    directory: PathBuf,
    flags: Vec<String>,
}

#[derive(Default, Serialize)]
struct GeneratedCommands {
    database_sha256: Option<String>,
    units: BTreeMap<String, GeneratedCommand>,
}

fn generated_unit(source: &ResolvedGeneratedSource) -> &str {
    if source.generated_path.ends_with(".cc")
        || source.generated_path.ends_with(".cpp")
        || source.generated_path.ends_with(".cxx")
    {
        &source.generated_path
    } else {
        source
            .translation_unit_anchor
            .as_deref()
            .unwrap_or(&source.generated_path)
    }
}

fn generated_database_sha256(builds: &Path, profile: &str) -> Result<Option<String>, CppError> {
    let path = strict_contained_path(builds, &format!("{profile}/compile_commands.json"))?;
    if path.try_exists().map_err(fail)? {
        Ok(Some(sha256_file(&path)?))
    } else {
        Ok(None)
    }
}

fn generated_commands(
    root: &Path,
    builds: &Path,
    profile: &str,
    sources: &[ResolvedGeneratedSource],
) -> Result<GeneratedCommands, CppError> {
    let path = strict_contained_path(builds, &format!("{profile}/compile_commands.json"))?;
    if !path.try_exists().map_err(fail)? {
        return Ok(GeneratedCommands::default());
    }
    let scope = ScopeFilter::new(root, vec![".".to_string()], vec![])?;
    let db = load_compile_commands(&path, &scope)?;
    let mut spec = crate::project::profile_spec(root, profile)?;
    if spec.target_triple.is_empty() {
        spec.target_triple = "x86_64-unknown-linux-gnu".into();
    }
    let mut units = BTreeMap::new();
    for source in sources {
        let unit = generated_unit(source);
        if units.contains_key(unit) {
            continue;
        }
        let file = if unit == source.generated_path {
            source.generated_abs_path.clone()
        } else {
            strict_contained_path(root, unit)?
                .canonicalize()
                .map_err(fail)?
        };
        // Generated implementations may be outside the source checkout.
        // Only a file explicitly listed in the manifest can match here.
        let candidates: Vec<_> = db
            .entries
            .iter()
            .filter(|e| !e.is_header_probe && e.file == file)
            .collect();
        let [entry] = candidates.as_slice() else {
            return Err(fail(format!(
                "missing or ambiguous generated compilation command for {unit} in {profile}"
            )));
        };
        units.insert(
            unit.to_owned(),
            GeneratedCommand {
                source: file,
                directory: entry.directory.clone(),
                flags: entry.arguments_for_profile(&spec, None),
            },
        );
    }
    Ok(GeneratedCommands {
        database_sha256: Some(db.sha256),
        units,
    })
}

struct LiveProfile<'a> {
    compiler: CompilerIdentity,
    dep_path_table: Vec<String>,
    source_probes_meta: BTreeMap<String, Value>,
    verified_items: Vec<GeneratedTargetItem<'a>>,
    decl_items: Vec<GeneratedDeclItem<'a>>,
    m2_compile_units: BTreeMap<String, (String, Vec<PathBuf>)>,
    counterexamples: BTreeMap<String, Box<contracts_verify::vc::ConcreteCounterexample>>,
}

/// Run source extraction and VC evaluation independently of cached outcomes.
#[allow(clippy::too_many_arguments)]
fn extract_live_profile<'a>(
    root: &Path,
    batch: &crate::probes::Batch<'_>,
    commands: &GeneratedCommands,
    registry: &BoundaryRegistry,
    resolved_list: &'a [ResolvedGeneratedSource],
    sidecars_by_gen: &'a BTreeMap<String, SidecarFile>,
    profile_config_fp: Option<&str>,
    boundary_registry_sha256: Option<&str>,
    toolchain_digest: Option<&str>,
) -> Result<LiveProfile<'a>, CppError> {
    let profile = batch.profile;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256 {
        return Err(fail("generated source verification requires pinned Clang"));
    }

    let matcher = BoundaryMatcher::new(registry);
    let profile_fp = match profile_config_fp {
        Some(fp) => fp.to_string(),
        None => canonical_json_sha256(&json!({
            "profile_id": profile,
            "flags": &batch.flags,
            "compile_commands": commands,
            "generated_sources": resolved_list.iter().map(ResolvedGeneratedSource::digest_record).collect::<Vec<_>>(),
        }))?,
    };
    let reg_sha = match boundary_registry_sha256 {
        Some(s) => s.to_string(),
        None => canonical_json_sha256(registry)?,
    };
    let tk_sha = match toolchain_digest {
        Some(s) => s.to_string(),
        None => canonical_json_sha256(&json!({
            "clang_sha256": compiler.binary_sha256,
            "antt_sha256": crate::ANTT_SHA256,
            "antt_core_sha256": crate::ANTT_CORE_SHA256,
        }))?,
    };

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

    let mut verified_items: Vec<GeneratedTargetItem<'_>> = Vec::new();
    let mut decl_items: Vec<GeneratedDeclItem<'_>> = Vec::new();
    let mut m2_compile_units: BTreeMap<String, (String, Vec<PathBuf>)> = BTreeMap::new();
    let mut source_probes_meta: BTreeMap<String, Value> = BTreeMap::new();
    let mut violations: Vec<String> = Vec::new();
    let mut counterexamples = BTreeMap::new();

    for resolved in resolved_list {
        let sc = sidecars_by_gen.get(&resolved.generated_path).ok_or_else(|| {
            fail(format!(
                "missing parsed sidecar for generated source `{}`",
                resolved.generated_path
            ))
        })?;
        let active_targets: Vec<&TargetBlock> = sc
            .target_blocks
            .iter()
            .filter(|t| {
                t.status == AnnotationStatus::Ready
                    && (t.effective_profiles.is_empty()
                        || t.effective_profiles.iter().any(|p| p == profile))
            })
            .collect();
        if active_targets.is_empty() {
            return Err(fail(format!(
                "generated source `{}` sidecar `{}` has 0 active ready targets for profile `{profile}`",
                resolved.generated_path, resolved.sidecar_path
            )));
        }

        let unit_key = generated_unit(resolved).to_owned();
        let command = commands.units.get(&unit_key);
        let flags = command.map_or(&batch.flags, |entry| &entry.flags);
        let mut inc_dirs = Vec::new();
        let probe_src = if let Some(entry) = command {
            format!("#include \"{}\"\n", entry.source.display())
        } else {
            inc_dirs = vec![root.to_path_buf(), root.join("include"), root.join("src")];
            let parent = resolved
                .generated_abs_path
                .parent()
                .unwrap_or(root)
                .to_path_buf();
            if !inc_dirs.contains(&parent) {
                inc_dirs.push(parent);
            }
            if unit_key == resolved.generated_path {
                format!("#include \"{}\"\n", resolved.generated_abs_path.display())
            } else {
                format!("#include \"{unit_key}\"\n")
            }
        };

        let tmp = tempfile::tempdir().map_err(fail)?;
        let probe_file = tmp.path().join("gen_probe.cc");
        let dep_file = tmp.path().join("gen_probe.d");
        let stderr_path = tmp.path().join("gen_probe.stderr");
        std::fs::write(&probe_file, &probe_src).map_err(fail)?;

        // Filtered declarations can omit an enclosing namespace or record,
        // leaving the sidecar as the only source of owner identity. Stream
        // the full TU once and match all active declarations in their scopes.
        let stderr_file = std::fs::File::create(&stderr_path).map_err(fail)?;
        let mut cmd = compiler_command(&compiler);
        cmd.args(flags);
        for dir in &inc_dirs {
            cmd.arg("-I").arg(dir);
        }
        let mut child = cmd
            .args([
                "-Xclang",
                "-ast-dump=json",
                "-fsyntax-only",
                "-MD",
                "-MT",
                "gen_probe",
                "-MF",
            ])
            .arg(&dep_file)
            .arg(command.map_or(&probe_file, |entry| &entry.source))
            .stdout(Stdio::piped())
            .stderr(Stdio::from(stderr_file))
            .spawn()
            .map_err(fail)?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| fail("failed to capture generated Clang AST stdout"))?;
        let extraction = extract_generated_from_reader(
            &resolved.generated_abs_path,
            &resolved.generated_path,
            BufReader::new(stdout),
            &active_targets,
        );
        let status = child.wait().map_err(fail)?;
        let mut summaries = extraction
            .map_err(fail)?
            .with_streamed_abi(flags)
            .summaries;
        if !status.success() {
            let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
            return Err(fail(format!(
                "Clang AST extraction failed for generated source `{}` in {profile}: {stderr}",
                resolved.generated_path
            )));
        }
        let deps = if let Some(entry) = command {
            crate::exits::compile_db_dependencies(root, &entry.directory, &dep_file, "gen_probe:")?
        } else {
            dependencies(root, &probe_file, &dep_file, "gen_probe:")?
        };

        // Fail closed if any active target in the sidecar was NOT found in the live Clang AST!
        for t in &active_targets {
            if !summaries.contains_key(&t.bind.id) {
                return Err(fail(format!(
                    "generated source target `{}` ({}) declared in `{}` was not found in Clang AST of `{}` ({profile})",
                    t.qualified_name, t.bind.id, resolved.sidecar_path, resolved.generated_path
                )));
            }
        }

        let deps_sha256 = canonical_json_sha256(&deps)?;
        let dep_indices = intern_deps(&deps);
        source_probes_meta.insert(
            resolved.generated_path.clone(),
            json!({
                "unit_key": unit_key,
                "effective_flags_sha256": canonical_json_sha256(flags)?,
                "probe_sha256": sha256_bytes(probe_src.as_bytes()),
                "dependencies_sha256": deps_sha256,
                "dep_indices": dep_indices,
                "target_count": active_targets.len(),
            }),
        );
        m2_compile_units
            .entry(unit_key.clone())
            .or_insert_with(|| (probe_src, inc_dirs));

        for t in active_targets {
            let summary = summaries.remove(&t.bind.id).expect("checked present above");
            let matched_entries = matcher.match_target(
                std::slice::from_ref(&t.qualified_name),
                std::slice::from_ref(&resolved.generated_path),
                None,
                root,
            );
            let matched_set: BTreeSet<String> =
                matched_entries.iter().map(|e| e.id.clone()).collect();
            let mut assumptions: Vec<String> = matched_entries
                .iter()
                .flat_map(|e| e.required_assumptions.iter().map(|a| a.id.clone()))
                .collect();
            assumptions.sort();
            assumptions.dedup();
            let matched_vec: Vec<String> = matched_set.iter().cloned().collect();

            // Audit FSM first so any bounds/termination bug fails closed with precise diagnostic.
            let fsm_obligation = match audit_cpp_fsm(t, &summary) {
                Ok(opt) => opt,
                Err(e) => {
                    violations.push(e.to_string());
                    continue;
                }
            };

            let exit_obligation = match audit_cpp_exit(t, &summary, matched_set.clone()) {
                Ok(Some(obl)) => obl,
                Ok(None) => {
                    let decl_kind = if summary.is_deleted
                        || summary.kind == "CXXDeductionGuideDecl"
                    {
                        CppDeclarationHygieneKind::Deleted
                    } else if summary.is_pure_virtual {
                        CppDeclarationHygieneKind::PureVirtual
                    } else {
                        CppDeclarationHygieneKind::ExternBoundary
                    };
                    let cache_key = build_generated_cache_key(
                        resolved,
                        t,
                        &profile_fp,
                        &deps_sha256,
                        &reg_sha,
                        &tk_sha,
                        &assumptions,
                        &[],
                    )?;
                    decl_items.push(GeneratedDeclItem {
                        resolved,
                        target: t,
                        summary,
                        decl_kind,
                        cache_key,
                    });
                    continue;
                }
                Err(CppExitViolation::UncaughtThrowUnderThrowsFalse {
                    target_id,
                    qualified_name,
                }) => {
                    violations.push(format!(
                        "uncaught CXXThrowExpr under `//@ throws false`: {qualified_name} ({target_id})"
                    ));
                    continue;
                }
                Err(CppExitViolation::FsmViolation { detail, .. }) => {
                    violations.push(detail);
                    continue;
                }
            };

            let dec_clauses: Vec<&str> = t.decreases().iter().map(|c| c.text.as_str()).collect();
            let prog_clauses: Vec<&str> = t
                .progress_clauses()
                .iter()
                .map(|c| c.text.as_str())
                .collect();
            let progress_obligation = classify_cpp_progress_with_clauses(
                &t.bind.id,
                &t.qualified_name,
                &summary,
                summary.is_directly_self_recursive,
                true,
                false,
                &dec_clauses,
                &prog_clauses,
            )
            .map_err(fail)?;
            let progress_premises: Vec<String> = progress_obligation
                .as_ref()
                .map(|p| p.premises.iter().cloned().collect())
                .unwrap_or_default();

            let (functional_obligation, functional_unverified) = match verify_live_cpp_functional(
                t,
                &summary,
                true,
                &matched_set,
                profile,
                &resolved.generated_output_sha256,
            ) {
                Ok(CppFunctionalAuditOutcome::Audited(obl)) => (Some(obl), None),
                Ok(CppFunctionalAuditOutcome::Unverified(unv))
                    if unv.proof_status == ProofStatus::ToolError =>
                {
                    return Err(fail(unv.diagnostic));
                }
                Ok(CppFunctionalAuditOutcome::Unverified(unv)) => (None, Some(unv)),
                Ok(CppFunctionalAuditOutcome::NotApplicable) => (None, None),
                Err(CppFunctionalViolation::NullReturnUnderNonnullEnsures {
                    target_id,
                    qualified_name,
                }) => {
                    violations.push(format!(
                            "return nullptr contradicts `ensures result != nullptr`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::MutationUnderUnchangedSelf {
                    target_id,
                    qualified_name,
                }) => {
                    violations.push(format!(
                            "receiver mutation contradicts `ensures self == old(self)`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::ReturnFieldMismatch {
                    target_id,
                    qualified_name,
                    expected_field,
                    observed_field,
                }) => {
                    violations.push(format!(
                            "getter field mismatch ({observed_field} != {expected_field}): {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::ReturnParamMismatch {
                    target_id,
                    qualified_name,
                    expected_param,
                    observed_param,
                }) => {
                    violations.push(format!(
                            "return param mismatch ({observed_param} != {expected_param}): {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::PreservedFieldMutated {
                    target_id,
                    qualified_name,
                    field,
                }) => {
                    violations.push(format!(
                        "preserved field `{field}` mutated: {qualified_name} ({target_id})"
                    ));
                    continue;
                }
                Err(CppFunctionalViolation::UnwrittenFieldEnsures {
                    target_id,
                    qualified_name,
                    expected_field,
                    observed_fields,
                }) => {
                    violations.push(format!(
                            "ensures field `{expected_field}` not written (observed {observed_fields:?}): {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::FsmSafetyViolation { detail, .. }) => {
                    violations.push(detail);
                    continue;
                }
                Err(CppFunctionalViolation::MissingBitmaskBounds {
                    target_id,
                    qualified_name,
                    expected_mask,
                }) => {
                    violations.push(format!(
                            "missing bitwise mask bounds on `{expected_mask}` required by `bounded_by_mask({expected_mask})`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::MissingAcquireBarrier {
                    target_id,
                    qualified_name,
                    expected_target,
                }) => {
                    violations.push(format!(
                            "missing acquire memory barrier on `{expected_target}` required by `acquire_load({expected_target})`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::MissingReleaseBarrier {
                    target_id,
                    qualified_name,
                    expected_target,
                }) => {
                    violations.push(format!(
                            "missing release memory barrier on `{expected_target}` required by `release_store({expected_target})`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::MissingEmittedValue {
                    target_id,
                    qualified_name,
                    target,
                    expected_value,
                }) => {
                    violations.push(format!(
                            "missing emitted value `{expected_value}` on `{target}` required by `emits_value({target}, {expected_value})`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::ExcessiveSequentialCalls {
                    target_id,
                    qualified_name,
                    callee,
                    observed_max_calls,
                }) => {
                    violations.push(format!(
                            "callee `{callee}` invoked {observed_max_calls} times on a single path, violating `calls_at_most_once({callee})`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::MissingRequiredCall {
                    target_id,
                    qualified_name,
                    callee,
                }) => {
                    violations.push(format!(
                            "required callee `{callee}` never invoked, violating `calls_at_least_once({callee})`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::ForbiddenPostCallAccess {
                    target_id,
                    qualified_name,
                    callee,
                    accessed_target,
                }) => {
                    violations.push(format!(
                            "forbidden post-call access to `{accessed_target}` after `{callee}`, violating `no_access_after({callee}, {accessed_target})`: {qualified_name} ({target_id})"
                        ));
                    continue;
                }
                Err(CppFunctionalViolation::VcRefuted {
                    target_id,
                    qualified_name,
                    counterexample,
                }) => (
                    None,
                    Some(crate::exits::refuted_target(
                        target_id,
                        qualified_name,
                        counterexample,
                        &mut counterexamples,
                    )),
                ),
            };

            let mut proof_assumptions = assumptions.clone();
            let functional_sha256 = canonical_json_sha256(&functional_obligation)?;
            proof_assumptions.push(format!("functional-sha256:{functional_sha256}"));
            let cache_key = build_generated_cache_key(
                resolved,
                t,
                &profile_fp,
                &deps_sha256,
                &reg_sha,
                &tk_sha,
                &proof_assumptions,
                &progress_premises,
            )?;

            verified_items.push(GeneratedTargetItem {
                resolved,
                sidecar: sc,
                target: t,
                summary,
                exit_obligation,
                fsm_obligation,
                progress_obligation,
                functional_obligation,
                functional_sha256,
                functional_unverified,
                unit_key: unit_key.clone(),
                deps_sha256: deps_sha256.clone(),
                cache_key,
                assumptions,
                matched_boundaries: matched_vec,
            });
        }
    }

    if !violations.is_empty() {
        return Err(fail(format!(
            "generated C++ soundness/FSM violation(s) in {profile}: {}",
            violations.join("; ")
        )));
    }
    if verified_items.is_empty() && decl_items.is_empty() {
        return Err(fail(format!(
            "no generated C++ targets verified in {profile}"
        )));
    }

    Ok(LiveProfile {
        compiler,
        dep_path_table,
        source_probes_meta,
        verified_items,
        decl_items,
        m2_compile_units,
        counterexamples,
    })
}

/// Verify all declared `[[generated_sources]]` for one `profile`, performing:
/// - dual-SHA resolution & fail-closed validation,
/// - real Clang AST JSON extraction & FSM pointer-bounds/termination audit,
/// - dual-kernel AnTT verification at L1 (`Cleanup`/`External`), FSM (`Bounds`/`Temporal`),
///   Progress (`Temporal`, `discharged_by_safety == false`), L3 (semantic
///   verification conditions or a separately classified structural AST audit),
///   and L4 M2 (`compile_and_inspect_tu` -> LLVM IR + ELF64 -> `Preservation.antt`),
/// - optional `CacheStore` lookup/publication keyed on BOTH `generator_input_sha256`
///   and `generated_output_sha256`,
/// - and TOCTOU post-verification of every input and generated file SHA-256.
#[allow(clippy::too_many_arguments)]
pub fn verify_profile(
    root: &Path,
    project: &CppProjectConfig,
    registry: &BoundaryRegistry,
    runner: &AnTTRunner,
    profile: &str,
    builds: Option<&Path>,
    cache_store: Option<&CacheStore>,
    profile_config_fp: Option<&str>,
    boundary_registry_sha256: Option<&str>,
    toolchain_digest: Option<&str>,
) -> Result<Option<Value>, CppError> {
    if project.generated_sources.is_empty() {
        return Ok(None);
    }
    let Some(build_dir) = builds else {
        return Ok(None);
    };

    let resolved_list = resolve_generated_sources(root, project, profile, build_dir)?;
    let sidecars_by_gen = load_and_lint_generated_sidecars(root, project, registry)?;
    let batch = crate::probes::Batch::new(root, project, profile, Some(build_dir))?;

    let commands = generated_commands(root, build_dir, profile, &resolved_list)?;
    let LiveProfile {
        compiler,
        dep_path_table,
        source_probes_meta,
        verified_items,
        decl_items,
        m2_compile_units,
        counterexamples,
    } = extract_live_profile(
        root,
        &batch,
        &commands,
        registry,
        &resolved_list,
        &sidecars_by_gen,
        profile_config_fp,
        boundary_registry_sha256,
        toolchain_digest,
    )?;

    // Check CacheStore for hits/misses before running dual-kernel AnTT & M2 compilation.
    let mut cached_target_entries: BTreeMap<String, CacheEntry> = BTreeMap::new();
    if let Some(store) = cache_store {
        for item in &verified_items {
            if item.functional_obligation.is_none() {
                continue;
            }
            if let Some(hit) = store.lookup(&item.cache_key)? {
                if hit.outcome != ProofStatus::Conditional {
                    return Err(fail("unexpected generated cache outcome"));
                }
                cached_target_entries.insert(item.target.bind.id.clone(), hit);
            }
        }
    }

    // L3 receipts cover entire same-strength batches. A neighbor can change
    // without invalidating this target's key, so check the complete batch
    // before crediting any member with a hit (including its L4 evidence).
    let mut func_items: Vec<(usize, CppFunctionalObligation)> = verified_items
        .iter()
        .enumerate()
        .filter_map(|(idx, i)| i.functional_obligation.clone().map(|o| (idx, o)))
        .collect();
    func_items.sort_by_key(|(_, o)| o.theorem_strength);
    let compilation_sha256 =
        canonical_json_sha256(&(crate::CLANG_SHA256, &batch.flags, &commands))?;
    let mut func_chunk_receipts = Vec::new();
    let mut func_receipt_sha_by_idx = BTreeMap::new();
    let mut func_cache_inputs = BTreeMap::new();
    for (chunk_idx, slice) in func_items
        .chunk_by(|a, b| a.1.theorem_strength == b.1.theorem_strength)
        .flat_map(|group| group.chunks(GENERATED_CHUNK_SIZE))
        .enumerate()
    {
        let obligations: Vec<_> = slice.iter().map(|(_, o)| o.clone()).collect();
        let ev = json!({
            "profile": profile,
            "chunk": chunk_idx,
            "kind": "generated-cpp-functional",
            "compilation_sha256": compilation_sha256,
            "targets": slice.iter().map(|(idx, o)| {
                let it = &verified_items[*idx];
                json!({
                    "target_id": it.target.bind.id,
                    "qualified_name": it.target.qualified_name,
                    "contract_sha256": it.target.block_sha256,
                    "generated_path": it.resolved.generated_path,
                    "generated_output_sha256": it.resolved.generated_output_sha256,
                    "dual_binding_sha256": it.resolved.dual_binding_sha256,
                    "ast_body_sha256": it.summary.ast_body_sha256,
                    "theorem_strength": o.theorem_strength,
                    "functional_sha256": it.functional_sha256,
                    "deps_sha256": it.deps_sha256,
                    "proof_input_key": it.cache_key.key(),
                })
            }).collect::<Vec<_>>(),
        });
        let proj =
            build_cpp_functional_project(&format!("cpp_gen_func_c{chunk_idx}"), &ev, &obligations)
                .map_err(fail)?;
        let batch_digest = canonical_json_sha256(&ev)?;
        let warm = slice.iter().all(|(_, o)| {
            cached_target_entries
                .get(&o.target_id)
                .is_some_and(|entry| {
                    entry
                        .generated_inputs
                        .get("functional_batch_sha256")
                        .and_then(Value::as_str)
                        == Some(batch_digest.as_str())
                })
        });
        let receipt = if warm {
            // Store the receipt once per batch and its digest on every member.
            let first = &cached_target_entries[&slice[0].1.target_id];
            let saved = first
                .generated_inputs
                .get("functional_receipt")
                .ok_or_else(|| fail("missing cached functional receipt"))?;
            serde_json::from_value(saved.clone())?
        } else {
            runner.verify_project(&proj)?
        };
        crate::exits::verify_functional_receipt(&receipt, &proj)?;
        for (position, (idx, o)) in slice.iter().enumerate() {
            if warm {
                let cached = &cached_target_entries[&o.target_id];
                if cached
                    .checks
                    .get("source_contract_kernel")
                    .and_then(|c| c.log_sha256.as_ref())
                    != Some(&receipt.receipt_sha256)
                {
                    return Err(fail("cached target does not match functional receipt"));
                }
            } else {
                cached_target_entries.remove(&o.target_id);
                func_cache_inputs.insert(
                    *idx,
                    (
                        batch_digest.clone(),
                        if position == 0 {
                            json!(receipt)
                        } else {
                            Value::Null
                        },
                    ),
                );
            }
            func_receipt_sha_by_idx.insert(*idx, receipt.receipt_sha256.clone());
        }
        func_chunk_receipts.push(json!({"receipt":receipt,"inputs":ev,"obligations":obligations}));
    }

    let cache_hits = cached_target_entries.len();
    let cache_misses = verified_items.len() - cache_hits;
    let need_live_proofs = cache_misses > 0;

    // Dual-kernel AnTT L1 Exit proofs (`Cleanup.antt` + `External.antt`).
    let mut exit_chunk_receipts = Vec::new();
    let mut exit_theorems = Vec::new();
    if need_live_proofs && !verified_items.is_empty() {
        for (chunk_idx, slice) in verified_items.chunks(GENERATED_CHUNK_SIZE).enumerate() {
            let obligations: Vec<CppExitObligation> =
                slice.iter().map(|i| i.exit_obligation.clone()).collect();
            let ev = json!({
                "profile": profile,
                "chunk": chunk_idx,
                "kind": "generated-cpp-exits",
                "targets": slice.iter().map(|i| json!({
                    "target_id": i.target.bind.id,
                    "generated_path": i.resolved.generated_path,
                    "generator_input_sha256": i.resolved.generator_input_sha256,
                    "generated_output_sha256": i.resolved.generated_output_sha256,
                    "dual_binding_sha256": i.resolved.dual_binding_sha256,
                    "ast_body_sha256": i.summary.ast_body_sha256,
                })).collect::<Vec<_>>(),
            });
            let proj = build_cpp_exits_project(&format!("cpp_gen_exits_c{chunk_idx}"), &ev, &obligations)
                .map_err(fail)?;
            let receipt = runner.verify_project(&proj)?;
            verify_antt_receipt_strict(&receipt, &proj.shown_theorems, "generated exits")?;
            exit_theorems.extend(proj.shown_theorems);
            exit_chunk_receipts.push(serde_json::to_value(receipt)?);
        }
    }

    // Dual-kernel AnTT FSM Bounds + Termination proofs (`Bounds.antt` + `Temporal.antt`).
    let fsm_obligations: Vec<CppFsmObligation> = verified_items
        .iter()
        .filter_map(|i| i.fsm_obligation.clone())
        .collect();
    let mut fsm_receipt_val = Value::Null;
    if need_live_proofs && !fsm_obligations.is_empty() {
        let fsm_ev = json!({
            "profile": profile,
            "kind": "generated-cpp-fsm-bounds-and-termination",
            "fsm_count": fsm_obligations.len(),
            "targets": fsm_obligations.iter().map(|o| json!({
                "target_id": o.target_id,
                "qualified_name": o.qualified_name,
                "guarded_deref_count": o.guarded_deref_count,
                "monotonic_advance_count": o.monotonic_advance_count,
                "fsm_cfg_sha256": o.fsm_cfg_sha256,
            })).collect::<Vec<_>>(),
        });
        let proj = build_cpp_fsm_project("cpp_gen_fsm", &fsm_ev, &fsm_obligations).map_err(fail)?;
        let receipt = runner.verify_project(&proj)?;
        verify_antt_receipt_strict(&receipt, &proj.shown_theorems, "generated FSM")?;
        fsm_receipt_val = serde_json::to_value(receipt)?;
    }

    // Dual-kernel AnTT Progress proof (`Temporal.antt`, `progress.discharged_by_safety == false`).
    let mut progress_counts: BTreeMap<String, usize> = BTreeMap::new();
    for item in &verified_items {
        if let Some(ref p) = item.progress_obligation {
            *progress_counts.entry(p.tier.as_str().to_string()).or_default() += 1;
        }
    }
    let progress_summary = json!({
        "discharged_by_safety": false,
        "by_tier": progress_counts,
        "verified_count": verified_items.iter().filter(|i| i.progress_obligation.is_some()).count(),
        "fsm_verified_count": verified_items.iter().filter(|i| {
            i.progress_obligation.as_ref().is_some_and(|p| p.tier == CppProgressTier::FsmMonotonicCursorTermination)
        }).count(),
    });
    let progress_receipt_val = if need_live_proofs && !verified_items.is_empty() {
        let proj = build_cpp_progress_project(
            "cpp_gen_progress",
            &json!({
                "profile": profile,
                "progress_summary": &progress_summary,
                "generated_sources": resolved_list.iter().map(ResolvedGeneratedSource::digest_record).collect::<Vec<_>>(),
            }),
        )
        .map_err(fail)?;
        let receipt = runner.verify_project(&proj)?;
        verify_antt_receipt_strict(&receipt, &proj.shown_theorems, "generated progress")?;
        serde_json::to_value(receipt)?
    } else {
        Value::Null
    };

    // L4 M2 Executable Preservation: authentic pinned Clang LLVM IR + x86-64 ELF64 + `Preservation.antt::refines`.
    let mut m2_tu_artifacts: BTreeMap<String, CompiledTuSummary> = BTreeMap::new();
    let mut m2_obligations_by_idx: Vec<(usize, CppM2PreservationObligation)> = Vec::new();
    let mut m2_chunk_receipts = Vec::new();
    let mut m2_receipt_by_idx: BTreeMap<usize, (String, String, CppM2PreservationObligation)> =
        BTreeMap::new();

    if need_live_proofs && !func_receipt_sha_by_idx.is_empty() {
        let mut unit_to_targets: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for &item_idx in func_receipt_sha_by_idx.keys() {
            unit_to_targets
                .entry(verified_items[item_idx].unit_key.clone())
                .or_default()
                .push(item_idx);
        }
        for (unit_name, (probe_src, inc_dirs)) in &m2_compile_units {
            let Some(target_indices) = unit_to_targets.get(unit_name) else {
                continue;
            };
            let inc_refs: Vec<&Path> = inc_dirs.iter().map(PathBuf::as_path).collect();
            let flags = commands
                .units
                .get(unit_name)
                .map_or(&batch.flags, |entry| &entry.flags);
            let tu_arts = compile_and_inspect_tu(&compiler, flags, &inc_refs, unit_name, probe_src)
                .map_err(fail)?;
            for &idx in target_indices {
                let item = &verified_items[idx];
                let sc_receipt = func_receipt_sha_by_idx[&idx].clone();
                let binding = tu_arts.resolve_symbol_binding(
                    &item.resolved.generated_path,
                    item.summary.line,
                    &item.target.qualified_name,
                );
                let mut premises = BTreeSet::from([
                    project.boundaries.compiler_boundary_id.clone(),
                    format!("generated-dual-sha256:{}", item.resolved.dual_binding_sha256),
                    format!(
                        "Authentic pinned Clang LLVM IR ({}) and x86-64 ELF64 object ({}) verified via dual-kernel Preservation.antt::refines [symbol-binding={}].",
                        &tu_arts.llvm_ir_sha256[..16],
                        &tu_arts.object_sha256[..16],
                        binding.kind.as_str(),
                    ),
                ]);
                for b in &item.matched_boundaries {
                    premises.insert(format!("boundary:{b}"));
                }
                m2_obligations_by_idx.push((
                    idx,
                    CppM2PreservationObligation {
                        profile_id: profile.to_owned(),
                        target_id: item.target.bind.id.clone(),
                        qualified_name: item.target.qualified_name.clone(),
                        source_file: item.resolved.generated_path.clone(),
                        ast_body_sha256: item.summary.ast_body_sha256.clone(),
                        block_sha256: item.target.block_sha256.clone(),
                        source_contract_receipt_sha256: sc_receipt,
                        llvm_ir_sha256: tu_arts.llvm_ir_sha256.clone(),
                        object_sha256: tu_arts.object_sha256.clone(),
                        symbol_binding_kind: Some(binding.kind),
                        elf_symbol_name: binding.elf_symbol_name,
                        elf_symbol_sha256: binding.elf_symbol_sha256,
                        asm_witness: None,
                        coro_witness: None,
                        tracked_raii_slots: item.summary.destructor_types.len(),
                        has_coroutine: item.summary.has_coroutine,
                        matched_boundaries: item.matched_boundaries.iter().cloned().collect(),
                        premises,
                    },
                ));
            }
            m2_tu_artifacts.insert(unit_name.clone(), tu_arts.summarize().map_err(fail)?);
        }
        m2_obligations_by_idx.sort_by_key(|(idx, _)| *idx);

        for (chunk_idx, slice) in m2_obligations_by_idx
            .chunks(GENERATED_CHUNK_SIZE)
            .enumerate()
        {
            let obligations: Vec<CppM2PreservationObligation> =
                slice.iter().map(|(_, o)| o.clone()).collect();
            let ev = json!({
                "profile": profile,
                "chunk": chunk_idx,
                "kind": "generated-cpp-m2-preservation",
                "compiler_sha256": compiler.binary_sha256,
                "targets": slice.iter().map(|(item_idx, o)| json!({
                    "target_id": o.target_id,
                    "generated_path": o.source_file,
                    "dual_binding_sha256": verified_items[*item_idx].resolved.dual_binding_sha256,
                    "llvm_ir_sha256": o.llvm_ir_sha256,
                    "object_sha256": o.object_sha256,
                    "symbol_binding_kind": o.symbol_binding_kind,
                })).collect::<Vec<_>>(),
            });
            let proj = build_cpp_m2_preservation_project(&ev, &obligations).map_err(fail)?;
            let receipt = runner.verify_project(&proj)?;
            verify_antt_receipt_strict(&receipt, &proj.shown_theorems, "generated M2 preservation")?;
            let rsha = receipt.receipt_sha256.clone();
            for ((item_idx, obl), thm) in slice.iter().zip(proj.shown_theorems.iter()) {
                m2_receipt_by_idx.insert(*item_idx, (rsha.clone(), thm.clone(), obl.clone()));
            }
            m2_chunk_receipts.push(serde_json::to_value(receipt)?);
        }
    }

    // Declaration-hygiene dual-kernel AnTT proofs for any bodyless/deleted generated decls.
    let mut decl_receipts = Vec::new();
    if !decl_items.is_empty() {
        let obligations: Vec<CppDeclarationHygieneObligation> = decl_items
            .iter()
            .map(|d| CppDeclarationHygieneObligation {
                target_id: d.target.bind.id.clone(),
                qualified_name: d.target.qualified_name.clone(),
                decl_kind: d.decl_kind,
                ast_body_sha256: d.summary.ast_body_sha256.clone(),
                block_sha256: d.target.block_sha256.clone(),
            })
            .collect();
        let proj = build_cpp_declarations_project(
            "cpp_gen_decls",
            &json!({ "profile": profile, "declarations": &obligations }),
            &obligations,
        )
        .map_err(fail)?;
        let receipt = runner.verify_project(&proj)?;
        verify_antt_receipt_strict(&receipt, &proj.shown_theorems, "generated declarations")?;
        decl_receipts.push(serde_json::to_value(receipt)?);
    }

    // TOCTOU post-check BEFORE caching or sealing report: re-hash every generator input,
    // generated C++ output, sidecar, and TU anchor!
    let fresh_resolved = resolve_generated_sources(root, project, profile, build_dir)?;
    if fresh_resolved != resolved_list
        || generated_database_sha256(build_dir, profile)? != commands.database_sha256
    {
        return Err(fail(format!(
            "generated source inputs or outputs changed during verification of {profile}"
        )));
    }

    // Store fresh entries in CacheStore (when supplied) keyed on BOTH SHAs!
    let mut target_records = Vec::with_capacity(verified_items.len() + decl_items.len());
    for (idx, item) in verified_items.iter().enumerate() {
        let was_cached = cached_target_entries.contains_key(&item.target.bind.id);
        let outcome = if let Some(unverified) = &item.functional_unverified {
            unverified.proof_status
        } else if was_cached {
            cached_target_entries[&item.target.bind.id].outcome
        } else if m2_receipt_by_idx.contains_key(&idx) {
            ProofStatus::Conditional
        } else {
            ProofStatus::Unproved
        };

        if let Some(store) = cache_store {
            if !was_cached && outcome.is_discharged() {
                let (m2_rsha, m2_thm, m2_obl) = &m2_receipt_by_idx[&idx];
                let func_rsha = &func_receipt_sha_by_idx[&idx];
                let (batch_digest, receipt) = func_cache_inputs
                    .remove(&idx)
                    .ok_or_else(|| fail("missing functional batch for cached target"))?;
                let verdict_sha =
                    canonical_json_sha256(&(m2_rsha, m2_thm, &item.resolved.dual_binding_sha256))?;
                let theorem_sha =
                    canonical_json_sha256(&(m2_thm, m2_rsha, &item.resolved.dual_binding_sha256))?;
                let retained = BTreeMap::from([
                    (
                        "checked-artifacts/checked".to_string(),
                        verdict_sha.clone(),
                    ),
                    (
                        "checked-artifacts/checked.verdict".to_string(),
                        verdict_sha,
                    ),
                    (
                        "checked-artifacts/checked.theorem".to_string(),
                        theorem_sha,
                    ),
                    (
                        "checked-artifacts/llvm_ir".to_string(),
                        m2_obl.llvm_ir_sha256.clone(),
                    ),
                    (
                        "checked-artifacts/elf64_object".to_string(),
                        m2_obl.object_sha256.clone(),
                    ),
                ]);
                let checks = BTreeMap::from([
                    (
                        "source_to_model".to_string(),
                        CheckReceipt {
                            status: "checked".into(),
                            log_sha256: Some(item.summary.ast_body_sha256.clone()),
                            selected_verdict: None,
                            retained_artifacts: None,
                        },
                    ),
                    (
                        "source_contract".to_string(),
                        CheckReceipt {
                            status: "checked".into(),
                            log_sha256: Some(item.target.block_sha256.clone()),
                            selected_verdict: None,
                            retained_artifacts: None,
                        },
                    ),
                    (
                        "source_contract_kernel".to_string(),
                        CheckReceipt {
                            status: "checked".into(),
                            log_sha256: Some(func_rsha.clone()),
                            selected_verdict: None,
                            retained_artifacts: None,
                        },
                    ),
                    (
                        "ir_to_rattle_mir".to_string(),
                        CheckReceipt {
                            status: "checked".into(),
                            log_sha256: Some(m2_obl.llvm_ir_sha256.clone()),
                            selected_verdict: Some("conditional".into()),
                            retained_artifacts: Some(retained.clone()),
                        },
                    ),
                    (
                        "backend_action_graph".to_string(),
                        CheckReceipt {
                            status: "checked".into(),
                            log_sha256: Some(m2_rsha.clone()),
                            selected_verdict: Some("conditional".into()),
                            retained_artifacts: Some(retained),
                        },
                    ),
                ]);
                let progress = ProgressRecord {
                    outcome: if item.progress_obligation.is_some() {
                        ProofStatus::Conditional
                    } else {
                        ProofStatus::Unproved
                    },
                    discharged_by_safety: false,
                    premises: item
                        .progress_obligation
                        .as_ref()
                        .map(|p| p.premises.iter().cloned().collect())
                        .unwrap_or_else(|| vec!["generated-progress-unproved".to_string()]),
                };
                let entry = CacheEntry::build(
                    &item.cache_key,
                    AnnotationStatus::Ready,
                    outcome,
                    progress,
                    checks,
                    BTreeMap::from([
                        (
                            "dual_binding_sha256".to_string(),
                            item.resolved.dual_binding_sha256.clone(),
                        ),
                        ("m2_theorem".to_string(), m2_thm.clone()),
                    ]),
                    BTreeMap::from([
                        ("functional_batch_sha256".to_string(), json!(batch_digest)),
                        ("functional_receipt".to_string(), receipt),
                        (
                            "generator_input_sha256".to_string(),
                            json!(item.resolved.generator_input_sha256),
                        ),
                        (
                            "generated_output_sha256".to_string(),
                            json!(item.resolved.generated_output_sha256),
                        ),
                        (
                            "dual_binding_sha256".to_string(),
                            json!(item.resolved.dual_binding_sha256),
                        ),
                    ]),
                )?;
                store.store(&item.cache_key, &entry)?;
            }
        }

        let mut record = source_record(item, outcome);
        record["cache_hit"] = json!(was_cached);
        record["m2_symbol_binding"] = json!(m2_receipt_by_idx
            .get(&idx)
            .and_then(|(_, _, o)| o.symbol_binding_kind));
        target_records.push(record);
    }
    target_records.extend(decl_items.iter().map(declaration_record));

    let direct_elf_symbols = m2_obligations_by_idx
        .iter()
        .filter(|(_, o)| o.symbol_binding_kind == Some(SymbolBindingKind::DirectElfSymbol))
        .count();
    let inlined_dwarf_subprograms = m2_obligations_by_idx
        .iter()
        .filter(|(_, o)| o.symbol_binding_kind == Some(SymbolBindingKind::InlinedDwarfSubprogram))
        .count();
    let uninstantiated_template_units = m2_obligations_by_idx
        .iter()
        .filter(|(_, o)| {
            o.symbol_binding_kind == Some(SymbolBindingKind::UninstantiatedTemplateUnit)
        })
        .count();

    let resolved_records: Vec<Value> = resolved_list
        .iter()
        .map(ResolvedGeneratedSource::digest_record)
        .collect();

    let unverified_functional_targets: Vec<&CppFunctionalUnverified> = verified_items
        .iter()
        .filter_map(|i| i.functional_unverified.as_ref())
        .collect();
    let total_unlowered_clauses: usize = unverified_functional_targets
        .iter()
        .map(|u| u.unlowered_clause_count)
        .sum();
    let functional_structural_ast_audit_count = func_items
        .iter()
        .filter(|(_, o)| o.theorem_strength == contracts_schema::TheoremStrength::StructuralAstAudit)
        .count();
    let functional_semantic_vc_proved_count = func_items
        .iter()
        .filter(|(_, o)| o.theorem_strength == contracts_schema::TheoremStrength::SemanticVcProved)
        .count();

    let report = json!({
        "schema_version": 1,
        "kind": "cpp-generated-verification-profile-report",
        "profile": profile,
        "status": if counterexamples.is_empty() { "conditional" } else { "violated" },
        "progress": {
            "discharged_by_safety": false,
            "summary": progress_summary,
        },
        "cache": {
            "hits": cache_hits,
            "misses": cache_misses,
        },
        "evidence": {
            "compiler": compiler,
            "flags": batch.flags,
            "compile_commands_sha256": commands.database_sha256,
            "generated_sources": resolved_records,
            "source_probes": source_probes_meta,
            "dep_path_table": dep_path_table,
            "verified_target_count": verified_items.len(),
            "declaration_target_count": decl_items.len(),
            "fsm_verified_count": fsm_obligations.len(),
            "functional_verified_count": func_items.len(),
            "functional_structural_ast_audit_count": functional_structural_ast_audit_count,
            "functional_semantic_vc_proved_count": functional_semantic_vc_proved_count,
            "functional_unverified_count": unverified_functional_targets.len(),
            "functional_refuted_count": counterexamples.len(),
            "counterexamples": counterexamples,
            "unlowered_clause_count": total_unlowered_clauses,
            "unverified_functional_targets": unverified_functional_targets,
            "m2_verified_count": m2_obligations_by_idx.len(),
            "m2_summary": {
                "compiled_units": m2_tu_artifacts.len(),
                "direct_elf_symbols": direct_elf_symbols,
                "inlined_dwarf_subprograms": inlined_dwarf_subprograms,
                "uninstantiated_template_units": uninstantiated_template_units,
            },
            "m2_tu_artifacts": m2_tu_artifacts,
            "targets": target_records,
        },
        "antt_exit_receipts": exit_chunk_receipts,
        "antt_fsm_receipt": fsm_receipt_val,
        "antt_progress_receipt": progress_receipt_val,
        "antt_functional_receipts": func_chunk_receipts,
        "antt_m2_receipts": m2_chunk_receipts,
        "antt_declaration_receipts": decl_receipts,
    });

    Ok(Some(report))
}

/// A public report has no trusted snapshot digest. Re-extract every target and
/// compare its actual VC outcome, including unsupported and refuted targets
/// which do not carry kernel receipts. Scoped replay authenticates the entire
/// snapshot separately, so it need not repeat this source pass.
pub fn replay_profile_report(
    root: &Path,
    project: &CppProjectConfig,
    profile: &str,
    builds: Option<&Path>,
    report: Option<&Value>,
) -> Result<(), CppError> {
    let batch = crate::probes::Batch::new(root, project, profile, builds)?;
    replay(root, project, &batch, builds, report)?;
    let (Some(builds), Some(report)) = (builds, report) else {
        return Ok(());
    };
    let cfg = load_config(&strict_contained_path(root, "contracts.toml")?)?;
    if *project != CppProjectConfig::load(root)?
        || !project.declared_profiles(&cfg).iter().any(|p| p == profile)
    {
        return Err(fail("generated profile configuration changed"));
    }
    let (registry, _) = contracts_boundaries::load_registry(
        &strict_contained_path(root, &cfg.boundaries.registry)?,
        root,
        true,
    )?;
    let resolved = resolve_generated_sources(root, project, profile, builds)?;
    let sidecars = load_and_lint_generated_sidecars(root, project, &registry)?;
    let commands = generated_commands(root, builds, profile, &resolved)?;
    let live = extract_live_profile(
        root, &batch, &commands, &registry, &resolved, &sidecars, None, None, None,
    )?;
    let evidence = &report["evidence"];
    let mut records = evidence["targets"]
        .as_array()
        .expect("checked during replay")
        .iter();
    let mut unverified = Vec::new();
    let mut hits = 0usize;
    for item in &live.verified_items {
        let outcome = if let Some(reason) = &item.functional_unverified {
            unverified.push(reason);
            reason.proof_status
        } else if item.functional_obligation.is_some() {
            ProofStatus::Conditional
        } else {
            ProofStatus::Unproved
        };
        let saved = records
            .next()
            .ok_or_else(|| fail("missing generated source result"))?;
        // Cache reuse and symbol binding are properties of the build run.
        // Neither can change which source obligations or outcomes are valid.
        let cached = saved["cache_hit"]
            .as_bool()
            .ok_or_else(|| fail("missing generated cache status"))?;
        hits += usize::from(cached);
        let symbol: Option<SymbolBindingKind> =
            serde_json::from_value(saved["m2_symbol_binding"].clone())?;
        let mut expected = source_record(item, outcome);
        expected["cache_hit"] = json!(cached);
        expected["m2_symbol_binding"] = json!(symbol);
        if (cached && !outcome.is_discharged())
            || symbol.is_some() != (outcome.is_discharged() && report["cache"]["misses"] != 0)
            || saved != &expected
        {
            return Err(fail(format!(
                "live generated outcome mismatch for {}",
                item.target.bind.id
            )));
        }
    }
    if !records
        .cloned()
        .eq(live.decl_items.iter().map(declaration_record))
        || evidence["counterexamples"] != json!(live.counterexamples)
        || evidence["unverified_functional_targets"] != json!(unverified)
        || report["cache"]["hits"] != hits
        || report["cache"]["misses"] != live.verified_items.len() - hits
        || evidence["functional_unverified_count"] != unverified.len()
        || evidence["unlowered_clause_count"]
            != unverified
                .iter()
                .map(|u| u.unlowered_clause_count)
                .sum::<usize>()
        || evidence["verified_target_count"] != live.verified_items.len()
        || evidence["declaration_target_count"] != live.decl_items.len()
        || evidence["compiler"] != json!(live.compiler)
        || evidence["source_probes"] != json!(live.source_probes_meta)
        || evidence["dep_path_table"] != json!(live.dep_path_table)
        || resolve_generated_sources(root, project, profile, builds)? != resolved
        || generated_database_sha256(builds, profile)? != commands.database_sha256
    {
        return Err(fail(
            "generated evidence differs from live source extraction",
        ));
    }
    Ok(())
}

/// Fail-closed replay verification for `generated_reports[profile]`.
///
/// Re-resolves every `[[generated_sources]]` declaration against `<builds>/<profile>/`,
/// recomputes BOTH `generator_input_sha256` and `generated_output_sha256` (plus
/// sidecar, TU anchor, dual-binding digest, and Clang dependency closure digests),
/// and fails closed if any file is missing, modified, or stale relative to the
/// recorded report!
pub(crate) fn replay(
    root: &Path,
    project: &CppProjectConfig,
    batch: &crate::probes::Batch<'_>,
    builds: Option<&Path>,
    report: Option<&Value>,
) -> Result<(), CppError> {
    let profile = batch.profile;
    if project.generated_sources.is_empty() || builds.is_none() {
        if report.is_some() {
            return Err(fail(format!(
                "unexpected generated source report in {profile} without active generated sources"
            )));
        }
        return Ok(());
    }
    let build_dir = builds.expect("checked above");
    let report = report.ok_or_else(|| {
        fail(format!(
            "missing generated source verification report for {profile}"
        ))
    })?;

    let ev = &report["evidence"];
    crate::exits::replay_refutations(
        &report["status"],
        &ev["functional_refuted_count"],
        &ev["counterexamples"],
        &ev["unverified_functional_targets"],
    )?;
    let live_resolved = resolve_generated_sources(root, project, profile, build_dir)?;
    let commands = generated_commands(root, build_dir, profile, &live_resolved)?;
    if ev["compile_commands_sha256"] != json!(commands.database_sha256) {
        return Err(fail(format!(
            "generated compilation database changed in {profile}"
        )));
    }
    crate::exits::replay_functional_batches(
        &report["antt_functional_receipts"],
        &ev["targets"],
        [
            &ev["functional_verified_count"],
            &ev["functional_structural_ast_audit_count"],
            &ev["functional_semantic_vc_proved_count"],
        ],
        profile,
        &canonical_json_sha256(&(crate::CLANG_SHA256, &batch.flags, &commands))?,
        true,
    )?;

    if report["profile"] != profile || ev["flags"] != json!(batch.flags) {
        return Err(fail(format!(
            "generated source flags changed in {profile}, repeat extraction"
        )));
    }

    let recorded_list = ev["generated_sources"]
        .as_array()
        .ok_or_else(|| fail(format!("missing generated_sources evidence in {profile}")))?;
    if recorded_list.len() != live_resolved.len() {
        return Err(fail(format!(
            "generated_sources count mismatch in {profile}: recorded {}, live {}",
            recorded_list.len(),
            live_resolved.len()
        )));
    }
    for (rec, live) in recorded_list.iter().zip(live_resolved.iter()) {
        let expected = live.digest_record();
        if *rec != expected {
            return Err(fail(format!(
                "generated source `{}` (input `{}`) changed or is stale in {profile}: recorded dual_binding={} != live {}",
                live.generated_path,
                live.generator_input,
                rec["dual_binding_sha256"].as_str().unwrap_or("<missing>"),
                live.dual_binding_sha256
            )));
        }
    }

    // Join the outer target records to live source bindings and active sidecar
    // blocks. Swapping both the kernel batch and its target records must fail.
    let mut active = BTreeMap::new();
    for live in &live_resolved {
        let raw = read_regular_to_string(&strict_contained_path(root, &live.sidecar_path)?)?;
        let sc = parse_sidecar_str(&live.sidecar_path, &raw, Some(&live.generated_path))?;
        for t in sc.target_blocks {
            if t.status == AnnotationStatus::Ready
                && (t.effective_profiles.is_empty()
                    || t.effective_profiles.iter().any(|p| p == profile))
                && active.insert(t.bind.id.clone(), (live, t)).is_some()
            {
                return Err(fail("duplicate active generated target"));
            }
        }
    }
    for record in ev["targets"]
        .as_array()
        .expect("checked during batch replay")
    {
        let id = record["target_id"]
            .as_str()
            .ok_or_else(|| fail("missing generated target ID"))?;
        let (live, t) = active
            .remove(id)
            .ok_or_else(|| fail(format!("unexpected generated target {id}")))?;
        let outcome_matches = match record["outcome"].as_str() {
            Some("conditional") => record["theorem_strength"].is_string(),
            Some("violated" | "unproved" | "unsupported") => record["theorem_strength"].is_null(),
            None => record["decl_kind"].is_string() && record["theorem_strength"].is_null(),
            _ => false,
        };
        if !outcome_matches
            || (record["outcome"] == "violated") != ev["counterexamples"][id].is_object()
            || record["generated_path"] != live.generated_path
            || record["dual_binding_sha256"] != live.dual_binding_sha256
            || record["generated_output_sha256"] != live.generated_output_sha256
            || record["generator_input_sha256"] != live.generator_input_sha256
            || record["qualified_name"] != t.qualified_name
            || (!record["theorem_strength"].is_null()
                && (record["contract_sha256"] != t.block_sha256
                    || record["deps_sha256"]
                        != ev["source_probes"][&live.generated_path]["dependencies_sha256"]))
        {
            return Err(fail(format!("generated source binding mismatch for {id}")));
        }
    }
    if !active.is_empty() {
        return Err(fail("missing generated targets"));
    }

    // Also verify Clang transitive dependency closure digests for every generated probe.
    let dep_table: Vec<&str> = ev["dep_path_table"]
        .as_array()
        .ok_or_else(|| fail("missing generated dep_path_table"))?
        .iter()
        .map(|v| {
            v.as_str()
                .ok_or_else(|| fail("invalid generated dep_path_table entry"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let probes = ev["source_probes"]
        .as_object()
        .ok_or_else(|| fail("missing generated source_probes"))?;
    let mut sha_cache: BTreeMap<String, String> = BTreeMap::new();
    for (gen_path, meta) in probes {
        let indices = meta["dep_indices"]
            .as_array()
            .ok_or_else(|| fail(format!("missing generated dep_indices for {gen_path}")))?;
        let mut paths = Vec::with_capacity(indices.len());
        for idx_v in indices {
            let idx = idx_v
                .as_u64()
                .ok_or_else(|| fail("invalid generated dep index"))? as usize;
            let key = *dep_table
                .get(idx)
                .ok_or_else(|| fail("out-of-bounds generated dep index"))?;
            paths.push(key);
        }
        let expected_deps_sha = meta["dependencies_sha256"]
            .as_str()
            .filter(|s| is_valid_sha256_hex(s))
            .ok_or_else(|| {
                fail(format!(
                    "missing valid dependencies_sha256 for generated source {gen_path}"
                ))
            })?;
        crate::exits::verify_dep_paths_replay(
            root,
            &paths,
            expected_deps_sha,
            &mut sha_cache,
            &format!("generated source {gen_path} in {profile}"),
        )?;
    }

    Ok(())
}

/// Consolidated report returned by `run_generated_verification`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeneratedVerificationReport {
    pub schema_version: u32,
    pub kind: String,
    pub project_name: String,
    pub profiles: BTreeMap<String, Value>,
    pub total_generated_sources: usize,
    pub total_verified_targets: usize,
    pub total_fsm_verified: usize,
    pub total_functional_refutations: usize,
    pub total_cache_hits: u64,
    pub total_cache_misses: u64,
    pub progress_discharged_by_safety: bool,
    pub fingerprint: String,
}

/// Standalone driver verifying all `[[generated_sources]]` across one or all
/// declared profiles (with optional incremental `CacheStore` persistence and
/// immediate fail-closed replay check).
pub fn run_generated_verification(
    repo_root: &Path,
    runner: &AnTTRunner,
    cmake_build_dir: &Path,
    profile_filter: Option<&str>,
    cache_dir: Option<&Path>,
) -> Result<GeneratedVerificationReport, CppError> {
    reject_symlink_ancestors(repo_root, None)?;
    let cfg = load_config(&strict_contained_path(repo_root, "contracts.toml")?)?;
    let project = CppProjectConfig::load(repo_root)?;
    if project.generated_sources.is_empty() {
        return Err(fail(
            "contracts/cpp-project.toml declares no [[generated_sources]]",
        ));
    }
    let boundary_path = strict_contained_path(repo_root, &cfg.boundaries.registry)?;
    let (registry, reg_summary) =
        contracts_boundaries::load_registry(&boundary_path, repo_root, true)?;

    let declared_profiles = project.declared_profiles(&cfg);
    let profiles_to_run: Vec<String> = match profile_filter {
        Some(p) => {
            if !declared_profiles.iter().any(|dp| dp == p) {
                return Err(fail(format!("unknown profile `{p}`")));
            }
            vec![p.to_string()]
        }
        None => declared_profiles,
    };

    let store = cache_dir
        .map(CacheStore::open)
        .transpose()?;
    let root = repo_root
        .canonicalize()
        .map_err(|e| fail(format!("failed to canonicalize repo root: {e}")))?;

    let mut profiles = BTreeMap::new();
    let mut total_verified_targets = 0usize;
    let mut total_fsm_verified = 0usize;
    let mut total_functional_refutations = 0usize;
    let mut total_cache_hits = 0u64;
    let mut total_cache_misses = 0u64;

    for pid in &profiles_to_run {
        let report = verify_profile(
            &root,
            &project,
            &registry,
            runner,
            pid,
            Some(cmake_build_dir),
            store.as_ref(),
            None,
            Some(&reg_summary.registry_sha256),
            None,
        )?
        .ok_or_else(|| fail(format!("no generated report produced for {pid}")))?;

        // Immediate fail-closed replay check on live disk state.
        let batch = crate::probes::Batch::new(&root, &project, pid, Some(cmake_build_dir))?;
        replay(&root, &project, &batch, Some(cmake_build_dir), Some(&report))?;

        total_verified_targets += report["evidence"]["verified_target_count"]
            .as_u64()
            .unwrap_or(0) as usize;
        total_functional_refutations += report["evidence"]["functional_refuted_count"]
            .as_u64()
            .ok_or_else(|| fail("missing generated refutation count"))?
            as usize;
        total_fsm_verified += report["evidence"]["fsm_verified_count"]
            .as_u64()
            .unwrap_or(0) as usize;
        total_cache_hits += report["cache"]["hits"].as_u64().unwrap_or(0);
        total_cache_misses += report["cache"]["misses"].as_u64().unwrap_or(0);
        profiles.insert(pid.clone(), report);
    }

    let mut consolidated = GeneratedVerificationReport {
        schema_version: 1,
        kind: "cpp-generated-verification-report".to_string(),
        project_name: cfg.project.name,
        profiles,
        total_generated_sources: project.generated_sources.len(),
        total_verified_targets,
        total_fsm_verified,
        total_functional_refutations,
        total_cache_hits,
        total_cache_misses,
        progress_discharged_by_safety: false,
        fingerprint: String::new(),
    };
    consolidated.fingerprint = canonical_json_sha256(&consolidated)?;
    Ok(consolidated)
}
