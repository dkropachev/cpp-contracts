//! Source-level reviewed gate accounting and finite drain proof driven by
//! `[reviewed_checks.gate_methods]` in `<repo>/contracts/cpp-project.toml`.
//! This deliberately produces no whole-suite or executable verdict.
mod finalizer;
mod lower;
pub(crate) mod observer;
mod owner;

use crate::error::CppError;
use crate::pilot::verify_pilot_source_anchors;
use crate::project::{CppProjectConfig, GateMethodsCheckConfig, PilotSpec};
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::probe::dependencies;
use contracts_schema::{
    canonical_json_sha256, load_config, read_regular_to_string, sha256_bytes, sha256_file,
    strict_contained_path,
};
use contracts_sidecar::parse_sidecar_str;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

type Result<T> = std::result::Result<T, CppError>;
fn fail(msg: impl Into<String>) -> CppError {
    CppError::Suite(msg.into())
}

fn contracts(
    root: &Path,
    cfg: &GateMethodsCheckConfig,
    pilot: &PilotSpec,
    profile: &str,
) -> Result<(Vec<Value>, Value)> {
    let text = read_regular_to_string(&strict_contained_path(root, &cfg.sidecar_relpath)?)?;
    let parsed = parse_sidecar_str(&cfg.sidecar_relpath, &text, Some(&cfg.header_relpath))?;
    let mut targets = Vec::new();
    for anchor in &pilot.required_anchors {
        let entry = cfg
            .contracts
            .iter()
            .find(|c| c.name == anchor.name)
            .ok_or_else(|| fail("missing gate contract"))?;
        let block = parsed
            .target_blocks
            .iter()
            .find(|t| {
                t.bind.id == anchor.canonical_id
                    && t.effective_profiles.iter().any(|p| p == profile)
            })
            .ok_or_else(|| fail(format!("missing {} in {profile}", anchor.name)))?;
        if block.block_sha256 != entry.block_sha256 {
            return Err(fail(format!(
                "unreviewed contract for {} in {profile}",
                anchor.name
            )));
        }
        targets.push(json!({
            "target_id": anchor.canonical_id,
            "name": anchor.qualified_name,
            "contract_sha256": entry.block_sha256,
            "theorems": entry.theorems
        }));
    }
    let dc = &cfg.deleted_copy;
    let copy = parsed
        .target_blocks
        .iter()
        .find(|t| {
            t.bind.id == dc.target_id
                && t.bind.owner.file == cfg.header_relpath
                && t.bind.owner.line == dc.line
                && t.bind.owner.column == Some(dc.column)
                && t.bind.owner.offset == Some(dc.offset)
                && t.bind.canonical_signature == dc.canonical_signature
                && t.status == contracts_schema::AnnotationStatus::Ready
                && t.block_sha256 == dc.block_sha256
                && t.effective_profiles.iter().any(|p| p == profile)
        })
        .ok_or_else(|| fail("missing deleted gate copy constructor binding"))?;
    let restriction = json!({
        "target_id": copy.bind.id,
        "name": copy.qualified_name,
        "contract_sha256": copy.block_sha256,
        "owner": copy.bind.owner,
        "probe": cfg.probe,
        "explicitly_deleted": true,
        "contract_excludes_call": contracts_frontend_cpp::deleted::contract_excludes_call(copy),
        "copy_constructible": false,
        "move_constructible": true,
        "scope": "declaration-only",
        "executable_outcome": "unproved"
    });
    Ok((targets, restriction))
}

fn capture(
    root: &Path,
    cfg: &GateMethodsCheckConfig,
    compiler: &CompilerIdentity,
    args: &[String],
) -> Result<(Vec<u8>, String)> {
    let tmp = tempfile::tempdir().map_err(|e| fail(e.to_string()))?;
    let probe = tmp.path().join("gate.cc");
    let depfile = tmp.path().join("gate.d");
    std::fs::write(&probe, &cfg.probe).map_err(|e| fail(e.to_string()))?;
    let output = compiler_command(compiler)
        .args(args)
        .arg("-I")
        .arg(root.join("include"))
        .args([
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=gate",
            "-fsyntax-only",
            "-MD",
            "-MT",
            "gate",
            "-MF",
        ])
        .arg(&depfile)
        .arg(&probe)
        .output()
        .map_err(|e| fail(e.to_string()))?;
    if !output.status.success() {
        return Err(fail(format!(
            "Clang gate extraction failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    let dependencies = dependencies(root, &probe, &depfile, "gate:")?;
    if !dependencies.contains_key(&cfg.header_relpath) {
        return Err(fail("gate header missing from dependency closure"));
    }
    Ok((output.stdout, canonical_json_sha256(&dependencies)?))
}

fn project(
    root: &Path,
    cfg: &GateMethodsCheckConfig,
    programs: &BTreeMap<String, String>,
    effects: &owner::Effects,
    binding: &str,
) -> Result<AnTTProjectInput> {
    let lifetime = contracts_antt::find_library("lifetime/Lifetime")
        .ok_or_else(|| fail("missing lifetime algebra"))?;
    let methods = crate::library::load_project_model(root, &cfg.methods_antt_id)?;
    let (proofs, _) = methods
        .content
        .split_once("abbrev entry_store :")
        .ok_or_else(|| fail("gate theorem section missing"))?;
    let mut src = format!(
        "-- Source evidence {binding}
from Prim.Native.Nat use zero, suc, ◌<◌
from std.Path use ◌≡◌, refl, ap, ◌∙◌, subst, sym
from native.Nat use mod-eq_of_lt, add-mod_right
{}
",
        lifetime.content
    );
    let mut project = AnTTProjectInput::new("gate_methods");
    for entry in &cfg.contracts {
        let term = programs
            .get(&entry.name)
            .ok_or_else(|| fail(format!("missing program {}", entry.name)))?;
        src.push_str(&format!(
            "abbrev cpp_{} : Code\ncpp_{} = {term}\n",
            entry.name, entry.name
        ));
        for theorem in &entry.theorems {
            project.show_theorem(format!("gate_methods.{theorem}"));
        }
    }
    src.push_str(proofs);
    owner::emit(effects, programs, &mut project, &mut src)?;
    finalizer::emit(programs, &mut project, &mut src)?;
    project.add_file("src/Lib.antt", src);
    Ok(project)
}

fn drain_model(root: &Path, cfg: &GateMethodsCheckConfig) -> Result<Value> {
    let raw = read_regular_to_string(&strict_contained_path(root, &cfg.progress_model)?)?;
    let spec = serde_json::from_str(&raw)?;
    let report = contracts_verify::protocol::check_protocol(&spec)?;
    if !report.passed {
        return Err(fail("conditional gate drain model failed"));
    }
    Ok(json!({"model": spec, "report": report}))
}

pub fn verify_gate_methods(root: &Path, profile: &str) -> Result<Value> {
    verify_source(root, profile, None)
}

pub(crate) fn verify_optional_gate_methods(
    root: &Path,
    project_cfg: &CppProjectConfig,
    profile: &str,
) -> Result<Option<Value>> {
    if project_cfg.reviewed_checks.gate_methods.is_none() {
        return Ok(None);
    }
    verify_source(root, profile, None).map(Some)
}

fn verify_source(root: &Path, profile: &str, observer: Option<&Value>) -> Result<Value> {
    contracts_schema::reject_symlink_ancestors(root, None)?;
    let root = root.canonicalize().map_err(|e| fail(e.to_string()))?;
    let root = root.as_path();
    let project_cfg = CppProjectConfig::load(root)?;
    let gate_cfg = project_cfg
        .reviewed_checks
        .gate_methods
        .as_ref()
        .ok_or_else(|| {
            fail("contracts/cpp-project.toml does not configure [reviewed_checks.gate_methods]")
        })?;
    let pilot = project_cfg.pilot_spec(&gate_cfg.pilot)?;
    let args = project_cfg.profile_flags(root, profile)?;
    let config_path = strict_contained_path(root, "contracts.toml")?;
    let cfg = load_config(&config_path)?;
    let p = cfg
        .profiles
        .get(profile)
        .ok_or_else(|| fail("profile not declared"))?;
    if format!(
        "{}-{}",
        p.std.as_deref().unwrap_or_default(),
        p.mode.as_deref().unwrap_or_default()
    ) != profile
        || p.target_triple.as_deref() != Some("x86_64-unknown-linux-gnu")
    {
        return Err(fail("gate profile configuration drift"));
    }
    let anchors = verify_pilot_source_anchors(root, &gate_cfg.pilot)?;
    let (targets, copy) = contracts(root, gate_cfg, pilot, profile)?;
    let text = read_regular_to_string(&strict_contained_path(root, &gate_cfg.sidecar_relpath)?)?;
    let sidecar =
        parse_sidecar_str(&gate_cfg.sidecar_relpath, &text, Some(&gate_cfg.header_relpath))?;
    crate::library::verify_project_manifest(root)?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256
        || !compiler.version_line.starts_with("clang version 22.1.8 ")
    {
        return Err(fail("gate extraction requires pinned Clang 22.1.8"));
    }
    let probe_inputs = crate::probes::inputs(root, &compiler, &args, &gate_cfg.probe)?;
    let header = strict_contained_path(root, &gate_cfg.header_relpath)?;
    let owner_policy =
        read_regular_to_string(&strict_contained_path(root, &gate_cfg.owner_shapes)?)?;
    let owner_policy_sha256 = sha256_bytes(owner_policy.as_bytes());
    let (ast, dependency_sha256) = capture(root, gate_cfg, &compiler, &args)?;
    let (mut programs, effects) = lower::lower(&owner_policy, gate_cfg, pilot, &ast, &header)?;
    drop(ast);
    let ownership = owner::targets(&sidecar, profile, &effects)?;
    if probe_inputs.dependencies_sha256 != dependency_sha256 {
        return Err(fail("gate probe dependencies changed during extraction"));
    }
    let finalizer =
        finalizer::verify(root, gate_cfg, profile, &compiler, &args, &sidecar, &mut programs)?;
    if anchors.header_sha256 != gate_cfg.header_sha256 {
        return Err(fail(
            "gate header changed since the reviewed sidecar bindings",
        ));
    }
    let mut evidence = json!({
        "profile": profile,
        "config_sha256": sha256_file(&config_path)?,
        "verifier_pin_sha256": sha256_file(&strict_contained_path(root, &cfg.toolchain.lock_file)?)?,
        "anchors": anchors,
        "compiler": compiler,
        "flags": args,
        "probe_inputs": probe_inputs,
        "targets": targets,
        "programs": programs,
        "conditional_drain": drain_model(root, gate_cfg)?,
        "deleted_copy": copy,
        "owner_policy_sha256": owner_policy_sha256,
        "ownership": ownership,
        "ownership_effects": effects,
        "finalizer": finalizer,
        "ownership_premises": [
            "Each nonempty holder owns one registration. Copy has spare capacity even while closing.",
            "Intrusive debug hooks preserve the represented pointer and count.",
            "Exchange clears its source. Enter rejects closed admission and reports the gate exception.",
            "Optional construction and moves transfer the represented registration without loss."
        ],
        "assumptions": [
            "Clang and the restricted gate AST translation preserve the selected source operations",
            "live, exclusively borrowed gate on its owner shard, with a 64-bit count and a valid optional tag",
            "open entry has spare capacity, leave has a matching registration and close starts open",
            "optional assignment installs a fresh promise and temporary cleanup preserves it",
            "set_value fulfills the pending promise once without reentrant mutation",
            "get_future transfers one linked handle preserving readiness"
        ]
    });
    if let Some(observation) = observer {
        evidence["observer"] = observation.clone();
    }
    let binding = canonical_json_sha256(&evidence)?;
    let mut input = project(root, gate_cfg, &programs, &effects, &binding)?;
    if observer.is_some() {
        let obs_cfg = project_cfg.matrix.gate_observer.as_ref().ok_or_else(|| {
            fail("contracts/cpp-project.toml does not configure [matrix.gate_observer]")
        })?;
        let obs_antt =
            read_regular_to_string(&strict_contained_path(root, &obs_cfg.observer_antt)?)?;
        contracts_antt::require_constructive_source(&obs_cfg.observer_antt, &obs_antt)?;
        input
            .files
            .get_mut("src/Lib.antt")
            .ok_or_else(|| fail("missing gate proof"))?
            .push_str(&obs_antt);
        input.show_theorem("gate_methods.observe_open");
        input.show_theorem("gate_methods.observe_closed");
    }
    let receipt = AnTTRunner::discover()?.verify_project(&input)?;
    receipt.verify_integrity()?;
    if receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
    {
        return Err(fail("gate methods require the accepted AnTT binaries"));
    }
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.dual_kernel.axioms_none_count != input.shown_theorems.len()
        || receipt.dual_kernel.shown_theorems != input.shown_theorems
    {
        return Err(fail(format!(
            "gate proof failed: {:?} {:?}",
            receipt.elaboration, receipt.dual_kernel
        )));
    }
    if verify_pilot_source_anchors(root, &gate_cfg.pilot)? != anchors
        || evidence["finalizer"]["header_sha256"]
            != sha256_file(&strict_contained_path(root, &gate_cfg.finalizer_header)?)?
        || evidence["finalizer"]["sidecar_sha256"]
            != sha256_file(&strict_contained_path(root, &gate_cfg.finalizer_sidecar)?)?
        || owner_policy_sha256
            != sha256_file(&strict_contained_path(root, &gate_cfg.owner_shapes)?)?
        || evidence["config_sha256"] != sha256_file(&config_path)?
        || evidence["verifier_pin_sha256"]
            != sha256_file(&strict_contained_path(root, &cfg.toolchain.lock_file)?)?
    {
        return Err(fail("gate inputs changed during proof"));
    }
    Ok(json!({
        "schema_version": 1,
        "kind": "cpp-gate-methods",
        "status": "conditional",
        "evidence": evidence,
        "evidence_sha256": binding,
        "antt_receipt": receipt,
        "progress": {
            "outcome": "unproved",
            "discharged_by_safety": false,
            "premises": [
                "Only finitely many new registrations, including holder copies, occur after close",
                "All outstanding registrations must eventually leave"
            ]
        },
        "executable_outcome": "unproved",
        "whole_project_complete": false
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drain_requires_both_release_and_finite_duplication() {
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os);
        let project_cfg = CppProjectConfig::load(&root).unwrap();
        let gate_cfg = project_cfg.reviewed_checks.gate_methods.as_ref().unwrap();
        use contracts_verify::protocol::check_protocol;
        let evidence = drain_model(&root, gate_cfg).unwrap();
        assert_eq!(evidence["report"]["scope"], "model-only");
        for (pointer, change) in [
            ("/claims/0/services", json!([])),
            ("/claims/1/jobs/0/outcomes/0/children", json!({"holder": 1})),
        ] {
            let mut spec = evidence["model"].clone();
            *spec.pointer_mut(pointer).unwrap() = change;
            let report = check_protocol(&serde_json::from_value(spec).unwrap()).unwrap();
            assert!(!report.passed);
        }
    }

    #[test]
    fn profiles_have_distinct_header_configurations() {
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os);
        let project_cfg = CppProjectConfig::load(&root).unwrap();
        let cfg = load_config(&root.join("contracts.toml")).unwrap();
        let profiles = project_cfg.declared_profiles(&cfg);
        let settings: std::collections::BTreeSet<_> = profiles
            .iter()
            .map(|id| project_cfg.profile_flags(&root, id).unwrap())
            .collect();
        assert_eq!(settings.len(), profiles.len());
        assert!(project_cfg.profile_flags(&root, "c++26-fast").is_err());
    }

    #[test]
    fn ownership_requires_the_live_helpers_and_their_rules() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os).canonicalize().unwrap();
        let project = CppProjectConfig::load(&root).unwrap();
        let gate = project.reviewed_checks.gate_methods.as_ref().unwrap();
        let pilot = project.pilot_spec(&gate.pilot).unwrap();
        let config = load_config(&root.join("contracts.toml")).unwrap();
        let profile = &project.declared_profiles(&config)[0];
        let args = project.profile_flags(&root, profile).unwrap();
        let compiler = probe_compiler_identity(&discover_compiler("clang++").unwrap()).unwrap();
        let (ast, _) = capture(&root, gate, &compiler, &args).unwrap();
        let header = strict_contained_path(&root, &gate.header_relpath).unwrap();
        let raw =
            read_regular_to_string(&strict_contained_path(&root, &gate.owner_shapes).unwrap())
                .unwrap();
        let policy: Value = serde_json::from_str(&raw).unwrap();
        let lower = |text: &str| lower::lower(text, gate, pilot, &ast, &header);
        lower(&raw).unwrap();
        let detach = policy["requirements"]
            .as_array()
            .unwrap()
            .iter()
            .position(|req| req["rule"] == "detach")
            .unwrap();
        for change in [None, Some(Value::Null), Some(json!("release"))] {
            let mut mutant = policy.clone();
            if let Some(rule) = change {
                mutant["requirements"][detach]["rule"] = rule;
            } else {
                mutant["requirements"]
                    .as_array_mut()
                    .unwrap()
                    .remove(detach);
            }
            let error = lower(&mutant.to_string()).unwrap_err();
            assert!(error.to_string().contains("ownership rule"), "{error}");
        }
    }

    #[test]
    fn gate_source_matrix_and_negative_controls() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os);
        let project_cfg = CppProjectConfig::load(&root).unwrap();
        let gate_cfg = project_cfg.reviewed_checks.gate_methods.as_ref().unwrap();
        let cfg = load_config(&root.join("contracts.toml")).unwrap();
        let profiles = project_cfg.declared_profiles(&cfg);
        let mut bindings = std::collections::BTreeSet::new();
        let mut reports = Vec::new();
        for profile in &profiles {
            let report = verify_gate_methods(&root, profile).unwrap();
            assert_eq!(report["status"], "conditional");
            assert_eq!(report["whole_project_complete"], false);
            assert_eq!(report["executable_outcome"], "unproved");
            assert_eq!(report["progress"]["discharged_by_safety"], false);
            assert_eq!(report["evidence"]["targets"].as_array().unwrap().len(), 5);
            assert_eq!(
                report["evidence"]["deleted_copy"]["copy_constructible"],
                false
            );
            assert_eq!(
                report["evidence"]["deleted_copy"]["move_constructible"],
                true
            );
            assert_eq!(
                report["evidence"]["owner_policy_sha256"],
                sha256_file(&strict_contained_path(&root, &gate_cfg.owner_shapes).unwrap())
                    .unwrap()
            );
            let checked = &report["antt_receipt"]["dual_kernel"];
            assert_eq!(
                report["evidence"]["ownership"].as_array().unwrap().len(),
                14
            );
            assert_eq!(
                report["evidence"]["finalizer"]["targets"]
                    .as_array()
                    .unwrap()
                    .len(),
                7
            );
            assert_eq!(report["evidence"]["finalizer"]["report"]["passed"], true);
            assert_eq!(checked["axioms_none_count"], 31);
            assert_eq!(checked["terminal_passed"], true);
            assert!(bindings.insert(report["evidence_sha256"].as_str().unwrap().to_owned()));
            reports.push(report);
        }

        let saved = tempfile::tempdir().unwrap();
        let path = saved.path().join("reference.json");
        let replay = crate::cli::Args {
            command: crate::cli::Command::GateMethods {
                profile: profiles[0].clone(),
                json: true,
                replay: Some(path.clone()),
            },
        };
        contracts_schema::atomic_write_json(&path, &reports[0]).unwrap();
        assert!(crate::cli::execute(&root, &replay, &mut Vec::new()).unwrap());
        let mut stale = reports[0].clone();
        stale["evidence"]["assumptions"] = json!([]);
        contracts_schema::atomic_write_json(&path, &stale).unwrap();
        let err = crate::cli::execute(&root, &replay, &mut Vec::new()).unwrap_err();
        assert!(err.contains("differs from fresh replay"), "{err}");

        let effects =
            serde_json::from_value(reports[0]["evidence"]["ownership_effects"].clone()).unwrap();
        let mut programs: BTreeMap<String, String> =
            serde_json::from_value(reports[0]["evidence"]["programs"].clone()).unwrap();
        for (method, wrong) in [
            ("owner_233", "write (literal 8) (cell (literal 9))"),
            ("owner_248", "write (literal 8) (literal 0)"),
            ("owner_274", "skip"),
            ("async_finally", "finish 1 (cell (literal 4)) (literal 0)"),
        ] {
            let mut mutant = programs.clone();
            assert!(mutant.insert(method.into(), wrong.into()).is_some());
            let proj = project(&root, gate_cfg, &mutant, &effects, "mutant").unwrap();
            let error = AnTTRunner::discover()
                .unwrap()
                .verify_project(&proj)
                .unwrap_err();
            assert!(
                matches!(
                    error,
                    contracts_antt::AnTTError::ElaborationFailed {
                        exit_code: Some(_),
                        ..
                    }
                ),
                "{method}: {error:?}"
            );
        }
        let original = &programs["try_enter"];
        let mutant = original.replace("(literal 1)", "(literal 2)");
        assert_ne!(&mutant, original);
        programs.insert("try_enter".into(), mutant);
        let error = AnTTRunner::discover()
            .unwrap()
            .verify_project(&project(&root, gate_cfg, &programs, &effects, "mutant").unwrap())
            .unwrap_err();
        assert!(matches!(
            error,
            contracts_antt::AnTTError::ElaborationFailed {
                exit_code: Some(_),
                ..
            }
        ));
    }
}
