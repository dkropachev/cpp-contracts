//! Source-level gate accounting and finite drain proof. This deliberately
//! produces no whole-suite or executable verdict.
mod finalizer;
mod lower;
pub(crate) mod observer;
mod owner;

use crate::coverage::SEASTAR_DECLARED_PROFILES;
use crate::error::SeastarError;
use crate::pilot::{
    verify_pilot_source_anchors, SeastarPilotKind, GATE_PILOT_SPEC, GATE_READY_ANCHORS,
};
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::llvm_ir::extract::{
    compiler_command, discover_compiler, probe_compiler_identity, CompilerIdentity,
};
use contracts_frontend_cpp::native_replay::parse_make_depfile;
use contracts_schema::{
    canonical_json_sha256, load_config, read_regular_to_string, sha256_file, strict_contained_path,
};
use contracts_sidecar::parse_sidecar_str;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

type Result<T> = std::result::Result<T, SeastarError>;
fn fail(msg: impl Into<String>) -> SeastarError {
    SeastarError::Suite(msg.into())
}

// Reviewed blocks include the contract, stub, identity and bindings for all
// six profiles. A change requires reviewing the corresponding theorem again.
const CONTRACTS: &[(&str, &str, &[&str])] = &[
    (
        "get_count",
        "15019ea8b1c3622b0513032aa531e5471e25dd2e2ce69cdb0206b295514f095a",
        &["read_count"],
    ),
    (
        "is_closed",
        "166e00dd2f14329ae7d02fa81c73d43c2b0f944a4e44ac16eeebcad2602e00d6",
        &["read_closed"],
    ),
    (
        "try_enter",
        "45e3a632874648b340ee253fd13be703109f919319967479a8da4ca77e0e4486",
        &["enter_open", "enter_closed"],
    ),
    (
        "leave",
        "7f14e6d925104213f629ade2465e83e1f863b720a8339c65819237e41c578655",
        &[
            "leave_open",
            "leave_last",
            "leave_waiting",
            "partial_release",
            "final_release",
        ],
    ),
    (
        "close",
        "c5a2a543cd814c7637490534664962e07a181639b0bc35d6932a24bf47c43fda",
        &["close_empty", "close_busy", "close_once", "drain_all"],
    ),
];

const GATE_PROBE: &str = "#include <seastar/core/gate.hh>\n\
    static_assert(!__is_constructible(seastar::gate, const seastar::gate&));\n\
    static_assert(__is_constructible(seastar::gate, seastar::gate&&));\n";

const COPY: contracts_exec::declaration::DeletedMember<'static> =
    contracts_exec::declaration::DeletedMember {
        kind: "CXXConstructorDecl",
        name: "gate",
        signature: "void (const gate &)",
        line: 90,
        column: 5,
        offset: 2849,
    };

fn contracts(root: &Path, profile: &str) -> Result<(Vec<Value>, Value)> {
    let spec = &GATE_PILOT_SPEC;
    let text = read_regular_to_string(&strict_contained_path(root, spec.sidecar_relpath)?)?;
    let parsed = parse_sidecar_str(spec.sidecar_relpath, &text, Some(spec.header_relpath))?;
    let mut targets = Vec::new();
    for anchor in GATE_READY_ANCHORS {
        let (_, digest, theorems) = CONTRACTS
            .iter()
            .find(|c| c.0 == anchor.name)
            .ok_or_else(|| fail("missing gate contract"))?;
        let block = parsed
            .target_blocks
            .iter()
            .find(|t| {
                t.bind.id == anchor.canonical_id
                    && t.effective_profiles.iter().any(|p| p == profile)
            })
            .ok_or_else(|| fail(format!("missing {} in {profile}", anchor.name)))?;
        if block.block_sha256 != *digest {
            return Err(fail(format!(
                "unreviewed contract for {} in {profile}",
                anchor.name
            )));
        }
        targets.push(
            json!({"target_id":anchor.canonical_id,"name":anchor.qualified_name,
            "contract_sha256":digest,"theorems":theorems}),
        );
    }
    let copy = parsed
        .target_blocks
        .iter()
        .find(|t| {
            t.bind.id == "clang:ff45228c28c8b0df0ac7d2143e2dbe84ac6eb2b679cc970369a5695d3121ae11"
                && t.bind.owner.file == spec.header_relpath
                && t.bind.owner.line == COPY.line
                && t.bind.owner.column == Some(COPY.column)
                && t.bind.owner.offset == Some(COPY.offset)
                && t.bind.canonical_signature == "void (const seastar::gate &)"
                && t.status == contracts_schema::AnnotationStatus::Ready
                && t.effective_profiles.iter().any(|p| p == profile)
        })
        .ok_or_else(|| fail("missing deleted gate copy constructor binding"))?;
    let restriction = json!({
        "target_id":copy.bind.id, "name":copy.qualified_name,
        "contract_sha256":copy.block_sha256, "owner":copy.bind.owner,
        "probe":GATE_PROBE, "explicitly_deleted":true,
        "copy_constructible":false, "move_constructible":true,
        "scope":"declaration-only", "executable_outcome":"unproved"
    });
    Ok((targets, restriction))
}

// Replay the language, target, macros and mode flags from the six Seastar
// CMake checkheaders commands. This is an isolated include-only translation.
pub(crate) fn flags(profile: &str) -> Result<Vec<String>> {
    if !SEASTAR_DECLARED_PROFILES.contains(&profile) {
        return Err(fail("unknown Seastar profile"));
    }
    let (std, mode) = profile
        .split_once('-')
        .ok_or_else(|| fail("invalid profile"))?;
    let extra = match mode {
        "dev" => include_str!("dev.flags"),
        "debug" => include_str!("debug.flags"),
        "release" => include_str!("release.flags"),
        _ => return Err(fail("unknown Seastar mode")),
    };
    let mut args: Vec<_> = include_str!("common.flags")
        .lines()
        .chain(extra.lines())
        .map(String::from)
        .collect();
    args.push(format!("-std=gnu++{}", &std[3..]));
    Ok(args)
}

fn capture(
    root: &Path,
    compiler: &CompilerIdentity,
    args: &[String],
) -> Result<(BTreeMap<String, String>, String)> {
    let header = strict_contained_path(root, GATE_PILOT_SPEC.header_relpath)?;
    let tmp = tempfile::tempdir().map_err(|e| fail(e.to_string()))?;
    let probe = tmp.path().join("gate.cc");
    let depfile = tmp.path().join("gate.d");
    std::fs::write(&probe, GATE_PROBE).map_err(|e| fail(e.to_string()))?;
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
    let programs = lower::lower(&output.stdout, &header)?;
    let mut dependencies = BTreeMap::new();
    for file in parse_make_depfile(&read_regular_to_string(&depfile)?, "gate:")? {
        let path = Path::new(&file);
        if path == probe {
            continue;
        }
        let resolved = path
            .canonicalize()
            .map_err(|e| fail(format!("{file}: {e}")))?;
        let key = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        dependencies.insert(key, sha256_file(&resolved)?);
    }
    if !dependencies.contains_key(GATE_PILOT_SPEC.header_relpath) {
        return Err(fail("gate header missing from dependency closure"));
    }
    Ok((programs, canonical_json_sha256(&dependencies)?))
}

fn project(programs: &BTreeMap<String, String>, binding: &str) -> Result<AnTTProjectInput> {
    let lifetime = contracts_antt::find_library("lifetime/Lifetime")
        .ok_or_else(|| fail("missing lifetime algebra"))?;
    let methods = crate::library::find_seastar_model("GateMethods")
        .ok_or_else(|| fail("missing gate theorems"))?;
    // The second part covers other callers, constructors and destructors.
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
    for (method, _, theorems) in CONTRACTS {
        let term = programs
            .get(*method)
            .ok_or_else(|| fail(format!("missing program {method}")))?;
        src.push_str(&format!(
            "abbrev cpp_{method} : Code\ncpp_{method} = {term}\n"
        ));
        for theorem in *theorems {
            project.show_theorem(format!("gate_methods.{theorem}"));
        }
    }
    src.push_str(proofs);
    owner::emit(programs, &mut project, &mut src)?;
    finalizer::emit(programs, &mut project, &mut src)?;
    project.add_file("src/Lib.antt", src);
    Ok(project)
}

// The five lowered methods do not cover holder duplication. Only the suffix
// after the last copy admits the simple finite multiset argument.
fn drain_model() -> Result<Value> {
    let spec = serde_json::from_str(include_str!("progress.json"))?;
    let report = contracts_verify::protocol::check_protocol(&spec)?;
    if !report.passed {
        return Err(fail("conditional gate drain model failed"));
    }
    Ok(json!({"model":spec,"report":report}))
}

pub fn verify_gate_methods(root: &Path, profile: &str) -> Result<Value> {
    verify_source(root, profile, None)
}

fn verify_source(root: &Path, profile: &str, observer: Option<&Value>) -> Result<Value> {
    contracts_schema::reject_symlink_ancestors(root, None)?;
    let root = root.canonicalize().map_err(|e| fail(e.to_string()))?;
    let root = root.as_path();
    let args = flags(profile)?;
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
    let anchors = verify_pilot_source_anchors(root, SeastarPilotKind::Gate)?;
    let (targets, copy) = contracts(root, profile)?;
    if anchors.sidecar_sha256 != "6b2b320f1832c5726ce100fb20fa578e702f821615d37a58e37e4fcae93bb1f6"
    {
        return Err(fail("unreviewed gate ownership contracts"));
    }
    let spec = &GATE_PILOT_SPEC;
    let text = read_regular_to_string(&strict_contained_path(root, spec.sidecar_relpath)?)?;
    let sidecar = parse_sidecar_str(spec.sidecar_relpath, &text, Some(spec.header_relpath))?;
    let ownership = owner::targets(&sidecar, profile)?;
    crate::library::verify_embedded_seastar_manifest()?;
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if compiler.binary_sha256 != crate::CLANG_SHA256
        || !compiler.version_line.starts_with("clang version 22.1.8 ")
    {
        return Err(fail("gate extraction requires pinned Clang 22.1.8"));
    }
    let (mut programs, dependency_sha256) = capture(root, &compiler, &args)?;
    let finalizer = finalizer::verify(root, profile, &compiler, &args, &sidecar, &mut programs)?;
    // The sidecar identities and theorem interpretation are reviewed for this
    // header only. Reject drift even outside the five lowered method bodies.
    if anchors.header_sha256 != "7c8da1ba6985f2bcb97d38d6d1002d54df5285da9c8a70007a16ef6bda24c741" {
        return Err(fail(
            "gate header changed since the reviewed sidecar bindings",
        ));
    }
    let mut evidence = json!({
        "profile":profile, "config_sha256":sha256_file(&config_path)?,
        "verifier_pin_sha256":sha256_file(&strict_contained_path(root,&cfg.toolchain.lock_file)?)?,
        "anchors":anchors,"compiler":compiler,"flags":args,"dependencies_sha256":dependency_sha256,
        "targets":targets,"programs":programs,"conditional_drain":drain_model()?,
        "deleted_copy":copy,"ownership":ownership,"finalizer":finalizer,
        "ownership_premises":[
            "Each nonempty holder owns one registration. Copy has spare capacity even while closing.",
            "Intrusive debug hooks preserve the represented pointer and count.",
            "Exchange clears its source. Enter rejects closed admission and reports the gate exception.",
            "Optional construction and moves transfer the represented registration without loss."
        ],
        "assumptions":[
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
    let mut input = project(&programs, &binding)?;
    if observer.is_some() {
        input.files.get_mut("src/Lib.antt").ok_or_else(|| fail("missing gate proof"))?
            .push_str(include_str!("observer.antt"));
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
        || receipt.dual_kernel.shown_theorems != input.shown_theorems
    {
        return Err(fail(format!(
            "gate proof failed: {:?} {:?}",
            receipt.elaboration, receipt.dual_kernel
        )));
    }
    if verify_pilot_source_anchors(root, SeastarPilotKind::Gate)? != anchors
        || evidence["finalizer"]["header_sha256"] != sha256_file(&strict_contained_path(root, finalizer::HEADER)?)?
        || evidence["finalizer"]["sidecar_sha256"] != sha256_file(&strict_contained_path(root, finalizer::SIDECAR)?)?
        || evidence["config_sha256"] != sha256_file(&config_path)?
        || evidence["verifier_pin_sha256"]
            != sha256_file(&strict_contained_path(root, &cfg.toolchain.lock_file)?)?
    {
        return Err(fail("gate inputs changed during proof"));
    }
    Ok(json!({
        "schema_version":1, "kind":"seastar-gate-methods","status":"conditional",
        "evidence":evidence,"evidence_sha256":binding,"antt_receipt":receipt,
        "progress":{"outcome":"unproved","discharged_by_safety":false,
            "premises":["Only finitely many new registrations, including holder copies, occur after close",
                        "All outstanding registrations must eventually leave"]},
        "executable_outcome":"unproved","whole_project_complete":false
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drain_requires_both_release_and_finite_duplication() {
        use contracts_verify::protocol::check_protocol;
        let evidence = drain_model().unwrap();
        assert_eq!(evidence["report"]["scope"], "model-only");
        for (pointer, change) in [
            ("/claims/0/services", json!([])),
            ("/claims/1/jobs/0/outcomes/0/children", json!({"holder":1})),
        ] {
            let mut spec = evidence["model"].clone();
            *spec.pointer_mut(pointer).unwrap() = change;
            let report = check_protocol(&serde_json::from_value(spec).unwrap()).unwrap();
            assert!(!report.passed);
        }
    }

    #[test]
    fn profiles_have_distinct_header_configurations() {
        let settings: std::collections::BTreeSet<_> = SEASTAR_DECLARED_PROFILES
            .iter()
            .map(|id| flags(id).unwrap())
            .collect();
        assert_eq!(settings.len(), 6);
        assert!(flags("c++26-fast").is_err());
        assert!(project(&BTreeMap::new(), "empty").is_err());
    }

    // The proof container supplies the same read-only input to all six runs.
    #[test]
    fn gate_source_matrix_and_negative_controls() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root =
            std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").expect("Seastar source"));
        let mut bindings = std::collections::BTreeSet::new();
        let mut reports = Vec::new();
        for profile in SEASTAR_DECLARED_PROFILES {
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
            if let Some(out) = std::env::var_os("SEASTAR_PROOF_OUTPUT") {
                contracts_schema::atomic_write_json(
                    &Path::new(&out).join(format!("{profile}.json")),
                    &report,
                )
                .unwrap();
            }
            reports.push(report);
        }

        let saved = tempfile::tempdir().unwrap();
        let path = saved.path().join("reference.json");
        let replay = crate::cli::Args {
            command: crate::cli::Command::GateMethods {
                profile: SEASTAR_DECLARED_PROFILES[0].into(),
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

        // A syntactically valid program with one registration too many must
        // fail in the proof checker, independently of the source guards.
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
            let project = project(&mutant, "mutant").unwrap();
            let error = AnTTRunner::discover()
                .unwrap()
                .verify_project(&project)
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
            .verify_project(&project(&programs, "mutant").unwrap())
            .unwrap_err();
        assert!(
            matches!(
                error,
                contracts_antt::AnTTError::ElaborationFailed {
                    exit_code: Some(_),
                    ..
                }
            ),
            "{error:?}"
        );

        let temp = tempfile::tempdir().unwrap();
        let dest = temp.path();
        assert!(std::process::Command::new("cp")
            .arg("-R")
            .arg(root.join("include"))
            .arg(dest)
            .status()
            .unwrap()
            .success());
        let header = dest.join(GATE_PILOT_SPEC.header_relpath);
        let body = std::fs::read_to_string(&header).unwrap();
        let compiler = probe_compiler_identity(&discover_compiler("clang++").unwrap()).unwrap();
        let args = flags("c++23-dev").unwrap();
        for (from, to) in [
            ("++_count;", "--_count;"),
            ("return opened;", "return !opened;"),
            ("!_count && _stopped", "_count && _stopped"),
        ] {
            let changed = body.replacen(from, to, 1);
            assert_ne!(body, changed);
            std::fs::write(&header, changed).unwrap();
            let err = capture(dest, &compiler, &args).unwrap_err();
            assert!(
                err.to_string().contains("unsupported gate statement"),
                "{err}"
            );
        }
        for (from, to) in [
            ("_g->_count++;", "_g->_count--;"),
            ("g->leave();", "(void)g;"),
        ] {
            let changed = body.replacen(from, to, 1);
            assert_ne!(changed, body);
            std::fs::write(&header, changed).unwrap();
            let err = capture(dest, &compiler, &args).unwrap_err();
            assert!(
                err.to_string().contains("unexpected gate operation"),
                "{err}"
            );
        }
        let copyable = body.replace("gate(const gate&) = delete;", "gate(const gate&);");
        assert_ne!(copyable, body);
        std::fs::write(&header, copyable).unwrap();
        let err = capture(dest, &compiler, &args).unwrap_err();
        assert!(err.to_string().contains("static assertion failed"), "{err}");
        let sidecar = dest.join(GATE_PILOT_SPEC.sidecar_relpath);
        let text = std::fs::read_to_string(&sidecar).unwrap();
        let weak = text.replace("self.get_count() < 18446744073709551615", "true");
        assert_ne!(text, weak);
        std::fs::write(sidecar, weak).unwrap();
        assert!(contracts(dest, "c++23-dev")
            .unwrap_err()
            .to_string()
            .contains("unreviewed contract"));
    }
}
