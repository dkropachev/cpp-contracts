use contracts_boundaries::{build_compliant_template, load_registry};
use contracts_cli::container::{
    build_container_argv, plan_container_execution, ContainerMode, ContainerPlan, ContainerRuntime,
    HostProbeEnv,
};
use contracts_cli::{run_cargo_subcommand_with_io, run_with_io};
use contracts_schema::{atomic_write_json, ExitCode, RunManager};
use serde_json::{json, Value};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use tempfile::TempDir;

fn run_args(args: &[&str]) -> (ExitCode, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(args, &mut out, &mut err);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn seastar_fixture_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("contracts-boundaries/tests/fixtures/seastar-boundaries.toml")
}

#[test]
fn cli_help_exposes_complete_command_tree() {
    let (code, stdout, _stderr) = run_args(&["contracts", "--help"]);
    assert_eq!(code, ExitCode::Pass);
    for cmd in [
        "init",
        "boundaries",
        "report",
        "doctor",
        "cpp",
        "inventory",
        "scaffold",
        "backlog",
        "lint",
        "check",
        "verify",
        "mutate",
        "bundle",
        "replay",
        "ci",
        "gate",
        "exec",
    ] {
        assert!(stdout.contains(cmd), "help missing command `{cmd}`:\n{stdout}");
    }
    // Verify `contracts cpp --help` exposes the generic C++ subcommand tree natively
    let (scode, sout, serr) = run_args(&[
        "contracts",
        "--container",
        "never",
        "cpp",
        "--help",
    ]);
    assert_eq!(scode, ExitCode::Pass, "cpp --help err={serr}");
    for sub in [
        "verify",
        "matrix",
        "pilot",
        "suite",
        "coverage",
        "verify-assets",
        "align-values",
        "gate-methods",
        "decisions",
        "getter-backend",
    ] {
        assert!(sout.contains(sub), "cpp help missing `{sub}`:\n{sout}");
    }
}

#[test]
fn init_cpp_and_rust_generate_valid_configs_and_refuse_overwrite_and_symlinks() {
    // 1. C++ init
    let tmp_cpp = TempDir::new().unwrap();
    let root_cpp = tmp_cpp.path().to_str().unwrap();
    let (code, stdout, stderr) = run_args(&[
        "contracts",
        "--root",
        root_cpp,
        "init",
        "--lang",
        "cpp",
        "--build",
        "cmake",
        "--name",
        "demo_cpp",
    ]);
    assert_eq!(code, ExitCode::Pass, "stderr={stderr}");
    assert!(stdout.contains("demo_cpp"));
    assert!(tmp_cpp.path().join("contracts.toml").is_file());
    assert!(tmp_cpp.path().join("contracts/boundaries.toml").is_file());
    assert!(tmp_cpp.path().join(".github/workflows/contracts.yml").is_file());

    // Immediate boundaries validate passes with full path checking
    let (vcode, vout, verr) = run_args(&["contracts", "--root", root_cpp, "boundaries", "validate"]);
    assert_eq!(vcode, ExitCode::Pass, "out={vout}\nerr={verr}");
    assert!(vout.contains("PASSED"));

    // Re-running init without --force fails closed
    let (code2, _, err2) = run_args(&[
        "contracts",
        "--root",
        root_cpp,
        "init",
        "--lang",
        "cpp",
        "--name",
        "demo_cpp",
    ]);
    assert_eq!(code2, ExitCode::ToolOrIntegrityError);
    assert!(err2.contains("--force"));

    // Re-running init with --force succeeds
    let (code3, _, err3) = run_args(&[
        "contracts",
        "--root",
        root_cpp,
        "init",
        "--lang",
        "cpp",
        "--name",
        "demo_cpp",
        "--force",
    ]);
    assert_eq!(code3, ExitCode::Pass, "err={err3}");

    // 2. Rust init
    let tmp_rs = TempDir::new().unwrap();
    let root_rs = tmp_rs.path().to_str().unwrap();
    let (code_rs, out_rs, err_rs) = run_args(&[
        "contracts",
        "--root",
        root_rs,
        "--format",
        "json",
        "init",
        "--lang",
        "rust",
        "--build",
        "cargo",
        "--name",
        "demo_rust",
    ]);
    assert_eq!(code_rs, ExitCode::Pass, "err={err_rs}");
    let parsed: Value = serde_json::from_str(&out_rs).unwrap();
    assert_eq!(parsed["language"], "rust");
    assert_eq!(parsed["build"], "cargo");

    // 3. Symlink target rejected even with --force
    #[cfg(unix)]
    {
        let tmp_sym = TempDir::new().unwrap();
        let target = tmp_sym.path().join("outside.toml");
        fs::write(&target, "x").unwrap();
        symlink(&target, tmp_sym.path().join("contracts.toml")).unwrap();
        let (sc, _, serr) = run_args(&[
            "contracts",
            "--root",
            tmp_sym.path().to_str().unwrap(),
            "init",
            "--lang",
            "rust",
            "--force",
        ]);
        assert_eq!(sc, ExitCode::ToolOrIntegrityError);
        assert!(serr.contains("symlink"), "stderr={serr}");
    }

    // 4. Invalid project_name (quotes, backslashes, newlines, unsafe chars) fails closed
    let tmp_bad_name = TempDir::new().unwrap();
    for bad_name in [
        "bad\"name",
        "bad\\name",
        "bad\nname",
        "bad name",
        "-leading-dash",
        "",
    ] {
        let name_flag = format!("--name={bad_name}");
        let (bc, _, berr) = run_args(&[
            "contracts",
            "--root",
            tmp_bad_name.path().to_str().unwrap(),
            "init",
            "--lang",
            "cpp",
            &name_flag,
        ]);
        assert_eq!(
            bc,
            ExitCode::ToolOrIntegrityError,
            "expected error for bad project_name={bad_name:?}"
        );
        assert!(berr.contains("invalid project name"), "stderr={berr}");
    }
}

#[test]
fn boundaries_validate_audit_and_diff_end_to_end() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path().to_str().unwrap();
    let fixture = seastar_fixture_path();
    let fixture_str = fixture.to_str().unwrap();

    // Validate Seastar's 27-entry TOML registry
    let (code, out, err) = run_args(&[
        "contracts",
        "--root",
        root,
        "--format",
        "json",
        "boundaries",
        "validate",
        "--registry",
        fixture_str,
        "--no-path-check",
    ]);
    assert_eq!(code, ExitCode::Pass, "err={err}");
    let summary: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(summary["entry_count"], 27);
    assert_eq!(summary["unverified_tcb_count"], 22);
    assert_eq!(summary["specification_premise_count"], 5);
    assert_eq!(summary["category_count"], 5);

    // Copy TOML to temp dir and diff against itself -> 0 regressions
    let toml_out = tmp.path().join("boundaries.toml");
    fs::copy(&fixture, &toml_out).unwrap();
    let toml_str = toml_out.to_str().unwrap();

    let (dcode, dout, derr) = run_args(&[
        "contracts",
        "--root",
        root,
        "--format",
        "json",
        "boundaries",
        "diff",
        "--base",
        fixture_str,
        "--head",
        toml_str,
        "--no-path-check",
    ]);
    assert_eq!(dcode, ExitCode::Pass, "err={derr}");
    let diff_val: Value = serde_json::from_str(&dout).unwrap();
    assert_eq!(diff_val["regression_count"], 0);

    // Drop an entry from TOML head -> diff exits 1 (GateFailed)
    let (mut head_reg, _) = load_registry(&toml_out, tmp.path(), false).unwrap();
    head_reg.entries.pop();
    let weakened_path = tmp.path().join("weakened.toml");
    fs::write(
        &weakened_path,
        contracts_boundaries::registry_to_toml_string(&head_reg).unwrap(),
    )
    .unwrap();
    let (dcode2, dout2, _) = run_args(&[
        "contracts",
        "--root",
        root,
        "--format",
        "json",
        "boundaries",
        "diff",
        "--base",
        toml_str,
        "--head",
        weakened_path.to_str().unwrap(),
        "--no-path-check",
    ]);
    // Either validation (if missing required Seastar issue/category) or diff fails with GateFailed (1)
    assert_eq!(dcode2, ExitCode::GateFailed, "out={dout2}");

    // Downgrading unverified-tcb -> specification-premise fails closed in `contracts boundaries diff` (exit 1)
    let base_strict_path = tmp.path().join("base-strict.toml");
    let head_down_path = tmp.path().join("head-downgraded.toml");
    let base_strict_toml = r#"schema_version = 1
kind = "boundary-registry"
repository = "demo/diff"

[scope]
policy_statement = "Test boundary_class downgrade rejection."

[[categories]]
id = "impossibility"
title = "Impossibility"
description = "Premises"

[[entries]]
id = "environment/scheduler"
category = "impossibility"
title = "Scheduler fairness"
boundary_kind = "impossible-unconditional-guarantee"
boundary_class = "unverified-tcb"
target_patterns = ["demo::wait*"]
rationale = "Fairness premise."
strongest_achievable_guarantee = "Conditional."
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/wait.cc"
generated = false
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "scheduler_fair"
category = "scheduler_fairness"
description = "Fair OS scheduler."
discharge_path = "OS scheduling."

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress."
"#;
    fs::write(&base_strict_path, base_strict_toml).unwrap();
    fs::write(
        &head_down_path,
        base_strict_toml.replace(
            "boundary_class = \"unverified-tcb\"",
            "boundary_class = \"specification-premise\"",
        ),
    )
    .unwrap();
    let (dcode3, dout3, _) = run_args(&[
        "contracts",
        "--root",
        root,
        "--format",
        "json",
        "boundaries",
        "diff",
        "--base",
        base_strict_path.to_str().unwrap(),
        "--head",
        head_down_path.to_str().unwrap(),
        "--no-path-check",
    ]);
    assert_eq!(dcode3, ExitCode::GateFailed, "out={dout3}");
    let diff3: Value = serde_json::from_str(&dout3).unwrap();
    assert!(diff3["regressions"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["code"] == "downgraded_boundary_class"));

    // Audit compliant vs non-compliant report
    let (reg, _) = load_registry(&fixture, tmp.path(), false).unwrap();
    let good_report_path = tmp.path().join("good-report.json");
    atomic_write_json(&good_report_path, &build_compliant_template(&reg, true)).unwrap();

    let (acode, aout, aerr) = run_args(&[
        "contracts",
        "--root",
        root,
        "--format",
        "json",
        "boundaries",
        "audit",
        "--registry",
        toml_str,
        "--report",
        good_report_path.to_str().unwrap(),
        "--no-path-check",
    ]);
    assert_eq!(acode, ExitCode::Pass, "out={aout}\nerr={aerr}");

    let mut bad_report = build_compliant_template(&reg, true);
    bad_report["overall_verdict"] = json!("proved");
    let bad_report_path = tmp.path().join("bad-report.json");
    atomic_write_json(&bad_report_path, &bad_report).unwrap();
    let (bcode, bout, _) = run_args(&[
        "contracts",
        "--root",
        root,
        "--format",
        "sarif",
        "boundaries",
        "audit",
        "--registry",
        toml_str,
        "--report",
        bad_report_path.to_str().unwrap(),
        "--no-path-check",
    ]);
    assert_eq!(bcode, ExitCode::GateFailed);
    let sarif: Value = serde_json::from_str(&bout).unwrap();
    assert_eq!(sarif["version"], "2.1.0");
    assert!(!sarif["runs"][0]["results"].as_array().unwrap().is_empty());
}

#[test]
fn report_renders_all_formats_and_fails_closed_on_tampered_or_unsealed_runs() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    let mut run = RunManager::create_fresh(root, "boundaries audit").unwrap();
    let run_dir = run.directory().to_path_buf();
    let run_str = run_dir.to_str().unwrap();

    // Unsealed running state exits 2
    let (unsealed_code, _, unsealed_err) =
        run_args(&["contracts", "report", "--run", run_str, "--format", "json"]);
    assert_eq!(unsealed_code, ExitCode::ToolOrIntegrityError);
    assert!(unsealed_err.contains("running"));

    run.add_artifact(
        "audit.json",
        &json!({
            "status": "passed",
            "violations": [
                {"code": "target-verdict/conditional", "boundary_id": "demo", "message": "π"},
                {"target": null, "boundary_id": "ignored"}
            ],
            "targets": [
                {"target": "demo::add", "verdict": "proved"},
                {"target": "demo::tls::handshake", "verdict": "conditional"}
            ]
        }),
    )
    .unwrap();
    run.finish(ExitCode::Pass).unwrap();

    // Table format
    let (c_tbl, out_tbl, err_tbl) =
        run_args(&["contracts", "report", "--run", run_str, "--format", "table"]);
    assert_eq!(c_tbl, ExitCode::Pass, "err={err_tbl}");
    assert!(out_tbl.contains("Terminal Seal"));
    assert!(out_tbl.contains("demo::add"));

    // Markdown format
    let (c_md, out_md, err_md) = run_args(&[
        "contracts",
        "report",
        "--run",
        run_str,
        "--format",
        "markdown",
    ]);
    assert_eq!(c_md, ExitCode::Pass, "err={err_md}");
    assert!(out_md.contains("# Contracts Verification Run Report"));
    assert!(out_md.contains("| `audit.json` |"));

    // JSON format
    let (c_json, out_json, err_json) =
        run_args(&["contracts", "report", "--run", run_str, "--format", "json"]);
    assert_eq!(c_json, ExitCode::Pass, "err={err_json}");
    let report_json: Value = serde_json::from_str(&out_json).unwrap();
    assert_eq!(report_json["seal_verified"], true);
    assert_eq!(report_json["artifact_count"], 1);
    assert_eq!(report_json["findings"][0]["target"], "demo");
    assert_eq!(report_json["findings"][0]["message"], "π");
    assert_eq!(report_json["findings"][1]["target"], "-");
    assert_eq!(
        report_json["artifacts"]["audit.json"]["violations"][1]["boundary_id"],
        "ignored"
    );
    assert_eq!(
        out_json,
        contracts_schema::to_pretty_canonical_json_string(&report_json).unwrap()
    );

    // SARIF v2.1.0 format
    let (c_sarif, out_sarif, err_sarif) =
        run_args(&["contracts", "report", "--run", run_str, "--format", "sarif"]);
    assert_eq!(c_sarif, ExitCode::Pass, "err={err_sarif}");
    let sarif: Value = serde_json::from_str(&out_sarif).unwrap();
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["tool"]["driver"]["name"], "contracts");
    let rules = &sarif["runs"][0]["tool"]["driver"]["rules"];
    assert_eq!(rules.as_array().unwrap().len(), 3);
    assert_eq!(rules[0]["id"], "target-verdict/conditional");
    assert_eq!(rules[1]["id"], "policy-violation");
    assert_eq!(rules[2]["id"], "target-verdict/proved");
    let results = &sarif["runs"][0]["results"];
    assert_eq!(results.as_array().unwrap().len(), 4);
    assert_eq!(results[0]["ruleId"], results[3]["ruleId"]);
    assert_eq!(results[0]["level"], "error");
    assert_eq!(results[3]["level"], "note");
    assert_eq!(
        out_sarif,
        contracts_schema::to_pretty_canonical_json_string(&sarif).unwrap()
    );

    // Tamper artifact -> exits 2 (ToolOrIntegrityError)
    atomic_write_json(&run_dir.join("audit.json"), &json!({"tampered": true})).unwrap();
    let (t_code, _, t_err) =
        run_args(&["contracts", "report", "--run", run_str, "--format", "json"]);
    assert_eq!(t_code, ExitCode::ToolOrIntegrityError);
    assert!(t_err.contains("digest mismatch"));
}

#[test]
fn doctor_and_container_delegation_resolution() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_str = root.to_str().unwrap();

    // Initialize a repo first
    let (ic, _, ie) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "init",
        "--lang",
        "cpp",
        "--name",
        "doc_demo",
    ]);
    assert_eq!(ic, ExitCode::Pass, "err={ie}");

    // Doctor with --container never always succeeds on valid config
    let (dc, dout, derr) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--container",
        "never",
        "--format",
        "json",
        "doctor",
    ]);
    assert_eq!(dc, ExitCode::Pass, "err={derr}");
    let doc_json: Value = serde_json::from_str(&dout).unwrap();
    assert_eq!(doc_json["config_valid"], true);
    assert_eq!(doc_json["container_mode"], "never");
    assert_eq!(doc_json["container_plan"]["strategy"], "native-host");

    // Unit tests for container delegation planner & argv builder
    let cfg_path = root.join("contracts.toml");
    let env_missing_tools = HostProbeEnv {
        in_container: false,
        runtime: Some(ContainerRuntime::Podman),
        host_tools_match: false,
        image: Some("ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:deadbeef".into()),
        repo_root: root.to_path_buf(),
        config_path: Some(cfg_path.clone()),
        contracts_dir: None,
    };

    // Pure-Rust host command stays native under --container auto
    assert!(matches!(
        plan_container_execution(ContainerMode::Auto, false, &env_missing_tools, &[]),
        ContainerPlan::NativeHost { .. }
    ));

    // Toolchain command delegates via Podman under --container auto
    let plan = plan_container_execution(
        ContainerMode::Auto,
        true,
        &env_missing_tools,
        &["verify".into()],
    );
    match plan {
        ContainerPlan::Delegate {
            runtime,
            argv,
            ..
        } => {
            assert_eq!(runtime, ContainerRuntime::Podman);
            assert!(argv.contains(&"--rm".to_string()));
            assert!(argv.contains(&"--network".to_string()));
            assert!(argv.contains(&"none".to_string()));
            assert!(argv.contains(&"--userns=keep-id".to_string()));
            assert!(argv.contains(&"/workspace".to_string()));
        }
        other => panic!("expected Delegate plan, got {other:?}"),
    }

    // Already inside container -> NativeInContainer even under --container always
    let env_inside = HostProbeEnv {
        in_container: true,
        ..env_missing_tools.clone()
    };
    assert!(matches!(
        plan_container_execution(ContainerMode::Always, true, &env_inside, &[]),
        ContainerPlan::NativeInContainer { .. }
    ));

    // Docker runtime omits --userns=keep-id
    let docker_argv = build_container_argv(
        ContainerRuntime::Docker,
        "example/img:latest",
        root,
        Some(&cfg_path),
        &["verify".into()],
    )
    .unwrap();
    assert_eq!(docker_argv[0], "docker");
    assert!(!docker_argv.contains(&"--userns=keep-id".to_string()));
    assert!(docker_argv.contains(&"--network".to_string()));
    assert!(docker_argv.contains(&"none".to_string()));

    // Refuses mounting `/`
    assert!(build_container_argv(
        ContainerRuntime::Podman,
        "example/img:latest",
        Path::new("/"),
        None,
        &[],
    )
    .is_err());

    // Missing runtime under --container always -> Unavailable
    let env_no_rt = HostProbeEnv {
        runtime: None,
        ..env_missing_tools
    };
    assert!(matches!(
        plan_container_execution(ContainerMode::Always, true, &env_no_rt, &[]),
        ContainerPlan::Unavailable { .. }
    ));

    // Reject option-injected container image (e.g. `--privileged`)
    assert!(build_container_argv(
        ContainerRuntime::Podman,
        "--privileged",
        root,
        Some(&cfg_path),
        &[],
    )
    .is_err());

    // Reject `:` in host bind-mount path
    let colon_dir = tmp.path().join("dir:with:colon");
    fs::create_dir_all(&colon_dir).unwrap();
    assert!(build_container_argv(
        ContainerRuntime::Podman,
        "example/img:latest",
        &colon_dir,
        None,
        &[],
    )
    .is_err());

    // Reject directory passed as config_path
    assert!(build_container_argv(
        ContainerRuntime::Podman,
        "example/img:latest",
        root,
        Some(root),
        &[],
    )
    .is_err());
}

#[test]
fn boundaries_validate_fails_closed_on_symlinked_discovered_config_and_doctor_handles_dot_root() {
    #[cfg(unix)]
    {
        let tmp = TempDir::new().unwrap();
        let real_cfg = tmp.path().join("real.toml");
        fs::write(&real_cfg, "schema_version = 1\n").unwrap();
        symlink(&real_cfg, tmp.path().join("contracts.toml")).unwrap();

        let (code, _, stderr) = run_args(&[
            "contracts",
            "--root",
            tmp.path().to_str().unwrap(),
            "boundaries",
            "validate",
        ]);
        assert_eq!(code, ExitCode::ToolOrIntegrityError, "stderr={stderr}");
        assert!(
            stderr.contains("symlink") || stderr.contains("Symlink"),
            "stderr={stderr}"
        );
    }

    // Invoke real `contracts` binary with `--root . doctor` from a clean directory without contracts.toml
    let tmp_clean = TempDir::new().unwrap();
    let bin = env!("CARGO_BIN_EXE_contracts");
    let out = std::process::Command::new(bin)
        .current_dir(tmp_clean.path())
        .args(["--root", ".", "--container", "never", "--format", "json", "doctor"])
        .output()
        .expect("run contracts --root . doctor");
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["config_valid"], true);
}

#[test]
fn cargo_contracts_subcommand_and_wave_stubs() {
    // Invoked via `cargo contracts --help` (Cargo injects "contracts" as argv[1])
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_cargo_subcommand_with_io(
        ["cargo-contracts", "contracts", "--help"],
        &mut out,
        &mut err,
    );
    assert_eq!(code, ExitCode::Pass);
    let help = String::from_utf8(out).unwrap();
    assert!(help.contains("boundaries"));
    assert!(help.contains("doctor"));

    // Invoked directly as `cargo-contracts exec matrix --eval-only` -> live Wave 6 command (#297)
    let mut out2 = Vec::new();
    let mut err2 = Vec::new();
    let code2 = run_cargo_subcommand_with_io(
        [
            "cargo-contracts",
            "--container",
            "never",
            "exec",
            "matrix",
            "--repo",
            "cpp",
            "--eval-only",
        ],
        &mut out2,
        &mut err2,
    );
    assert_eq!(code2, ExitCode::Pass, "err={}", String::from_utf8_lossy(&err2));
    let stdout2 = String::from_utf8(out2).unwrap();
    assert!(stdout2.contains("CompleteConditional"));

    // Check `contracts exec --help` directly as well -> lists all 6 Wave 6 subcommands
    let (code3, out3, err3) = run_args(&["contracts", "exec", "--help"]);
    assert_eq!(code3, ExitCode::Pass, "err={err3}");
    for sub in ["ir", "x86", "conc", "pilot", "verify", "matrix"] {
        assert!(out3.contains(sub), "exec help missing `{sub}`:\n{out3}");
    }
}

#[cfg(unix)]
#[test]
fn cli_verify_and_mutate_end_to_end_with_mock_antt_and_sealed_output() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_str = root.to_str().unwrap();

    // Create mock `antt` and `antt-core` scripts that reject mutated obligations and emit valid `.oantt`.
    let mock_antt = root.join("mock-antt");
    let mock_core = root.join("mock-antt-core");
    let mock_antt_root = root.join("antt-root");
    fs::create_dir_all(mock_antt_root.join("lib/native")).unwrap();

    let antt_script = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "antt 0.0.0 (cli-mock)"
  exit 0
fi
if grep -qE '\) 31\) ≡ true|\(guard \(literal 0\)|eqb \(final_mem 4\) 8' src/Lib.antt 2>/dev/null; then
  echo "src/Lib.antt: 0 declaration(s) admitted, 1 rejected, 0 with holes"
  exit 1
fi
printf -- '--@ antt-checked 98\n--@ module obligations\n--@ axioms []\n--@ holes []\n--@ digest xxh64:1234\n--@ body 8\nATB2DATA' > "$ANTT_CACHE_DIR/obligations.oantt"
echo "src/Lib.antt: 1 declaration(s) admitted, 0 rejected, 0 with holes"
exit 0
"#;
    let core_script = r#"#!/bin/sh
THM=""
PREV=""
for arg in "$@"; do
  if [ "$PREV" = "--show" ]; then
    THM="$arg"
  fi
  PREV="$arg"
done
echo "kernel: new"
echo "kernel: proved"
echo "checked: 10 items"
if [ -n "$THM" ]; then
  echo "\"$THM\" : Type 0"
  echo "-- it rests on 1 other items; axioms: none"
fi
echo "passed"
exit 0
"#;
    fs::write(&mock_antt, antt_script).unwrap();
    fs::write(&mock_core, core_script).unwrap();
    fs::set_permissions(&mock_antt, fs::Permissions::from_mode(0o755)).unwrap();
    fs::set_permissions(&mock_core, fs::Permissions::from_mode(0o755)).unwrap();

    let antt_str = mock_antt.to_str().unwrap();
    let core_str = mock_core.to_str().unwrap();
    let antt_root_str = mock_antt_root.to_str().unwrap();
    let sealed_run_dir = root.join("build/contracts/runs/verify-smoke");
    let sealed_run_str = sealed_run_dir.to_str().unwrap();

    // 1. `contracts verify --suite scalar --json --output <sealed-run-dir> --container never`
    let (vcode, vout, verr) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--container",
        "never",
        "--output",
        sealed_run_str,
        "verify",
        "--suite",
        "scalar",
        "--json",
        "--antt-bin",
        antt_str,
        "--antt-core-bin",
        core_str,
        "--antt-root",
        antt_root_str,
    ]);
    assert_eq!(vcode, ExitCode::Pass, "out={vout}\nerr={verr}");
    let vjson: Value = serde_json::from_str(&vout).unwrap();
    assert_eq!(vjson["overall_status"], "proved");
    assert_eq!(vjson["target_count"], 1);
    assert_eq!(vjson["verdicts"][0]["progress"]["discharged_by_safety"], false);

    // Verify `contracts report --run <sealed-run-dir>` validates the sealed run cleanly!
    let (rcode, rout, rerr) = run_args(&[
        "contracts",
        "report",
        "--run",
        sealed_run_str,
        "--format",
        "json",
    ]);
    assert_eq!(rcode, ExitCode::Pass, "out={rout}\nerr={rerr}");
    let rjson: Value = serde_json::from_str(&rout).unwrap();
    assert_eq!(rjson["seal_verified"], true);

    // 2. `contracts mutate --suite all --json --output <json-file> --container never`
    let mut_out_file = root.join("mutation-result.json");
    let mut_out_str = mut_out_file.to_str().unwrap();
    let (mcode, mout, merr) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--container",
        "never",
        "--output",
        mut_out_str,
        "mutate",
        "--suite",
        "all",
        "--seed",
        "7",
        "--json",
        "--antt-bin",
        antt_str,
        "--antt-core-bin",
        core_str,
        "--antt-root",
        antt_root_str,
    ]);
    assert_eq!(mcode, ExitCode::Pass, "out={mout}\nerr={merr}");
    let mjson: Value = serde_json::from_str(&mout).unwrap();
    assert_eq!(mjson["passed"], true);
    assert_eq!(mjson["total_count"], 12);
    assert_eq!(mjson["killed_count"], 12);
    assert_eq!(mjson["survived_count"], 0);
    assert!(mut_out_file.is_file());

    // 3. Unknown `--suite bogus` on `contracts mutate` exits 2 (ToolOrIntegrityError).
    let (bad_mcode, _, bad_merr) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--container",
        "never",
        "mutate",
        "--suite",
        "bogus",
        "--antt-bin",
        antt_str,
        "--antt-core-bin",
        core_str,
        "--antt-root",
        antt_root_str,
    ]);
    assert_eq!(bad_mcode, ExitCode::ToolOrIntegrityError, "err={bad_merr}");

    // 4. Empty `--spec` JSON or non-matching `--target` fails closed with exit code 2.
    let empty_spec = root.join("empty-spec.json");
    fs::write(&empty_spec, "[]\n").unwrap();
    let (ec, _, eerr) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--container",
        "never",
        "verify",
        "--spec",
        empty_spec.to_str().unwrap(),
        "--antt-bin",
        antt_str,
        "--antt-core-bin",
        core_str,
        "--antt-root",
        antt_root_str,
    ]);
    assert_eq!(ec, ExitCode::ToolOrIntegrityError, "err={eerr}");
    assert!(eerr.contains("zero targets"), "err={eerr}");

    // 5. Symlinked config-declared boundary registry fails closed (never silently skipped!).
    let sym_repo = TempDir::new().unwrap();
    let sym_root_str = sym_repo.path().to_str().unwrap();
    let (ic, _, ie) = run_args(&[
        "contracts",
        "--root",
        sym_root_str,
        "init",
        "--lang",
        "cpp",
        "--name",
        "sym_boundary_test",
    ]);
    assert_eq!(ic, ExitCode::Pass, "err={ie}");
    let real_b = sym_repo.path().join("real-boundaries.toml");
    fs::rename(sym_repo.path().join("contracts/boundaries.toml"), &real_b).unwrap();
    symlink(&real_b, sym_repo.path().join("contracts/boundaries.toml")).unwrap();
    let (sbc, _, sberr) = run_args(&[
        "contracts",
        "--root",
        sym_root_str,
        "--container",
        "never",
        "verify",
        "--suite",
        "scalar",
        "--antt-bin",
        antt_str,
        "--antt-core-bin",
        core_str,
        "--antt-root",
        antt_root_str,
    ]);
    assert_eq!(sbc, ExitCode::ToolOrIntegrityError, "err={sberr}");
    assert!(
        sberr.to_ascii_lowercase().contains("symlink"),
        "expected symlink rejection, got: {sberr}"
    );

    // 6. Container delegation path mapping: workspace paths translate to `/workspace/...` & forward `--quiet`;
    //    outside-workspace paths fail closed!
    let ws_spec = root.join("specs/custom.json");
    fs::create_dir_all(ws_spec.parent().unwrap()).unwrap();
    fs::write(&ws_spec, "[]").unwrap();
    let mapped = contracts_cli::verify_cmd::map_path_to_container(&ws_spec, root, "--spec").unwrap();
    assert_eq!(mapped, "/workspace/specs/custom.json");

    let outside = TempDir::new().unwrap();
    let outside_spec = outside.path().join("escape.json");
    fs::write(&outside_spec, "[]").unwrap();
    assert!(contracts_cli::verify_cmd::map_path_to_container(&outside_spec, root, "--spec").is_err());

    // Direct test of `build_delegated_verify_args` and `build_delegated_mutate_args`.
    use clap::Parser;
    let parsed_verify = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "--quiet",
        "--output",
        "build/out.json",
        "verify",
        "--suite",
        "scalar",
        "--spec",
        "specs/custom.json",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Verify(ref vargs) = parsed_verify.command {
        let delegated =
            contracts_cli::verify_cmd::build_delegated_verify_args(&parsed_verify, vargs, root)
                .unwrap();
        assert!(delegated.contains(&"--quiet".to_string()));
        assert!(delegated.contains(&"/workspace/build/out.json".to_string()));
        assert!(delegated.contains(&"/workspace/specs/custom.json".to_string()));
    } else {
        panic!("expected Verify command");
    }

    let parsed_mutate = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "--quiet",
        "--output",
        "build/mut.json",
        "mutate",
        "--suite",
        "invariants",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Mutate(ref margs) = parsed_mutate.command {
        let delegated =
            contracts_cli::mutate_cmd::build_delegated_mutate_args(&parsed_mutate, margs, root)
                .unwrap();
        assert!(delegated.contains(&"--quiet".to_string()));
        assert!(delegated.contains(&"/workspace/build/mut.json".to_string()));
        assert!(delegated.contains(&"invariants".to_string()));
    } else {
        panic!("expected Mutate command");
    }

    // Symlinked `--output` rejected fail-closed!
    let sym_out = root.join("sym-out.json");
    symlink(&mut_out_file, &sym_out).unwrap();
    let (soc, _, soerr) = run_args(&[
        "contracts",
        "--root",
        root_str,
        "--container",
        "never",
        "--output",
        sym_out.to_str().unwrap(),
        "verify",
        "--suite",
        "scalar",
        "--antt-bin",
        antt_str,
        "--antt-core-bin",
        core_str,
        "--antt-root",
        antt_root_str,
    ]);
    assert_eq!(soc, ExitCode::ToolOrIntegrityError, "err={soerr}");
}

#[test]
fn wave2_cli_backlog_lint_and_scaffold_end_to_end() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let root_s = root.to_str().unwrap();

    fs::create_dir_all(root.join("include/demo")).unwrap();
    let header = root.join("include/demo/calc.hh");
    fs::write(&header, "namespace demo { int inc(int x); void bad_fn(int x); }\n").unwrap();

    let inv_path = root.join("inventory.json");
    let inv = json!({
        "schema_version": 1,
        "kind": "source-inventory",
        "toolchain": { "lock_fingerprint": "a".repeat(64) },
        "scope": { "exclude_prefixes": [] },
        "profiles": [{
            "id": "c++23-dev",
            "status": "inventoried",
            "input_fingerprint": "b".repeat(64),
            "functions": [
                {
                    "id": "clang:1111111111111111111111111111111111111111111111111111111111111111",
                    "qualified_name": "demo::inc",
                    "canonical_signature": "int (int) noexcept",
                    "kind": "FunctionDecl",
                    "result_type": "int",
                    "contexts": [],
                    "parameters": [{ "name": "x", "type": "int", "canonical_type": "int" }],
                    "qualifiers": { "const": false, "static": false, "exception_specification": 4, "ref": "none" },
                    "template_context": [],
                    "template_parameters": [],
                    "owner": { "file": "include/demo/calc.hh", "line": 1, "column": 18, "offset": 17 },
                    "ownership": "definition",
                    "source_fingerprint": "c".repeat(64),
                    "dependency_fingerprint": "d".repeat(64)
                }
            ]
        }]
    });
    fs::write(&inv_path, serde_json::to_string_pretty(&inv).unwrap()).unwrap();

    // 1. `contracts scaffold --from-inventory ... --check` detects drift (exit 1)
    let (sc_chk1, sc_out1, sc_err1) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "scaffold",
        "--from-inventory",
        inv_path.to_str().unwrap(),
        "--check",
        "--format",
        "json",
    ]);
    assert_eq!(sc_chk1, ExitCode::GateFailed, "out={sc_out1}\nerr={sc_err1}");
    let sc_j1: Value = serde_json::from_str(&sc_out1).unwrap();
    assert_eq!(sc_j1["out_of_date"], true);

    // 2. `contracts scaffold --from-inventory ...` applies cleanly (exit 0)
    let (sc_apply, sc_aout, sc_aerr) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "scaffold",
        "--from-inventory",
        inv_path.to_str().unwrap(),
    ]);
    assert_eq!(sc_apply, ExitCode::Pass, "out={sc_aout}\nerr={sc_aerr}");
    assert!(root.join("include/demo/calc.hh.contracts.hpp").is_file());

    // 3. Re-running `--check` now passes (exit 0)
    let (sc_chk2, sc_out2, sc_err2) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "scaffold",
        "--from-inventory",
        inv_path.to_str().unwrap(),
        "--check",
    ]);
    assert_eq!(sc_chk2, ExitCode::Pass, "out={sc_out2}\nerr={sc_err2}");

    // 4. `contracts backlog` reports ready=0, pending=1, proved=0, proof_status=unproved
    let (bk_code, bk_out, bk_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "backlog",
        "--by-subsystem",
        "--pending",
        "--format",
        "json",
    ]);
    assert_eq!(bk_code, ExitCode::Pass, "err={bk_err}");
    let bk_j: Value = serde_json::from_str(&bk_out).unwrap();
    assert_eq!(bk_j["ready"], 0);
    assert_eq!(bk_j["pending"], 1);
    assert_eq!(bk_j["proved"], 0);
    assert_eq!(bk_j["proof_status"], "unproved");

    // `--fail-on-pending` exits 1 while pending > 0
    let (bk_fail, _, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "backlog",
        "--fail-on-pending",
    ]);
    assert_eq!(bk_fail, ExitCode::GateFailed);

    // 5. `contracts lint --fail-on-pending` fails with exit 1 on pending target
    let (l_pend, _, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "lint",
        "--fail-on-pending",
    ]);
    assert_eq!(l_pend, ExitCode::GateFailed);

    // 6. Edit sidecar to inject a boilerplate + noexcept-throws violation and verify all 4 lint formats!
    let sc_path = root.join("include/demo/calc.hh.contracts.hpp");
    let orig = fs::read_to_string(&sc_path).unwrap();
    let broken = orig.replace(
        "//@ status pending\n",
        "//@ status ready\n//@ antt state_well_formed(x) -> bool\n//@ requires true\n//@ ensures state_well_formed(x)\n//@ throws true\n//@ modifies nothing\n",
    );
    fs::write(&sc_path, &broken).unwrap();

    for fmt in ["human", "json", "markdown", "sarif"] {
        let (l_code, l_out, l_err) = run_args(&[
            "contracts",
            "--root",
            root_s,
            "lint",
            "--format",
            fmt,
        ]);
        assert_eq!(l_code, ExitCode::GateFailed, "fmt={fmt}\nout={l_out}\nerr={l_err}");
        if fmt == "sarif" {
            let sarif: Value = serde_json::from_str(&l_out).unwrap();
            assert_eq!(sarif["version"], "2.1.0");
            let results = sarif["runs"][0]["results"].as_array().unwrap();
            assert!(
                results.iter().any(|r| r["ruleId"] == "hygiene/boilerplate-predicate"),
                "sarif={l_out}"
            );
            assert!(
                results.iter().any(|r| r["ruleId"] == "hygiene/dtor-noexcept-throws"),
                "sarif={l_out}"
            );
        } else if fmt == "json" {
            let j: Value = serde_json::from_str(&l_out).unwrap();
            assert_eq!(j["status"], "failed");
            assert_eq!(j["proof_status"], "unproved");
        } else {
            assert!(l_out.contains("hygiene/boilerplate-predicate"), "fmt={fmt}\nout={l_out}");
        }
    }

    // 7. Fix contract cleanly -> `contracts lint --strict-hygiene --fail-on-pending` passes (exit 0)!
    let clean = orig.replace(
        "//@ status pending\n",
        "//@ status ready\n//@ pure\n//@ requires x < 2147483647\n//@ ensures result == x + 1\n//@ throws false\n//@ modifies nothing\n",
    );
    fs::write(&sc_path, &clean).unwrap();
    let (l_ok, l_ok_out, l_ok_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "lint",
        "--strict-hygiene",
        "--fail-on-pending",
    ]);
    assert_eq!(l_ok, ExitCode::Pass, "out={l_ok_out}\nerr={l_ok_err}");
    assert!(l_ok_out.contains("Lint PASSED"));

    // 8. Orphan sidecar causes exit 2 (integrity error) in both backlog and lint!
    fs::write(
        root.join("include/demo/orphan.hh.contracts.hpp"),
        "// orphan\n#pragma once\nnamespace cpp_contract_sidecars {\n}\n",
    )
    .unwrap();
    let (l_orphan, _, l_orphan_err) = run_args(&["contracts", "--root", root_s, "lint"]);
    assert_eq!(l_orphan, ExitCode::ToolOrIntegrityError, "err={l_orphan_err}");
    let (b_orphan, _, b_orphan_err) = run_args(&["contracts", "--root", root_s, "backlog"]);
    assert_eq!(b_orphan, ExitCode::ToolOrIntegrityError, "err={b_orphan_err}");
}

#[test]
fn wave5_cli_bundle_replay_ci_and_gate_end_to_end() {
    let tmp = TempDir::new().unwrap();
    let repo = tmp.path().join("repo");
    fs::create_dir_all(&repo).unwrap();
    let repo_s = repo.to_str().unwrap();

    // 1. Initialize C++ repo with contracts.toml and boundaries.toml
    let (ic, _, ie) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "init",
        "--lang",
        "cpp",
        "--name",
        "wave5_demo",
    ]);
    assert_eq!(ic, ExitCode::Pass, "init err={ie}");

    // Create a clean header + sidecar
    fs::create_dir_all(repo.join("include/demo")).unwrap();
    fs::write(
        repo.join("include/demo/math.hh"),
        "#pragma once\nnamespace demo { inline int dbl(int x) { return x * 2; } }\n",
    )
    .unwrap();
    let tid = "clang:1111111111111111111111111111111111111111111111111111111111111111";
    fs::write(
        repo.join("include/demo/math.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n//@ target demo::dbl\n//@ status ready\n//@ bind {{\"id\":\"{tid}\",\"canonical_signature\":\"int (int)\",\"owner\":{{\"file\":\"include/demo/math.hh\",\"line\":2,\"column\":1,\"offset\":0}},\"qualifiers\":{{\"const\":false,\"static\":false,\"exception_specification\":0,\"ref\":\"none\"}},\"template_context\":[],\"template_parameters\":[],\"profiles\":{{}}}}\n//@ pure\n//@ requires x >= 0\n//@ ensures result == x * 2\n//@ throws false\n//@ modifies nothing\nint dbl(int x);\n"
        ),
    )
    .unwrap();

    // 2. `contracts bundle export`, `bundle inspect`, and `replay`
    let mut run_mgr = RunManager::create_fresh(&repo, "verify").unwrap();
    run_mgr
        .add_artifact("summary.json", &json!({"targets": []}))
        .unwrap();
    run_mgr.finish(ExitCode::Pass).unwrap();

    let bundle_dir = tmp.path().join("exported-bundle");
    let (ec, eout, eerr) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "bundle",
        "export",
        "--run",
        run_mgr.directory().to_str().unwrap(),
        "--out",
        bundle_dir.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(ec, ExitCode::Pass, "export err={eerr}");
    let exported: Value = serde_json::from_str(&eout).unwrap();
    assert_eq!(exported["schema_version"], 1);
    assert_eq!(exported["overall_verdict"], "unproved");
    assert_eq!(exported["progress"]["discharged_by_safety"], false);

    let (insc, insout, inserr) = run_args(&[
        "contracts",
        "bundle",
        "inspect",
        bundle_dir.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(insc, ExitCode::Pass, "inspect err={inserr}");
    let inspected: Value = serde_json::from_str(&insout).unwrap();
    assert_eq!(inspected["bundle_sha256"], exported["bundle_sha256"]);

    let (repc, repout, reperr) = run_args(&[
        "contracts",
        "replay",
        bundle_dir.to_str().unwrap(),
        "--verify-against-source",
        repo_s,
        "--format",
        "json",
    ]);
    assert_eq!(repc, ExitCode::Pass, "replay err={reperr}");
    let replayed: Value = serde_json::from_str(&repout).unwrap();
    assert_eq!(replayed["passed"], true);
    assert_eq!(replayed["verified_against_source"], true);

    // 3. `contracts ci --base <ref> --sarif <path> --budget-check` against a real git repo!
    let git_ok = |args: &[&str]| {
        let st = std::process::Command::new("git")
            .current_dir(&repo)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .expect("git command");
        assert!(
            st.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&st.stderr)
        );
    };
    git_ok(&["init", "-q"]);
    git_ok(&["add", "contracts.toml", "contracts/boundaries.toml", "include/demo/math.hh", "include/demo/math.hh.contracts.hpp"]);
    git_ok(&["commit", "-q", "-m", "initial"]);

    // Edit math.hh in working tree so `git diff HEAD` sees it
    fs::write(
        repo.join("include/demo/math.hh"),
        "#pragma once\n// edited\nnamespace demo { inline int dbl(int x) { return x * 2; } }\n",
    )
    .unwrap();

    let sarif_out = tmp.path().join("ci.sarif");
    let (cic, ciout, cierr) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "ci",
        "--base",
        "HEAD",
        "--sarif",
        sarif_out.to_str().unwrap(),
        "--budget-check",
        "--format",
        "json",
    ]);
    assert_eq!(cic, ExitCode::Pass, "ci out={ciout}\nerr={cierr}");
    let ci_json: Value = serde_json::from_str(&ciout).unwrap();
    assert_eq!(ci_json["status"], "passed");
    assert_eq!(ci_json["widened_sources"], json!(["include/demo/math.hh"]));
    let cold_misses = ci_json["incremental_telemetry"]["cache_misses"]
        .as_u64()
        .unwrap();
    assert_eq!(ci_json["incremental_telemetry"]["cache_hits"], json!(0));
    assert!(cold_misses > 0);
    assert!(sarif_out.is_file());
    let ci_sarif: Value = serde_json::from_str(&fs::read_to_string(&sarif_out).unwrap()).unwrap();
    assert_eq!(ci_sarif["version"], "2.1.0");

    // Re-running `contracts ci` without an explicit --cache-dir must reuse the persistent cache.
    let (cic_warm, ciout_warm, cierr_warm) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "ci",
        "--base",
        "HEAD",
        "--budget-check",
        "--format",
        "json",
    ]);
    assert_eq!(cic_warm, ExitCode::Pass, "ci warm out={ciout_warm}\nerr={cierr_warm}");
    let ci_warm_json: Value = serde_json::from_str(&ciout_warm).unwrap();
    assert_eq!(ci_warm_json["incremental_telemetry"]["cache_hits"], json!(cold_misses));
    assert_eq!(ci_warm_json["incremental_telemetry"]["cache_misses"], json!(0));

    // Explicit `--no-cache` bypasses the persistent cache.
    let (cic_nocache, ciout_nocache, cierr_nocache) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "ci",
        "--base",
        "HEAD",
        "--no-cache",
        "--format",
        "json",
    ]);
    assert_eq!(cic_nocache, ExitCode::Pass, "ci no-cache out={ciout_nocache}\nerr={cierr_nocache}");
    let ci_nocache_json: Value = serde_json::from_str(&ciout_nocache).unwrap();
    assert_eq!(ci_nocache_json["incremental_telemetry"]["cache_hits"], json!(0));
    assert_eq!(ci_nocache_json["incremental_telemetry"]["cache_misses"], json!(cold_misses));

    // Replay against modified repo must now fail closed with exit 2 (live source drift on contracts.toml or files)
    fs::write(repo.join("contracts.toml"), fs::read_to_string(repo.join("contracts.toml")).unwrap() + "\n# drift\n").unwrap();
    let (repc_drift, _, rep_drift_err) = run_args(&[
        "contracts",
        "replay",
        bundle_dir.to_str().unwrap(),
        "--verify-against-source",
        repo_s,
    ]);
    assert_eq!(repc_drift, ExitCode::ToolOrIntegrityError, "err={rep_drift_err}");

    // 4. `contracts gate` without profile reports fails closed (exit 1) and emits valid SARIF v2.1.0!
    let (gc_fail, gout_fail, gerr_fail) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "gate",
        "--all-profiles",
        "--format",
        "sarif",
    ]);
    assert_eq!(gc_fail, ExitCode::GateFailed, "err={gerr_fail}");
    let g_sarif: Value = serde_json::from_str(&gout_fail).unwrap();
    assert_eq!(g_sarif["version"], "2.1.0");
    assert_eq!(g_sarif["runs"][0]["properties"]["whole_project_complete"], false);

    // 5. `contracts gate` WITH complete valid profile_reports passes (exit 0, conditional, unconditional_proved=false)!
    // Add a second profile in contracts.toml so we verify multi-profile reconciliation + revision conflict!
    fs::write(
        repo.join("contracts.toml"),
        format!(
            "{}\n[profiles.cpp23-release]\nstd = \"c++23\"\nmode = \"release\"\n",
            fs::read_to_string(repo.join("contracts.toml")).unwrap()
        ),
    )
    .unwrap();
    let rev = "c".repeat(40);
    let cfg_dev = json!({"profile_id": "cpp23-dev", "std": "c++23", "mode": "dev"});
    let cfg_rel = json!({"profile_id": "cpp23-release", "std": "c++23", "mode": "release"});
    let pr_path = tmp.path().join("profile-reports.json");
    let make_prof = |id: &str, std_s: &str, mode_s: &str, cfg: Value| {
        json!({
            "id": id,
            "status": "checked",
            "std": std_s,
            "mode": mode_s,
            "configuration": cfg,
            "source_revision": rev,
            "unobserved_source_files": [],
            "functions": [{
                "target_id": tid,
                "qualified_name": "demo::dbl",
                "source_file": "include/demo/math.hh",
                "annotation_status": "ready",
                "proof_status": "conditional",
                "assumptions": ["env:os:contract"],
                "progress": {
                    "outcome": "unproved",
                    "discharged_by_safety": false,
                    "premises": ["scheduler:fair"]
                }
            }]
        })
    };
    atomic_write_json(
        &pr_path,
        &json!({
            "schema_version": 1,
            "source_revision": rev,
            "profiles": [
                make_prof("cpp23-dev", "c++23", "dev", cfg_dev),
                make_prof("cpp23-release", "c++23", "release", cfg_rel),
            ]
        }),
    )
    .unwrap();

    let (gc_ok, gout_ok, gerr_ok) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "gate",
        "--all-profiles",
        "--profile-reports",
        pr_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(gc_ok, ExitCode::GateFailed, "out={gout_ok}\nerr={gerr_ok}");
    let g_ok: Value = serde_json::from_str(&gout_ok).unwrap();
    assert_eq!(g_ok["status"], "incomplete");
    assert_eq!(g_ok["source_verdict"], "conditional");
    assert_eq!(g_ok["unconditional_proved"], false);
    assert_eq!(g_ok["whole_project_complete"], false);
    assert_eq!(g_ok["progress"]["discharged_by_safety"], false);

    // 6. Conflicting source_revision in profile_reports -> exit 2 (ToolOrIntegrityError)!
    let pr_conflict = tmp.path().join("profile-reports-conflict.json");
    let mut bad_json: Value = serde_json::from_str(&fs::read_to_string(&pr_path).unwrap()).unwrap();
    bad_json["profiles"][1]["source_revision"] = json!("d".repeat(40));
    atomic_write_json(&pr_conflict, &bad_json).unwrap();
    let (gc_err, _, gerr_conflict) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "gate",
        "--all-profiles",
        "--profile-reports",
        pr_conflict.to_str().unwrap(),
    ]);
    assert_eq!(
        gc_err,
        ExitCode::ToolOrIntegrityError,
        "err={gerr_conflict}"
    );

    // 7. Review Cycle 1 Finding 8: top-level `source_dirty: true` in profile_reports fails closed (exit 1)!
    let pr_dirty = tmp.path().join("profile-reports-dirty.json");
    let mut dirty_json: Value = serde_json::from_str(&fs::read_to_string(&pr_path).unwrap()).unwrap();
    dirty_json["source_dirty"] = json!(true);
    atomic_write_json(&pr_dirty, &dirty_json).unwrap();
    let (gc_dirty, gout_dirty, gerr_dirty) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "gate",
        "--all-profiles",
        "--profile-reports",
        pr_dirty.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(gc_dirty, ExitCode::GateFailed, "out={gout_dirty}\nerr={gerr_dirty}");
    let g_dirty_val: Value = serde_json::from_str(&gout_dirty).unwrap();
    assert!(g_dirty_val["blockers"]
        .as_array()
        .unwrap()
        .iter()
        .any(|b| b["code"] == "dirty-working-tree"));

    // 8. Review Cycle 1 Finding 8: `--budget-check` without verified telemetry fails closed (exit 2)!
    let (gc_nobud, _, gerr_nobud) = run_args(&[
        "contracts",
        "--root",
        repo_s,
        "gate",
        "--all-profiles",
        "--profile-reports",
        pr_path.to_str().unwrap(),
        "--budget-check",
    ]);
    assert_eq!(gc_nobud, ExitCode::ToolOrIntegrityError, "err={gerr_nobud}");

    // 9. Review Cycle 1 Finding 12: `contracts replay --verify-against-source` rejects symlinked contracts.toml!
    #[cfg(unix)]
    {
        let sym_repo_dir = tmp.path().join("repo-sym-cfg-replay");
        fs::create_dir_all(&sym_repo_dir).unwrap();
        let real_cfg = tmp.path().join("real-cfg.toml");
        fs::write(&real_cfg, "schema_version = 1\n").unwrap();
        symlink(&real_cfg, sym_repo_dir.join("contracts.toml")).unwrap();
        let (rc_sym, _, rerr_sym) = run_args(&[
            "contracts",
            "replay",
            bundle_dir.to_str().unwrap(),
            "--verify-against-source",
            sym_repo_dir.to_str().unwrap(),
        ]);
        assert_eq!(rc_sym, ExitCode::ToolOrIntegrityError, "err={rerr_sym}");
    }
}

#[test]
fn cli_exec_subcommands_matrix_and_verify_fail_closed() {
    // 1. `contracts exec --help` lists all 6 Wave 6 subcommands
    let (code, stdout, _) = run_args(&["contracts", "exec", "--help"]);
    assert_eq!(code, ExitCode::Pass);
    for sub in ["ir", "x86", "conc", "pilot", "verify", "matrix"] {
        assert!(stdout.contains(sub), "exec help missing `{sub}`:\n{stdout}");
    }

    // 2. `contracts exec matrix --eval-only --json` succeeds with CompleteConditional
    let tmp = TempDir::new().unwrap();
    let out_json = tmp.path().join("matrix.json");
    let (mcode, mout, merr) = run_args(&[
        "contracts",
        "--container",
        "never",
        "--output",
        out_json.to_str().unwrap(),
        "exec",
        "matrix",
        "--repo",
        "cpp",
        "--eval-only",
        "--json",
    ]);
    assert_eq!(mcode, ExitCode::Pass, "err={merr}");
    let parsed: Value = serde_json::from_str(&mout).expect("valid matrix JSON");
    assert_eq!(parsed["overall_verdict"], "complete-conditional");
    assert_eq!(parsed["progress"]["discharged_by_safety"], false);
    assert!(out_json.is_file());

    // 3. `contracts exec matrix --eval-only --format markdown` renders markdown
    let (mdcode, mdout, mderr) = run_args(&[
        "contracts",
        "--container",
        "never",
        "--format",
        "markdown",
        "exec",
        "matrix",
        "--repo",
        "rust",
        "--eval-only",
    ]);
    assert_eq!(mdcode, ExitCode::Pass, "err={mderr}");
    assert!(mdout.contains("# Executable Coverage Matrix"));

    // 4. Negative control: promoted #219 boundary in matrix spec exits 1 (GateFailed)
    let mut bad_spec = contracts_exec::matrix::build_canonical_matrix_fixture(
        contracts_exec::matrix::MatrixRepoKind::Cpp,
        true,
    );
    bad_spec.cells[0].claimed_outcome = contracts_schema::ProofStatus::Proved;
    let bad_path = tmp.path().join("bad-matrix.json");
    atomic_write_json(&bad_path, &bad_spec).unwrap();
    let (bcode, bout, _) = run_args(&[
        "contracts",
        "--container",
        "never",
        "exec",
        "matrix",
        "--spec",
        bad_path.to_str().unwrap(),
        "--eval-only",
        "--json",
    ]);
    assert_eq!(bcode, ExitCode::GateFailed);
    let bp: Value = serde_json::from_str(&bout).unwrap();
    assert_eq!(bp["overall_verdict"], "violated");

    // 5. Negative control: `contracts exec verify` rejects malformed/forged receipt with exit 2
    let forged = tmp.path().join("forged-receipt.json");
    fs::write(&forged, r#"{"progress":{"discharged_by_safety":true}}"#).unwrap();
    let cfg_dir = tmp.path().join("cfg-repo");
    fs::create_dir_all(&cfg_dir).unwrap();
    let (ic, _, ie) = run_args(&[
        "contracts",
        "--root",
        cfg_dir.to_str().unwrap(),
        "init",
        "--lang",
        "cpp",
        "--name",
        "demo",
    ]);
    assert_eq!(ic, ExitCode::Pass, "err={ie}");
    let (vcode, _, verr) = run_args(&[
        "contracts",
        "--root",
        cfg_dir.to_str().unwrap(),
        "--container",
        "never",
        "exec",
        "verify",
        "--receipt",
        forged.to_str().unwrap(),
    ]);
    assert_eq!(vcode, ExitCode::ToolOrIntegrityError, "err={verr}");
}

#[test]
fn review1_finding7_exec_container_delegation_forwards_all_flags_and_fails_closed() {
    use clap::Parser;

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("build")).unwrap();
    fs::write(root.join("src/sample.cpp"), "int f() { return 0; }\n").unwrap();
    fs::write(root.join("build/sample.o"), b"obj").unwrap();
    fs::write(root.join("build/clean.json"), "{}").unwrap();
    fs::write(root.join("build/inc.json"), "{}").unwrap();
    fs::write(root.join("build/receipt.json"), "{}").unwrap();

    // 1. `exec ir` forwards --quiet, --output, --source, --pilot
    let parsed_ir = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "--quiet",
        "--output",
        "build/ir-out.json",
        "exec",
        "ir",
        "--pilot",
        "gate",
        "--source",
        "src/sample.cpp",
        "--function",
        "slice_lookup",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Exec(ref eargs) = parsed_ir.command {
        let argv =
            contracts_cli::exec_cmd::build_delegated_exec_args(&parsed_ir, eargs, root).unwrap();
        assert!(argv.contains(&"--quiet".to_string()));
        assert!(argv.contains(&"/workspace/build/ir-out.json".to_string()));
        assert!(argv.contains(&"/workspace/src/sample.cpp".to_string()));
        assert!(argv.contains(&"--pilot".to_string()));
        assert!(argv.contains(&"gate".to_string()));
    } else {
        panic!("expected Exec");
    }

    // 2. `exec x86` forwards --object & --output
    let parsed_x86 = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "--output",
        "build/x86-out.json",
        "exec",
        "x86",
        "--object",
        "build/sample.o",
        "--function",
        "buf_append",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Exec(ref eargs) = parsed_x86.command {
        let argv =
            contracts_cli::exec_cmd::build_delegated_exec_args(&parsed_x86, eargs, root).unwrap();
        assert!(argv.contains(&"/workspace/build/sample.o".to_string()));
        assert!(argv.contains(&"/workspace/build/x86-out.json".to_string()));
    } else {
        panic!("expected Exec");
    }

    // 3. `exec matrix` forwards --spec, --incremental-spec, --eval-only
    let parsed_mat = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "exec",
        "matrix",
        "--spec",
        "build/clean.json",
        "--incremental-spec",
        "build/inc.json",
        "--eval-only",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Exec(ref eargs) = parsed_mat.command {
        let argv =
            contracts_cli::exec_cmd::build_delegated_exec_args(&parsed_mat, eargs, root).unwrap();
        assert!(argv.contains(&"/workspace/build/clean.json".to_string()));
        assert!(argv.contains(&"/workspace/build/inc.json".to_string()));
        assert!(argv.contains(&"--eval-only".to_string()));
    } else {
        panic!("expected Exec");
    }

    // 4. `exec verify` forwards --receipt, --pilot, --expected-profile
    let parsed_ver = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "exec",
        "verify",
        "--receipt",
        "build/receipt.json",
        "--pilot",
        "gate",
        "--expected-profile",
        "c++23-o3",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Exec(ref eargs) = parsed_ver.command {
        let argv =
            contracts_cli::exec_cmd::build_delegated_exec_args(&parsed_ver, eargs, root).unwrap();
        assert!(argv.contains(&"/workspace/build/receipt.json".to_string()));
        assert!(argv.contains(&"gate".to_string()));
        assert!(argv.contains(&"c++23-o3".to_string()));
    } else {
        panic!("expected Exec");
    }

    // 5. Out-of-root --source / --object / --spec MUST FAIL CLOSED (NEVER silently dropped!)
    let outside = TempDir::new().unwrap();
    let outside_src = outside.path().join("outside.cpp");
    fs::write(&outside_src, "int f() { return 0; }\n").unwrap();
    let parsed_bad = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "exec",
        "ir",
        "--source",
        outside_src.to_str().unwrap(),
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Exec(ref eargs) = parsed_bad.command {
        let err = contracts_cli::exec_cmd::build_delegated_exec_args(&parsed_bad, eargs, root)
            .unwrap_err();
        assert!(
            err.contains("outside repository root"),
            "expected fail-closed outside-root error, got: {err}"
        );
    } else {
        panic!("expected Exec");
    }
}

#[test]
fn protocol_cli_distinguishes_counterexamples_and_invalid_models() {
    let dir = TempDir::new().unwrap();
    let root = dir.path().to_str().unwrap();
    let path = dir.path().join("model.json");
    let mut spec: Value =
        serde_json::from_str(include_str!("../../../../examples/protocol/request.json")).unwrap();
    let invoke = |spec: &Value| {
        fs::write(&path, spec.to_string()).unwrap();
        run_args(&["contracts", "--root", root, "protocol", "model.json"])
    };
    let (code, out, _) = invoke(&spec);
    assert_eq!(code, ExitCode::Pass);
    assert_eq!(
        serde_json::from_str::<Value>(&out).unwrap()["scope"],
        "model-only"
    );
    spec["claims"][0]["deadline"] = json!(4);
    assert_eq!(invoke(&spec).0, ExitCode::GateFailed);
    spec["claims"][0]["bogus"] = json!(true);
    assert_eq!(invoke(&spec).0, ExitCode::ToolOrIntegrityError);
    assert_eq!(
        run_args(&["contracts", "--root", root, "protocol", "../model.json"]).0,
        ExitCode::ToolOrIntegrityError
    );
}

#[test]
fn check_includes_explicit_protocol_findings_without_promoting_source() {
    let dir = TempDir::new().unwrap();
    let root = dir.path().to_str().unwrap();
    fs::create_dir(dir.path().join("include")).unwrap();
    let path = dir.path().join("callback.json");
    let mut spec: Value =
        serde_json::from_str(include_str!("../../../../examples/protocol/callback.json")).unwrap();
    let run = |format: &str| {
        run_args(&[
            "contracts",
            "--root",
            root,
            "check",
            "--protocol",
            "callback.json",
            "--format",
            format,
        ])
    };
    fs::write(&path, spec.to_string()).unwrap();
    let (code, out, err) = run("json");
    assert_eq!(code, ExitCode::Pass, "{err}");
    let report: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(report["protocols"]["callback.json"]["scope"], "model-only");
    assert_eq!(report["proof_status"], "unproved");
    spec["claims"][0]["deadline"] = json!(1);
    fs::write(&path, spec.to_string()).unwrap();
    for format in ["json", "human", "markdown", "sarif"] {
        let (code, out, err) = run(format);
        assert_eq!(code, ExitCode::GateFailed, "{err}");
        assert!(
            out.contains("protocol/claim") && out.contains("invoke"),
            "{out}"
        );
    }
}

#[test]
fn exec_x86_forwards_asm_abi_and_verifies_real_compiled_object() {
    use clap::Parser;
    let dir = TempDir::new().unwrap();
    let root = dir.path();

    // 1. Verify `--asm-abi` flag is forwarded cleanly in delegated container argv.
    let parsed = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "--format",
        "json",
        "exec",
        "x86",
        "--object",
        "build/switch.o",
        "--function",
        "ctx_switch",
        "--asm-abi",
        "context-switch",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Exec(ref eargs) = parsed.command {
        let argv =
            contracts_cli::exec_cmd::build_delegated_exec_args(&parsed, eargs, root).unwrap();
        assert!(argv.contains(&"--asm-abi".to_string()));
        assert!(argv.contains(&"context-switch".to_string()));
        assert!(argv.contains(&"/workspace/build/switch.o".to_string()));
    } else {
        panic!("expected Exec");
    }

    // 2. If clang++ is present (container CI / dev), run `contracts exec x86 --asm-abi`
    //    end-to-end against both a valid barrier/context-switch and a 1-instruction mutant.
    let Ok(bin) = contracts_exec::llvm_ir::extract::discover_compiler("clang++") else {
        return;
    };
    let src_path = root.join("cli_asm.cc");
    let obj_path = root.join("cli_asm.o");
    fs::write(
        &src_path,
        r#"
extern "C" {
void ok_barrier() { __asm__ volatile ("mfence" ::: "memory"); }
void bad_barrier() { __asm__ volatile ("nop" ::: "memory"); }
}
"#,
    )
    .unwrap();
    let status = std::process::Command::new(&bin)
        .args([
            "-std=gnu++23",
            "-target",
            "x86_64-unknown-linux-gnu",
            "-O2",
            "-fno-exceptions",
            "-fcf-protection=none",
            "-c",
            "-o",
        ])
        .arg(&obj_path)
        .arg(&src_path)
        .status()
        .unwrap();
    assert!(status.success());

    let root_s = root.to_str().unwrap();
    let obj_s = obj_path.to_str().unwrap();
    let (code, out, err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "exec",
        "x86",
        "--object",
        obj_s,
        "--function",
        "ok_barrier",
        "--asm-abi",
        "barrier",
        "--json",
    ]);
    assert_eq!(code, ExitCode::Pass, "stderr={err}");
    let v: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(v["abi_kind"], "memory-barrier");
    assert_eq!(v["stack_alignment_preserved"], true);
    assert_eq!(v["no_unintended_control_flow_escape"], true);

    let (bad_code, _, bad_err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "exec",
        "x86",
        "--object",
        obj_s,
        "--function",
        "bad_barrier",
        "--asm-abi",
        "barrier",
        "--json",
    ]);
    assert_eq!(bad_code, ExitCode::GateFailed, "expected fail-closed: {bad_err}");
}

#[test]
fn exec_conc_source_coro_lowering_delegation_and_end_to_end() {
    use clap::Parser;
    let dir = TempDir::new().unwrap();
    let root = dir.path();

    // 1. Verify `--source`, `--function`, `--include-dir`, and `--flag` are forwarded in delegated container argv.
    let parsed = contracts_cli::cli::Cli::try_parse_from([
        "contracts",
        "--format",
        "json",
        "exec",
        "conc",
        "--profile",
        "o3",
        "--source",
        "src/coro.cc",
        "--function",
        "my_coro",
        "--include-dir",
        "include",
        "--flag=-fno-exceptions",
    ])
    .unwrap();
    if let contracts_cli::cli::Commands::Exec(ref eargs) = parsed.command {
        let argv =
            contracts_cli::exec_cmd::build_delegated_exec_args(&parsed, eargs, root).unwrap();
        assert!(argv.contains(&"--source".to_string()));
        assert!(argv.contains(&"/workspace/src/coro.cc".to_string()));
        assert!(argv.contains(&"--function".to_string()));
        assert!(argv.contains(&"my_coro".to_string()));
        assert!(argv.contains(&"--include-dir".to_string()));
        assert!(argv.contains(&"/workspace/include".to_string()));
        assert!(argv.contains(&"--flag".to_string()));
        assert!(argv.contains(&"-fno-exceptions".to_string()));
    } else {
        panic!("expected Exec");
    }

    // 2. If clang++ is present (container CI / dev), run `contracts exec conc --source`
    //    end-to-end against a real C++20 coroutine with RAII locals + HALO caller.
    let Ok(_) = contracts_exec::llvm_ir::extract::discover_compiler("clang++") else {
        return;
    };
    let src_path = root.join("cli_coro.cc");
    fs::write(
        &src_path,
        r#"
#include <coroutine>
extern "C" void raii_log(int tag) noexcept;
struct Guard {
    int id;
    explicit Guard(int i) noexcept : id(i) { raii_log(id); }
    ~Guard() noexcept { raii_log(-id); }
};
struct SuspendPure {
    int delta;
    bool await_ready() const noexcept { return false; }
    void await_suspend(std::coroutine_handle<>) const noexcept {}
    int await_resume() const noexcept { return delta; }
};
struct Task {
    struct promise_type {
        int result = 0;
        Task get_return_object() noexcept { return Task{std::coroutine_handle<promise_type>::from_promise(*this)}; }
        std::suspend_always initial_suspend() noexcept { return {}; }
        std::suspend_always final_suspend() noexcept { return {}; }
        void return_value(int v) noexcept { result = v; }
        void unhandled_exception() noexcept {}
    };
    std::coroutine_handle<promise_type> h;
    ~Task() noexcept { if (h) h.destroy(); }
};
Task cli_coro_raii(int x) {
    Guard g1(1);
    int r1 = co_await SuspendPure{x + 1};
    Guard g2(2);
    int r2 = co_await SuspendPure{r1 + 2};
    co_return r1 + r2;
}
"#,
    )
    .unwrap();

    let root_s = root.to_str().unwrap();
    let src_s = src_path.to_str().unwrap();
    let (code, out, err) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "exec",
        "conc",
        "--source",
        src_s,
        "--function",
        "cli_coro_raii",
        "--profile",
        "release",
        "--json",
    ]);
    assert_eq!(code, ExitCode::Pass, "stderr={err}");
    let v: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(v["all_passed"], true);
    assert_eq!(v["opt_profile"], "-O2");
    assert_eq!(v["witnesses"].as_array().unwrap().len(), 1);
    assert_eq!(v["witnesses"][0]["spill_reload_preserved"], true);
    assert_eq!(v["witnesses"][0]["destroy_lifo_order_preserved"], true);
    assert_eq!(v["witnesses"][0]["halo_domination_preserved"], true);
    assert_eq!(v["witnesses"][0]["elf_bindings_verified"], true);

    // Negative CLI control: non-existent function filter fails closed (`GateFailed`)
    let (bad_code, _, _) = run_args(&[
        "contracts",
        "--root",
        root_s,
        "--container",
        "never",
        "exec",
        "conc",
        "--source",
        src_s,
        "--function",
        "nonexistent_coro",
        "--json",
    ]);
    assert_eq!(bad_code, ExitCode::GateFailed);
}

#[test]
fn scalar_validation_uses_project_flags_with_a_relative_root() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path().join("project");
    fs::create_dir(&root).unwrap();
    let (code, _, error) = run_args(&[
        "contracts", "--root", root.to_str().unwrap(), "init", "--lang", "cpp",
        "--build", "cmake", "--name", "sample",
    ]);
    assert_eq!(code, ExitCode::Pass, "{error}");
    let config = root.join("contracts.toml");
    let text = fs::read_to_string(&config).unwrap();
    let config_text = text
        .replace(r#"compile_commands = "build/dev/compile_commands.json""#, r#"target_triple = "aarch64-unknown-linux-gnu""#);
    fs::write(config, config_text).unwrap();
    fs::write(
        root.join("contracts/cpp-project.toml"),
        "[profile_flags]\ncommon = ['-DFEATURE']\n[profile_flags.mode_flags]\ndev = ['-DDEV']\n",
    ).unwrap();
    fs::write(root.join("sample.cc"), r#"int sample(int x) {
#if !defined(FEATURE) || !defined(DEV) || !defined(__aarch64__) || __cplusplus < 202302L
#error Missing project flags
#endif
    return x;
}
"#).unwrap();
    fs::write(root.join("sample.cc.contracts.hpp"), r#"
//@ target sample(int)
//@ bind {"canonical_signature":"int (int)","id":"clang:sample","owner":{"column":5,"file":"sample.cc","line":1,"offset":4},"ownership":"definition","profiles":{"cpp23-dev":{}},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires x >= 0
//@ ensures result == x
//@ throws false
int c_sample(int x);
"#).unwrap();
    fs::write(root.join("spec.md"), "Positive inputs yield positive outputs.").unwrap();
    let inventory = json!({"repository":"demo/project","expectations":[{
        "id":"positive","behavior":"Preserve positivity","profiles":["cpp23-dev"],
        "assumptions":[],"exclusions":[],"evidence":["spec.md"],"trigger":"x > 0",
        "property":"result > 0","require_executable":false,
        "binding":{"kind":"function","source":"sample.cc","sidecar":"sample.cc.contracts.hpp",
                   "target_id":"clang:sample"}
    }]});
    fs::write(root.join("contracts/expectations.json"), inventory.to_string()).unwrap();
    let output = contracts_antt::run_command_isolated(
        Path::new(env!("CARGO_BIN_EXE_contracts")),
        &["--root", "project", "--container", "never", "expectations", "validate"].map(String::from),
        tmp.path(),
        &[],
        false,
        std::time::Duration::from_secs(30),
    )
    .unwrap();
    assert_eq!(output.exit_code, Some(0), "{output:?}");
    let report: Value = serde_json::from_str(&output.stdout).unwrap();
    assert_eq!(report["assessment"]["adequacy"]["non_vacuous"], 1);
    if contracts_antt::AnTTRunner::discover().is_err() {
        return;
    }
    let receipt = tmp.path().join("receipt.json");
    let run = |replay| {
        let mut args = vec!["contracts","--root",root.to_str().unwrap(),"--container","never",
                            "expectations","mutate","--all-profiles"];
        if replay {args.extend(["--replay",receipt.to_str().unwrap()]);}
        run_args(&args)
    };
    let (code, output, err) = run(false);
    assert_eq!(code,ExitCode::Pass,"{output} {err}");
    let mut report: Value = serde_json::from_str(&output).unwrap();
    let assessment = &mut report["assessment"];
    assert_eq!(assessment["adequacy"]["required_mutations"],1);
    assert_eq!(assessment["adequacy"]["detected_mutations"],1);
    let evidence = &mut assessment["results"][0]["profiles"]["cpp23-dev"];
    assert!(evidence["expectation"]["dual_kernel"].is_object());
    assert_eq!(evidence["mutations"][0]["outcome"],"detected");
    fs::write(&receipt,&output).unwrap();
    assert_eq!(run(true).0,ExitCode::Pass);
    evidence["mutations"][0]["offset"]=json!(0);
    fs::write(&receipt,report.to_string()).unwrap();
    assert_eq!(run(true).0,ExitCode::ToolOrIntegrityError);
}

#[test]
fn replay_requires_the_same_profile_scope_and_complete_inventory() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path().to_str().unwrap();
    let (code, _, err) = run_args(&[
        "contracts", "--root", root, "init", "--lang", "cpp", "--build", "cmake", "--name", "test",
    ]);
    assert_eq!(code, ExitCode::Pass, "{err}");
    let path = tmp.path().join("contracts/expectations.json");
    let inventory = json!({"repository":"demo/project","expectations":[{
        "id":"retain","behavior":"preserve flag","profiles":["cpp23-dev"],
        "evidence":["intent.md"],"assumptions":[],"exclusions":[],
        "trigger":"flag","property":"after","require_executable":false,
        "binding":{"kind":"transition","operations":["step"],"fairness":[],
                   "variables":{"flag":"bool","after":"bool"}}
    }]});
    fs::write(tmp.path().join("intent.md"), "preserve flag").unwrap();
    fs::write(path, inventory.to_string()).unwrap();
    let check = |extra: &[&str]| {
        let mut args = vec!["contracts", "--root", root, "expectations", "validate"];
        args.extend_from_slice(extra);
        run_args(&args)
    };
    let (code, report, err) = check(&["--all-profiles"]);
    assert_eq!(code, ExitCode::Pass, "{err} {report}");
    let receipt = tmp.path().join("receipt.json");
    fs::write(&receipt, &report).unwrap();
    let replay = ["--all-profiles", "--replay", receipt.to_str().unwrap()];
    assert_eq!(check(&replay).0, ExitCode::Pass);
    let mut table_replay = replay.to_vec();
    table_replay.extend(["--format", "table"]);
    let (code, table, err) = check(&table_replay);
    assert_eq!(code, ExitCode::Pass, "{err}");
    assert!(table.contains("retain    cpp23-dev"));
    assert!(table.contains("retain    validated    approval=not-checked"));
    let (code, _, err) = check(&["--review-pr", "1"]);
    assert_eq!(code, ExitCode::ToolOrIntegrityError);
    assert!(err.contains("--review-pr requires expectations inventory"));
    let (code, out, err) = run_args(&["contracts", "--root", root, "expectations", "inventory"]);
    assert_eq!(code, ExitCode::Pass, "{err}");
    let inventory: Value = serde_json::from_str(&out).unwrap();
    assert!(inventory.get("review_pr").is_none());
    let status = &inventory["assessment"]["results"][0]["lifecycle"];
    assert_eq!(status["state"], "formalized");
    assert_eq!(status["validation"], "not-checked");
    assert_eq!(check(&replay[1..]).0, ExitCode::ToolOrIntegrityError);
    fs::write(&receipt, report.replacen('{', r#"{"stage":"Validate","#, 1)).unwrap();
    assert_eq!(check(&replay).0, ExitCode::ToolOrIntegrityError);
    fs::write(&receipt, report).unwrap();
    let cfg = tmp.path().join("contracts.toml");
    let mut text = fs::read_to_string(&cfg).unwrap();
    text.push_str("\n[profiles.extra]\nmode = 'dev'\n");
    fs::write(cfg, text).unwrap();
    let (code, table, _) = check(&["--all-profiles", "--format", "table"]);
    assert_eq!(code, ExitCode::GateFailed);
    assert!(table.contains("no expectations cover profile extra"));
    assert_eq!(check(&replay).0, ExitCode::ToolOrIntegrityError);
}

#[test]
fn receiver_campaign_reextracts_shifted_siblings_and_replays_checked_observations() {
    if contracts_antt::AnTTRunner::discover().is_err() {
        assert!(std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none());
        return;
    }
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    let name = root.to_str().unwrap();
    assert_eq!(
        run_args(&[
            "contracts",
            "--root",
            name,
            "init",
            "--lang",
            "cpp",
            "--build",
            "cmake",
            "--name",
            "bit"
        ])
        .0,
        ExitCode::Pass
    );
    let source = "struct Bit {\n  bool on = false;\n  bool set() noexcept { on=!on; return on; }\n  bool get() const noexcept { return on; }\n};\n";
    fs::write(root.join("bit.cc"), source).unwrap();
    fs::write(root.join("bit.cc.contracts.hpp"),r#"
//@ target Bit::set()
//@ bind {"canonical_signature":"bool () noexcept","id":"clang:set","owner":{"column":8,"file":"bit.cc","line":3,"offset":39},"ownership":"definition","profiles":{"cpp23-dev":{}},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires true
//@ invariant true
//@ ensures (next_on == !on) && (returned == next_on)
//@ throws false
//@ modifies on
bool c_set() noexcept;

//@ target Bit::get()
//@ bind {"canonical_signature":"bool () const noexcept","id":"clang:get","owner":{"column":8,"file":"bit.cc","line":4,"offset":84},"ownership":"definition","profiles":{"cpp23-dev":{}},"qualifiers":{"const":true,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ requires true
//@ invariant true
//@ ensures returned == on
//@ throws false
//@ modifies nothing
bool c_get() noexcept;
"#).unwrap();
    fs::write(
        root.join("spec.md"),
        "Both operations must report the resulting value.",
    )
    .unwrap();
    let mut inventory = json!({"repository":"demo/project","expectations":[{
        "id":"report","behavior":"Report the resulting value","profiles":["cpp23-dev"],
        "assumptions":[],"exclusions":[],"evidence":["spec.md"],"trigger":"true",
        "property":"returned == next_on","require_executable":false,
        "binding":{"kind":"transition","variables":{"on":"bool","next_on":"bool","returned":"bool"},
            "operations":["toggle","read"],"fairness":[],
            "implementation":{"record":"Bit","source":"bit.cc","sidecar":"bit.cc.contracts.hpp","methods":{
                "toggle":{"target_id":"clang:set","signature":"bool () noexcept","symbol":"_ZN3Bit3setEv"},
                "read":{"target_id":"clang:get","signature":"bool () const noexcept","symbol":"_ZNK3Bit3getEv"}
            }}}
    }]});
    let manifest = root.join("contracts/expectations.json");
    fs::write(&manifest, inventory.to_string()).unwrap();
    let receipt = root.join("run.json");
    let run = |replay| {
        let mut args = vec![
            "contracts",
            "--root",
            name,
            "--container",
            "never",
            "expectations",
            "mutate",
            "--all-profiles",
        ];
        if replay {
            args.extend(["--replay", receipt.to_str().unwrap()]);
        }
        run_args(&args)
    };
    let (code, output, error) = run(false);
    assert_eq!(code, ExitCode::GateFailed, "{error}");
    let mut report: Value = serde_json::from_str(&output).unwrap();
    let check = &mut report["assessment"];
    assert_eq!(check["adequacy"]["source_proved"], 1, "{}", check["gaps"]);
    assert_eq!(check["adequacy"]["implication_proved"], 1);
    assert_eq!(check["adequacy"]["required_mutations"], 3);
    assert_eq!(check["adequacy"]["detected_mutations"], 2);
    let proof = &mut check["results"][0]["profiles"]["cpp23-dev"];
    assert_eq!(proof["safety"]["steps"].as_array().unwrap().len(), 4);
    let edits = proof["mutations"].as_array_mut().unwrap();
    let removed = edits
        .iter()
        .find(|m| m["operator"] == "delete-assignment")
        .unwrap();
    assert_eq!(removed["outcome"], "survived");
    assert!(removed["evidence"]["peers"]["_ZNK3Bit3getEv"].is_object());
    let changed = edits
        .iter_mut()
        .find(|m| m["outcome"] == "detected")
        .unwrap();
    let result = &mut changed["evidence"]["result"];
    assert_eq!(result["kernel"]["dual_kernel"]["terminal_passed"], true);
    assert!(result["violation"].is_number());
    result["violation"] = json!(999);
    fs::write(&receipt, report.to_string()).unwrap();
    assert_eq!(run(true).0, ExitCode::ToolOrIntegrityError);
    assert_eq!(fs::read_to_string(root.join("bit.cc")).unwrap(), source);

    // A missing method must block closure even if the remaining method is correct.
    let binding = &mut inventory["expectations"][0]["binding"];
    binding["operations"] = json!(["read"]);
    binding["implementation"]["methods"]
        .as_object_mut()
        .unwrap()
        .remove("toggle");
    fs::write(&manifest, inventory.to_string()).unwrap();
    let (code, output, _) = run(false);
    assert_eq!(code, ExitCode::GateFailed);
    let assessment = &serde_json::from_str::<Value>(&output).unwrap()["assessment"];
    assert_eq!(assessment["adequacy"]["source_proved"], 0);
    assert_eq!(assessment["adequacy"]["detected_mutations"], 0);
}
