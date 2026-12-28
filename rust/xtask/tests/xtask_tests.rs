//! Comprehensive positive and negative control tests for `xtask`.

use contracts_schema::ExitCode;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use xtask::ci::{build_ci_plan, CiLane, ProofSelection, RuntimeChoice};
use xtask::proof_resources::{
    evaluate_resources, parse_meminfo, CgroupRecord, ResourceScope, GIB,
};
use xtask::toolchain::{
    compute_build_digest, scan_workflows_dir, validate_immutable_image_ref,
    ACCEPTED_MANIFEST_DIGEST, DEFAULT_DESTINATION,
};
use xtask::{guard_no_forbidden_flags, run_with_io, scan_text_for_forbidden_flags};

fn repo_root() -> PathBuf {
    // rust/xtask -> rust -> repo root
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("rust/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn run_args(args: &[&str]) -> (ExitCode, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(args.iter().copied(), &mut out, &mut err);
    (
        code,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    )
}

#[test]
fn forbidden_flags_rejected_fail_closed() {
    for bad in [
        vec!["--allow-axioms".to_string()],
        vec!["--allow-holes".to_string()],
        vec!["--allow-axioms=true".to_string()],
        vec!["--ALLOW-HOLES=1".to_string()],
        vec!["foo\0bar".to_string()],
    ] {
        assert!(
            guard_no_forbidden_flags(&bad).is_err(),
            "expected forbidden args {bad:?} to fail closed"
        );
    }

    assert!(guard_no_forbidden_flags(&["verify".to_string(), "--suite".to_string()]).is_ok());
    assert!(scan_text_for_forbidden_flags("cargo test --allow-axioms", "workflow.yml").is_err());
    assert!(scan_text_for_forbidden_flags("contracts verify --allow-holes", "Dockerfile").is_err());
    assert!(scan_text_for_forbidden_flags("cargo test --workspace", "workflow.yml").is_ok());

    // CLI top-level guard rejects forbidden flags before dispatch with exit 2.
    let (code, _out, err) = run_args(&["xtask", "ci", "source", "--allow-axioms"]);
    assert_eq!(code, ExitCode::ToolOrIntegrityError);
    assert!(err.contains("--allow-axioms"));

    let (code2, _out2, err2) = run_args(&["xtask", "toolchain", "check", "--allow-holes"]);
    assert_eq!(code2, ExitCode::ToolOrIntegrityError);
    assert!(err2.contains("--allow-holes"));
}

#[test]
fn proof_resources_meminfo_and_threshold_positive_and_negative() {
    let valid_meminfo = "MemTotal:       33554432 kB\nMemFree:         8388608 kB\nMemAvailable:   20971520 kB\nSwapTotal:             0 kB\n";
    let parsed = parse_meminfo(valid_meminfo).expect("valid meminfo");
    assert_eq!(parsed["MemTotal"], 33554432 * 1024);
    assert_eq!(parsed["MemAvailable"], 20971520 * 1024);

    assert!(parse_meminfo("MemTotal: 1024 kB\n").is_err());
    assert!(parse_meminfo("MemTotal: notanumber kB\nMemAvailable: 1024 kB\n").is_err());

    // Host pass: 16 GiB available, 4 CPUs, 60 GiB free disk, uncapped cgroup.
    let uncapped = vec![CgroupRecord {
        path: "/sys/fs/cgroup".to_string(),
        memory_max: Some("max".to_string()),
        memory_current: Some("1048576".to_string()),
        memory_peak: None,
        memory_events: None,
        cpu_max: Some("max 100000".to_string()),
    }];
    let ok = evaluate_resources(16 * GIB, 4, &uncapped, ResourceScope::Host, Some(60 * GIB))
        .expect("host evaluation");
    assert!(ok.failures.is_empty(), "unexpected failures: {:?}", ok.failures);
    assert_eq!(ok.effective_cpus, 4.0);
    assert_eq!(ok.effective_available_bytes, 16 * GIB);

    // Host negative controls: low CPU, low memory, low disk.
    let low_cpu = evaluate_resources(16 * GIB, 1, &uncapped, ResourceScope::Host, Some(60 * GIB))
        .expect("low cpu eval");
    assert!(low_cpu.failures.iter().any(|f| f.contains("2 effective CPUs")));

    let low_mem = evaluate_resources(12 * GIB, 4, &uncapped, ResourceScope::Host, Some(60 * GIB))
        .expect("low mem eval");
    assert!(low_mem.failures.iter().any(|f| f.contains("12 GiB available memory")));

    let low_disk = evaluate_resources(16 * GIB, 4, &uncapped, ResourceScope::Host, Some(49 * GIB))
        .expect("low disk eval");
    assert!(low_disk.failures.iter().any(|f| f.contains("50 GiB free")));

    // Container pass: explicit 12 GiB memory.max, 2.5 CPU quota.
    let container_ok_groups = vec![CgroupRecord {
        path: "/sys/fs/cgroup/proof".to_string(),
        memory_max: Some((12 * GIB).to_string()),
        memory_current: Some(GIB.to_string()),
        memory_peak: None,
        memory_events: None,
        cpu_max: Some("250000 100000".to_string()),
    }];
    let container_ok = evaluate_resources(
        32 * GIB,
        8,
        &container_ok_groups,
        ResourceScope::Container,
        None,
    )
    .expect("container pass");
    assert!(container_ok.failures.is_empty());
    assert_eq!(container_ok.effective_cpus, 2.5);
    assert_eq!(container_ok.effective_memory_limit_bytes, Some(12 * GIB));

    // Container negative control: uncapped memory.max ("max") fails closed!
    let container_uncapped =
        evaluate_resources(32 * GIB, 8, &uncapped, ResourceScope::Container, None)
            .expect("container uncapped");
    assert!(container_uncapped
        .failures
        .iter()
        .any(|f| f.contains("explicit effective cgroup memory limit")));

    // Container negative control: cgroup cpu.max throttling below 2 CPUs fails closed!
    let throttled = vec![CgroupRecord {
        path: "/sys/fs/cgroup/proof".to_string(),
        memory_max: Some((12 * GIB).to_string()),
        memory_current: Some("0".to_string()),
        memory_peak: None,
        memory_events: None,
        cpu_max: Some("100000 100000".to_string()),
    }];
    let container_throttled =
        evaluate_resources(32 * GIB, 8, &throttled, ResourceScope::Container, None)
            .expect("container throttled");
    assert!(container_throttled
        .failures
        .iter()
        .any(|f| f.contains("2 effective CPUs")));
}

#[test]
fn proof_resources_rejects_symlink_and_traversal_output() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let real_target = tmp.path().join("real.json");
    fs::write(&real_target, "original").expect("write real");
    let link_path = tmp.path().join("link.json");
    symlink(&real_target, &link_path).expect("symlink");

    let link_str = link_path.display().to_string();
    let (code, _out, err) = run_args(&["xtask", "proof-resources", "host", "--output", &link_str]);
    assert_eq!(code, ExitCode::ToolOrIntegrityError);
    assert!(err.to_lowercase().contains("symlink"));
    // Must not overwrite target!
    assert_eq!(fs::read_to_string(&real_target).unwrap(), "original");

    let traversal = format!("{}/../escape.json", tmp.path().display());
    let (code2, _out2, err2) =
        run_args(&["xtask", "proof-resources", "host", "--output", &traversal]);
    assert_eq!(code2, ExitCode::ToolOrIntegrityError);
    assert!(err2.contains(".."));
}

#[test]
fn proof_resources_live_host_writes_canonical_receipt() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let out_path = tmp.path().join("host-resources.json");
    let out_str = out_path.display().to_string();
    let disk_str = tmp.path().display().to_string();

    let (code, _out, _err) = run_args(&[
        "xtask",
        "proof-resources",
        "host",
        "--disk-path",
        &disk_str,
        "--output",
        &out_str,
    ]);
    // On real host: either 0 (passes all thresholds) or 1 (honest threshold failure, e.g. disk < 50 GiB).
    // Never 2 (tool error)!
    assert!(
        code == ExitCode::Pass || code == ExitCode::GateFailed,
        "unexpected tool error: code={code:?}"
    );
    let raw = fs::read_to_string(&out_path).expect("receipt written");
    let json: serde_json::Value = serde_json::from_str(&raw).expect("valid JSON");
    assert_eq!(json["schema_version"], 1);
    assert_eq!(json["kind"], "proof-resource-preflight");
    assert_eq!(json["scope"], "host");
    assert!(json["kernel_release"].as_str().is_some_and(|s| !s.is_empty()));
    assert!(json["host_memory"]["MemTotal"].as_u64().unwrap_or(0) > 0);
    assert!(json["disk"]["directory"].as_str().is_some());
}

#[test]
fn toolchain_immutable_image_validation_positive_and_negative() {
    let good = format!("{DEFAULT_DESTINATION}@{ACCEPTED_MANIFEST_DIGEST}");
    assert!(validate_immutable_image_ref(&good).is_ok());

    for bad in [
        "ghcr.io/dkropachev/cpp-contracts-toolchain:latest",
        "ghcr.io/dkropachev/cpp-contracts-toolchain",
        "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:1234",
        "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837B23221169FBFFD84C8C29ADF4EC374090E17B3DD61E51107CFE8E29FF8C9E",
        "--privileged@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e",
        "ghcr.io/dkropachev/repo @sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e",
    ] {
        assert!(
            validate_immutable_image_ref(bad).is_err(),
            "expected image `{bad}` to be rejected"
        );
    }
}

#[test]
fn toolchain_check_positive_and_negative_controls() {
    let root = repo_root();
    let lock = root.join("environment/toolchain.lock.json");
    let workflows = root.join(".github/workflows");
    let tmp = tempfile::tempdir().expect("tempdir");
    let receipt = tmp.path().join("check.json");
    let accepted_image = format!("{DEFAULT_DESTINATION}@{ACCEPTED_MANIFEST_DIGEST}");

    let (code, stdout, stderr) = run_args(&[
        "xtask",
        "toolchain",
        "check",
        "--lock",
        &lock.display().to_string(),
        "--image",
        &accepted_image,
        "--strict-accepted",
        "--check-workflows",
        &workflows.display().to_string(),
        "--output",
        &receipt.display().to_string(),
    ]);
    assert_eq!(code, ExitCode::Pass, "stderr: {stderr}");
    let val: serde_json::Value = serde_json::from_str(&stdout).expect("valid json");
    assert_eq!(val["status"], "verified");
    assert_eq!(val["forbidden_flags_checked"], true);
    assert!(receipt.is_file());

    // Negative control 1: wrong digest under --strict-accepted -> exit 1 (CheckFailed).
    let wrong_img = format!(
        "{DEFAULT_DESTINATION}@sha256:{}",
        "0".repeat(64)
    );
    let (code_wrong, _out, _err) = run_args(&[
        "xtask",
        "toolchain",
        "check",
        "--lock",
        &lock.display().to_string(),
        "--image",
        &wrong_img,
        "--strict-accepted",
    ]);
    assert_eq!(code_wrong, ExitCode::GateFailed);

    // Negative control 2: mutable :latest image tag -> exit 2 (IntegrityOrTool).
    let (code_mut, _out, err_mut) = run_args(&[
        "xtask",
        "toolchain",
        "check",
        "--lock",
        &lock.display().to_string(),
        "--image",
        "ghcr.io/dkropachev/cpp-contracts-toolchain:latest",
    ]);
    assert_eq!(code_mut, ExitCode::ToolOrIntegrityError);
    assert!(err_mut.contains("@sha256"));

    // Negative control 3: workflow containing --allow-axioms -> exit 2.
    let bad_wf_dir = tmp.path().join("bad-workflows");
    fs::create_dir_all(&bad_wf_dir).unwrap();
    fs::write(
        bad_wf_dir.join("evil.yml"),
        "name: evil\njobs:\n  test:\n    steps:\n      - run: contracts verify --allow-axioms\n",
    )
    .unwrap();
    assert!(scan_workflows_dir(&bad_wf_dir).is_err());

    // Negative control 4: symlinked lockfile -> exit 2.
    let link_lock = tmp.path().join("lock-link.json");
    symlink(&lock, &link_lock).unwrap();
    let (code_link, _out, _err) = run_args(&[
        "xtask",
        "toolchain",
        "check",
        "--lock",
        &link_lock.display().to_string(),
    ]);
    assert_eq!(code_link, ExitCode::ToolOrIntegrityError);
}

#[test]
fn toolchain_publish_dry_run_and_identity_positive_and_negative() {
    let root = repo_root();
    let lock = root.join("environment/toolchain.lock.json");
    let dockerfile = root.join("environment/Dockerfile");
    let tmp = tempfile::tempdir().expect("tempdir");
    let out_receipt = tmp.path().join("publish.json");

    let (code, stdout, stderr) = run_args(&[
        "xtask",
        "toolchain",
        "publish",
        "--dry-run",
        "--lock",
        &lock.display().to_string(),
        "--dockerfile",
        &dockerfile.display().to_string(),
        "--output",
        &out_receipt.display().to_string(),
    ]);
    assert_eq!(code, ExitCode::Pass, "stderr: {stderr}");
    let val: serde_json::Value = serde_json::from_str(&stdout).expect("json");
    assert_eq!(val["mode"], "dry-run");
    assert_eq!(val["status"], "planned");
    let expected_digest =
        compute_build_digest(&fs::read(&lock).unwrap(), &fs::read(&dockerfile).unwrap());
    assert_eq!(val["build_digest"], expected_digest);
    assert_eq!(
        val["local_tag"],
        format!("cpp-contracts-toolchain:{}", &expected_digest[..16])
    );

    // Identity subcommand matches the exact same digest.
    let (id_code, id_out, id_err) = run_args(&[
        "xtask",
        "toolchain",
        "identity",
        "--lock",
        &lock.display().to_string(),
        "--dockerfile",
        &dockerfile.display().to_string(),
    ]);
    assert_eq!(id_code, ExitCode::Pass, "stderr: {id_err}");
    let id_val: serde_json::Value = serde_json::from_str(&id_out).expect("json");
    assert_eq!(id_val["build_digest"], expected_digest);

    // Negative control: neither --dry-run nor --push -> exit 2.
    let (no_mode_code, _, _) = run_args(&["xtask", "toolchain", "publish"]);
    assert_eq!(no_mode_code, ExitCode::ToolOrIntegrityError);

    // Negative control: both --dry-run and --push -> exit 2.
    let (both_mode_code, _, _) =
        run_args(&["xtask", "toolchain", "publish", "--dry-run", "--push"]);
    assert_eq!(both_mode_code, ExitCode::ToolOrIntegrityError);

    // Negative control: Dockerfile containing --allow-holes -> exit 2.
    let evil_df = tmp.path().join("Dockerfile");
    fs::write(&evil_df, "FROM scratch\nRUN contracts verify --allow-holes\n").unwrap();
    let (evil_code, _, err_evil) = run_args(&[
        "xtask",
        "toolchain",
        "publish",
        "--dry-run",
        "--lock",
        &lock.display().to_string(),
        "--dockerfile",
        &evil_df.display().to_string(),
    ]);
    assert_eq!(evil_code, ExitCode::ToolOrIntegrityError);
    assert!(err_evil.contains("--allow-holes"));
}

#[test]
fn ci_plan_dry_run_all_lanes_and_negative_controls() {
    let root = repo_root();
    let tmp = tempfile::tempdir().expect("tempdir");
    let accepted_image = format!("{DEFAULT_DESTINATION}@{ACCEPTED_MANIFEST_DIGEST}");

    for lane in ["source", "rust", "proof", "all"] {
        let out_dir = tmp.path().join(lane);
        let (code, stdout, stderr) = run_args(&[
            "xtask",
            "ci",
            lane,
            "--root",
            &root.display().to_string(),
            "--output",
            &out_dir.display().to_string(),
            "--image",
            &accepted_image,
            "--require-real-tools",
            "--dry-run",
        ]);
        assert_eq!(code, ExitCode::Pass, "lane {lane} stderr: {stderr}");
        let val: serde_json::Value = serde_json::from_str(&stdout).expect("json");
        assert_eq!(val["kind"], "xtask-ci-report");
        assert_eq!(val["status"], "planned");
        assert_eq!(val["progress_discharged_by_safety"], false);
        assert!(out_dir.join("ci-report.json").is_file());

        // Verify zero python3 and zero forbidden flags in any planned command.
        for step in val["steps"].as_array().expect("steps array") {
            let cmd = step["command"].as_array().expect("command array");
            for tok in cmd {
                let s = tok.as_str().unwrap_or("");
                assert!(!s.contains("python3"), "unexpected python3 in CI step: {s}");
                assert!(!s.contains("--allow-axioms"));
                assert!(!s.contains("--allow-holes"));
            }
        }
    }

    // Verify every proof shard produces non-empty native steps.
    for shard in [
        ProofSelection::Bounded,
        ProofSelection::CliPositive,
        ProofSelection::ClosedCalls,
        ProofSelection::CliViolation,
        ProofSelection::SourceFreshness,
        ProofSelection::Codegen,
        ProofSelection::ToolFreshness,
        ProofSelection::PreservationExceptional,
    ] {
        let steps = build_ci_plan(
            CiLane::Proof,
            shard,
            &root,
            Some(&accepted_image),
            RuntimeChoice::Docker,
            true,
            true,
        )
        .expect("plan shard");
        assert!(!steps.is_empty(), "empty steps for shard {shard:?}");
    }

    // Negative control: mutable image tag fails closed with exit 2.
    let (bad_img_code, _, _) = run_args(&[
        "xtask",
        "ci",
        "proof",
        "--root",
        &root.display().to_string(),
        "--output",
        &tmp.path().join("bad-img").display().to_string(),
        "--image",
        "ghcr.io/dkropachev/cpp-contracts-toolchain:latest",
        "--dry-run",
    ]);
    assert_eq!(bad_img_code, ExitCode::ToolOrIntegrityError);

    // Negative control: symlinked output directory fails closed with exit 2.
    let real_out = tmp.path().join("real-out");
    fs::create_dir_all(&real_out).unwrap();
    let link_out = tmp.path().join("link-out");
    symlink(&real_out, &link_out).unwrap();
    let (link_code, _, _) = run_args(&[
        "xtask",
        "ci",
        "source",
        "--root",
        &root.display().to_string(),
        "--output",
        &link_out.display().to_string(),
        "--dry-run",
    ]);
    assert_eq!(link_code, ExitCode::ToolOrIntegrityError);
}

#[test]
fn measure_downstream_execution_telemetry_and_negative_controls() {
    let tmp = tempfile::tempdir().expect("tempdir");

    // Create a minimal synthetic C++ downstream repo with a fast passing build script.
    let cpp_repo = tmp.path().join("cpp-ok");
    fs::create_dir_all(cpp_repo.join("scripts")).unwrap();
    fs::write(
        cpp_repo.join("scripts/build_and_test.sh"),
        "#!/usr/bin/env bash\nset -euo pipefail\necho ok > \"$BUILD_DIR/marker\"\n",
    )
    .unwrap();
    let cache_json = tmp.path().join("cache.json");
    fs::write(
        &cache_json,
        r#"{"incremental":{"cache_hits":9,"cache_misses":1}}"#,
    )
    .unwrap();
    let report_path = tmp.path().join("downstream-ok.json");

    let (code, stdout, stderr) = run_args(&[
        "xtask",
        "measure-downstream",
        "--repo",
        &cpp_repo.display().to_string(),
        "--iterations",
        "2",
        "--cache-report",
        &cache_json.display().to_string(),
        "--output",
        &report_path.display().to_string(),
    ]);
    assert_eq!(code, ExitCode::Pass, "stderr: {stderr}");
    let val: serde_json::Value = serde_json::from_str(&stdout).expect("json");
    assert_eq!(val["kind"], "downstream-ci-measurements");
    assert_eq!(val["language"], "cpp");
    assert_eq!(val["status"], "passed");
    assert_eq!(val["phases"].as_array().unwrap().len(), 3);
    assert_eq!(val["cache_telemetry"]["cache_hits"], 9);
    assert_eq!(val["cache_telemetry"]["cache_misses"], 1);
    assert_eq!(val["cache_telemetry"]["total_targets"], 10);
    assert!((val["cache_telemetry"]["hit_rate"].as_f64().unwrap() - 0.9).abs() < 1e-9);
    assert!(report_path.is_file());

    // Negative control 1: failing build script exits 1 (CheckFailed).
    let cpp_fail = tmp.path().join("cpp-fail");
    fs::create_dir_all(cpp_fail.join("scripts")).unwrap();
    fs::write(cpp_fail.join("scripts/build_and_test.sh"), "#!/usr/bin/env bash\nexit 1\n")
        .unwrap();
    let fail_report = tmp.path().join("downstream-fail.json");
    let (fail_code, _, _) = run_args(&[
        "xtask",
        "measure-downstream",
        "--repo",
        &cpp_fail.display().to_string(),
        "--output",
        &fail_report.display().to_string(),
    ]);
    assert_eq!(fail_code, ExitCode::GateFailed);
    let fail_val: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&fail_report).unwrap()).unwrap();
    assert_eq!(fail_val["status"], "failed");

    // Negative control 2: --iterations 0 fails closed with exit 2.
    let (iter0_code, _, _) = run_args(&[
        "xtask",
        "measure-downstream",
        "--repo",
        &cpp_repo.display().to_string(),
        "--iterations",
        "0",
    ]);
    assert_eq!(iter0_code, ExitCode::ToolOrIntegrityError);

    // Negative control 3: symlinked --repo fails closed with exit 2.
    let link_repo = tmp.path().join("link-repo");
    symlink(&cpp_repo, &link_repo).unwrap();
    let (link_code, _, _) = run_args(&[
        "xtask",
        "measure-downstream",
        "--repo",
        &link_repo.display().to_string(),
        "--dry-run",
    ]);
    assert_eq!(link_code, ExitCode::ToolOrIntegrityError);

    // Negative control 4: empty repo with undetectable language fails closed with exit 2.
    let empty_repo = tmp.path().join("empty");
    fs::create_dir_all(&empty_repo).unwrap();
    let (empty_code, _, _) = run_args(&[
        "xtask",
        "measure-downstream",
        "--repo",
        &empty_repo.display().to_string(),
        "--dry-run",
    ]);
    assert_eq!(empty_code, ExitCode::ToolOrIntegrityError);
}
