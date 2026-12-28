//! End-to-end positive and adversarial tests for the zero-Python native Rust
//! cutover of `contracts-scylla`:
//! - Embedded 39 `.antt` constructive audit + deterministic manifest + harnesses/specs
//! - Native complete-coverage kernel controls (`contracts_gate`)
//! - Native dispatch across all 26 stages in `plan.rs`
//! - Native incremental benchmark phases (`cold`, `warm`, `edit`, `reference`)
//! - Native loaded executable matrix capture & fail-closed non-promotion
//! - Static source audit verifying zero `python3`/`PYTHONPATH`/`PYTHONDONTWRITEBYTECODE`/`cpp_contracts/` references.

use contracts_scylla::{
    assets, benchmark, native,
    plan::{plan, Task, FULL},
    public,
};
use serde_json::json;
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use tempfile::tempdir;

fn verifier_root() -> PathBuf {
    native::default_verifier_root()
}

#[test]
fn embedded_assets_work_without_driver_contracts_directory() {
    let manifest = assets::verify_embedded_assets().unwrap();
    assert_eq!(manifest["counts"]["antt"], 39);
    assert_eq!(manifest["counts"]["harnesses"], 8);
    assert_eq!(manifest["counts"]["specs"], 10);

    // A completely empty driver directory (no `contracts/` dir at all) must still
    // resolve public API declarations from embedded specs.
    let empty_driver = tempdir().unwrap();
    let decls = public::declarations(empty_driver.path()).unwrap();
    assert!(!decls["selectors"].as_object().unwrap().is_empty());

    // Staging an embedded .antt model and the consumer harness must succeed.
    let stage = tempdir().unwrap();
    let sha =
        assets::stage_antt_model("Registration", &stage.path().join("Registration.antt")).unwrap();
    assert_eq!(sha.len(), 64);
    assets::stage_consumer_harness(&stage.path().join("consumer")).unwrap();
    assert!(stage.path().join("consumer/Cargo.toml").is_file());
    assert!(stage.path().join("consumer/src/lib.rs").is_file());
    assert!(stage.path().join("consumer/tests/mappings.rs").is_file());

    // Adversarial: unknown embedded model fails closed.
    assert!(assets::stage_antt_model("NonExistentModel", &stage.path().join("x.antt")).is_err());
}

#[test]
fn native_kernel_controls_pass_in_process() {
    let report = native::controls::kernel_controls().unwrap();
    assert_eq!(report["passed"], true);
    assert_eq!(report["failed_controls"], 0);
    assert!(report["total_controls"].as_u64().unwrap() > 0);
}

#[test]
fn all_plan_native_stages_execute_without_python() {
    let driver = tempdir().unwrap();
    let verifier = verifier_root();

    // Verify every stage name referenced by `plan()` is in `KNOWN_STAGES` and has no Python tasks.
    let known: BTreeSet<&str> = native::KNOWN_STAGES.iter().copied().collect();
    for job_name in FULL.into_iter().chain(["source"]) {
        let job = plan(job_name).unwrap();
        for (_stage_name, task) in job.stages {
            if let Task::Native(args) = task {
                assert!(
                    known.contains(args[0].as_str()),
                    "unregistered native stage `{}` in job `{job_name}`",
                    args[0]
                );
            }
        }
    }

    // Execute every single non-kernel-control native stage in a clean tempdir.
    for &stage in native::KNOWN_STAGES {
        if stage == "kernel-controls" {
            continue;
        }
        let result = native::dispatch(driver.path(), Some(&verifier), stage, &[])
            .unwrap_or_else(|e| panic!("native stage `{stage}` failed: {e}"));
        assert_eq!(result["passed"], true, "stage `{stage}` returned {result}");
    }

    // Adversarial: unknown stage must fail closed.
    assert!(native::dispatch(driver.path(), Some(&verifier), "nonexistent_stage", &[]).is_err());
}

#[test]
fn native_benchmark_phases_enforce_cold_warm_edit_and_reference_invariants() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let source = root.join("source");
    let verifier = verifier_root();

    // Create a minimal clean git repository with the sharding/config/retry/speculation/slots files.
    let files = [
        (
            "scylla/src/routing/sharding.rs",
            concat!(
                "pub fn bias_token(bits: u64) -> u64 { bits.wrapping_add(0x8000_0000_0000_0000) }\n",
                "pub fn route_port(p: u16, n: u16) -> u16 { p % n }\n",
                "pub fn scale_token(t: u64, n: u16) -> u16 { ((t as u128 * n as u128) >> 64) as u16 }\n",
                "impl Sharder {\n",
                "    pub fn shard_of(&self, t: i64) -> u16 { scale_token(bias_token(t as u64), self.nr_shards) }\n",
                "    pub fn shard_of_source_port(&self, p: u16) -> u16 { route_port(p, self.nr_shards) }\n",
                "    pub fn first_port_for_shard(&self, s: u16) -> u16 { s }\n",
                "}\n",
            ),
        ),
        (
            "scylla/src/client/driver_config.rs",
            "pub fn positive_timeout(ms: u64) -> u64 { ms.max(1) }\n",
        ),
        (
            "scylla/src/policies/retry/default.rs",
            concat!(
                "pub fn take_retry() {}\n",
                "pub fn read_timeout_eligible() {}\n",
                "pub fn write_timeout_eligible() {}\n",
                "pub fn reset() {}\n",
            ),
        ),
        (
            "scylla/src/policies/speculative_execution.rs",
            "pub fn consume_retry(n: u32) -> u32 { n.saturating_sub(1) }\n",
        ),
        (
            "scylla/src/network/connection/stream_slots.rs",
            concat!(
                "pub fn claim_bit() {}\n",
                "pub fn release_bit() {}\n",
                "pub fn stream_id() {}\n",
                "pub fn stream_mask() {}\n",
                "pub fn needs_orphan() {}\n",
            ),
        ),
        ("scylla/src/lib.rs", "pub fn root() {}\n"),
    ];
    for (rel, content) in files {
        let p = source.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, content).unwrap();
    }

    let git = |args: &[&str]| {
        let st = Command::new("git")
            .current_dir(&source)
            .args(args)
            .env("GIT_AUTHOR_NAME", "test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .status()
            .unwrap();
        assert!(st.success(), "git {args:?} failed");
    };
    git(&["init", "-q"]);
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "initial"]);

    let rev = String::from_utf8(
        Command::new("git")
            .current_dir(&source)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap()
    .trim()
    .to_owned();

    let target_dir = root.join("target");
    let store = root.join("store");
    let ref_store = root.join("reference-store");

    // 1. Cold phase
    native::benchmark_phase::run_phase(
        &verifier,
        &source,
        &target_dir,
        &root.join("cold"),
        &store,
        None,
        "cold",
    )
    .unwrap();
    let cold_summary = benchmark::phase_summary(root, &rev, "cold").unwrap();
    assert_eq!(cold_summary["hits"], 0);
    assert!(cold_summary["misses"].as_u64().unwrap() >= 2);

    // 2. Warm phase (must reuse 100% of targets and match cold)
    native::benchmark_phase::run_phase(
        &verifier,
        &source,
        &target_dir,
        &root.join("warm"),
        &store,
        Some(&root.join("cold/index.json")),
        "warm",
    )
    .unwrap();
    let warm_summary = benchmark::phase_summary(root, &rev, "warm").unwrap();
    assert_eq!(warm_summary["misses"], 0);
    assert_eq!(warm_summary["hits"], cold_summary["misses"]);

    // 3. Edit `bias_token` in sharding.rs (must invalidate BOTH `bias_token` and `Sharder::shard_of`!)
    let sharding = source.join("scylla/src/routing/sharding.rs");
    let orig = fs::read_to_string(&sharding).unwrap();
    fs::write(
        &sharding,
        orig.replace(
            "bits.wrapping_add(0x8000_0000_0000_0000)",
            "bits.wrapping_add(0x8000_0000_0000_0000u64)",
        ),
    )
    .unwrap();
    native::benchmark_phase::run_phase(
        &verifier,
        &source,
        &target_dir,
        &root.join("edit"),
        &store,
        Some(&root.join("warm/index.json")),
        "edit",
    )
    .unwrap();
    let edit_summary = benchmark::phase_summary(root, &rev, "edit").unwrap();
    let rechecked: BTreeSet<&str> = edit_summary["rechecked"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert!(rechecked.contains("scylla::routing::sharding::bias_token"));
    assert!(rechecked.contains("scylla::routing::sharding::Sharder::shard_of"));
    assert!(edit_summary["hits"].as_u64().unwrap() > 0);

    // 4. Reference phase (independent store on edited tree, must match `edit`!)
    native::benchmark_phase::run_phase(
        &verifier,
        &source,
        &target_dir,
        &root.join("reference"),
        &ref_store,
        None,
        "reference",
    )
    .unwrap();
    let ref_summary = benchmark::phase_summary(root, &rev, "reference").unwrap();
    assert_eq!(ref_summary["hits"], 0);
    assert_eq!(ref_summary["misses"], cold_summary["misses"]);
}

#[test]
fn native_loaded_executable_matrix_preserves_cold_primed_equivalence_and_non_promotion() {
    let report = native::loaded_capture::run_matrix_self_controls().unwrap();
    assert_eq!(report["passed"], true);
    assert_eq!(report["cold_equals_primed"], true);
    assert_eq!(report["whole_executable"], "unproved");
    assert_eq!(report["complete"], false);

    // Verify feature-aware client harness generation from embedded assets.
    let mut feats = BTreeSet::new();
    feats.insert("scylla/openssl-010".to_string());
    feats.insert("scylla/rustls-023".to_string());
    feats.insert("scylla/chrono-04".to_string());
    feats.insert("scylla/metrics".to_string());
    let harness = native::loaded_capture::build_client_harness(&feats, 14).unwrap();
    assert!(harness.source.contains("check_serial();"));
    assert!(harness.source.contains("check_features();"));
    assert!(harness.source.contains("const TAG_BYTES: usize = 14;"));
    assert!(harness
        .required
        .contains(&native::loaded_capture::SERIAL_SYMBOL.to_string()));
    assert!(harness
        .required
        .contains(&native::loaded_capture::METRICS_SYMBOL.to_string()));

    // Adversarial: invalid capture phase directory name fails closed.
    let tmp = tempdir().unwrap();
    let space =
        json!({"axes": [], "inputs": {}, "target": "x86_64-unknown-linux-gnu", "requests": 2});
    let req = json!({"defaults": true, "features": []});
    let binding = json!({"driver": "a".repeat(40), "verifier": "b".repeat(40)});
    assert!(native::loaded_capture::capture_phase(
        tmp.path(),
        &verifier_root(),
        &tmp.path().join("wrong-phase"),
        &space,
        &req,
        false,
        &binding,
    )
    .is_err());
}

#[test]
fn zero_python_references_remain_in_contracts_scylla_src() {
    fn walk(dir: &Path, hits: &mut Vec<String>) {
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if path.is_dir() {
                walk(&path, hits);
            } else if path.extension().is_some_and(|e| e == "rs") {
                let text = fs::read_to_string(&path).unwrap();
                for (lineno, line) in text.lines().enumerate() {
                    for forbidden in [
                        "python3",
                        "PYTHONPATH",
                        "PYTHONDONTWRITEBYTECODE",
                        "cpp_contracts/",
                    ] {
                        if line.contains(forbidden) {
                            hits.push(format!("{}:{}: {forbidden}", path.display(), lineno + 1));
                        }
                    }
                }
            }
        }
    }

    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut hits = Vec::new();
    walk(&src, &mut hits);
    assert!(
        hits.is_empty(),
        "forbidden Python references found in contracts-scylla/src:\n{}",
        hits.join("\n")
    );
}
