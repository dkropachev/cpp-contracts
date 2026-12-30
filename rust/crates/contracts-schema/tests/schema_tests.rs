use contracts_schema::{
    atomic_write_json, atomic_write_text, canonical_json_sha256, compute_terminal_seal,
    discover_config, is_normalized_relpath, is_valid_sha256_hex, load_config, load_run_manifest,
    open_regular_no_symlink, parse_config_str, reject_symlink_ancestors, sha256_bytes, sha256_file,
    strict_contained_path, to_canonical_json_string, validate_run_seal, AnnotationStatus, ExitCode,
    ProgressRecord, ProofStatus, RunManager, SchemaError,
};
use serde_json::json;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::Path;
use tempfile::TempDir;

const VALID_TOML: &str = r#"
schema_version = 1

[project]
name = "seastar"
language = "cpp"
upstream_readonly = "scylladb/seastar"
source_roots = ["include/seastar", "src"]
exclude_prefixes = ["build", "tests"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = true

[profiles.cpp23-dev]
std = "c++23"
mode = "dev"
compile_commands = "build/dev/compile_commands.json"

[budgets]
max_cold_elapsed_ms = 600000
max_warm_elapsed_ms = 60000
min_warm_cache_hit_rate = 0.90
max_incremental_reverified_ratio = 0.20
max_peak_memory_kib = 4194304

[exec.pilots.semaphore]
header = "include/seastar/core/semaphore.hh"
sidecar = "include/seastar/core/semaphore.hh.contracts.hpp"
harness = "contracts/exec/semaphore_harness.cc"
models_dir = "contracts/exec/models"
profiles = ["cpp23-dev"]
"#;

#[test]
fn canonical_json_is_deterministic_across_key_orders() {
    let a = json!({"z": 1, "a": {"d": true, "b": [3, 2, 1]}});
    let b = json!({"a": {"b": [3, 2, 1], "d": true}, "z": 1});
    assert_eq!(
        to_canonical_json_string(&a).unwrap(),
        to_canonical_json_string(&b).unwrap()
    );
    let da = canonical_json_sha256(&a).unwrap();
    let db = canonical_json_sha256(&b).unwrap();
    assert_eq!(da, db);
    assert!(is_valid_sha256_hex(&da));
    assert!(!is_valid_sha256_hex(&da.to_uppercase()));
    assert!(!is_valid_sha256_hex("deadbeef"));
}

#[test]
fn stage_separation_and_progress_record_fail_closed() {
    // AnnotationStatus NEVER deserializes proof verdicts!
    assert!(serde_json::from_str::<AnnotationStatus>("\"proved\"").is_err());
    assert!(serde_json::from_str::<AnnotationStatus>("\"conditional\"").is_err());
    assert_eq!(
        serde_json::from_str::<AnnotationStatus>("\"ready\"").unwrap(),
        AnnotationStatus::Ready
    );
    assert_eq!(
        serde_json::from_str::<AnnotationStatus>("\"pending\"").unwrap(),
        AnnotationStatus::Pending
    );

    // ProofStatus NEVER deserializes annotation readiness!
    assert!(serde_json::from_str::<ProofStatus>("\"ready\"").is_err());
    assert!(serde_json::from_str::<ProofStatus>("\"pending\"").is_err());
    assert_eq!(
        serde_json::from_str::<ProofStatus>("\"proved\"").unwrap(),
        ProofStatus::Proved
    );
    // Single-meaning declaration verdicts roundtrip cleanly and never conflate with AnnotationStatus.
    for (wire, status) in [
        ("non-callable", ProofStatus::NonCallable),
        ("interface-contract", ProofStatus::InterfaceContract),
        ("assumed-boundary", ProofStatus::AssumedBoundary),
    ] {
        assert_eq!(status.to_string(), wire);
        assert_eq!(
            serde_json::from_str::<ProofStatus>(&format!("\"{wire}\"")).unwrap(),
            status
        );
        assert!(serde_json::from_str::<AnnotationStatus>(&format!("\"{wire}\"")).is_err());
        assert!(status.is_declaration_discharged());
        assert!(status.is_discharged());
        assert_eq!(
            contracts_schema::BoundaryVerdict::parse(wire)
                .unwrap()
                .as_str(),
            wire
        );
    }
    assert!(!ProofStatus::Proved.is_declaration_discharged());
    assert!(!ProofStatus::Conditional.is_declaration_discharged());
    assert!(ProofStatus::Proved.is_discharged());
    assert!(ProofStatus::Conditional.is_discharged());
    for blocking in [
        ProofStatus::Unproved,
        ProofStatus::Violated,
        ProofStatus::Unsupported,
        ProofStatus::ToolError,
    ] {
        assert!(!blocking.is_declaration_discharged());
        assert!(!blocking.is_discharged());
    }

    // ProgressRecord forbids discharged_by_safety == true
    let bad = ProgressRecord {
        outcome: ProofStatus::Conditional,
        discharged_by_safety: true,
        premises: vec!["fair scheduler".into()],
    };
    assert!(bad.validate().is_err());

    // Conditional progress requires non-empty premises
    let missing_premises = ProgressRecord {
        outcome: ProofStatus::Conditional,
        discharged_by_safety: false,
        premises: vec![],
    };
    assert!(missing_premises.validate().is_err());

    let good = ProgressRecord {
        outcome: ProofStatus::Conditional,
        discharged_by_safety: false,
        premises: vec!["cooperative shard yields within bound".into()],
    };
    assert!(good.validate().is_ok());

    // Unknown fields rejected
    assert!(serde_json::from_str::<ProgressRecord>(
        r#"{"outcome":"unproved","discharged_by_safety":false,"extra":1}"#
    )
    .is_err());
}

#[test]
fn valid_contracts_toml_parses_and_validates() {
    let cfg = parse_config_str(VALID_TOML).expect("valid config");
    assert_eq!(cfg.schema_version, 1);
    assert_eq!(cfg.project.name, "seastar");
    assert_eq!(cfg.toolchain.antt_kernel, "both");
    assert!(!cfg.toolchain.allow_axioms);
    assert!(!cfg.toolchain.allow_holes);
    assert!(cfg.profiles.contains_key("cpp23-dev"));
}

#[test]
fn contracts_toml_rejects_axioms_holes_single_kernel_unknown_fields_and_bad_budgets() {
    let allow_axioms = VALID_TOML.replace("allow_axioms = false", "allow_axioms = true");
    assert!(matches!(
        parse_config_str(&allow_axioms),
        Err(SchemaError::ConfigValidation(_))
    ));

    let allow_holes = VALID_TOML.replace("allow_holes = false", "allow_holes = true");
    assert!(matches!(
        parse_config_str(&allow_holes),
        Err(SchemaError::ConfigValidation(_))
    ));

    let single_kernel = VALID_TOML.replace("antt_kernel = \"both\"", "antt_kernel = \"antt\"");
    assert!(matches!(
        parse_config_str(&single_kernel),
        Err(SchemaError::ConfigValidation(_))
    ));

    let unknown_field = format!("{VALID_TOML}\n[project]\n");
    assert!(parse_config_str(&unknown_field).is_err());
    let unknown_key = VALID_TOML.replace(
        "require_canonical = true",
        "require_canonical = true\nweakened = true",
    );
    assert!(matches!(
        parse_config_str(&unknown_key),
        Err(SchemaError::ConfigParse(_))
    ));

    let bad_hit_rate = VALID_TOML.replace(
        "min_warm_cache_hit_rate = 0.90",
        "min_warm_cache_hit_rate = 1.5",
    );
    assert!(matches!(
        parse_config_str(&bad_hit_rate),
        Err(SchemaError::ConfigValidation(_))
    ));

    let bad_reverified = VALID_TOML.replace(
        "max_incremental_reverified_ratio = 0.20",
        "max_incremental_reverified_ratio = -0.1",
    );
    assert!(matches!(
        parse_config_str(&bad_reverified),
        Err(SchemaError::ConfigValidation(_))
    ));

    let zero_mem = VALID_TOML.replace("max_peak_memory_kib = 4194304", "max_peak_memory_kib = 0");
    assert!(matches!(
        parse_config_str(&zero_mem),
        Err(SchemaError::ConfigValidation(_))
    ));

    // Reject option-injection / whitespace / control chars in toolchain.image
    for bad_img in [
        "--privileged",
        "-v",
        "ghcr.io/foo bar:latest",
        r"ghcr.io/foo\nbar",
        r"ghcr.io/foo\u0007bar",
    ] {
        let bad_cfg = VALID_TOML.replace(
            "ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e",
            bad_img,
        );
        assert!(
            matches!(
                parse_config_str(&bad_cfg),
                Err(SchemaError::ConfigValidation(_))
            ),
            "expected ConfigValidation error for toolchain.image={bad_img:?}"
        );
    }
}

#[test]
fn fs_safe_rejects_traversal_nul_backslashes_and_symlinks() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("sub")).unwrap();
    let file = root.join("sub/file.txt");
    atomic_write_text(&file, "hello").unwrap();
    assert_eq!(sha256_file(&file).unwrap(), sha256_bytes(b"hello"));

    // Valid contained path
    assert_eq!(
        strict_contained_path(root, "sub/file.txt").unwrap(),
        root.join("sub/file.txt")
    );

    // Path traversal, interior `.`, double slash, Windows drive, whitespace, absolute, backslash, NUL
    assert!(is_normalized_relpath("sub/file.txt"));
    for bad in [
        "../escape.txt",
        "sub/../../escape.txt",
        "src/./tls.cc",
        "./tls.cc",
        "src//tls.cc",
        "C:foo",
        "D:src/file.cc",
        " sub/file.txt",
        "sub/file.txt ",
        "/etc/passwd",
        "sub\\file.txt",
        "sub/fi\0le.txt",
        "sub/",
        "",
    ] {
        assert!(
            !is_normalized_relpath(bad),
            "expected is_normalized_relpath({bad:?}) == false"
        );
        assert!(
            matches!(
                strict_contained_path(root, bad),
                Err(SchemaError::PathTraversal { .. })
            ),
            "expected PathTraversal for {bad:?}"
        );
    }

    // Reject directory for open_regular_no_symlink
    assert!(matches!(
        open_regular_no_symlink(&root.join("sub")),
        Err(SchemaError::NotRegularFile { .. })
    ));

    #[cfg(unix)]
    {
        // Symlink leaf
        let link_leaf = root.join("sub/link.txt");
        symlink(&file, &link_leaf).unwrap();
        assert!(matches!(
            open_regular_no_symlink(&link_leaf),
            Err(SchemaError::SymlinkRejected { .. })
        ));
        assert!(matches!(
            strict_contained_path(root, "sub/link.txt"),
            Err(SchemaError::SymlinkRejected { .. })
        ));
        assert!(matches!(
            atomic_write_text(&link_leaf, "overwrite"),
            Err(SchemaError::SymlinkRejected { .. })
        ));

        // Symlink ancestor directory
        let link_dir = root.join("link_dir");
        symlink(root.join("sub"), &link_dir).unwrap();
        assert!(matches!(
            reject_symlink_ancestors(&link_dir.join("file.txt"), Some(root)),
            Err(SchemaError::SymlinkRejected { .. })
        ));
        assert!(matches!(
            open_regular_no_symlink(&link_dir.join("file.txt")),
            Err(SchemaError::SymlinkRejected { .. })
        ));
        assert!(matches!(
            atomic_write_text(&link_dir.join("new.txt"), "data"),
            Err(SchemaError::SymlinkRejected { .. })
        ));

        // Symlinked contracts.toml rejected by load_config and discover_config
        let real_cfg = root.join("real.toml");
        atomic_write_text(&real_cfg, VALID_TOML).unwrap();
        let link_cfg = root.join("contracts.toml");
        symlink(&real_cfg, &link_cfg).unwrap();
        assert!(matches!(
            load_config(&link_cfg),
            Err(SchemaError::SymlinkRejected { .. })
        ));
        assert!(matches!(
            discover_config(&root.join("sub")),
            Err(SchemaError::SymlinkRejected { .. })
        ));
    }
}

#[test]
fn discover_config_walks_upward_cleanly() {
    let tmp = TempDir::new().unwrap();
    let cfg_path = tmp.path().join("contracts.toml");
    atomic_write_text(&cfg_path, VALID_TOML).unwrap();
    let nested = tmp.path().join("a/b/c");
    fs::create_dir_all(&nested).unwrap();

    let found = discover_config(&nested).unwrap();
    assert_eq!(found, cfg_path);
    let loaded = load_config(&found).unwrap();
    assert_eq!(loaded.project.name, "seastar");
}

#[test]
fn run_seal_lifecycle_and_tamper_detection() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    let mut run = RunManager::create_fresh(root, "boundaries audit").unwrap();
    let run_dir = run.directory().to_path_buf();

    // Unsealed running state fails closed
    assert!(matches!(
        validate_run_seal(&run_dir),
        Err(SchemaError::RunSealMismatch(_))
    ));

    run.add_artifact(
        "audit.json",
        &json!({"status": "passed", "violation_count": 0}),
    )
    .unwrap();
    run.finish(ExitCode::Pass).unwrap();

    // Valid sealed run succeeds
    let validated = validate_run_seal(&run_dir).unwrap();
    assert_eq!(validated.manifest.exit_code, Some(0));
    assert_eq!(validated.artifacts.len(), 1);

    let (_, raw) = contracts_schema::validate_run_seal_with_bytes(&run_dir, |m| {
        m.artifacts.contains_key("audit.json")
    })
    .unwrap();
    assert_eq!(
        raw["audit.json"],
        fs::read(run_dir.join("audit.json")).unwrap()
    );
    let (_, skipped) = contracts_schema::validate_run_seal_with_bytes(&run_dir, |_| false).unwrap();
    assert!(skipped.is_empty());

    // Tampered artifact fails closed
    atomic_write_json(
        &run_dir.join("audit.json"),
        &json!({"status": "passed", "violation_count": 99}),
    )
    .unwrap();
    assert!(matches!(
        validate_run_seal(&run_dir),
        Err(SchemaError::RunSealMismatch(_))
    ));

    assert!(matches!(
        contracts_schema::validate_run_seal_with_bytes(&run_dir, |_| true),
        Err(SchemaError::RunSealMismatch(_))
    ));

    // Fresh run with interrupted state fails closed
    let mut interrupted_run = RunManager::create_fresh(root, "verify").unwrap();
    let int_dir = interrupted_run.directory().to_path_buf();
    interrupted_run.fail("SIGINT received", true).unwrap();
    assert!(matches!(
        validate_run_seal(&int_dir),
        Err(SchemaError::RunSealMismatch(_))
    ));

    // Tampered terminal_seal fails closed
    let mut run2 = RunManager::create_fresh(root, "boundaries validate").unwrap();
    let dir2 = run2.directory().to_path_buf();
    run2.add_artifact("result.json", &json!({"status": "passed"}))
        .unwrap();
    run2.finish(ExitCode::Pass).unwrap();

    let manifest_path = dir2.join("run.json");
    let mut raw: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&manifest_path).unwrap()).unwrap();
    raw["terminal_seal"] = json!("0".repeat(64));
    atomic_write_json(&manifest_path, &raw).unwrap();
    assert!(matches!(
        validate_run_seal(&dir2),
        Err(SchemaError::RunSealMismatch(_))
    ));

    // Reusing an existing run directory fails closed
    assert!(RunManager::create_at(&dir2, root, "reuse").is_err());

    #[cfg(unix)]
    {
        // Symlinked build/ directory fails closed
        let tmp2 = TempDir::new().unwrap();
        let target_build = tmp2.path().join("real-build");
        fs::create_dir_all(&target_build).unwrap();
        symlink(&target_build, tmp2.path().join("build")).unwrap();
        assert!(matches!(
            RunManager::create_fresh(tmp2.path(), "test"),
            Err(SchemaError::SymlinkRejected { .. })
        ));
    }

    // Tampered diagnostic field on a completed run fails closed (both via diagnostic check and seal)
    let mut run3 = RunManager::create_fresh(root, "check").unwrap();
    let dir3 = run3.directory().to_path_buf();
    run3.add_artifact("ok.json", &json!({"status": "passed"}))
        .unwrap();
    run3.finish(ExitCode::Pass).unwrap();
    let mut m3 = load_run_manifest(&dir3).unwrap();
    m3.diagnostic = Some("injected".to_string());
    // Even if an attacker recomputes terminal_seal with diagnostic set, completed runs reject diagnostic
    m3.terminal_seal = Some(compute_terminal_seal(&m3).unwrap());
    atomic_write_json(&dir3.join("run.json"), &m3).unwrap();
    assert!(matches!(
        validate_run_seal(&dir3),
        Err(SchemaError::RunSealMismatch(_))
    ));

    // Path-traversal artifact key ("../outside.json") in manifest fails closed even with recomputed seal
    let mut run4 = RunManager::create_fresh(root, "check").unwrap();
    let dir4 = run4.directory().to_path_buf();
    let outside = dir4.parent().unwrap().join("outside.json");
    atomic_write_json(&outside, &json!({"evil": true})).unwrap();
    run4.add_artifact("ok.json", &json!({"status": "passed"}))
        .unwrap();
    run4.finish(ExitCode::Pass).unwrap();
    let mut m4 = load_run_manifest(&dir4).unwrap();
    m4.artifacts
        .insert("../outside.json".to_string(), sha256_file(&outside).unwrap());
    m4.terminal_seal = Some(compute_terminal_seal(&m4).unwrap());
    atomic_write_json(&dir4.join("run.json"), &m4).unwrap();
    assert!(matches!(
        validate_run_seal(&dir4),
        Err(SchemaError::RunSealMismatch(_))
    ));
}

#[test]
fn relative_paths_work_for_discover_config_and_run_manager() {
    struct CwdGuard(std::path::PathBuf);
    impl Drop for CwdGuard {
        fn drop(&mut self) {
            let _ = std::env::set_current_dir(&self.0);
        }
    }

    let orig_cwd = std::env::current_dir().unwrap();
    let _guard = CwdGuard(orig_cwd);

    // 1. discover_config(Path::new(".")) walks to / and returns ConfigNotFound when absent
    let tmp_empty = TempDir::new().unwrap();
    std::env::set_current_dir(tmp_empty.path()).unwrap();
    assert!(matches!(
        discover_config(Path::new(".")),
        Err(SchemaError::ConfigNotFound { .. })
    ));

    // 2. discover_config on relative "." and relative subdir finds contracts.toml
    let tmp = TempDir::new().unwrap();
    let cfg_path = tmp.path().join("contracts.toml");
    atomic_write_text(&cfg_path, VALID_TOML).unwrap();
    fs::create_dir_all(tmp.path().join("sub/deep")).unwrap();
    std::env::set_current_dir(tmp.path().join("sub/deep")).unwrap();
    let found_dot = discover_config(Path::new(".")).unwrap();
    assert_eq!(found_dot, fs::canonicalize(&cfg_path).unwrap());

    // 3. RunManager::create_fresh and create_at handle relative source_root without double-joining
    std::env::set_current_dir(tmp.path()).unwrap();
    let mut rel_run = RunManager::create_fresh(Path::new("sub"), "doctor").unwrap();
    assert!(rel_run
        .directory()
        .starts_with(fs::canonicalize(tmp.path().join("sub/build/contracts/runs")).unwrap()));
    rel_run
        .add_artifact("out.json", &json!({"ok": true}))
        .unwrap();
    rel_run.finish(ExitCode::Pass).unwrap();
    assert!(validate_run_seal(rel_run.directory()).is_ok());

    let rel_explicit =
        RunManager::create_at(Path::new("sub/build/explicit-run"), Path::new("sub"), "verify")
            .unwrap();
    assert_eq!(
        rel_explicit.directory(),
        fs::canonicalize(tmp.path().join("sub/build/explicit-run")).unwrap()
    );
}

#[test]
fn contracts_toml_features_and_usage_sections_validate_and_fail_closed() {
    use contracts_schema::{FeatureEquivalenceMode, FeatureStrategy};

    let with_features_and_usage = format!(
        r#"{VALID_TOML}
[features]
packages = ["demo-client", "demo-codec", "demo-core", "demo-macros"]
exclude = ["demo-client/unstable-testing"]
strategy = "interference-components"
max_component_size = 6
max_builds_per_profile = 32
equivalence_mode = "mir-and-normalized-elf"

[usage]
consumer_name = "payments-rustls"
features = ["demo-client/rustls", "demo-client/metrics"]
no_default_features = true
pin_features = true
entrypoints = [
    "demo_client::session::SessionBuilder::build",
    "demo_client::session::Session::query_unpaged",
]
crates = ["demo-client"]
"#
    );
    let cfg = parse_config_str(&with_features_and_usage).expect("valid features + usage config");
    let feats = cfg.features.expect("features section");
    assert_eq!(feats.strategy, FeatureStrategy::InterferenceComponents);
    assert_eq!(
        feats.equivalence_mode,
        FeatureEquivalenceMode::MirAndNormalizedElf
    );
    assert_eq!(feats.max_component_size, 6);
    assert_eq!(feats.max_builds_per_profile, 32);

    let usage = cfg.usage.expect("usage section");
    assert_eq!(usage.consumer_name.as_deref(), Some("payments-rustls"));
    assert!(usage.pin_features);
    assert!(usage.no_default_features);
    assert_eq!(usage.entrypoints.len(), 2);

    // t_wise_strength rejected when strategy != "t-wise"
    let bad_t = format!(
        "{VALID_TOML}\n[features]\nstrategy = \"interference-components\"\nt_wise_strength = 2\n"
    );
    assert!(matches!(
        parse_config_str(&bad_t),
        Err(SchemaError::ConfigValidation(_))
    ));

    // t-wise with strength 2 accepted, strength 1 rejected
    let ok_t = format!("{VALID_TOML}\n[features]\nstrategy = \"t-wise\"\nt_wise_strength = 2\n");
    assert!(parse_config_str(&ok_t).is_ok());
    let low_t = format!("{VALID_TOML}\n[features]\nstrategy = \"t-wise\"\nt_wise_strength = 1\n");
    assert!(matches!(
        parse_config_str(&low_t),
        Err(SchemaError::ConfigValidation(_))
    ));

    // max_component_size out of bounds rejected
    let bad_comp = format!("{VALID_TOML}\n[features]\nmax_component_size = 0\n");
    assert!(matches!(
        parse_config_str(&bad_comp),
        Err(SchemaError::ConfigValidation(_))
    ));
    let huge_comp = format!("{VALID_TOML}\n[features]\nmax_component_size = 20\n");
    assert!(matches!(
        parse_config_str(&huge_comp),
        Err(SchemaError::ConfigValidation(_))
    ));

    // path traversal in usage.consumer_manifest rejected
    let bad_manifest = format!("{VALID_TOML}\n[usage]\nconsumer_manifest = \"../Cargo.toml\"\n");
    assert!(matches!(
        parse_config_str(&bad_manifest),
        Err(SchemaError::ConfigValidation(_))
    ));

    // unknown key in [features] or [usage] rejected (deny_unknown_fields)
    let unknown_feat = format!("{VALID_TOML}\n[features]\nskip_proofs = true\n");
    assert!(matches!(
        parse_config_str(&unknown_feat),
        Err(SchemaError::ConfigParse(_))
    ));
}
