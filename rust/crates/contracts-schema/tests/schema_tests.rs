use contracts_schema::{
    atomic_write_json, atomic_write_text, canonical_json_sha256, discover_config,
    is_valid_sha256_hex, load_config, open_regular_no_symlink, parse_config_str,
    reject_symlink_ancestors, sha256_bytes, sha256_file, strict_contained_path,
    to_canonical_json_string, validate_run_seal, AnnotationStatus, ExitCode, ProgressRecord,
    ProofStatus, RunManager, SchemaError,
};
use serde_json::json;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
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

    // Path traversal, absolute path, backslash, NUL
    for bad in [
        "../escape.txt",
        "sub/../../escape.txt",
        "/etc/passwd",
        "sub\\file.txt",
        "sub/fi\0le.txt",
        "sub/",
        "",
    ] {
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
}
