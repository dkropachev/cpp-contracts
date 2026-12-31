//! End-to-end compositional cross-repository FFI proof bundle tests (`#596`).
//!
//! Compiles a real synthetic C11 bounded buffer codec (`src/codec.c` -> `codec.o` -> `libcodec.a`)
//! using `clang` + `ar`, extracts real AST/ABI signatures via `contracts-frontend-cpp` (libclang)
//! in C11 mode, exports a compositional proof bundle with `contracts bundle export --abi-exports --library`,
//! imports it via `contracts bundle import` into a C++ caller project (`contracts/cpp-project.toml`
//! `[[verified_dependencies]]`), and exercises every positive and negative control:
//! - Positive control: valid bundle + matching `.a` SHA-256 + matching C ABI signature upgrades `assumed-boundary`.
//! - Negative control 1: 1-byte tamper in `.a` ELF archive fails closed.
//! - Negative control 2: C ABI signature mismatch (param type, arity, or return type) fails closed.
//! - Negative control 3: Unproved/unsupported/violated/tool-error symbol in bundle fails closed.
//! - Negative control 4: Residual boundary propagation keeps `unconditional_proved = false` across
//!   import receipt, C++ dependency resolution, `contracts-gate`, and `contracts scorecard`.

use contracts_boundaries::{parse_registry_toml, registry_digest};
use contracts_cli::run_with_io;
use contracts_cpp::{ComposedDependencySet, CppProjectConfig};
use contracts_frontend_cpp::{load_compile_commands, LibClang, ProfileSpec, ScopeFilter};
use contracts_gate::{
    build_scorecard_from_reports, evaluate_coverage_gate, CoverageGateRequest, ProfileReportInput,
    ProfileReportTarget,
};
use contracts_incremental::{
    export_replay_bundle, validate_compositional_bundle, BundleManifest, BundledFileRecord,
    BundledFileRole, BundledProfileConfig, BundledTargetVerdict, CacheKeyInputs, CheckReceipt,
    CompositionalImportOptions, DependencyImportReceipt, ExportedAbiSymbol, ProofScope,
    ToolchainIdentity, REPLAY_BUNDLE_KIND, REPLAY_BUNDLE_SCHEMA_VERSION,
};
use contracts_schema::{
    canonical_json_sha256, read_regular_bytes, sha256_bytes, AnnotationStatus, ExitCode,
    ProfileConfig, ProgressRecord, ProofStatus, RunManager,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

fn run_cli(args: &[&str]) -> (ExitCode, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(args, &mut out, &mut err);
    (
        code,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    )
}

fn minimal_boundary_registry_toml(repo_name: &str, with_tcb_boundary: bool) -> String {
    let tcb_entry = if with_tcb_boundary {
        r#"
[[entries]]
id = "compiler/unchecked-codegen"
category = "compiler_and_toolchain"
title = "Optimizing C/C++ compiler codegen boundary"
boundary_kind = "unverified-toolchain"
boundary_class = "unverified-tcb"
target_patterns = ["codec_encode"]
rationale = "LLVM optimizing codegen passes are outside the verified source TCB."
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "src/codec.c"
scope = "whole-file"

[[entries.required_assumptions]]
id = "compiler_preserves_c11_semantics"
category = "compiler_translation"
description = "Compiler preserves verified C11 source semantics"
discharge_path = "M2 ELF64 preservation check"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress."
"#
    } else {
        ""
    };

    format!(
        r#"schema_version = 1
kind = "boundary-registry"
repository = "{repo_name}"

[scope]
declared_profiles = ["c11-dev"]
policy_statement = "All boundaries are explicit and fail-closed."

[[categories]]
id = "impossibility"
title = "Specification Premises"
description = "Hardware fault / liveness specification premises."

[[categories]]
id = "compiler_and_toolchain"
title = "Compiler & Toolchain"
description = "Unverified compiler/toolchain boundaries."

[[categories]]
id = "ffi"
title = "Foreign Function Interface"
description = "External C/C++ FFI boundaries."
{tcb_entry}
[[entries]]
id = "environment/hardware-fault"
category = "impossibility"
title = "Hardware fault / process termination specification premise"
boundary_kind = "impossible-unconditional-guarantee"
boundary_class = "specification-premise"
target_patterns = ["unmatched_async_wait*"]
rationale = "Process termination and hardware faults are domain specification premises."
strongest_achievable_guarantee = "conditional"
allowed_verdicts = ["conditional", "unsupported"]
forbidden_verdicts = ["proved"]

[[entries.sources]]
path = "contracts/boundaries.toml"
scope = "symbol-scoped"

[[entries.required_assumptions]]
id = "no_hardware_fault"
category = "fault_termination_model"
description = "Hardware does not fault during execution"
discharge_path = "Environmental specification premise"

[entries.progress_policy]
discharged_by_safety = false
requires_separate_progress_premises = true
note = "Safety never discharges progress."
"#
    )
}

fn build_c11_codec_repo(
    root: &Path,
    with_residual_boundary: bool,
) -> (PathBuf, PathBuf, String, String) {
    fs::create_dir_all(root.join("include")).unwrap();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("contracts")).unwrap();
    fs::create_dir_all(root.join("lib")).unwrap();

    let header_src = r#"#ifndef BOUNDED_CODEC_H
#define BOUNDED_CODEC_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

int codec_encode(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap);
size_t codec_bound(size_t src_len);

#ifdef __cplusplus
}
#endif
#endif
"#;
    let c_src = r#"#include "bounded_codec.h"

struct codec_frame {
    size_t len;
    int tag;
};

int codec_encode(const uint8_t *restrict src, size_t src_len, uint8_t *restrict dst, size_t dst_cap) {
    int class = 0;
    void *raw_out = dst;
    uint8_t *out = raw_out;
    struct codec_frame hdr = { .len = src_len, .tag = 1 };
    if (!src || !out || hdr.len > dst_cap) {
        return -1;
    }
    for (size_t i = 0; i < hdr.len; ++i) {
        out[i] = (uint8_t)(src[i] ^ 0x5Au);
    }
    return (int)hdr.len + class;
}

size_t codec_bound(size_t src_len) {
    return src_len;
}
"#;
    fs::write(root.join("include/bounded_codec.h"), header_src).unwrap();
    fs::write(root.join("src/codec.c"), c_src).unwrap();
    fs::write(root.join("contracts/toolchain.lock"), "clang=22.1.8\n").unwrap();

    let reg_toml = minimal_boundary_registry_toml("demo-c11-codec", with_residual_boundary);
    fs::write(root.join("contracts/boundaries.toml"), &reg_toml).unwrap();

    fs::write(
        root.join("contracts.toml"),
        r#"schema_version = 1

[project]
name = "demo-c11-codec"
language = "cpp"
source_roots = ["include", "src"]

[toolchain]
image = "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned"
lock_file = "contracts/toolchain.lock"
antt_kernel = "both"
allow_axioms = false
allow_holes = false

[boundaries]
registry = "contracts/boundaries.toml"
require_canonical = false

[profiles.c11-dev]
std = "c11"
mode = "dev"
target_triple = "x86_64-unknown-linux-gnu"
"#,
    )
    .unwrap();

    // Compile real `.o` and `.a` using `clang -std=c11` + `ar`.
    let obj_path = root.join("lib/codec.o");
    let lib_a_path = root.join("lib/libcodec.a");
    let cc_status = Command::new("clang")
        .args(["-std=c11", "-O2", "-I"])
        .arg(root.join("include"))
        .arg("-c")
        .arg(root.join("src/codec.c"))
        .arg("-o")
        .arg(&obj_path)
        .status()
        .expect("clang must be available to compile synthetic C11 library");
    assert!(cc_status.success(), "clang -std=c11 compilation failed");

    let ar_status = Command::new("ar")
        .args(["rcs"])
        .arg(&lib_a_path)
        .arg(&obj_path)
        .status()
        .expect("ar must be available to archive libcodec.a");
    assert!(ar_status.success(), "ar rcs libcodec.a failed");

    // Generate compile_commands.json and extract real C11 signatures via libclang!
    let db_json = json!([{
        "directory": root.to_string_lossy(),
        "file": root.join("src/codec.c").to_string_lossy(),
        "arguments": ["clang", "-std=c11", "-Iinclude", "-O2", "-c", "src/codec.c", "-o", "lib/codec.o"]
    }]);
    let db_path = root.join("compile_commands.json");
    fs::write(&db_path, serde_json::to_string_pretty(&db_json).unwrap()).unwrap();

    let scope = ScopeFilter::new(root, vec!["include".into(), "src".into()], vec![]).unwrap();
    let db = load_compile_commands(&db_path, &scope).unwrap();
    assert!(db.entries[0].is_c_source);

    let lib = LibClang::load(None).expect("libclang.so must load inside toolchain container");
    let profile = ProfileSpec::new("c11-dev", "c11", "dev", ProfileSpec::default_mode_flags("dev"));
    let tu = lib
        .extract_translation_unit(&db.entries[0], &profile, &scope)
        .unwrap();
    assert_eq!(tu.status, "parsed", "C11 parse errors: {:?}", tu.diagnostics);

    let encode_fn = tu
        .functions
        .iter()
        .find(|f| f.qualified_name == "codec_encode")
        .expect("codec_encode extracted");
    let bound_fn = tu
        .functions
        .iter()
        .find(|f| f.qualified_name == "codec_bound")
        .expect("codec_bound extracted");

    // Write real adjacent sidecar `src/codec.c.contracts.hpp` bound to libclang's extracted IDs & signatures!
    let encode_bind = json!({
        "canonical_signature": encode_fn.canonical_signature,
        "id": encode_fn.id,
        "owner": encode_fn.owner,
        "ownership": "definition",
        "profiles": { "c11-dev": {} },
        "qualifiers": {
            "const": false,
            "exception_specification": 0,
            "ref": "none",
            "static": false
        },
        "template_context": [],
        "template_parameters": []
    });
    let bound_bind = json!({
        "canonical_signature": bound_fn.canonical_signature,
        "id": bound_fn.id,
        "owner": bound_fn.owner,
        "ownership": "definition",
        "profiles": { "c11-dev": {} },
        "qualifiers": {
            "const": false,
            "exception_specification": 0,
            "ref": "none",
            "static": false
        },
        "template_context": [],
        "template_parameters": []
    });

    let sidecar_text = format!(
        "#pragma once\n\n//@ target codec_encode\n//@ status ready\n//@ bind {}\n//@ requires src != nullptr && dst != nullptr && src_len <= dst_cap\n//@ ensures result == (int)src_len && result >= 0\n//@ throws false\n//@ modifies nothing\nint codec_encode(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap);\n\n//@ target codec_bound\n//@ status ready\n//@ bind {}\n//@ requires src_len <= 1048576\n//@ ensures result == src_len\n//@ throws false\n//@ modifies nothing\nsize_t codec_bound(size_t src_len);\n",
        serde_json::to_string(&encode_bind).unwrap(),
        serde_json::to_string(&bound_bind).unwrap(),
    );
    fs::write(root.join("src/codec.c.contracts.hpp"), &sidecar_text).unwrap();

    // Build sealed run directory with embedded `replay-bundle.json` backed by pinned files & real target verdicts.
    let run_dir = root.join("build/run-c11");
    let cfg_bytes = read_regular_bytes(&root.join("contracts.toml")).unwrap();
    let reg_bytes = read_regular_bytes(&root.join("contracts/boundaries.toml")).unwrap();
    let src_bytes = read_regular_bytes(&root.join("src/codec.c")).unwrap();
    let sc_bytes = read_regular_bytes(&root.join("src/codec.c.contracts.hpp")).unwrap();
    let lock_bytes = read_regular_bytes(&root.join("contracts/toolchain.lock")).unwrap();

    let reg = parse_registry_toml(&reg_toml).unwrap();
    let reg_sha = registry_digest(&reg).unwrap();
    let toolkit_digest = sha256_bytes(b"ws3-c11-codec-toolkit");
    let toolchain = ToolchainIdentity {
        image: "ghcr.io/dkropachev/cpp-contracts-toolchain:pinned".into(),
        lock_file: "contracts/toolchain.lock".into(),
        lock_sha256: sha256_bytes(&lock_bytes),
        antt_kernel: "both".into(),
        allow_axioms: false,
        allow_holes: false,
        toolkit_digest: toolkit_digest.clone(),
    };

    let p_cfg = json!({
        "profile_id": "c11-dev",
        "std": "c11",
        "mode": "dev",
        "target_triple": "x86_64-unknown-linux-gnu"
    });
    let p_fp = canonical_json_sha256(&p_cfg).unwrap();

    let make_target = |tid: &str,
                       qname: &str,
                       sig: &str,
                       outcome: ProofStatus,
                       boundaries: Vec<String>,
                       assumptions: Vec<String>|
     -> BundledTargetVerdict {
        let antt_lib_sha = sha256_bytes(format!("antt-lib-{qname}").as_bytes());
        let antt_receipt_sha = sha256_bytes(format!("antt-receipt-{qname}").as_bytes());
        let mut checks = BTreeMap::new();
        for check_name in ["source_to_model", "source_contract", "source_contract_kernel"] {
            checks.insert(
                check_name.to_string(),
                CheckReceipt {
                    status: "checked".into(),
                    log_sha256: Some(antt_receipt_sha.clone()),
                    selected_verdict: None,
                    retained_artifacts: None,
                },
            );
        }
        let mut generated_inputs = BTreeMap::new();
        generated_inputs.insert("antt_lib_sha256".into(), json!(antt_lib_sha));
        generated_inputs.insert("antt_receipt_sha256".into(), json!(antt_receipt_sha));
        generated_inputs.insert("abi_signature".into(), json!(sig));
        generated_inputs.insert("abi_linkage".into(), json!("C"));

        let src_sha = sha256_bytes(&src_bytes);
        let sc_sha = sha256_bytes(&sc_bytes);
        let th_sha = sha256_bytes(b"");
        let dep_fp = canonical_json_sha256(&("src/codec.c", &src_sha)).unwrap();
        let theorem_digest = antt_lib_sha.clone();
        let mut sorted_assumptions = assumptions;
        sorted_assumptions.sort();
        sorted_assumptions.dedup();
        let mut sorted_boundaries = boundaries;
        sorted_boundaries.sort();
        sorted_boundaries.dedup();

        let progress_premises = vec!["safety verification never discharges progress".to_string()];
        let pik = CacheKeyInputs {
            profile_id: "c11-dev".into(),
            profile_configuration_fingerprint: p_fp.clone(),
            target_id: tid.into(),
            qualified_name: qname.into(),
            strategy: "shared".into(),
            proof_scope: ProofScope::SourceProofs,
            source_sha256: src_sha.clone(),
            sidecar_sha256: sc_sha.clone(),
            transitive_headers_sha256: th_sha.clone(),
            dependency_fingerprint: dep_fp.clone(),
            boundary_registry_sha256: reg_sha.clone(),
            toolchain_digest: toolkit_digest.clone(),
            theorem_digest: theorem_digest.clone(),
            assumptions: sorted_assumptions.clone(),
            progress_premises: progress_premises.clone(),
            generator_input_sha256: None,
            generated_output_sha256: None,
        }
        .compute_key()
        .unwrap();

        let mut row = BundledTargetVerdict {
            profile_id: "c11-dev".into(),
            target_id: tid.into(),
            qualified_name: qname.into(),
            source_file: "src/codec.c".into(),
            sidecar_file: "src/codec.c.contracts.hpp".into(),
            annotation_status: AnnotationStatus::Ready,
            outcome,
            proof_input_key: pik,
            theorem_digest,
            source_sha256: src_sha,
            sidecar_sha256: sc_sha,
            transitive_headers_sha256: th_sha,
            dependency_fingerprint: dep_fp,
            assumptions: sorted_assumptions,
            matched_boundaries: sorted_boundaries,
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: progress_premises,
            },
            checks,
            generated_inputs,
            cache_hit: false,
            target_sha256: String::new(),
        };
        row.target_sha256 = row.compute_target_sha256().unwrap();
        row
    };

    let (encode_outcome, encode_bounds, encode_assumps) = if with_residual_boundary {
        (
            ProofStatus::Conditional,
            vec!["compiler/unchecked-codegen".to_string()],
            vec!["compiler-preserves-c11-semantics".to_string()],
        )
    } else {
        (ProofStatus::Proved, Vec::new(), Vec::new())
    };

    let targets = vec![
        make_target(
            &encode_fn.id,
            "codec_encode",
            &encode_fn.canonical_signature,
            encode_outcome,
            encode_bounds,
            encode_assumps,
        ),
        make_target(
            &bound_fn.id,
            "codec_bound",
            &bound_fn.canonical_signature,
            ProofStatus::Proved,
            Vec::new(),
            Vec::new(),
        ),
    ];

    let mut files = BTreeMap::new();
    let mut add_file = |rel: &str, role: BundledFileRole, bytes: &[u8]| {
        files.insert(
            rel.to_string(),
            BundledFileRecord {
                relpath: rel.to_string(),
                bundle_relpath: format!("files/{rel}"),
                role,
                sha256: sha256_bytes(bytes),
                size_bytes: bytes.len() as u64,
            },
        );
    };
    add_file("contracts.toml", BundledFileRole::ProjectManifest, &cfg_bytes);
    add_file(
        "contracts/boundaries.toml",
        BundledFileRole::BoundaryRegistry,
        &reg_bytes,
    );
    add_file("src/codec.c", BundledFileRole::Source, &src_bytes);
    add_file(
        "src/codec.c.contracts.hpp",
        BundledFileRole::Sidecar,
        &sc_bytes,
    );

    let mut profiles = BTreeMap::new();
    profiles.insert(
        "c11-dev".to_string(),
        BundledProfileConfig {
            profile_id: "c11-dev".into(),
            std: Some("c11".into()),
            mode: Some("dev".into()),
            configuration: p_cfg,
            configuration_fingerprint: p_fp,
            status: "checked".into(),
            checked_targets: targets.len(),
        },
    );

    let mut embedded_manifest = BundleManifest {
        schema_version: REPLAY_BUNDLE_SCHEMA_VERSION,
        kind: REPLAY_BUNDLE_KIND.into(),
        created_at: "2026-12-30T00:00:00Z".into(),
        source_revision: Some("a".repeat(40)),
        source_dirty: false,
        project_manifest_path: Some("contracts.toml".into()),
        project_manifest_sha256: Some(sha256_bytes(&cfg_bytes)),
        proof_scope: ProofScope::SourceProofs,
        strategy: "shared".into(),
        toolchain,
        boundary_registry_path: "contracts/boundaries.toml".into(),
        boundary_registry_sha256: reg_sha,
        boundary_entry_count: reg.entries.len(),
        profiles,
        files,
        targets,
        overall_verdict: if with_residual_boundary || !reg.entries.is_empty() {
            ProofStatus::Conditional
        } else {
            ProofStatus::Proved
        },
        progress: ProgressRecord {
            outcome: ProofStatus::Unproved,
            discharged_by_safety: false,
            premises: vec!["safety verification never discharges progress".into()],
        },
        telemetry: None,
        abi_exports: Vec::new(),
        library_artifacts: Vec::new(),
        bundle_sha256: String::new(),
    };
    embedded_manifest.seal().unwrap();

    let mut rm = RunManager::create_at(&run_dir, root, "verify").unwrap();
    rm.add_artifact("replay-bundle.json", &embedded_manifest)
        .unwrap();
    rm.finish(ExitCode::Pass).unwrap();

    (
        run_dir,
        lib_a_path,
        encode_fn.canonical_signature.clone(),
        bound_fn.canonical_signature.clone(),
    )
}

#[test]
fn compositional_ffi_c11_library_export_import_and_all_negative_controls() {
    // Require real clang + ar + libclang inside container; skip only on bare host without tools.
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none()
        && (Command::new("clang").arg("--version").output().is_err()
            || Command::new("ar").arg("--version").output().is_err()
            || LibClang::load(None).is_err())
    {
        eprintln!("skipping compositional C11 end-to-end test (clang/ar/libclang unavailable on host)");
        return;
    }

    let tmp = TempDir::new().unwrap();

    // =========================================================================
    // 1. PURE C11 LIBRARY -> EXPORT -> IMPORT -> POSITIVE & NEGATIVE CONTROLS
    // =========================================================================
    let c_repo = tmp.path().join("c11-codec-repo");
    let (run_dir, lib_a_path, encode_c_sig, bound_c_sig) = build_c11_codec_repo(&c_repo, false);

    // Export compositional proof bundle via CLI `--abi-exports --library libcodec.a`.
    let bundle_dir = tmp.path().join("exported-c11-bundle");
    let (exp_code, exp_out, exp_err) = run_cli(&[
        "contracts",
        "--root",
        c_repo.to_str().unwrap(),
        "bundle",
        "export",
        "--run",
        run_dir.to_str().unwrap(),
        "--out",
        bundle_dir.to_str().unwrap(),
        "--abi-exports",
        "--library",
        lib_a_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(exp_code, ExitCode::Pass, "export failed: {exp_err}");
    let exported_manifest: BundleManifest = serde_json::from_str(&exp_out).unwrap();
    assert_eq!(exported_manifest.abi_exports.len(), 2);
    let exp_encode = exported_manifest
        .abi_exports
        .iter()
        .find(|s| s.symbol_name == "codec_encode")
        .unwrap();
    assert!(
        !exp_encode.requires.is_empty() && !exp_encode.ensures.is_empty(),
        "sidecar requires/ensures must be exported into ExportedAbiSymbol"
    );
    assert_eq!(exported_manifest.library_artifacts.len(), 1);
    assert_eq!(exported_manifest.library_artifacts[0].name, "libcodec.a");
    assert_eq!(exported_manifest.library_artifacts[0].arch, "x86_64");
    assert_eq!(
        exported_manifest.library_artifacts[0].elf_sha256,
        sha256_bytes(&read_regular_bytes(&lib_a_path).unwrap())
    );

    // Inspect reports ABI exports & pinned libraries.
    let (insp_code, insp_out, insp_err) = run_cli(&[
        "contracts",
        "bundle",
        "inspect",
        bundle_dir.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(insp_code, ExitCode::Pass, "inspect failed: {insp_err}");
    let insp_val: Value = serde_json::from_str(&insp_out).unwrap();
    assert_eq!(insp_val["abi_export_count"], 2);
    assert_eq!(insp_val["library_artifact_count"], 1);

    // Positive control: C++ caller imports bundle with matching `.a` SHA-256 and matching C++ `extern "C"` ABI signatures.
    let cpp_caller_encode_sig =
        "int(const unsigned char*, unsigned long, unsigned char*, unsigned long)";
    let cpp_caller_bound_sig = "unsigned long(unsigned long)";
    let receipt_path = tmp.path().join("import-receipt.json");
    let (imp_code, imp_out, imp_err) = run_cli(&[
        "contracts",
        "bundle",
        "import",
        "--bundle",
        bundle_dir.to_str().unwrap(),
        "--verify-library",
        lib_a_path.to_str().unwrap(),
        "--expected-symbol",
        &format!("codec_encode:{cpp_caller_encode_sig}"),
        "--expected-symbol",
        &format!("codec_bound:{cpp_caller_bound_sig}"),
        "--expected-bundle-sha256",
        &exported_manifest.bundle_sha256,
        "--out",
        receipt_path.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(imp_code, ExitCode::Pass, "positive import failed: {imp_err}");
    let receipt: DependencyImportReceipt = serde_json::from_str(&imp_out).unwrap();
    receipt.verify_integrity().unwrap();
    assert_eq!(receipt.overall_verdict, ProofStatus::Proved);
    assert!(receipt.unconditional_proved);
    assert!(receipt.residual_boundary_ids.is_empty());
    assert!(!receipt.progress.discharged_by_safety);
    assert_eq!(receipt.verified_symbols.len(), 2);
    assert_eq!(receipt.verified_libraries.len(), 1);
    assert!(receipt.verified_libraries[0].live_verified);
    assert!(receipt_path.is_file());

    // Downstream C++ project `contracts/cpp-project.toml` `[[verified_dependencies]]` wiring & upgrade from `assumed-boundary`.
    let cpp_repo = tmp.path().join("cpp-caller-repo");
    fs::create_dir_all(cpp_repo.join("contracts/bundles/libcodec")).unwrap();
    fs::create_dir_all(cpp_repo.join("third_party/lib")).unwrap();
    fs::create_dir_all(cpp_repo.join("include")).unwrap();
    copy_dir_all(&bundle_dir, &cpp_repo.join("contracts/bundles/libcodec"));
    fs::copy(&lib_a_path, cpp_repo.join("third_party/lib/libcodec.a")).unwrap();
    let lib_elf_sha = exported_manifest.library_artifacts[0].elf_sha256.clone();

    fs::write(
        cpp_repo.join("contracts/cpp-project.toml"),
        format!(
            r#"schema_version = 1

[[verified_dependencies]]
name = "libcodec"
bundle_path = "contracts/bundles/libcodec"
bundle_sha256 = "{}"
library_path = "third_party/lib/libcodec.a"
library_elf_sha256 = "{lib_elf_sha}"
"#,
            exported_manifest.bundle_sha256
        ),
    )
    .unwrap();

    let proj = CppProjectConfig::load(&cpp_repo).unwrap();
    assert_eq!(proj.verified_dependencies.len(), 1);
    let deps = ComposedDependencySet::load(&cpp_repo, &proj.verified_dependencies).unwrap();
    assert!(deps.allows_unconditional_proved());

    // Upgrade `extern "C" codec_encode` from `AssumedBoundary` (`ffi/libcodec`) -> composed-verified `Proved`!
    let (upgraded_status, merged_assumps, merged_bounds) = deps
        .upgrade_extern_declaration(
            "codec_encode",
            "C",
            cpp_caller_encode_sig,
            ProofStatus::AssumedBoundary,
            &["ffi/libcodec".to_string()],
            &["ffi/libcodec".to_string()],
        )
        .unwrap();
    assert_eq!(upgraded_status, ProofStatus::Proved);
    assert!(merged_assumps.is_empty());
    assert!(merged_bounds.is_empty());

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL 1: 1-byte tamper in `.a` ELF archive fails closed!
    // -------------------------------------------------------------------------
    let tampered_lib = tmp.path().join("tampered_libcodec.a");
    let mut tampered_bytes = read_regular_bytes(&lib_a_path).unwrap();
    let last_idx = tampered_bytes.len() - 1;
    tampered_bytes[last_idx] ^= 0x01;
    fs::write(&tampered_lib, &tampered_bytes).unwrap();

    let (tamp_code, _, tamp_err) = run_cli(&[
        "contracts",
        "bundle",
        "import",
        "--bundle",
        bundle_dir.to_str().unwrap(),
        "--verify-library",
        tampered_lib.to_str().unwrap(),
    ]);
    assert_ne!(tamp_code, ExitCode::Pass, "1-byte .a tamper MUST fail closed");
    assert!(
        tamp_err.contains("tampered library artifact") || tamp_err.contains("ELF SHA-256"),
        "expected ELF tamper diagnostic, got: {tamp_err}"
    );

    // Tampering the pinned `.a` inside the C++ project also fails `ComposedDependencySet::load`!
    fs::write(cpp_repo.join("third_party/lib/libcodec.a"), &tampered_bytes).unwrap();
    assert!(
        ComposedDependencySet::load(&cpp_repo, &proj.verified_dependencies).is_err(),
        "1-byte tamper in project library_path MUST fail closed"
    );
    // Restore untampered `.a`
    fs::copy(&lib_a_path, cpp_repo.join("third_party/lib/libcodec.a")).unwrap();

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL 2: C ABI signature mismatch (param type, arity, return type) fails closed!
    // -------------------------------------------------------------------------
    for bad_sig in [
        // Wrong param type (`int*` instead of `const unsigned char*`)
        "int(int*, unsigned long, unsigned char*, unsigned long)",
        // Wrong arity (missing dst_cap)
        "int(const unsigned char*, unsigned long, unsigned char*)",
        // Wrong return type (`long` instead of `int`)
        "long(const unsigned char*, unsigned long, unsigned char*, unsigned long)",
        // Dropped const qualifier on src
        "int(unsigned char*, unsigned long, unsigned char*, unsigned long)",
    ] {
        let (abi_code, _, abi_err) = run_cli(&[
            "contracts",
            "bundle",
            "import",
            "--bundle",
            bundle_dir.to_str().unwrap(),
            "--verify-library",
            lib_a_path.to_str().unwrap(),
            "--expected-symbol",
            &format!("codec_encode:{bad_sig}"),
        ]);
        assert_ne!(
            abi_code,
            ExitCode::Pass,
            "ABI mismatch `{bad_sig}` MUST fail closed"
        );
        assert!(
            abi_err.contains("ABI signature mismatch"),
            "expected ABI mismatch diagnostic for `{bad_sig}`, got: {abi_err}"
        );
        assert!(
            deps.resolve_extern_symbol("codec_encode", "C", bad_sig)
                .is_err(),
            "ComposedDependencySet must reject ABI mismatch `{bad_sig}`"
        );
    }

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL 3: Unproved / Unsupported / Violated / ToolError symbol fails closed!
    // -------------------------------------------------------------------------
    for bad_verdict in [
        ProofStatus::Unproved,
        ProofStatus::Unsupported,
        ProofStatus::Violated,
        ProofStatus::ToolError,
    ] {
        let bad_bundle_dir = tmp.path().join(format!("bad-verdict-{bad_verdict}"));
        let mut bad_manifest = exported_manifest.clone();
        bad_manifest.abi_exports = vec![ExportedAbiSymbol {
            symbol_name: "codec_encode".into(),
            linkage: "C".into(),
            signature: encode_c_sig.clone(),
            verdict: bad_verdict,
            requires: Vec::new(),
            ensures: Vec::new(),
            source_file: "src/codec.c".into(),
            source_sha256: bad_manifest.files["src/codec.c"].sha256.clone(),
            antt_receipt_sha256: "a".repeat(64),
            residual_boundary_ids: Vec::new(),
        }];
        let mut file_contents = BTreeMap::new();
        for (rel, rec) in &bad_manifest.files {
            let bytes = read_regular_bytes(&bundle_dir.join(&rec.bundle_relpath)).unwrap();
            file_contents.insert(rel.clone(), bytes);
        }
        export_replay_bundle(bad_manifest, &file_contents, &bad_bundle_dir).unwrap();

        let (bad_code, _, bad_err) = run_cli(&[
            "contracts",
            "bundle",
            "import",
            "--bundle",
            bad_bundle_dir.to_str().unwrap(),
        ]);
        assert_ne!(
            bad_code,
            ExitCode::Pass,
            "unverified symbol verdict `{bad_verdict}` MUST fail closed"
        );
        assert!(
            bad_err.contains("non-importable verdict"),
            "expected non-importable verdict error for {bad_verdict}, got: {bad_err}"
        );
        assert!(
            validate_compositional_bundle(&bad_bundle_dir, &CompositionalImportOptions::default())
                .is_err()
        );
    }

    // =========================================================================
    // 2. NEGATIVE CONTROL 4: Residual boundary propagation keeps `unconditional_proved = false`
    // =========================================================================
    let c_repo_resid = tmp.path().join("c11-codec-residual-repo");
    let (resid_run_dir, resid_lib_a, _, _) = build_c11_codec_repo(&c_repo_resid, true);
    let resid_bundle_dir = tmp.path().join("exported-c11-residual-bundle");
    let (rexp_code, rexp_out, rexp_err) = run_cli(&[
        "contracts",
        "--root",
        c_repo_resid.to_str().unwrap(),
        "bundle",
        "export",
        "--run",
        resid_run_dir.to_str().unwrap(),
        "--out",
        resid_bundle_dir.to_str().unwrap(),
        "--abi-exports",
        "--library",
        resid_lib_a.to_str().unwrap(),
        "--format",
        "json",
    ]);
    assert_eq!(rexp_code, ExitCode::Pass, "residual export failed: {rexp_err}");
    let resid_manifest: BundleManifest = serde_json::from_str(&rexp_out).unwrap();
    let resid_encode_export = resid_manifest
        .abi_exports
        .iter()
        .find(|s| s.symbol_name == "codec_encode")
        .unwrap();
    assert_eq!(resid_encode_export.verdict, ProofStatus::Conditional);
    assert_eq!(
        resid_encode_export.residual_boundary_ids,
        vec!["compiler/unchecked-codegen".to_string()]
    );

    // Import succeeds honestly with `overall_verdict == Conditional` and `unconditional_proved == false`!
    let (rimp_code, rimp_out, rimp_err) = run_cli(&[
        "contracts",
        "bundle",
        "import",
        "--bundle",
        resid_bundle_dir.to_str().unwrap(),
        "--verify-library",
        resid_lib_a.to_str().unwrap(),
        "--expected-symbol",
        &format!("codec_encode:{cpp_caller_encode_sig}"),
        "--expected-symbol",
        &format!("codec_bound:{bound_c_sig}"),
        "--format",
        "json",
    ]);
    assert_eq!(rimp_code, ExitCode::Pass, "residual import failed: {rimp_err}");
    let resid_receipt: DependencyImportReceipt = serde_json::from_str(&rimp_out).unwrap();
    resid_receipt.verify_integrity().unwrap();
    assert_eq!(resid_receipt.overall_verdict, ProofStatus::Conditional);
    assert!(!resid_receipt.unconditional_proved);
    assert_eq!(
        resid_receipt.residual_boundary_ids,
        vec!["compiler/unchecked-codegen".to_string()]
    );

    // Silent dropping of `residual_boundary_ids` on `codec_encode` MUST fail closed!
    let dropped_bundle_dir = tmp.path().join("dropped-residual-bundle");
    let mut dropped_manifest = resid_manifest.clone();
    for sym in &mut dropped_manifest.abi_exports {
        if sym.symbol_name == "codec_encode" {
            sym.residual_boundary_ids.clear();
        }
    }
    let mut resid_file_contents = BTreeMap::new();
    for (rel, rec) in &dropped_manifest.files {
        let bytes = read_regular_bytes(&resid_bundle_dir.join(&rec.bundle_relpath)).unwrap();
        resid_file_contents.insert(rel.clone(), bytes);
    }
    export_replay_bundle(dropped_manifest, &resid_file_contents, &dropped_bundle_dir).unwrap();
    let drop_err =
        validate_compositional_bundle(&dropped_bundle_dir, &CompositionalImportOptions::default())
            .unwrap_err()
            .to_string();
    assert!(
        drop_err.contains("silent residual boundary drop") || drop_err.contains("omitted target boundary"),
        "expected silent residual drop error, got: {drop_err}"
    );

    // Downstream C++ project + `contracts-gate` + `contracts scorecard` propagation!
    let caller_gate_repo = tmp.path().join("cpp-caller-gate-repo");
    fs::create_dir_all(caller_gate_repo.join("include")).unwrap();
    fs::create_dir_all(caller_gate_repo.join("contracts/bundles/libcodec")).unwrap();
    fs::create_dir_all(caller_gate_repo.join("third_party/lib")).unwrap();
    copy_dir_all(
        &resid_bundle_dir,
        &caller_gate_repo.join("contracts/bundles/libcodec"),
    );
    fs::copy(
        &resid_lib_a,
        caller_gate_repo.join("third_party/lib/libcodec.a"),
    )
    .unwrap();
    let resid_elf_sha = resid_manifest.library_artifacts[0].elf_sha256.clone();

    // Zero local `#219` boundaries in caller repo — the ONLY boundary comes from the imported C11 dependency!
    fs::write(
        caller_gate_repo.join("contracts/boundaries.toml"),
        minimal_boundary_registry_toml("cpp-caller", false),
    )
    .unwrap();
    fs::write(
        caller_gate_repo.join("include/app.hh"),
        "int app_wrapper(int x) { return x; }\n",
    )
    .unwrap();
    let app_tid = format!("clang:{}", "c".repeat(64));
    let app_bind = json!({
        "canonical_signature": "int (int)",
        "id": app_tid,
        "owner": { "file": "include/app.hh", "line": 1, "column": 5, "offset": 4 },
        "ownership": "definition",
        "profiles": { "c++23-dev": {} },
        "qualifiers": { "const": false, "exception_specification": 0, "ref": "none", "static": false },
        "template_context": [],
        "template_parameters": []
    });
    fs::write(
        caller_gate_repo.join("include/app.hh.contracts.hpp"),
        format!(
            "#pragma once\n\n//@ target app_wrapper\n//@ status ready\n//@ bind {}\n//@ pure\n//@ requires x >= 0\n//@ ensures result == x\n//@ throws false\n//@ modifies nothing\nint app_wrapper(int x);\n",
            serde_json::to_string(&app_bind).unwrap()
        ),
    )
    .unwrap();
    fs::write(
        caller_gate_repo.join("contracts/cpp-project.toml"),
        format!(
            r#"schema_version = 1

[[verified_dependencies]]
name = "libcodec"
bundle_path = "contracts/bundles/libcodec"
bundle_sha256 = "{}"
library_path = "third_party/lib/libcodec.a"
library_elf_sha256 = "{resid_elf_sha}"
"#,
            resid_manifest.bundle_sha256
        ),
    )
    .unwrap();

    let caller_proj = CppProjectConfig::load(&caller_gate_repo).unwrap();
    let caller_deps =
        ComposedDependencySet::load(&caller_gate_repo, &caller_proj.verified_dependencies).unwrap();
    assert!(!caller_deps.allows_unconditional_proved());
    let (up_verdict, up_assumps, up_bounds) = caller_deps
        .upgrade_extern_declaration(
            "codec_encode",
            "C",
            cpp_caller_encode_sig,
            ProofStatus::AssumedBoundary,
            &["ffi/libcodec".to_string()],
            &["ffi/libcodec".to_string()],
        )
        .unwrap();
    assert_eq!(up_verdict, ProofStatus::Conditional);
    assert!(up_bounds.contains(&"compiler/unchecked-codegen".to_string()));
    assert!(up_assumps
        .iter()
        .any(|a| a.contains("compiler/unchecked-codegen")));

    // Run `evaluate_coverage_gate` with `verified_dependencies`: even with 0 local boundaries
    // and a pure `Proved` local target, the imported dependency's residual boundary MUST cap
    // `overall_verdict == Conditional` and `unconditional_proved == false`!
    let mut gate_req = CoverageGateRequest::for_repo(caller_gate_repo.clone());
    gate_req.source_roots = vec!["include".into()];
    gate_req.declared_profiles.insert(
        "c++23-dev".into(),
        ProfileConfig {
            std: Some("c++23".into()),
            mode: Some("dev".into()),
            compile_commands: None,
            target_triple: Some("x86_64-unknown-linux-gnu".into()),
            features: Vec::new(),
            cargo_profile: None,
            cfgs: Vec::new(),
            rustflags: Vec::new(),
        },
    );
    gate_req.boundary_registry_path = Some(caller_gate_repo.join("contracts/boundaries.toml"));
    gate_req.require_canonical_boundaries = false;
    gate_req.verified_dependencies = caller_proj.verified_dependencies.clone();
    let prof_cfg = json!({ "profile_id": "c++23-dev", "std": "c++23", "mode": "dev" });
    gate_req.profile_reports = Some(vec![ProfileReportInput {
        id: "c++23-dev".into(),
        status: "checked".into(),
        std: Some("c++23".into()),
        mode: Some("dev".into()),
        configuration: Some(prof_cfg),
        configuration_fingerprint: None,
        source_revision: Some("b".repeat(40)),
        source_dirty: false,
        unobserved_source_files: Vec::new(),
        functions: vec![ProfileReportTarget {
            target_id: app_tid.clone(),
            qualified_name: "app_wrapper".into(),
            source_file: "include/app.hh".into(),
            annotation_status: AnnotationStatus::Ready,
            proof_status: ProofStatus::Proved,
            assumptions: Vec::new(),
            progress: Some(ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: vec!["safety never discharges progress".into()],
            }),
        }],
    }]);

    let gate_report = evaluate_coverage_gate(&gate_req).unwrap();
    assert_eq!(gate_report.exit(), ExitCode::GateFailed);
    assert!(!gate_report.whole_project_complete);
    assert!(gate_report.blockers.iter().all(|b|b.code=="expectation-unsatisfied"));
    assert_eq!(gate_report.source_verdict, ProofStatus::Conditional);
    assert!(
        !gate_report.unconditional_proved,
        "residual dependency boundary MUST keep unconditional_proved = false"
    );
    assert_eq!(gate_report.imported_dependencies.len(), 1);
    assert_eq!(
        gate_report.residual_dependency_boundaries,
        vec!["compiler/unchecked-codegen".to_string()]
    );

    // Claiming `claimed_verdict = Proved` while residual dependency boundaries exist MUST fail gate!
    let mut bad_claim_req = gate_req.clone();
    bad_claim_req.claimed_verdict = Some(ProofStatus::Proved);
    let bad_claim_rep = evaluate_coverage_gate(&bad_claim_req).unwrap();
    assert_eq!(bad_claim_rep.exit(), ExitCode::GateFailed);
    assert!(bad_claim_rep
        .blockers
        .iter()
        .any(|b| b.code == "unconditional-proved-forbidden"));

    // Scorecard reflects imported verified dependencies & residual boundaries and rejects forged `unconditional_proved: true`!
    let gate_json = serde_json::to_value(&gate_report).unwrap();
    let card = build_scorecard_from_reports(
        &gate_json,
        None,
        None,
        None,
        Some("cpp-caller".into()),
        Some("cpp".into()),
    )
    .unwrap();
    assert_eq!(card.trust.imported_verified_dependencies, 1);
    assert_eq!(
        card.trust.residual_dependency_boundaries,
        vec!["compiler/unchecked-codegen".to_string()]
    );
    assert!(!card.trust.unconditional_proved);

    let mut forged_gate_json = gate_json;
    forged_gate_json["unconditional_proved"] = json!(true);
    assert!(
        build_scorecard_from_reports(&forged_gate_json, None, None, None, None, None).is_err(),
        "scorecard MUST reject unconditional_proved=true when residual_dependency_boundaries is non-empty"
    );
}

fn copy_dir_all(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let src_path = entry.path();
        let dst_path = dst.join(entry.file_name());
        if src_path.is_dir() {
            copy_dir_all(&src_path, &dst_path);
        } else {
            fs::copy(&src_path, &dst_path).unwrap();
        }
    }
}
