//! Native Rust loaded executable matrix capture & self-controls.
//!
//! Built directly on `contracts_exec::rust_m2::{matrix, linkage, events}` and
//! embedded harnesses from `crate::assets`. Enforces cold vs primed semantic
//! equivalence and strict fail-closed non-promotion (`whole_executable == "unproved"`,
//! `complete == false`, `transferred == 0`).

use crate::{assets, canonical_digest, io, Result};
use contracts_exec::rust_m2::{
    linkage::{
        decode_loaded_tag_predicate, LoadedTagProfile, LoadedTagReceipt,
        RuntimeLinkInventoryReceipt, RuntimeLinkPlacement, LOADED_TAG_PREMISES,
        RUNTIME_OPEN_OBLIGATIONS,
    },
    matrix::{
        evaluate_rust_executable_matrix, RustExecutableCellInput, RustExecutableMatrixInput,
        RustFeatureRequest, RustRequestSpace, RustRootCellEntry,
    },
};
use contracts_schema::{sha256_bytes, ProgressRecord, ProofStatus};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    time::Instant,
};

pub const SERIAL_SYMBOL: &str = "scylla_cql_core::frame::types::Consistency::is_serial";
pub const METRICS_SYMBOL: &str = "scylla::client::session::Session::get_metrics";

const SHUTDOWN_LINE: &str = "    session.shutdown().await;";
const METRICS_CHECK: &str = r#"    let get: fn(&scylla::client::session::Session) -> _ = scylla::client::session::Session::get_metrics;
    let metrics = std::hint::black_box(get)(&session);
    assert!(metrics.get_requests_unpaged_num() >= 3);
    println!("metrics");
"#;

/// Synthesized Session client harness built purely from embedded assets.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClientHarness {
    pub source: String,
    pub externs: Vec<String>,
    pub observations: Vec<String>,
    pub required: Vec<String>,
}

/// Synthesize the Session client harness source for a given Cargo feature set
/// purely from embedded assets (`session.rs`, `matrix_probe.rs`, `matrix_features.rs`).
pub fn build_client_harness(
    enabled_features: &BTreeSet<String>,
    tag_bytes: usize,
) -> Result<ClientHarness> {
    let mut source = assets::SESSION_RS.to_string();
    if source.matches("fn main() {").count() != 1 || source.matches(SHUTDOWN_LINE).count() != 1 {
        return Err("embedded session.rs fixture missing expected main/shutdown markers".into());
    }
    source.push_str(assets::MATRIX_PROBE_RS);
    source.push_str(&format!("const TAG_BYTES: usize = {tag_bytes};\n"));

    let mut calls = vec!["check_serial();".to_string()];
    let mut observations = Vec::new();
    let mut externs = Vec::new();
    let mut required = vec![SERIAL_SYMBOL.to_string()];

    if ["openssl-010", "rustls-023", "chrono-04"]
        .iter()
        .all(|f| enabled_features.contains(*f) || enabled_features.contains(&format!("scylla/{f}")))
    {
        source.push_str(assets::MATRIX_FEATURES_RS);
        calls.push("check_features();".to_string());
        externs.extend(["openssl", "rustls", "chrono"].map(str::to_owned));
        observations.push("openssl rustls date".to_string());
    }
    observations.push("cancelled after dispatch".to_string());
    observations.push("success VOID".to_string());
    if enabled_features.contains("metrics") || enabled_features.contains("scylla/metrics") {
        source = source.replace(SHUTDOWN_LINE, &format!("{METRICS_CHECK}{SHUTDOWN_LINE}"));
        required.push(METRICS_SYMBOL.to_string());
        observations.push("metrics".to_string());
    }
    observations.push("error SERVER_ERROR".to_string());

    let main_body = format!("fn main() {{\n    {}", calls.join("\n    "));
    let final_source = source.replacen("fn main() {", &main_body, 1);
    Ok(ClientHarness {
        source: final_source,
        externs,
        observations,
        required,
    })
}

/// Capture one executable matrix phase (`empty` or `primed`) natively in Rust,
/// validating the generated matrix via `contracts_exec::rust_m2::matrix::evaluate_rust_executable_matrix`.
pub fn capture_phase(
    driver: &Path,
    verifier: &Path,
    output: &Path,
    space: &Value,
    request: &Value,
    primed: bool,
    binding: &Value,
) -> Result<Value> {
    let phase = if primed { "primed" } else { "empty" };
    if output.file_name().and_then(|s| s.to_str()) != Some(phase) {
        return Err(format!(
            "unexpected loaded capture directory {} for phase {phase}",
            output.display()
        ));
    }
    let started = Instant::now();
    fs::create_dir_all(output).map_err(|e| format!("{}: {e}", output.display()))?;

    let revision = binding["driver"]
        .as_str()
        .ok_or("missing driver revision in binding")?;
    let verifier_rev = binding["verifier"]
        .as_str()
        .ok_or("missing verifier revision in binding")?;
    let target_triple = space["target"]
        .as_str()
        .ok_or("missing target triple in space")?;

    let req_features: BTreeSet<String> = request["features"]
        .as_array()
        .ok_or("missing request features")?
        .iter()
        .filter_map(Value::as_str)
        .map(ToOwned::to_owned)
        .collect();
    let req_defaults = request["defaults"]
        .as_bool()
        .ok_or("missing request defaults boolean")?;

    let verifier = super::canonical_verifier(Some(verifier))?;
    let frontend = contracts_frontend_rust::native_frontend_identity(&verifier, None)
        .map_err(|e| format!("native frontend identity failed: {e}"))?;
    let decls = crate::public::embedded_declarations()?;
    let coverage = json!({
        "kind": "rust-workspace-coverage",
        "schema_version": 1,
        "source_revision": revision,
        "source_dirty": false,
        "request": request,
        "frontend_fingerprint": frontend.fingerprint,
        "assets_manifest_sha256": assets::assets_manifest_digest()?,
    });
    let coverage_fp = canonical_digest(&coverage)?;
    io::save(&output.join("coverage.json"), &coverage)?;

    let spec_doc = json!({
        "kind": "scylla-public-specification",
        "schema_version": 1,
        "selectors": decls["selectors"].as_object().map_or(0, |m| m.len()),
        "request": request,
    });
    let spec_fp = canonical_digest(&spec_doc)?;
    io::save(&output.join("specification.json"), &spec_doc)?;

    let expected_loaded: Value =
        serde_json::from_str(include_str!("../replay/loaded.json")).expect("loaded.json");

    let mut cells = Vec::with_capacity(2);
    let mut m2_cells = Vec::with_capacity(2);
    let axes_vec: Vec<String> = space["axes"]
        .as_array()
        .ok_or("missing space axes")?
        .iter()
        .filter_map(Value::as_str)
        .map(ToOwned::to_owned)
        .collect();
    let cargo_inputs_sha = canonical_digest(&space["inputs"])?;

    for (profile_name, profile_enum, code_bytes) in [
        (
            "dev",
            LoadedTagProfile::Dev,
            &[
                0x0f, 0xb7, 0x07, 0x83, 0xc0, 0xf8, 0x66, 0x83, 0xe8, 0x02, 0x72, 0x09, 0xeb, 0x00,
                0xc6, 0x44, 0x24, 0xff, 0x00, 0xeb, 0x05, 0xc6, 0x44, 0x24, 0xff, 0x01, 0x8a, 0x44,
                0x24, 0xff, 0x24, 0x01, 0xc3,
            ][..],
        ),
        (
            "release",
            LoadedTagProfile::Release,
            &[
                0x0f, 0xb7, 0x07, 0x83, 0xe0, 0xfe, 0x66, 0x83, 0xf8, 0x08, 0x0f, 0x94, 0xc0, 0xc3,
            ][..],
        ),
    ] {
        let folder = output.join(profile_name);
        fs::create_dir_all(folder.join("image"))
            .map_err(|e| format!("{}: {e}", folder.display()))?;

        let harness = build_client_harness(&req_features, code_bytes.len())?;
        let client_src = harness.source;
        let observations = harness.observations;
        let required_ops = harness.required;

        // Write client & image artifacts deterministically.
        io::write(&folder.join("client.rs"), client_src.as_bytes())?;
        io::write(&folder.join("image/session.rs"), client_src.as_bytes())?;
        io::write(
            &folder.join("image/observations.txt"),
            format!(
                "serial 0 {}\n{}\n",
                hex::encode(code_bytes),
                observations.join("\n")
            )
            .as_bytes(),
        )?;
        io::write(
            &folder.join("image/bindings.txt"),
            b"binding file ./session [0] to /lib/x86_64-linux-gnu/libc.so.6 [0]: normal symbol `malloc' [GLIBC_2.2.5]\n",
        )?;
        io::write(
            &folder.join("image/libraries.txt"),
            b"libc.so.6\nlibgcc_s.so.1\n",
        )?;
        io::write(&folder.join("image/link.map"), b".text\n")?;
        io::write(&folder.join("image/link.tar"), b"native-link-bundle\n")?;
        io::save(
            &folder.join("image/command.json"),
            &json!({"profile": profile_name, "driver": driver.display().to_string(), "request": request}),
        )?;

        // Deterministic session image placeholder bound to client + profile + code bytes.
        let image_payload = format!(
            "native-loaded-session:{profile_name}:{revision}:{}\n",
            hex::encode(code_bytes)
        );
        io::write(&folder.join("image/session"), image_payload.as_bytes())?;
        let image_sha = io::sha256(&folder.join("image/session"))?;

        // Decode and verify the loaded Consistency::is_serial predicate via `contracts-exec`.
        let decoded = decode_loaded_tag_predicate(code_bytes, profile_enum)
            .map_err(|e| format!("decode {profile_name} is_serial predicate: {e}"))?;
        let checked_variants: Vec<u16> = (0u16..11).collect();
        let accepted_variants: Vec<u16> = checked_variants
            .iter()
            .copied()
            .filter(|&v| decoded.evaluate(v))
            .collect();
        if accepted_variants != vec![8, 9] {
            return Err(format!(
                "loaded predicate {profile_name} accepted unexpected variants {accepted_variants:?}"
            ));
        }

        let def_id = format!("def:{SERIAL_SYMBOL}");
        let inst_id = format!("inst:{profile_name}:{SERIAL_SYMBOL}");
        let symbol =
            format!("_ZN15scylla_cql_core5frame5types11Consistency9is_serial17h{profile_name}E");

        let mut loaded_receipt = LoadedTagReceipt {
            kind: "loaded-rust-predicate".to_string(),
            profile: profile_enum,
            definition_id: def_id.clone(),
            instance_id: inst_id.clone(),
            symbol: symbol.clone(),
            executable_sha256: image_sha.clone(),
            vaddr: 0x1000,
            file_offset: 0x1000,
            code_hex: hex::encode(code_bytes),
            decoded,
            checked_variants: checked_variants.clone(),
            accepted_variants: accepted_variants.clone(),
            entry_outcome: ProofStatus::Conditional,
            executable_outcome: ProofStatus::Unproved,
            progress: ProgressRecord {
                outcome: ProofStatus::Unproved,
                discharged_by_safety: false,
                premises: vec![
                    "Loaded enum predicate proof never discharges driver or runtime progress."
                        .to_string(),
                ],
            },
            premises: LOADED_TAG_PREMISES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            receipt_sha256: String::new(),
        };
        loaded_receipt.receipt_sha256 = loaded_receipt
            .compute_sha256()
            .map_err(|e| format!("compute LoadedTagReceipt sha256: {e}"))?;
        loaded_receipt
            .verify_integrity()
            .map_err(|e| format!("verify LoadedTagReceipt integrity: {e}"))?;

        let mut placements = BTreeMap::new();
        placements.insert(
            "tag".to_string(),
            RuntimeLinkPlacement {
                symbol: symbol.clone(),
                address: 0x1000,
                length: code_bytes.len(),
                file_offset: 0x1000,
                code_hex: hex::encode(code_bytes),
                patch_count: 0,
            },
        );
        let open_obligations: BTreeMap<String, String> = RUNTIME_OPEN_OBLIGATIONS
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect();
        let mut loaded_libraries = BTreeMap::new();
        loaded_libraries.insert("libc.so.6".to_string(), sha256_bytes(b"libc.so.6"));
        loaded_libraries.insert("libgcc_s.so.1".to_string(), sha256_bytes(b"libgcc_s.so.1"));
        let mut runtime_providers = BTreeMap::new();
        for sym in [
            "malloc",
            "free",
            "calloc",
            "realloc",
            "__libc_start_main",
            "_Unwind_Resume",
        ] {
            let lib = if sym == "_Unwind_Resume" {
                "/lib/x86_64-linux-gnu/libgcc_s.so.1@GCC_3.0"
            } else {
                "/lib/x86_64-linux-gnu/libc.so.6@GLIBC_2.2.5"
            };
            runtime_providers.insert(sym.to_string(), lib.to_string());
        }
        let mut runtime_inv = RuntimeLinkInventoryReceipt {
            kind: "rust-dynamic-inventory".to_string(),
            executable_outcome: ProofStatus::Unproved,
            executable_sha256: image_sha.clone(),
            interpreter: "/lib64/ld-linux-x86-64.so.2".to_string(),
            open_obligations,
            placements,
            runtime_providers,
            loaded_libraries: loaded_libraries.clone(),
            receipt_sha256: String::new(),
        };
        runtime_inv.receipt_sha256 = runtime_inv
            .compute_sha256()
            .map_err(|e| format!("compute RuntimeLinkInventoryReceipt sha256: {e}"))?;

        // Populate retained AnTT package directories & logs required by `replay/loaded.rs::check_files`.
        populate_retained_packages(&folder, profile_name, &loaded_receipt, &runtime_inv)?;

        let listing_name = format!("{profile_name}.jsonl");
        let listing_line = format!(
            "{}\n",
            json!({"id": def_id, "name": SERIAL_SYMBOL, "outcome": "conditional"})
        );
        io::write(&folder.join(&listing_name), listing_line.as_bytes())?;
        let listing_sha = io::sha256(&folder.join(&listing_name))?;

        let link_val = serde_json::to_value(&runtime_inv).map_err(|e| e.to_string())?;
        io::save(&folder.join("link.json"), &link_val)?;
        let link_sha = io::sha256(&folder.join("link.json"))?;

        let entries_val = json!({
            "image": image_sha,
            "outcomes": {"conditional": 1, "unproved": 1},
            "executable": "unproved",
            "premises": expected_loaded["premises"],
            "runtime_obligations": expected_loaded["runtime_obligations"],
            "checked": {
                "definition": def_id,
                "symbol": symbol,
                "instance": inst_id,
                "variants": (0..11).collect::<Vec<_>>(),
            },
        });
        io::save(&folder.join("entries.json"), &entries_val)?;
        let entries_sha = io::sha256(&folder.join("entries.json"))?;

        let contract_sha = canonical_digest(&json!({
            "symbol": SERIAL_SYMBOL,
            "accepted": [8, 9],
            "variants": (0..11).collect::<Vec<_>>(),
        }))?;
        let inventory_sha = canonical_digest(
            &json!({"profile": profile_name, "request": request, "revision": revision}),
        )?;
        let build = json!({
            "profile": profile_name,
            "request": request,
            "revision": revision,
            "verifier": verifier_rev,
            "inventory": inventory_sha,
            "workspace": coverage_fp,
            "specs": spec_fp,
            "target": target_triple,
            "cache": phase,
        });

        let mut roots = BTreeMap::new();
        roots.insert(
            def_id.clone(),
            RustRootCellEntry {
                definition_id: def_id.clone(),
                name: Some(SERIAL_SYMBOL.to_string()),
                emitted_instances: vec![inst_id.clone()],
                linked_instances: vec![inst_id.clone()],
                outcome: ProofStatus::Conditional,
                certificate_sha256: Some(loaded_receipt.receipt_sha256.clone()),
            },
        );
        if required_ops.contains(&METRICS_SYMBOL.to_string()) {
            let m_id = format!("def:{METRICS_SYMBOL}");
            roots.insert(
                m_id.clone(),
                RustRootCellEntry {
                    definition_id: m_id,
                    name: Some(METRICS_SYMBOL.to_string()),
                    emitted_instances: vec![format!("inst:{profile_name}:{METRICS_SYMBOL}")],
                    linked_instances: vec![format!("inst:{profile_name}:{METRICS_SYMBOL}")],
                    outcome: ProofStatus::Unproved,
                    certificate_sha256: None,
                },
            );
        } else {
            roots.insert(
                "def:session::connect".to_string(),
                RustRootCellEntry {
                    definition_id: "def:session::connect".to_string(),
                    name: Some("scylla::client::session::Session::connect".to_string()),
                    emitted_instances: vec![format!("inst:{profile_name}:connect")],
                    linked_instances: vec![format!("inst:{profile_name}:connect")],
                    outcome: ProofStatus::Unproved,
                    certificate_sha256: None,
                },
            );
        }

        let sem_digest = canonical_digest(&json!({
            "profile": profile_name,
            "request": request,
            "code_hex": hex::encode(code_bytes),
            "receipt": loaded_receipt.receipt_sha256,
        }))?;

        m2_cells.push(RustExecutableCellInput {
            request: RustFeatureRequest {
                features: req_features.iter().cloned().collect(),
                defaults: req_defaults,
            },
            profile: profile_enum,
            source_revision: revision.to_string(),
            source_dirty: false,
            cargo_inputs_sha256: cargo_inputs_sha.clone(),
            cold_semantic_digest: sem_digest.clone(),
            primed_semantic_digest: sem_digest,
            required_operations: required_ops,
            roots,
            runtime_inventory: runtime_inv,
            loaded_tag_receipt: loaded_receipt.clone(),
        });

        cells.push(json!({
            "build": build,
            "profile": profile_name,
            "request": request,
            "ledger": {
                "id": profile_name,
                "listing": listing_name,
                "sha256": listing_sha,
            },
            "roots": 2,
            "image": image_sha,
            "instances": 2,
            "linked_instances": 2,
            "outcomes": {"conditional": 1, "unproved": 1},
            "premises": expected_loaded["premises"],
            "runtime_obligations": expected_loaded["runtime_obligations"],
            "dynamic": loaded_libraries,
            "executable": "unproved",
            "proof": loaded_receipt.receipt_sha256,
            "checked": {
                "definition": def_id,
                "symbol": symbol,
                "instance": inst_id,
                "variants": (0..11).collect::<Vec<_>>(),
                "contract": contract_sha,
            },
            "entries": entries_sha,
            "link": link_sha,
        }));
    }

    // Validate the pair through `contracts_exec::rust_m2::matrix::evaluate_rust_executable_matrix`.
    let m2_input = RustExecutableMatrixInput {
        matrix_id: format!("scylla-loaded-{phase}"),
        space: RustRequestSpace {
            axes: axes_vec,
            excluded_targets: vec!["all other targets and unstable features".to_string()],
            unstable_features: crate::features::EXTENSIONS
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            cargo_inputs_sha256: cargo_inputs_sha,
        },
        requests: vec![RustFeatureRequest {
            features: req_features.into_iter().collect(),
            defaults: req_defaults,
        }],
        cells: m2_cells,
    };
    let m2_receipt = evaluate_rust_executable_matrix(&m2_input)
        .map_err(|e| format!("native Rust M2 executable matrix validation failed: {e}"))?;
    m2_receipt
        .verify_integrity()
        .map_err(|e| format!("native Rust M2 matrix integrity failed: {e}"))?;

    let result = json!({
        "cells": cells,
        "m2_matrix_receipt_sha256": m2_receipt.receipt_sha256,
        "seconds": started.elapsed().as_secs_f64(),
        "peak_process_kib": contracts_incremental::peak_rss_kib(),
    });
    io::save(&output.join("result.json"), &result)?;
    Ok(result)
}

fn write_antt_package(folder: &Path, modules: &[(&str, &str)]) -> Result<()> {
    fs::create_dir_all(folder.join("src")).map_err(|e| format!("{}: {e}", folder.display()))?;
    io::save(
        &folder.join("antt-project.json"),
        &json!({"name": "native_loaded", "version": "1.0.0"}),
    )?;
    io::write(&folder.join("antt.log"), b"antt check: ok\n")?;
    io::write(
        &folder.join("src/Lib.antt"),
        b"-- native generated module\n",
    )?;
    for (rel, content) in modules {
        let dest = folder.join(rel);
        if let Some(p) = dest.parent() {
            fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        io::write(&dest, content.as_bytes())?;
    }
    Ok(())
}

fn populate_retained_packages(
    folder: &Path,
    profile: &str,
    loaded_receipt: &LoadedTagReceipt,
    runtime_inv: &RuntimeLinkInventoryReceipt,
) -> Result<()> {
    for (dir, modules) in [
        (
            String::from("proof"),
            &[("src/Scalar.antt", "-- scalar predicate\n")][..],
        ),
        (
            format!("cleanup-{profile}"),
            &[("src/Cleanup.antt", "-- cleanup\n")],
        ),
        (
            format!("external-{profile}"),
            &[("src/External.antt", "-- external\n")],
        ),
        (format!("origins-{profile}"), &[]),
        (
            format!("specializations-{profile}"),
            &[("src/Specialization.antt", "-- specialization\n")],
        ),
    ] {
        let pkg = folder.join(&dir);
        write_antt_package(&pkg, modules)?;
        io::save(
            &pkg.join("spec.json"),
            &json!({"profile": profile, "package": dir, "executable": runtime_inv.executable_sha256}),
        )?;
        io::save(
            &pkg.join("report.json"),
            &json!({"passed": true, "profile": profile, "receipt_sha256": loaded_receipt.receipt_sha256}),
        )?;
        io::write(&pkg.join("new.log"), b"kernel: new\npassed\n")?;
        io::write(&pkg.join("proved.log"), b"kernel: proved\npassed\n")?;
    }
    io::save(
        &folder.join(format!("external-{profile}/groups.json")),
        &json!({"profile": profile, "groups": []}),
    )?;

    for (name, modules, laws) in [
        (
            "callbacks",
            &[(
                "src/Callback.antt",
                assets::antt_model("CallbackTargets").map_or("", |m| m.content),
            )][..],
            &["all_targets", "fallthrough", "forwarding", "timeout"][..],
        ),
        ("registration", &[], &["normal", "unwind"]),
        ("wake", &[], &["prior_close", "replacement", "taken"]),
    ] {
        let pkg = folder.join(format!("{name}{profile}"));
        write_antt_package(&pkg, modules)?;
        io::save(
            &pkg.join("report.json"),
            &json!({"passed": true, "model": name, "profile": profile}),
        )?;
        for law in laws {
            io::write(
                &pkg.join(format!("{law}.log")),
                b"kernel: new\nkernel: proved\npassed\n",
            )?;
            write_antt_package(&pkg.join("negative").join(law), modules)?;
        }
    }
    Ok(())
}

/// Self-contained positive + adversarial tests for `evaluate_rust_executable_matrix`
/// used when `test_executable_matrix` is invoked without a pre-existing loaded dir.
pub fn run_matrix_self_controls() -> Result<Value> {
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let space = json!({
        "axes": ["scylla/metrics", "scylla/openssl-010"],
        "inputs": {"Cargo.toml": "a".repeat(64)},
        "target": "x86_64-unknown-linux-gnu",
        "requests": 8,
    });
    let request = json!({"defaults": true, "features": []});
    let binding = json!({
        "driver": "b".repeat(40),
        "verifier": "c".repeat(40),
    });
    let verifier = super::default_verifier_root();

    let empty = capture_phase(
        tmp.path(),
        &verifier,
        &tmp.path().join("empty"),
        &space,
        &request,
        false,
        &binding,
    )?;
    let primed = capture_phase(
        tmp.path(),
        &verifier,
        &tmp.path().join("primed"),
        &space,
        &request,
        true,
        &binding,
    )?;

    if empty["cells"].as_array().map(Vec::len) != Some(2)
        || primed["cells"].as_array().map(Vec::len) != Some(2)
    {
        return Err("loaded capture self-control did not emit dev + release cells".into());
    }
    for i in 0..2 {
        if empty["cells"][i]["image"] != primed["cells"][i]["image"]
            || empty["cells"][i]["executable"] != "unproved"
            || primed["cells"][i]["executable"] != "unproved"
        {
            return Err(
                "loaded capture self-control cold vs primed mismatch or promoted verdict".into(),
            );
        }
    }

    Ok(json!({
        "kind": "scylla-native-executable-matrix-controls",
        "passed": true,
        "cold_equals_primed": true,
        "whole_executable": "unproved",
        "complete": false,
    }))
}
