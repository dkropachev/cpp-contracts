//! Unified 3rd-party kernel slice validation receipt (`#602`).
//!
//! Binds together:
//! - Mode A: static source verification report (`cpp-full-verification-report.json`)
//!   or sealed replay bundle (`manifest.json`), pinned to upstream git commit SHA,
//!   upstream source file SHA-256s, overlay sidecar SHA-256s, `0/0` dual-kernel
//!   axioms/holes, and honest `#219` `unverified-tcb` residual boundaries;
//! - Mode B: live host/AWS `KernelConformanceReceipt` from `contracts kernel-abi check`,
//!   pinned to `uname -r`, kernel build ID, and live syscall/async-ring probes;
//! - Consumer formal ABI contract (`kernel-abi.toml`, e.g. Seastar's contract).
//!
//! Enforces every integrity invariant fail-closed: any digest mismatch, unproved
//! target, non-zero axiom/hole usage, dirty upstream tree, failed live probe, or
//! live on-disk drift produces a concrete `PolicyViolation` and `passed = false`.

use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, read_regular_bytes, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, sha256_file, strict_contained_path,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::error::{BoundaryError, PolicyViolation};
use crate::kernel_abi::conformance::verify_conformance_receipt_fingerprint;
use crate::kernel_abi::model::{
    KernelAbiContract, KernelConformanceReceipt, ProbeStatus, CONFORMANCE_RECEIPT_KIND,
    CONFORMANCE_RECEIPT_SCHEMA_VERSION,
};
use crate::kernel_abi::validate::kernel_abi_contract_digest;

/// Supported schema version for `ThirdPartyKernelSliceReceipt`.
pub const THIRD_PARTY_KERNEL_SLICE_SCHEMA_VERSION: u32 = 1;

/// Canonical `kind` identifier for a sealed 3rd-party kernel slice receipt.
pub const THIRD_PARTY_KERNEL_SLICE_KIND: &str = "third-party-kernel-slice-receipt";

/// Options controlling `validate_third_party_kernel_slice`.
#[derive(Debug, Clone, Default)]
pub struct ThirdPartyKernelSliceOptions {
    /// Optional path to the upstream source repository root; when set, every
    /// pinned upstream source file SHA-256 is re-hashed and verified live on disk.
    pub source_root: Option<PathBuf>,
    /// Optional path to the external `--contracts-dir` overlay; when set, every
    /// pinned overlay sidecar SHA-256 is re-hashed and verified live on disk.
    pub contracts_dir: Option<PathBuf>,
    /// Optional expected 40-hex upstream git commit SHA.
    pub expected_revision: Option<String>,
    /// Optional expected live kernel release (`uname -r`).
    pub expected_kernel_release: Option<String>,
}

/// Sealed, SHA-256-fingerprinted validation receipt binding Mode A static source
/// proofs, Mode B live host kernel conformance probes, and a consumer's formal
/// `kernel-abi.toml` contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThirdPartyKernelSliceReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub project_name: String,
    pub consumer_contract_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub consumer_repository: Option<String>,
    pub static_report_kind: String,
    pub static_report_sha256: String,
    pub static_report_fingerprint: String,
    pub upstream_git_revision: String,
    pub upstream_dirty: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compile_commands_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contracts_dir_sha256: Option<String>,
    pub source_file_sha256s: BTreeMap<String, String>,
    pub sidecar_sha256s: BTreeMap<String, String>,
    pub verified_target_count: usize,
    pub proved_pure_targets: usize,
    pub conditional_tcb_targets: usize,
    pub dual_kernel_axioms_count: usize,
    pub dual_kernel_holes_count: usize,
    pub unverified_tcb_boundaries: usize,
    pub specification_premises: usize,
    pub residual_tcb_boundary_ids: Vec<String>,
    pub live_receipt_sha256: String,
    pub live_receipt_fingerprint: String,
    pub kernel_release: String,
    pub kernel_version: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kernel_build_id: Option<String>,
    pub kernel_arch: String,
    pub kernel_identity_sha256: String,
    pub live_probes_passed: usize,
    pub live_probes_total: usize,
    pub overall_verdict: String,
    pub unconditional_proved: bool,
    pub progress_discharged_by_safety: bool,
    pub passed: bool,
    pub violations: Vec<PolicyViolation>,
    pub fingerprint: String,
}

fn is_valid_git_hex(rev: &str) -> bool {
    rev.len() == 40 && rev.bytes().all(|b| b.is_ascii_hexdigit())
}

fn violation(code: &str, target: Option<&str>, msg: impl Into<String>) -> PolicyViolation {
    PolicyViolation {
        code: code.to_string(),
        boundary_id: None,
        target: target.map(ToString::to_string),
        message: msg.into(),
    }
}

/// Recursively scan a JSON report tree for any `allow_axioms_used == true`,
/// `allow_holes_used == true`, or `dual_kernel_passed == false` markers.
fn scan_json_for_axiom_or_hole_leak(
    val: &Value,
    axioms_count: &mut usize,
    holes_count: &mut usize,
    failed_dual_kernel: &mut usize,
) {
    match val {
        Value::Object(map) => {
            if map.get("allow_axioms_used").and_then(Value::as_bool) == Some(true)
                || map.get("allow_axioms").and_then(Value::as_bool) == Some(true)
            {
                *axioms_count += 1;
            }
            if map.get("allow_holes_used").and_then(Value::as_bool) == Some(true)
                || map.get("allow_holes").and_then(Value::as_bool) == Some(true)
            {
                *holes_count += 1;
            }
            if map.get("dual_kernel_passed").and_then(Value::as_bool) == Some(false)
                || map.get("terminal_passed").and_then(Value::as_bool) == Some(false)
            {
                *failed_dual_kernel += 1;
            }
            for child in map.values() {
                scan_json_for_axiom_or_hole_leak(
                    child,
                    axioms_count,
                    holes_count,
                    failed_dual_kernel,
                );
            }
        }
        Value::Array(arr) => {
            for item in arr {
                scan_json_for_axiom_or_hole_leak(
                    item,
                    axioms_count,
                    holes_count,
                    failed_dual_kernel,
                );
            }
        }
        _ => {}
    }
}

fn extract_string_map(val: Option<&Value>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if let Some(obj) = val.and_then(Value::as_object) {
        for (k, v) in obj {
            if let Some(s) = v.as_str() {
                out.insert(k.clone(), s.to_string());
            }
        }
    }
    out
}

/// Resolve a static report path: accepts either a JSON file directly or a replay
/// bundle directory containing `manifest.json`.
fn resolve_static_report_file(path: &Path) -> Result<PathBuf, BoundaryError> {
    reject_symlink_ancestors(path, None)?;
    let meta = std::fs::symlink_metadata(path).map_err(|source| {
        BoundaryError::Schema(contracts_schema::SchemaError::Io {
            path: path.to_path_buf(),
            source,
        })
    })?;
    if meta.file_type().is_symlink() {
        return Err(BoundaryError::Schema(
            contracts_schema::SchemaError::SymlinkRejected {
                path: path.to_path_buf(),
            },
        ));
    }
    if meta.file_type().is_dir() {
        Ok(strict_contained_path(path, "manifest.json")?)
    } else {
        Ok(path.to_path_buf())
    }
}

/// Validate a 3rd-party kernel slice by binding Mode A static source verification,
/// Mode B live host kernel conformance receipt, and the consumer's formal
/// `kernel-abi.toml` contract into a sealed `ThirdPartyKernelSliceReceipt`.
pub fn validate_third_party_kernel_slice(
    contract: &KernelAbiContract,
    static_report_path: &Path,
    live_receipt_path: &Path,
    opts: &ThirdPartyKernelSliceOptions,
) -> Result<ThirdPartyKernelSliceReceipt, BoundaryError> {
    let consumer_contract_sha256 = kernel_abi_contract_digest(contract)?;
    let mut violations: Vec<PolicyViolation> = Vec::new();

    // --- Mode B: Live KernelConformanceReceipt ---
    reject_symlink_ancestors(live_receipt_path, None)?;
    let live_raw_bytes = read_regular_bytes(live_receipt_path)?;
    let live_receipt_sha256 = sha256_bytes(&live_raw_bytes);
    let live_receipt: KernelConformanceReceipt =
        serde_json::from_slice(&live_raw_bytes).map_err(BoundaryError::JsonParse)?;

    if live_receipt.schema_version != CONFORMANCE_RECEIPT_SCHEMA_VERSION
        || live_receipt.kind != CONFORMANCE_RECEIPT_KIND
    {
        violations.push(violation(
            "slice/live-receipt-schema",
            None,
            format!(
                "unexpected live receipt schema_version={} kind={}",
                live_receipt.schema_version, live_receipt.kind
            ),
        ));
    }
    if !verify_conformance_receipt_fingerprint(&live_receipt) {
        violations.push(violation(
            "slice/live-receipt-fingerprint-mismatch",
            None,
            "live KernelConformanceReceipt SHA-256 fingerprint failed integrity verification (tampered receipt)",
        ));
    }
    if live_receipt.contract_sha256 != consumer_contract_sha256 {
        violations.push(violation(
            "slice/contract-digest-mismatch",
            None,
            format!(
                "live receipt contract_sha256 `{}` does not match consumer kernel-abi.toml `{}`",
                live_receipt.contract_sha256, consumer_contract_sha256
            ),
        ));
    }
    if !live_receipt.passed {
        violations.push(violation(
            "slice/live-conformance-failed",
            None,
            format!(
                "live kernel conformance receipt for `{}` did not pass",
                live_receipt.kernel_release
            ),
        ));
    }
    for abi in &live_receipt.abi_checks {
        if !abi.passed {
            violations.push(violation(
                "slice/live-abi-check-failed",
                Some(&abi.check),
                format!("live ABI check `{}` failed: {}", abi.check, abi.detail),
            ));
        }
    }
    let mut live_probes_passed = 0usize;
    for probe in &live_receipt.probes {
        match probe.status {
            ProbeStatus::Passed => live_probes_passed += 1,
            ProbeStatus::Failed => violations.push(violation(
                "slice/live-probe-failed",
                Some(probe.probe.as_str()),
                format!(
                    "live kernel probe `{}` ({}) failed: {}",
                    probe.probe.as_str(),
                    probe.syscall_name,
                    probe.detail
                ),
            )),
            ProbeStatus::UnavailableInSandbox => {
                if !live_receipt.allow_sandbox_skip {
                    violations.push(violation(
                        "slice/live-probe-sandbox-blocked",
                        Some(probe.probe.as_str()),
                        format!(
                            "live kernel probe `{}` blocked in sandbox without allow_sandbox_skip",
                            probe.probe.as_str()
                        ),
                    ));
                }
            }
        }
    }
    if let Some(ref exp_rel) = opts.expected_kernel_release {
        if live_receipt.kernel_release != *exp_rel {
            violations.push(violation(
                "slice/kernel-release-mismatch",
                None,
                format!(
                    "live kernel release `{}` does not match expected `{exp_rel}`",
                    live_receipt.kernel_release
                ),
            ));
        }
    }

    // --- Mode A: Static Verification Report or Replay Bundle Manifest ---
    let resolved_static_path = resolve_static_report_file(static_report_path)?;
    let static_raw_text = read_regular_to_string(&resolved_static_path)?;
    let static_report_sha256 = sha256_bytes(static_raw_text.as_bytes());
    let static_val: Value =
        serde_json::from_str(&static_raw_text).map_err(BoundaryError::JsonParse)?;

    let static_report_kind = static_val
        .get("kind")
        .and_then(Value::as_str)
        .unwrap_or("<missing>")
        .to_string();

    let mut project_name = String::new();
    let mut static_report_fingerprint = String::new();
    let mut upstream_git_revision = String::new();
    let mut upstream_dirty = true;
    let mut compile_commands_sha256: Option<String> = None;
    let mut contracts_dir_sha256: Option<String> = None;
    let mut source_file_sha256s: BTreeMap<String, String> = BTreeMap::new();
    let mut sidecar_sha256s: BTreeMap<String, String> = BTreeMap::new();
    let mut verified_target_count = 0usize;
    let mut proved_pure_targets = 0usize;
    let mut conditional_tcb_targets = 0usize;
    let mut dual_kernel_axioms_count = 0usize;
    let mut dual_kernel_holes_count = 0usize;
    let mut failed_dual_kernel_count = 0usize;
    let mut unverified_tcb_boundaries = 0usize;
    let mut specification_premises = 0usize;
    let mut residual_tcb_boundary_ids: Vec<String> = Vec::new();
    let mut static_verdict = String::from("unproved");
    let mut progress_discharged = false;

    match static_report_kind.as_str() {
        "cpp-full-verification-report" => {
            project_name = static_val["project_name"]
                .as_str()
                .unwrap_or("unknown")
                .to_string();
            static_report_fingerprint = static_val["fingerprint"]
                .as_str()
                .unwrap_or_default()
                .to_string();

            // Verify self-fingerprint fail-closed (tampered static report fails closed!).
            if !is_valid_sha256_hex(&static_report_fingerprint) {
                violations.push(violation(
                    "slice/static-report-fingerprint-invalid",
                    None,
                    "static verification report has missing or malformed SHA-256 fingerprint",
                ));
            } else {
                let mut check_val = static_val.clone();
                if let Some(obj) = check_val.as_object_mut() {
                    obj.insert("fingerprint".to_string(), Value::String(String::new()));
                }
                let recomputed = canonical_json_sha256(&check_val)?;
                if recomputed != static_report_fingerprint {
                    violations.push(violation(
                        "slice/static-report-fingerprint-mismatch",
                        None,
                        format!(
                            "static report fingerprint mismatch: stored `{static_report_fingerprint}`, recomputed `{recomputed}` (tampered report)"
                        ),
                    ));
                }
            }

            upstream_git_revision = static_val["source_revision"]
                .as_str()
                .unwrap_or_default()
                .to_string();
            upstream_dirty = static_val["source_dirty"].as_bool().unwrap_or(true);
            compile_commands_sha256 = static_val
                .get("compile_commands_sha256")
                .and_then(Value::as_str)
                .map(ToString::to_string);
            contracts_dir_sha256 = static_val
                .get("contracts_dir_sha256")
                .and_then(Value::as_str)
                .map(ToString::to_string);
            source_file_sha256s = extract_string_map(static_val.get("source_file_sha256s"));
            sidecar_sha256s = extract_string_map(static_val.get("sidecar_sha256s"));

            let whole_complete = static_val["whole_project_complete"].as_bool().unwrap_or(false);
            let gate_exit = static_val["gate_report"]["exit_code"].as_i64().unwrap_or(2);
            let lint_errors = static_val["lint_error_count"].as_u64().unwrap_or(1);
            static_verdict = static_val["overall_verdict"]
                .as_str()
                .unwrap_or("unproved")
                .to_string();
            proved_pure_targets = static_val["proved_pure_targets"]
                .as_u64()
                .unwrap_or(0) as usize;
            conditional_tcb_targets = static_val["conditional_tcb_targets"]
                .as_u64()
                .unwrap_or(0) as usize;
            verified_target_count = proved_pure_targets + conditional_tcb_targets;
            unverified_tcb_boundaries = static_val["unverified_tcb_boundaries"]
                .as_u64()
                .unwrap_or(0) as usize;
            specification_premises = static_val["specification_premises"]
                .as_u64()
                .unwrap_or(0) as usize;
            progress_discharged = static_val["progress"]["discharged_by_safety"]
                .as_bool()
                .unwrap_or(true);

            if let Some(arr) = static_val
                .get("residual_tcb_boundary_ids")
                .and_then(Value::as_array)
            {
                residual_tcb_boundary_ids = arr
                    .iter()
                    .filter_map(Value::as_str)
                    .map(ToString::to_string)
                    .collect();
            }

            if !whole_complete || gate_exit != 0 {
                violations.push(violation(
                    "slice/static-gate-incomplete",
                    None,
                    format!(
                        "static verification did not pass coverage gate (whole_project_complete={whole_complete}, exit_code={gate_exit})"
                    ),
                ));
            }
            if lint_errors > 0 {
                violations.push(violation(
                    "slice/static-lint-errors",
                    None,
                    format!("static verification recorded {lint_errors} sidecar lint error(s)"),
                ));
            }
            if !matches!(static_verdict.as_str(), "proved" | "conditional") {
                violations.push(violation(
                    "slice/static-verdict-unproved",
                    None,
                    format!("static overall_verdict `{static_verdict}` is not discharged"),
                ));
            }
            if verified_target_count == 0 {
                violations.push(violation(
                    "slice/static-zero-targets",
                    None,
                    "static verification discharged 0 targets (vacuous slice rejected)",
                ));
            }

            scan_json_for_axiom_or_hole_leak(
                &static_val,
                &mut dual_kernel_axioms_count,
                &mut dual_kernel_holes_count,
                &mut failed_dual_kernel_count,
            );
        }
        "replay-bundle" => {
            project_name = static_val
                .get("project_name")
                .and_then(Value::as_str)
                .unwrap_or("replay-bundle")
                .to_string();
            static_report_fingerprint = static_val["bundle_sha256"]
                .as_str()
                .unwrap_or_default()
                .to_string();
            if !is_valid_sha256_hex(&static_report_fingerprint) {
                violations.push(violation(
                    "slice/bundle-sha-invalid",
                    None,
                    "replay bundle manifest has missing or invalid bundle_sha256",
                ));
            }
            upstream_git_revision = static_val["source_revision"]
                .as_str()
                .unwrap_or_default()
                .to_string();
            upstream_dirty = static_val["source_dirty"].as_bool().unwrap_or(true);
            static_verdict = static_val["overall_verdict"]
                .as_str()
                .unwrap_or("unproved")
                .to_string();
            progress_discharged = static_val["progress"]["discharged_by_safety"]
                .as_bool()
                .unwrap_or(true);

            if let Some(files_obj) = static_val.get("files").and_then(Value::as_object) {
                for (rel, rec) in files_obj {
                    let role = rec["role"].as_str().unwrap_or_default();
                    let sha = rec["sha256"].as_str().unwrap_or_default();
                    if role == "source" {
                        source_file_sha256s.insert(rel.clone(), sha.to_string());
                    } else if role == "sidecar" {
                        sidecar_sha256s.insert(rel.clone(), sha.to_string());
                    }
                }
            }
            if let Some(targets) = static_val.get("targets").and_then(Value::as_array) {
                for t in targets {
                    let ps = t["proof_status"].as_str().unwrap_or("unproved");
                    match ps {
                        "proved" => proved_pure_targets += 1,
                        "conditional" => conditional_tcb_targets += 1,
                        other => violations.push(violation(
                            "slice/unproved-bundle-target",
                            t["target_id"].as_str(),
                            format!("bundled target has undischarged proof_status `{other}`"),
                        )),
                    }
                }
                verified_target_count = proved_pure_targets + conditional_tcb_targets;
            }
            if verified_target_count == 0 {
                violations.push(violation(
                    "slice/static-zero-targets",
                    None,
                    "replay bundle discharged 0 targets (vacuous slice rejected)",
                ));
            }
            if !matches!(static_verdict.as_str(), "proved" | "conditional") {
                violations.push(violation(
                    "slice/static-verdict-unproved",
                    None,
                    format!("replay bundle overall_verdict `{static_verdict}` is not discharged"),
                ));
            }
            scan_json_for_axiom_or_hole_leak(
                &static_val,
                &mut dual_kernel_axioms_count,
                &mut dual_kernel_holes_count,
                &mut failed_dual_kernel_count,
            );
        }
        other => {
            violations.push(violation(
                "slice/unsupported-static-report-kind",
                None,
                format!(
                    "unsupported static report kind `{other}` (expected `cpp-full-verification-report` or `replay-bundle`)"
                ),
            ));
        }
    }

    if !is_valid_git_hex(&upstream_git_revision) {
        violations.push(violation(
            "slice/invalid-upstream-revision",
            None,
            format!(
                "upstream_git_revision `{upstream_git_revision}` must be a 40-hex commit SHA"
            ),
        ));
    }
    if upstream_dirty {
        violations.push(violation(
            "slice/upstream-repo-dirty",
            None,
            "upstream repository had uncommitted modifications (`source_dirty == true`); sealed 3rd-party slices require a clean pinned revision",
        ));
    }
    if let Some(ref exp_rev) = opts.expected_revision {
        if upstream_git_revision != *exp_rev {
            violations.push(violation(
                "slice/upstream-revision-mismatch",
                None,
                format!(
                    "upstream git revision `{upstream_git_revision}` does not match expected `{exp_rev}`"
                ),
            ));
        }
    }
    if progress_discharged {
        violations.push(violation(
            "slice/progress-honesty-violation",
            None,
            "static report illegally claims progress.discharged_by_safety == true",
        ));
    }
    if dual_kernel_axioms_count > 0 || dual_kernel_holes_count > 0 || failed_dual_kernel_count > 0 {
        violations.push(violation(
            "slice/dual-kernel-purity-failed",
            None,
            format!(
                "static verification failed 0/0 dual-kernel purity (axioms={dual_kernel_axioms_count}, holes={dual_kernel_holes_count}, dual_kernel_failures={failed_dual_kernel_count})"
            ),
        ));
    }
    if source_file_sha256s.is_empty() {
        violations.push(violation(
            "slice/missing-source-digests",
            None,
            "static verification report pins zero upstream source file SHA-256 digests",
        ));
    }

    // --- Optional Live On-Disk Verification of Upstream Sources & Overlay Sidecars ---
    if let Some(ref src_root) = opts.source_root {
        reject_symlink_ancestors(src_root, None)?;
        for (rel, expected_sha) in &source_file_sha256s {
            match strict_contained_path(src_root, rel).and_then(|p| sha256_file(&p)) {
                Ok(live_sha) if live_sha == *expected_sha => {}
                Ok(live_sha) => violations.push(violation(
                    "slice/upstream-source-tampered",
                    Some(rel),
                    format!(
                        "upstream source `{rel}` SHA-256 mismatch: pinned `{expected_sha}`, live `{live_sha}`"
                    ),
                )),
                Err(e) => violations.push(violation(
                    "slice/upstream-source-unreadable",
                    Some(rel),
                    format!("failed to verify upstream source `{rel}`: {e}"),
                )),
            }
        }
    }
    if let Some(ref overlay_root) = opts.contracts_dir {
        reject_symlink_ancestors(overlay_root, None)?;
        for (rel, expected_sha) in &sidecar_sha256s {
            match strict_contained_path(overlay_root, rel).and_then(|p| sha256_file(&p)) {
                Ok(live_sha) if live_sha == *expected_sha => {}
                Ok(live_sha) => violations.push(violation(
                    "slice/overlay-sidecar-tampered",
                    Some(rel),
                    format!(
                        "overlay sidecar `{rel}` SHA-256 mismatch: pinned `{expected_sha}`, live `{live_sha}`"
                    ),
                )),
                Err(e) => violations.push(violation(
                    "slice/overlay-sidecar-unreadable",
                    Some(rel),
                    format!("failed to verify overlay sidecar `{rel}`: {e}"),
                )),
            }
        }
    }

    residual_tcb_boundary_ids.sort();
    residual_tcb_boundary_ids.dedup();
    let passed = violations.is_empty();
    let has_residual_tcb =
        unverified_tcb_boundaries > 0 || !residual_tcb_boundary_ids.is_empty() || conditional_tcb_targets > 0;
    let overall_verdict = if !passed {
        "failed".to_string()
    } else if has_residual_tcb || static_verdict == "conditional" {
        "conditional".to_string()
    } else {
        "proved".to_string()
    };
    let unconditional_proved = passed && overall_verdict == "proved" && !has_residual_tcb;

    let mut receipt = ThirdPartyKernelSliceReceipt {
        schema_version: THIRD_PARTY_KERNEL_SLICE_SCHEMA_VERSION,
        kind: THIRD_PARTY_KERNEL_SLICE_KIND.to_string(),
        project_name,
        consumer_contract_sha256,
        consumer_repository: contract.repository.clone(),
        static_report_kind,
        static_report_sha256,
        static_report_fingerprint,
        upstream_git_revision,
        upstream_dirty,
        compile_commands_sha256,
        contracts_dir_sha256,
        source_file_sha256s,
        sidecar_sha256s,
        verified_target_count,
        proved_pure_targets,
        conditional_tcb_targets,
        dual_kernel_axioms_count,
        dual_kernel_holes_count,
        unverified_tcb_boundaries,
        specification_premises,
        residual_tcb_boundary_ids,
        live_receipt_sha256,
        live_receipt_fingerprint: live_receipt.fingerprint,
        kernel_release: live_receipt.kernel_release,
        kernel_version: live_receipt.kernel_version,
        kernel_build_id: live_receipt.kernel_build_id,
        kernel_arch: live_receipt.arch,
        kernel_identity_sha256: live_receipt.kernel_identity_sha256,
        live_probes_passed,
        live_probes_total: live_receipt.probes.len(),
        overall_verdict,
        unconditional_proved,
        progress_discharged_by_safety: false,
        passed,
        violations,
        fingerprint: String::new(),
    };
    receipt.fingerprint = canonical_json_sha256(&receipt)?;
    Ok(receipt)
}

/// Verify the cryptographic SHA-256 fingerprint of a `ThirdPartyKernelSliceReceipt`.
pub fn verify_third_party_kernel_slice_fingerprint(
    receipt: &ThirdPartyKernelSliceReceipt,
) -> bool {
    if !is_valid_sha256_hex(&receipt.fingerprint) {
        return false;
    }
    let mut clone = receipt.clone();
    clone.fingerprint = String::new();
    canonical_json_sha256(&clone)
        .map(|h| h == receipt.fingerprint)
        .unwrap_or(false)
}
