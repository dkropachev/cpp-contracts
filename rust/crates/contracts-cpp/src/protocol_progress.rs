//! Declarative, source-linked Tier 2 protocol fair-progress verification
//! loaded from `<repo>/contracts/protocols.toml`, built on
//! `contracts_verify::temporal::verify_protocol_fair_progress` and dual-kernel
//! `asynchronous/Temporal.antt` (`compose` + `propagate`).
//!
//! Strictly enforces:
//! - Every protocol is bound to live SHA-256 digests of its real target header/source
//!   and adjacent `.contracts.hpp` sidecar (with TOCTOU checks).
//! - `progress.discharged_by_safety == false` everywhere.
//! - Omitting ANY required fairness premise produces a concrete fair Büchi lasso
//!   counterexample (proving non-vacuity and genuine fairness dependence).
//! - Never promotes conditional fair progress to unconditional `Proved`.

use crate::project::CppProjectConfig;
use crate::CppError;
use contracts_antt::{AnTTRunner, DualKernelVerdict};
use contracts_schema::{
    canonical_json_sha256, read_regular_to_string, sha256_file, strict_contained_path, ProofStatus,
};
use contracts_verify::temporal::{
    build_protocol_progress_antt_project, verify_protocol_fair_progress, FairnessPremise,
    FiniteModel, ProtocolProgressSpec, StateId,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::Path;

/// Schema version for `contracts/protocols.toml`.
pub const PROTOCOLS_SCHEMA_VERSION: u32 = 1;

fn default_project_module() -> String {
    "cpp_protocol_progress".to_string()
}

/// Top-level `contracts/protocols.toml` file schema.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProtocolsManifest {
    pub schema_version: u32,
    #[serde(default = "default_project_module")]
    pub project_module: String,
    #[serde(default)]
    pub protocols: Vec<ProtocolEntry>,
}

/// One declarative finite-state fair-progress protocol entry in `contracts/protocols.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProtocolEntry {
    pub id: String,
    pub name: String,
    pub header: String,
    pub sidecar: String,
    pub initial_state: usize,
    pub trigger_states: Vec<usize>,
    pub target_states: Vec<usize>,
    pub terminal_states: Vec<usize>,
    pub required_fairness_premises: Vec<String>,
    pub states: Vec<ProtocolStateEntry>,
    pub transitions: Vec<ProtocolTransitionEntry>,
    pub fairness: Vec<ProtocolFairnessEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProtocolStateEntry {
    pub id: usize,
    pub label: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProtocolTransitionEntry {
    pub from: usize,
    pub event: String,
    pub to: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProtocolFairnessEntry {
    pub name: String,
    pub description: String,
    pub events: Vec<String>,
}

/// Loaded protocol binding ready for fair-progress verification.
pub struct ProtocolBinding {
    pub header_relpath: String,
    pub sidecar_relpath: String,
    pub spec: ProtocolProgressSpec,
}

/// Parse `<repo_root>/<assets.protocols_file>` (`contracts/protocols.toml`) into
/// executable `ProtocolBinding`s. Returns `Ok(None)` if the repository does not
/// declare a `protocols.toml` file.
pub fn load_protocol_bindings(
    repo_root: &Path,
) -> Result<Option<(String, Vec<ProtocolBinding>)>, CppError> {
    let project = CppProjectConfig::load(repo_root)?;
    let rel = &project.assets.protocols_file;
    if !repo_root.join(rel).exists() {
        return Ok(None);
    }
    let path = strict_contained_path(repo_root, rel)?;
    let raw = read_regular_to_string(&path)?;
    let manifest: ProtocolsManifest = toml::from_str(&raw)?;
    if manifest.schema_version != PROTOCOLS_SCHEMA_VERSION {
        return Err(CppError::FullVerify(format!(
            "unsupported protocols.toml schema_version={} (expected {PROTOCOLS_SCHEMA_VERSION})",
            manifest.schema_version
        )));
    }

    let mut bindings = Vec::with_capacity(manifest.protocols.len());
    for entry in manifest.protocols {
        let mut model = FiniteModel::new(&entry.name, StateId(entry.initial_state));
        for st in &entry.states {
            model.add_state(StateId(st.id), &st.label);
        }
        for tr in &entry.transitions {
            model.add_transition(StateId(tr.from), &tr.event, StateId(tr.to));
        }
        for term in &entry.terminal_states {
            model.mark_terminal(StateId(*term));
        }
        for fp in &entry.fairness {
            let ev_refs: Vec<&str> = fp.events.iter().map(String::as_str).collect();
            model.add_fairness(FairnessPremise::new(&fp.name, &fp.description, ev_refs));
        }
        bindings.push(ProtocolBinding {
            header_relpath: entry.header,
            sidecar_relpath: entry.sidecar,
            spec: ProtocolProgressSpec {
                protocol_id: entry.id,
                model,
                trigger_states: entry.trigger_states.into_iter().map(StateId).collect(),
                target_states: entry.target_states.into_iter().map(StateId).collect(),
                required_fairness_premises: entry.required_fairness_premises,
            },
        });
    }
    Ok(Some((manifest.project_module, bindings)))
}

/// Verify all source-linked Tier 2 async/concurrency protocols declared in
/// `<repo>/contracts/protocols.toml` with fair Büchi lasso omission counterexamples
/// and dual-kernel `asynchronous/Temporal.antt`.
pub(crate) fn verify(repo_root: &Path, runner: &AnTTRunner) -> Result<Value, CppError> {
    let Some((project_module, bindings)) = load_protocol_bindings(repo_root)? else {
        let mut report = json!({
            "schema_version": 1,
            "kind": "cpp-tier2-protocol-progress-report",
            "status": "unproved",
            "unconditional_proved": false,
            "progress_discharged_by_safety": false,
            "protocol_count": 0,
            "omission_counterexample_total": 0,
            "protocols": [],
            "antt_receipt": Value::Null,
        });
        let fingerprint = canonical_json_sha256(&report)?;
        report["fingerprint"] = json!(fingerprint);
        return Ok(report);
    };
    if bindings.is_empty() {
        return Err(CppError::FullVerify(
            "contracts/protocols.toml declares 0 protocols".into(),
        ));
    }

    let mut verifications = Vec::with_capacity(bindings.len());
    let mut protocol_records = Vec::with_capacity(bindings.len());
    let mut pre_digests = Vec::with_capacity(bindings.len());
    let mut seen_ids = BTreeSet::new();

    for b in &bindings {
        if !seen_ids.insert(b.spec.protocol_id.as_str()) {
            return Err(CppError::FullVerify(format!(
                "duplicate protocol id `{}` in contracts/protocols.toml",
                b.spec.protocol_id
            )));
        }
        let header_path = strict_contained_path(repo_root, &b.header_relpath)?;
        let sidecar_path = strict_contained_path(repo_root, &b.sidecar_relpath)?;
        let header_sha = sha256_file(&header_path)?;
        let sidecar_sha = sha256_file(&sidecar_path)?;
        pre_digests.push((
            header_path,
            header_sha.clone(),
            sidecar_path,
            sidecar_sha.clone(),
        ));

        let v = verify_protocol_fair_progress(&b.spec)
            .map_err(|e| CppError::FullVerify(format!("Tier 2 protocol progress failed: {e}")))?;
        if v.status != ProofStatus::Conditional || v.progress.discharged_by_safety {
            return Err(CppError::FullVerify(format!(
                "Tier 2 protocol `{}` violated conditional/discharged_by_safety invariant",
                v.protocol_id
            )));
        }
        protocol_records.push(json!({
            "protocol_id": v.protocol_id,
            "header_relpath": b.header_relpath,
            "header_sha256": header_sha,
            "sidecar_relpath": b.sidecar_relpath,
            "sidecar_sha256": sidecar_sha,
            "status": v.status,
            "discharged_by_safety": v.progress.discharged_by_safety,
            "active_premises": v.positive_report.active_premises,
            "omission_counterexample_count": v.omission_counterexamples.len(),
            "omission_counterexamples": v.omission_counterexamples,
            "verification_sha256": v.verification_sha256,
        }));
        verifications.push(v);
    }

    let project = build_protocol_progress_antt_project(&project_module, &verifications)
        .map_err(|e| CppError::FullVerify(e.to_string()))?;
    let expected_theorems = verifications.len() * 2;
    let receipt = runner.verify_project(&project)?;
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.tools.antt_sha256 != crate::ANTT_SHA256
        || receipt.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != expected_theorems
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
    {
        return Err(CppError::FullVerify(format!(
            "Tier 2 protocol progress dual-kernel AnTT failed (verdict={:?}, axioms_none={}/{expected_theorems}): {:?}",
            receipt.verdict, receipt.dual_kernel.axioms_none_count, receipt.elaboration
        )));
    }

    // TOCTOU check on all bound target headers & sidecars.
    for (header_path, header_sha, sidecar_path, sidecar_sha) in &pre_digests {
        if sha256_file(header_path)? != *header_sha || sha256_file(sidecar_path)? != *sidecar_sha {
            return Err(CppError::FullVerify(
                "protocol header or sidecar changed during Tier 2 progress verification".into(),
            ));
        }
    }

    let total_omissions: usize = verifications
        .iter()
        .map(|v| v.omission_counterexamples.len())
        .sum();
    let mut report = json!({
        "schema_version": 1,
        "kind": "cpp-tier2-protocol-progress-report",
        "status": "conditional",
        "unconditional_proved": false,
        "progress_discharged_by_safety": false,
        "protocol_count": verifications.len(),
        "omission_counterexample_total": total_omissions,
        "protocols": protocol_records,
        "antt_receipt": receipt,
    });
    let fingerprint = canonical_json_sha256(&report)?;
    report["fingerprint"] = json!(fingerprint);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generic_protocols_toml_parses_and_verifies_fair_progress_and_omission_lassos() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("contracts")).unwrap();
        std::fs::write(
            root.join("contracts/protocols.toml"),
            r#"schema_version = 1
project_module = "demo_protocols"

[[protocols]]
id = "demo::channel::close"
name = "demo_channel_close"
header = "include/demo/channel.hh"
sidecar = "include/demo/channel.hh.contracts.hpp"
initial_state = 0
trigger_states = [1]
target_states = [2]
terminal_states = [2]
required_fairness_premises = ["senders_eventually_drain"]

[[protocols.states]]
id = 0
label = "open"

[[protocols.states]]
id = 1
label = "draining"

[[protocols.states]]
id = 2
label = "closed"

[[protocols.transitions]]
from = 0
event = "idle"
to = 0

[[protocols.transitions]]
from = 0
event = "begin_close"
to = 1

[[protocols.transitions]]
from = 1
event = "sender_busy"
to = 1

[[protocols.transitions]]
from = 1
event = "last_sender_done"
to = 2

[[protocols.fairness]]
name = "senders_eventually_drain"
description = "All senders eventually release the channel."
events = ["last_sender_done"]
"#,
        )
        .unwrap();

        let (module, bindings) = load_protocol_bindings(root).unwrap().unwrap();
        assert_eq!(module, "demo_protocols");
        assert_eq!(bindings.len(), 1);
        let v = verify_protocol_fair_progress(&bindings[0].spec).unwrap();
        assert_eq!(v.status, ProofStatus::Conditional);
        assert!(!v.progress.discharged_by_safety);
        assert_eq!(v.omission_counterexamples.len(), 1);
        assert!(v
            .omission_counterexamples
            .values()
            .all(|w| !w.cycle.is_empty()));
    }

    #[test]
    fn real_repo_protocols_pass_dual_kernel_antt_when_present() {
        let Some(root_os) = std::env::var_os("SEASTAR_ROOT") else {
            return;
        };
        let root = std::path::PathBuf::from(root_os);
        let (_, bindings) = load_protocol_bindings(&root)
            .unwrap()
            .expect("SEASTAR_ROOT must have contracts/protocols.toml");
        assert_eq!(bindings.len(), 17);
        let mut total_omissions = 0usize;
        for b in &bindings {
            let v = verify_protocol_fair_progress(&b.spec).unwrap();
            assert_eq!(v.status, ProofStatus::Conditional);
            assert!(!v.progress.discharged_by_safety);
            assert_eq!(
                v.omission_counterexamples.len(),
                b.spec.required_fairness_premises.len()
            );
            total_omissions += v.omission_counterexamples.len();
        }
        assert_eq!(total_omissions, 31);

        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let runner = AnTTRunner::discover().unwrap();
        let report = verify(&root, &runner).unwrap();
        assert_eq!(report["status"], "conditional");
        assert_eq!(report["unconditional_proved"], false);
        assert_eq!(report["progress_discharged_by_safety"], false);
        assert_eq!(report["protocol_count"], 17);
        assert_eq!(report["omission_counterexample_total"], 31);
        assert_eq!(
            report["antt_receipt"]["dual_kernel"]["axioms_none_count"],
            34
        );
        assert_eq!(
            report["antt_receipt"]["dual_kernel"]["terminal_passed"],
            true
        );
    }
}
