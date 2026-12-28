//! C++ asynchronous verification engine:
//! - Coroutine frame lifetime & suspension-point lowering (`FrameLifetime.antt` + `FrameRules.antt`)
//! - Shared-nothing `ShardModel` with all 9 shard ownership / cross-shard transfer violation kinds
//! - Transitive async dependency & closure propagation (no internal axioms!)
//! - Non-certifying supplemental compiled native trace validator (`certifies_correspondence = false`)
//! - Unified `AsyncEntryAssessment` strictly enforcing `progress.discharged_by_safety == false`.

use contracts_antt::AnTTProjectInput;
use contracts_schema::{canonical_json_sha256, AnnotationStatus, ProgressRecord, ProofStatus};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::classify::{build_async_progress_report, build_progress_record};
use crate::emitter::emit_antt_project;
use crate::error::VerifyError;
use crate::model::{
    AsyncProgressReport, AsyncProgressSpec, ObligationSpec, VerificationDomain, VerificationTarget,
};

/// C++20/23 coroutine await phase.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AwaitPhase {
    InitialSuspend,
    UserAwait,
    FinalSuspend,
}

/// One suspension point in a lowered C++ coroutine frame plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppCoroutineAwait {
    pub pc_before: u64,
    pub pc_after: u64,
    pub phase: AwaitPhase,
    pub live_guards: Vec<String>,
    pub destroys_temporaries_on_cancel: bool,
}

/// Lowered C++ coroutine frame plan.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppCoroutineFramePlan {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub initial_state: u64,
    pub awaits: Vec<CppCoroutineAwait>,
    pub destroys_before_start_safe: bool,
    pub blockers: Vec<String>,
}

/// Lower a C++ coroutine frame plan into a constructive `AsyncFrameLifetime`
/// target & `FrameLifetime.antt` + `FrameRules.antt` project.
pub fn lower_cpp_coroutine_frame(
    plan: &CppCoroutineFramePlan,
    progress_spec: Option<AsyncProgressSpec>,
) -> Result<(VerificationTarget, AnTTProjectInput), VerifyError> {
    let (init_pc, next_pc) = plan
        .awaits
        .first()
        .map(|a| (a.pc_before, a.pc_after))
        .unwrap_or((1, 2));
    let has_blocker = !plan.blockers.is_empty()
        || !plan.destroys_before_start_safe
        || plan.awaits.iter().any(|a| !a.destroys_temporaries_on_cancel);

    let target = VerificationTarget {
        id: plan.target_id.clone(),
        qualified_name: plan.qualified_name.clone(),
        source_file: plan.source_file.clone(),
        domain: VerificationDomain::AsyncFrameLifetime,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::AsyncFrameTransition {
            initial_state: plan.initial_state,
            initial_pc: init_pc,
            next_pc,
            expected_pc: if has_blocker {
                next_pc.saturating_add(1)
            } else {
                next_pc
            },
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: progress_spec,
    };
    let proj = emit_antt_project(&target)?;
    Ok((target, proj))
}

/// All 9 shard ownership and cross-shard transfer violation kinds (`shards.py`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ShardViolationKind {
    WrongShardAccess,
    WrongResourceShard,
    MissingOwnershipTransfer,
    BrokenTransfer,
    InTransitAccess,
    DuplicateQueue,
    WrongDestinationReceive,
    UseAfterRelease,
    DoubleRelease,
}

/// Structured shard access/transfer violation witness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShardViolation {
    pub kind: ShardViolationKind,
    pub message: String,
    pub active_shard: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner_shard: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource_id: Option<String>,
}

/// Single-owner resource lifecycle state across shards.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ResourceState {
    Owned,
    InTransit,
    Released,
}

/// Single-owner resource tracked by `ShardModel`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceOwnership {
    pub resource_id: String,
    pub owner_shard: u32,
    pub state: ResourceState,
    pub destination_shard: Option<u32>,
    pub cleanups: u64,
}

/// Cross-shard message slot state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SlotStatus {
    Idle,
    Queued,
    Delivered,
    Cancelled,
}

/// Cross-shard message slot tracking transfer ownership.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MessageSlot {
    pub slot_id: String,
    pub owner_shard: u32,
    pub destination_shard: u32,
    pub status: SlotStatus,
    pub resource_id: Option<String>,
    pub transfer_declared: bool,
}

/// Shared-nothing shard affinity and cross-shard transfer model (`shards.py`).
///
/// Always carries `proof_status = ProofStatus::Unproved` as a policy model;
/// every violation records a structured `ShardViolation` and returns `Err`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShardModel {
    pub resources: BTreeMap<String, ResourceOwnership>,
    pub slots: BTreeMap<String, MessageSlot>,
    pub violations: Vec<ShardViolation>,
}

impl ShardModel {
    pub fn new() -> Self {
        Self::default()
    }

    fn record_violation(&mut self, v: ShardViolation) -> ShardViolation {
        self.violations.push(v.clone());
        v
    }

    pub fn allocate_resource(
        &mut self,
        resource_id: impl Into<String>,
        owner_shard: u32,
    ) -> Result<(), VerifyError> {
        let id = resource_id.into();
        if id.trim().is_empty() || self.resources.contains_key(&id) {
            return Err(VerifyError::CppEngine(format!(
                "invalid or duplicate resource_id `{id}` in ShardModel"
            )));
        }
        self.resources.insert(
            id.clone(),
            ResourceOwnership {
                resource_id: id,
                owner_shard,
                state: ResourceState::Owned,
                destination_shard: None,
                cleanups: 0,
            },
        );
        Ok(())
    }

    pub fn require_owner(
        &mut self,
        active_shard: u32,
        owner_shard: u32,
        subject: &str,
    ) -> Result<(), ShardViolation> {
        if active_shard != owner_shard {
            return Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::WrongShardAccess,
                message: format!(
                    "{subject} owned by shard {owner_shard} accessed from shard {active_shard}"
                ),
                active_shard,
                owner_shard: Some(owner_shard),
                resource_id: None,
            }));
        }
        Ok(())
    }

    pub fn access_resource(
        &mut self,
        active_shard: u32,
        resource_id: &str,
    ) -> Result<(), ShardViolation> {
        let Some(item) = self.resources.get(resource_id).cloned() else {
            return Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::UseAfterRelease,
                message: format!("unknown resource `{resource_id}`"),
                active_shard,
                owner_shard: None,
                resource_id: Some(resource_id.to_string()),
            }));
        };
        match item.state {
            ResourceState::Released => Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::UseAfterRelease,
                message: format!(
                    "resource `{resource_id}` accessed after release on shard {active_shard}"
                ),
                active_shard,
                owner_shard: Some(item.owner_shard),
                resource_id: Some(resource_id.to_string()),
            })),
            ResourceState::InTransit => Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::InTransitAccess,
                message: format!(
                    "resource `{resource_id}` accessed while in transit to shard {:?}",
                    item.destination_shard
                ),
                active_shard,
                owner_shard: Some(item.owner_shard),
                resource_id: Some(resource_id.to_string()),
            })),
            ResourceState::Owned if item.owner_shard != active_shard => {
                Err(self.record_violation(ShardViolation {
                    kind: ShardViolationKind::WrongResourceShard,
                    message: format!(
                        "resource `{resource_id}` owned by shard {} accessed from shard {active_shard}",
                        item.owner_shard
                    ),
                    active_shard,
                    owner_shard: Some(item.owner_shard),
                    resource_id: Some(resource_id.to_string()),
                }))
            }
            ResourceState::Owned => Ok(()),
        }
    }

    pub fn release_resource(
        &mut self,
        active_shard: u32,
        resource_id: &str,
    ) -> Result<(), ShardViolation> {
        let Some(item) = self.resources.get(resource_id).cloned() else {
            return Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::DoubleRelease,
                message: format!("unknown resource `{resource_id}`"),
                active_shard,
                owner_shard: None,
                resource_id: Some(resource_id.to_string()),
            }));
        };
        match item.state {
            ResourceState::Released => Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::DoubleRelease,
                message: format!("resource `{resource_id}` released more than once"),
                active_shard,
                owner_shard: Some(item.owner_shard),
                resource_id: Some(resource_id.to_string()),
            })),
            ResourceState::InTransit => Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::InTransitAccess,
                message: format!("resource `{resource_id}` released while in transit"),
                active_shard,
                owner_shard: Some(item.owner_shard),
                resource_id: Some(resource_id.to_string()),
            })),
            ResourceState::Owned if item.owner_shard != active_shard => {
                Err(self.record_violation(ShardViolation {
                    kind: ShardViolationKind::WrongResourceShard,
                    message: format!(
                        "resource `{resource_id}` owned by shard {} released directly on shard {active_shard}",
                        item.owner_shard
                    ),
                    active_shard,
                    owner_shard: Some(item.owner_shard),
                    resource_id: Some(resource_id.to_string()),
                }))
            }
            ResourceState::Owned => {
                if let Some(entry) = self.resources.get_mut(resource_id) {
                    entry.state = ResourceState::Released;
                    entry.cleanups += 1;
                }
                Ok(())
            }
        }
    }

    pub fn queue_transfer(
        &mut self,
        slot_id: impl Into<String>,
        active_shard: u32,
        destination_shard: u32,
        resource_id: &str,
        transfer_declared: bool,
    ) -> Result<(), ShardViolation> {
        let sid = slot_id.into();
        if let Some(existing) = self.slots.get(&sid) {
            if existing.status == SlotStatus::Queued {
                return Err(self.record_violation(ShardViolation {
                    kind: ShardViolationKind::DuplicateQueue,
                    message: format!("message slot `{sid}` is already queued"),
                    active_shard,
                    owner_shard: Some(existing.owner_shard),
                    resource_id: Some(resource_id.to_string()),
                }));
            }
        }
        if !transfer_declared {
            return Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::MissingOwnershipTransfer,
                message: format!(
                    "cross-shard send of `{resource_id}` to shard {destination_shard} lacks declared ownership transfer"
                ),
                active_shard,
                owner_shard: Some(active_shard),
                resource_id: Some(resource_id.to_string()),
            }));
        }
        self.access_resource(active_shard, resource_id)?;
        if let Some(res) = self.resources.get_mut(resource_id) {
            res.state = ResourceState::InTransit;
            res.destination_shard = Some(destination_shard);
        }
        self.slots.insert(
            sid.clone(),
            MessageSlot {
                slot_id: sid,
                owner_shard: active_shard,
                destination_shard,
                status: SlotStatus::Queued,
                resource_id: Some(resource_id.to_string()),
                transfer_declared,
            },
        );
        Ok(())
    }

    pub fn deliver_transfer(
        &mut self,
        slot_id: &str,
        receiving_shard: u32,
    ) -> Result<(), ShardViolation> {
        let Some(slot) = self.slots.get(slot_id).cloned() else {
            return Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::BrokenTransfer,
                message: format!("unknown transfer slot `{slot_id}`"),
                active_shard: receiving_shard,
                owner_shard: None,
                resource_id: None,
            }));
        };
        if slot.status != SlotStatus::Queued {
            return Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::BrokenTransfer,
                message: format!("slot `{slot_id}` is not queued (status={:?})", slot.status),
                active_shard: receiving_shard,
                owner_shard: Some(slot.owner_shard),
                resource_id: slot.resource_id.clone(),
            }));
        }
        if slot.destination_shard != receiving_shard {
            return Err(self.record_violation(ShardViolation {
                kind: ShardViolationKind::WrongDestinationReceive,
                message: format!(
                    "slot `{slot_id}` destined for shard {} received on shard {receiving_shard}",
                    slot.destination_shard
                ),
                active_shard: receiving_shard,
                owner_shard: Some(slot.destination_shard),
                resource_id: slot.resource_id.clone(),
            }));
        }
        if let Some(ref rid) = slot.resource_id {
            if let Some(res) = self.resources.get_mut(rid) {
                res.owner_shard = receiving_shard;
                res.state = ResourceState::Owned;
                res.destination_shard = None;
            }
        }
        if let Some(entry) = self.slots.get_mut(slot_id) {
            entry.status = SlotStatus::Delivered;
        }
        Ok(())
    }

    pub fn has_violations(&self) -> bool {
        !self.violations.is_empty()
    }
}

/// Dependency node for transitive async closure propagation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AsyncDependencyNode {
    pub target_id: String,
    pub extraction_status: String,
    pub closure_status: String,
    pub dependencies: Vec<String>,
    pub used_as_axiom: bool,
}

/// Transitive dependency propagation audit result.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DependencyPropagationReport {
    pub root_target: String,
    pub effective_closure_status: String,
    pub incomplete_dependencies: Vec<String>,
    pub unsupported_dependencies: Vec<String>,
    pub axiom_dependencies: Vec<String>,
}

/// Propagate incomplete, unsupported, and forbidden-axiom dependencies transitively.
pub fn propagate_async_dependencies(
    root_target: &str,
    nodes: &BTreeMap<String, AsyncDependencyNode>,
) -> DependencyPropagationReport {
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let mut incomplete = BTreeSet::new();
    let mut unsupported = BTreeSet::new();
    let mut axioms = BTreeSet::new();

    visited.insert(root_target.to_string());
    queue.push_back(root_target.to_string());

    while let Some(cur_id) = queue.pop_front() {
        let Some(node) = nodes.get(&cur_id) else {
            incomplete.insert(cur_id);
            continue;
        };
        if node.used_as_axiom {
            axioms.insert(cur_id.clone());
        }
        if node.extraction_status == "unsupported" || node.closure_status == "unsupported" {
            unsupported.insert(cur_id.clone());
        } else if node.extraction_status != "extracted" || node.closure_status != "extracted" {
            incomplete.insert(cur_id.clone());
        }
        for dep in &node.dependencies {
            if visited.insert(dep.clone()) {
                queue.push_back(dep.clone());
            }
        }
    }

    let effective_closure_status = if !axioms.is_empty() || !unsupported.is_empty() {
        "unsupported"
    } else if !incomplete.is_empty() {
        "incomplete"
    } else {
        "extracted"
    }
    .to_string();

    DependencyPropagationReport {
        root_target: root_target.to_string(),
        effective_closure_status,
        incomplete_dependencies: incomplete.into_iter().collect(),
        unsupported_dependencies: unsupported.into_iter().collect(),
        axiom_dependencies: axioms.into_iter().collect(),
    }
}

/// Single observation in a supplemental compiled native trace artifact.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceObservation {
    pub profile_id: String,
    pub function_id: String,
    pub matches: bool,
    pub sanitizer_clean: bool,
}

/// Supplemental compiled trace artifact (STRICTLY non-certifying!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AsyncTraceSupplement {
    pub kind: String,
    pub source_revision: String,
    pub certifies_correspondence: bool,
    pub proof_status: ProofStatus,
    pub observations: Vec<TraceObservation>,
    pub fingerprint: String,
}

impl AsyncTraceSupplement {
    pub fn build(
        source_revision: impl Into<String>,
        observations: Vec<TraceObservation>,
    ) -> Result<Self, VerifyError> {
        let mut s = Self {
            kind: "async-compiled-trace-supplement".to_string(),
            source_revision: source_revision.into(),
            certifies_correspondence: false,
            proof_status: ProofStatus::Unproved,
            observations,
            fingerprint: String::new(),
        };
        s.fingerprint = canonical_json_sha256(&s)?;
        Ok(s)
    }

    /// Fail closed if anyone attempts to mark a trace supplement as certifying or proved!
    pub fn validate(&self) -> Result<(), VerifyError> {
        if self.certifies_correspondence || self.proof_status != ProofStatus::Unproved {
            return Err(VerifyError::IntegrityViolation(
                "supplemental compiled traces MUST keep certifies_correspondence=false and proof_status=unproved"
                    .to_string(),
            ));
        }
        if self.observations.is_empty() {
            return Err(VerifyError::CppEngine(
                "trace supplement requires at least one observation".to_string(),
            ));
        }
        Ok(())
    }
}

/// Unified async entry assessment combining safety, shard audit, dependency
/// propagation, trace supplement, and strictly separated progress!
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AsyncEntryAssessment {
    pub kind: String,
    pub schema_version: u32,
    pub profile: String,
    pub target_id: String,
    pub safety_status: ProofStatus,
    pub progress: ProgressRecord,
    pub async_progress: Option<AsyncProgressReport>,
    pub shard_violations: Vec<ShardViolationKind>,
    pub dependency_propagation: DependencyPropagationReport,
    pub trace_mismatches: usize,
    pub diagnostic: Option<String>,
    pub fingerprint: String,
}

/// Assess a single C++ async entry fail-closed across shard ownership, dependency
/// propagation, supplemental traces, and strict safety/progress separation.
#[allow(clippy::too_many_arguments)]
pub fn assess_async_entry(
    profile: &str,
    target_id: &str,
    candidate_safety_status: ProofStatus,
    shard_model: Option<&ShardModel>,
    dependency_propagation: DependencyPropagationReport,
    trace_supplement: Option<&AsyncTraceSupplement>,
    progress_spec: Option<&AsyncProgressSpec>,
    checked_progress_proof: bool,
) -> Result<AsyncEntryAssessment, VerifyError> {
    let mut trace_mismatches = 0usize;
    if let Some(tr) = trace_supplement {
        tr.validate()?;
        trace_mismatches = tr
            .observations
            .iter()
            .filter(|o| o.profile_id == profile && o.function_id == target_id && (!o.matches || !o.sanitizer_clean))
            .count();
    }

    let shard_violations: Vec<ShardViolationKind> = shard_model
        .map(|m| m.violations.iter().map(|v| v.kind).collect())
        .unwrap_or_default();

    let mut safety_status = candidate_safety_status;
    let mut diag = None;

    if !dependency_propagation.axiom_dependencies.is_empty() {
        return Err(VerifyError::InternalAxiomForbidden {
            dependency: dependency_propagation.axiom_dependencies[0].clone(),
        });
    }
    if dependency_propagation.effective_closure_status == "unsupported"
        && matches!(safety_status, ProofStatus::Proved | ProofStatus::Conditional)
    {
        safety_status = ProofStatus::Unsupported;
        diag = Some("transitive dependency propagation reported unsupported closure".to_string());
    } else if dependency_propagation.effective_closure_status == "incomplete"
        && matches!(safety_status, ProofStatus::Proved | ProofStatus::Conditional)
    {
        safety_status = ProofStatus::Unproved;
        diag = Some("transitive dependency propagation reported incomplete closure".to_string());
    }

    if !shard_violations.is_empty()
        && matches!(safety_status, ProofStatus::Proved | ProofStatus::Conditional)
    {
        safety_status = ProofStatus::Violated;
        diag = Some(format!(
            "shard ownership audit detected violations: {:?}",
            shard_violations
        ));
    }

    if trace_mismatches > 0 && matches!(safety_status, ProofStatus::Proved | ProofStatus::Conditional)
    {
        safety_status = ProofStatus::Violated;
        diag = Some(format!(
            "supplemental trace detected {trace_mismatches} discrepancy/sanitizer failure(s)"
        ));
    }

    // Safety NEVER discharges progress!
    let (progress, async_progress) = match progress_spec {
        Some(spec) => {
            let ap = build_async_progress_report(safety_status, spec, checked_progress_proof)?;
            let premises = spec.premises.iter().map(|p| p.statement.clone()).collect();
            let prog = build_progress_record(ap.status, premises)?;
            (prog, Some(ap))
        }
        None => (build_progress_record(ProofStatus::Unproved, Vec::new())?, None),
    };

    let mut assessment = AsyncEntryAssessment {
        kind: "async-entry-assessment".to_string(),
        schema_version: 1,
        profile: profile.to_string(),
        target_id: target_id.to_string(),
        safety_status,
        progress,
        async_progress,
        shard_violations,
        dependency_propagation,
        trace_mismatches,
        diagnostic: diag,
        fingerprint: String::new(),
    };
    assessment.fingerprint = canonical_json_sha256(&assessment)?;
    Ok(assessment)
}

/// Target binding extracted from an adjacent `.contracts.hpp` async sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AsyncSidecarTarget {
    pub target: String,
    pub status: String,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub throws: Vec<String>,
    pub modifies: Vec<String>,
}

/// Fingerprinted adjacent async sidecar binding (strictly `proof_status = Unproved`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AsyncSidecarBinding {
    pub kind: String,
    pub sidecar_file: String,
    pub sidecar_sha256: String,
    pub proof_status: ProofStatus,
    pub targets: Vec<AsyncSidecarTarget>,
    pub fingerprint: String,
}

/// Parse and fingerprint an adjacent `.contracts.hpp` async/core-suite sidecar file.
///
/// Parsing a sidecar NEVER discharges any proof (`proof_status == ProofStatus::Unproved`).
pub fn inspect_async_sidecar(sidecar_path: &std::path::Path) -> Result<AsyncSidecarBinding, VerifyError> {
    let file_name = sidecar_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    if !file_name.ends_with(".contracts.hpp") {
        return Err(VerifyError::CppEngine(format!(
            "async sidecar must end with `.contracts.hpp`, got `{file_name}`"
        )));
    }
    let bytes = std::fs::read(sidecar_path)?;
    let text = String::from_utf8(bytes.clone())
        .map_err(|e| VerifyError::CppEngine(format!("non-UTF8 sidecar `{file_name}`: {e}")))?;

    let mut targets = Vec::new();
    let mut cur: Option<AsyncSidecarTarget> = None;

    for raw_line in text.lines() {
        let trimmed = raw_line.trim();
        if let Some(directive) = trimmed.strip_prefix("//@") {
            let body = directive.trim();
            let (key, val) = body.split_once(' ').unwrap_or((body, ""));
            let val = val.trim();
            match key {
                "target" => {
                    if let Some(prev) = cur.take() {
                        targets.push(prev);
                    }
                    cur = Some(AsyncSidecarTarget {
                        target: val.to_string(),
                        status: "pending".to_string(),
                        requires: Vec::new(),
                        ensures: Vec::new(),
                        throws: Vec::new(),
                        modifies: Vec::new(),
                    });
                }
                "status" => {
                    if let Some(ref mut t) = cur {
                        t.status = val.to_string();
                    }
                }
                "requires" => {
                    if let Some(ref mut t) = cur {
                        t.requires.push(val.to_string());
                    }
                }
                "ensures" => {
                    if let Some(ref mut t) = cur {
                        t.ensures.push(val.to_string());
                    }
                }
                "throws" => {
                    if let Some(ref mut t) = cur {
                        t.throws.push(val.to_string());
                    }
                }
                "modifies" => {
                    if let Some(ref mut t) = cur {
                        t.modifies.push(val.to_string());
                    }
                }
                _ => {}
            }
        }
    }
    if let Some(last) = cur.take() {
        targets.push(last);
    }
    if targets.is_empty() {
        return Err(VerifyError::CppEngine(format!(
            "async sidecar `{file_name}` declares no `//@ target` entries"
        )));
    }

    let mut binding = AsyncSidecarBinding {
        kind: "async-source-sidecar-binding".to_string(),
        sidecar_file: file_name.to_string(),
        sidecar_sha256: contracts_schema::sha256_bytes(&bytes),
        proof_status: ProofStatus::Unproved,
        targets,
        fingerprint: String::new(),
    };
    binding.fingerprint = canonical_json_sha256(&binding)?;
    Ok(binding)
}
