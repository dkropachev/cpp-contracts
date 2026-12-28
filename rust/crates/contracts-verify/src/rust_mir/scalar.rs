//! Rust MIR scalar lowering, preservation, structured values (`struct`/`enum`/projections),
//! and collection/slice/buffer bounds & cursor proofs.

use contracts_frontend_rust::{SharedLanguage, SharedVerificationUnit};
use contracts_schema::{AnnotationStatus, ProofStatus};
use serde::{Deserialize, Serialize};

use crate::error::VerifyError;
use crate::model::{ObligationSpec, VerificationDomain, VerificationTarget};
use crate::shared_scalar::{generate_shared_scalar_artifacts, SharedScalarArtifacts};

/// Result of lowering and preserving a Rust MIR scalar function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MirScalarPreservationReport {
    pub target_id: String,
    pub qualified_name: String,
    pub lowered_to_antt: bool,
    pub lowered_to_rattle: bool,
    pub theorem_name: String,
    pub antt_program_term: String,
    pub unit_fingerprint: String,
}

/// Lower a Rust `SharedVerificationUnit` through both the `Scalar.antt` and
/// Rattle `.rt` traversals and verify structural preservation.
pub fn lower_and_check_rust_scalar(
    unit: &SharedVerificationUnit,
) -> Result<(MirScalarPreservationReport, SharedScalarArtifacts), VerifyError> {
    if unit.language != SharedLanguage::Rust {
        return Err(VerifyError::RustMir(format!(
            "expected Rust SharedVerificationUnit, got {:?}",
            unit.language
        )));
    }
    let artifacts = generate_shared_scalar_artifacts(unit)?;
    let report = MirScalarPreservationReport {
        target_id: unit.id.clone(),
        qualified_name: unit.qualified_name.clone(),
        lowered_to_antt: !artifacts.antt_source.is_empty(),
        lowered_to_rattle: !artifacts.rattle_source.is_empty(),
        theorem_name: artifacts.theorem_name.clone(),
        antt_program_term: artifacts.antt_program_term.clone(),
        unit_fingerprint: unit.fingerprint.clone(),
    };
    Ok((report, artifacts))
}

/// Struct or enum variant field layout used for structured projection checks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructFieldSpec {
    pub name: String,
    pub offset_bytes: u64,
    pub size_bytes: u64,
    pub align_bytes: u64,
}

/// Enum discriminant and payload projection specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructuredValueSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub type_name: String,
    pub active_tag: u64,
    pub required_tag: u64,
    pub payload_value: u64,
    pub fields: Vec<StructFieldSpec>,
}

/// Structured value check result (discriminant downcast + non-overlapping field projections).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StructuredCheckResult {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
    pub target: VerificationTarget,
}

/// Check struct/enum projection invariants and emit a `VerificationDomain::Structured` target.
pub fn check_structured_value(spec: &StructuredValueSpec) -> StructuredCheckResult {
    let mut violations = Vec::new();
    // Check field alignment & non-overlap within struct layout.
    for (i, f) in spec.fields.iter().enumerate() {
        if f.align_bytes == 0 || !f.align_bytes.is_power_of_two() {
            violations.push(format!(
                "field `{}` has invalid alignment {}",
                f.name, f.align_bytes
            ));
        } else if f.offset_bytes % f.align_bytes != 0 {
            violations.push(format!(
                "field `{}` at offset {} is misaligned for align {}",
                f.name, f.offset_bytes, f.align_bytes
            ));
        }
        for other in &spec.fields[i + 1..] {
            let a_end = f.offset_bytes.saturating_add(f.size_bytes);
            let b_end = other.offset_bytes.saturating_add(other.size_bytes);
            if f.offset_bytes < b_end && other.offset_bytes < a_end {
                violations.push(format!(
                    "fields `{}` [{}..{}) and `{}` [{}..{}) overlap",
                    f.name, f.offset_bytes, a_end, other.name, other.offset_bytes, b_end
                ));
            }
        }
    }
    let tag_matches = spec.active_tag == spec.required_tag;
    if !tag_matches {
        violations.push(format!(
            "enum downcast tag mismatch on `{}`: active_tag={} != required_tag={}",
            spec.type_name, spec.active_tag, spec.required_tag
        ));
    }

    let target = VerificationTarget {
        id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::Structured,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::StructuredDowncast {
            active_tag: spec.active_tag,
            required_tag: spec.required_tag,
            payload: spec.payload_value,
            expect_valid: true,
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };

    let passed = violations.is_empty();
    StructuredCheckResult {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        violations,
        target,
    }
}

/// Slice / buffer cursor split & bounds specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SliceBoundsSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub source_file: String,
    pub buffer_capacity: u64,
    pub cursor_base: u64,
    pub written_len: u64,
    pub access_index: Option<u64>,
    pub collection_handle: Option<(u64, u64)>,
}

/// Collection / slice / cursor bounds check result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CollectionBoundsResult {
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<String>,
    pub targets: Vec<VerificationTarget>,
}

/// Verify slice bounds, cursor split prefix publication, and optional collection
/// handle erase semantics, emitting constructive `Boundary` / `Collections` targets.
pub fn check_collection_bounds(spec: &SliceBoundsSpec) -> CollectionBoundsResult {
    let mut violations = Vec::new();
    let published_prefix = spec.cursor_base.checked_add(spec.written_len);
    match published_prefix {
        None => violations.push("cursor_base + written_len overflowed u64".to_string()),
        Some(end) if end > spec.buffer_capacity => violations.push(format!(
            "cursor write [{}, {}) exceeds buffer capacity {}",
            spec.cursor_base, end, spec.buffer_capacity
        )),
        Some(_) => {}
    }

    if let Some(idx) = spec.access_index {
        let valid_len = published_prefix.unwrap_or(0).min(spec.buffer_capacity);
        if idx >= valid_len {
            violations.push(format!(
                "slice index {idx} out of bounds for initialized prefix length {valid_len}"
            ));
        }
    }

    let expected_prefix = spec.cursor_base.saturating_add(spec.written_len);
    let mut targets = vec![VerificationTarget {
        id: format!("{}::boundary", spec.target_id),
        qualified_name: spec.qualified_name.clone(),
        source_file: spec.source_file.clone(),
        domain: VerificationDomain::Boundary,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::BoundaryPublish {
            base: spec.cursor_base,
            written: spec.written_len,
            expected_prefix: if violations.is_empty() {
                expected_prefix
            } else {
                expected_prefix.saturating_add(1)
            },
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    }];

    if let Some((handle, payload)) = spec.collection_handle {
        targets.push(VerificationTarget {
            id: format!("{}::collection", spec.target_id),
            qualified_name: spec.qualified_name.clone(),
            source_file: spec.source_file.clone(),
            domain: VerificationDomain::Collections,
            annotation_status: AnnotationStatus::Ready,
            obligation: ObligationSpec::CollectionHandle {
                handle,
                payload,
                expect_alive_before: true,
                expect_alive_after_erase: false,
            },
            active_boundaries: Vec::new(),
            internal_dependencies: Vec::new(),
            async_progress: None,
        });
    }

    let passed = violations.is_empty();
    CollectionBoundsResult {
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        violations,
        targets,
    }
}
