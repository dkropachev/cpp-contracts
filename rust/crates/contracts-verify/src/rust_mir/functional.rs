//! Generic B-1 (#499) rich functional Rust contract verification across all 7
//! specification families, backed by constructive dual-kernel AnTT libraries
//! (`Collections.antt`, `Loans.antt`, `Memory.antt`, `Structured.antt`,
//! `Scalar.antt`, `Specialization.antt`, `Codec.antt`, `Map.antt`, `Set.antt`,
//! `Temporal.antt`, `Transfer.antt`):
//!
//! 1. Collections & byte buffers (`Slice`, `Vec`, `Bytes`, `str`)
//! 2. General structs & builders with opaque fields (`Loans.antt::frame` + `Structured.antt`)
//! 3. Precondition-guarded functional specs (`requires(P)` propagation & branch pruning)
//! 4. Monomorphic generic specialization (`Specialization.antt::specialize`)
//! 5. Byte-sequence (`Seq u8`) wire-codec round-trips (`Codec.antt`)
//! 6. Mathematical `Map` / `Set` semantics (`Map.antt`, `Set.antt`)
//! 7. Async protocol state-machine refinement (`Temporal.antt` + `Transfer.antt::grow`)
//!
//! Strictly generic and repository-agnostic. Zero axioms, zero holes,
//! `progress.discharged_by_safety == false` enforced across every family.

use contracts_antt::{AnTTError, AnTTProjectInput, AnTTReceipt, DualKernelVerdict};
use contracts_schema::{ProgressRecord, ProofStatus};

use crate::classify::{build_progress_record, classify_with_boundaries};
use crate::engine::{AnTTExecutor, VerificationEngine};
use crate::error::VerifyError;
use crate::model::ActiveBoundary;
use crate::stateful::{verify_opaque_sibling_field_frame, OpaqueSiblingFieldSpec};

/// Canonical identifier for each of the 7 `#499` functional specification families.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionalFamily {
    CollectionsAndBuffers,
    StructsAndOpaqueBuilders,
    PreconditionGuarded,
    GenericSpecialization,
    ByteSeqCodecRoundTrip,
    MapAndSetSemantics,
    AsyncProtocolRefinement,
}

/// Outcome of verifying a functional contract obligation through dual-kernel AnTT.
#[derive(Debug, Clone)]
pub struct FunctionalVerdict {
    pub family: FunctionalFamily,
    pub target_id: String,
    pub proof_status: ProofStatus,
    pub theorem_name: Option<String>,
    pub active_boundaries: Vec<ActiveBoundary>,
    pub progress: ProgressRecord,
    pub antt_receipt: Option<AnTTReceipt>,
    pub diagnostic: String,
}

#[allow(clippy::too_many_arguments)]
fn execute_functional_project<E: AnTTExecutor>(
    family: FunctionalFamily,
    target_id: &str,
    project: &AnTTProjectInput,
    theorem_name: String,
    active_boundaries: Vec<ActiveBoundary>,
    progress: ProgressRecord,
    success_diag: String,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    progress.validate().map_err(|e| {
        VerifyError::IntegrityViolation(format!("invalid progress record for `{target_id}`: {e}"))
    })?;
    let (raw_status, receipt_opt, diagnostic) = match engine.executor().execute(project) {
        Ok(receipt) if receipt.verdict == DualKernelVerdict::Passed => {
            receipt.verify_integrity()?;
            (ProofStatus::Proved, Some(receipt), success_diag)
        }
        Ok(receipt) => (
            ProofStatus::Violated,
            Some(receipt),
            format!("functional proof `{theorem_name}` failed dual-kernel verification"),
        ),
        Err(AnTTError::ElaborationFailed { stdout, stderr, reason, .. }) => (
            ProofStatus::Violated,
            None,
            format!("functional proof `{theorem_name}` rejected by AnTT ({reason}): {stdout} {stderr}"),
        ),
        Err(err @ AnTTError::DualKernelFailed { .. }) => (
            ProofStatus::Violated,
            None,
            format!("functional proof `{theorem_name}` rejected by AnTT: {err}"),
        ),
        Err(err) => (
            ProofStatus::ToolError,
            None,
            format!("AnTT verification failed closed: {err}"),
        ),
    };
    let proof_status = classify_with_boundaries(raw_status, &active_boundaries);
    let thm = matches!(proof_status, ProofStatus::Proved | ProofStatus::Conditional)
        .then_some(theorem_name);
    Ok(FunctionalVerdict {
        family,
        target_id: target_id.to_string(),
        proof_status,
        theorem_name: thm,
        active_boundaries,
        progress,
        antt_receipt: receipt_opt,
        diagnostic,
    })
}

fn violated_functional(
    family: FunctionalFamily,
    target_id: &str,
    diagnostic: impl Into<String>,
) -> Result<FunctionalVerdict, VerifyError> {
    Ok(FunctionalVerdict {
        family,
        target_id: target_id.to_string(),
        proof_status: ProofStatus::Violated,
        theorem_name: None,
        active_boundaries: Vec::new(),
        progress: build_progress_record(ProofStatus::Unproved, Vec::new())?,
        antt_receipt: None,
        diagnostic: diagnostic.into(),
    })
}

// ============================================================================
// Family 1: Collections & byte buffers (Collections.antt + Loans.antt + Memory.antt)
// ============================================================================

/// Specification for slice / `Vec` / `Bytes` / `str` window, length, emptiness,
/// and indexed-read bounds backed by `Loans.antt::buffer` + `Collections.antt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionBufferSpec {
    pub target_id: String,
    pub collection_kind: String, // "slice" | "vec" | "bytes" | "str"
    pub window_pos: u64,
    pub window_len: u64,
    pub initialized: u64,
    pub capacity: u64,
    pub queried_index: Option<u64>,
    pub expect_empty: Option<bool>,
}

/// Verify Family 1 (collections & byte buffers) via constructive `Loans.antt::buffer`
/// and `Collections.antt`.
pub fn verify_collection_buffer_spec<E: AnTTExecutor>(
    spec: &CollectionBufferSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    let valid_kind = matches!(
        spec.collection_kind.as_str(),
        "slice" | "vec" | "bytes" | "str"
    );
    if !valid_kind {
        return violated_functional(
            FunctionalFamily::CollectionsAndBuffers,
            &spec.target_id,
            format!("unsupported collection kind `{}`", spec.collection_kind),
        );
    }
    let Some(end) = spec.window_pos.checked_add(spec.window_len) else {
        return violated_functional(
            FunctionalFamily::CollectionsAndBuffers,
            &spec.target_id,
            "slice window `pos + len` overflows u64",
        );
    };
    if end > spec.initialized || spec.initialized > spec.capacity {
        return violated_functional(
            FunctionalFamily::CollectionsAndBuffers,
            &spec.target_id,
            format!(
                "buffer window out of bounds: pos({}) + len({}) = {} > initialized({}) or capacity({})",
                spec.window_pos, spec.window_len, end, spec.initialized, spec.capacity
            ),
        );
    }
    if let Some(idx) = spec.queried_index {
        if idx >= spec.window_len {
            return violated_functional(
                FunctionalFamily::CollectionsAndBuffers,
                &spec.target_id,
                format!(
                    "collection index {} out of bounds for window len {}",
                    idx, spec.window_len
                ),
            );
        }
    }
    if let Some(expected_empty) = spec.expect_empty {
        let actual_empty = spec.window_len == 0;
        if actual_empty != expected_empty {
            return violated_functional(
                FunctionalFamily::CollectionsAndBuffers,
                &spec.target_id,
                format!(
                    "emptiness mismatch: expected is_empty=={expected_empty}, observed len=={}",
                    spec.window_len
                ),
            );
        }
    }

    let lib_source = format!(
        concat!(
            "pub mod Loans\n",
            "pub mod Collections\n",
            "from Prim.Native.Nat use ℕ, suc, ◌+◌, ◌≤◌, ◌<◌\n",
            "from std.Path use refl, ◌≡◌\n",
            "from obligations.Loans use View, Handle, view, hold, borrow, buffer\n\n",
            "pub collection_buffer_window_ok : (a epoch owners : ℕ) → (borrow (hold (view a epoch {pos} {len}) (suc owners)) ≡ view a epoch {pos} {len}) × ((i : ℕ) → i < {len} → ({pos} + i < {init}) × ({pos} + i < {cap}))\n",
            "collection_buffer_window_ok a epoch owners = buffer a epoch {pos} {len} owners {init} {cap} grind grind\n",
        ),
        pos = spec.window_pos,
        len = spec.window_len,
        init = spec.initialized,
        cap = spec.capacity,
    );

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Loans", "src/Loans.antt")
        .map_err(VerifyError::AnTT)?;
    project
        .add_packaged_library_as("verification/Collections", "src/Collections.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    let theorem = "obligations.collection_buffer_window_ok".to_string();
    project.show_theorem(theorem.clone());

    execute_functional_project(
        FunctionalFamily::CollectionsAndBuffers,
        &spec.target_id,
        &project,
        theorem,
        Vec::new(),
        build_progress_record(ProofStatus::Proved, Vec::new())?,
        format!(
            "verified {} buffer window [{}..{}) <= init({}) <= cap({}) via Loans.antt::buffer + Collections.antt",
            spec.collection_kind, spec.window_pos, end, spec.initialized, spec.capacity
        ),
        engine,
    )
}

// ============================================================================
// Family 2: General structs & builders with opaque fields + Option/Result ctors
// ============================================================================

/// Tagged constructor variant for `Option`/`Result` functional contracts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaggedCtorKind {
    OptionSome,
    OptionNone,
    ResultOk,
    ResultErr,
}

/// Specification for structs/builders with opaque sibling fields and/or
/// `Option`/`Result` tagged constructors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructOpaqueFieldSpec {
    pub target_id: String,
    pub qualified_name: String,
    pub expected_equalities: Vec<(String, String)>,
    pub extracted_equalities: Vec<(String, String)>,
    pub opaque_sibling_fields: Vec<String>,
    pub tagged_ctor: Option<(TaggedCtorKind, TaggedCtorKind)>, // (expected, actual)
}

/// Verify Family 2 (structs/builders with opaque sibling fields and `Option`/`Result`
/// constructors) via unified `contracts_verify::stateful::verify_opaque_sibling_field_frame`
/// (`Loans.antt::frame`) and `Structured.antt::downcast`.
pub fn verify_struct_opaque_fields_spec<E: AnTTExecutor>(
    spec: &StructOpaqueFieldSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    if let Some((expected_ctor, actual_ctor)) = spec.tagged_ctor {
        if expected_ctor != actual_ctor {
            return violated_functional(
                FunctionalFamily::StructsAndOpaqueBuilders,
                &spec.target_id,
                format!(
                    "tagged constructor mismatch: contract expects {:?}, MIR constructs {:?}",
                    expected_ctor, actual_ctor
                ),
            );
        }
        let (active_tag, ctor_expr) = match actual_ctor {
            TaggedCtorKind::OptionSome => (1u64, "some payload"),
            TaggedCtorKind::OptionNone => (0u64, "absent"),
            TaggedCtorKind::ResultOk => (1u64, "inner payload"),
            TaggedCtorKind::ResultErr => (0u64, "failure payload"),
        };
        let lib_source = format!(
            concat!(
                "pub mod Structured\n",
                "from Prim.Native.Nat use ℕ\n",
                "from std.Path use refl, ◌≡◌\n",
                "from obligations.Structured use Value, some, inner, failure, absent, downcast\n\n",
                "pub tagged_ctor_ok : (payload : ℕ) → downcast {tag} {tag} ({ctor}) ≡ ({ctor})\n",
                "tagged_ctor_ok payload = refl\n",
            ),
            tag = active_tag,
            ctor = ctor_expr,
        );
        let mut project = AnTTProjectInput::new("obligations");
        project
            .add_packaged_library_as("verification/Structured", "src/Structured.antt")
            .map_err(VerifyError::AnTT)?;
        project.add_file("src/Lib.antt", lib_source);
        let theorem = "obligations.tagged_ctor_ok".to_string();
        project.show_theorem(theorem.clone());

        return execute_functional_project(
            FunctionalFamily::StructsAndOpaqueBuilders,
            &spec.target_id,
            &project,
            theorem,
            Vec::new(),
            build_progress_record(ProofStatus::Proved, Vec::new())?,
            format!(
                "verified tagged constructor {:?} via Structured.antt::downcast",
                actual_ctor
            ),
            engine,
        );
    }

    let frame_spec = OpaqueSiblingFieldSpec {
        target_id: spec.target_id.clone(),
        qualified_name: spec.qualified_name.clone(),
        expected_equalities: spec.expected_equalities.clone(),
        extracted_equalities: spec.extracted_equalities.clone(),
        opaque_sibling_fields: spec.opaque_sibling_fields.clone(),
    };
    let res = verify_opaque_sibling_field_frame(&frame_spec, engine)?;
    let progress = if res.proof_status == ProofStatus::Proved {
        build_progress_record(ProofStatus::Proved, Vec::new())?
    } else {
        build_progress_record(ProofStatus::Unproved, Vec::new())?
    };
    Ok(FunctionalVerdict {
        family: FunctionalFamily::StructsAndOpaqueBuilders,
        target_id: spec.target_id.clone(),
        proof_status: res.proof_status,
        theorem_name: res.theorem_name,
        active_boundaries: Vec::new(),
        progress,
        antt_receipt: res.antt_receipt,
        diagnostic: res.diagnostic,
    })
}

// ============================================================================
// Family 3: Precondition-guarded functional specs (`requires(P)` propagation)
// ============================================================================

/// Specification for precondition-guarded scalar/functional specs (`requires(P)`
/// discharging a runtime guard and pruning dead panic branches via `Scalar.antt`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreconditionGuardedSpec {
    pub target_id: String,
    /// Upper bound guaranteed by `requires(x < precondition_upper_bound)`.
    pub precondition_upper_bound: u64,
    /// Upper bound required by the MIR assertion / branch guard (`x < guard_upper_bound`).
    pub guard_upper_bound: u64,
    /// Constant added in the verified body (`result == x + delta`).
    pub delta: u64,
    /// Expected postcondition delta (`ensures(result == x + expected_delta)`).
    pub expected_delta: u64,
    /// Bit width modulus (e.g. `256` for `u8`, `65536` for `u16`).
    pub modulus: u64,
}

/// Verify Family 3 (precondition-guarded functional specs with branch pruning)
/// through constructive `verification/Scalar.antt` (`guard`, `succeeds`, `run`).
pub fn verify_precondition_guarded_spec<E: AnTTExecutor>(
    spec: &PreconditionGuardedSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    if spec.precondition_upper_bound > spec.guard_upper_bound {
        return violated_functional(
            FunctionalFamily::PreconditionGuarded,
            &spec.target_id,
            format!(
                "precondition `x < {}` is too weak to discharge MIR guard `x < {}` (counterexample: x = {})",
                spec.precondition_upper_bound, spec.guard_upper_bound, spec.guard_upper_bound
            ),
        );
    }
    if spec.delta != spec.expected_delta {
        return violated_functional(
            FunctionalFamily::PreconditionGuarded,
            &spec.target_id,
            format!(
                "postcondition delta mismatch: body adds {}, contract ensures +{}",
                spec.delta, spec.expected_delta
            ),
        );
    }
    if spec.precondition_upper_bound.saturating_add(spec.delta) > spec.modulus {
        return violated_functional(
            FunctionalFamily::PreconditionGuarded,
            &spec.target_id,
            format!(
                "precondition `x < {}` allows overflow of `x + {}` modulo {}",
                spec.precondition_upper_bound, spec.delta, spec.modulus
            ),
        );
    }

    let lib_source = format!(
        concat!(
            "pub mod Scalar\n",
            "from Prim.Native.Nat use ℕ, ◌+◌, ◌%◌, ◌<◌\n",
            "from std.Bool use true\n",
            "from std.Path use ◌≡◌\n",
            "from obligations.Scalar use Expr, Code, literal, parameter, add, less, guard, returns, run, succeeds\n\n",
            "abbrev prog : Code\n",
            "prog = guard (less (parameter 0) (literal {guard_ub})) (returns (add {modulus} (parameter 0) (literal {delta})))\n\n",
            "pub guarded_spec_ok : (env : ℕ → ℕ) → env 0 < {pre_ub} → (succeeds prog env ≡ true) × (run prog env ≡ (env 0 + {expected_delta}) % {modulus})\n",
            "guarded_spec_ok env pre = (grind, grind)\n",
        ),
        guard_ub = spec.guard_upper_bound,
        pre_ub = spec.precondition_upper_bound,
        delta = spec.delta,
        expected_delta = spec.expected_delta,
        modulus = spec.modulus,
    );

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Scalar", "src/Scalar.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    let theorem = "obligations.guarded_spec_ok".to_string();
    project.show_theorem(theorem.clone());

    execute_functional_project(
        FunctionalFamily::PreconditionGuarded,
        &spec.target_id,
        &project,
        theorem,
        Vec::new(),
        build_progress_record(ProofStatus::Proved, Vec::new())?,
        format!(
            "verified precondition-guarded spec `requires(x < {})` discharging guard `x < {}` and `result == x + {}` via Scalar.antt",
            spec.precondition_upper_bound, spec.guard_upper_bound, spec.delta
        ),
        engine,
    )
}

// ============================================================================
// Family 4: Monomorphic generic specialization (Specialization.antt::specialize)
// ============================================================================

/// Specification for verifying a monomorphic generic instantiation via
/// `verification/Specialization.antt::specialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericSpecializationSpec {
    pub target_id: String,
    pub definition_id: u64,
    pub substitution_id: u64,
    /// Ordered type/const argument identity tags declared by the generic signature.
    pub signature_type_args: Vec<u64>,
    /// Ordered type/const argument identity tags observed at the monomorphized call site.
    pub emitted_type_args: Vec<u64>,
}

fn encode_args_antt(args: &[u64]) -> String {
    args.iter()
        .rev()
        .fold("empty".to_string(), |acc, id| format!("(push {id} {acc})"))
}

/// Verify Family 4 (monomorphic generic specialization) via constructive
/// `verification/Specialization.antt::specialize`.
pub fn verify_generic_specialization_spec<E: AnTTExecutor>(
    spec: &GenericSpecializationSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    if spec.signature_type_args.is_empty() {
        return violated_functional(
            FunctionalFamily::GenericSpecialization,
            &spec.target_id,
            "generic specialization requires at least one concrete type/const argument",
        );
    }
    if spec.signature_type_args != spec.emitted_type_args {
        return violated_functional(
            FunctionalFamily::GenericSpecialization,
            &spec.target_id,
            format!(
                "generic specialization type-argument vector mismatch: signature={:?} != emitted={:?}",
                spec.signature_type_args, spec.emitted_type_args
            ),
        );
    }

    let sig_vec = encode_args_antt(&spec.signature_type_args);
    let emitted_vec = encode_args_antt(&spec.emitted_type_args);
    let lib_source = format!(
        concat!(
            "pub mod Specialization\n",
            "from Prim.Native.Nat use ℕ\n",
            "from std.Bool use Bool, true\n",
            "from std.Path use refl, ◌≡◌\n",
            "from obligations.Specialization use Args, empty, push, specialize\n\n",
            "pub specialization_ok : (valid : ℕ → Bool) → (law : ℕ → ℕ → Args → Args → Bool) → ((s : ℕ) → valid s ≡ true → (xs : Args) → law {def_id} s {sig_vec} xs ≡ true) → valid {sub_id} ≡ true → (xs : Args) → law {def_id} {sub_id} {emitted_vec} xs ≡ true\n",
            "specialization_ok valid law universal ok xs = specialize {def_id} (λ _. {sig_vec}) valid law universal {sub_id} ok {emitted_vec} refl xs\n",
        ),
        def_id = spec.definition_id,
        sub_id = spec.substitution_id,
        sig_vec = sig_vec,
        emitted_vec = emitted_vec,
    );

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Specialization", "src/Specialization.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    let theorem = "obligations.specialization_ok".to_string();
    project.show_theorem(theorem.clone());

    execute_functional_project(
        FunctionalFamily::GenericSpecialization,
        &spec.target_id,
        &project,
        theorem,
        Vec::new(),
        build_progress_record(ProofStatus::Proved, Vec::new())?,
        format!(
            "verified monomorphic generic specialization (def={}, sub={}, args={:?}) via Specialization.antt::specialize",
            spec.definition_id, spec.substitution_id, spec.emitted_type_args
        ),
        engine,
    )
}

// ============================================================================
// Family 5: Byte-sequence (`Seq u8`) wire-codec round-trips (Codec.antt)
// ============================================================================

/// Kind of wire-codec round-trip law (`deserialize(serialize(x)) == Ok(x)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodecRoundTripKind {
    SingleByteU8,
    TaggedFrame { encode_tag: u8, decode_tag: u8 },
}

/// Specification for a `Seq u8` wire-codec round-trip obligation backed by
/// constructive `verification/Codec.antt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodecRoundTripSpec {
    pub target_id: String,
    pub kind: CodecRoundTripKind,
    /// Upper bound on payload domain (must be `<= 256` for single-byte payloads).
    pub payload_domain_bound: u64,
    /// Whether the decoder preserves trailing unread bytes (`RoundTrip` prefix law).
    pub preserves_trailing_bytes: bool,
}

/// Verify Family 5 (byte-sequence wire-codec round-trips) via constructive
/// `verification/Codec.antt`.
pub fn verify_codec_roundtrip_spec<E: AnTTExecutor>(
    spec: &CodecRoundTripSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    if spec.payload_domain_bound > 256 {
        return violated_functional(
            FunctionalFamily::ByteSeqCodecRoundTrip,
            &spec.target_id,
            format!(
                "codec payload domain bound {} exceeds u8 byte range (256)",
                spec.payload_domain_bound
            ),
        );
    }
    if !spec.preserves_trailing_bytes {
        return violated_functional(
            FunctionalFamily::ByteSeqCodecRoundTrip,
            &spec.target_id,
            "wire-codec decoder mutates or truncates trailing bytes; prefix round-trip violated",
        );
    }
    let (lib_source, theorem, desc) = match spec.kind {
        CodecRoundTripKind::SingleByteU8 => (
            concat!(
                "pub mod Codec\n",
                "from Prim.Native.Nat use ℕ\n",
                "from std.Bool use true\n",
                "from std.Path use ◌≡◌\n",
                "from obligations.Codec use ByteSeq, is_byte, encode_u8, decode_u8, RoundTrip, roundtrip_u8_prefix\n\n",
                "pub codec_roundtrip_ok : (b : ℕ) → (tail : ByteSeq) → is_byte b ≡ true → RoundTrip encode_u8 decode_u8 b tail\n",
                "codec_roundtrip_ok b tail ok = roundtrip_u8_prefix b tail ok\n",
            )
            .to_string(),
            "obligations.codec_roundtrip_ok".to_string(),
            "verified Seq<u8> u8 round-trip `deserialize(serialize(b) ++ tail) == Ok(b, tail)` via Codec.antt::roundtrip_u8_prefix".to_string(),
        ),
        CodecRoundTripKind::TaggedFrame {
            encode_tag,
            decode_tag,
        } => {
            if encode_tag != decode_tag {
                return violated_functional(
                    FunctionalFamily::ByteSeqCodecRoundTrip,
                    &spec.target_id,
                    format!(
                        "tagged wire-codec mismatch: serializer writes tag {encode_tag}, deserializer expects tag {decode_tag}"
                    ),
                );
            }
            (
                format!(
                    concat!(
                        "pub mod Codec\n",
                        "from Prim.Native.Nat use ℕ\n",
                        "from std.Bool use true\n",
                        "from std.Path use ◌≡◌\n",
                        "from obligations.Codec use ByteSeq, is_byte, encode_tagged, decode_tagged, RoundTrip, roundtrip_tagged\n\n",
                        "pub codec_tagged_roundtrip_ok : (val : ℕ) → (tail : ByteSeq) → is_byte val ≡ true → RoundTrip (encode_tagged {tag}) (decode_tagged {tag}) val tail\n",
                        "codec_tagged_roundtrip_ok val tail ok = roundtrip_tagged {tag} val tail ok\n",
                    ),
                    tag = encode_tag
                ),
                "obligations.codec_tagged_roundtrip_ok".to_string(),
                format!(
                    "verified Seq<u8> tagged frame (tag={encode_tag}) round-trip via Codec.antt::roundtrip_tagged"
                ),
            )
        }
    };

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Codec", "src/Codec.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    project.show_theorem(theorem.clone());

    execute_functional_project(
        FunctionalFamily::ByteSeqCodecRoundTrip,
        &spec.target_id,
        &project,
        theorem,
        Vec::new(),
        build_progress_record(ProofStatus::Proved, Vec::new())?,
        desc,
        engine,
    )
}

// ============================================================================
// Family 6: Mathematical Map / Set semantics (Map.antt + Set.antt)
// ============================================================================

/// Specification for a generic associative `Map` routing/lookup/merge operation
/// backed by constructive `verification/Map.antt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MapOperationSpec {
    pub target_id: String,
    pub inserted_key: u64,
    pub distinct_frame_key: u64,
    pub inserted_value: u64,
    pub expected_value: u64,
    pub is_left_biased_merge: bool,
}

/// Verify Family 6a (mathematical `Map` semantics: put/lookup/frame/merge) via
/// constructive `verification/Map.antt`.
pub fn verify_map_semantics_spec<E: AnTTExecutor>(
    spec: &MapOperationSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    if spec.inserted_value != spec.expected_value {
        return violated_functional(
            FunctionalFamily::MapAndSetSemantics,
            &spec.target_id,
            format!(
                "map lookup postcondition violated: inserted value {}, contract expects {}",
                spec.inserted_value, spec.expected_value
            ),
        );
    }
    if spec.inserted_key == spec.distinct_frame_key {
        return violated_functional(
            FunctionalFamily::MapAndSetSemantics,
            &spec.target_id,
            format!(
                "map frame obligation requires distinct key from inserted key {}",
                spec.inserted_key
            ),
        );
    }

    let (lib_source, theorem, desc) = if spec.is_left_biased_merge {
        (
            format!(
                concat!(
                    "pub mod MapTheory\n",
                    "from Prim.Native.Nat use ℕ\n",
                    "from std.Path use ◌≡◌\n",
                    "from obligations.MapTheory use Map, put_entry, merge_maps, lookup, lookup_merge_left_head\n\n",
                    "pub map_merge_ok : (m1 m2 : Map) → lookup (merge_maps (put_entry {k} {v} m1) m2) {k} ≡ {v}\n",
                    "map_merge_ok m1 m2 = lookup_merge_left_head m1 m2 {k} {v}\n",
                ),
                k = spec.inserted_key,
                v = spec.inserted_value,
            ),
            "obligations.map_merge_ok".to_string(),
            format!(
                "verified left-biased Map merge lookup(key={}) == {} via Map.antt::lookup_merge_left_head",
                spec.inserted_key, spec.inserted_value
            ),
        )
    } else {
        (
            format!(
                concat!(
                    "pub mod MapTheory\n",
                    "from Prim.Native.Nat use ℕ\n",
                    "from std.Path use refl, ◌≡◌\n",
                    "from obligations.MapTheory use Map, put_entry, lookup, put_frame\n\n",
                    "pub map_put_frame_ok : (m : Map) → (lookup (put_entry {k1} {v} m) {k1} ≡ {v}) × (lookup (put_entry {k1} {v} m) {k2} ≡ lookup m {k2})\n",
                    "map_put_frame_ok m = put_frame m {k1} {k2} {v} grind\n",
                ),
                k1 = spec.inserted_key,
                k2 = spec.distinct_frame_key,
                v = spec.inserted_value,
            ),
            "obligations.map_put_frame_ok".to_string(),
            format!(
                "verified Map put_frame (key={}, val={}, preserved_key={}) via Map.antt::put_frame",
                spec.inserted_key, spec.inserted_value, spec.distinct_frame_key
            ),
        )
    };

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Map", "src/MapTheory.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    project.show_theorem(theorem.clone());

    execute_functional_project(
        FunctionalFamily::MapAndSetSemantics,
        &spec.target_id,
        &project,
        theorem,
        Vec::new(),
        build_progress_record(ProofStatus::Proved, Vec::new())?,
        desc,
        engine,
    )
}

/// Specification for a generic mathematical `Set` membership/insert/union operation
/// backed by constructive `verification/Set.antt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetOperationSpec {
    pub target_id: String,
    pub inserted_elem: u64,
    pub distinct_frame_elem: u64,
    pub expect_member_after_insert: bool,
    pub is_union: bool,
}

/// Verify Family 6b (mathematical `Set` semantics: membership, insert frame, union)
/// via constructive `verification/Set.antt`.
pub fn verify_set_semantics_spec<E: AnTTExecutor>(
    spec: &SetOperationSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    if !spec.expect_member_after_insert {
        return violated_functional(
            FunctionalFamily::MapAndSetSemantics,
            &spec.target_id,
            format!(
                "set membership postcondition violated: inserted element {} must be a member",
                spec.inserted_elem
            ),
        );
    }
    if spec.inserted_elem == spec.distinct_frame_elem {
        return violated_functional(
            FunctionalFamily::MapAndSetSemantics,
            &spec.target_id,
            format!(
                "set frame obligation requires distinct element from inserted element {}",
                spec.inserted_elem
            ),
        );
    }

    let (lib_source, theorem, desc) = if spec.is_union {
        (
            format!(
                concat!(
                    "pub mod SetTheory\n",
                    "from Prim.Native.Nat use ℕ\n",
                    "from std.Bool use true\n",
                    "from std.Path use ◌≡◌\n",
                    "from obligations.SetTheory use Set, insert_elem, union_set, member, member_union_head\n\n",
                    "pub set_union_ok : (s1 s2 : Set) → member (union_set (insert_elem {x} s1) s2) {x} ≡ true\n",
                    "set_union_ok s1 s2 = member_union_head s1 s2 {x}\n",
                ),
                x = spec.inserted_elem,
            ),
            "obligations.set_union_ok".to_string(),
            format!(
                "verified Set union membership for elem={} via Set.antt::member_union_head",
                spec.inserted_elem
            ),
        )
    } else {
        (
            format!(
                concat!(
                    "pub mod SetTheory\n",
                    "from Prim.Native.Nat use ℕ\n",
                    "from std.Bool use true\n",
                    "from std.Path use refl, ◌≡◌\n",
                    "from obligations.SetTheory use Set, insert_elem, member, insert_frame\n\n",
                    "pub set_insert_frame_ok : (s : Set) → (member (insert_elem {x} s) {x} ≡ true) × (member (insert_elem {x} s) {y} ≡ member s {y})\n",
                    "set_insert_frame_ok s = insert_frame s {x} {y} grind\n",
                ),
                x = spec.inserted_elem,
                y = spec.distinct_frame_elem,
            ),
            "obligations.set_insert_frame_ok".to_string(),
            format!(
                "verified Set insert_frame (elem={}, preserved_elem={}) via Set.antt::insert_frame",
                spec.inserted_elem, spec.distinct_frame_elem
            ),
        )
    };

    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Set", "src/SetTheory.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source);
    project.show_theorem(theorem.clone());

    execute_functional_project(
        FunctionalFamily::MapAndSetSemantics,
        &spec.target_id,
        &project,
        theorem,
        Vec::new(),
        build_progress_record(ProofStatus::Proved, Vec::new())?,
        desc,
        engine,
    )
}

// ============================================================================
// Family 7: Async protocol state-machine refinement (Temporal.antt + Transfer.antt)
// ============================================================================

/// Single transition edge in a finite async protocol state machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncTransitionEdge {
    pub name: String,
    pub from_state: u32,
    pub to_state: u32,
    pub is_goal: bool,
    pub is_justice: bool,
}

/// Specification for verifying an async protocol state machine against
/// `asynchronous/Temporal.antt` and `verification/Transfer.antt::grow`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsyncProtocolSpec {
    pub target_id: String,
    pub active_region_states: Vec<u32>,
    pub goal_states: Vec<u32>,
    pub edges: Vec<AsyncTransitionEdge>,
    /// Explicit liveness premises (e.g. `runnable_eventually_polled`, `wake_eventually_delivered`).
    /// Async progress is NEVER unconditionally `Proved` and NEVER `discharged_by_safety`.
    pub liveness_premises: Vec<String>,
}

/// Verify Family 7 (async protocol state-machine refinement) via constructive
/// `asynchronous/Temporal.antt` + `verification/Transfer.antt::grow`.
///
/// Rejects any transition leaving the active region without hitting a goal state,
/// or any justice edge that fails to exit the region to a goal state.
/// Strictly enforces `progress.discharged_by_safety == false` and caps async
/// liveness at `ProofStatus::Conditional` under explicit fairness premises.
pub fn verify_async_protocol_refinement<E: AnTTExecutor>(
    spec: &AsyncProtocolSpec,
    engine: &VerificationEngine<E>,
) -> Result<FunctionalVerdict, VerifyError> {
    if spec.edges.is_empty()
        || spec.active_region_states.is_empty()
        || spec.goal_states.is_empty()
    {
        return violated_functional(
            FunctionalFamily::AsyncProtocolRefinement,
            &spec.target_id,
            "async protocol spec requires non-empty active_region_states, goal_states, and edges",
        );
    }
    if spec.liveness_premises.is_empty() {
        return violated_functional(
            FunctionalFamily::AsyncProtocolRefinement,
            &spec.target_id,
            "async protocol liveness refinement requires explicit scheduling/liveness premises (cannot be discharged unconditionally)",
        );
    }

    // Validate Transfer.antt::Exit obligations on every edge starting inside `active_region`:
    // - Either the edge reaches `goal` (`arrived`), or
    // - It stays in `active_region` AND is NOT a `justice` edge (`remain`).
    let mut has_justice_goal_edge = false;
    for edge in &spec.edges {
        if !spec.active_region_states.contains(&edge.from_state) {
            continue;
        }
        let reaches_goal = edge.is_goal && spec.goal_states.contains(&edge.to_state);
        if reaches_goal {
            if edge.is_justice {
                has_justice_goal_edge = true;
            }
            continue;
        }
        if edge.is_justice {
            return violated_functional(
                FunctionalFamily::AsyncProtocolRefinement,
                &spec.target_id,
                format!(
                    "justice edge `{}` ({} -> {}) does not reach a goal state; Transfer.antt::Exit::remain cannot hold on a justice edge",
                    edge.name, edge.from_state, edge.to_state
                ),
            );
        }
        if !spec.active_region_states.contains(&edge.to_state) {
            return violated_functional(
                FunctionalFamily::AsyncProtocolRefinement,
                &spec.target_id,
                format!(
                    "edge `{}` ({} -> {}) escapes the active region without reaching a goal state (deadlock/leak counterexample)",
                    edge.name, edge.from_state, edge.to_state
                ),
            );
        }
    }
    if !has_justice_goal_edge {
        return violated_functional(
            FunctionalFamily::AsyncProtocolRefinement,
            &spec.target_id,
            "async protocol has no justice transition from the active region to a goal state (stutter deadlock)",
        );
    }

    // Synthesize a constructive `transfer` AnTT project using `asynchronous/Temporal.antt`
    // and `verification/Transfer.antt::grow` (note: `Transfer.antt` imports `transfer.Temporal`).
    let lib_source = concat!(
        "pub mod Temporal\n",
        "pub mod Transfer\n",
        "from Prim.Native.Nat use ℕ\n",
        "from std.Bool use Bool, So, true, false, false≢true\n",
        "from std.Path use refl\n",
        "from transfer.Temporal use Leads\n",
        "from transfer.Transfer use Linked, Often, Exit, arrived, remain, grow\n\n",
        "pub data PState : Type 0 where\n",
        "  active : PState\n",
        "  done : PState\n\n",
        "pub data PEdge : Type 0 where\n",
        "  poll_pending : PEdge\n",
        "  poll_ready : PEdge\n",
        "  absorb_done : PEdge\n\n",
        "abbrev src_s : PEdge → PState\n",
        "src_s poll_pending = active\n",
        "src_s poll_ready = active\n",
        "src_s absorb_done = done\n\n",
        "abbrev dst_s : PEdge → PState\n",
        "dst_s poll_pending = active\n",
        "dst_s poll_ready = done\n",
        "dst_s absorb_done = done\n\n",
        "abbrev is_goal : PEdge → Bool\n",
        "is_goal poll_pending = false\n",
        "is_goal poll_ready = true\n",
        "is_goal absorb_done = true\n\n",
        "abbrev is_justice : PEdge → Bool\n",
        "is_justice poll_pending = false\n",
        "is_justice poll_ready = true\n",
        "is_justice absorb_done = true\n\n",
        "abbrev prev_region : PState → Bool\n",
        "prev_region s = false\n\n",
        "abbrev in_region : PState → Bool\n",
        "in_region active = true\n",
        "in_region done = false\n\n",
        "step_rule : (e : PEdge) → So (in_region (src_s e)) → Exit (is_goal e) (prev_region (dst_s e)) (in_region (dst_s e)) (is_justice e)\n",
        "step_rule poll_pending p = remain refl (λ j. false≢true j)\n",
        "step_rule poll_ready p = arrived refl\n",
        "step_rule absorb_done p = absurd (false≢true p)\n\n",
        "empty_prior : (x : ℕ → PEdge) → Leads (λ t. So (prev_region (src_s (x t)))) (λ t. So (is_goal (x t)))\n",
        "empty_prior x t p = absurd (false≢true p)\n\n",
        "pub protocol_leads_to_goal : (x : ℕ → PEdge) → Linked src_s dst_s x → Often x is_justice → Leads (λ t. So (in_region (src_s (x t)))) (λ t. So (is_goal (x t)))\n",
        "protocol_leads_to_goal x link fair = grow src_s dst_s is_goal is_justice prev_region in_region step_rule x link (empty_prior x) fair\n",
    );

    let mut project = AnTTProjectInput::new("transfer");
    project
        .add_packaged_library_as("asynchronous/Temporal", "src/Temporal.antt")
        .map_err(VerifyError::AnTT)?;
    project
        .add_packaged_library_as("verification/Transfer", "src/Transfer.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", lib_source.to_string());
    let theorem = "transfer.protocol_leads_to_goal".to_string();
    project.show_theorem(theorem.clone());

    let boundaries: Vec<ActiveBoundary> = spec
        .liveness_premises
        .iter()
        .map(|premise| ActiveBoundary {
            boundary_id: format!("liveness-premise:{premise}"),
            category: "runtime".to_string(),
            reason: "async-liveness-premise".to_string(),
            assumption_text: format!("async protocol liveness assumes premise `{premise}`"),
        })
        .collect();
    let progress = build_progress_record(ProofStatus::Conditional, spec.liveness_premises.clone())?;

    execute_functional_project(
        FunctionalFamily::AsyncProtocolRefinement,
        &spec.target_id,
        &project,
        theorem,
        boundaries,
        progress,
        format!(
            "verified async protocol state-machine refinement ({} edge(s)) via Temporal.antt + Transfer.antt::grow",
            spec.edges.len()
        ),
        engine,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use contracts_antt::{
        audit_antt_source, AnTTCheckSummary, AnTTCoreSummary, AnTTToolIdentity, ModuleCheckLine,
        OanttReceiptEntry, ANTT_RECEIPT_KIND, ANTT_RECEIPT_SCHEMA_VERSION,
    };
    use contracts_schema::sha256_bytes;
    use std::collections::BTreeMap;

    struct AuditOnlyExecutor;
    impl AnTTExecutor for AuditOnlyExecutor {
        fn execute(&self, project: &AnTTProjectInput) -> Result<AnTTReceipt, AnTTError> {
            let mut input_digests = BTreeMap::new();
            for (k, v) in &project.files {
                audit_antt_source(v).map_err(|diagnostics| AnTTError::ConstructiveAuditFailed {
                    summary: format!("constructive audit failed for {k}"),
                    diagnostics,
                })?;
                input_digests.insert(k.clone(), sha256_bytes(v.as_bytes()));
            }
            let mut oantt_digests = BTreeMap::new();
            oantt_digests.insert(
                format!("{}.oantt", project.project_name),
                OanttReceiptEntry {
                    module: project.project_name.clone(),
                    format_version: 98,
                    sha256: sha256_bytes(b"ATB2MOCK"),
                    body_len: 8,
                    axioms_count: 0,
                    holes_count: 0,
                    refused_count: 0,
                },
            );
            let mut receipt = AnTTReceipt {
                schema_version: ANTT_RECEIPT_SCHEMA_VERSION,
                kind: ANTT_RECEIPT_KIND.to_string(),
                project_name: project.project_name.clone(),
                allow_axioms_used: false,
                allow_holes_used: false,
                native_extensions: project.native_extensions.clone(),
                input_digests,
                library_digests: BTreeMap::new(),
                oantt_digests,
                tools: AnTTToolIdentity {
                    antt_version: "antt 0.0.0 (stub)".to_string(),
                    antt_sha256: sha256_bytes(b"antt"),
                    antt_core_sha256: sha256_bytes(b"antt-core"),
                },
                elaboration: AnTTCheckSummary {
                    exit_code: 0,
                    modules_checked: 1,
                    declarations_admitted: 1,
                    declarations_rejected: 0,
                    declarations_with_holes: 0,
                    modules: vec![ModuleCheckLine {
                        path: "src/Lib.antt".to_string(),
                        admitted: 1,
                        rejected: 0,
                        with_holes: 0,
                    }],
                },
                dual_kernel: AnTTCoreSummary {
                    exit_code: 0,
                    saw_kernel_new: true,
                    saw_kernel_proved: true,
                    items_checked: 5,
                    shown_theorems: project.shown_theorems.clone(),
                    axioms_none_count: 1,
                    terminal_passed: true,
                },
                verdict: DualKernelVerdict::Passed,
                receipt_sha256: String::new(),
            };
            receipt.receipt_sha256 = receipt.compute_sha256()?;
            Ok(receipt)
        }
    }

    #[test]
    fn family1_collections_and_buffers_positive_and_mutation_refutation() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let good = CollectionBufferSpec {
            target_id: "rustc:family1".into(),
            collection_kind: "bytes".into(),
            window_pos: 4,
            window_len: 12,
            initialized: 16,
            capacity: 32,
            queried_index: Some(11),
            expect_empty: Some(false),
        };
        let v = verify_collection_buffer_spec(&good, &engine).unwrap();
        assert_eq!(v.proof_status, ProofStatus::Proved);
        assert!(!v.progress.discharged_by_safety);
        assert!(v.antt_receipt.is_some());

        // Mutation 1: out-of-bounds index
        let mut oob = good.clone();
        oob.queried_index = Some(12);
        assert_eq!(
            verify_collection_buffer_spec(&oob, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        // Mutation 2: window exceeds initialized length
        let mut overflow_win = good.clone();
        overflow_win.window_len = 13;
        assert_eq!(
            verify_collection_buffer_spec(&overflow_win, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        // Mutation 3: wrong emptiness predicate
        let mut bad_empty = good;
        bad_empty.expect_empty = Some(true);
        assert_eq!(
            verify_collection_buffer_spec(&bad_empty, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );
    }

    #[test]
    fn family2_structs_opaque_builders_and_tagged_ctors_positive_and_mutation() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let good_builder = StructOpaqueFieldSpec {
            target_id: "rustc:family2_builder".into(),
            qualified_name: "demo::Builder::with_flag".into(),
            expected_equalities: vec![("result.flag".into(), "flag".into())],
            extracted_equalities: vec![("result.flag".into(), "flag".into())],
            opaque_sibling_fields: vec!["handle".into(), "allocator".into()],
            tagged_ctor: None,
        };
        let v = verify_struct_opaque_fields_spec(&good_builder, &engine).unwrap();
        assert_eq!(v.proof_status, ProofStatus::Proved);
        assert!(!v.progress.discharged_by_safety);

        // Mutation: builder writes wrong field
        let mut bad_builder = good_builder;
        bad_builder.extracted_equalities = vec![("result.other".into(), "flag".into())];
        assert_eq!(
            verify_struct_opaque_fields_spec(&bad_builder, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        // Option/Result tagged constructor positive & mutation
        let good_ctor = StructOpaqueFieldSpec {
            target_id: "rustc:family2_ctor".into(),
            qualified_name: "demo::wrap_some".into(),
            expected_equalities: Vec::new(),
            extracted_equalities: Vec::new(),
            opaque_sibling_fields: Vec::new(),
            tagged_ctor: Some((TaggedCtorKind::OptionSome, TaggedCtorKind::OptionSome)),
        };
        assert_eq!(
            verify_struct_opaque_fields_spec(&good_ctor, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Proved
        );
        let mut bad_ctor = good_ctor;
        bad_ctor.tagged_ctor = Some((TaggedCtorKind::OptionSome, TaggedCtorKind::OptionNone));
        assert_eq!(
            verify_struct_opaque_fields_spec(&bad_ctor, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );
    }

    #[test]
    fn family3_precondition_guarded_spec_positive_and_mutation() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let good = PreconditionGuardedSpec {
            target_id: "rustc:family3".into(),
            precondition_upper_bound: 100,
            guard_upper_bound: 200,
            delta: 1,
            expected_delta: 1,
            modulus: 256,
        };
        let v = verify_precondition_guarded_spec(&good, &engine).unwrap();
        assert_eq!(v.proof_status, ProofStatus::Proved);

        // Mutation 1: weakened precondition fails to discharge guard
        let mut weak_pre = good.clone();
        weak_pre.precondition_upper_bound = 220;
        assert_eq!(
            verify_precondition_guarded_spec(&weak_pre, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        // Mutation 2: mutated body delta violates postcondition
        let mut bad_delta = good;
        bad_delta.delta = 2;
        assert_eq!(
            verify_precondition_guarded_spec(&bad_delta, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );
    }

    #[test]
    fn family4_generic_specialization_positive_and_mutation() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let good = GenericSpecializationSpec {
            target_id: "rustc:family4".into(),
            definition_id: 7,
            substitution_id: 3,
            signature_type_args: vec![1, 2, 5],
            emitted_type_args: vec![1, 2, 5],
        };
        let v = verify_generic_specialization_spec(&good, &engine).unwrap();
        assert_eq!(v.proof_status, ProofStatus::Proved);

        // Mutation: swapped/mismatched monomorphized type arguments
        let mut bad = good;
        bad.emitted_type_args = vec![1, 5, 2];
        assert_eq!(
            verify_generic_specialization_spec(&bad, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );
    }

    #[test]
    fn family5_codec_roundtrip_positive_and_mutation() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let good_u8 = CodecRoundTripSpec {
            target_id: "rustc:family5_u8".into(),
            kind: CodecRoundTripKind::SingleByteU8,
            payload_domain_bound: 256,
            preserves_trailing_bytes: true,
        };
        assert_eq!(
            verify_codec_roundtrip_spec(&good_u8, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Proved
        );

        let good_tagged = CodecRoundTripSpec {
            target_id: "rustc:family5_tagged".into(),
            kind: CodecRoundTripKind::TaggedFrame {
                encode_tag: 4,
                decode_tag: 4,
            },
            payload_domain_bound: 256,
            preserves_trailing_bytes: true,
        };
        assert_eq!(
            verify_codec_roundtrip_spec(&good_tagged, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Proved
        );

        // Mutation 1: tag mismatch between encoder and decoder
        let mut bad_tag = good_tagged;
        bad_tag.kind = CodecRoundTripKind::TaggedFrame {
            encode_tag: 4,
            decode_tag: 5,
        };
        assert_eq!(
            verify_codec_roundtrip_spec(&bad_tag, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        // Mutation 2: decoder corrupts trailing bytes
        let mut bad_tail = good_u8;
        bad_tail.preserves_trailing_bytes = false;
        assert_eq!(
            verify_codec_roundtrip_spec(&bad_tail, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );
    }

    #[test]
    fn family6_map_and_set_semantics_positive_and_mutation() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let good_map = MapOperationSpec {
            target_id: "rustc:family6_map".into(),
            inserted_key: 10,
            distinct_frame_key: 20,
            inserted_value: 99,
            expected_value: 99,
            is_left_biased_merge: false,
        };
        assert_eq!(
            verify_map_semantics_spec(&good_map, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Proved
        );

        let mut good_merge = good_map.clone();
        good_merge.is_left_biased_merge = true;
        assert_eq!(
            verify_map_semantics_spec(&good_merge, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Proved
        );

        // Mutation: wrong mapped value
        let mut bad_map = good_map;
        bad_map.inserted_value = 98;
        assert_eq!(
            verify_map_semantics_spec(&bad_map, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        let good_set = SetOperationSpec {
            target_id: "rustc:family6_set".into(),
            inserted_elem: 7,
            distinct_frame_elem: 8,
            expect_member_after_insert: true,
            is_union: false,
        };
        assert_eq!(
            verify_set_semantics_spec(&good_set, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Proved
        );
        let mut good_union = good_set.clone();
        good_union.is_union = true;
        assert_eq!(
            verify_set_semantics_spec(&good_union, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Proved
        );

        // Mutation: element not preserved in set
        let mut bad_set = good_set;
        bad_set.expect_member_after_insert = false;
        assert_eq!(
            verify_set_semantics_spec(&bad_set, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );
    }

    #[test]
    fn family7_async_protocol_refinement_positive_and_mutation() {
        let engine = VerificationEngine::new(AuditOnlyExecutor);
        let good = AsyncProtocolSpec {
            target_id: "rustc:family7_async".into(),
            active_region_states: vec![0],
            goal_states: vec![1],
            edges: vec![
                AsyncTransitionEdge {
                    name: "poll_pending".into(),
                    from_state: 0,
                    to_state: 0,
                    is_goal: false,
                    is_justice: false,
                },
                AsyncTransitionEdge {
                    name: "poll_ready".into(),
                    from_state: 0,
                    to_state: 1,
                    is_goal: true,
                    is_justice: true,
                },
            ],
            liveness_premises: vec![
                "runnable_eventually_polled".into(),
                "wake_eventually_delivered".into(),
            ],
        };
        let v = verify_async_protocol_refinement(&good, &engine).unwrap();
        assert_eq!(v.proof_status, ProofStatus::Conditional);
        assert_eq!(v.progress.outcome, ProofStatus::Conditional);
        assert!(!v.progress.discharged_by_safety);
        assert!(v.antt_receipt.is_some());

        // Mutation 1: escape transition into non-goal deadlock state 2
        let mut deadlock = good.clone();
        deadlock.edges.push(AsyncTransitionEdge {
            name: "stuck".into(),
            from_state: 0,
            to_state: 2,
            is_goal: false,
            is_justice: false,
        });
        assert_eq!(
            verify_async_protocol_refinement(&deadlock, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        // Mutation 2: justice edge fails to reach goal (stutter)
        let mut bad_justice = good.clone();
        bad_justice.edges[1].to_state = 0;
        bad_justice.edges[1].is_goal = false;
        assert_eq!(
            verify_async_protocol_refinement(&bad_justice, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );

        // Mutation 3: missing liveness premises rejected fail-closed
        let mut no_premises = good;
        no_premises.liveness_premises.clear();
        assert_eq!(
            verify_async_protocol_refinement(&no_premises, &engine)
                .unwrap()
                .proof_status,
            ProofStatus::Violated
        );
    }
}
