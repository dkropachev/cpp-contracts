//! Native Rust `#191` C++ IR and lifetime extraction models integrated into
//! the shared cross-language verification IR (`SharedVerificationUnit`):
//!
//! 1. `templates`: concrete template specialization receipts (primary template,
//!    ordered concrete arguments, layout, source digest, sealed SHA-256 receipt).
//! 2. `subobjects`: base/member layout offsets, default initializers,
//!    `std::optional`/`optimized_optional` engagement guards, placement new/destroy,
//!    and union active payload tag maps.
//! 3. `intrusive`: single-list hook/queue ownership (`safe-link` vs `auto-unlink`)
//!    and non-dangling unlink-on-destroy/move invariants.
//! 4. `dispatch`: virtual dispatch resolution tables & explicit behavioral contracts
//!    enforcing `used_as_axiom == false` and `discharged_by_safety == false`.
//! 5. `unwinding`: `CXCursor_ExceptionSpecificationKind` (`{1,4,9}` vs `{5,6,7,8}`),
//!    reverse-order RAII landingpad cleanups, and `noexcept`/double-exception edges.

use contracts_frontend_rust::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedContract, SharedExpr,
    SharedLanguage, SharedParameter, SharedType, SharedVerificationUnit, SourceLocation,
    SourceSpan, SHARED_IR_SCHEMA_VERSION, SHARED_IR_SEMANTICS,
};
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, AnnotationStatus, ProofStatus};
use contracts_sidecar::{
    parse_contract_expression, BinaryOp, ExprContext, ExprDomainMode, ExprType, TypedExpr,
    TypedExprKind, UnaryOp,
};
use serde::{de, Deserialize, Deserializer, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::error::CppFrontendError;
use crate::ir::{ExtractionStatus, IrExpr, IrFunction, IrPlace, IrStmt, IrType, IrVariable};
use crate::libclang::{
    ExtractedFunction, ExtractedRecord, SourceLoc, TemplateArgInfo,
    COMPUTED_OR_UNEVALUATED_NOEXCEPT_EST, UNCONDITIONAL_NOEXCEPT_EST,
};

// ============================================================================
// 1. Templates: Specialization Receipts
// ============================================================================

/// Kind of C++ template specialization receipt.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SpecializationKind {
    ClassTemplateSpecialization,
    FunctionTemplateSpecialization,
    ClassTemplateMemberSpecialization,
}

/// Supported concrete template argument kinds (`type`, `integral`, `nullptr`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum TemplateArgument {
    Type { index: u32, canonical_type: String },
    Integral { index: u32, value: i64 },
    Nullptr { index: u32 },
}

/// Sealed concrete C++ template specialization receipt (`#191`).
///
/// Deserialization validates all receipt invariants and cryptographic fingerprint fail-closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TemplateSpecializationReceipt {
    pub schema_version: u32,
    pub kind: String,
    pub specialization_kind: SpecializationKind,
    pub specialization_id: String,
    pub primary_template_usr: String,
    pub qualified_name: String,
    pub arguments: Vec<TemplateArgument>,
    pub owner: SourceLoc,
    pub source_sha256: String,
    pub size_bytes: Option<i64>,
    pub align_bytes: Option<i64>,
    pub receipt_fingerprint: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTemplateSpecializationReceipt {
    schema_version: u32,
    kind: String,
    specialization_kind: SpecializationKind,
    specialization_id: String,
    primary_template_usr: String,
    qualified_name: String,
    arguments: Vec<TemplateArgument>,
    owner: SourceLoc,
    source_sha256: String,
    size_bytes: Option<i64>,
    align_bytes: Option<i64>,
    receipt_fingerprint: String,
}

impl<'de> Deserialize<'de> for TemplateSpecializationReceipt {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = RawTemplateSpecializationReceipt::deserialize(deserializer)?;
        let receipt = Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            specialization_kind: raw.specialization_kind,
            specialization_id: raw.specialization_id,
            primary_template_usr: raw.primary_template_usr,
            qualified_name: raw.qualified_name,
            arguments: raw.arguments,
            owner: raw.owner,
            source_sha256: raw.source_sha256,
            size_bytes: raw.size_bytes,
            align_bytes: raw.align_bytes,
            receipt_fingerprint: raw.receipt_fingerprint,
        };
        validate_template_receipt(&receipt).map_err(de::Error::custom)?;
        Ok(receipt)
    }
}

#[derive(Serialize)]
struct TemplateReceiptPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    specialization_kind: SpecializationKind,
    specialization_id: &'a str,
    primary_template_usr: &'a str,
    qualified_name: &'a str,
    arguments: &'a [TemplateArgument],
    owner: &'a SourceLoc,
    source_sha256: &'a str,
    size_bytes: Option<i64>,
    align_bytes: Option<i64>,
}

fn convert_template_args(raw: &[TemplateArgInfo]) -> Result<Vec<TemplateArgument>, CppFrontendError> {
    let mut out = Vec::with_capacity(raw.len());
    for arg in raw {
        match arg.kind.as_str() {
            "type" => {
                let ct = arg
                    .cpp_type
                    .as_deref()
                    .filter(|s| !s.trim().is_empty())
                    .ok_or_else(|| {
                        CppFrontendError::Cpp191(format!(
                            "template type argument[{}] missing canonical type",
                            arg.index
                        ))
                    })?;
                out.push(TemplateArgument::Type {
                    index: arg.index,
                    canonical_type: ct.to_string(),
                });
            }
            "integral" => {
                let val = arg.integral_value.ok_or_else(|| {
                    CppFrontendError::Cpp191(format!(
                        "template integral argument[{}] missing integer value",
                        arg.index
                    ))
                })?;
                out.push(TemplateArgument::Integral {
                    index: arg.index,
                    value: val,
                });
            }
            "nullptr" => {
                out.push(TemplateArgument::Nullptr { index: arg.index });
            }
            other => {
                return Err(CppFrontendError::Cpp191(format!(
                    "unsupported concrete template argument kind `{other}` at index {}",
                    arg.index
                )));
            }
        }
    }
    Ok(out)
}

/// Extract sealed `TemplateSpecializationReceipt` entries from extracted records and functions.
pub fn extract_template_receipts(
    records: &[ExtractedRecord],
    functions: &[ExtractedFunction],
    source_digests: &BTreeMap<String, String>,
) -> Result<Vec<TemplateSpecializationReceipt>, CppFrontendError> {
    let mut receipts = Vec::new();

    for rec in records {
        if !rec.is_template_specialization {
            continue;
        }
        let Some(ref primary) = rec.primary_template_usr else {
            continue;
        };
        if rec.template_args.is_empty() {
            continue;
        }
        let arguments = convert_template_args(&rec.template_args)?;
        let source_sha256 = source_digests.get(&rec.owner.file).cloned().ok_or_else(|| {
            CppFrontendError::Cpp191(format!(
                "missing source SHA-256 digest for template specialization `{}` owner file `{}`",
                rec.qualified_name, rec.owner.file
            ))
        })?;
        let receipt = seal_template_receipt(
            SpecializationKind::ClassTemplateSpecialization,
            rec.id.clone(),
            primary.clone(),
            rec.qualified_name.clone(),
            arguments,
            rec.owner.clone(),
            source_sha256,
            (rec.size_bytes >= 0).then_some(rec.size_bytes),
            (rec.align_bytes >= 0).then_some(rec.align_bytes),
        )?;
        receipts.push(receipt);
    }

    for func in functions {
        let Some(ref primary) = func.primary_template_usr else {
            continue;
        };
        if func.template_args.is_empty() {
            continue;
        }
        let arguments = convert_template_args(&func.template_args)?;
        let source_sha256 = source_digests
            .get(&func.owner.file)
            .cloned()
            .unwrap_or_else(|| func.source_fingerprint.clone());
        let spec_kind = if func.template_context.is_empty() {
            SpecializationKind::FunctionTemplateSpecialization
        } else {
            SpecializationKind::ClassTemplateMemberSpecialization
        };
        let receipt = seal_template_receipt(
            spec_kind,
            func.id.clone(),
            primary.clone(),
            func.qualified_name.clone(),
            arguments,
            func.owner.clone(),
            source_sha256,
            None,
            None,
        )?;
        receipts.push(receipt);
    }

    receipts.sort_by(|a, b| a.specialization_id.cmp(&b.specialization_id));
    Ok(receipts)
}

#[allow(clippy::too_many_arguments)]
pub fn seal_template_receipt(
    specialization_kind: SpecializationKind,
    specialization_id: String,
    primary_template_usr: String,
    qualified_name: String,
    arguments: Vec<TemplateArgument>,
    owner: SourceLoc,
    source_sha256: String,
    size_bytes: Option<i64>,
    align_bytes: Option<i64>,
) -> Result<TemplateSpecializationReceipt, CppFrontendError> {
    let kind = "template-specialization-receipt".to_string();
    let receipt_fingerprint = canonical_json_sha256(&TemplateReceiptPayload {
        schema_version: 1,
        kind: &kind,
        specialization_kind,
        specialization_id: &specialization_id,
        primary_template_usr: &primary_template_usr,
        qualified_name: &qualified_name,
        arguments: &arguments,
        owner: &owner,
        source_sha256: &source_sha256,
        size_bytes,
        align_bytes,
    })?;
    let receipt = TemplateSpecializationReceipt {
        schema_version: 1,
        kind,
        specialization_kind,
        specialization_id,
        primary_template_usr,
        qualified_name,
        arguments,
        owner,
        source_sha256,
        size_bytes,
        align_bytes,
        receipt_fingerprint,
    };
    validate_template_receipt(&receipt)?;
    Ok(receipt)
}

/// Fail-closed validator for a `TemplateSpecializationReceipt`.
pub fn validate_template_receipt(
    receipt: &TemplateSpecializationReceipt,
) -> Result<(), CppFrontendError> {
    if receipt.schema_version != 1 || receipt.kind != "template-specialization-receipt" {
        return Err(CppFrontendError::Cpp191(
            "invalid template specialization receipt schema_version or kind".to_string(),
        ));
    }
    if receipt.specialization_id.trim().is_empty()
        || receipt.primary_template_usr.trim().is_empty()
        || receipt.qualified_name.trim().is_empty()
    {
        return Err(CppFrontendError::Cpp191(
            "template specialization receipt requires non-empty id, primary_template_usr, and qualified_name"
                .to_string(),
        ));
    }
    if receipt.arguments.is_empty() {
        return Err(CppFrontendError::Cpp191(
            "template specialization receipt requires at least one concrete template argument"
                .to_string(),
        ));
    }
    if !is_valid_sha256_hex(&receipt.source_sha256)
        || !is_valid_sha256_hex(&receipt.receipt_fingerprint)
    {
        return Err(CppFrontendError::Cpp191(
            "template specialization receipt contains invalid SHA-256 digest".to_string(),
        ));
    }
    let expected = canonical_json_sha256(&TemplateReceiptPayload {
        schema_version: receipt.schema_version,
        kind: &receipt.kind,
        specialization_kind: receipt.specialization_kind,
        specialization_id: &receipt.specialization_id,
        primary_template_usr: &receipt.primary_template_usr,
        qualified_name: &receipt.qualified_name,
        arguments: &receipt.arguments,
        owner: &receipt.owner,
        source_sha256: &receipt.source_sha256,
        size_bytes: receipt.size_bytes,
        align_bytes: receipt.align_bytes,
    })?;
    if receipt.receipt_fingerprint != expected {
        return Err(CppFrontendError::Cpp191(format!(
            "template specialization receipt fingerprint mismatch: expected {expected}, found {}",
            receipt.receipt_fingerprint
        )));
    }
    Ok(())
}

// ============================================================================
// 2. Subobjects: Base/Member Layout Offsets, Optional & Union Payload Guards
// ============================================================================

/// Subobject field layout entry extracted from Clang AST.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubobjectFieldLayout {
    pub name: String,
    pub canonical_type: String,
    pub offset_bits: i64,
    pub size_bytes: i64,
    pub align_bytes: i64,
    pub has_default_initializer: bool,
    pub placement_guards: Vec<String>,
}

/// Union active-tag invariant map.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnionPayloadSpec {
    pub tag_map: BTreeMap<String, u32>,
    pub inactive_tag: u32,
}

/// Optional subobject engagement guard specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OptionalSubobjectSpec {
    pub field_name: String,
    pub storage_kind: String,
    pub access_guards: Vec<String>,
}

/// Record subobject layout & lifetime model (`#191`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubobjectLayoutModel {
    pub record_id: String,
    pub qualified_name: String,
    pub is_union: bool,
    pub size_bytes: i64,
    pub align_bytes: i64,
    pub base_usrs: Vec<String>,
    pub fields: Vec<SubobjectFieldLayout>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub union_payload: Option<UnionPayloadSpec>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub optional_subobjects: Vec<OptionalSubobjectSpec>,
}

/// Extract a validated `SubobjectLayoutModel` from an `ExtractedRecord`.
pub fn extract_subobject_model(
    rec: &ExtractedRecord,
) -> Result<SubobjectLayoutModel, CppFrontendError> {
    let is_union = rec.kind == "UnionDecl";
    let mut fields = Vec::with_capacity(rec.fields.len());
    let mut optional_subobjects = Vec::new();
    let mut union_tag_map = BTreeMap::new();

    if is_union {
        union_tag_map.insert("__inactive__".to_string(), 0);
    }

    for (idx, f) in rec.fields.iter().enumerate() {
        let is_opt = f.canonical_type.contains("optional<") || f.cpp_type.contains("optional<");
        if is_opt {
            let storage_kind = if f.cpp_type.contains("optimized_optional") {
                "optimized_optional"
            } else {
                "std::optional"
            }
            .to_string();
            optional_subobjects.push(OptionalSubobjectSpec {
                field_name: f.name.clone(),
                storage_kind,
                access_guards: vec![
                    "optional-engaged".to_string(),
                    "payload-alive".to_string(),
                    "payload-initialized".to_string(),
                ],
            });
        }
        if is_union {
            let member_name = if f.name.is_empty() {
                format!("__variant_{idx}")
            } else {
                f.name.clone()
            };
            union_tag_map.insert(member_name, (idx as u32) + 1);
        }
        fields.push(SubobjectFieldLayout {
            name: f.name.clone(),
            canonical_type: f.canonical_type.clone(),
            offset_bits: f.offset_bits,
            size_bytes: f.size_bytes,
            align_bytes: f.align_bytes,
            has_default_initializer: f.has_default_initializer,
            placement_guards: vec![
                "storage-valid".to_string(),
                "object-not-alive".to_string(),
            ],
        });
    }

    let model = SubobjectLayoutModel {
        record_id: rec.id.clone(),
        qualified_name: rec.qualified_name.clone(),
        is_union,
        size_bytes: rec.size_bytes,
        align_bytes: rec.align_bytes,
        base_usrs: rec.bases.iter().map(|b| b.usr.clone()).collect(),
        fields,
        union_payload: is_union.then_some(UnionPayloadSpec {
            tag_map: union_tag_map,
            inactive_tag: 0,
        }),
        optional_subobjects,
    };
    validate_subobject_model(&model)?;
    Ok(model)
}

/// Fail-closed validator for `SubobjectLayoutModel`.
pub fn validate_subobject_model(model: &SubobjectLayoutModel) -> Result<(), CppFrontendError> {
    if model.record_id.trim().is_empty() || model.qualified_name.trim().is_empty() {
        return Err(CppFrontendError::Cpp191(
            "subobject model requires non-empty record_id and qualified_name".to_string(),
        ));
    }
    if model.is_union {
        let Some(ref up) = model.union_payload else {
            return Err(CppFrontendError::Cpp191(format!(
                "union `{}` requires explicit union_payload tag_map",
                model.qualified_name
            )));
        };
        if up.tag_map.is_empty() {
            return Err(CppFrontendError::Cpp191(format!(
                "union `{}` tag_map must be non-empty",
                model.qualified_name
            )));
        }
        let mut seen = BTreeSet::new();
        for (name, &tag) in &up.tag_map {
            if name.trim().is_empty() || !seen.insert(tag) {
                return Err(CppFrontendError::Cpp191(format!(
                    "union `{}` has duplicate or empty tag entry `{name}` -> {tag}",
                    model.qualified_name
                )));
            }
        }
        if !seen.contains(&up.inactive_tag) {
            return Err(CppFrontendError::Cpp191(format!(
                "union `{}` inactive_tag {} must appear in tag_map",
                model.qualified_name, up.inactive_tag
            )));
        }
    } else {
        // Non-union concrete fields with known positive sizes must not overlap.
        let mut spans: Vec<(i64, i64, &str)> = model
            .fields
            .iter()
            .filter(|f| f.offset_bits >= 0 && f.size_bytes > 0)
            .map(|f| (f.offset_bits, f.offset_bits + f.size_bytes * 8, f.name.as_str()))
            .collect();
        spans.sort_by_key(|(start, _, _)| *start);
        for pair in spans.windows(2) {
            if pair[0].1 > pair[1].0 {
                return Err(CppFrontendError::Cpp191(format!(
                    "non-union record `{}` has overlapping fields `{}` and `{}`",
                    model.qualified_name, pair[0].2, pair[1].2
                )));
            }
        }
    }
    for opt in &model.optional_subobjects {
        if opt.storage_kind != "std::optional" && opt.storage_kind != "optimized_optional" {
            return Err(CppFrontendError::Cpp191(format!(
                "unsupported optional storage_kind `{}` on field `{}`",
                opt.storage_kind, opt.field_name
            )));
        }
        let expected = ["optional-engaged", "payload-alive", "payload-initialized"];
        if opt.access_guards.iter().map(String::as_str).collect::<Vec<_>>() != expected {
            return Err(CppFrontendError::Cpp191(format!(
                "optional field `{}` missing required engagement/lifetime guards",
                opt.field_name
            )));
        }
    }
    Ok(())
}

// ============================================================================
// 3. Intrusive: Hook & Queue Membership Invariants
// ============================================================================

/// Intrusive hook destruction policy (`safe-link` vs `auto-unlink`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum IntrusiveLinkMode {
    SafeLink,
    AutoUnlink,
}

/// Intrusive list/hook ownership model (`#191`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntrusiveOwnershipModel {
    pub record_id: String,
    pub qualified_name: String,
    pub link_mode: IntrusiveLinkMode,
    pub hook_fields: Vec<String>,
    pub link_guards: Vec<String>,
    pub unlink_guards: Vec<String>,
    pub hook_destroy_guards: Vec<String>,
    pub list_destroy_guards: Vec<String>,
}

/// Detect and extract an `IntrusiveOwnershipModel` for records carrying intrusive
/// list hooks/bases (e.g., `list_base_hook`, `intrusive_hook`, `list_member_hook`).
pub fn extract_intrusive_model(
    rec: &ExtractedRecord,
) -> Result<Option<IntrusiveOwnershipModel>, CppFrontendError> {
    let mut hook_fields = Vec::new();
    let mut auto_unlink = false;

    for base in &rec.bases {
        let lower = base.canonical_type.to_lowercase();
        if lower.contains("hook") || lower.contains("intrusive") {
            hook_fields.push(format!("base::{}", base.cpp_type));
            if lower.contains("auto_unlink") || lower.contains("auto-unlink") {
                auto_unlink = true;
            }
        }
    }
    for f in &rec.fields {
        let lower_ty = f.canonical_type.to_lowercase();
        let lower_name = f.name.to_lowercase();
        if lower_ty.contains("hook")
            || lower_ty.contains("intrusive")
            || lower_name.contains("hook")
        {
            hook_fields.push(f.name.clone());
            if lower_ty.contains("auto_unlink") || lower_ty.contains("auto-unlink") {
                auto_unlink = true;
            }
        }
    }

    if hook_fields.is_empty() {
        return Ok(None);
    }

    let link_mode = if auto_unlink {
        IntrusiveLinkMode::AutoUnlink
    } else {
        IntrusiveLinkMode::SafeLink
    };

    let hook_destroy_guards = match link_mode {
        IntrusiveLinkMode::SafeLink => {
            vec!["hook-alive".to_string(), "hook-unlinked".to_string()]
        }
        IntrusiveLinkMode::AutoUnlink => vec![
            "hook-alive".to_string(),
            "owner-list-alive-if-linked".to_string(),
        ],
    };

    let model = IntrusiveOwnershipModel {
        record_id: rec.id.clone(),
        qualified_name: rec.qualified_name.clone(),
        link_mode,
        hook_fields,
        link_guards: vec![
            "list-alive".to_string(),
            "hook-alive".to_string(),
            "hook-unlinked".to_string(),
        ],
        unlink_guards: vec![
            "list-alive".to_string(),
            "hook-alive".to_string(),
            "hook-linked-to-list".to_string(),
        ],
        hook_destroy_guards,
        list_destroy_guards: vec!["list-alive".to_string(), "list-empty".to_string()],
    };
    validate_intrusive_model(&model)?;
    Ok(Some(model))
}

/// Fail-closed validator for `IntrusiveOwnershipModel`.
pub fn validate_intrusive_model(model: &IntrusiveOwnershipModel) -> Result<(), CppFrontendError> {
    if model.hook_fields.is_empty() {
        return Err(CppFrontendError::Cpp191(format!(
            "intrusive model `{}` must identify at least one hook field or base",
            model.qualified_name
        )));
    }
    if model.link_guards != ["list-alive", "hook-alive", "hook-unlinked"] {
        return Err(CppFrontendError::Cpp191(
            "intrusive model missing single-list membership link guards".to_string(),
        ));
    }
    if model.unlink_guards != ["list-alive", "hook-alive", "hook-linked-to-list"] {
        return Err(CppFrontendError::Cpp191(
            "intrusive model missing matching-owner unlink guards".to_string(),
        ));
    }
    let expected_destroy = match model.link_mode {
        IntrusiveLinkMode::SafeLink => ["hook-alive", "hook-unlinked"],
        IntrusiveLinkMode::AutoUnlink => ["hook-alive", "owner-list-alive-if-linked"],
    };
    if model.hook_destroy_guards != expected_destroy {
        return Err(CppFrontendError::Cpp191(format!(
            "intrusive model `{}` hook_destroy_guards disagree with link_mode {:?}",
            model.qualified_name, model.link_mode
        )));
    }
    if model.list_destroy_guards != ["list-alive", "list-empty"] {
        return Err(CppFrontendError::Cpp191(
            "intrusive model missing empty-queue list_destroy_guards".to_string(),
        ));
    }
    Ok(())
}

// ============================================================================
// 4. Dispatch: Virtual Dispatch Resolution Tables & Behavioral Contracts
// ============================================================================

/// Kind of indirect behavioral dispatch contract (`#191` / `#217`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DispatchContractKind {
    VirtualInterfaceContract,
    TypeErasedCallbackContract,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ReentrancyMode {
    NonReentrant,
    BoundedReentrant,
    Arbitrary,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FrameAliasingMode {
    DisjointFromCallerFrame,
    MayAliasCallerFrame,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TerminationMode {
    CheckedImplementation,
    CallerAssumedTerminating,
    Unbounded,
}

/// Explicit unresolved assumption for open override sets or arbitrary callbacks.
///
/// Deserialization strictly rejects `used_as_axiom: true`, `discharged_by_safety: true`,
/// empty descriptions, and unknown fields fail-closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UnresolvedDispatchAssumption {
    pub description: String,
    /// Must strictly be `false` — unresolved assumptions NEVER become silent axioms!
    pub used_as_axiom: bool,
    /// Must strictly be `false` — safety proofs NEVER discharge progress/termination!
    pub discharged_by_safety: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawUnresolvedDispatchAssumption {
    description: String,
    used_as_axiom: bool,
    discharged_by_safety: bool,
}

impl<'de> Deserialize<'de> for UnresolvedDispatchAssumption {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = RawUnresolvedDispatchAssumption::deserialize(deserializer)?;
        if raw.used_as_axiom {
            return Err(de::Error::custom(
                "unresolved dispatch assumption forbids used_as_axiom=true",
            ));
        }
        if raw.discharged_by_safety {
            return Err(de::Error::custom(
                "unresolved dispatch assumption forbids discharged_by_safety=true",
            ));
        }
        if raw.description.trim().is_empty() {
            return Err(de::Error::custom(
                "unresolved dispatch assumption requires non-empty description",
            ));
        }
        Ok(Self {
            description: raw.description,
            used_as_axiom: raw.used_as_axiom,
            discharged_by_safety: raw.discharged_by_safety,
        })
    }
}

/// Explicit sealed behavioral contract for virtual or callback dispatch.
///
/// Deserialization validates all contract invariants and cryptographic fingerprint fail-closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DispatchContract {
    pub schema_version: u32,
    pub kind: DispatchContractKind,
    pub target_id: String,
    pub target_usr: String,
    pub owner: SourceLoc,
    pub preconditions: Vec<String>,
    pub postconditions: Vec<String>,
    pub modifies: Vec<String>,
    pub noexcept: bool,
    pub reentrancy: ReentrancyMode,
    pub frame_aliasing: FrameAliasingMode,
    pub termination: TerminationMode,
    pub override_set_closed: bool,
    pub verified_overrides: Vec<String>,
    pub unresolved_assumptions: Vec<UnresolvedDispatchAssumption>,
    pub fingerprint: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawDispatchContract {
    schema_version: u32,
    kind: DispatchContractKind,
    target_id: String,
    target_usr: String,
    owner: SourceLoc,
    preconditions: Vec<String>,
    postconditions: Vec<String>,
    modifies: Vec<String>,
    noexcept: bool,
    reentrancy: ReentrancyMode,
    frame_aliasing: FrameAliasingMode,
    termination: TerminationMode,
    override_set_closed: bool,
    verified_overrides: Vec<String>,
    unresolved_assumptions: Vec<UnresolvedDispatchAssumption>,
    fingerprint: String,
}

impl<'de> Deserialize<'de> for DispatchContract {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = RawDispatchContract::deserialize(deserializer)?;
        let contract = Self {
            schema_version: raw.schema_version,
            kind: raw.kind,
            target_id: raw.target_id,
            target_usr: raw.target_usr,
            owner: raw.owner,
            preconditions: raw.preconditions,
            postconditions: raw.postconditions,
            modifies: raw.modifies,
            noexcept: raw.noexcept,
            reentrancy: raw.reentrancy,
            frame_aliasing: raw.frame_aliasing,
            termination: raw.termination,
            override_set_closed: raw.override_set_closed,
            verified_overrides: raw.verified_overrides,
            unresolved_assumptions: raw.unresolved_assumptions,
            fingerprint: raw.fingerprint,
        };
        validate_dispatch_contract(&contract).map_err(de::Error::custom)?;
        Ok(contract)
    }
}

#[derive(Serialize)]
struct DispatchContractPayload<'a> {
    schema_version: u32,
    kind: DispatchContractKind,
    target_id: &'a str,
    target_usr: &'a str,
    owner: &'a SourceLoc,
    preconditions: &'a [String],
    postconditions: &'a [String],
    modifies: &'a [String],
    noexcept: bool,
    reentrancy: ReentrancyMode,
    frame_aliasing: FrameAliasingMode,
    termination: TerminationMode,
    override_set_closed: bool,
    verified_overrides: &'a [String],
    unresolved_assumptions: &'a [UnresolvedDispatchAssumption],
}

/// Entry in a class's virtual dispatch resolution table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VirtualSlotEntry {
    pub method_id: String,
    pub method_usr: String,
    pub qualified_name: String,
    pub canonical_signature: String,
    pub is_pure_virtual: bool,
    pub noexcept: bool,
    pub override_ids: Vec<String>,
    pub contract: DispatchContract,
}

/// Virtual dispatch resolution table extracted from records + virtual methods.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VirtualDispatchTable {
    pub slots: Vec<VirtualSlotEntry>,
}

/// Build and seal an explicit virtual interface dispatch contract.
#[allow(clippy::too_many_arguments)]
pub fn build_virtual_dispatch_contract(
    target_id: String,
    target_usr: String,
    owner: SourceLoc,
    noexcept: bool,
    override_set_closed: bool,
    verified_overrides: Vec<String>,
) -> Result<DispatchContract, CppFrontendError> {
    let mut unresolved_assumptions = Vec::new();
    if !override_set_closed {
        unresolved_assumptions.push(UnresolvedDispatchAssumption {
            description: format!(
                "open virtual override set for `{target_id}`: unknown derived overrides must satisfy interface contract"
            ),
            used_as_axiom: false,
            discharged_by_safety: false,
        });
    }
    let kind = DispatchContractKind::VirtualInterfaceContract;
    let preconditions = Vec::new();
    let postconditions = Vec::new();
    let modifies = Vec::new();
    let reentrancy = ReentrancyMode::NonReentrant;
    let frame_aliasing = FrameAliasingMode::DisjointFromCallerFrame;
    let termination = TerminationMode::CallerAssumedTerminating;

    let fingerprint = canonical_json_sha256(&DispatchContractPayload {
        schema_version: 1,
        kind,
        target_id: &target_id,
        target_usr: &target_usr,
        owner: &owner,
        preconditions: &preconditions,
        postconditions: &postconditions,
        modifies: &modifies,
        noexcept,
        reentrancy,
        frame_aliasing,
        termination,
        override_set_closed,
        verified_overrides: &verified_overrides,
        unresolved_assumptions: &unresolved_assumptions,
    })?;

    let contract = DispatchContract {
        schema_version: 1,
        kind,
        target_id,
        target_usr,
        owner,
        preconditions,
        postconditions,
        modifies,
        noexcept,
        reentrancy,
        frame_aliasing,
        termination,
        override_set_closed,
        verified_overrides,
        unresolved_assumptions,
        fingerprint,
    };
    validate_dispatch_contract(&contract)?;
    Ok(contract)
}

/// Fail-closed validator for `DispatchContract`.
pub fn validate_dispatch_contract(contract: &DispatchContract) -> Result<(), CppFrontendError> {
    if contract.schema_version != 1 {
        return Err(CppFrontendError::Cpp191(format!(
            "unsupported dispatch contract schema_version {}",
            contract.schema_version
        )));
    }
    if contract.target_id.trim().is_empty() || contract.target_usr.trim().is_empty() {
        return Err(CppFrontendError::Cpp191(
            "dispatch contract requires non-empty target_id and target_usr".to_string(),
        ));
    }
    if !contract.override_set_closed && contract.unresolved_assumptions.is_empty() {
        return Err(CppFrontendError::Cpp191(format!(
            "open-override dispatch contract `{}` must record an explicit unresolved assumption",
            contract.target_id
        )));
    }
    for assumption in &contract.unresolved_assumptions {
        if assumption.used_as_axiom {
            return Err(CppFrontendError::Cpp191(format!(
                "dispatch contract `{}` forbids used_as_axiom=true",
                contract.target_id
            )));
        }
        if assumption.discharged_by_safety {
            return Err(CppFrontendError::Cpp191(format!(
                "dispatch contract `{}` forbids discharged_by_safety=true",
                contract.target_id
            )));
        }
        if assumption.description.trim().is_empty() {
            return Err(CppFrontendError::Cpp191(
                "unresolved dispatch assumption requires non-empty description".to_string(),
            ));
        }
    }
    let expected = canonical_json_sha256(&DispatchContractPayload {
        schema_version: contract.schema_version,
        kind: contract.kind,
        target_id: &contract.target_id,
        target_usr: &contract.target_usr,
        owner: &contract.owner,
        preconditions: &contract.preconditions,
        postconditions: &contract.postconditions,
        modifies: &contract.modifies,
        noexcept: contract.noexcept,
        reentrancy: contract.reentrancy,
        frame_aliasing: contract.frame_aliasing,
        termination: contract.termination,
        override_set_closed: contract.override_set_closed,
        verified_overrides: &contract.verified_overrides,
        unresolved_assumptions: &contract.unresolved_assumptions,
    })?;
    if contract.fingerprint != expected {
        return Err(CppFrontendError::Cpp191(format!(
            "dispatch contract fingerprint mismatch: expected {expected}, found {}",
            contract.fingerprint
        )));
    }
    Ok(())
}

fn strip_elaborated_prefix(ty: &str) -> &str {
    let t = ty.trim();
    t.strip_prefix("struct ")
        .or_else(|| t.strip_prefix("class "))
        .or_else(|| t.strip_prefix("union "))
        .unwrap_or(t)
}

/// Extract a `VirtualDispatchTable` from extracted C++ records and functions.
pub fn extract_dispatch_table(
    records: &[ExtractedRecord],
    functions: &[ExtractedFunction],
) -> Result<VirtualDispatchTable, CppFrontendError> {
    // Map record qualified name -> USR for exact base-class USR matching.
    let usr_by_qname: BTreeMap<&str, &str> = records
        .iter()
        .map(|r| (r.qualified_name.as_str(), r.usr.as_str()))
        .collect();

    let virtual_methods: Vec<&ExtractedFunction> = functions
        .iter()
        .filter(|f| f.qualifiers.is_virtual || f.qualifiers.is_pure_virtual)
        .collect();

    let mut slots = Vec::with_capacity(virtual_methods.len());
    for vm in &virtual_methods {
        let method_leaf = vm
            .qualified_name
            .rsplit("::")
            .next()
            .unwrap_or(&vm.qualified_name);
        let owner_class = vm
            .qualified_name
            .rsplit_once("::")
            .map(|(cls, _)| cls)
            .unwrap_or("");
        let owner_usr = usr_by_qname.get(owner_class).copied();

        // Find observed overrides in derived classes sharing the same method name & signature.
        let mut override_ids = Vec::new();
        for candidate in &virtual_methods {
            if candidate.id == vm.id {
                continue;
            }
            let cand_leaf = candidate
                .qualified_name
                .rsplit("::")
                .next()
                .unwrap_or(&candidate.qualified_name);
            let cand_class = candidate
                .qualified_name
                .rsplit_once("::")
                .map(|(cls, _)| cls)
                .unwrap_or("");
            if cand_leaf == method_leaf
                && cand_class != owner_class
                && candidate.canonical_signature == vm.canonical_signature
            {
                let is_derived = records.iter().any(|r| {
                    r.qualified_name == cand_class
                        && r.bases.iter().any(|b| {
                            let norm_canon = strip_elaborated_prefix(&b.canonical_type);
                            let norm_cpp = strip_elaborated_prefix(&b.cpp_type);
                            owner_usr.is_some_and(|u| !u.is_empty() && u == b.usr)
                                || norm_canon == owner_class
                                || norm_cpp == owner_class
                                || norm_canon.ends_with(&format!("::{owner_class}"))
                        })
                });
                if is_derived {
                    override_ids.push(candidate.id.clone());
                }
            }
        }
        override_ids.sort();

        let contract = build_virtual_dispatch_contract(
            vm.id.clone(),
            vm.usr.clone(),
            vm.owner.clone(),
            vm.qualifiers.is_unconditional_noexcept(),
            false, // Open C++ hierarchy unless closed-world proven.
            override_ids.clone(),
        )?;

        slots.push(VirtualSlotEntry {
            method_id: vm.id.clone(),
            method_usr: vm.usr.clone(),
            qualified_name: vm.qualified_name.clone(),
            canonical_signature: vm.canonical_signature.clone(),
            is_pure_virtual: vm.qualifiers.is_pure_virtual,
            noexcept: vm.qualifiers.is_unconditional_noexcept(),
            override_ids,
            contract,
        });
    }

    slots.sort_by(|a, b| a.method_id.cmp(&b.method_id));
    Ok(VirtualDispatchTable { slots })
}

// ============================================================================
// 5. Unwinding: Cleanup / RAII Landingpad Paths & Noexcept Boundaries
// ============================================================================

/// Matches Clang `CXCursor_ExceptionSpecificationKind` (0..=9).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ExceptionSpecKind {
    None,
    DynamicNone,
    Dynamic,
    MsAny,
    BasicNoexcept,
    ComputedNoexcept,
    Unevaluated,
    Uninstantiated,
    Unparsed,
    NoThrow,
}

impl ExceptionSpecKind {
    pub fn from_clang_est(est: i32) -> Self {
        match est {
            1 => Self::DynamicNone,
            2 => Self::Dynamic,
            3 => Self::MsAny,
            4 => Self::BasicNoexcept,
            5 => Self::ComputedNoexcept,
            6 => Self::Unevaluated,
            7 => Self::Uninstantiated,
            8 => Self::Unparsed,
            9 => Self::NoThrow,
            _ => Self::None,
        }
    }

    pub fn is_unconditional_noexcept(est: i32) -> bool {
        UNCONDITIONAL_NOEXCEPT_EST.contains(&est)
    }

    pub fn is_computed_or_unevaluated(est: i32) -> bool {
        COMPUTED_OR_UNEVALUATED_NOEXCEPT_EST.contains(&est)
    }
}

/// Control-flow / unwinding edge kinds (`#191`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnwindingEdgeKind {
    Normal,
    Unwind,
    CleanupUnwind,
    PartialConstructRollback,
    DoubleExceptionTerminate,
    NoexceptTerminate,
    CatchHandle,
}

/// Directed unwinding edge between source/landingpad points.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnwindingEdge {
    pub kind: UnwindingEdgeKind,
    pub from: String,
    pub to: String,
    pub reason: String,
}

/// Single RAII cleanup action on a landingpad (ordered reverse-construction).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LandingPadCleanup {
    pub order: u32,
    pub resource_name: String,
    pub destructor_id: Option<String>,
    pub cleanup_may_throw: bool,
}

/// Exception-unwinding and RAII landingpad model for a C++ function (`#191`).
///
/// Deserialization validates EST consistency and unwinding edges fail-closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UnwindingModel {
    pub function_id: String,
    pub exception_spec_raw: i32,
    pub exception_spec_kind: ExceptionSpecKind,
    pub is_unconditional_noexcept: bool,
    pub body_may_throw: bool,
    pub landingpad_cleanups: Vec<LandingPadCleanup>,
    pub edges: Vec<UnwindingEdge>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawUnwindingModel {
    function_id: String,
    exception_spec_raw: i32,
    exception_spec_kind: ExceptionSpecKind,
    is_unconditional_noexcept: bool,
    body_may_throw: bool,
    landingpad_cleanups: Vec<LandingPadCleanup>,
    edges: Vec<UnwindingEdge>,
}

impl<'de> Deserialize<'de> for UnwindingModel {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = RawUnwindingModel::deserialize(deserializer)?;
        let model = Self {
            function_id: raw.function_id,
            exception_spec_raw: raw.exception_spec_raw,
            exception_spec_kind: raw.exception_spec_kind,
            is_unconditional_noexcept: raw.is_unconditional_noexcept,
            body_may_throw: raw.body_may_throw,
            landingpad_cleanups: raw.landingpad_cleanups,
            edges: raw.edges,
        };
        validate_unwinding_model(&model).map_err(de::Error::custom)?;
        Ok(model)
    }
}

/// Construct and validate an `UnwindingModel` for a C++ function.
pub fn extract_unwinding_model(
    func: &ExtractedFunction,
    body_may_throw: bool,
    cleanups: Vec<LandingPadCleanup>,
) -> Result<UnwindingModel, CppFrontendError> {
    let est = func.qualifiers.exception_specification;
    let spec_kind = ExceptionSpecKind::from_clang_est(est);
    let is_unconditional_noexcept = ExceptionSpecKind::is_unconditional_noexcept(est);

    let mut edges = vec![UnwindingEdge {
        kind: UnwindingEdgeKind::Normal,
        from: "entry".to_string(),
        to: "return".to_string(),
        reason: "normal-return".to_string(),
    }];

    if body_may_throw {
        if !cleanups.is_empty() {
            edges.push(UnwindingEdge {
                kind: UnwindingEdgeKind::CleanupUnwind,
                from: "throw-site".to_string(),
                to: "landingpad".to_string(),
                reason: "raii-reverse-order-cleanup".to_string(),
            });
            for c in &cleanups {
                if c.cleanup_may_throw {
                    edges.push(UnwindingEdge {
                        kind: UnwindingEdgeKind::DoubleExceptionTerminate,
                        from: format!("landingpad::{}", c.resource_name),
                        to: "std::terminate".to_string(),
                        reason: "throwing-destructor-during-unwind".to_string(),
                    });
                }
            }
        }
        if is_unconditional_noexcept {
            edges.push(UnwindingEdge {
                kind: UnwindingEdgeKind::NoexceptTerminate,
                from: if cleanups.is_empty() {
                    "throw-site".to_string()
                } else {
                    "landingpad".to_string()
                },
                to: "std::terminate".to_string(),
                reason: "exception-crossed-noexcept-boundary".to_string(),
            });
        } else {
            edges.push(UnwindingEdge {
                kind: UnwindingEdgeKind::Unwind,
                from: if cleanups.is_empty() {
                    "throw-site".to_string()
                } else {
                    "landingpad".to_string()
                },
                to: "caller-unwind".to_string(),
                reason: "propagate-exception".to_string(),
            });
        }
    }

    let model = UnwindingModel {
        function_id: func.id.clone(),
        exception_spec_raw: est,
        exception_spec_kind: spec_kind,
        is_unconditional_noexcept,
        body_may_throw,
        landingpad_cleanups: cleanups,
        edges,
    };
    validate_unwinding_model(&model)?;
    Ok(model)
}

/// Fail-closed validator for `UnwindingModel`.
///
/// Rejects:
/// - A throwing body crossing an unconditional `noexcept` boundary without an
///   explicit `NoexceptTerminate` edge.
/// - A throwing RAII cleanup during active unwinding without an explicit
///   `DoubleExceptionTerminate` edge.
/// - Non-monotonic cleanup ordering.
pub fn validate_unwinding_model(model: &UnwindingModel) -> Result<(), CppFrontendError> {
    if model.function_id.trim().is_empty() {
        return Err(CppFrontendError::Cpp191(
            "unwinding model requires non-empty function_id".to_string(),
        ));
    }
    let expected_kind = ExceptionSpecKind::from_clang_est(model.exception_spec_raw);
    if model.exception_spec_kind != expected_kind {
        return Err(CppFrontendError::Cpp191(format!(
            "unwinding model `{}` exception_spec_kind {:?} disagrees with exception_spec_raw {} (expected {:?})",
            model.function_id, model.exception_spec_kind, model.exception_spec_raw, expected_kind
        )));
    }
    let expected_unconditional =
        ExceptionSpecKind::is_unconditional_noexcept(model.exception_spec_raw);
    if model.is_unconditional_noexcept != expected_unconditional {
        return Err(CppFrontendError::Cpp191(format!(
            "unwinding model `{}` is_unconditional_noexcept={} disagrees with exception_spec_raw {} (expected {})",
            model.function_id,
            model.is_unconditional_noexcept,
            model.exception_spec_raw,
            expected_unconditional
        )));
    }
    for pair in model.landingpad_cleanups.windows(2) {
        if pair[1].order <= pair[0].order {
            return Err(CppFrontendError::Cpp191(format!(
                "unwinding model `{}` has non-increasing landingpad cleanup order",
                model.function_id
            )));
        }
    }
    if model.body_may_throw && model.is_unconditional_noexcept {
        let has_noexcept_term = model
            .edges
            .iter()
            .any(|e| e.kind == UnwindingEdgeKind::NoexceptTerminate);
        if !has_noexcept_term {
            return Err(CppFrontendError::Cpp191(format!(
                "noexcept function `{}` with throwing path lacks required NoexceptTerminate edge",
                model.function_id
            )));
        }
        let has_caller_unwind = model
            .edges
            .iter()
            .any(|e| e.kind == UnwindingEdgeKind::Unwind);
        if has_caller_unwind {
            return Err(CppFrontendError::Cpp191(format!(
                "noexcept function `{}` cannot emit caller Unwind edge",
                model.function_id
            )));
        }
    }
    if model.body_may_throw
        && model.landingpad_cleanups.iter().any(|c| c.cleanup_may_throw)
        && !model
            .edges
            .iter()
            .any(|e| e.kind == UnwindingEdgeKind::DoubleExceptionTerminate)
    {
        return Err(CppFrontendError::Cpp191(format!(
            "function `{}` with throwing RAII cleanup during unwind lacks DoubleExceptionTerminate edge",
            model.function_id
        )));
    }
    Ok(())
}

// ============================================================================
// 6. Integration into SharedVerificationUnit
// ============================================================================

/// Bundled `#191` C++ IR/lifetime models attached to a `SharedVerificationUnit`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cpp191Bundle {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub template_receipts: Vec<TemplateSpecializationReceipt>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub subobjects: Vec<SubobjectLayoutModel>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub intrusive: Vec<IntrusiveOwnershipModel>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dispatch: Option<VirtualDispatchTable>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unwinding: Option<UnwindingModel>,
}

/// Map a canonical C++ type spelling into `SharedType`.
pub fn map_cpp_type_to_shared(canonical: &str) -> SharedType {
    let t = canonical.trim();
    match t {
        "void" => SharedType::Void {
            source_type: Some(t.to_string()),
        },
        "bool" => SharedType::bool_type(),
        "signed char" | "int8_t" => SharedType::integer(8, true, Some(t.to_string())),
        "unsigned char" | "uint8_t" => SharedType::integer(8, false, Some(t.to_string())),
        "char" => SharedType::integer(8, true, Some(t.to_string())),
        "short" | "int16_t" => SharedType::integer(16, true, Some(t.to_string())),
        "unsigned short" | "uint16_t" => SharedType::integer(16, false, Some(t.to_string())),
        "int" | "int32_t" => SharedType::integer(32, true, Some(t.to_string())),
        "unsigned int" | "uint32_t" => SharedType::integer(32, false, Some(t.to_string())),
        "long" | "long long" | "int64_t" | "ssize_t" => {
            SharedType::integer(64, true, Some(t.to_string()))
        }
        "unsigned long" | "unsigned long long" | "uint64_t" | "size_t" => {
            SharedType::integer(64, false, Some(t.to_string()))
        }
        "__int128" => SharedType::integer(128, true, Some(t.to_string())),
        "unsigned __int128" => SharedType::integer(128, false, Some(t.to_string())),
        _ if t.ends_with('*') => SharedType::Pointer {
            pointee: None,
            is_const: t.starts_with("const "),
            source_type: Some(t.to_string()),
        },
        _ if t.ends_with('&') => SharedType::Reference {
            referent: None,
            is_mut: !t.starts_with("const "),
            source_type: Some(t.to_string()),
        },
        _ => SharedType::Opaque {
            source_type: if t.is_empty() {
                "void".to_string()
            } else {
                t.to_string()
            },
        },
    }
}

/// Map a scalar `IrType` into the shared cross-language `SharedType`.
pub fn adapt_ir_type_to_shared(ty: &IrType) -> SharedType {
    match ty {
        IrType::Bool { .. } => SharedType::bool_type(),
        IrType::Integer { bits, signed, cpp } => {
            SharedType::integer(*bits, *signed, Some(cpp.clone()))
        }
        IrType::Void => SharedType::Void {
            source_type: Some("void".to_string()),
        },
        IrType::Pointer { pointee, .. } => SharedType::Pointer {
            pointee: Some(Box::new(adapt_ir_type_to_shared(pointee))),
            is_const: false,
            source_type: None,
        },
        IrType::Null => SharedType::Opaque {
            source_type: "std::nullptr_t".to_string(),
        },
    }
}

/// Map a `contracts_sidecar::expressions::ExprType` into `SharedType`.
pub fn adapt_expr_type_to_shared(ty: &ExprType) -> SharedType {
    match ty {
        ExprType::Bool { .. } => SharedType::bool_type(),
        ExprType::Integer { bits, signed, cpp } => SharedType::integer(*bits, *signed, cpp.clone()),
        ExprType::MathematicalInteger => SharedType::MathematicalInteger,
        ExprType::Void => SharedType::Void {
            source_type: Some("void".to_string()),
        },
        ExprType::Pointer { pointee, cpp, .. } => SharedType::Pointer {
            pointee: Some(Box::new(adapt_expr_type_to_shared(pointee))),
            is_const: cpp.as_deref().is_some_and(|s| s.starts_with("const ")),
            source_type: cpp.clone(),
        },
        ExprType::Record { id, cpp } => SharedType::Record {
            id: id.clone(),
            name: cpp.clone().unwrap_or_else(|| id.clone()),
            source_type: cpp.clone(),
        },
        ExprType::Array { cpp, .. } => SharedType::Opaque {
            source_type: cpp.clone().unwrap_or_else(|| "array".to_string()),
        },
        ExprType::OwnershipResource => SharedType::Opaque {
            source_type: "ownership-resource".to_string(),
        },
        ExprType::Symbolic { cpp, .. } => SharedType::Opaque {
            source_type: cpp.clone(),
        },
    }
}

/// Adapt a scalar IR expression into a validated cross-language `SharedExpr`.
pub fn adapt_ir_expr_to_shared(
    expr: &IrExpr,
    param_names: &BTreeMap<String, String>,
) -> Result<SharedExpr, CppFrontendError> {
    let shared = match expr {
        IrExpr::Literal { ty, value, .. } => {
            let val = match (ty, value) {
                (IrType::Bool { .. }, Some(v)) => Value::Bool(*v != 0),
                (IrType::Integer { .. }, Some(v)) => {
                    let n = i64::try_from(*v).map_err(|_| {
                        CppFrontendError::Cpp191(format!("literal {v} overflows i64 in SharedExpr"))
                    })?;
                    Value::from(n)
                }
                _ => {
                    return Err(CppFrontendError::Cpp191(
                        "non-integral or null literal cannot be adapted into scalar SharedExpr"
                            .to_string(),
                    ))
                }
            };
            SharedExpr::Literal {
                value: val,
                ty: adapt_ir_type_to_shared(ty),
            }
        }
        IrExpr::Load { ty, place, .. } => match place.as_ref() {
            IrPlace::Variable { variable, .. } => {
                let Some(pname) = param_names.get(variable) else {
                    return Err(CppFrontendError::Cpp191(format!(
                        "load of non-parameter local `{variable}` requires stateful IR extension"
                    )));
                };
                SharedExpr::Parameter {
                    name: pname.clone(),
                    ty: adapt_ir_type_to_shared(ty),
                }
            }
            IrPlace::Deref { .. } => {
                return Err(CppFrontendError::Cpp191(
                    "pointer dereference load requires memory-model extension".to_string(),
                ))
            }
        },
        IrExpr::Convert { ty, value, rule, .. } => {
            let shared_rule = match rule.as_str() {
                "nonzero" => "nonzero",
                "congruent-modulo-destination-width" => "congruent-modulo-destination-width",
                other => {
                    return Err(CppFrontendError::Cpp191(format!(
                        "conversion rule `{other}` is outside the shared scalar subset"
                    )))
                }
            };
            SharedExpr::Convert {
                rule: shared_rule.to_string(),
                operand: Box::new(adapt_ir_expr_to_shared(value, param_names)?),
                ty: adapt_ir_type_to_shared(ty),
            }
        }
        IrExpr::Unary {
            ty,
            operator,
            operand,
            ..
        } => SharedExpr::Unary {
            operator: operator.clone(),
            operand: Box::new(adapt_ir_expr_to_shared(operand, param_names)?),
            ty: adapt_ir_type_to_shared(ty),
        },
        IrExpr::Binary {
            ty,
            operator,
            left,
            right,
            domain,
            requires,
            ..
        } => {
            if operator == "," {
                return Err(CppFrontendError::Cpp191(
                    "comma operator is outside shared scalar expression subset".to_string(),
                ));
            }
            let is_cmp_or_log = matches!(
                operator.as_str(),
                "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||"
            );
            let is_shift = matches!(operator.as_str(), "<<" | ">>");
            let shared_ty = adapt_ir_type_to_shared(ty);
            let (arith, overflow) = if is_cmp_or_log {
                (ArithmeticDomain::NonArithmetic, OverflowMode::NotApplicable)
            } else if is_shift {
                (ArithmeticDomain::Machine, OverflowMode::MaskedShift)
            } else {
                let ov = match domain.overflow.as_str() {
                    "undefined" => OverflowMode::Undefined,
                    "modulo-2^bits" => OverflowMode::Modulo2Bits,
                    _ => OverflowMode::NotApplicable,
                };
                let ar = if domain.arithmetic == "machine" {
                    ArithmeticDomain::Machine
                } else {
                    ArithmeticDomain::NonArithmetic
                };
                (ar, ov)
            };
            let mut outcomes = vec![OutcomeKind::Normal];
            if overflow == OverflowMode::Undefined || matches!(operator.as_str(), "/" | "%") {
                outcomes.push(OutcomeKind::Ub);
            }
            SharedExpr::Binary {
                operator: operator.clone(),
                left: Box::new(adapt_ir_expr_to_shared(left, param_names)?),
                right: Box::new(adapt_ir_expr_to_shared(right, param_names)?),
                ty: shared_ty.clone(),
                domain: ExprDomain {
                    arithmetic: arith,
                    ty: if is_cmp_or_log {
                        shared_ty
                    } else {
                        adapt_ir_type_to_shared(&domain.ty)
                    },
                    overflow,
                },
                requires: requires.clone(),
                outcomes,
            }
        }
        IrExpr::Conditional {
            ty,
            condition,
            then_expr,
            else_expr,
            ..
        } => SharedExpr::Conditional {
            condition: Box::new(adapt_ir_expr_to_shared(condition, param_names)?),
            then_expr: Box::new(adapt_ir_expr_to_shared(then_expr, param_names)?),
            else_expr: Box::new(adapt_ir_expr_to_shared(else_expr, param_names)?),
            ty: adapt_ir_type_to_shared(ty),
        },
        IrExpr::Call {
            ty,
            target,
            arguments,
            outcomes,
            ..
        } => {
            let mut args = Vec::with_capacity(arguments.len());
            for a in arguments {
                args.push(adapt_ir_expr_to_shared(a, param_names)?);
            }
            SharedExpr::Call {
                target_id: target.clone(),
                args,
                ty: adapt_ir_type_to_shared(ty),
                may_throw: outcomes.iter().any(|o| o == "exception"),
            }
        }
        other => {
            return Err(CppFrontendError::Cpp191(format!(
                "IR expression `{}` is outside the shared scalar expression subset",
                other.id()
            )));
        }
    };
    shared.validate("body")?;
    Ok(shared)
}

/// Adapt a terminal scalar `IrStmt` body (`Scope` -> `Return` / `If-else`) into
/// a validated `SharedExpr`.
pub fn adapt_ir_body_to_shared(
    stmt: &IrStmt,
    parameters: &[IrVariable],
) -> Result<SharedExpr, CppFrontendError> {
    let param_names: BTreeMap<String, String> = parameters
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let name = if p.name.trim().is_empty() {
                format!("arg{i}")
            } else {
                p.name.clone()
            };
            (p.id.clone(), name)
        })
        .collect();

    fn adapt_stmt(
        stmt: &IrStmt,
        param_names: &BTreeMap<String, String>,
    ) -> Result<SharedExpr, CppFrontendError> {
        match stmt {
            IrStmt::Scope { statements, .. } => {
                if statements.len() != 1 {
                    return Err(CppFrontendError::Cpp191(
                        "shared scalar body requires a single terminal return/branch statement"
                            .to_string(),
                    ));
                }
                adapt_stmt(&statements[0], param_names)
            }
            IrStmt::Return { value, .. } => {
                let expr = value.as_ref().ok_or_else(|| {
                    CppFrontendError::Cpp191(
                        "void return is outside the shared scalar value subset".to_string(),
                    )
                })?;
                adapt_ir_expr_to_shared(expr, param_names)
            }
            IrStmt::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                let Some(else_stmt) = else_branch else {
                    return Err(CppFrontendError::Cpp191(
                        "if statement without else is outside the terminal shared scalar subset"
                            .to_string(),
                    ));
                };
                let cond = adapt_ir_expr_to_shared(condition, param_names)?;
                let then_expr = adapt_stmt(then_branch, param_names)?;
                let else_expr = adapt_stmt(else_stmt, param_names)?;
                let ty = match &then_expr {
                    SharedExpr::Literal { ty, .. }
                    | SharedExpr::Parameter { ty, .. }
                    | SharedExpr::Unary { ty, .. }
                    | SharedExpr::Binary { ty, .. }
                    | SharedExpr::Convert { ty, .. }
                    | SharedExpr::Conditional { ty, .. }
                    | SharedExpr::Fits { ty, .. }
                    | SharedExpr::BinaryFits { ty, .. }
                    | SharedExpr::Guard { ty, .. }
                    | SharedExpr::Call { ty, .. } => ty.clone(),
                };
                Ok(SharedExpr::Conditional {
                    condition: Box::new(cond),
                    then_expr: Box::new(then_expr),
                    else_expr: Box::new(else_expr),
                    ty,
                })
            }
            _ => Err(CppFrontendError::Cpp191(
                "non-terminal statement is outside the shared scalar expression subset".to_string(),
            )),
        }
    }

    let expr = adapt_stmt(stmt, &param_names)?;
    expr.validate("body")?;
    Ok(expr)
}

/// Adapt a typed sidecar contract expression (`contracts_sidecar::expressions::TypedExpr`)
/// into a validated `SharedExpr` when it belongs to the machine/boolean expression subset.
pub fn adapt_typed_contract_expr(expr: &TypedExpr) -> Result<SharedExpr, CppFrontendError> {
    let ty = adapt_expr_type_to_shared(&expr.ty);
    let shared = match &expr.kind {
        TypedExprKind::LiteralBool { value } => SharedExpr::Literal {
            value: Value::Bool(*value),
            ty: SharedType::bool_type(),
        },
        TypedExprKind::LiteralInt { value } => {
            let n = i64::try_from(*value).map_err(|_| {
                CppFrontendError::Cpp191(format!("contract literal {value} overflows i64"))
            })?;
            let lit_ty = match ty {
                SharedType::MathematicalInteger => SharedType::integer(64, true, None),
                other => other,
            };
            SharedExpr::Literal {
                value: Value::from(n),
                ty: lit_ty,
            }
        }
        TypedExprKind::Symbol { name } => SharedExpr::Parameter {
            name: name.clone(),
            ty,
        },
        TypedExprKind::Unary { operator, value } => SharedExpr::Unary {
            operator: operator.as_str().to_string(),
            operand: Box::new(adapt_typed_contract_expr(value)?),
            ty: match operator {
                UnaryOp::Not => SharedType::bool_type(),
                _ => match ty {
                    SharedType::MathematicalInteger => SharedType::integer(64, true, None),
                    other => other,
                },
            },
        },
        TypedExprKind::Binary {
            operator,
            left,
            right,
            domain,
        } => {
            if *operator == BinaryOp::Implies {
                // Desugar `a ==> b` as `!a || b` in boolean SharedExpr.
                let l = adapt_typed_contract_expr(left)?;
                let r = adapt_typed_contract_expr(right)?;
                let not_l = SharedExpr::Unary {
                    operator: "!".to_string(),
                    operand: Box::new(l),
                    ty: SharedType::bool_type(),
                };
                SharedExpr::Binary {
                    operator: "||".to_string(),
                    left: Box::new(not_l),
                    right: Box::new(r),
                    ty: SharedType::bool_type(),
                    domain: ExprDomain {
                        arithmetic: ArithmeticDomain::NonArithmetic,
                        ty: SharedType::bool_type(),
                        overflow: OverflowMode::NotApplicable,
                    },
                    requires: Vec::new(),
                    outcomes: vec![OutcomeKind::Normal],
                }
            } else {
                let l = adapt_typed_contract_expr(left)?;
                let r = adapt_typed_contract_expr(right)?;
                let op_str = operator.as_str().to_string();
                let is_cmp_or_log = matches!(
                    operator,
                    BinaryOp::Eq
                        | BinaryOp::Ne
                        | BinaryOp::Lt
                        | BinaryOp::Le
                        | BinaryOp::Gt
                        | BinaryOp::Ge
                        | BinaryOp::And
                        | BinaryOp::Or
                );
                let is_shift = matches!(operator, BinaryOp::Shl | BinaryOp::Shr);
                let res_ty = match ty {
                    SharedType::MathematicalInteger => SharedType::integer(64, true, None),
                    other => other,
                };
                let (arith, overflow) = if is_cmp_or_log {
                    (ArithmeticDomain::NonArithmetic, OverflowMode::NotApplicable)
                } else if is_shift {
                    (ArithmeticDomain::Machine, OverflowMode::MaskedShift)
                } else {
                    let signed = matches!(res_ty, SharedType::Integer { signed: true, .. });
                    let ov = if *domain == ExprDomainMode::Machine && signed {
                        OverflowMode::Undefined
                    } else {
                        OverflowMode::Modulo2Bits
                    };
                    (ArithmeticDomain::Machine, ov)
                };
                let mut outcomes = vec![OutcomeKind::Normal];
                if overflow == OverflowMode::Undefined
                    || matches!(operator, BinaryOp::Div | BinaryOp::Rem)
                {
                    outcomes.push(OutcomeKind::Ub);
                }
                SharedExpr::Binary {
                    operator: op_str,
                    left: Box::new(l),
                    right: Box::new(r),
                    ty: res_ty.clone(),
                    domain: ExprDomain {
                        arithmetic: arith,
                        ty: res_ty,
                        overflow,
                    },
                    requires: expr.obligations.iter().map(|o| o.kind.clone()).collect(),
                    outcomes,
                }
            }
        }
        TypedExprKind::Conditional {
            condition,
            then_branch,
            else_branch,
        } => {
            let res_ty = match ty {
                SharedType::MathematicalInteger => SharedType::integer(64, true, None),
                other => other,
            };
            SharedExpr::Conditional {
                condition: Box::new(adapt_typed_contract_expr(condition)?),
                then_expr: Box::new(adapt_typed_contract_expr(then_branch)?),
                else_expr: Box::new(adapt_typed_contract_expr(else_branch)?),
                ty: res_ty,
            }
        }
        TypedExprKind::ToMath { value, .. } => adapt_typed_contract_expr(value)?,
        _ => {
            return Err(CppFrontendError::Cpp191(
                "contract expression node requires an extended shared contract representation"
                    .to_string(),
            ));
        }
    };
    shared.validate("contract_expr")?;
    Ok(shared)
}

/// Parse and type-check raw C++ contract `requires` and `ensures` clauses using
/// `contracts_sidecar::expressions::parse_contract_expression`, returning a
/// validated `SharedContract` that strictly preserves `proof_status: ProofStatus::Unproved`.
pub fn build_shared_contract_from_clauses(
    annotation_status: AnnotationStatus,
    requires_clauses: &[String],
    ensures_clauses: &[String],
    modifies: Vec<String>,
    invariants: Vec<String>,
    requires_ctx: &ExprContext,
    ensures_ctx: &ExprContext,
) -> Result<SharedContract, CppFrontendError> {
    for clause in requires_clauses {
        let typed = parse_contract_expression(clause, requires_ctx)?;
        if !typed.ty.is_bool() {
            return Err(CppFrontendError::Cpp191(format!(
                "requires clause `{clause}` must evaluate to bool, got {}",
                typed.ty.kind_name()
            )));
        }
    }
    for clause in ensures_clauses {
        let typed = parse_contract_expression(clause, ensures_ctx)?;
        if !typed.ty.is_bool() {
            return Err(CppFrontendError::Cpp191(format!(
                "ensures clause `{clause}` must evaluate to bool, got {}",
                typed.ty.kind_name()
            )));
        }
    }
    let contract = SharedContract {
        annotation_status,
        proof_status: ProofStatus::Unproved,
        requires: requires_clauses.to_vec(),
        ensures: ensures_clauses.to_vec(),
        modifies,
        invariants,
        progress: None,
        assumptions: Vec::new(),
    };
    contract.validate("contract")?;
    Ok(contract)
}

/// Convert an `ExtractedFunction` + optional lowered `IrFunction`, validated
/// `SharedContract`, and optional validated `Cpp191Bundle` into a sealed
/// cross-language `SharedVerificationUnit`.
///
/// When `ir_function` has `ExtractionStatus::Extracted` and a scalar body, adapts
/// the real IR body into `unit.body = Some(SharedExpr)` instead of a `None` stub.
pub fn to_shared_verification_unit(
    func: &ExtractedFunction,
    profile: &str,
    source_sha256: &str,
    ir_function: Option<&IrFunction>,
    contract: Option<&SharedContract>,
    bundle: Option<&Cpp191Bundle>,
) -> Result<SharedVerificationUnit, CppFrontendError> {
    let mut lifetime_extensions: BTreeMap<String, Value> = BTreeMap::new();
    if let Some(b) = bundle {
        for r in &b.template_receipts {
            validate_template_receipt(r)?;
        }
        for s in &b.subobjects {
            validate_subobject_model(s)?;
        }
        for i in &b.intrusive {
            validate_intrusive_model(i)?;
        }
        if let Some(ref dt) = b.dispatch {
            for slot in &dt.slots {
                validate_dispatch_contract(&slot.contract)?;
            }
        }
        if let Some(ref uw) = b.unwinding {
            validate_unwinding_model(uw)?;
        }
        lifetime_extensions.insert("cpp191".to_string(), serde_json::to_value(b)?);
    }

    let loc = SourceLocation {
        file: func.owner.file.clone(),
        line: func.owner.line,
        column: func.owner.column,
        offset: func.owner.offset,
    };

    let parameters = func
        .parameters
        .iter()
        .enumerate()
        .map(|(i, p)| SharedParameter {
            name: if p.name.trim().is_empty() {
                format!("arg{i}")
            } else {
                p.name.clone()
            },
            ty: map_cpp_type_to_shared(&p.canonical_type),
            source_type: p.cpp_type.clone(),
        })
        .collect();

    let return_type = map_cpp_type_to_shared(&func.canonical_result_type);

    let body = match ir_function {
        Some(ir_fn) if ir_fn.extraction_status == ExtractionStatus::Extracted => {
            let stmt = ir_fn.body.as_ref().ok_or_else(|| {
                CppFrontendError::Cpp191("extracted IrFunction missing body".to_string())
            })?;
            Some(adapt_ir_body_to_shared(stmt, &ir_fn.parameters)?)
        }
        _ => None,
    };

    let shared_contract = match contract {
        Some(c) => {
            c.validate("contract")?;
            c.clone()
        }
        None => SharedContract::pending_unproved(),
    };

    let unit = SharedVerificationUnit {
        schema_version: SHARED_IR_SCHEMA_VERSION,
        semantics: SHARED_IR_SEMANTICS.to_string(),
        language: SharedLanguage::Cpp,
        id: func.id.clone(),
        qualified_name: func.qualified_name.clone(),
        profile: profile.to_string(),
        source: SourceSpan {
            begin: loc.clone(),
            end: loc,
        },
        source_sha256: source_sha256.to_string(),
        parameters,
        return_type,
        body,
        contract: shared_contract,
        lifetime_extensions,
        fingerprint: String::new(),
    }
    .seal()?;

    Ok(unit)
}
