//! Source-derived record identity, profile-scoped type tables, and collision-free
//! parameter naming for C++ contract expression checking.

use contracts_schema::sha256_bytes;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::error::SidecarError;
use crate::expressions::{
    ContractPhase, ExprContext, ExprDomainMode, ExprLocation, ExprType, PureModelSig, RecordSchema,
    ValueCategory, DEFAULT_MAX_EXPR_DEPTH,
};

/// C++ declaration kinds permitted to produce a canonical record identity.
pub const RECORD_DECL_KINDS: &[&str] = &[
    "StructDecl",
    "ClassDecl",
    "UnionDecl",
    "ClassTemplate",
    "ClassTemplatePartialSpecialization",
];

/// Reserved specification symbol names that cannot be shadowed by parameter names.
pub const RESERVED_SPEC_SYMBOLS: &[&str] = &["self", "result", "exception"];

/// Canonical identity of a C++ record declaration (`id = sha256(usr + "|" + cpp)`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CanonicalRecordIdentity {
    pub id: String,
    pub usr: String,
    pub cpp: String,
}

/// Strip leading top-level `const` / `volatile` qualifiers from a C++ type spelling.
pub fn strip_top_level_cv(spelling: &str) -> String {
    let mut s = spelling.trim();
    loop {
        if let Some(rest) = s.strip_prefix("const") {
            if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                s = rest.trim_start();
                continue;
            }
        }
        if let Some(rest) = s.strip_prefix("volatile") {
            if rest.is_empty() || rest.starts_with(char::is_whitespace) {
                s = rest.trim_start();
                continue;
            }
        }
        break;
    }
    s.to_string()
}

/// Compute the canonical record identity from a record declaration's kind,
/// canonical USR, and canonical C++ type spelling.
///
/// Aliases and top-level cv-qualifiers resolve to the same record ID;
/// specializations retain their distinct canonical declaration identity and
/// spelling. Non-record declaration kinds and empty USRs/spellings fail closed.
pub fn canonical_record_identity(
    decl_kind: &str,
    canonical_usr: &str,
    canonical_type_spelling: &str,
) -> Result<CanonicalRecordIdentity, SidecarError> {
    if !RECORD_DECL_KINDS.contains(&decl_kind) {
        return Err(SidecarError::Source {
            message: format!(
                "canonical record identity requires an original record type (got {decl_kind:?})"
            ),
        });
    }
    let usr = canonical_usr.trim();
    if usr.is_empty() {
        return Err(SidecarError::Source {
            message: "canonical record identity requires a non-empty canonical USR".to_string(),
        });
    }
    let cpp = strip_top_level_cv(canonical_type_spelling);
    if cpp.is_empty() {
        return Err(SidecarError::Source {
            message: "canonical record identity requires a non-empty type spelling".to_string(),
        });
    }
    let id = sha256_bytes(format!("{usr}|{cpp}").as_bytes());
    Ok(CanonicalRecordIdentity {
        id,
        usr: usr.to_string(),
        cpp,
    })
}

/// Preserve valid parameter names and allocate deterministic, collision-free
/// synthetic names (`arg{index}` / `arg{index}_{name}`) for unnamed or reserved
/// parameters (`self`, `result`, `exception`).
pub fn extract_parameter_names<S: AsRef<str>>(raw_names: &[S]) -> Vec<String> {
    let original: BTreeSet<&str> = raw_names
        .iter()
        .map(AsRef::as_ref)
        .filter(|name| !name.is_empty() && !RESERVED_SPEC_SYMBOLS.contains(name))
        .collect();

    let mut result: Vec<String> = Vec::with_capacity(raw_names.len());
    for (index, raw) in raw_names.iter().enumerate() {
        let name = raw.as_ref();
        if !name.is_empty() && !RESERVED_SPEC_SYMBOLS.contains(&name) {
            result.push(name.to_string());
        } else {
            let mut candidate = if name.is_empty() {
                format!("arg{index}")
            } else {
                format!("arg{index}_{name}")
            };
            while original.contains(candidate.as_str())
                || result.iter().any(|prev| prev == &candidate)
                || RESERVED_SPEC_SYMBOLS.contains(&candidate.as_str())
            {
                candidate.push('_');
            }
            result.push(candidate);
        }
    }
    result
}

/// Source-level typing information for one extracted C++ function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceFunctionTypeInfo {
    pub symbols: BTreeMap<String, ExprType>,
    pub parameter_names: Vec<String>,
    pub parameters: Vec<ExprType>,
    pub result: ExprType,
    pub result_category: ValueCategory,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub self_type: Option<ExprType>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<ExprLocation>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub loops: Vec<ExprLocation>,
}

/// Aggregated source-level type tables for a single C++ profile.
///
/// Tracks scalar type consistency across translation units fail-closed,
/// canonical record schemas, readonly cv-qualified spellings, and per-function
/// symbol environments.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceTypeInfo {
    pub profile_id: String,
    pub source_root: String,
    #[serde(default)]
    pub functions: BTreeMap<String, SourceFunctionTypeInfo>,
    #[serde(default)]
    pub records: BTreeMap<String, RecordSchema>,
    #[serde(default)]
    pub scalar_types: BTreeMap<String, ExprType>,
    #[serde(default)]
    pub readonly_types: BTreeSet<String>,
}

impl SourceTypeInfo {
    pub fn new(profile_id: impl Into<String>, source_root: impl Into<String>) -> Self {
        Self {
            profile_id: profile_id.into(),
            source_root: source_root.into(),
            functions: BTreeMap::new(),
            records: BTreeMap::new(),
            scalar_types: BTreeMap::new(),
            readonly_types: BTreeSet::new(),
        }
    }

    /// Register a scalar type spelling and fail closed if another TU reported
    /// an inconsistent bit-width or signedness for the same unqualified spelling.
    pub fn register_scalar(&mut self, ty: ExprType) -> Result<(), SidecarError> {
        let Some(cpp) = ty.cpp_spelling() else {
            return Err(SidecarError::Source {
                message: "register_scalar requires a C++ type spelling".to_string(),
            });
        };
        let stripped = strip_top_level_cv(cpp);
        if stripped != cpp.trim() {
            self.readonly_types.insert(cpp.trim().to_string());
        }
        let unqualified = match ty {
            ExprType::Integer { bits, signed, .. } => ExprType::Integer {
                bits,
                signed,
                cpp: Some(stripped.clone()),
            },
            ExprType::Bool { bits, signed } => ExprType::Bool { bits, signed },
            other => {
                return Err(SidecarError::Source {
                    message: format!(
                        "register_scalar expected bool or integer, got {}",
                        other.kind_name()
                    ),
                });
            }
        };
        if let Some(existing) = self.scalar_types.get(&stripped) {
            if existing != &unqualified {
                return Err(SidecarError::Source {
                    message: format!(
                        "inconsistent original scalar type across translation units: {stripped}"
                    ),
                });
            }
        } else {
            self.scalar_types.insert(stripped, unqualified);
        }
        Ok(())
    }

    /// Register or verify a canonical record schema.
    pub fn register_record(&mut self, schema: RecordSchema) -> Result<(), SidecarError> {
        if let Some(existing) = self.records.get(&schema.id) {
            if existing.usr != schema.usr || existing.cpp != schema.cpp {
                return Err(SidecarError::Source {
                    message: format!(
                        "conflicting record schema registered for id `{}`",
                        schema.id
                    ),
                });
            }
        } else {
            self.records.insert(schema.id.clone(), schema);
        }
        Ok(())
    }

    /// Build a typed `ExprContext` for parsing contract clauses attached to `target_id`.
    pub fn build_expr_context(
        &self,
        target_id: &str,
        phase: ContractPhase,
        domain: ExprDomainMode,
        models: BTreeMap<String, PureModelSig>,
    ) -> Result<ExprContext, SidecarError> {
        let func = self.functions.get(target_id).ok_or_else(|| SidecarError::Source {
            message: format!("unknown function target `{target_id}` in SourceTypeInfo"),
        })?;
        Ok(ExprContext {
            symbols: func.symbols.clone(),
            records: self.records.clone(),
            models,
            readonly_types: self.readonly_types.clone(),
            phase,
            domain,
            result_category: func.result_category,
            location: func.source.clone(),
            max_depth: DEFAULT_MAX_EXPR_DEPTH,
        })
    }
}
