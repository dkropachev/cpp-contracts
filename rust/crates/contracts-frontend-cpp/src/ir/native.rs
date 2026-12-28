//! Native Clang AST JSON capture for:
//! 1. Compiler-builtin calls (`BuiltinAttr` / `BuiltinFnToFnPtr`, e.g., `std::move`),
//!    preserving `body_claim: "none"` and `proof_status: Unproved`.
//! 2. Compiler-instantiated lifecycle definitions (`CXXDestructorDecl` inside
//!    `ClassTemplateSpecializationDecl`), binding canonical record identity via
//!    `contracts_sidecar::source::canonical_record_identity`.

use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, ProofStatus};
use contracts_sidecar::canonical_record_identity;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::error::CppFrontendError;

/// Native builtin call descriptor (`schema_version: 1`, `body_claim: "none"`, `proof_status: Unproved`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeBuiltinCallDescriptor {
    pub schema_version: u32,
    pub kind: String,
    pub id: String,
    pub builtin_name: String,
    pub callee_name: String,
    pub callee_mangled_name: String,
    pub callee_type: String,
    pub owner_name: String,
    pub owner_mangled_name: String,
    pub value_category: String,
    pub result_type: String,
    pub argument_types: Vec<String>,
    pub body_claim: String,
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

#[derive(Serialize)]
struct BuiltinSealPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    id: &'a str,
    builtin_name: &'a str,
    callee_name: &'a str,
    callee_mangled_name: &'a str,
    callee_type: &'a str,
    owner_name: &'a str,
    owner_mangled_name: &'a str,
    value_category: &'a str,
    result_type: &'a str,
    argument_types: &'a [String],
    body_claim: &'a str,
    proof_status: ProofStatus,
}

/// Fail-closed validator for `NativeBuiltinCallDescriptor`.
pub fn validate_builtin_call_descriptor(
    desc: &NativeBuiltinCallDescriptor,
) -> Result<(), CppFrontendError> {
    if desc.schema_version != 1
        || desc.kind != "native-builtin-call"
        || desc.body_claim != "none"
        || desc.proof_status != ProofStatus::Unproved
    {
        return Err(CppFrontendError::Ir(
            "invalid native builtin call descriptor header or body_claim/proof_status".to_string(),
        ));
    }
    let Some(id_hex) = desc.id.strip_prefix("native-builtin-call:") else {
        return Err(CppFrontendError::Ir(
            "native builtin call id must start with `native-builtin-call:`".to_string(),
        ));
    };
    if !is_valid_sha256_hex(id_hex) || !is_valid_sha256_hex(&desc.fingerprint) {
        return Err(CppFrontendError::Ir(
            "native builtin call contains invalid SHA-256 digest".to_string(),
        ));
    }
    if desc.callee_name.trim().is_empty()
        || desc.callee_type.trim().is_empty()
        || desc.owner_name.trim().is_empty()
    {
        return Err(CppFrontendError::Ir(
            "native builtin call missing callee or owner identity".to_string(),
        ));
    }
    let expected = canonical_json_sha256(&BuiltinSealPayload {
        schema_version: desc.schema_version,
        kind: &desc.kind,
        id: &desc.id,
        builtin_name: &desc.builtin_name,
        callee_name: &desc.callee_name,
        callee_mangled_name: &desc.callee_mangled_name,
        callee_type: &desc.callee_type,
        owner_name: &desc.owner_name,
        owner_mangled_name: &desc.owner_mangled_name,
        value_category: &desc.value_category,
        result_type: &desc.result_type,
        argument_types: &desc.argument_types,
        body_claim: &desc.body_claim,
        proof_status: desc.proof_status,
    })?;
    if desc.fingerprint != expected {
        return Err(CppFrontendError::Ir(format!(
            "native builtin call descriptor fingerprint mismatch: expected {expected}, found {}",
            desc.fingerprint
        )));
    }
    Ok(())
}

/// Extract concrete compiler-builtin calls (`BuiltinAttr` / `BuiltinFnToFnPtr`)
/// from a Clang `-ast-dump=json` `TranslationUnitDecl` document.
pub fn extract_builtin_calls_from_ast_json(
    ast: &Value,
) -> Result<Vec<NativeBuiltinCallDescriptor>, CppFrontendError> {
    if ast.get("kind").and_then(Value::as_str) != Some("TranslationUnitDecl") {
        return Err(CppFrontendError::Ir(
            "extract_builtin_calls_from_ast_json expects a TranslationUnitDecl JSON root"
                .to_string(),
        ));
    }

    // Pass 1: index all bodyless FunctionDecl nodes carrying an implicit BuiltinAttr.
    let mut builtin_decls: BTreeMap<String, (String, String, String)> = BTreeMap::new();
    fn index_builtins(node: &Value, out: &mut BTreeMap<String, (String, String, String)>) {
        if let Some(obj) = node.as_object() {
            if obj.get("kind").and_then(Value::as_str) == Some("FunctionDecl") {
                let inner = obj
                    .get("inner")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let has_body = inner.iter().any(|c| {
                    matches!(
                        c.get("kind").and_then(Value::as_str),
                        Some("CompoundStmt" | "CXXTryStmt")
                    )
                });
                let has_builtin = inner.iter().any(|c| {
                    c.get("kind").and_then(Value::as_str) == Some("BuiltinAttr")
                        && c.get("implicit").and_then(Value::as_bool) == Some(true)
                });
                if !has_body && has_builtin {
                    if let Some(id) = obj.get("id").and_then(Value::as_str) {
                        let name = obj
                            .get("name")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string();
                        let mangled = obj
                            .get("mangledName")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string();
                        let ty = obj
                            .get("type")
                            .and_then(|t| t.get("desugaredQualType").or_else(|| t.get("qualType")))
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string();
                        out.insert(id.to_string(), (name, mangled, ty));
                    }
                }
            }
            if let Some(inner) = obj.get("inner").and_then(Value::as_array) {
                for child in inner {
                    index_builtins(child, out);
                }
            }
        }
    }
    index_builtins(ast, &mut builtin_decls);

    // Pass 2: walk enclosing functions for CallExpr nodes with BuiltinFnToFnPtr callee.
    let mut results = Vec::new();
    fn find_calls(
        node: &Value,
        enclosing: Option<(&str, &str)>,
        builtins: &BTreeMap<String, (String, String, String)>,
        out: &mut Vec<NativeBuiltinCallDescriptor>,
    ) -> Result<(), CppFrontendError> {
        let Some(obj) = node.as_object() else {
            return Ok(());
        };
        let kind = obj.get("kind").and_then(Value::as_str).unwrap_or("");
        let next_owner = if matches!(
            kind,
            "FunctionDecl" | "CXXMethodDecl" | "CXXConstructorDecl" | "CXXDestructorDecl"
        ) {
            let name = obj.get("name").and_then(Value::as_str).unwrap_or("");
            let mangled = obj.get("mangledName").and_then(Value::as_str).unwrap_or("");
            Some((name, mangled))
        } else {
            enclosing
        };

        if kind == "CallExpr" {
            let inner = obj
                .get("inner")
                .and_then(Value::as_array)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            if let Some(first) = inner.first() {
                if first.get("kind").and_then(Value::as_str) == Some("ImplicitCastExpr")
                    && first.get("castKind").and_then(Value::as_str) == Some("BuiltinFnToFnPtr")
                {
                    let ref_decl = first
                        .get("inner")
                        .and_then(Value::as_array)
                        .and_then(|a| a.first())
                        .and_then(|d| d.get("referencedDecl"));
                    if let Some(rd) = ref_decl {
                        let callee_id = rd.get("id").and_then(Value::as_str).unwrap_or("");
                        let (callee_name, callee_mangled, callee_type) =
                            if let Some(found) = builtins.get(callee_id) {
                                found.clone()
                            } else {
                                (
                                    rd.get("name")
                                        .and_then(Value::as_str)
                                        .unwrap_or("")
                                        .to_string(),
                                    rd.get("mangledName")
                                        .and_then(Value::as_str)
                                        .unwrap_or("")
                                        .to_string(),
                                    rd.get("type")
                                        .and_then(|t| {
                                            t.get("desugaredQualType")
                                                .or_else(|| t.get("qualType"))
                                        })
                                        .and_then(Value::as_str)
                                        .unwrap_or("")
                                        .to_string(),
                                )
                            };
                        let (owner_name, owner_mangled) = next_owner.unwrap_or(("<tu>", ""));
                        let value_category = obj
                            .get("valueCategory")
                            .and_then(Value::as_str)
                            .unwrap_or("prvalue")
                            .to_string();
                        let result_type = obj
                            .get("type")
                            .and_then(|t| t.get("desugaredQualType").or_else(|| t.get("qualType")))
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string();
                        let arg_types: Vec<String> = inner[1..]
                            .iter()
                            .map(|a| {
                                a.get("type")
                                    .and_then(|t| {
                                        t.get("desugaredQualType").or_else(|| t.get("qualType"))
                                    })
                                    .and_then(Value::as_str)
                                    .unwrap_or("")
                                    .to_string()
                            })
                            .collect();
                        let builtin_name = if callee_name == "move" {
                            "BImove".to_string()
                        } else {
                            format!("BI{callee_name}")
                        };
                        let call_json_id = obj.get("id").and_then(Value::as_str).unwrap_or("");
                        let id_hash = canonical_json_sha256(&(
                            &callee_name,
                            &callee_mangled,
                            &callee_type,
                            owner_name,
                            owner_mangled,
                            call_json_id,
                        ))?;
                        let id = format!("native-builtin-call:{id_hash}");
                        let kind_str = "native-builtin-call".to_string();
                        let body_claim = "none".to_string();
                        let proof_status = ProofStatus::Unproved;
                        let fingerprint = canonical_json_sha256(&BuiltinSealPayload {
                            schema_version: 1,
                            kind: &kind_str,
                            id: &id,
                            builtin_name: &builtin_name,
                            callee_name: &callee_name,
                            callee_mangled_name: &callee_mangled,
                            callee_type: &callee_type,
                            owner_name,
                            owner_mangled_name: owner_mangled,
                            value_category: &value_category,
                            result_type: &result_type,
                            argument_types: &arg_types,
                            body_claim: &body_claim,
                            proof_status,
                        })?;
                        let desc = NativeBuiltinCallDescriptor {
                            schema_version: 1,
                            kind: kind_str,
                            id,
                            builtin_name,
                            callee_name,
                            callee_mangled_name: callee_mangled,
                            callee_type,
                            owner_name: owner_name.to_string(),
                            owner_mangled_name: owner_mangled.to_string(),
                            value_category,
                            result_type,
                            argument_types: arg_types,
                            body_claim,
                            proof_status,
                            fingerprint,
                        };
                        validate_builtin_call_descriptor(&desc)?;
                        out.push(desc);
                    }
                }
            }
        }

        if let Some(inner) = obj.get("inner").and_then(Value::as_array) {
            for child in inner {
                find_calls(child, next_owner, builtins, out)?;
            }
        }
        Ok(())
    }

    find_calls(ast, None, &builtin_decls, &mut results)?;
    results.sort_by(|a, b| a.id.cmp(&b.id));
    Ok(results)
}

// ============================================================================
// 2. Compiler-Instantiated Destructor Lifecycle Capture (`native_lifecycle.py`)
// ============================================================================

/// Captured owner record metadata for a compiler-instantiated destructor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LifecycleOwnerRecord {
    pub id: String,
    pub usr: String,
    pub cpp: String,
    pub fields: Vec<String>,
}

/// Sealed descriptor for a compiler-instantiated `CXXDestructorDecl` body
/// captured from Clang AST JSON (`schema_version: 2`, `proof_status: Unproved`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeLifecycleDescriptor {
    pub schema_version: u32,
    pub kind: String,
    pub id: String,
    pub native_kind: String,
    pub native_name: String,
    pub mangling: String,
    pub noexcept: bool,
    pub signature: String,
    pub owner: LifecycleOwnerRecord,
    pub is_native_definition: bool,
    pub capi_cursor_available: bool,
    pub body_origin: String,
    pub relation: String,
    pub body_node_kinds: Vec<String>,
    pub callees: Vec<String>,
    pub proof_status: ProofStatus,
    pub fingerprint: String,
}

#[derive(Serialize)]
struct LifecycleSealPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    id: &'a str,
    native_kind: &'a str,
    native_name: &'a str,
    mangling: &'a str,
    noexcept: bool,
    signature: &'a str,
    owner: &'a LifecycleOwnerRecord,
    is_native_definition: bool,
    capi_cursor_available: bool,
    body_origin: &'a str,
    relation: &'a str,
    body_node_kinds: &'a [String],
    callees: &'a [String],
    proof_status: ProofStatus,
}

/// Fail-closed validator for `NativeLifecycleDescriptor`.
pub fn validate_lifecycle_descriptor(
    desc: &NativeLifecycleDescriptor,
) -> Result<(), CppFrontendError> {
    if desc.schema_version != 2
        || desc.kind != "native-lifecycle-definition"
        || desc.native_kind != "CXXDestructorDecl"
        || !desc.is_native_definition
        || desc.capi_cursor_available
        || desc.body_origin != "original-TU-compiler-instantiation"
        || desc.relation != "TemplateInstantiationPattern"
        || desc.proof_status != ProofStatus::Unproved
    {
        return Err(CppFrontendError::Ir(
            "invalid native lifecycle descriptor invariants".to_string(),
        ));
    }
    let Some(id_hex) = desc.id.strip_prefix("native-lifecycle:") else {
        return Err(CppFrontendError::Ir(
            "native lifecycle id must start with `native-lifecycle:`".to_string(),
        ));
    };
    if !is_valid_sha256_hex(id_hex)
        || !is_valid_sha256_hex(&desc.owner.id)
        || !is_valid_sha256_hex(&desc.fingerprint)
    {
        return Err(CppFrontendError::Ir(
            "native lifecycle descriptor contains invalid SHA-256 digest".to_string(),
        ));
    }
    if desc.native_name.trim().is_empty()
        || desc.signature.trim().is_empty()
        || desc.owner.usr.trim().is_empty()
        || desc.owner.cpp.trim().is_empty()
        || desc.body_node_kinds.is_empty()
    {
        return Err(CppFrontendError::Ir(
            "native lifecycle descriptor missing required identity or body facts".to_string(),
        ));
    }
    let expected = canonical_json_sha256(&LifecycleSealPayload {
        schema_version: desc.schema_version,
        kind: &desc.kind,
        id: &desc.id,
        native_kind: &desc.native_kind,
        native_name: &desc.native_name,
        mangling: &desc.mangling,
        noexcept: desc.noexcept,
        signature: &desc.signature,
        owner: &desc.owner,
        is_native_definition: desc.is_native_definition,
        capi_cursor_available: desc.capi_cursor_available,
        body_origin: &desc.body_origin,
        relation: &desc.relation,
        body_node_kinds: &desc.body_node_kinds,
        callees: &desc.callees,
        proof_status: desc.proof_status,
    })?;
    if desc.fingerprint != expected {
        return Err(CppFrontendError::Ir(format!(
            "native lifecycle descriptor fingerprint mismatch: expected {expected}, found {}",
            desc.fingerprint
        )));
    }
    Ok(())
}

/// Extract compiler-instantiated `CXXDestructorDecl` definitions inside
/// `ClassTemplateSpecializationDecl` nodes from a Clang `-ast-dump=json` AST.
pub fn extract_instantiated_destructors_from_ast_json(
    ast: &Value,
) -> Result<Vec<NativeLifecycleDescriptor>, CppFrontendError> {
    if ast.get("kind").and_then(Value::as_str) != Some("TranslationUnitDecl") {
        return Err(CppFrontendError::Ir(
            "extract_instantiated_destructors_from_ast_json expects a TranslationUnitDecl JSON root"
                .to_string(),
        ));
    }

    fn collect_body_facts(node: &Value, kinds: &mut Vec<String>, callees: &mut BTreeSet<String>) {
        if let Some(obj) = node.as_object() {
            if let Some(k) = obj.get("kind").and_then(Value::as_str) {
                kinds.push(k.to_string());
                if k == "DeclRefExpr" {
                    if let Some(rd) = obj.get("referencedDecl") {
                        if let Some(rk) = rd.get("kind").and_then(Value::as_str) {
                            if rk.contains("Function")
                                || rk.contains("Method")
                                || rk.contains("Destructor")
                            {
                                if let Some(name) = rd.get("name").and_then(Value::as_str) {
                                    callees.insert(name.to_string());
                                }
                            }
                        }
                    }
                } else if k == "MemberExpr" {
                    if let Some(name) = obj.get("name").and_then(Value::as_str) {
                        if obj.get("isArrow").is_some() || name.starts_with('~') {
                            callees.insert(name.to_string());
                        }
                    }
                }
            }
            if let Some(inner) = obj.get("inner").and_then(Value::as_array) {
                for child in inner {
                    collect_body_facts(child, kinds, callees);
                }
            }
        }
    }

    fn walk(
        node: &Value,
        ns_prefix: &[String],
        out: &mut Vec<NativeLifecycleDescriptor>,
    ) -> Result<(), CppFrontendError> {
        let Some(obj) = node.as_object() else {
            return Ok(());
        };
        let kind = obj.get("kind").and_then(Value::as_str).unwrap_or("");
        if kind == "NamespaceDecl" {
            let mut next_ns = ns_prefix.to_vec();
            if let Some(name) = obj.get("name").and_then(Value::as_str) {
                if !name.is_empty() {
                    next_ns.push(name.to_string());
                }
            }
            if let Some(inner) = obj.get("inner").and_then(Value::as_array) {
                for child in inner {
                    walk(child, &next_ns, out)?;
                }
            }
            return Ok(());
        }

        if kind == "ClassTemplateSpecializationDecl" {
            let tag_used = obj
                .get("tagUsed")
                .and_then(Value::as_str)
                .unwrap_or("struct");
            let decl_kind = if tag_used == "class" {
                "ClassDecl"
            } else {
                "StructDecl"
            };
            let raw_name = obj.get("name").and_then(Value::as_str).unwrap_or("");
            let inner = obj
                .get("inner")
                .and_then(Value::as_array)
                .map(Vec::as_slice)
                .unwrap_or(&[]);

            let mut tpl_args = Vec::new();
            let mut fields = Vec::new();
            for child in inner {
                match child.get("kind").and_then(Value::as_str) {
                    Some("TemplateArgument") => {
                        if let Some(qt) = child
                            .get("type")
                            .and_then(|t| t.get("desugaredQualType").or_else(|| t.get("qualType")))
                            .and_then(Value::as_str)
                        {
                            tpl_args.push(qt.to_string());
                        } else if let Some(val) = child.get("value").and_then(Value::as_str) {
                            tpl_args.push(val.to_string());
                        }
                    }
                    Some("FieldDecl") => {
                        if let Some(fname) = child.get("name").and_then(Value::as_str) {
                            fields.push(fname.to_string());
                        }
                    }
                    _ => {}
                }
            }

            let qualified = if ns_prefix.is_empty() {
                format!("{raw_name}<{}>", tpl_args.join(", "))
            } else {
                format!("{}::{raw_name}<{}>", ns_prefix.join("::"), tpl_args.join(", "))
            };
            let spec_usr = format!("c:@S@{qualified}");
            let rec_id = canonical_record_identity(decl_kind, &spec_usr, &qualified)?;

            for child in inner {
                if child.get("kind").and_then(Value::as_str) != Some("CXXDestructorDecl") {
                    continue;
                }
                let d_inner = child
                    .get("inner")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let Some(body) = d_inner
                    .iter()
                    .find(|n| n.get("kind").and_then(Value::as_str) == Some("CompoundStmt"))
                else {
                    continue;
                };

                let native_name = child
                    .get("name")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                let mangling = child
                    .get("mangledName")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                let signature = child
                    .get("type")
                    .and_then(|t| t.get("desugaredQualType").or_else(|| t.get("qualType")))
                    .and_then(Value::as_str)
                    .unwrap_or("void () noexcept")
                    .to_string();
                let noexcept = signature.contains("noexcept") && !signature.contains("noexcept(false)");

                let mut body_node_kinds = Vec::new();
                let mut callees_set = BTreeSet::new();
                collect_body_facts(body, &mut body_node_kinds, &mut callees_set);
                let callees: Vec<String> = callees_set.into_iter().collect();

                let owner = LifecycleOwnerRecord {
                    id: rec_id.id.clone(),
                    usr: rec_id.usr.clone(),
                    cpp: rec_id.cpp.clone(),
                    fields: fields.clone(),
                };
                let id_hash = canonical_json_sha256(&(
                    &owner.usr,
                    "CXXDestructorDecl",
                    &native_name,
                    &mangling,
                    &signature,
                ))?;
                let id = format!("native-lifecycle:{id_hash}");
                let kind_str = "native-lifecycle-definition".to_string();
                let native_kind = "CXXDestructorDecl".to_string();
                let body_origin = "original-TU-compiler-instantiation".to_string();
                let relation = "TemplateInstantiationPattern".to_string();
                let proof_status = ProofStatus::Unproved;

                let fingerprint = canonical_json_sha256(&LifecycleSealPayload {
                    schema_version: 2,
                    kind: &kind_str,
                    id: &id,
                    native_kind: &native_kind,
                    native_name: &native_name,
                    mangling: &mangling,
                    noexcept,
                    signature: &signature,
                    owner: &owner,
                    is_native_definition: true,
                    capi_cursor_available: false,
                    body_origin: &body_origin,
                    relation: &relation,
                    body_node_kinds: &body_node_kinds,
                    callees: &callees,
                    proof_status,
                })?;

                let desc = NativeLifecycleDescriptor {
                    schema_version: 2,
                    kind: kind_str,
                    id,
                    native_kind,
                    native_name,
                    mangling,
                    noexcept,
                    signature,
                    owner,
                    is_native_definition: true,
                    capi_cursor_available: false,
                    body_origin,
                    relation,
                    body_node_kinds,
                    callees,
                    proof_status,
                    fingerprint,
                };
                validate_lifecycle_descriptor(&desc)?;
                out.push(desc);
            }
        }

        if let Some(inner) = obj.get("inner").and_then(Value::as_array) {
            for child in inner {
                walk(child, ns_prefix, out)?;
            }
        }
        Ok(())
    }

    let mut out = Vec::new();
    walk(ast, &[], &mut out)?;
    out.sort_by(|a, b| a.id.cmp(&b.id));
    Ok(out)
}
