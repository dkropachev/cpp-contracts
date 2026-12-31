//! Exact C++ type parsing, Clang AST type/declaration indexing, overflow-mode
//! & arithmetic-domain computation, and repository-relative span normalization
//! for VC-3 CFG/SSA lowering.

use contracts_ir::{
    ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SharedType, SourceLocation,
    SourceSpan,
};
use contracts_schema::is_normalized_relpath;
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::Path;

use crate::ir::schema::IrSourceSpan;

/// Destructor metadata discovered from a `CXXRecordDecl` in the translation unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DtorMeta {
    pub symbol: String,
    pub mangled_name: String,
    pub is_noexcept: bool,
}

/// Record (struct/class/union) metadata indexed from the translation unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordMeta {
    pub id: String,
    pub qualified_name: String,
    pub short_name: String,
    pub fields: BTreeMap<String, String>,
    pub dtor: Option<DtorMeta>,
}

/// Function/method declaration metadata indexed from the translation unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncDeclMeta {
    pub json_id: String,
    pub qualified_name: String,
    pub short_name: String,
    pub mangled_name: String,
    pub signature: String,
    pub is_noexcept: bool,
    pub is_method: bool,
    pub owner_record: Option<String>,
}

/// Translation-unit-wide declaration index for accurate type, enum, destructor,
/// and callee resolution during CFG lowering.
#[derive(Debug, Clone, Default)]
pub struct TuTypeIndex {
    /// Record metadata keyed by qualified name and short name.
    pub records: BTreeMap<String, RecordMeta>,
    /// Enum underlying integer types keyed by qualified name and short name.
    pub enums: BTreeMap<String, SharedType>,
    /// Enum member `(name, value)` lists keyed by qualified name and short name.
    pub enum_members: BTreeMap<String, Vec<(String, i128)>>,
    /// Enum constant integer values keyed by AST JSON id and qualified/short name.
    pub enum_constants: BTreeMap<String, i128>,
    /// Function/method metadata keyed by AST JSON id.
    pub functions_by_id: BTreeMap<String, FuncDeclMeta>,
}

impl TuTypeIndex {
    /// Build a complete TU declaration index from a Clang `-ast-dump=json` `TranslationUnitDecl`.
    pub fn from_ast(ast: &Value) -> Self {
        let mut index = Self::default();
        let mut ns = Vec::new();
        index.walk(ast, &mut ns, None);
        index
    }

    fn walk(&mut self, node: &Value, ns: &mut Vec<String>, current_record: Option<&str>) {
        if let Some(arr) = node.as_array() {
            for item in arr {
                self.walk(item, ns, current_record);
            }
            return;
        }
        let Some(obj) = node.as_object() else {
            return;
        };
        let kind = obj.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = obj
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        match kind {
            "NamespaceDecl" => {
                let pushed = match obj.get("name").and_then(Value::as_str) {
                    Some(n) if !n.is_empty() => {
                        ns.push(n.to_string());
                        true
                    }
                    _ => false,
                };
                for child in inner {
                    self.walk(child, ns, current_record);
                }
                if pushed {
                    ns.pop();
                }
                return;
            }
            "EnumDecl" => {
                let short = obj.get("name").and_then(Value::as_str).unwrap_or("");
                let qualified = qualify_name(ns, short);
                let underlying_str = obj
                    .get("fixedUnderlyingType")
                    .and_then(|t| t.get("desugaredQualType").or_else(|| t.get("qualType")))
                    .and_then(Value::as_str)
                    .unwrap_or("int");
                let underlying_ty = parse_builtin_integer_type(underlying_str)
                    .unwrap_or_else(|| SharedType::integer(32, true, Some(underlying_str.into())));
                if !short.is_empty() {
                    self.enums.insert(short.to_string(), underlying_ty.clone());
                    self.enums.insert(qualified.clone(), underlying_ty);
                }
                let mut next_val: i128 = 0;
                let mut members = Vec::new();
                for child in inner {
                    if child.get("kind").and_then(Value::as_str) == Some("EnumConstantDecl") {
                        let cname = child.get("name").and_then(Value::as_str).unwrap_or("");
                        let val = extract_enum_constant_value(child).unwrap_or(next_val);
                        next_val = val.saturating_add(1);
                        if let Some(cid) = child.get("id").and_then(Value::as_str) {
                            self.enum_constants.insert(cid.to_string(), val);
                        }
                        if !cname.is_empty() {
                            members.push((cname.to_string(), val));
                            self.enum_constants.insert(cname.to_string(), val);
                            if !qualified.is_empty() {
                                self.enum_constants
                                    .insert(format!("{qualified}::{cname}"), val);
                            }
                        }
                    }
                }
                if !short.is_empty() && !members.is_empty() {
                    self.enum_members.insert(short.to_string(), members.clone());
                    self.enum_members.insert(qualified, members);
                }
                return;
            }
            "CXXRecordDecl" | "ClassTemplateSpecializationDecl" => {
                let is_implicit = obj.get("isImplicit").and_then(Value::as_bool) == Some(true);
                let short = obj.get("name").and_then(Value::as_str).unwrap_or("");
                if is_implicit || short.is_empty() {
                    return;
                }
                let qualified = qualify_name(ns, short);
                let mut fields = BTreeMap::new();
                let mut dtor = None;

                for child in inner {
                    let ck = child.get("kind").and_then(Value::as_str).unwrap_or("");
                    match ck {
                        "FieldDecl" => {
                            if let Some(fname) = child.get("name").and_then(Value::as_str) {
                                if !fname.is_empty() {
                                    fields.insert(
                                        fname.to_string(),
                                        node_desugared_type(child).to_string(),
                                    );
                                }
                            }
                        }
                        "CXXDestructorDecl" => {
                            let d_implicit =
                                child.get("isImplicit").and_then(Value::as_bool) == Some(true);
                            let d_inner = child
                                .get("inner")
                                .and_then(Value::as_array)
                                .map(Vec::as_slice)
                                .unwrap_or(&[]);
                            let has_body = d_inner.iter().any(|c| {
                                matches!(
                                    c.get("kind").and_then(Value::as_str),
                                    Some("CompoundStmt" | "CXXTryStmt")
                                )
                            });
                            if !d_implicit || has_body {
                                let dname = child
                                    .get("name")
                                    .and_then(Value::as_str)
                                    .unwrap_or("~dtor");
                                let sig = node_desugared_type(child);
                                let mangled = child
                                    .get("mangledName")
                                    .and_then(Value::as_str)
                                    .unwrap_or("")
                                    .to_string();
                                dtor = Some(DtorMeta {
                                    symbol: format!("{qualified}::{dname}"),
                                    mangled_name: mangled,
                                    is_noexcept: is_noexcept_signature(sig)
                                        || !sig.contains("noexcept(false)"),
                                });
                            }
                        }
                        _ => {}
                    }
                }

                // Only overwrite if this declaration actually defines fields/dtor or none exists.
                let has_definition =
                    obj.get("completeDefinition").and_then(Value::as_bool) == Some(true)
                        || !fields.is_empty()
                        || dtor.is_some();
                if has_definition || !self.records.contains_key(&qualified) {
                    let meta = RecordMeta {
                        id: format!("rec:{qualified}"),
                        qualified_name: qualified.clone(),
                        short_name: short.to_string(),
                        fields,
                        dtor,
                    };
                    self.records.insert(qualified.clone(), meta.clone());
                    self.records.entry(short.to_string()).or_insert(meta);
                }

                ns.push(short.to_string());
                for child in inner {
                    self.walk(child, ns, Some(&qualified));
                }
                ns.pop();
                return;
            }
            "FunctionDecl" | "CXXMethodDecl" | "CXXConstructorDecl" | "CXXDestructorDecl" => {
                if let Some(jid) = obj.get("id").and_then(Value::as_str) {
                    let short = obj.get("name").and_then(Value::as_str).unwrap_or("");
                    if !short.is_empty() {
                        let qualified = qualify_name(ns, short);
                        let mangled = obj
                            .get("mangledName")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string();
                        let sig = node_desugared_type(node).to_string();
                        let is_noexcept = is_noexcept_signature(&sig)
                            || (kind == "CXXDestructorDecl" && !sig.contains("noexcept(false)"));
                        self.functions_by_id.insert(
                            jid.to_string(),
                            FuncDeclMeta {
                                json_id: jid.to_string(),
                                qualified_name: qualified,
                                short_name: short.to_string(),
                                mangled_name: mangled,
                                signature: sig,
                                is_noexcept,
                                is_method: kind != "FunctionDecl",
                                owner_record: current_record.map(ToString::to_string),
                            },
                        );
                    }
                }
            }
            _ => {}
        }

        for child in inner {
            self.walk(child, ns, current_record);
        }
    }

    /// Lookup record metadata by raw/cleaned C++ type name.
    pub fn lookup_record(&self, raw_name: &str) -> Option<&RecordMeta> {
        let cleaned = strip_type_qualifiers_and_elaboration(raw_name);
        self.records.get(cleaned).or_else(|| {
            let short = cleaned.rsplit("::").next().unwrap_or(cleaned);
            self.records.get(short)
        })
    }

    /// Lookup declared enum members `(name, value)` by written or desugared C++ type spelling.
    pub fn lookup_enum_members(
        &self,
        written: &str,
        desugared: &str,
    ) -> Option<(String, &[(String, i128)])> {
        for cand in [written, desugared] {
            let cleaned = strip_type_qualifiers_and_elaboration(cand);
            if cleaned.is_empty() {
                continue;
            }
            if let Some(members) = self.enum_members.get(cleaned) {
                return Some((cleaned.to_string(), members.as_slice()));
            }
            let short = cleaned.rsplit("::").next().unwrap_or(cleaned);
            if let Some(members) = self.enum_members.get(short) {
                return Some((cleaned.to_string(), members.as_slice()));
            }
        }
        None
    }
}

/// Extract static element count `N` from fixed-size C arrays (`T[N]`) or `std::array<T, N>`.
pub fn parse_fixed_array_len(written: &str, desugared: &str) -> Option<u64> {
    for raw in [written, desugared] {
        let cleaned = strip_type_qualifiers_and_elaboration(raw);
        if let Some(lbracket) = cleaned.rfind('[') {
            if cleaned.ends_with(']') && lbracket + 1 < cleaned.len() - 1 {
                let inner = cleaned[lbracket + 1..cleaned.len() - 1].trim();
                if let Ok(n) = inner.parse::<u64>() {
                    return Some(n);
                }
            }
        }
        if let Some((head, args)) = extract_template_args(cleaned) {
            if matches!(head, "std::array" | "array") && args.len() >= 2 {
                let raw_n = args[1]
                    .trim()
                    .trim_end_matches("ULL")
                    .trim_end_matches("ull")
                    .trim_end_matches("UL")
                    .trim_end_matches("ul")
                    .trim_end_matches('U')
                    .trim_end_matches('u')
                    .trim_end_matches("LL")
                    .trim_end_matches("ll")
                    .trim_end_matches('L')
                    .trim_end_matches('l');
                if let Ok(n) = raw_n.parse::<u64>() {
                    return Some(n);
                }
            }
        }
    }
    None
}

fn qualify_name(ns: &[String], short: &str) -> String {
    if ns.is_empty() {
        short.to_string()
    } else {
        format!("{}::{short}", ns.join("::"))
    }
}

fn extract_enum_constant_value(decl: &Value) -> Option<i128> {
    let inner = decl.get("inner").and_then(Value::as_array)?;
    for child in inner {
        if let Some(v) = extract_const_int_from_expr(child) {
            return Some(v);
        }
    }
    None
}

/// Extract a compile-time constant integer value from a Clang AST expression node
/// (`ConstantExpr`, `IntegerLiteral`, `CharacterLiteral`, unary `-`/`+`, casts).
pub fn extract_const_int_from_expr(node: &Value) -> Option<i128> {
    let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
    match kind {
        "ConstantExpr" => {
            if let Some(s) = node.get("value").and_then(Value::as_str) {
                if let Ok(v) = s.parse::<i128>() {
                    return Some(v);
                }
            }
            node.get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())
                .and_then(extract_const_int_from_expr)
        }
        "IntegerLiteral" => node
            .get("value")
            .and_then(Value::as_str)
            .and_then(|s| s.parse::<i128>().ok()),
        "CharacterLiteral" => node.get("value").and_then(Value::as_i64).map(i128::from),
        "CXXBoolLiteralExpr" => node
            .get("value")
            .and_then(Value::as_bool)
            .map(|b| if b { 1 } else { 0 }),
        "UnaryOperator" => {
            let op = node.get("opcode").and_then(Value::as_str)?;
            let inner = node
                .get("inner")
                .and_then(Value::as_array)
                .and_then(|a| a.first())?;
            let v = extract_const_int_from_expr(inner)?;
            match op {
                "-" => v.checked_neg(),
                "+" => Some(v),
                "~" => Some(!v),
                _ => None,
            }
        }
        "ParenExpr" | "ImplicitCastExpr" | "CStyleCastExpr" | "CXXStaticCastExpr" => node
            .get("inner")
            .and_then(Value::as_array)
            .and_then(|a| a.first())
            .and_then(extract_const_int_from_expr),
        _ => None,
    }
}

/// Prefer `desugaredQualType`, falling back to `qualType`.
pub fn node_desugared_type(node: &Value) -> &str {
    node.get("type")
        .and_then(|t| t.get("desugaredQualType").or_else(|| t.get("qualType")))
        .and_then(Value::as_str)
        .unwrap_or("")
}

/// Return the written `qualType` (useful for recognizing `std::span`, `std::atomic`, typedefs).
pub fn node_written_type(node: &Value) -> &str {
    node.get("type")
        .and_then(|t| t.get("qualType").or_else(|| t.get("desugaredQualType")))
        .and_then(Value::as_str)
        .unwrap_or("")
}

/// Strip leading/trailing `const`/`volatile`/`restrict` and `struct`/`class`/`enum` tags.
pub fn strip_type_qualifiers_and_elaboration(raw: &str) -> &str {
    let mut s = raw.trim();
    loop {
        let prev = s;
        for prefix in [
            "const ",
            "volatile ",
            "__restrict ",
            "restrict ",
            "struct ",
            "class ",
            "union ",
            "enum ",
            "typename ",
        ] {
            if let Some(rest) = s.strip_prefix(prefix) {
                s = rest.trim();
            }
        }
        for suffix in [" const", " volatile", " __restrict", " restrict"] {
            if let Some(rest) = s.strip_suffix(suffix) {
                s = rest.trim();
            }
        }
        if s == prev {
            break;
        }
    }
    s
}

/// Parse built-in C++ integer spellings into exact `(bits, signed)` `SharedType::Integer`.
pub fn parse_builtin_integer_type(raw: &str) -> Option<SharedType> {
    let s = strip_type_qualifiers_and_elaboration(raw);
    let src = Some(raw.trim().to_string());
    match s {
        "signed char" | "char" | "int8_t" | "std::int8_t" => Some(SharedType::integer(8, true, src)),
        "unsigned char" | "uint8_t" | "std::uint8_t" | "std::byte" => {
            Some(SharedType::integer(8, false, src))
        }
        "short" | "short int" | "signed short" | "signed short int" | "int16_t"
        | "std::int16_t" => Some(SharedType::integer(16, true, src)),
        "unsigned short" | "unsigned short int" | "uint16_t" | "std::uint16_t" | "char16_t" => {
            Some(SharedType::integer(16, false, src))
        }
        "int" | "signed" | "signed int" | "int32_t" | "std::int32_t" | "wchar_t" => {
            Some(SharedType::integer(32, true, src))
        }
        "unsigned" | "unsigned int" | "uint32_t" | "std::uint32_t" | "char32_t" => {
            Some(SharedType::integer(32, false, src))
        }
        "long" | "long int" | "signed long" | "signed long int" | "long long" | "long long int"
        | "signed long long" | "signed long long int" | "int64_t" | "std::int64_t" | "ssize_t"
        | "ptrdiff_t" | "std::ptrdiff_t" | "intptr_t" | "std::intptr_t" => {
            Some(SharedType::integer(64, true, src))
        }
        "unsigned long"
        | "unsigned long int"
        | "unsigned long long"
        | "unsigned long long int"
        | "uint64_t"
        | "std::uint64_t"
        | "size_t"
        | "std::size_t"
        | "uintptr_t"
        | "std::uintptr_t" => Some(SharedType::integer(64, false, src)),
        "__int128" | "__int128_t" => Some(SharedType::integer(128, true, src)),
        "unsigned __int128" | "__uint128_t" => Some(SharedType::integer(128, false, src)),
        _ => None,
    }
}

/// Extract template argument list inside the outermost `<...>` of a C++ type name.
fn extract_template_args(ty: &str) -> Option<(&str, Vec<&str>)> {
    let lt = ty.find('<')?;
    let gt = ty.rfind('>')?;
    if gt <= lt {
        return None;
    }
    let head = ty[..lt].trim();
    let inner = &ty[lt + 1..gt];
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                args.push(inner[start..idx].trim());
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        args.push(tail);
    }
    Some((head, args))
}

/// Parse a C++ type string (both written and desugared forms) into an exact `SharedType`.
pub fn parse_cpp_type_to_shared(
    written: &str,
    desugared: &str,
    index: &TuTypeIndex,
) -> SharedType {
    let raw = if !desugared.trim().is_empty() {
        desugared.trim()
    } else {
        written.trim()
    };
    let display = if !written.trim().is_empty() {
        written.trim()
    } else {
        raw
    };
    if raw.is_empty() {
        return SharedType::Opaque {
            source_type: "unknown".to_string(),
        };
    }

    // Check written form first for STL collections/slices so typedef/libstdc++ internals don't obscure them.
    let w_clean = strip_type_qualifiers_and_elaboration(display);
    if !w_clean.ends_with('*') && !w_clean.ends_with('&') {
        if let Some(stl_ty) = try_parse_stl_collection_type(w_clean, display, index) {
            return stl_ty;
        }
    }

    let cleaned = strip_type_qualifiers_and_elaboration(raw);
    if cleaned == "void" {
        return SharedType::Void {
            source_type: Some(display.to_string()),
        };
    }
    if cleaned == "bool" {
        return SharedType::bool_type();
    }
    if let Some(int_ty) = parse_builtin_integer_type(cleaned) {
        return match int_ty {
            SharedType::Integer { bits, signed, .. } => {
                SharedType::integer(bits, signed, Some(display.to_string()))
            }
            other => other,
        };
    }

    // Rvalue / lvalue references (`T &&`, `const T &`, `T &`).
    if let Some(base) = raw.strip_suffix("&&") {
        let base = base.trim();
        let is_const = base.starts_with("const ") || base.ends_with(" const");
        let inner_ty = parse_cpp_type_to_shared(base, base, index);
        return SharedType::Reference {
            referent: Some(Box::new(inner_ty)),
            is_mut: !is_const,
            source_type: Some(display.to_string()),
        };
    }
    if let Some(base) = raw.strip_suffix('&') {
        let base = base.trim();
        let is_const = base.starts_with("const ") || base.ends_with(" const");
        let inner_ty = parse_cpp_type_to_shared(base, base, index);
        return SharedType::Reference {
            referent: Some(Box::new(inner_ty)),
            is_mut: !is_const,
            source_type: Some(display.to_string()),
        };
    }

    // Pointers (`const T *`, `T *const`, `T *__restrict`).
    let ptr_trimmed = raw
        .trim_end_matches("const")
        .trim_end_matches("volatile")
        .trim_end_matches("__restrict")
        .trim_end_matches("restrict")
        .trim();
    if let Some(base) = ptr_trimmed.strip_suffix('*') {
        let base = base.trim();
        let is_const = base.starts_with("const ") || base.ends_with(" const");
        let pointee = if base.is_empty() {
            None
        } else {
            Some(Box::new(parse_cpp_type_to_shared(base, base, index)))
        };
        return SharedType::Pointer {
            pointee,
            is_const,
            source_type: Some(display.to_string()),
        };
    }

    // Fixed-size C arrays (`T[N]` or `T[]`).
    if let Some(lbracket) = cleaned.rfind('[') {
        if cleaned.ends_with(']') {
            let elem_str = cleaned[..lbracket].trim();
            let elem_ty = parse_cpp_type_to_shared(elem_str, elem_str, index);
            return SharedType::Collection {
                element: Box::new(elem_ty),
                kind_tag: "array".to_string(),
                source_type: Some(display.to_string()),
            };
        }
    }

    // STL container check on desugared form too.
    if let Some(stl_ty) = try_parse_stl_collection_type(cleaned, display, index) {
        return stl_ty;
    }

    // Known enum -> underlying integer type.
    if let Some(enum_ty) = index.enums.get(cleaned).or_else(|| {
        let short = cleaned.rsplit("::").next().unwrap_or(cleaned);
        index.enums.get(short)
    }) {
        return match enum_ty {
            SharedType::Integer { bits, signed, .. } => {
                SharedType::integer(*bits, *signed, Some(display.to_string()))
            }
            other => other.clone(),
        };
    }

    // Known record -> `SharedType::Record`.
    if let Some(rec) = index.lookup_record(cleaned) {
        return SharedType::Record {
            id: rec.id.clone(),
            name: rec.qualified_name.clone(),
            source_type: Some(display.to_string()),
        };
    }

    // Elaborated `struct Foo` / `class Bar` even if forward-declared.
    if raw.starts_with("struct ") || raw.starts_with("class ") || raw.starts_with("union ") {
        let name = cleaned.to_string();
        return SharedType::Record {
            id: format!("rec:{name}"),
            name,
            source_type: Some(display.to_string()),
        };
    }

    SharedType::Opaque {
        source_type: display.to_string(),
    }
}

fn try_parse_stl_collection_type(
    cleaned: &str,
    display: &str,
    index: &TuTypeIndex,
) -> Option<SharedType> {
    if matches!(
        cleaned,
        "std::string" | "std::basic_string<char>" | "std::string_view" | "std::basic_string_view<char>"
    ) {
        return Some(SharedType::Collection {
            element: Box::new(SharedType::integer(8, false, Some("uint8_t".into()))),
            kind_tag: "string".to_string(),
            source_type: Some(display.to_string()),
        });
    }
    let (head, args) = extract_template_args(cleaned)?;
    match head {
        "std::span" | "span" if !args.is_empty() => {
            let elem = parse_cpp_type_to_shared(args[0], args[0], index);
            Some(SharedType::Collection {
                element: Box::new(elem),
                kind_tag: "span".to_string(),
                source_type: Some(display.to_string()),
            })
        }
        "std::vector" | "vector" if !args.is_empty() => {
            let elem = parse_cpp_type_to_shared(args[0], args[0], index);
            Some(SharedType::Collection {
                element: Box::new(elem),
                kind_tag: "vector".to_string(),
                source_type: Some(display.to_string()),
            })
        }
        "std::array" | "array" if !args.is_empty() => {
            let elem = parse_cpp_type_to_shared(args[0], args[0], index);
            Some(SharedType::Collection {
                element: Box::new(elem),
                kind_tag: "array".to_string(),
                source_type: Some(display.to_string()),
            })
        }
        "std::map" | "std::unordered_map" | "map" | "unordered_map" if args.len() >= 2 => {
            let key = parse_cpp_type_to_shared(args[0], args[0], index);
            let value = parse_cpp_type_to_shared(args[1], args[1], index);
            Some(SharedType::Map {
                key: Box::new(key),
                value: Box::new(value),
                source_type: Some(display.to_string()),
            })
        }
        "std::set" | "std::unordered_set" | "set" | "unordered_set" if !args.is_empty() => {
            let elem = parse_cpp_type_to_shared(args[0], args[0], index);
            Some(SharedType::Set {
                element: Box::new(elem),
                source_type: Some(display.to_string()),
            })
        }
        _ => None,
    }
}

/// Extract the return type from a Clang function signature string such as
/// `int (int, int) noexcept` or `Box * (size_t) const`.
pub fn parse_return_type_from_signature(
    written_sig: &str,
    desugared_sig: &str,
    index: &TuTypeIndex,
) -> SharedType {
    let w_ret = written_sig
        .find('(')
        .map(|idx| written_sig[..idx].trim())
        .unwrap_or("void");
    let d_ret = desugared_sig
        .find('(')
        .map(|idx| desugared_sig[..idx].trim())
        .unwrap_or(w_ret);
    parse_cpp_type_to_shared(w_ret, d_ret, index)
}

/// Return `true` if a Clang function signature carries an unconditional `noexcept` / `throw()`.
pub fn is_noexcept_signature(sig: &str) -> bool {
    let t = sig.trim();
    t.ends_with(" noexcept")
        || t.ends_with(" noexcept(true)")
        || t.contains(" noexcept(true)")
        || t.ends_with(" throw()")
        || (t.contains(" noexcept") && !t.contains("noexcept(false)"))
}

/// Return `true` if a `SharedType` is a floating-point opaque type.
pub fn is_floating_type(ty: &SharedType) -> bool {
    matches!(
        ty,
        SharedType::Opaque { source_type }
            if matches!(
                strip_type_qualifiers_and_elaboration(source_type),
                "float" | "double" | "long double" | "_Float16" | "__float128"
            )
    )
}

/// Return `true` if converting `from` -> `to` is a potentially value-losing narrowing integer cast.
pub fn is_narrowing_conversion(from: &SharedType, to: &SharedType) -> bool {
    match (from, to) {
        (
            SharedType::Integer {
                bits: fb,
                signed: fs,
                ..
            },
            SharedType::Integer {
                bits: tb,
                signed: ts,
                ..
            },
        ) => {
            if *tb < *fb {
                return true;
            }
            // Same width with signedness flip can lose negative values or high bit.
            if *tb == *fb && *fs != *ts {
                return true;
            }
            // Signed -> larger unsigned loses negative values.
            if *fs && !*ts {
                return true;
            }
            false
        }
        _ => false,
    }
}

/// Pick a `SharedExpr::Convert` rule accepted by `SharedExpr::validate()`.
pub fn convert_rule_for_types(
    from: &SharedType,
    to: &SharedType,
    is_explicit: bool,
) -> &'static str {
    if matches!(to, SharedType::Bool { .. }) {
        return "nonzero";
    }
    if is_narrowing_conversion(from, to) {
        if !is_explicit && matches!(to, SharedType::Integer { signed: true, .. }) {
            return "checked-cast";
        }
        return "congruent-modulo-destination-width";
    }
    "congruent-modulo-destination-width"
}

/// Compute `ExprDomain`, precondition guards (`requires`), and `OutcomeKind` list
/// for a C++ binary operation following C++ signed UB vs unsigned wrap semantics.
pub fn binary_expr_domain_and_outcomes(
    op: &str,
    operand_ty: &SharedType,
    result_ty: &SharedType,
    signed_overflow: OverflowMode,
) -> (ExprDomain, Vec<String>, Vec<OutcomeKind>) {
    match op {
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" => (
            ExprDomain {
                arithmetic: ArithmeticDomain::NonArithmetic,
                ty: SharedType::bool_type(),
                overflow: OverflowMode::NotApplicable,
            },
            Vec::new(),
            vec![OutcomeKind::Normal],
        ),
        "<<" | ">>" => {
            let dom_ty = machine_domain_type(operand_ty, result_ty);
            (
                ExprDomain {
                    arithmetic: ArithmeticDomain::Machine,
                    ty: dom_ty,
                    overflow: OverflowMode::MaskedShift,
                },
                vec!["shift-count-in-range".to_string()],
                vec![OutcomeKind::Normal, OutcomeKind::Ub],
            )
        }
        "&" | "|" | "^" => {
            let dom_ty = machine_domain_type(operand_ty, result_ty);
            (
                ExprDomain {
                    arithmetic: ArithmeticDomain::Machine,
                    ty: dom_ty,
                    overflow: OverflowMode::NotApplicable,
                },
                Vec::new(),
                vec![OutcomeKind::Normal],
            )
        }
        "+" | "-" | "*" => {
            let dom_ty = machine_domain_type(operand_ty, result_ty);
            match &dom_ty {
                SharedType::Integer { signed: true, .. } => {
                    let abnormal = match signed_overflow {
                        OverflowMode::Trap => OutcomeKind::OverflowTrap,
                        OverflowMode::PanicOnOverflow => OutcomeKind::Panic,
                        _ => OutcomeKind::Ub,
                    };
                    let ov = match signed_overflow {
                        OverflowMode::NotApplicable | OverflowMode::MaskedShift => {
                            OverflowMode::Undefined
                        }
                        other => other,
                    };
                    let mut outcomes = vec![OutcomeKind::Normal];
                    let mut requires = Vec::new();
                    if ov != OverflowMode::Modulo2Bits {
                        outcomes.push(abnormal);
                        requires.push("signed-result-representable".to_string());
                    }
                    (
                        ExprDomain {
                            arithmetic: ArithmeticDomain::Machine,
                            ty: dom_ty,
                            overflow: ov,
                        },
                        requires,
                        outcomes,
                    )
                }
                SharedType::Integer { signed: false, .. } => (
                    ExprDomain {
                        arithmetic: ArithmeticDomain::Machine,
                        ty: dom_ty,
                        overflow: OverflowMode::Modulo2Bits,
                    },
                    Vec::new(),
                    vec![OutcomeKind::Normal],
                ),
                // Pointer arithmetic (`ptr + offset` / `ptr - offset`): UB if out of bounds.
                _ => (
                    ExprDomain {
                        arithmetic: ArithmeticDomain::Machine,
                        ty: SharedType::integer(64, false, Some("uintptr_t".into())),
                        overflow: OverflowMode::Undefined,
                    },
                    vec!["pointer-in-bounds".to_string()],
                    vec![OutcomeKind::Normal, OutcomeKind::Ub],
                ),
            }
        }
        "/" | "%" => {
            let dom_ty = machine_domain_type(operand_ty, result_ty);
            let is_signed = matches!(dom_ty, SharedType::Integer { signed: true, .. });
            let mut requires = vec!["divisor-nonzero".to_string()];
            let overflow = if is_signed {
                requires.push("not-signed-min-divided-by-minus-one".to_string());
                match signed_overflow {
                    OverflowMode::Trap => OverflowMode::Trap,
                    OverflowMode::PanicOnOverflow => OverflowMode::PanicOnOverflow,
                    _ => OverflowMode::Undefined,
                }
            } else {
                OverflowMode::NotApplicable
            };
            (
                ExprDomain {
                    arithmetic: ArithmeticDomain::Machine,
                    ty: dom_ty,
                    overflow,
                },
                requires,
                vec![OutcomeKind::Normal, OutcomeKind::Ub],
            )
        }
        _ => (
            ExprDomain {
                arithmetic: ArithmeticDomain::NonArithmetic,
                ty: result_ty.clone(),
                overflow: OverflowMode::NotApplicable,
            },
            Vec::new(),
            vec![OutcomeKind::Normal],
        ),
    }
}

fn machine_domain_type(operand_ty: &SharedType, result_ty: &SharedType) -> SharedType {
    if matches!(result_ty, SharedType::Integer { .. }) {
        result_ty.clone()
    } else if matches!(operand_ty, SharedType::Integer { .. }) {
        operand_ty.clone()
    } else if matches!(result_ty, SharedType::Bool { .. }) {
        SharedType::integer(32, true, Some("int".into()))
    } else {
        SharedType::integer(64, false, Some("uintptr_t".into()))
    }
}

/// Normalize any file path (absolute, relative, or with `.`/`..` segments) into a
/// validated repository-relative POSIX path satisfying `is_normalized_relpath`.
pub fn normalize_rel_path(raw: &str, repo_root: Option<&Path>, fallback_rel: &str) -> String {
    let trimmed = raw.trim();
    if is_normalized_relpath(trimmed) {
        return trimmed.to_string();
    }
    let stripped = if let Some(root) = repo_root {
        let root_str = root.to_string_lossy().replace('\\', "/");
        let root_prefix = format!("{}/", root_str.trim_end_matches('/'));
        let raw_posix = trimmed.replace('\\', "/");
        if let Some(rel) = raw_posix.strip_prefix(&root_prefix) {
            rel.to_string()
        } else {
            raw_posix
        }
    } else {
        trimmed.replace('\\', "/")
    };

    let mut segments: Vec<&str> = Vec::new();
    for seg in stripped.split('/') {
        let seg = seg.trim();
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            segments.pop();
            continue;
        }
        // Strip Windows drive prefix if any.
        let bytes = seg.as_bytes();
        if segments.is_empty()
            && bytes.len() == 2
            && bytes[0].is_ascii_alphabetic()
            && bytes[1] == b':'
        {
            continue;
        }
        segments.push(seg);
    }
    let candidate = segments.join("/");
    if is_normalized_relpath(&candidate) {
        return candidate;
    }
    if is_normalized_relpath(fallback_rel) {
        return fallback_rel.to_string();
    }
    "source.cpp".to_string()
}

/// Convert an `IrSourceSpan` from Clang AST expansion into a validated `contracts_ir::SourceSpan`.
pub fn to_shared_span(
    span: &IrSourceSpan,
    repo_root: Option<&Path>,
    fallback_rel: &str,
) -> SourceSpan {
    let begin_file = normalize_rel_path(&span.begin.file, repo_root, fallback_rel);
    let end_file = normalize_rel_path(&span.end.file, repo_root, fallback_rel);
    let begin = SourceLocation {
        file: begin_file.clone(),
        line: span.begin.line.max(1),
        column: span.begin.column.max(1),
        offset: span.begin.offset,
    };
    let mut end = SourceLocation {
        file: end_file,
        line: span.end.line.max(1),
        column: span.end.column.max(1),
        offset: span.end.offset,
    };
    if begin.file == end.file && end.offset < begin.offset {
        end = begin.clone();
    }
    SourceSpan { begin, end }
}
