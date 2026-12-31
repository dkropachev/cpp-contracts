//! Clang AST JSON (`-ast-dump=json`) body lowerer to native C++ scalar IR v1.
//!
//! Expands Clang JSON's stream-global `LastLocFilename` elision, lowers scalar
//! C++ function definitions into validated `IrFunction` values, refuses partial
//! unsupported bodies (`body: None` + explicit `unsupported_reason`), and
//! propagates `closure_status` across internal call edges.

use contracts_schema::canonical_json_sha256;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::time::Duration;

use crate::error::CppFrontendError;
use crate::ir::identity::{compute_function_ir_fingerprint, ir_implementation_identity};
use crate::ir::schema::{
    validate_ir_function, validate_ir_report, ExtractionStatus, IrCatchHandler, IrCleanupPolicy,
    IrDomain, IrExceptionLifetime, IrExpr, IrFunction, IrPlace, IrProfile, IrReport, IrSourceLoc,
    IrSourceSpan, IrStmt, IrType, IrVariable, IR_SCHEMA_VERSION, IR_SEMANTICS,
};
use crate::native_replay::{run_bounded_command, validate_replay_arguments, FrozenVfsOverlay};

/// Invoke `clang++ -fsyntax-only -Xclang -ast-dump=json` (optionally against a
/// `FrozenVfsOverlay`) and parse the resulting `TranslationUnitDecl` JSON document.
#[allow(clippy::too_many_arguments)]
pub fn dump_clang_ast_json(
    clang_driver: &Path,
    working_dir: &Path,
    source_file: &Path,
    arguments: &[String],
    overlay: Option<&FrozenVfsOverlay<'_>>,
    timeout: Duration,
    max_output_bytes: usize,
) -> Result<Value, CppFrontendError> {
    validate_replay_arguments(arguments)?;
    let mut cmd_args = arguments.to_vec();
    if let Some(ov) = overlay {
        ov.verify_intact()?;
        cmd_args.push("-ivfsoverlay".to_string());
        cmd_args.push(ov.overlay_path().to_string_lossy().into_owned());
    }
    cmd_args.push("-fsyntax-only".to_string());
    cmd_args.push("-Xclang".to_string());
    cmd_args.push("-ast-dump=json".to_string());
    cmd_args.push(source_file.to_string_lossy().into_owned());

    let (raw, _stderr) = run_bounded_command(
        clang_driver,
        &cmd_args,
        working_dir,
        timeout,
        max_output_bytes,
        1024 * 1024,
        "native Clang AST JSON dump",
    )?;
    if let Some(ov) = overlay {
        ov.verify_intact()?;
    }
    let ast: Value = serde_json::from_slice(&raw)?;
    if ast.get("kind").and_then(Value::as_str) != Some("TranslationUnitDecl") {
        return Err(CppFrontendError::Ir(
            "Clang AST JSON output root is not TranslationUnitDecl".to_string(),
        ));
    }
    Ok(ast)
}

/// Expanded source location state tracking Clang JSON's stream-global filename/line elision.
#[derive(Debug, Clone, Default)]
pub struct ExpandedAstLocations {
    /// Map from AST node `id` -> resolved `IrSourceSpan`.
    pub spans: BTreeMap<String, IrSourceSpan>,
}

/// Expand Clang JSON's `LastLocFilename` and `LastLocLine` elision in JSON traversal order.
pub fn expand_ast_json_locations(ast: &Value, default_file: &str) -> ExpandedAstLocations {
    struct State {
        file: String,
        line: u32,
        spans: BTreeMap<String, IrSourceSpan>,
    }

    fn resolve_bare(val: &Value, state: &mut State) -> Option<IrSourceLoc> {
        let obj = val.as_object()?;
        // Handle macro spellingLoc/expansionLoc wrappers cleanly.
        if let Some(exp) = obj.get("expansionLoc") {
            if let Some(sp) = obj.get("spellingLoc") {
                let _ = resolve_bare(sp, state);
            }
            return resolve_bare(exp, state);
        }
        if !obj.contains_key("offset") {
            return None;
        }
        if let Some(f) = obj.get("file").and_then(Value::as_str) {
            state.file = f.to_string();
        }
        if let Some(l) = obj.get("line").and_then(Value::as_u64) {
            state.line = l as u32;
        }
        let col = obj.get("col").and_then(Value::as_u64).unwrap_or(1) as u32;
        let offset = obj.get("offset").and_then(Value::as_u64).unwrap_or(0) as u32;
        Some(IrSourceLoc {
            file: state.file.clone(),
            line: state.line,
            column: col,
            offset,
        })
    }

    fn walk(val: &Value, state: &mut State) {
        if let Some(arr) = val.as_array() {
            for item in arr {
                walk(item, state);
            }
            return;
        }
        let Some(obj) = val.as_object() else {
            return;
        };
        let loc_pt = obj.get("loc").and_then(|v| resolve_bare(v, state));
        let range_span = obj.get("range").and_then(|r| {
            let begin = r.get("begin").and_then(|b| resolve_bare(b, state));
            let end = r.get("end").and_then(|e| resolve_bare(e, state));
            match (begin, end) {
                (Some(b), Some(e)) => Some(IrSourceSpan { begin: b, end: e }),
                (Some(b), None) => Some(IrSourceSpan {
                    begin: b.clone(),
                    end: b,
                }),
                _ => None,
            }
        });
        if let Some(id) = obj.get("id").and_then(Value::as_str) {
            if let Some(span) = range_span.or_else(|| {
                loc_pt.map(|p| IrSourceSpan {
                    begin: p.clone(),
                    end: p,
                })
            }) {
                state.spans.insert(id.to_string(), span);
            }
        }
        for (k, child) in obj {
            if k == "loc" || k == "range" || k == "includedFrom" {
                continue;
            }
            walk(child, state);
        }
    }

    let mut state = State {
        file: default_file.to_string(),
        line: 1,
        spans: BTreeMap::new(),
    };
    walk(ast, &mut state);
    ExpandedAstLocations { spans: state.spans }
}

fn parse_cpp_scalar_type(raw: &str) -> Result<IrType, String> {
    let mut s = raw.trim();
    if s.contains("volatile ") || s.ends_with(" volatile") || s.contains("_Atomic") {
        return Err("volatile/atomic accesses require a memory-model extension".to_string());
    }
    let is_const = s.starts_with("const ");
    if is_const {
        s = s.strip_prefix("const ").unwrap().trim();
    }
    if s.ends_with(" const") {
        s = s.strip_suffix(" const").unwrap().trim();
    }
    if s == "void" {
        return Ok(IrType::Void);
    }
    if s == "bool" {
        return Ok(IrType::bool_type());
    }
    if s == "std::nullptr_t" || s == "nullptr_t" || s == "decltype(nullptr)" {
        return Ok(IrType::Null);
    }
    if let Some(inner) = s.strip_suffix('*') {
        let pointee = parse_cpp_scalar_type(inner.trim())?;
        if !matches!(pointee, IrType::Integer { .. } | IrType::Bool { .. }) {
            return Err("only pointers to scalar objects are implemented".to_string());
        }
        return Ok(IrType::Pointer {
            bits: 64,
            pointee: Box::new(pointee),
        });
    }
    let cpp = if is_const {
        format!("const {s}")
    } else {
        s.to_string()
    };
    match s {
        "signed char" | "char" => Ok(IrType::integer(8, true, cpp)),
        "unsigned char" => Ok(IrType::integer(8, false, cpp)),
        "short" | "short int" | "signed short" | "signed short int" => {
            Ok(IrType::integer(16, true, cpp))
        }
        "unsigned short" | "unsigned short int" => Ok(IrType::integer(16, false, cpp)),
        "int" | "signed" | "signed int" => Ok(IrType::integer(32, true, cpp)),
        "unsigned" | "unsigned int" => Ok(IrType::integer(32, false, cpp)),
        "long" | "long int" | "signed long" | "signed long int" | "long long"
        | "long long int" | "signed long long" | "signed long long int" => {
            Ok(IrType::integer(64, true, cpp))
        }
        "unsigned long" | "unsigned long int" | "unsigned long long"
        | "unsigned long long int" => Ok(IrType::integer(64, false, cpp)),
        _ => Err(format!("type requires an extension: {raw}")),
    }
}

fn node_type_str(node: &Value) -> &str {
    node.get("type")
        .and_then(|t| t.get("desugaredQualType").or_else(|| t.get("qualType")))
        .and_then(Value::as_str)
        .unwrap_or("")
}

fn parse_return_type_from_signature(sig: &str) -> Result<IrType, String> {
    // Signature looks like `int (int, int) noexcept` or `int * (int)`.
    let Some(idx) = sig.find('(') else {
        return Err(format!("malformed function signature `{sig}`"));
    };
    let ret = sig[..idx].trim();
    parse_cpp_scalar_type(ret)
}

fn is_unconditional_noexcept_sig(sig: &str) -> bool {
    let trimmed = sig.trim();
    trimmed.ends_with(" noexcept") || trimmed.ends_with(" noexcept(true)")
}

struct FunctionLowerer<'a> {
    func_id: String,
    default_file: String,
    locations: &'a ExpandedAstLocations,
    fn_id_by_json_id: &'a BTreeMap<String, String>,
    result_type: IrType,
    counter: usize,
    variables: BTreeMap<String, IrVariable>,
    local_ids: BTreeSet<String>,
    dependencies: BTreeSet<String>,
    loop_depth: usize,
}

impl<'a> FunctionLowerer<'a> {
    fn next_id(&mut self) -> String {
        self.counter += 1;
        format!("{}/n{}", self.func_id, self.counter)
    }

    fn span_of(&self, node: &Value) -> IrSourceSpan {
        if let Some(jid) = node.get("id").and_then(Value::as_str) {
            if let Some(sp) = self.locations.spans.get(jid) {
                return sp.clone();
            }
        }
        IrSourceSpan::point(&self.default_file, 1, 1, 0)
    }

    fn guards(operator: &str, ty: &IrType) -> Vec<String> {
        let mut g = Vec::new();
        if matches!(operator, "+" | "-" | "*" | "neg") && ty.is_signed_int() {
            g.push("signed-result-representable".to_string());
        }
        if matches!(operator, "/" | "%") {
            g.push("divisor-nonzero".to_string());
            if ty.is_signed_int() {
                g.push("not-signed-min-divided-by-minus-one".to_string());
            }
        }
        if matches!(operator, "<<" | ">>") {
            g.push("shift-count-in-range".to_string());
        }
        g
    }

    fn get_or_register_var(&mut self, decl: &Value) -> Result<IrVariable, String> {
        if let Some(inner) = decl.get("inner").and_then(Value::as_array) {
            if inner.iter().any(|c| {
                c.get("kind")
                    .and_then(Value::as_str)
                    .is_some_and(|k| k.ends_with("Attr"))
            }) {
                return Err(
                    "variable/parameter attribute requires an explicit semantic rule".to_string(),
                );
            }
        }
        let jid = decl
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| "variable decl missing json id".to_string())?;
        if let Some(existing) = self.variables.get(jid) {
            return Ok(existing.clone());
        }
        let ty = parse_cpp_scalar_type(node_type_str(decl))?;
        let name = decl
            .get("name")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let var = IrVariable {
            id: format!("{}/v{}", self.func_id, self.variables.len()),
            name,
            ty,
            source: self.span_of(decl),
        };
        self.variables.insert(jid.to_string(), var.clone());
        Ok(var)
    }

    fn convert(&mut self, node: &Value, value: IrExpr, target_ty: &IrType) -> Result<IrExpr, String> {
        if value.ty() == target_ty {
            return Ok(value);
        }
        let rule = match (value.ty(), target_ty) {
            (IrType::Integer { .. } | IrType::Bool { .. }, IrType::Bool { .. }) => "nonzero",
            (IrType::Integer { .. } | IrType::Bool { .. }, IrType::Integer { .. }) => {
                "congruent-modulo-destination-width"
            }
            (IrType::Pointer { .. } | IrType::Null, IrType::Bool { .. }) => "nonnull",
            (IrType::Null, IrType::Pointer { .. }) => "null-pointer",
            (IrType::Pointer { .. }, IrType::Pointer { .. }) if value.ty() == target_ty => {
                return Ok(value);
            }
            _ => return Err("conversion requires an extension".to_string()),
        };
        Ok(IrExpr::Convert {
            id: self.next_id(),
            source: self.span_of(node),
            ty: target_ty.clone(),
            value: Box::new(value),
            rule: rule.to_string(),
        })
    }

    fn lower_discarded(&mut self, node: &Value) -> Result<IrExpr, String> {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let ty = parse_cpp_scalar_type(node_type_str(node))?;

        if kind == "ParenExpr"
            || (matches!(kind, "CXXStaticCastExpr" | "CStyleCastExpr") && ty == IrType::Void)
        {
            if inner.len() != 1 {
                return Err("discarded expression has no unique operand".to_string());
            }
            return self.lower_discarded(&inner[0]);
        }
        if kind == "ImplicitCastExpr"
            && node.get("castKind").and_then(Value::as_str) == Some("ToVoid")
        {
            if inner.len() != 1 {
                return Err("ToVoid cast missing operand".to_string());
            }
            return self.lower_discarded(&inner[0]);
        }
        if kind == "DeclRefExpr"
            || (kind == "UnaryOperator"
                && node.get("opcode").and_then(Value::as_str) == Some("*"))
        {
            let place = self.lower_place(node)?;
            return Ok(IrExpr::Discard {
                id: self.next_id(),
                source: self.span_of(node),
                ty: IrType::Void,
                place: Some(Box::new(place)),
                expression: None,
            });
        }
        if kind == "BinaryOperator"
            && node.get("opcode").and_then(Value::as_str) == Some(",")
            && inner.len() == 2
        {
            let left = self.lower_discarded(&inner[0])?;
            let right = self.lower_discarded(&inner[1])?;
            let dom = IrDomain::for_type(left.ty());
            return Ok(IrExpr::Binary {
                id: self.next_id(),
                source: self.span_of(node),
                ty: IrType::Void,
                operator: ",".to_string(),
                left: Box::new(left),
                right: Box::new(right),
                domain: dom,
                requires: Vec::new(),
                evaluation: "left-before-right".to_string(),
            });
        }
        if kind == "ConditionalOperator" && inner.len() == 3 {
            let cond = self.lower_expr(&inner[0])?;
            let then_e = self.lower_discarded(&inner[1])?;
            let else_e = self.lower_discarded(&inner[2])?;
            return Ok(IrExpr::Conditional {
                id: self.next_id(),
                source: self.span_of(node),
                ty: IrType::Void,
                condition: Box::new(cond),
                then_expr: Box::new(then_e),
                else_expr: Box::new(else_e),
            });
        }
        let expr = self.lower_expr(node)?;
        Ok(IrExpr::Discard {
            id: self.next_id(),
            source: self.span_of(node),
            ty: IrType::Void,
            place: None,
            expression: Some(Box::new(expr)),
        })
    }

    fn lower_place(&mut self, node: &Value) -> Result<IrPlace, String> {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let ty = parse_cpp_scalar_type(node_type_str(node))?;

        match kind {
            "ParenExpr" => {
                if inner.len() != 1 {
                    return Err("parenthesized place missing operand".to_string());
                }
                self.lower_place(&inner[0])
            }
            "ImplicitCastExpr" => {
                let ck = node.get("castKind").and_then(Value::as_str).unwrap_or("");
                if ck == "NoOp" && inner.len() == 1 {
                    self.lower_place(&inner[0])
                } else {
                    Err(format!("cast lvalue `{ck}` requires an aliasing extension"))
                }
            }
            "CXXStaticCastExpr" | "CStyleCastExpr" => {
                Err("cast lvalue requires a reference/aliasing extension".to_string())
            }
            "DeclRefExpr" => {
                let rd = node
                    .get("referencedDecl")
                    .ok_or_else(|| "DeclRefExpr missing referencedDecl".to_string())?;
                let rk = rd.get("kind").and_then(Value::as_str).unwrap_or("");
                if !matches!(rk, "ParmVarDecl" | "VarDecl") {
                    return Err("only local scalar references are implemented".to_string());
                }
                let r_jid = rd
                    .get("id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "referencedDecl missing id".to_string())?;
                let Some(var) = self.variables.get(r_jid) else {
                    return Err("global/static state requires a storage extension".to_string());
                };
                if !self.local_ids.contains(&var.id) {
                    return Err("global/static state requires a storage extension".to_string());
                }
                let variable = var.id.clone();
                Ok(IrPlace::Variable {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    variable,
                })
            }
            "UnaryOperator" if node.get("opcode").and_then(Value::as_str) == Some("*") => {
                if inner.len() != 1 {
                    return Err("dereference missing operand".to_string());
                }
                let ptr = self.lower_expr(&inner[0])?;
                Ok(IrPlace::Deref {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    pointer: Box::new(ptr),
                    requires: vec![
                        "nonnull".to_string(),
                        "storage-valid".to_string(),
                        "type-compatible".to_string(),
                    ],
                })
            }
            _ => Err(format!("place requires an extension: {kind}")),
        }
    }

    // Only for freshly lowered operands. We checked both children before emitting
    // a pure-operands binary. Imported IR has no such guarantee.
    fn operand_is_effectful(expr: &IrExpr) -> bool {
        match expr {
            IrExpr::Binary { evaluation, .. } if evaluation == "pure-operands" => false,
            _ => expr.is_effectful(),
        }
    }

    fn lower_expr(&mut self, node: &Value) -> Result<IrExpr, String> {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let ty = parse_cpp_scalar_type(node_type_str(node))?;

        match kind {
            "ParenExpr" => {
                if inner.len() != 1 {
                    return Err("ParenExpr missing operand".to_string());
                }
                self.lower_expr(&inner[0])
            }
            "ImplicitCastExpr" | "CXXStaticCastExpr" | "CStyleCastExpr" => {
                if matches!(kind, "CXXStaticCastExpr" | "CStyleCastExpr") && ty == IrType::Void {
                    return self.lower_discarded(node);
                }
                let ck = node.get("castKind").and_then(Value::as_str).unwrap_or("");
                if matches!(ck, "LValueBitCast" | "BitCast") {
                    return Err("cast aliasing requires a reference/aliasing extension".to_string());
                }
                if inner.len() != 1 {
                    return Err(format!("{kind} has no unique operand"));
                }
                if ck == "LValueToRValue" {
                    let place = self.lower_place(&inner[0])?;
                    let load = IrExpr::Load {
                        id: self.next_id(),
                        source: self.span_of(node),
                        ty: place.ty().clone(),
                        place: Box::new(place),
                        requires: vec!["object-alive".to_string(), "initialized".to_string()],
                    };
                    return self.convert(node, load, &ty);
                }
                if ck == "NullToPointer" {
                    let sub = self.lower_expr(&inner[0])?;
                    return Ok(IrExpr::Convert {
                        id: self.next_id(),
                        source: self.span_of(node),
                        ty,
                        value: Box::new(sub),
                        rule: "null-pointer".to_string(),
                    });
                }
                if ck == "NoOp" {
                    let sub = self.lower_expr(&inner[0])?;
                    return self.convert(node, sub, &ty);
                }
                let sub = self.lower_expr(&inner[0])?;
                self.convert(node, sub, &ty)
            }
            "IntegerLiteral" => {
                let raw = node
                    .get("value")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "IntegerLiteral missing value".to_string())?;
                let val: i128 = raw
                    .parse()
                    .map_err(|_| format!("invalid integer literal `{raw}`"))?;
                Ok(IrExpr::Literal {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    value: Some(val),
                })
            }
            "CharacterLiteral" => {
                let val = node
                    .get("value")
                    .and_then(Value::as_i64)
                    .ok_or_else(|| "CharacterLiteral missing integer value".to_string())?;
                Ok(IrExpr::Literal {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    value: Some(val as i128),
                })
            }
            "CXXBoolLiteralExpr" => {
                let b = node
                    .get("value")
                    .and_then(Value::as_bool)
                    .ok_or_else(|| "CXXBoolLiteralExpr missing bool value".to_string())?;
                Ok(IrExpr::Literal {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::bool_type(),
                    value: Some(if b { 1 } else { 0 }),
                })
            }
            "CXXNullPtrLiteralExpr" => Ok(IrExpr::Literal {
                id: self.next_id(),
                source: self.span_of(node),
                ty: IrType::Null,
                value: None,
            }),
            "ImplicitValueInitExpr" => {
                let val = match &ty {
                    IrType::Null | IrType::Pointer { .. } => None,
                    _ => Some(0),
                };
                Ok(IrExpr::Literal {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    value: val,
                })
            }
            "DeclRefExpr" => {
                let place = self.lower_place(node)?;
                Ok(IrExpr::Load {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    place: Box::new(place),
                    requires: vec!["object-alive".to_string(), "initialized".to_string()],
                })
            }
            "UnaryOperator" => {
                let op = node
                    .get("opcode")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "UnaryOperator missing opcode".to_string())?;
                if inner.len() != 1 {
                    return Err("UnaryOperator missing operand".to_string());
                }
                if op == "&" {
                    let place = self.lower_place(&inner[0])?;
                    return Ok(IrExpr::Address {
                        id: self.next_id(),
                        source: self.span_of(node),
                        ty,
                        place: Box::new(place),
                    });
                }
                if op == "*" {
                    let place = self.lower_place(node)?;
                    return Ok(IrExpr::Load {
                        id: self.next_id(),
                        source: self.span_of(node),
                        ty,
                        place: Box::new(place),
                        requires: vec!["object-alive".to_string(), "initialized".to_string()],
                    });
                }
                if !matches!(op, "+" | "-" | "~" | "!") {
                    return Err(format!("unary operator requires an extension: {op}"));
                }
                let operand = self.lower_expr(&inner[0])?;
                let dom = IrDomain::for_type(operand.ty());
                let guards = Self::guards(if op == "-" { "neg" } else { op }, operand.ty());
                Ok(IrExpr::Unary {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    operator: op.to_string(),
                    operand: Box::new(operand),
                    domain: dom,
                    requires: guards,
                })
            }
            "BinaryOperator" | "CompoundAssignOperator" => {
                let op = node
                    .get("opcode")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "BinaryOperator missing opcode".to_string())?;
                if inner.len() != 2 {
                    return Err("BinaryOperator requires 2 operands".to_string());
                }
                if matches!(
                    op,
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
                ) {
                    let value = self.lower_expr(&inner[1])?;
                    let target = self.lower_place(&inner[0])?;
                    if op != "="
                        && (target.ty() != value.ty()
                            || !matches!(target.ty(), IrType::Integer { .. }))
                    {
                        return Err(
                            "compound assignment with promotion requires an extension".to_string(),
                        );
                    }
                    let target_ty = target.ty().clone();
                    let value = self.convert(node, value, &target_ty)?;
                    let dom = IrDomain::for_type(&target_ty);
                    let base_op = &op[..op.len() - 1];
                    let guards = Self::guards(base_op, &target_ty);
                    return Ok(IrExpr::Assign {
                        id: self.next_id(),
                        source: self.span_of(node),
                        ty,
                        place: Box::new(target),
                        value: Box::new(value),
                        operator: op.to_string(),
                        domain: dom,
                        requires: guards,
                        evaluation: "right-before-left".to_string(),
                    });
                }
                let left = if op == "," {
                    self.lower_discarded(&inner[0])?
                } else {
                    self.lower_expr(&inner[0])?
                };
                let right = self.lower_expr(&inner[1])?;
                if !matches!(
                    op,
                    "+" | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "<<"
                        | ">>"
                        | "&"
                        | "|"
                        | "^"
                        | "=="
                        | "!="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                        | "&&"
                        | "||"
                        | ","
                ) {
                    return Err(format!("binary operator requires an extension: {op}"));
                }
                if !matches!(op, "&&" | "||" | ",")
                    && (Self::operand_is_effectful(&left) || Self::operand_is_effectful(&right))
                {
                    return Err(
                        "unsequenced effectful operands require an evaluation-order extension"
                            .to_string(),
                    );
                }
                if (matches!(left.ty(), IrType::Pointer { .. } | IrType::Null)
                    || matches!(right.ty(), IrType::Pointer { .. } | IrType::Null))
                    && !matches!(op, "==" | "!=" | "&&" | "||" | ",")
                {
                    return Err(
                        "pointer arithmetic/ordering requires an array provenance extension"
                            .to_string(),
                    );
                }
                let dom = IrDomain::for_type(left.ty());
                let guards = Self::guards(op, left.ty());
                let evaluation = if matches!(op, "&&" | "||") {
                    "short-circuit"
                } else if op == "," {
                    "left-before-right"
                } else {
                    "pure-operands"
                }
                .to_string();
                Ok(IrExpr::Binary {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    operator: op.to_string(),
                    left: Box::new(left),
                    right: Box::new(right),
                    domain: dom,
                    requires: guards,
                    evaluation,
                })
            }
            "ConditionalOperator" => {
                if inner.len() != 3 {
                    return Err("ConditionalOperator requires 3 operands".to_string());
                }
                let cond = self.lower_expr(&inner[0])?;
                let then_e = self.lower_expr(&inner[1])?;
                let else_e = self.lower_expr(&inner[2])?;
                Ok(IrExpr::Conditional {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    condition: Box::new(cond),
                    then_expr: Box::new(then_e),
                    else_expr: Box::new(else_e),
                })
            }
            "CallExpr" => {
                if inner.is_empty() {
                    return Err("CallExpr missing callee".to_string());
                }
                // Unwrap ImplicitCastExpr(FunctionToPointerDecay) -> DeclRefExpr
                let mut callee_node = &inner[0];
                if callee_node.get("kind").and_then(Value::as_str) == Some("ImplicitCastExpr") {
                    if let Some(first) = callee_node
                        .get("inner")
                        .and_then(Value::as_array)
                        .and_then(|a| a.first())
                    {
                        callee_node = first;
                    }
                }
                if callee_node.get("kind").and_then(Value::as_str) != Some("DeclRefExpr") {
                    return Err("indirect/member/constructor call requires an extension".to_string());
                }
                let rd = callee_node
                    .get("referencedDecl")
                    .ok_or_else(|| "call callee missing referencedDecl".to_string())?;
                if rd.get("kind").and_then(Value::as_str) != Some("FunctionDecl") {
                    return Err("indirect/member/constructor call requires an extension".to_string());
                }
                let callee_jid = rd
                    .get("id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "callee referencedDecl missing id".to_string())?;
                let target_id = self
                    .fn_id_by_json_id
                    .get(callee_jid)
                    .cloned()
                    .unwrap_or_else(|| {
                        let name = rd.get("name").and_then(Value::as_str).unwrap_or("unknown");
                        format!("external:{name}")
                    });
                self.dependencies.insert(target_id.clone());

                let mut arguments = Vec::with_capacity(inner.len() - 1);
                for arg_node in &inner[1..] {
                    arguments.push(self.lower_expr(arg_node)?);
                }
                if arguments.len() > 1 && arguments.iter().any(IrExpr::is_effectful) {
                    return Err(
                        "indeterminately sequenced effectful call arguments require an extension"
                            .to_string(),
                    );
                }
                Ok(IrExpr::Call {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty,
                    target: target_id,
                    arguments,
                    outcomes: vec![
                        "normal".to_string(),
                        "exception".to_string(),
                        "terminate".to_string(),
                        "undefined".to_string(),
                        "incomplete".to_string(),
                    ],
                    evaluation: "pure-arguments".to_string(),
                })
            }
            "CXXNewExpr" => {
                if node.get("isArray").and_then(Value::as_bool) == Some(true)
                    || node.get("initStyle").and_then(Value::as_str) == Some("list")
                    || inner.len() > 1
                {
                    return Err("placement/array/list allocation requires an extension".to_string());
                }
                let IrType::Pointer { ref pointee, .. } = ty else {
                    return Err("non-scalar allocation requires a lifetime extension".to_string());
                };
                let init = if let Some(child) = inner.first() {
                    let e = self.lower_expr(child)?;
                    Some(Box::new(self.convert(node, e, pointee)?))
                } else {
                    None
                };
                if init.is_none()
                    && matches!(
                        pointee.as_ref(),
                        IrType::Integer {
                            signed: false,
                            bits: 8,
                            ..
                        }
                    )
                {
                    return Err(
                        "uninitialized-friendly byte propagation requires an extension".to_string(),
                    );
                }
                Ok(IrExpr::Allocate {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: ty.clone(),
                    initializer: init,
                    allocated_type: (**pointee).clone(),
                    outcomes: vec!["normal".to_string(), "std::bad_alloc".to_string()],
                    allocation_kind: "scalar-new".to_string(),
                })
            }
            "CXXDeleteExpr" => {
                if node.get("isArray").and_then(Value::as_bool) == Some(true) || inner.len() != 1 {
                    return Err("array delete requires an extension".to_string());
                }
                let ptr = self.lower_expr(&inner[0])?;
                Ok(IrExpr::Deallocate {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    pointer: Box::new(ptr),
                    requires: vec![
                        "null-or-live-scalar-new-base".to_string(),
                        "matching-allocation-kind".to_string(),
                    ],
                    allocation_kind: "scalar-new".to_string(),
                })
            }
            "CXXThrowExpr" => {
                if inner.len() != 1 {
                    return Err("rethrow requires an active-exception extension".to_string());
                }
                let val = self.lower_expr(&inner[0])?;
                if !val.ty().is_integral() {
                    return Err("only scalar exception objects are implemented".to_string());
                }
                let exc_ty = val.ty().clone();
                Ok(IrExpr::Throw {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    value: Box::new(val),
                    exception_type: exc_ty,
                    outcomes: vec![
                        "exception".to_string(),
                        "terminate-on-exception-storage-failure".to_string(),
                    ],
                    lifetime: IrExceptionLifetime::scalar_default(),
                })
            }
            _ => Err(format!("expression requires an extension: {kind}")),
        }
    }

    fn lower_var_decl(&mut self, decl: &Value) -> Result<IrStmt, String> {
        if decl.get("tls").is_some()
            || matches!(
                decl.get("storageClass").and_then(Value::as_str),
                Some("static" | "extern")
            )
        {
            return Err("static/thread/extern local storage requires an extension".to_string());
        }
        let var = self.get_or_register_var(decl)?;
        self.local_ids.insert(var.id.clone());
        let inner = decl
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if inner.len() > 1 {
            return Err("declaration initializer requires an extension".to_string());
        }
        let init = if let Some(expr_node) = inner.first() {
            let e = self.lower_expr(expr_node)?;
            Some(self.convert(decl, e, &var.ty)?)
        } else {
            None
        };
        if init.is_none()
            && matches!(
                var.ty,
                IrType::Integer {
                    signed: false,
                    bits: 8,
                    ..
                }
            )
        {
            return Err("uninitialized-friendly byte propagation requires an extension".to_string());
        }
        Ok(IrStmt::Declare {
            id: self.next_id(),
            source: self.span_of(decl),
            ty: IrType::Void,
            variable: var,
            initializer: init,
        })
    }

    fn lower_substmt(&mut self, node: &Value) -> Result<IrStmt, String> {
        if node.get("kind").and_then(Value::as_str) == Some("CompoundStmt") {
            return self.lower_stmt(node);
        }
        let inner_stmt = self.lower_stmt(node)?;
        Ok(IrStmt::Scope {
            id: self.next_id(),
            source: self.span_of(node),
            ty: IrType::Void,
            statements: vec![inner_stmt],
            cleanup: IrCleanupPolicy::scalar_default(),
        })
    }

    fn lower_stmt(&mut self, node: &Value) -> Result<IrStmt, String> {
        let kind = node.get("kind").and_then(Value::as_str).unwrap_or("");
        let inner = node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        match kind {
            "CompoundStmt" => {
                let mut stmts = Vec::with_capacity(inner.len());
                for child in inner {
                    stmts.push(self.lower_stmt(child)?);
                }
                Ok(IrStmt::Scope {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    statements: stmts,
                    cleanup: IrCleanupPolicy::scalar_default(),
                })
            }
            "DeclStmt" => {
                let mut decls = Vec::with_capacity(inner.len());
                for child in inner {
                    if child.get("kind").and_then(Value::as_str) != Some("VarDecl") {
                        return Err(format!(
                            "local declaration requires an extension: {:?}",
                            child.get("kind")
                        ));
                    }
                    decls.push(self.lower_var_decl(child)?);
                }
                if decls.len() == 1 {
                    Ok(decls.pop().unwrap())
                } else {
                    Ok(IrStmt::DeclGroup {
                        declarations: decls,
                    })
                }
            }
            "ReturnStmt" => {
                let val = if let Some(expr_node) = inner.first() {
                    let e = self.lower_expr(expr_node)?;
                    let rt = self.result_type.clone();
                    Some(self.convert(node, e, &rt)?)
                } else {
                    None
                };
                Ok(IrStmt::Return {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    value: val,
                })
            }
            "IfStmt" => {
                if node.get("hasInit").and_then(Value::as_bool) == Some(true)
                    || node.get("hasVar").and_then(Value::as_bool) == Some(true)
                    || !(inner.len() == 2 || inner.len() == 3)
                {
                    return Err("if initializer/condition declaration requires an extension".to_string());
                }
                let cond = self.lower_expr(&inner[0])?;
                let then_b = self.lower_substmt(&inner[1])?;
                let else_b = if inner.len() == 3 {
                    Some(Box::new(self.lower_substmt(&inner[2])?))
                } else {
                    None
                };
                Ok(IrStmt::If {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    condition: cond,
                    then_branch: Box::new(then_b),
                    else_branch: else_b,
                })
            }
            "WhileStmt" => {
                if node.get("hasVar").and_then(Value::as_bool) == Some(true) || inner.len() != 2 {
                    return Err("while condition declaration requires an extension".to_string());
                }
                let cond = self.lower_expr(&inner[0])?;
                self.loop_depth += 1;
                let body_res = self.lower_substmt(&inner[1]);
                self.loop_depth -= 1;
                let body = body_res?;
                Ok(IrStmt::While {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    condition: cond,
                    body: Box::new(body),
                })
            }
            "BreakStmt" => {
                if self.loop_depth == 0 {
                    return Err("break has no represented loop".to_string());
                }
                Ok(IrStmt::Break {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                })
            }
            "ContinueStmt" => {
                if self.loop_depth == 0 {
                    return Err("continue has no represented loop".to_string());
                }
                Ok(IrStmt::Continue {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                })
            }
            "CXXTryStmt" => {
                if inner.len() < 2 {
                    return Err("CXXTryStmt missing body or catch handler".to_string());
                }
                let body = self.lower_stmt(&inner[0])?;
                let mut handlers = Vec::with_capacity(inner.len() - 1);
                for h_node in &inner[1..] {
                    if h_node.get("kind").and_then(Value::as_str) != Some("CXXCatchStmt") {
                        return Err("unexpected non-catch handler in CXXTryStmt".to_string());
                    }
                    let h_inner = h_node
                        .get("inner")
                        .and_then(Value::as_array)
                        .map(Vec::as_slice)
                        .unwrap_or(&[]);
                    let (var, exc_ty, body_node) = match h_inner {
                        [only_body] => (None, None, only_body),
                        [decl, body_n] if decl.get("kind").is_none() => (None, None, body_n),
                        [decl, body_n] => {
                            let v = self.get_or_register_var(decl)?;
                            self.local_ids.insert(v.id.clone());
                            if !v.ty.is_integral() {
                                return Err("only scalar catch by value is implemented".to_string());
                            }
                            let et = v.ty.clone();
                            (Some(v), Some(et), body_n)
                        }
                        _ => return Err("unexpected CXXCatchStmt shape".to_string()),
                    };
                    let h_body = self.lower_stmt(body_node)?;
                    handlers.push(IrCatchHandler {
                        id: self.next_id(),
                        source: self.span_of(h_node),
                        ty: IrType::Void,
                        variable: var,
                        exception_type: exc_ty,
                        body: Box::new(h_body),
                    });
                }
                Ok(IrStmt::Try {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    body: Box::new(body),
                    handlers,
                })
            }
            "NullStmt" => Ok(IrStmt::Nop {
                id: self.next_id(),
                source: self.span_of(node),
                ty: IrType::Void,
            }),
            _ if kind.ends_with("Stmt") => {
                Err(format!("statement requires a control-flow extension: {kind}"))
            }
            _ => {
                let expr = self.lower_discarded(node)?;
                Ok(IrStmt::Evaluate {
                    id: self.next_id(),
                    source: self.span_of(node),
                    ty: IrType::Void,
                    expression: expr,
                })
            }
        }
    }
}

struct CollectedFn<'a> {
    json_id: String,
    canonical_id: String,
    qualified_name: String,
    mangled: String,
    signature: String,
    node: &'a Value,
}

/// Single-pass traversal that tracks Clang JSON's stream-global `(file, line)`
/// elision across the full TU while only indexing `IrSourceSpan` entries for
/// non-implicit `FunctionDecl` nodes matching `source_file` (avoiding indexing
/// entire included header bodies before file filtering).
fn collect_target_functions_and_locations<'a>(
    ast: &'a Value,
    source_file: &str,
) -> Result<(ExpandedAstLocations, Vec<CollectedFn<'a>>), CppFrontendError> {
    struct WalkCtx<'s, 'a> {
        source_file: &'s str,
        file: String,
        line: u32,
        spans: BTreeMap<String, IrSourceSpan>,
        collected: Vec<CollectedFn<'a>>,
    }

    fn advance_bare(val: &Value, ctx: &mut WalkCtx<'_, '_>) {
        let Some(obj) = val.as_object() else {
            return;
        };
        if let Some(exp) = obj.get("expansionLoc") {
            if let Some(sp) = obj.get("spellingLoc") {
                advance_bare(sp, ctx);
            }
            advance_bare(exp, ctx);
            return;
        }
        if !obj.contains_key("offset") {
            return;
        }
        if let Some(f) = obj.get("file").and_then(Value::as_str) {
            if ctx.file != f {
                ctx.file.clear();
                ctx.file.push_str(f);
            }
        }
        if let Some(l) = obj.get("line").and_then(Value::as_u64) {
            ctx.line = l as u32;
        }
    }

    fn resolve_bare(val: &Value, ctx: &mut WalkCtx<'_, '_>) -> Option<IrSourceLoc> {
        let obj = val.as_object()?;
        if let Some(exp) = obj.get("expansionLoc") {
            if let Some(sp) = obj.get("spellingLoc") {
                advance_bare(sp, ctx);
            }
            return resolve_bare(exp, ctx);
        }
        if !obj.contains_key("offset") {
            return None;
        }
        if let Some(f) = obj.get("file").and_then(Value::as_str) {
            if ctx.file != f {
                ctx.file.clear();
                ctx.file.push_str(f);
            }
        }
        if let Some(l) = obj.get("line").and_then(Value::as_u64) {
            ctx.line = l as u32;
        }
        let col = obj.get("col").and_then(Value::as_u64).unwrap_or(1) as u32;
        let offset = obj.get("offset").and_then(Value::as_u64).unwrap_or(0) as u32;
        Some(IrSourceLoc {
            file: ctx.file.clone(),
            line: ctx.line,
            column: col,
            offset,
        })
    }

    fn resolve_node_span(
        obj: &serde_json::Map<String, Value>,
        ctx: &mut WalkCtx<'_, '_>,
    ) -> Option<IrSourceSpan> {
        let loc_pt = obj.get("loc").and_then(|v| resolve_bare(v, ctx));
        let range_span = obj.get("range").and_then(|r| {
            let begin = r.get("begin").and_then(|b| resolve_bare(b, ctx));
            let end = r.get("end").and_then(|e| resolve_bare(e, ctx));
            match (begin, end) {
                (Some(b), Some(e)) => Some(IrSourceSpan { begin: b, end: e }),
                (Some(b), None) => Some(IrSourceSpan {
                    begin: b.clone(),
                    end: b,
                }),
                _ => None,
            }
        });
        range_span.or_else(|| {
            loc_pt.map(|p| IrSourceSpan {
                begin: p.clone(),
                end: p,
            })
        })
    }

    fn advance_node_locs(obj: &serde_json::Map<String, Value>, ctx: &mut WalkCtx<'_, '_>) {
        if let Some(v) = obj.get("loc") {
            advance_bare(v, ctx);
        }
        if let Some(r) = obj.get("range") {
            if let Some(b) = r.get("begin") {
                advance_bare(b, ctx);
            }
            if let Some(e) = r.get("end") {
                advance_bare(e, ctx);
            }
        }
    }

    fn walk<'s, 'a>(
        val: &'a Value,
        ns: &mut Vec<String>,
        record_spans: bool,
        collect_decls: bool,
        ctx: &mut WalkCtx<'s, 'a>,
    ) -> Result<(), CppFrontendError> {
        if let Some(arr) = val.as_array() {
            for item in arr {
                walk(item, ns, record_spans, collect_decls, ctx)?;
            }
            return Ok(());
        }
        let Some(obj) = val.as_object() else {
            return Ok(());
        };

        let kind = obj.get("kind").and_then(Value::as_str).unwrap_or("");

        if collect_decls && kind == "FunctionDecl" {
            let span = resolve_node_span(obj, ctx);
            let is_implicit = obj.get("isImplicit").and_then(Value::as_bool) == Some(true);
            let file_matches = span
                .as_ref()
                .is_some_and(|sp| sp.begin.file == ctx.source_file);
            let keep = !is_implicit && (file_matches || ctx.source_file.is_empty());

            let child_record = record_spans || keep;
            if child_record {
                if let (Some(id), Some(sp)) = (obj.get("id").and_then(Value::as_str), span) {
                    ctx.spans.insert(id.to_string(), sp);
                }
            }
            if keep {
                let name = obj.get("name").and_then(Value::as_str).unwrap_or("");
                if !name.is_empty() {
                    let jid = obj
                        .get("id")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string();
                    let qualified_name = if ns.is_empty() {
                        name.to_string()
                    } else {
                        format!("{}::{name}", ns.join("::"))
                    };
                    let mangled = obj
                        .get("mangledName")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string();
                    let signature = node_type_str(val).to_string();
                    let key_hash = canonical_json_sha256(&(&qualified_name, &mangled, &signature))?;
                    let canonical_id = format!("clang:{key_hash}");
                    ctx.collected.push(CollectedFn {
                        json_id: jid,
                        canonical_id,
                        qualified_name,
                        mangled,
                        signature,
                        node: val,
                    });
                }
            }
            for (k, child) in obj {
                if k == "loc" || k == "range" || k == "includedFrom" {
                    continue;
                }
                walk(child, ns, child_record, false, ctx)?;
            }
            return Ok(());
        }

        if record_spans {
            if let (Some(id), Some(sp)) = (
                obj.get("id").and_then(Value::as_str),
                resolve_node_span(obj, ctx),
            ) {
                ctx.spans.insert(id.to_string(), sp);
            }
        } else {
            advance_node_locs(obj, ctx);
        }

        if collect_decls && kind == "NamespaceDecl" {
            let pushed = match obj.get("name").and_then(Value::as_str) {
                Some(name) if !name.is_empty() => {
                    ns.push(name.to_string());
                    true
                }
                _ => false,
            };
            for (k, child) in obj {
                if k == "loc" || k == "range" || k == "includedFrom" {
                    continue;
                }
                walk(child, ns, record_spans, k == "inner", ctx)?;
            }
            if pushed {
                ns.pop();
            }
            return Ok(());
        }

        for (k, child) in obj {
            if k == "loc" || k == "range" || k == "includedFrom" {
                continue;
            }
            let next_collect = collect_decls && k == "inner";
            walk(child, ns, record_spans, next_collect, ctx)?;
        }
        Ok(())
    }

    let mut ctx = WalkCtx {
        source_file,
        file: source_file.to_string(),
        line: 1,
        spans: BTreeMap::new(),
        collected: Vec::new(),
    };
    let mut ns = Vec::new();
    walk(ast, &mut ns, false, true, &mut ctx)?;
    Ok((ExpandedAstLocations { spans: ctx.spans }, ctx.collected))
}

/// Lower all non-implicit `FunctionDecl` entries belonging to `source_file` in a
/// Clang `-ast-dump=json` `TranslationUnitDecl` into validated scalar `IrFunction`s,
/// with full call-graph `closure_status` propagation.
pub fn lower_clang_ast_json(
    ast: &Value,
    source_file: &str,
) -> Result<Vec<IrFunction>, CppFrontendError> {
    let functions = lower_functions(ast, source_file)?;
    for function in &functions {
        validate_ir_function(function)?;
    }
    Ok(functions)
}

// Each caller validates the result, either directly or as part of a complete report.
fn lower_functions(ast: &Value, source_file: &str) -> Result<Vec<IrFunction>, CppFrontendError> {
    if ast.get("kind").and_then(Value::as_str) != Some("TranslationUnitDecl") {
        return Err(CppFrontendError::Ir(
            "lower_clang_ast_json expects a TranslationUnitDecl JSON root".to_string(),
        ));
    }
    let (locations, collected) = collect_target_functions_and_locations(ast, source_file)?;

    let mut fn_id_by_json_id: BTreeMap<String, String> = BTreeMap::new();
    for cf in &collected {
        fn_id_by_json_id.insert(cf.json_id.clone(), cf.canonical_id.clone());
    }

    // Deduplicate redeclarations (preferring definitions over declarations).
    let mut lowered_map: BTreeMap<String, IrFunction> = BTreeMap::new();
    for cf in &collected {
        let inner = cf
            .node
            .get("inner")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let body_node = inner
            .iter()
            .find(|c| c.get("kind").and_then(Value::as_str) == Some("CompoundStmt"));
        let param_nodes: Vec<&Value> = inner
            .iter()
            .filter(|c| c.get("kind").and_then(Value::as_str) == Some("ParmVarDecl"))
            .collect();

        let usr = if cf.mangled.is_empty() {
            format!("c:@F@{}", cf.qualified_name)
        } else {
            format!("c:@F@{}", cf.mangled)
        };
        let noexcept = is_unconditional_noexcept_sig(&cf.signature);

        if body_node.is_none() {
            // Keep existing definition if we already saw one; otherwise record incomplete declaration.
            if lowered_map.contains_key(&cf.canonical_id) {
                continue;
            }
            let func = IrFunction {
                id: cf.canonical_id.clone(),
                usr,
                qualified_name: cf.qualified_name.clone(),
                canonical_signature: cf.signature.clone(),
                noexcept,
                extraction_status: ExtractionStatus::Incomplete,
                closure_status: ExtractionStatus::Incomplete,
                unsupported_reason: Some("declaration has no definition body in TU".to_string()),
                parameters: Vec::new(),
                result_type: IrType::Void,
                body: None,
                dependencies: Vec::new(),
                ir_fingerprint: String::new(),
            };
            lowered_map.insert(func.id.clone(), func);
            continue;
        }

        let body_node = body_node.unwrap();
        let lower_attempt = (|| -> Result<(Vec<IrVariable>, IrType, IrStmt, Vec<String>), String> {
            let result_type = parse_return_type_from_signature(&cf.signature)?;
            let mut lowerer = FunctionLowerer {
                func_id: cf.canonical_id.clone(),
                default_file: source_file.to_string(),
                locations: &locations,
                fn_id_by_json_id: &fn_id_by_json_id,
                result_type: result_type.clone(),
                counter: 0,
                variables: BTreeMap::new(),
                local_ids: BTreeSet::new(),
                dependencies: BTreeSet::new(),
                loop_depth: 0,
            };
            let mut parameters = Vec::with_capacity(param_nodes.len());
            for pnode in param_nodes {
                let v = lowerer.get_or_register_var(pnode)?;
                lowerer.local_ids.insert(v.id.clone());
                parameters.push(v);
            }
            let body = lowerer.lower_stmt(body_node)?;
            let deps: Vec<String> = lowerer.dependencies.into_iter().collect();
            Ok((parameters, result_type, body, deps))
        })();

        let func = match lower_attempt {
            Ok((parameters, result_type, body, dependencies)) => IrFunction {
                id: cf.canonical_id.clone(),
                usr,
                qualified_name: cf.qualified_name.clone(),
                canonical_signature: cf.signature.clone(),
                noexcept,
                extraction_status: ExtractionStatus::Extracted,
                closure_status: ExtractionStatus::Extracted,
                unsupported_reason: None,
                parameters,
                result_type,
                body: Some(body),
                dependencies,
                ir_fingerprint: String::new(),
            },
            Err(reason) => IrFunction {
                id: cf.canonical_id.clone(),
                usr,
                qualified_name: cf.qualified_name.clone(),
                canonical_signature: cf.signature.clone(),
                noexcept,
                extraction_status: ExtractionStatus::Unsupported,
                closure_status: ExtractionStatus::Unsupported,
                unsupported_reason: Some(reason),
                parameters: Vec::new(),
                result_type: IrType::Void,
                body: None,
                dependencies: Vec::new(),
                ir_fingerprint: String::new(),
            },
        };
        if let Some(displaced) = lowered_map.insert(func.id.clone(), func) {
            // Preserve serialization errors even in definitions replaced by a later one.
            compute_function_ir_fingerprint(&displaced)?;
        }
    }

    let mut functions: Vec<_> = lowered_map.into_values().collect();
    propagate_closure_status(&mut functions);
    for function in &mut functions {
        function.ir_fingerprint = compute_function_ir_fingerprint(function)?;
    }
    Ok(functions)
}

// Functions are sorted by canonical ID. The nearest failing dependency wins.
// Queue unsupported seeds first so they also win ties at each subsequent depth.
fn propagate_closure_status(functions: &mut [IrFunction]) {
    use ExtractionStatus::{Extracted, Incomplete, Unsupported};

    let missing = functions.len();
    let mut callers = vec![Vec::new(); functions.len() + 1];
    let mut pending = VecDeque::new();
    for (index, function) in functions.iter().enumerate() {
        match function.closure_status {
            Unsupported => pending.push_front((index, Unsupported)),
            Incomplete => pending.push_back((index, Incomplete)),
            Extracted => {
                for dep in &function.dependencies {
                    let target = functions
                        .binary_search_by(|f| f.id.cmp(dep))
                        .unwrap_or(missing);
                    callers[target].push(index);
                }
            }
        }
    }
    if !callers[missing].is_empty() {
        pending.push_back((missing, Incomplete));
    }
    while let Some((target, status)) = pending.pop_front() {
        for &caller in &callers[target] {
            if functions[caller].closure_status == Extracted {
                functions[caller].closure_status = status;
                pending.push_back((caller, status));
            }
        }
    }
}

/// Convenience end-to-end helper: run `clang++ -fsyntax-only -Xclang -ast-dump=json`
/// on `source_file`, lower to scalar IR, and return a validated `IrReport`.
pub fn extract_scalar_ir_from_file(
    clang_driver: &Path,
    working_dir: &Path,
    source_file: &Path,
    profile_id: &str,
    arguments: &[String],
    source_revision: Option<String>,
) -> Result<IrReport, CppFrontendError> {
    let ast = dump_clang_ast_json(
        clang_driver,
        working_dir,
        source_file,
        arguments,
        None,
        Duration::from_secs(60),
        64 * 1024 * 1024,
    )?;
    let source_key = source_file.to_string_lossy().into_owned();
    let functions = lower_functions(&ast, &source_key)?;
    let impl_id = ir_implementation_identity()?;
    let report = IrReport {
        schema_version: IR_SCHEMA_VERSION,
        kind: "verification-ir".to_string(),
        semantics: IR_SEMANTICS.to_string(),
        implementation_fingerprint: impl_id.fingerprint,
        source_revision,
        profiles: vec![IrProfile {
            id: profile_id.to_string(),
            status: "extracted".to_string(),
            functions,
        }],
    };
    validate_ir_report(&report)?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn filtered_location_walk_skips_header_bodies_and_preserves_elided_lines() {
        let ast = json!({
            "id": "0x0",
            "kind": "TranslationUnitDecl",
            "inner": [
                {
                    "id": "0x10",
                    "kind": "FunctionDecl",
                    "name": "header_helper",
                    "type": { "qualType": "int (int)" },
                    "loc": { "file": "/usr/include/sys.hh", "line": 40, "col": 5, "offset": 100 },
                    "range": {
                        "begin": { "col": 1, "offset": 96 },
                        "end": { "line": 42, "col": 1, "offset": 150 }
                    },
                    "inner": [
                        {
                            "id": "0x11",
                            "kind": "ParmVarDecl",
                            "name": "h",
                            "type": { "qualType": "int" },
                            "loc": { "line": 40, "col": 23, "offset": 118 }
                        },
                        {
                            "id": "0x12",
                            "kind": "CompoundStmt",
                            "range": {
                                "begin": { "line": 40, "col": 26, "offset": 121 },
                                "end": { "line": 42, "col": 1, "offset": 150 }
                            },
                            "inner": [
                                {
                                    "id": "0x13",
                                    "kind": "ReturnStmt",
                                    "range": {
                                        "begin": { "line": 41, "col": 3, "offset": 130 },
                                        "end": { "line": 41, "col": 12, "offset": 139 }
                                    },
                                    "inner": [
                                        {
                                            "id": "0x14",
                                            "kind": "IntegerLiteral",
                                            "type": { "qualType": "int" },
                                            "value": "7",
                                            "range": {
                                                "begin": { "line": 41, "col": 10, "offset": 137 },
                                                "end": { "line": 42, "col": 1, "offset": 150 }
                                            }
                                        }
                                    ]
                                }
                            ]
                        }
                    ]
                },
                {
                    "id": "0x20",
                    "kind": "FunctionDecl",
                    "name": "target_fn",
                    "mangledName": "_Z9target_fnv",
                    "type": { "qualType": "int () noexcept" },
                    // Elides `line`! Must inherit line 42 from the preceding header node.
                    "loc": { "file": "src/target.cc", "col": 5, "offset": 200 },
                    "range": {
                        "begin": { "col": 1, "offset": 196 },
                        "end": { "col": 30, "offset": 225 }
                    },
                    "inner": [
                        {
                            "id": "0x21",
                            "kind": "CompoundStmt",
                            "range": {
                                "begin": { "col": 17, "offset": 212 },
                                "end": { "col": 30, "offset": 225 }
                            },
                            "inner": [
                                {
                                    "id": "0x22",
                                    "kind": "ReturnStmt",
                                    "range": {
                                        "begin": { "col": 19, "offset": 214 },
                                        "end": { "col": 28, "offset": 223 }
                                    },
                                    "inner": [
                                        {
                                            "id": "0x23",
                                            "kind": "IntegerLiteral",
                                            "type": { "qualType": "int" },
                                            "value": "99",
                                            "range": {
                                                "begin": { "col": 26, "offset": 221 },
                                                "end": { "col": 27, "offset": 222 }
                                            }
                                        }
                                    ]
                                }
                            ]
                        }
                    ]
                }
            ]
        });

        let (locations, collected) =
            collect_target_functions_and_locations(&ast, "src/target.cc").unwrap();

        assert_eq!(collected.len(), 1);
        assert_eq!(collected[0].qualified_name, "target_fn");

        // Header body nodes must NEVER be indexed in `locations.spans`.
        for header_id in ["0x10", "0x11", "0x12", "0x13", "0x14"] {
            assert!(
                !locations.spans.contains_key(header_id),
                "header AST node {header_id} should not be indexed"
            );
        }

        // Target function nodes ARE indexed with the exact elided line inherited from the header.
        assert_eq!(locations.spans.len(), 4);
        let full_locations = expand_ast_json_locations(&ast, "src/target.cc");
        for target_id in ["0x20", "0x21", "0x22", "0x23"] {
            assert_eq!(locations.spans.get(target_id), full_locations.spans.get(target_id));
            assert_eq!(locations.spans[target_id].begin.file, "src/target.cc");
            assert_eq!(locations.spans[target_id].begin.line, 42);
        }

        let funcs = lower_clang_ast_json(&ast, "src/target.cc").unwrap();
        assert_eq!(funcs.len(), 1);
        assert_eq!(funcs[0].extraction_status, ExtractionStatus::Extracted);
        assert_eq!(funcs[0].closure_status, ExtractionStatus::Extracted);
    }
}
