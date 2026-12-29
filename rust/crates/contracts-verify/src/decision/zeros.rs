//! Positive words partition by the position of their highest or lowest
//! set bit. With the builtin semantics stated below, the other bits cannot
//! affect the result. Check the arithmetic and range for every position.
use super::bad;
use crate::VerifyError;
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_schema::AnnotationStatus;
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum Direction {
    Leading,
    Trailing,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Rule {
    pub target_id: String,
    zero_count: Direction,
    argument: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub translation_unit: Option<String>,
}

fn children(n: &Value) -> Option<&[Value]> {
    n["inner"].as_array().map(Vec::as_slice)
}

fn child<'a>(n: &'a Value, kind: &str) -> Option<&'a Value> {
    let [v] = children(n)? else { return None };
    (v["kind"] == kind).then_some(v)
}

fn ty(n: &Value) -> Option<&str> {
    n["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| n["type"]["qualType"].as_str())
}

impl Rule {
    fn signed(&self) -> bool {
        !self.argument.starts_with("unsigned ")
    }

    pub(crate) fn digits(&self) -> u8 {
        64 - u8::from(self.signed())
    }

    pub(crate) fn adjusts(&self) -> bool {
        self.signed() && self.zero_count == Direction::Leading
    }

    fn builtin(&self) -> String {
        let op = if self.zero_count == Direction::Leading {
            "clz"
        } else {
            "ctz"
        };
        let suffix = if self.argument.ends_with("long long") {
            "ll"
        } else {
            "l"
        };
        format!("__builtin_{op}{suffix}")
    }

    pub(crate) fn symbol(&self, name: &str) -> Option<String> {
        let arg = match self.argument.as_str() {
            "long" => "l",
            "unsigned long" => "m",
            "long long" => "x",
            "unsigned long long" => "y",
            _ => return None,
        };
        let mut sym = String::from("_ZN");
        for part in name.split("::") {
            if part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return None;
            }
            sym.push_str(&format!("{}{part}", part.len()));
        }
        Some(format!("{sym}I{arg}EEmT_"))
    }

    fn contract(&self, t: &TargetBlock) -> Option<()> {
        let q = &t.bind.qualifiers;
        let [param] = t.stub.params.as_slice() else {
            return None;
        };
        let pre = format!("{} > 0", param.name);
        let post = format!("0 <= result && result < {}", self.digits());
        (t.bind.id == self.target_id
            && t.status == AnnotationStatus::Ready
            && t.is_pure
            && t.bind.ownership.as_deref() == Some("definition")
            && t.bind.template_context.is_empty()
            && t.bind.template_parameters.is_empty()
            && !q.is_const
            && !q.is_static
            && q.ref_qualifier == "none"
            && q.exception_specification == 4
            && t.bind.canonical_signature == format!("unsigned long ({}) noexcept", self.argument)
            && t.stub.is_noexcept
            && !t.stub.is_const_member
            && !param.is_ref
            && !param.is_const
            && param.raw_type == self.argument
            && t.antt_decls.is_empty()
            && t.clauses.len() == 4
            && matches!(t.requires().as_slice(), [c] if c.text == pre)
            && matches!(t.ensures().as_slice(), [c] if c.text == post)
            && matches!(t.throws().as_slice(), [c] if c.text == "false")
            && matches!(t.modifies().as_slice(), [c] if c.text == "nothing"))
        .then_some(())
    }

    pub(crate) fn definition(
        &self,
        t: &TargetBlock,
        header: &Path,
        roots: &[Value],
    ) -> Option<String> {
        self.contract(t)?;
        let symbol = self.symbol(&t.qualified_name)?;
        let (scope, name) = t.qualified_name.rsplit_once("::")?;
        let owner = &t.bind.owner;
        let text = std::fs::read_to_string(header).ok()?;
        let offset = usize::try_from(owner.offset?).ok()?;
        if !text.get(offset..)?.starts_with(name) {
            return None;
        }
        let mut defs = roots
            .iter()
            .filter(|ns| {
                ns["kind"] == "NamespaceDecl"
                    && ns["name"] == scope.rsplit("::").next().unwrap_or_default()
                    && ns["loc"]["file"] == header.to_str().unwrap_or_default()
            })
            .flat_map(|ns| children(ns).unwrap_or_default())
            .filter(|f| f["kind"] == "FunctionDecl" && f["mangledName"] == symbol);
        let f = defs.next()?;
        let loc = &f["loc"];
        let [template, param, body] = children(f)? else {
            return None;
        };
        if defs.next().is_some()
            || f["name"] != name
            || f["inline"] != true
            || f.get("storageClass").is_some()
            || loc["line"] != owner.line
            || loc["col"] != owner.column?
            || loc["offset"] != owner.offset?
            || loc["file"].as_str().is_some_and(|p| Path::new(p) != header)
            || template["kind"] != "TemplateArgument"
            || ty(template)? != self.argument
            || child(template, "BuiltinType").and_then(ty)? != self.argument
            || param["kind"] != "ParmVarDecl"
            || ty(param)? != self.argument
            || param.get("inner").is_some()
            || param["name"] != t.stub.params[0].name
            || param["id"].as_str()?.is_empty()
            || body["kind"] != "CompoundStmt"
        {
            return None;
        }
        let cast = child(child(body, "ReturnStmt")?, "ImplicitCastExpr")?;
        let spelling = cast["type"]["qualType"].as_str()?;
        if cast["castKind"] != "IntegralCast"
            || ty(cast)? != "unsigned long"
            || ty(f)? != format!("{spelling} ({}) noexcept", self.argument)
        {
            return None;
        }
        let call = if self.adjusts() {
            let sub = child(cast, "BinaryOperator")?;
            let [call, one] = children(sub)? else {
                return None;
            };
            if ty(sub)? != "int"
                || sub["opcode"] != "-"
                || one["kind"] != "IntegerLiteral"
                || ty(one)? != "int"
                || one["value"] != "1"
            {
                return None;
            }
            call
        } else {
            child(cast, "CallExpr")?
        };
        let [callee, arg] = children(call)? else {
            return None;
        };
        let reference = child(callee, "DeclRefExpr")?;
        let builtin = &reference["referencedDecl"];
        let unsigned = self
            .argument
            .strip_prefix("unsigned ")
            .unwrap_or(&self.argument);
        if call["kind"] != "CallExpr"
            || ty(call)? != "int"
            || callee["kind"] != "ImplicitCastExpr"
            || callee["castKind"] != "BuiltinFnToFnPtr"
            || ty(reference)? != "<builtin fn type>"
            || builtin["kind"] != "FunctionDecl"
            || builtin["name"] != self.builtin()
            || ty(builtin)? != format!("int (unsigned {unsigned}) noexcept")
        {
            return None;
        }
        let read = if self.signed() {
            let cast = child(arg, "ImplicitCastExpr")?;
            if arg["kind"] != "CStyleCastExpr"
                || arg["castKind"] != "NoOp"
                || ty(arg)? != format!("unsigned {unsigned}")
                || ty(cast)? != ty(arg)?
                || cast["castKind"] != "IntegralCast"
            {
                return None;
            }
            child(cast, "ImplicitCastExpr")?
        } else {
            arg
        };
        let r = child(read, "DeclRefExpr")?;
        (read["kind"] == "ImplicitCastExpr"
            && read["castKind"] == "LValueToRValue"
            && ty(read)? == self.argument
            && ty(r)? == self.argument
            && r["referencedDecl"]["id"] == param["id"]
            && r["referencedDecl"]["kind"] == "ParmVarDecl")
            .then_some(symbol)
    }

    pub(super) fn prove(
        &self,
        t: &TargetBlock,
        header: &Path,
        ast: &str,
        mut binding: Value,
    ) -> Result<Value, VerifyError> {
        let roots =
            contracts_frontend_cpp::parse_ast_roots(ast).map_err(|_| bad("invalid count AST"))?;
        let symbol = self
            .definition(t, header, &roots)
            .ok_or_else(|| bad("unsupported zero count definition or contract"))?;
        let digits = self.digits();
        if self.translation_unit.is_some() {
            return Err(bad("unexpected translation unit for header probe"));
        }
        binding["premises"] = self.premises();
        let check = json!({"rule":self,"symbol":symbol,"builtin":self.builtin(),"subtract_sign_bit":self.adjusts(),
                         "cases":digits,"counterexamples":[]});
        let project = self.project(&json!({"binding":binding,"check":check}))?;
        let receipt = AnTTRunner::discover()?.verify_project(&project)?;
        receipt.verify_integrity()?;
        if receipt.verdict != DualKernelVerdict::Passed
            || receipt.allow_axioms_used
            || receipt.allow_holes_used
            || receipt.dual_kernel.shown_theorems != project.shown_theorems
            || receipt.dual_kernel.axioms_none_count != usize::from(digits)
        {
            return Err(bad("zero count proof failed"));
        }
        Ok(
            json!({"binding":binding,"check":check,"antt_receipt":receipt,"status":"conditional","executable_outcome":"unproved"}),
        )
    }

    pub(crate) fn leading(&self) -> bool {
        self.zero_count == Direction::Leading
    }

    pub(crate) fn premises(&self) -> Value {
        json!([
          "The bound Clang specialization runs on LP64 with 64-bit long and long long and 32-bit int.",
          "The argument is strictly positive. Its highest and lowest set bits lie within the value digits.",
          "For each nonzero 64-bit word the Clang leading zero builtin returns 63 minus the highest set bit index and the trailing zero builtin returns the lowest set bit index."
        ])
    }

    pub(crate) fn project(&self, evidence: &Value) -> Result<AnTTProjectInput, VerifyError> {
        let digits = self.digits();
        let mut project = AnTTProjectInput::new("zero_count");
        let mut code = String::new();
        // A positive signed word has its top bit clear, so the signed
        // leading count is at least one before the subtraction. Every
        // intermediate lies in 0..=63. The modular operations here
        // therefore agree with the C++ int calculation.

        let count = match self.zero_count {
            Direction::Trailing => "input 0",
            Direction::Leading => "subtract 4294967296 (literal 63) (input 0)",
        };
        let raw = if self.adjusts() {
            format!("subtract 4294967296 ({count}) (literal 1)")
        } else {
            count.to_owned()
        };
        let result = format!("convert 18446744073709551616 ({raw})");
        for bit in 0..digits {
            let expected = match self.zero_count {
                Direction::Leading => digits - 1 - bit,
                Direction::Trailing => bit,
            };
            let name = format!("position_{bit}");
            code.push_str(&format!("
pub {name} : eval (both (equal ({result}) (literal {expected})) (both (less_equal (literal 0) ({result})) (less ({result}) (literal {digits})))) (λ _. {bit}) (λ _. 0) ≡ 1
{name} = refl
"));
            project.show_theorem(format!("zero_count.{name}"));
        }
        project.add_file(
            "src/Lib.antt",
            crate::members::source_text(evidence, &code)?,
        );
        Ok(project)
    }
}
