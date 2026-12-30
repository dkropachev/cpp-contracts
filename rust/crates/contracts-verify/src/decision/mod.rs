//! Finite pure decisions. Compare the implementation and the admissible
//! results of the contract independently with a reviewed value set.
mod clang;
pub(crate) mod reverse;
pub(crate) mod zeros;
pub mod probe;

use crate::VerifyError;
use contracts_antt::AnTTProjectInput;
use contracts_schema::{canonical_json_sha256, AnnotationStatus};
use contracts_sidecar::{
    parse_contract_expression, BinaryOp, ContractPhase, ExprContext, ExprType, RecordSchema,
    TargetBlock, TypedExpr, TypedExprKind, UnaryOp,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{collections::BTreeMap, path::Path};

fn bad(reason: &str) -> VerifyError {
    VerifyError::IntegrityViolation(format!("finite decision: {reason}"))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub authority: String,
    pub target_id: String,
    pub field: String,
    pub bits: u8,
    pub accepted: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
enum Expr {
    Field,
    Result,
    Value(u16),
    Not(Box<Self>),
    Binary(BinaryOp, Box<Self>, Box<Self>),
    Select(Box<Self>, Box<Self>, Box<Self>),
}

impl Expr {
    fn binary(op: BinaryOp, left: Self, right: Self) -> Option<Self> {
        use BinaryOp::*;
        match op {
            Eq | Ne | Lt | Le | Gt | Ge | And | Or => {}
            BitAnd if matches!(right, Self::Value(n) if n<=255 && (n+1).is_power_of_two()) => {}
            _ => return None,
        }
        Some(Self::Binary(op, Box::new(left), Box::new(right)))
    }
    fn matches_field_path(mut n: &TypedExpr, path: &str) -> bool {
        let mut parts = path.rsplit('.');
        let Some(first) = parts.next() else {
            return false;
        };
        for part in std::iter::once(first).chain(parts) {
            if part.is_empty() {
                return false;
            }
            match &n.kind {
                TypedExprKind::Field { base, name } if name == part => n = base,
                _ => return false,
            }
        }
        matches!(&n.kind, TypedExprKind::Symbol { name } if name == "self")
    }
    fn contract(n: &TypedExpr, field: &str) -> Option<Self> {
        use TypedExprKind as K;
        let lower = |n| Self::contract(n, field);
        Some(match &n.kind {
            K::ToMath { value, .. } => lower(value)?,
            K::LiteralBool { value } => Self::Value(*value as u16),
            K::LiteralInt { value } => Self::Value(u8::try_from(*value).ok()?.into()),
            K::Symbol { name } if name == "result" => Self::Result,
            K::Field { .. } if Self::matches_field_path(n, field) => Self::Field,
            K::Unary {
                operator: UnaryOp::Not,
                value,
            } => Self::Not(Box::new(lower(value)?)),
            K::Binary {
                operator,
                left,
                right,
                ..
            } => Self::binary(*operator, lower(left)?, lower(right)?)?,
            K::Conditional {
                condition,
                then_branch,
                else_branch,
            } => Self::Select(
                Box::new(lower(condition)?),
                Box::new(lower(then_branch)?),
                Box::new(lower(else_branch)?),
            ),
            _ => return None,
        })
    }
    fn eval(&self, input: u8, result: bool) -> u16 {
        let eval = |a: &Self| a.eval(input, result);
        match self {
            Self::Field => input.into(),
            Self::Result => result.into(),
            Self::Value(v) => *v,
            Self::Not(a) => (eval(a) == 0).into(),
            Self::Select(a, b, c) => {
                if eval(a) != 0 {
                    eval(b)
                } else {
                    eval(c)
                }
            }
            Self::Binary(op, x, y) => {
                use BinaryOp::*;
                let (a, b) = (eval(x), eval(y));
                let value = match op {
                    Eq => a == b,
                    Ne => a != b,
                    Lt => a < b,
                    Le => a <= b,
                    Gt => a > b,
                    Ge => a >= b,
                    And => a != 0 && b != 0,
                    Or => a != 0 || b != 0,
                    BitAnd => return a & b,
                    _ => unreachable!(),
                };
                value.into()
            }
        }
    }
    fn term(&self) -> String {
        match self {
            Self::Field => "cell (literal 4)".into(),
            Self::Result => "input 0".into(),
            Self::Value(v) => format!("literal {v}"),
            Self::Not(x) => format!("negate ({})", x.term()),
            Self::Select(x, y, z) => format!("select ({}) ({}) ({})", x.term(), y.term(), z.term()),
            Self::Binary(op, x, y) => {
                use BinaryOp::*;
                let (a, b) = (x.term(), y.term());
                match op {
                    Eq => format!("equal ({a}) ({b})"),
                    Ne => format!("negate (equal ({a}) ({b}))"),
                    Lt => format!("less ({a}) ({b})"),
                    Le => format!("less_equal ({a}) ({b})"),
                    Gt => format!("less ({b}) ({a})"),
                    Ge => format!("less_equal ({b}) ({a})"),
                    And => format!("both ({a}) ({b})"),
                    Or => format!("either ({a}) ({b})"),
                    BitAnd => format!("convert {} ({a})", y.eval(0, false) + 1),
                    _ => unreachable!(),
                }
            }
        }
    }
}

#[derive(Debug, Serialize, PartialEq)]
pub struct Counterexample {
    pub input: u8,
    pub expected: bool,
    pub implementation: bool,
    pub precondition: bool,
    pub permits_false: bool,
    pub permits_true: bool,
}

#[derive(Debug, Serialize)]
pub struct Check {
    rule: Rule,
    implementation: Expr,
    requires: Expr,
    ensures: Expr,
    pub cases: usize,
    pub counterexamples: Vec<Counterexample>,
}

fn compare(
    rule: Rule,
    implementation: Expr,
    requires: Expr,
    ensures: Expr,
) -> Result<Check, VerifyError> {
    if !(1..=8).contains(&rule.bits)
        || rule.authority.trim().is_empty()
        || rule.accepted.windows(2).any(|p| p[0] >= p[1])
        || rule
            .accepted
            .iter()
            .any(|&v| usize::from(v) >= 1usize << rule.bits)
    {
        return Err(bad("invalid authority, width or accepted values"));
    }
    let cases = 1usize << rule.bits;
    let mut counterexamples = Vec::new();
    for value in 0..cases {
        let input = value as u8;
        let expected = rule.accepted.binary_search(&input).is_ok();
        let actual = implementation.eval(input, false) != 0;
        let precondition = requires.eval(input, false) != 0;
        let permits_false = ensures.eval(input, false) != 0;
        let permits_true = ensures.eval(input, true) != 0;
        if !precondition
            || actual != expected
            || permits_false == expected
            || permits_true != expected
        {
            counterexamples.push(Counterexample {
                input,
                expected,
                implementation: actual,
                precondition,
                permits_false,
                permits_true,
            });
        }
    }
    Ok(Check {
        rule,
        implementation,
        requires,
        ensures,
        cases,
        counterexamples,
    })
}

pub fn check(rule: Rule, t: &TargetBlock, header: &Path, ast: &str) -> Result<Check, VerifyError> {
    if t.bind.id != rule.target_id
        || t.status != AnnotationStatus::Ready
        || !t.is_pure
        || t.clauses.len() != 4
        || !matches!(t.throws().as_slice(),[c] if c.text=="false")
        || !matches!(t.modifies().as_slice(),[c] if c.text=="nothing")
        || !t.antt_decls.is_empty()
        || t.bind.ownership.as_deref() != Some("definition")
        || t.bind.qualifiers.is_static
        || !t.bind.template_context.is_empty()
        || !t.bind.template_parameters.is_empty()
    {
        return Err(bad("requires a pure, bound, total Boolean method"));
    }
    let implementation = clang::lower(header, ast, t, &rule)?
        .ok_or_else(|| bad("unsupported or ambiguous method, field or width"))?;
    let field = &rule.field;
    let segments: Vec<&str> = field.split('.').collect();
    if segments.is_empty() || segments.iter().any(|s| s.is_empty()) {
        return Err(bad("invalid field path"));
    }
    let mut ctx = ExprContext::default();
    let mut current_id = "receiver".to_owned();
    ctx.symbols.insert(
        "self".into(),
        ExprType::Record {
            id: current_id.clone(),
            cpp: None,
        },
    );
    for (idx, seg) in segments.iter().enumerate() {
        let is_last = idx + 1 == segments.len();
        let next_ty = if is_last {
            ExprType::integer(8, false, None)
        } else {
            ExprType::Record {
                id: format!("{current_id}.{seg}"),
                cpp: None,
            }
        };
        let record = RecordSchema {
            id: current_id.clone(),
            usr: current_id.clone(),
            cpp: current_id.clone(),
            fields: BTreeMap::from([((*seg).to_owned(), next_ty)]),
            methods: BTreeMap::new(),
        };
        ctx.records.insert(current_id.clone(), record);
        if !is_last {
            current_id = format!("{current_id}.{seg}");
        }
    }
    let parse = |text: &str, ctx: &ExprContext| -> Result<Expr, VerifyError> {
        let n = parse_contract_expression(text, ctx)?;
        if !n.ty.is_bool() {
            return Err(bad("non-Boolean clause"));
        }
        Expr::contract(&n, field).ok_or_else(|| bad("unsupported contract expression"))
    };
    let (req, post) = (t.requires(), t.ensures());
    let ([pre], [post]) = (req.as_slice(), post.as_slice()) else {
        return Err(bad("expected a precondition and a postcondition"));
    };
    ctx.phase = ContractPhase::Requires;
    let requires = parse(&pre.text, &ctx)?;
    ctx.phase = ContractPhase::Ensures;
    ctx.symbols.insert("result".into(), ExprType::bool_type());
    let ensures = parse(&post.text, &ctx)?;
    compare(rule, implementation, requires, ensures)
}

impl Check {
    /// Produce one closed proof per case and clause, including rejection of the
    /// opposite result. A false precondition cannot hide a protocol input.
    pub fn project(&self, binding: &Value) -> Result<AnTTProjectInput, VerifyError> {
        if !self.counterexamples.is_empty() {
            return Err(bad("counterexample found"));
        }
        let mut p = AnTTProjectInput::new("finite_decision");
        let mut code = String::new();
        for v in 0..self.cases {
            let want = self.rule.accepted.contains(&(v as u8)) as u8;
            for (kind, term, arg, rhs) in [
                ("body", &self.implementation, 0, want),
                ("pre", &self.requires, 0, 1),
                ("yes", &self.ensures, want, 1),
                ("no", &self.ensures, 1 - want, 0),
            ] {
                let name = format!("case_{v}_{kind}");
                code.push_str(&format!(
                    "\npub {name} : eval ({}) (λ _. {arg}) (λ _. {v}) ≡ {rhs}\n{name} = refl\n",
                    term.term()
                ));
                p.show_theorem(format!("finite_decision.{name}"));
            }
        }
        p.add_file(
            "src/Lib.antt",
            crate::members::source_text(
                &serde_json::json!({"binding":canonical_json_sha256(binding)?,"check":self}),
                &code,
            )?,
        );
        Ok(p)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use BinaryOp::*;

    fn rule() -> Rule {
        Rule {
            authority: "Example table".to_string(),
            target_id: "sample".to_string(),
            field: "tag".to_string(),
            bits: 2,
            accepted: vec![1, 3],
        }
    }

    #[test]
    fn masks_and_both_conditional_branches_cover_the_entire_domain() {
        let mask = Expr::binary(BitAnd, Expr::Field, Expr::Value(1)).unwrap();
        let body = Expr::Select(
            Box::new(mask),
            Box::new(Expr::Value(1)),
            Box::new(Expr::Value(0)),
        );
        let post = Expr::binary(Eq, Expr::Result, body.clone()).unwrap();
        let checked = compare(rule(), body, Expr::Value(1), post).unwrap();
        assert!(checked.counterexamples.is_empty());
        assert_eq!(
            checked.project(&Value::Null).unwrap().shown_theorems.len(),
            16
        );
        assert!(Expr::binary(BitAnd, Expr::Field, Expr::Value(6)).is_none());
        assert!(Expr::binary(BitAnd, Expr::Field, Expr::Field).is_none());
    }

    #[test]
    fn malformed_tables_and_excluded_inputs_cannot_generate_proofs() {
        let check = |r| compare(r, Expr::Value(0), Expr::Value(0), Expr::Value(1));
        for values in [vec![3, 1], vec![0, 4], vec![1, 1]] {
            assert!(check(Rule {
                accepted: values,
                ..rule()
            })
            .is_err());
        }
        for bits in [0, 9, 64] {
            assert!(check(Rule { bits, ..rule() }).is_err());
        }
        let bad = check(rule()).unwrap();
        assert_eq!(bad.counterexamples.len(), 4);
        assert!(bad.project(&Value::Null).is_err());
    }
}
