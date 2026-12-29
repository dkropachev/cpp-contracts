//! Emit a clause-specific equality over the finite Lifetime semantics.
//! Member names are used only for matching and never enter AnTT source.
use contracts_frontend_cpp::members::{scalar, Initial, Member, Read};
use contracts_sidecar::TargetBlock;
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Equation {
    clause: String,
    code: String,
    result: String,
    fields: Vec<String>,
}

fn ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

pub fn candidate(t: &TargetBlock) -> bool {
    let mut parts = t.qualified_name.rsplit("::");
    let name = parts.next();
    let constructor = name == parts.next();
    t.ensures().iter().any(|c| {
        if name.is_some_and(|n| n.starts_with('~')) {
            return c.text == "resources_released(self)";
        }
        if constructor {
            return c
                .text
                .strip_prefix("self.")
                .and_then(|s| s.split_once(" == "))
                .is_some_and(|(field, value)| ident(field) && ident(value));
        }
        if !t
            .bind
            .canonical_signature
            .split_once(" ()")
            .is_some_and(|(r, _)| scalar(r))
        {
            return false;
        }
        let Some(rhs) = c.text.strip_prefix("result == ") else {
            return false;
        };
        let words: Vec<_> = rhs.split_whitespace().collect();
        let field = |x: &str| x.strip_prefix("self.").is_some_and(ident);
        match words.as_slice() {
            [x] => field(x.trim_start_matches('!')),
            [x, "+" | "-" | "*", y] => field(x) && field(y),
            _ => false,
        }
    })
}

pub fn equation(member: &Member, clause: &str) -> Option<Equation> {
    let (code, result, fields) = match member {
        Member::Cleanup {
            unless_minus_one, ..
        } => {
            if clause != "resources_released(self)" {
                return None;
            }
            // Slot 4 is the sentinel test, slot 8 is the call event. The
            // callee effect is an explicit premise of interpreting this as release.
            let call = "write (literal 8) (literal 1)";
            if let Some(f) = unless_minus_one {
                (
                    format!("branch (cell (literal 4)) skip ({call})"),
                    "cond (truth (m 4)) m (put m 8 1)".into(),
                    vec![f.clone()],
                )
            } else {
                (call.into(), "put m 8 1".into(), vec![])
            }
        }
        Member::Getter(read) => {
            let (expr, want, fields) = match read {
                Read::Field(f) if clause == format!("result == self.{f}") => {
                    ("cell (literal 4)".into(), "m 4".into(), vec![f.clone()])
                }
                Read::Not(f) if clause == format!("result == !self.{f}") => (
                    "negate (cell (literal 4))".into(),
                    "bit (not (truth (m 4)))".into(),
                    vec![f.clone()],
                ),
                Read::Arithmetic {
                    left,
                    op,
                    right,
                    width,
                } if left != right
                    && clause == format!("result == self.{left} {op} self.{right}") =>
                {
                    let modulus = 1u128.checked_shl(*width)?;
                    let (name, calc) = match op.as_str() {
                        "+" => ("add", "m 4 + m 8".into()),
                        "-" => ("subtract", format!("m 4 + {modulus} - m 8")),
                        "*" => ("multiply", "m 4 * m 8".into()),
                        _ => return None,
                    };
                    (
                        format!("{name} {modulus} (cell (literal 4)) (cell (literal 8))"),
                        format!("({calc}) % {modulus}"),
                        vec![left.clone(), right.clone()],
                    )
                }
                _ => return None,
            };
            (
                format!("finish 1 ({expr}) (literal 0)"),
                format!("put (put (put m 0 1) 1 ({want})) 3 0"),
                fields,
            )
        }
        Member::Constructor { parameters, fields } => {
            let (field, want) = clause.strip_prefix("self.")?.split_once(" == ")?;
            let mut body = "skip".to_owned();
            let mut result = "m".to_owned();
            let mut names = Vec::new();
            for (index, (key, value)) in fields.iter().enumerate() {
                let slot = 4 * (index + 1);
                names.push(key.clone());
                let (name, expr, term) = match value {
                    Initial::Parameter(i) => (
                        parameters.get(*i)?.as_str(),
                        format!("input {i}"),
                        format!("args {i}"),
                    ),
                    Initial::Zero => ("0", "literal 0".into(), "0".into()),
                    Initial::Bool(b) => (
                        if *b { "true" } else { "false" },
                        format!("literal {}", u8::from(*b)),
                        u8::from(*b).to_string(),
                    ),
                };
                if field == key && name != want {
                    return None;
                }
                body = format!("sequence ({body}) (write (literal {slot}) ({expr}))");
                result = format!("put ({result}) {slot} ({term})");
            }
            if !fields.contains_key(field) {
                return None;
            }
            (body, result, names)
        }
    };
    Some(Equation {
        clause: clause.into(),
        code,
        result,
        fields,
    })
}

pub fn source_text(evidence: &serde_json::Value, code: &str) -> Result<String, crate::VerifyError> {
    let digest = contracts_schema::canonical_json_sha256(evidence)?;
    let library = contracts_antt::find_library("lifetime/Lifetime")
        .ok_or_else(|| crate::VerifyError::IntegrityViolation("missing lifetime library".into()))?;
    Ok(format!(
        "-- {digest}\nfrom std.Path use ◌≡◌, refl\n{}\n{code}",
        library.content
    ))
}

impl Equation {
    pub fn theorem(&self, index: usize) -> String {
        format!("\npub member_{index} : (args frame : ℕ → ℕ) →\n    let m = put frame 0 0 in\n    run ({}) args m ≡ {}\nmember_{index} args frame = refl\n",self.code,self.result)
    }
}

#[test]
fn clause_and_order_must_match() {
    let sub = Member::Getter(Read::Arithmetic {
        left: "length".into(),
        right: "used".into(),
        op: "-".into(),
        width: 32,
    });
    assert!(equation(&sub, "result == self.length - self.used").is_some());
    assert!(equation(&sub, "result == self.used - self.length").is_none());
    assert!(equation(&sub, "result == self.length + self.used").is_none());
    let ctor = Member::Constructor {
        parameters: vec!["value".into()],
        fields: std::collections::BTreeMap::from([("x".into(), Initial::Parameter(0))]),
    };
    assert!(equation(&ctor, "self.x == value").is_some());
    assert!(equation(&ctor, "self.x == 0").is_none());
    let negation = Member::Getter(Read::Not("ready".into()));
    assert!(equation(&negation, "result == !self.ready").is_some());
    assert!(equation(&negation, "result == self.ready").is_none());
}
