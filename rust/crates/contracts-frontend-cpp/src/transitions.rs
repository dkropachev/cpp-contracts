//! Lower in-class definitions to acyclic control flow. Keep unknown effects
//! explicit even when a later statement returns a supported value.
pub mod effects;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Predicate {
    Constant(bool),
    Field(String),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Equal(Box<Self>, Box<Self>),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum Edge {
    Branch {
        guard: Option<Predicate>,
        yes: usize,
        no: usize,
    },
    Write {
        field: String,
        value: Predicate,
        next: usize,
    },
    Return {
        value: Option<Predicate>,
    },
    Throw,
    Opaque {
        construct: String,
        continuation: usize,
    },
    Fallthrough,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Block {
    pub span: Value,
    pub edge: Edge,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Flow {
    pub methods: BTreeSet<String>,
    pub initial: BTreeMap<String, bool>,
    pub entry: usize,
    pub blocks: Vec<Block>,
    pub gaps: BTreeSet<String>,
}

fn children(node: &Value) -> &[Value] {
    node["inner"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default()
}

// Clang's IDs are valid only during this extraction. Resolve a field on
// this receiver by its declaration before recording its stable name.
#[derive(Default)]
pub struct Receiver {
    methods: BTreeSet<String>,
    names: BTreeMap<String, String>,
    initial: BTreeMap<String, bool>,
    gaps: BTreeSet<String>,
}

impl Receiver {
    pub fn extract(record: &Value) -> Self {
        let mut receiver = Self::default();
        if record["tagUsed"] == "union"
            || record.get("bases").is_some()
            || record["definitionData"]["defaultCtor"]["needsImplicit"] != true
            || record["definitionData"]["dtor"]["trivial"] != true
            || record["definitionData"]["isStandardLayout"] != true
        {
            receiver
                .gaps
                .insert("unsupported receiver layout or lifetime".into());
        }
        for member in children(record).iter().filter(|n| n["isImplicit"] != true) {
            match member["kind"].as_str() {
                Some("CXXMethodDecl") if member["mangledName"].is_string() => {
                    receiver
                        .methods
                        .insert(member["mangledName"].as_str().unwrap().to_owned());
                }
                Some("CXXRecordDecl" | "FieldDecl" | "FullComment" | "AccessSpecDecl") => (),
                _ => {
                    receiver
                        .gaps
                        .insert(format!("unsupported receiver member {}", member["kind"]));
                }
            }
        }
        for field in children(record).iter().filter(|n| n["kind"] == "FieldDecl") {
            if let (Some(id), Some(name), [init]) = (
                field["id"].as_str(),
                field["name"].as_str(),
                children(field),
            ) {
                if field["type"]["qualType"] == "bool"
                    && field["isBitfield"] != true
                    && field["hasInClassInitializer"] == true
                    && init["kind"] == "CXXBoolLiteralExpr"
                {
                    if let Some(value) = init["value"].as_bool() {
                        receiver.names.insert(id.into(), name.into());
                        receiver.initial.insert(name.into(), value);
                        continue;
                    }
                }
            }
            receiver.gaps.insert(format!(
                "unsupported field or initializer at {}",
                field["loc"]
            ));
        }
        if receiver.initial.is_empty() {
            receiver
                .gaps
                .insert("no initialized Boolean receiver fields".into());
        }
        receiver
    }

    fn field(&self, node: &Value) -> Option<String> {
        let [base] = children(node) else { return None };
        if node["kind"] != "MemberExpr"
            || base["kind"] != "CXXThisExpr"
            || !matches!(
                node["type"]["qualType"].as_str(),
                Some("bool" | "const bool")
            )
        {
            return None;
        }
        self.names
            .get(node["referencedMemberDecl"].as_str()?)
            .cloned()
    }

    fn predicate(&self, node: &Value) -> Option<Predicate> {
        use Predicate::*;
        match (node["kind"].as_str()?, children(node)) {
            ("CXXBoolLiteralExpr", []) => Some(Constant(node["value"].as_bool()?)),
            ("IntegerLiteral", []) if node["value"] == "0" || node["value"] == "1" => {
                Some(Constant(node["value"] == "1"))
            }
            ("MemberExpr", _) => self.field(node).map(Field),
            ("ParenExpr", [x]) => self.predicate(x),
            ("ImplicitCastExpr", [x])
                if matches!(
                    node["castKind"].as_str(),
                    Some("LValueToRValue" | "IntegralToBoolean" | "IntegralCast")
                ) =>
            {
                self.predicate(x)
            }
            ("UnaryOperator", [x]) if node["opcode"] == "!" => {
                Some(Not(Box::new(self.predicate(x)?)))
            }
            ("BinaryOperator", [l, r]) => {
                let a = Box::new(self.predicate(l)?);
                let b = Box::new(self.predicate(r)?);
                match node["opcode"].as_str()? {
                    "&&" => Some(And(a, b)),
                    "||" => Some(Or(a, b)),
                    "==" => Some(Equal(a, b)),
                    "!=" => Some(Not(Box::new(Equal(a, b)))),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub fn lower(&self, method: &Value) -> Flow {
        let mut graph = Flow {
            methods: self.methods.clone(),
            initial: self.initial.clone(),
            gaps: self.gaps.clone(),
            entry: 0,
            blocks: vec![Block {
                span: method["range"]["end"].clone(),
                edge: Edge::Fallthrough,
            }],
        };
        if method["kind"] != "CXXMethodDecl"
            || !matches!(
                method["type"]["qualType"].as_str(),
                Some("bool () noexcept" | "bool () const noexcept")
            )
            || method["storageClass"] == "static"
            || method["virtual"] == true
        {
            graph.gaps.insert(
                "requires a nonvirtual Boolean receiver operation with no arguments and noexcept"
                    .into(),
            );
        }
        for child in children(method) {
            match child["kind"].as_str() {
                Some("CompoundStmt") => graph.entry = self.statement(child, 0, &mut graph),
                Some("FullComment") => (),
                _ => {
                    graph
                        .gaps
                        .insert(format!("unsupported method component {}", child["kind"]));
                }
            }
        }
        let mut todo = vec![graph.entry];
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            match graph.blocks[id].edge {
                Edge::Branch { yes, no, .. } => todo.extend([yes, no]),
                Edge::Write { next, .. }
                | Edge::Opaque {
                    continuation: next, ..
                } => todo.push(next),
                Edge::Fallthrough => {
                    graph.gaps.insert("path without a Boolean return".into());
                }
                _ => {}
            }
        }
        graph
    }

    fn statement(&self, node: &Value, next: usize, graph: &mut Flow) -> usize {
        let kind = node["kind"].as_str().unwrap_or("missing");
        let span = &node["range"];
        let args = children(node);
        // Build backwards so both arms share the continuation, while a
        // return or throw terminates immediately, including inside an arm.
        let edge = match (kind, args) {
            ("CompoundStmt", _) => {
                return args
                    .iter()
                    .rev()
                    .fold(next, |to, n| self.statement(n, to, graph))
            }
            ("NullStmt", []) => return next,
            ("IfStmt", [test, then_arm, rest @ ..])
                if rest.len() == usize::from(node["hasElse"] == true)
                    && node["hasVar"] != true
                    && node["hasInit"] != true
                    && node["isConstexpr"] != true =>
            {
                let guard = self.predicate(test);
                if guard.is_none() {
                    graph.gaps.insert(format!(
                        "unsupported guard {} at {}",
                        test["kind"], test["range"]
                    ));
                }
                let yes = self.statement(then_arm, next, graph);
                let no = rest
                    .first()
                    .map_or(next, |arm| self.statement(arm, next, graph));
                Edge::Branch { guard, yes, no }
            }
            ("ReturnStmt", [expr]) => {
                let value = self.predicate(expr);
                if value.is_none() {
                    graph
                        .gaps
                        .insert(format!("unsupported return {} at {span}", expr["kind"]));
                }
                Edge::Return { value }
            }
            ("CXXThrowExpr", _) => {
                graph.gaps.insert(format!("exceptional exit at {span}"));
                Edge::Throw
            }
            ("BinaryOperator", [lhs, rhs]) if node["opcode"] == "=" => {
                match (self.field(lhs), self.predicate(rhs)) {
                    (Some(field), Some(value)) => Edge::Write { field, value, next },
                    _ => graph.opaque("assignment", span, next),
                }
            }
            // A deletion operator replaces a statement with (void)0.
            ("CStyleCastExpr", [literal])
                if node["castKind"] == "ToVoid"
                    && literal["kind"] == "IntegerLiteral"
                    && literal["value"] == "0" =>
            {
                return next
            }
            _ => graph.opaque(kind, span, next),
        };
        let id = graph.blocks.len();
        graph.blocks.push(Block {
            span: span.clone(),
            edge,
        });
        id
    }
}

impl Flow {
    fn opaque(&mut self, kind: &str, span: &Value, next: usize) -> Edge {
        self.gaps.insert(format!("unmodeled {kind} at {span}"));
        Edge::Opaque {
            construct: kind.to_owned(),
            continuation: next,
        }
    }
}
