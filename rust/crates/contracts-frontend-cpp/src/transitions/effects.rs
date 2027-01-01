//! Resolve object effects inside one Clang translation unit. A program
//! contains only the transitive closure of an entry point. External calls
//! and unrecognized expressions remain visible to the semantic consumer.
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Program {
    pub entry: String,
    pub functions: BTreeMap<String, Function>,
    pub fields: BTreeMap<String, Field>,
    pub gaps: BTreeSet<String>,
    /// Records whose storage or implicit subobject effects require a richer model.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub unsupported_layouts: BTreeSet<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Field {
    pub ty: String,
    pub offset: u64,
    pub initializer: Option<Term>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Function {
    pub owner: String,
    pub kind: String,
    pub signature: String,
    pub offset: u64,
    pub body: Vec<Term>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Term {
    pub span: Value,
    pub ty: String,
    pub effect: Effect,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Term>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case", tag = "kind", content = "value")]
pub enum Effect {
    Sequence,
    DefaultValue,
    DoWhile,
    Text,
    NoReturn,
    Branch,
    Conditional,
    Return,
    Throw,
    This,
    Null,
    Integer(String),
    Boolean(bool),
    Parameter(u64),
    Local(u64),
    Read(u64),
    Member(String),
    Initialize(String),
    Construct(String),
    Delegate(String),
    Invoke(String),
    ExternalMember(String),
    Virtual { symbol: String, signature: String },
    ExternalCall { name: String, signature: String },
    Standard(String),
    Cast(String),
    Unary(String),
    Binary(String),
    Unsupported(String),
}

fn inner(n: &Value) -> impl Iterator<Item = &Value> {
    super::children(n)
        .iter()
        .filter(|x| x["kind"] != "FullComment")
}

fn ty(n: &Value) -> &str {
    n["type"]["desugaredQualType"]
        .as_str()
        .or_else(|| n["type"]["qualType"].as_str())
        .unwrap_or_default()
}

fn text<'a>(node: &'a Value, key: &str) -> &'a str {
    node[key].as_str().unwrap_or_default()
}

fn offset(n: &Value) -> Option<u64> {
    let loc = &n["loc"];
    if loc.get("includedFrom").is_some() || loc.get("file").is_some() {
        return None;
    }
    loc["offset"].as_u64()
}

#[derive(Default)]
pub struct Index<'a> {
    unsupported_layouts: BTreeSet<String>,
    members: BTreeMap<&'a str, (String, &'a Value)>,
    locals: BTreeMap<&'a str, u64>,
    constructors: BTreeMap<(String, String), Vec<&'a str>>,
    standard: BTreeSet<(String, String)>,
}

impl<'a> Index<'a> {
    pub fn new(record: &'a Value, scope: &str, standard: BTreeSet<(String, String)>) -> Self {
        let mut index = Self {
            standard,
            ..Self::default()
        };
        index.collect(record, scope);
        index
    }

    fn collect(&mut self, record: &'a Value, owner: &str) {
        if record["tagUsed"] == "union"
            || record["bases"]
                .as_array()
                .is_some_and(|bases| !bases.is_empty())
            || inner(record).any(|field| {
                field["kind"] == "FieldDecl"
                    && (field["isBitfield"] == true
                        || field["name"].as_str().is_none()
                        || offset(field).is_none())
            })
        {
            self.unsupported_layouts.insert(owner.into());
        }
        for n in inner(record) {
            if n["isImplicit"] == true {
                continue;
            }
            if n["kind"] == "CXXRecordDecl" && n["completeDefinition"] == true {
                self.collect(n, &format!("{owner}::{}", text(n, "name")));
            } else if let Some(id) = n["id"].as_str() {
                self.members.insert(id, (owner.to_owned(), n));
                if n["kind"] == "CXXConstructorDecl" {
                    self.constructors
                        .entry((owner.to_owned(), ty(n).into()))
                        .or_default()
                        .push(id);
                }
                self.variables(n);
            }
        }
    }

    fn variables(&mut self, n: &'a Value) {
        if matches!(text(n, "kind"), "ParmVarDecl" | "VarDecl") {
            if let (Some(id), Some(pos)) = (n["id"].as_str(), offset(n)) {
                self.locals.insert(id, pos);
            }
        }
        for child in inner(n) {
            self.variables(child);
        }
    }

    pub fn program(&self, method: &Value) -> Program {
        let mut p = Program {
            entry: text(method, "mangledName").into(),
            functions: BTreeMap::new(),
            fields: BTreeMap::new(),
            gaps: BTreeSet::new(),
            unsupported_layouts: self.unsupported_layouts.clone(),
        };
        if self.function(text(method, "id"), &mut p).is_none() {
            p.gaps.insert("missing entry definition".into());
        }
        // Keep the layout even if a mutation removes the last field access.
        for (id, (_, field)) in &self.members {
            if field["kind"] == "FieldDecl" && self.field(id, &mut p).is_none() {
                p.gaps
                    .insert(format!("unsupported field at {}", field["loc"]));
            }
        }
        p
    }

    fn function(&self, id: &str, p: &mut Program) -> Option<String> {
        let (owner, n) = self.members.get(id)?;
        let symbol = n["mangledName"].as_str()?;
        if p.functions.contains_key(symbol) {
            return Some(symbol.into());
        }
        if n["virtual"] == true
            || n["storageClass"] == "static"
            || n["variadic"] == true
            || !inner(n).any(|child| child["kind"] == "CompoundStmt")
            || offset(n).is_none()
        {
            p.gaps
                .insert(format!("unresolved dispatch or body for {symbol}"));
            return None;
        }
        let function = Function {
            owner: owner.clone(),
            kind: text(n, "kind").into(),
            signature: ty(n).into(),
            offset: offset(n)?,
            body: vec![],
        };
        p.functions.insert(symbol.into(), function);
        let body = inner(n).map(|child| self.term(child, p)).collect();
        p.functions.get_mut(symbol)?.body = body;
        Some(symbol.into())
    }

    fn field(&self, id: &str, p: &mut Program) -> Option<String> {
        let (owner, n) = self.members.get(id)?;
        if n["kind"] != "FieldDecl" || n["isBitfield"] == true {
            return None;
        }
        let key = format!("{owner}::{}", n["name"].as_str()?);
        let pos = offset(n)?;
        if let Some(field) = p.fields.get(&key) {
            return (field.offset == pos).then_some(key);
        }
        p.fields.insert(
            key.clone(),
            Field {
                ty: ty(n).into(),
                offset: pos,
                initializer: None,
            },
        );
        if n["hasInClassInitializer"] == true {
            let [init] = super::children(n) else {
                return None;
            };
            let term = self.term(init, p);
            p.fields.get_mut(&key)?.initializer = Some(term);
        }
        Some(key)
    }

    fn term(&self, n: &Value, p: &mut Program) -> Term {
        let mut span = n["range"].clone();
        let mut args = inner(n).collect::<Vec<_>>();
        let effect = self.effect(n, &mut args, p).unwrap_or_else(|| {
            let kind = text(n, "kind");
            p.gaps.insert(format!("unsupported {kind} at {span}"));
            Effect::Unsupported(kind.into())
        });
        if span.is_null() && n["kind"] == "CXXCtorInitializer" {
            span = n["inner"][0]["range"].clone();
        }
        Term {
            span,
            ty: ty(n).into(),
            effect,
            args: args.into_iter().map(|a| self.term(a, p)).collect(),
        }
    }

    fn effect<'b>(
        &self,
        n: &'b Value,
        args: &mut Vec<&'b Value>,
        p: &mut Program,
    ) -> Option<Effect> {
        use Effect::*;
        let kind = text(n, "kind");
        let count = args.len();
        Some(match kind {
            "CompoundStmt" | "DeclStmt" | "NullStmt" => Sequence,
            "IfStmt"
                if n["isConstexpr"] != true
                    && n["hasInit"] != true
                    && n["isConsteval"] != true
                    && n["hasElse"] != true
                    && count == 2 + usize::from(n["hasVar"] == true) =>
            {
                Branch
            }
            "CXXDefaultInitExpr" if count == 0 || (count == 1 && n["hasRewrittenInit"] == true) => {
                DefaultValue
            }
            "DoStmt" if count == 2 => DoWhile,
            "StringLiteral" if count == 0 => Text,
            "PredefinedExpr" if count == 1 && args[0]["kind"] == "StringLiteral" => Text,
            "CXX11NoReturnAttr" if count == 0 => NoReturn,
            "AttributedStmt" if count == 2 && args[0]["kind"] == "UnlikelyAttr" => {
                args.remove(0);
                Sequence
            }
            "ConditionalOperator" if count == 3 => Conditional,
            "ReturnStmt" if count <= 1 => Return,
            "CXXThrowExpr" => Throw,
            "CXXThisExpr" if count == 0 => This,
            "CXXNullPtrLiteralExpr" if count == 0 => Null,
            "IntegerLiteral" if count == 0 => Integer(n["value"].as_str()?.into()),
            "CXXBoolLiteralExpr" if count == 0 => Boolean(n["value"].as_bool()?),
            "ParmVarDecl" if count == 0 => Parameter(offset(n)?),
            "VarDecl" if count == 1 && n.get("storageClass").is_none() => Local(offset(n)?),
            "DeclRefExpr"
                if count == 0
                    && n["referencedDecl"]["kind"] == "VarDecl"
                    && n["referencedDecl"]["name"] == "nullopt"
                    && self.standard.contains(&(
                        "nullopt".into(),
                        n["referencedDecl"]["id"].as_str()?.to_owned(),
                    )) =>
            {
                Standard("nullopt".into())
            }
            "DeclRefExpr" if count == 0 => {
                Read(*self.locals.get(n["referencedDecl"]["id"].as_str()?)?)
            }
            "MemberExpr" if count == 1 => {
                Member(self.field(n["referencedMemberDecl"].as_str()?, p)?)
            }
            "CXXCtorInitializer" if count == 1 && n["delegatingInit"].is_object() => {
                let key = (
                    ty(args[0]).to_owned(),
                    args[0]["ctorType"]["qualType"].as_str()?.to_owned(),
                );
                let [id] = self.constructors.get(&key)?.as_slice() else {
                    return None;
                };
                *args = inner(args[0]).collect();
                Delegate(self.function(id, p)?)
            }
            "CXXCtorInitializer" if count == 1 => {
                Initialize(self.field(n["anyInit"]["id"].as_str()?, p)?)
            }
            "CXXConstructExpr" | "CXXTemporaryObjectExpr" => {
                Construct(n["ctorType"]["qualType"].as_str()?.into())
            }
            "CXXMemberCallExpr" if count > 0 && args[0]["kind"] == "MemberExpr" => {
                let callee = args[0];
                let [receiver] = super::children(callee) else {
                    return None;
                };
                args[0] = receiver;
                let id = callee["referencedMemberDecl"].as_str()?;
                if let Some((_, decl)) = self.members.get(id) {
                    if decl["virtual"] == true {
                        Virtual {
                            symbol: decl["mangledName"].as_str()?.into(),
                            signature: ty(decl).into(),
                        }
                    } else {
                        Invoke(self.function(id, p)?)
                    }
                } else {
                    ExternalMember(callee["name"].as_str()?.into())
                }
            }
            "CallExpr" | "CXXOperatorCallExpr" if count > 0 => {
                let mut f = args[0];
                while f["kind"] == "ImplicitCastExpr"
                    && matches!(
                        text(f, "castKind"),
                        "FunctionToPointerDecay" | "BuiltinFnToFnPtr"
                    )
                {
                    let [child] = super::children(f) else {
                        return None;
                    };
                    f = child;
                }
                let decl = &f["referencedDecl"];
                if f["kind"] != "DeclRefExpr"
                    || !matches!(text(decl, "kind"), "FunctionDecl" | "CXXMethodDecl")
                {
                    return None;
                }
                let name = decl["name"].as_str()?;
                args.remove(0);
                let found = &f["foundReferencedDecl"];
                let rethrow = name == "rethrow_exception"
                    && self
                        .standard
                        .contains(&(name.to_owned(), decl["id"].as_str()?.to_owned()));
                let template = found["kind"] == "FunctionTemplateDecl"
                    && found["name"] == name
                    && found["id"].as_str().is_some_and(|id| {
                        self.standard.contains(&(name.to_owned(), id.to_owned()))
                    });
                if rethrow || template {
                    Standard(name.into())
                } else {
                    ExternalCall {
                        name: name.into(),
                        signature: ty(decl).into(),
                    }
                }
            }
            "ParenExpr"
            | "ExprWithCleanups"
            | "MaterializeTemporaryExpr"
            | "CXXBindTemporaryExpr"
                if count == 1 =>
            {
                Cast(kind.into())
            }
            "ImplicitCastExpr" | "CStyleCastExpr" | "CXXFunctionalCastExpr" if count == 1 => {
                Cast(n["castKind"].as_str()?.into())
            }
            "UnaryOperator" if count == 1 => Unary(n["opcode"].as_str()?.into()),
            "BinaryOperator" if count == 2 => Binary(n["opcode"].as_str()?.into()),
            _ => return None,
        })
    }
}
