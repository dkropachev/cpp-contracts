#![feature(rustc_private)]

mod boundaries;
mod external;
mod atomic;
mod coverage;
mod specialization;
mod structured;
mod dispatch;
mod cursor;
mod counted;
mod suspension;
mod frame;
mod cleanup;
mod sync;
mod take;
mod reader;
mod effects;
mod preservation;
mod lowering;
mod events;
mod ownership;
mod loans;
mod origins;

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::Safety;
use rustc_interface::interface;
use rustc_middle::mir::{
    self, AssertKind, BasicBlock, BinOp, Body, Local, Operand, Place, Rvalue, StatementKind,
    TerminatorKind, UnOp,
};
use rustc_middle::ty::{self, IntTy, Ty, TyCtxt, TyKind, UintTy};
use rustc_span::{def_id::LocalDefId, Span};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::{self, Command};

const DRIVER_VERSION: &str = env!("CARGO_PKG_VERSION");
const MIR_STAGE: &str = "mir_drops_elaborated_and_const_checked";

// Minimal zero-dependency JSON builder
#[derive(Debug, Clone)]
enum Json {
    Null,
    Bool(bool),
    Int(i128),
    Uint(u128),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    fn obj(entries: Vec<(&str, Json)>) -> Json {
        let mut map = BTreeMap::new();
        for (k, v) in entries {
            map.insert(k.to_string(), v);
        }
        Json::Obj(map)
    }

    // Substituting a MIR local can duplicate an expression on different paths.
    // Give every occurrence a distinct ID in the exported tree.
    fn number_nodes(&mut self, next: &mut usize) {
        match self {
            Json::Obj(map) => {
                if map.contains_key("op") && map.contains_key("id") {
                    map.insert("id".into(), Json::Str(format!("m{next}")));
                    *next += 1;
                }
                for value in map.values_mut() { value.number_nodes(next); }
            }
            Json::Arr(values) => {
                for value in values { value.number_nodes(next); }
            }
            _ => {}
        }
    }

    fn to_string(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    fn write_to(&self, out: &mut String) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => out.push_str(&n.to_string()),
            Json::Uint(n) => out.push_str(&n.to_string()),
            Json::Str(s) => {
                out.push('"');
                for ch in s.chars() {
                    match ch {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
                        c => out.push(c),
                    }
                }
                out.push('"');
            }
            Json::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_to(out);
                }
                out.push(']');
            }
            Json::Obj(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    Json::Str(k.clone()).write_to(out);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

fn span_to_json(tcx: TyCtxt<'_>, span: Span) -> Json {
    let sm = tcx.sess.source_map();
    let lo = sm.lookup_char_pos(span.lo());
    let hi = sm.lookup_char_pos(span.hi());
    let file_lo = lo.file.name.prefer_remapped_unconditionally().to_string();
    let file_hi = hi.file.name.prefer_remapped_unconditionally().to_string();
    let base = lo.file.start_pos.0;
    let off_lo = span.lo().0.saturating_sub(base) as i128;
    let off_hi = span.hi().0.saturating_sub(base) as i128;
    Json::obj(vec![
        (
            "begin",
            Json::obj(vec![
                ("file", Json::Str(file_lo)),
                ("line", Json::Int(lo.line as i128)),
                ("column", Json::Int((lo.col.0 + 1) as i128)),
                ("offset", Json::Int(off_lo)),
            ]),
        ),
        (
            "end",
            Json::obj(vec![
                ("file", Json::Str(file_hi)),
                ("line", Json::Int(hi.line as i128)),
                ("column", Json::Int((hi.col.0 + 1) as i128)),
                ("offset", Json::Int(off_hi)),
            ]),
        ),
    ])
}

// A fieldless, non-dropping enum with unsigned repr is observed by its
// logical discriminant. Keep the mapping alongside the typed MIR receipt.
fn enum_output<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<ty::AdtDef<'tcx>> {
    let TyKind::Adt(def, args) = ty.kind() else { return None; };
    (def.is_enum() && args.is_empty() && !def.has_dtor(tcx)
        && def.variants().iter().all(|v| v.fields.is_empty())
        && matches!(ty.discriminant_ty(tcx).kind(), TyKind::Uint(_))).then_some(*def)
}

fn output_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Json {
    ty_to_json(tcx, if enum_output(tcx, ty).is_some() { ty.discriminant_ty(tcx) } else { ty })
}

fn ty_to_json<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Json {
    match ty.kind() {
        TyKind::Bool => Json::obj(vec![
            ("kind", Json::Str("bool".into())),
            ("bits", Json::Int(1)),
            ("signed", Json::Bool(false)),
        ]),
        TyKind::Uint(u) => {
            let (bits, name) = match u {
                UintTy::U8 => (8, "u8"),
                UintTy::U16 => (16, "u16"),
                UintTy::U32 => (32, "u32"),
                UintTy::U64 => (64, "u64"),
                UintTy::U128 => (128, "u128"),
                UintTy::Usize => (tcx.data_layout.pointer_size().bits() as i128, "usize"),
            };
            Json::obj(vec![
                ("kind", Json::Str("integer".into())),
                ("bits", Json::Int(bits)),
                ("signed", Json::Bool(false)),
                ("source_type", Json::Str(name.into())),
            ])
        }
        TyKind::Int(i) => {
            let (bits, name) = match i {
                IntTy::I8 => (8, "i8"),
                IntTy::I16 => (16, "i16"),
                IntTy::I32 => (32, "i32"),
                IntTy::I64 => (64, "i64"),
                IntTy::I128 => (128, "i128"),
                IntTy::Isize => (tcx.data_layout.pointer_size().bits() as i128, "isize"),
            };
            Json::obj(vec![
                ("kind", Json::Str("integer".into())),
                ("bits", Json::Int(bits)),
                ("signed", Json::Bool(true)),
                ("source_type", Json::Str(name.into())),
            ])
        }
        TyKind::Tuple(elems) if elems.is_empty() => Json::obj(vec![
            ("kind", Json::Str("unit".into())),
            ("source_type", Json::Str("()".into())),
        ]),
        TyKind::Ref(..) => Json::obj(vec![
            ("kind", Json::Str("reference".into())),
            ("source_type", Json::Str(ty.to_string())),
        ]),
        TyKind::RawPtr(..) => Json::obj(vec![
            ("kind", Json::Str("pointer".into())),
            ("source_type", Json::Str(ty.to_string())),
        ]),
        TyKind::Adt(..) => Json::obj(vec![
            ("kind", Json::Str("record".into())),
            ("source_type", Json::Str(ty.to_string())),
        ]),
        _ => Json::obj(vec![
            ("kind", Json::Str("opaque".into())),
            ("source_type", Json::Str(ty.to_string())),
        ]),
    }
}

// Constant folding is limited to operations whose full machine semantics
// are explicit in the extracted expression. The MIR assertions stay in Code.
fn constant_unsigned(expr: &Json) -> Option<u128> {
    let Json::Obj(node) = expr else { return None };
    let Json::Obj(ty) = node.get("type")? else { return None };
    if !matches!(ty.get("signed"), Some(Json::Bool(false))) { return None; }
    let Json::Int(bits) = ty.get("bits")? else { return None };
    let Json::Str(op) = node.get("op")? else { return None };
    if op == "literal" {
        return match node.get("value")? {
            Json::Uint(value) => Some(*value),
            _ => None,
        };
    }
    if op != "binary" { return None; }
    let Json::Obj(domain) = node.get("domain")? else { return None };
    if !matches!(domain.get("overflow"), Some(Json::Str(s)) if s == "modulo-2^bits") {
        return None;
    }
    let Json::Str(operator) = node.get("operator")? else { return None };
    let a = constant_unsigned(node.get("left")?)?;
    let b = constant_unsigned(node.get("right")?)?;
    let value = match operator.as_str() {
        "+" => a.wrapping_add(b),
        "-" => a.wrapping_sub(b),
        "*" => a.wrapping_mul(b),
        _ => return None,
    };
    Some(value & (u128::MAX >> (128 - bits)))
}

fn constant_test(expr: &Json) -> Option<bool> {
    let Json::Obj(node) = expr else { return None };
    let Json::Str(operator) = node.get("operator")? else { return None };
    let a = constant_unsigned(node.get("left")?)?;
    let b = constant_unsigned(node.get("right")?)?;
    Some(match operator.as_str() {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        ">=" => a >= b,
        _ => return None,
    })
}

fn signed_value(tcx: TyCtxt<'_>, kind: IntTy, bits: u128) -> i128 {
    let width = kind.bit_width().unwrap_or(tcx.data_layout.pointer_size().bits());
    let shift = 128 - width;
    ((bits << shift) as i128) >> shift
}

#[derive(Debug, Clone)]
enum SymVal {
    Expr(Json),
    Mutable { parameter: String, value: Json },
    Guard(ownership::Guard),
    Loan(Local),
    Array { shared: bool, elements: Vec<Json> },
    ByteSlice { length: Json, bytes: BTreeMap<u128, Json> },
    // A non-escaping parameter. Only integer fields and shared reads are
    // permitted. Replacing a field updates the path-local symbolic store.
    Projected { shared: bool, record: bool, exclusive: Vec<String>, values: Vec<Json> },
    Enum { shared: bool, tag: Json, payloads: Vec<Option<Json>>, active: Option<usize> },
    Discriminant { source: Local, tag: Json },
    CheckedTuple {
        op: &'static str,
        left: Json,
        right: Json,
        ty: Json,
        span: Span,
        guarded: bool,
    },
}

struct MirLowerer<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    param_map: HashMap<Local, (String, Json)>,
    next_id: usize,
    deps: Vec<Json>,
    unrolled: usize,
    counted: Option<counted::Loop>,
    cleanups: Vec<Json>,
}

impl<'a, 'tcx> MirLowerer<'a, 'tcx> {
    fn fresh_id(&mut self) -> String {
        let id = format!("m{}", self.next_id);
        self.next_id += 1;
        id
    }

    fn eval_operand(&mut self, op: &Operand<'tcx>, env: &HashMap<Local, SymVal>, span: Span) -> Result<Json, String> {
        match op {
            Operand::Copy(place) | Operand::Move(place) => self.eval_place(place, env, span),
            Operand::Constant(box_const) => self.eval_const(&box_const.const_, box_const.span),
            Operand::RuntimeChecks(_) => Err("runtime checks operand is outside the scalar subset".into()),
        }
    }

    fn select_element(&mut self, index: &Json, position: usize, yes: Json, no: Json, span: Span) -> Json {
        let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
        let Json::Obj(ref node) = yes else { unreachable!() };
        let ty = node["type"].clone();
        let condition = Json::obj(vec![
            ("id", Json::Str(self.fresh_id())),
            ("op", Json::Str("binary".into())),
            ("source", span_to_json(self.tcx, span)),
            ("type", bool_ty.clone()),
            ("operator", Json::Str("==".into())),
            ("left", index.clone()),
            ("right", Json::obj(vec![
                ("id", Json::Str(self.fresh_id())),
                ("op", Json::Str("literal".into())),
                ("type", ty_to_json(self.tcx, self.tcx.types.usize)),
                ("source", span_to_json(self.tcx, span)),
                ("value", Json::Uint(position as u128)),
            ])),
            ("domain", Json::obj(vec![
                ("arithmetic", Json::Str("non-arithmetic".into())),
                ("type", bool_ty),
                ("overflow", Json::Str("not-applicable".into())),
            ])),
            ("requires", Json::Arr(vec![])),
            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
        ]);
        Json::obj(vec![
            ("id", Json::Str(self.fresh_id())),
            ("op", Json::Str("conditional".into())),
            ("type", ty),
            ("source", span_to_json(self.tcx, span)),
            ("condition", condition),
            ("then", yes),
            ("else", no),
        ])
    }

    fn eval_place(&mut self, place: &Place<'tcx>, env: &HashMap<Local, SymVal>, span: Span) -> Result<Json, String> {
        if let Some(SymVal::ByteSlice { bytes, .. }) = env.get(&place.local) {
            if let [mir::ProjectionElem::Deref, mir::ProjectionElem::Index(i)] = place.projection.as_ref() {
                let index = self.eval_place(&Place::from(*i), env, span)?;
                if let Json::Obj(node) = index {
                    if let Some(Json::Uint(offset)) = node.get("value") {
                        if let Some(value) = bytes.get(offset) {
                            return Ok(value.clone());
                        }
                    }
                }
            }
            return Err("byte slice reads require a statically known offset".into());
        }
        if let Some(SymVal::Array { shared, elements }) = env.get(&place.local) {
            use mir::ProjectionElem::{Deref, Index};
            let index = match (*shared, place.projection.as_ref()) {
                (false, [Index(i)]) | (true, [Deref, Index(i)]) => self.eval_place(&Place::from(*i), env, span)?,
                _ => return Err("array parameter requires a direct element read".into()),
            };
            // The dominating bounds assertion is retained even for constant
            // indices. Its failure makes the returned expression irrelevant.
            if let Some(i) = constant_unsigned(&index) {
                if let Some(value) = elements.get(i as usize) {
                    return Ok(value.clone());
                }
            }
            let (last, rest) = elements.split_last().ok_or("empty array")?;
            let mut value = last.clone();
            for (i, element) in rest.iter().enumerate().rev() {
                value = self.select_element(&index, i, element.clone(), value, span);
            }
            return Ok(value);
        }
        if let Some(SymVal::Mutable { value, .. }) = env.get(&place.local) {
            if matches!(place.projection.as_ref(), [mir::ProjectionElem::Deref]) {
                return Ok(value.clone());
            }
            return Err("moving or reborrowing an exclusive reference requires a lifetime proof".into());
        }
        if let Some(SymVal::Enum { payloads, active, .. }) = env.get(&place.local) {
            if let [mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _)] = place.projection.as_ref() {
                if *active == Some(variant.index()) && field.index() == 0 {
                    return payloads[variant.index()].clone().ok_or("missing enum payload".into());
                }
            }
            return Err("payload access requires a matching discriminant branch".into());
        }
        if let Some(SymVal::Projected { shared, record, exclusive, values }) = env.get(&place.local) {
            use mir::ProjectionElem::{Deref, Field};
            let index = match (*shared || !exclusive.is_empty(), *record, place.projection.as_ref()) {
                (true, false, [Deref]) => 0,
                (true, true, [Deref, Field(field, _)]) | (false, true, [Field(field, _)]) => field.index(),
                _ => return Err("projected input may only be read as a scalar".into()),
            };
            let mut value = values.get(index).ok_or("unknown input field")?.clone();
            if let Json::Obj(node) = &mut value {
                if matches!(node.get("op"), Some(Json::Str(op)) if op == "parameter") {
                    node.insert("source".into(), span_to_json(self.tcx, span));
                }
            }
            return Ok(value);
        }
        if !place.projection.is_empty() {
            if place.projection.len() == 1 {
                if let mir::ProjectionElem::Field(field_idx, _) = place.projection[0] {
                    if let Some(SymVal::CheckedTuple { op, left, right, ty, span: tspan, guarded }) = env.get(&place.local) {
                        if field_idx.index() == 0 && *guarded {
                            return Ok(Json::obj(vec![
                                ("id", Json::Str(self.fresh_id())),
                                ("op", Json::Str("binary".into())),
                                ("source", span_to_json(self.tcx, *tspan)),
                                ("type", ty.clone()),
                                ("operator", Json::Str((*op).into())),
                                ("left", left.clone()),
                                ("right", right.clone()),
                                (
                                    "domain",
                                    Json::obj(vec![
                                        ("arithmetic", Json::Str("machine".into())),
                                        ("type", ty.clone()),
                                        ("overflow", Json::Str("modulo-2^bits".into())),
                                    ]),
                                ),
                                ("requires", Json::Arr(vec![])),
                                ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                            ]));
                        }
                    }
                }
            }
            return Err(format!("unsupported place projection in MIR at {:?}", span));
        }
        if let Some(sym) = env.get(&place.local) {
            match sym {
                SymVal::Expr(e) => return Ok(e.clone()),
                SymVal::Discriminant { tag, .. } => return Ok(tag.clone()),
                SymVal::Loan(_) | SymVal::Guard(_) => return Err("guard or loan cannot be copied as a scalar".into()),
                SymVal::ByteSlice { .. } | SymVal::Array { .. } | SymVal::Projected { .. } | SymVal::Enum { .. } | SymVal::Mutable { .. } => unreachable!(),
                SymVal::CheckedTuple { .. } => return Err("unexpected direct read of checked-overflow tuple".into()),
            }
        }
        if let Some((param_id, param_ty)) = self.param_map.get(&place.local).cloned() {
            let id = self.fresh_id();
            return Ok(Json::obj(vec![
                ("id", Json::Str(id)),
                ("op", Json::Str("parameter".into())),
                ("source", span_to_json(self.tcx, span)),
                ("type", param_ty),
                ("parameter", Json::Str(param_id)),
                (
                    "requires",
                    Json::Arr(vec![
                        Json::Str("object-alive".into()),
                        Json::Str("initialized".into()),
                    ]),
                ),
            ]));
        }
        Err(format!("read of uninitialized or unsupported local {:?}", place.local))
    }

    fn eval_const(&mut self, c: &mir::Const<'tcx>, span: Span) -> Result<Json, String> {
        let ty = c.ty();
        let val = c.try_eval_bits(self.tcx, ty::TypingEnv::fully_monomorphized());
        match (ty.kind(), val) {
            (TyKind::Bool, Some(bits)) => Ok(Json::obj(vec![
                ("id", Json::Str(self.fresh_id())),
                ("op", Json::Str("literal".into())),
                ("source", span_to_json(self.tcx, span)),
                ("type", ty_to_json(self.tcx, ty)),
                ("value", Json::Bool(bits != 0)),
            ])),
            (TyKind::Int(kind), Some(bits)) => {
                let value = signed_value(self.tcx, *kind, bits);
                Ok(Json::obj(vec![
                    ("id", Json::Str(self.fresh_id())),
                    ("op", Json::Str("literal".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ty_to_json(self.tcx, ty)),
                    ("value", Json::Int(value)),
                ]))
            }
            (TyKind::Uint(_), Some(bits)) => Ok(Json::obj(vec![
                ("id", Json::Str(self.fresh_id())),
                ("op", Json::Str("literal".into())),
                ("source", span_to_json(self.tcx, span)),
                ("type", ty_to_json(self.tcx, ty)),
                ("value", Json::Uint(bits)),
            ])),
            _ => Err(format!("unsupported constant `{c}` of type `{ty}`")),
        }
    }

    fn slice_length(op: &Operand<'tcx>, env: &HashMap<Local, SymVal>) -> Result<Json, String> {
        if let Operand::Copy(place) | Operand::Move(place) = op {
            if place.projection.is_empty() {
                if let Some(SymVal::ByteSlice { length, .. }) = env.get(&place.local) {
                    return Ok(length.clone());
                }
            }
        }
        Err("metadata requires a supported byte slice".into())
    }

    fn eval_rvalue(&mut self, rvalue: &Rvalue<'tcx>, target_ty: Ty<'tcx>, env: &HashMap<Local, SymVal>, span: Span) -> Result<SymVal, String> {
        match rvalue {
            Rvalue::Ref(_, mir::BorrowKind::Shared, place)
                if matches!(place.projection.as_ref(), [mir::ProjectionElem::Deref]) => {
                match env.get(&place.local) {
                    Some(slice @ SymVal::ByteSlice { .. }) => Ok(slice.clone()),
                    _ => Err("unmodelled shared reborrow".into()),
                }
            }
            Rvalue::UnaryOp(UnOp::PtrMetadata, op) => {
                Ok(SymVal::Expr(Self::slice_length(op, env)?))
            }
            Rvalue::Discriminant(place) => {
                let Some(SymVal::Enum { shared, tag, .. }) = env.get(&place.local) else {
                    return Err("discriminant requires a supported enum input".into());
                };
                if !matches!((*shared, place.projection.as_ref()),
                    (false, []) | (true, [mir::ProjectionElem::Deref])) {
                    return Err("enum discriminant must refer to the original input".into());
                }
                Ok(SymVal::Discriminant { source: place.local, tag: tag.clone() })
            }
            Rvalue::Use(op, _) => Ok(SymVal::Expr(self.eval_operand(op, env, span)?)),
            Rvalue::UnaryOp(UnOp::Not, op) => {
                let operand = self.eval_operand(op, env, span)?;
                let ty_j = ty_to_json(self.tcx, target_ty);
                if matches!(target_ty.kind(), TyKind::Bool) {
                    Ok(SymVal::Expr(Json::obj(vec![
                        ("id", Json::Str(self.fresh_id())),
                        ("op", Json::Str("unary".into())),
                        ("source", span_to_json(self.tcx, span)),
                        ("type", ty_j.clone()),
                        ("operator", Json::Str("!".into())),
                        ("operand", operand),
                        (
                            "domain",
                            Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", ty_j),
                                ("overflow", Json::Str("not-applicable".into())),
                            ]),
                        ),
                        ("requires", Json::Arr(vec![])),
                        ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                    ])))
                } else if let TyKind::Uint(kind) = target_ty.kind() {
                    let width = kind.bit_width().unwrap_or(self.tcx.data_layout.pointer_size().bits());
                    let source = span_to_json(self.tcx, span);
                    let mask = Json::obj(vec![
                        ("id", Json::Str(self.fresh_id())),
                        ("op", Json::Str("literal".into())),
                        ("source", source.clone()),
                        ("type", ty_j.clone()),
                        ("value", Json::Uint(u128::MAX >> (128 - width))),
                    ]);
                    Ok(SymVal::Expr(Json::obj(vec![
                        ("id", Json::Str(self.fresh_id())),
                        ("op", Json::Str("binary".into())),
                        ("source", source),
                        ("type", ty_j.clone()),
                        ("operator", Json::Str("^".into())),
                        ("left", operand),
                        ("right", mask),
                        ("domain", Json::obj(vec![
                            ("arithmetic", Json::Str("machine".into())),
                            ("type", ty_j),
                            ("overflow", Json::Str("not-applicable".into())),
                        ])),
                        ("requires", Json::Arr(vec![])),
                        ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                    ])))
                } else {
                    Err(format!("bitwise not on `{target_ty}` is unsupported"))
                }
            }
            Rvalue::UnaryOp(UnOp::Neg, op) if matches!(target_ty.kind(), TyKind::Int(_)) => {
                let operand = self.eval_operand(op, env, span)?;
                let ty = ty_to_json(self.tcx, target_ty);
                Ok(SymVal::Expr(Json::obj(vec![
                    ("id", Json::Str(self.fresh_id())),
                    ("op", Json::Str("unary".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ty.clone()),
                    ("operator", Json::Str("-".into())),
                    ("operand", operand),
                    ("domain", Json::obj(vec![
                        ("arithmetic", Json::Str("machine".into())),
                        ("type", ty),
                        ("overflow", Json::Str("modulo-2^bits".into())),
                    ])),
                    ("requires", Json::Arr(vec![])),
                    ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                ])))
            }
            Rvalue::UnaryOp(unop, _) => Err(format!("unary operator `{unop:?}` is outside the unsigned scalar subset")),
            Rvalue::BinaryOp(binop, operands) => {
                let (lhs_op, rhs_op) = operands.as_ref();
                let lhs = self.eval_operand(lhs_op, env, span)?;
                let rhs = self.eval_operand(rhs_op, env, span)?;
                match binop {
                    BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow => {
                        let op_str = match binop {
                            BinOp::AddWithOverflow => "+",
                            BinOp::SubWithOverflow => "-",
                            BinOp::MulWithOverflow => "*",
                            _ => unreachable!(),
                        };
                        let elem_ty = match target_ty.kind() {
                            TyKind::Tuple(elems) if elems.len() == 2 && matches!(elems[0].kind(), TyKind::Uint(_) | TyKind::Int(_)) => {
                                ty_to_json(self.tcx, elems[0])
                            }
                            _ => return Err("unexpected type for *WithOverflow".into()),
                        };
                        Ok(SymVal::CheckedTuple {
                            op: op_str,
                            left: lhs,
                            right: rhs,
                            ty: elem_ty,
                            span,
                            guarded: false,
                        })
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::AddUnchecked | BinOp::SubUnchecked | BinOp::MulUnchecked => {
                        let op_str = match binop {
                            BinOp::Add | BinOp::AddUnchecked => "+",
                            BinOp::Sub | BinOp::SubUnchecked => "-",
                            BinOp::Mul | BinOp::MulUnchecked => "*",
                            _ => unreachable!(),
                        };
                        let ty_j = ty_to_json(self.tcx, target_ty);
                        let unchecked = matches!(binop, BinOp::AddUnchecked | BinOp::SubUnchecked | BinOp::MulUnchecked);
                        if unchecked || !matches!(target_ty.kind(), TyKind::Uint(_) | TyKind::Int(_)) {
                            return Err(format!("unsupported arithmetic `{binop:?}` on `{target_ty}`"));
                        }
                        // With overflow checking rustc emits *WithOverflow and a separate assert.
                        // A plain integer operation computes the low bits of the result.
                        Ok(SymVal::Expr(Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_j.clone()),
                            ("operator", Json::Str(op_str.into())),
                            ("left", lhs),
                            ("right", rhs),
                            (
                                "domain",
                                Json::obj(vec![
                                    ("arithmetic", Json::Str("machine".into())),
                                    ("type", ty_j),
                                    ("overflow", Json::Str("modulo-2^bits".into())),
                                ]),
                            ),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ])))
                    }
                    BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr => {
                        if !matches!(target_ty.kind(), TyKind::Uint(_) | TyKind::Int(_)) {
                            return Err(format!("unsupported integer operation on `{target_ty}`"));
                        }
                        let (operator, overflow, requires) = match binop {
                            BinOp::Div => ("/", "not-applicable", vec![Json::Str("nonzero-divisor".into())]),
                            BinOp::Rem => ("%", "not-applicable", vec![Json::Str("nonzero-divisor".into())]),
                            BinOp::Shl => ("<<", "masked-shift", vec![]),
                            BinOp::Shr => (">>", "masked-shift", vec![]),
                            _ => unreachable!(),
                        };
                        let ty = ty_to_json(self.tcx, target_ty);
                        Ok(SymVal::Expr(Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty.clone()),
                            ("operator", Json::Str(operator.into())),
                            ("left", lhs),
                            ("right", rhs),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("machine".into())),
                                ("type", ty),
                                ("overflow", Json::Str(overflow.into())),
                            ])),
                            ("requires", Json::Arr(requires)),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ])))
                    }
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
                    | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let boolean_and = matches!(binop, BinOp::BitAnd) && matches!(target_ty.kind(), TyKind::Bool);
                        let bitwise = !boolean_and && matches!(binop, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor);
                        if bitwise && !matches!(target_ty.kind(), TyKind::Uint(_) | TyKind::Int(_)) {
                            return Err(format!("bitwise operator on `{target_ty}` needs a checked representation"));
                        }
                        let op_str = match binop {
                            BinOp::BitAnd if boolean_and => "&&",
                            BinOp::BitAnd => "&",
                            BinOp::BitOr => "|",
                            BinOp::BitXor => "^",
                            BinOp::Eq => "==",
                            BinOp::Ne => "!=",
                            BinOp::Lt => "<",
                            BinOp::Le => "<=",
                            BinOp::Gt => ">",
                            BinOp::Ge => ">=",
                            _ => unreachable!(),
                        };
                        let ty_j = ty_to_json(self.tcx, target_ty);
                        Ok(SymVal::Expr(Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_j.clone()),
                            ("operator", Json::Str(op_str.into())),
                            ("left", lhs),
                            ("right", rhs),
                            (
                                "domain",
                                Json::obj(vec![
                                    ("arithmetic", Json::Str(if bitwise { "machine" } else { "non-arithmetic" }.into())),
                                    ("type", ty_j),
                                    ("overflow", Json::Str("not-applicable".into())),
                                ]),
                            ),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ])))
                    }
                    other => Err(format!("binary operator `{other:?}` is outside the scalar subset")),
                }
            }
            Rvalue::Cast(mir::CastKind::IntToInt, op, dest_ty) => {
                let src_ty = op.ty(self.body, self.tcx);
                if matches!(src_ty.kind(), TyKind::Uint(_) | TyKind::Int(_)) && matches!(dest_ty.kind(), TyKind::Uint(_) | TyKind::Int(_)) {
                    let inner = self.eval_operand(op, env, span)?;
                    Ok(SymVal::Expr(Json::obj(vec![
                        ("id", Json::Str(self.fresh_id())),
                        ("op", Json::Str("convert".into())),
                        ("source", span_to_json(self.tcx, span)),
                        ("type", ty_to_json(self.tcx, *dest_ty)),
                        ("value", inner),
                        ("rule", Json::Str("congruent-modulo-destination-width".into())),
                        ("requires", Json::Arr(vec![])),
                        ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                    ])))
                } else {
                    Err(format!("integer cast `{src_ty} as {dest_ty}` is outside integer scalar conversions"))
                }
            }
            other => Err(format!("unsupported MIR rvalue `{other:?}`")),
        }
    }

    // Each path owns its symbolic state. Move it along single successors
    // and clone only where sibling paths need independent bindings.
    fn lower_block(
        &mut self,
        bb: BasicBlock,
        mut local_env: HashMap<Local, SymVal>,
        visiting: &mut HashSet<BasicBlock>,
    ) -> Result<Json, String> {
        let backedge = !visiting.insert(bb);
        if backedge {
            if self.unrolled >= 8 {
                return Err("loop requires an invariant beyond the unrolling budget".into());
            }
            self.unrolled += 1;
        }
        let data = &self.body.basic_blocks[bb];
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::Nop
                | StatementKind::FakeRead(..)
                | StatementKind::PlaceMention(_)
                | StatementKind::AscribeUserType(..)
                | StatementKind::Coverage(_)
                | StatementKind::ConstEvalCounter => {}
                StatementKind::Assign(assign) => {
                    let (place, rvalue) = assign.as_ref();
                    if ownership::assignment(self.tcx, self.body, *place, rvalue, &mut local_env, stmt.source_info.span)? {
                        continue;
                    }
                    if let [mir::ProjectionElem::Index(i)] = place.projection.as_ref() {
                        let span = stmt.source_info.span;
                        let index = self.eval_place(&Place::from(*i), &local_env, span)?;
                        let ty = place.ty(self.body, self.tcx).ty;
                        let SymVal::Expr(value) = self.eval_rvalue(rvalue, ty, &local_env, span)? else {
                            return Err("array update requires an integer".into());
                        };
                        let Some(SymVal::Array { shared: false, elements }) = local_env.get_mut(&place.local) else {
                            return Err("array update requires an owned input".into());
                        };
                        for (n, element) in elements.iter_mut().enumerate() {
                            *element = self.select_element(&index, n, value.clone(), element.clone(), span);
                        }
                        continue;
                    }
                    if let Some(SymVal::Mutable { .. }) = local_env.get(&place.local) {
                        if !matches!(place.projection.as_ref(), [mir::ProjectionElem::Deref]) {
                            return Err("exclusive input may only be written through its dereference".into());
                        }
                        let ty = place.ty(self.body, self.tcx).ty;
                        let SymVal::Expr(new_value) = self.eval_rvalue(rvalue, ty, &local_env, stmt.source_info.span)? else {
                            return Err("exclusive write requires an integer".into());
                        };
                        let Some(SymVal::Mutable { value, .. }) = local_env.get_mut(&place.local) else { unreachable!() };
                        *value = new_value;
                        continue;
                    }
                    if let Some(SymVal::Projected { exclusive, .. }) = local_env.get(&place.local) {
                        if !exclusive.is_empty() {
                            let [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(field, ty)] =
                                place.projection.as_ref() else {
                                return Err("exclusive record requires a direct field update".into());
                            };
                            let SymVal::Expr(value) = self.eval_rvalue(rvalue, *ty, &local_env, stmt.source_info.span)? else {
                                return Err("record update requires a scalar value".into());
                            };
                            let Some(SymVal::Projected { values, .. }) = local_env.get_mut(&place.local) else { unreachable!() };
                            *values.get_mut(field.index()).ok_or("unknown exclusive field")? = value;
                            continue;
                        }
                    }
                    if let [mir::ProjectionElem::Field(field, ty)] = place.projection.as_ref() {
                        let SymVal::Expr(value) = self.eval_rvalue(rvalue, *ty, &local_env, stmt.source_info.span)? else {
                            return Err("field update must store an integer".into());
                        };
                        let Some(SymVal::Projected { shared: false, record: true, values, .. }) = local_env.get_mut(&place.local) else {
                            return Err("field update requires an owned scalar record".into());
                        };
                        *values.get_mut(field.index()).ok_or("unknown field in assignment")? = value;
                        continue;
                    }
                    if !place.projection.is_empty() {
                        visiting.remove(&bb);
                        return Err("assignment to projected place (field/deref/index) is outside the scalar fragment".into());
                    }
                    let target_ty = self.body.local_decls[place.local].ty;
                    if place.local == mir::RETURN_PLACE {
                        if let Some(def) = enum_output(self.tcx, target_ty) {
                            let Rvalue::Aggregate(kind, _) = rvalue else {
                                return Err("enum result requires a direct constructor".into());
                            };
                            let mir::AggregateKind::Adt(_, variant, ..) = **kind else {
                                return Err("expected an enum constructor".into());
                            };
                            local_env.insert(place.local, SymVal::Expr(Json::obj(vec![
                                ("id", Json::Str(self.fresh_id())),
                                ("op", Json::Str("literal".into())),
                                ("source", span_to_json(self.tcx, stmt.source_info.span)),
                                ("type", output_type(self.tcx, target_ty)),
                                ("value", Json::Uint(def.discriminant_for_variant(self.tcx, variant).val)),
                            ])));
                            continue;
                        }
                    }
                    if *place == Place::from(mir::RETURN_PLACE) && target_ty.is_unit()
                        && matches!(rvalue, Rvalue::Use(Operand::Constant(_), _)) {
                        local_env.insert(place.local, SymVal::Expr(Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, stmt.source_info.span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.u8)),
                            ("value", Json::Uint(0)),
                        ])));
                        continue;
                    }
                    // Rust assigns () to a temporary at the end of a branch
                    // used as a statement. It cannot carry scalar state.
                    if target_ty.is_unit() && place.local != mir::RETURN_PLACE
                        && matches!(rvalue, Rvalue::Use(Operand::Constant(_), _)) {
                        continue;
                    }
                    let val = match self.eval_rvalue(rvalue, target_ty, &local_env, stmt.source_info.span) {
                        Ok(v) => v,
                        Err(e) => {
                            visiting.remove(&bb);
                            return Err(e);
                        }
                    };
                    local_env.insert(place.local, val);
                }
                other => {
                    visiting.remove(&bb);
                    return Err(format!("unsupported MIR statement `{other:?}`"));
                }
            }
        }

        let term = data.terminator();
        if backedge {
            // Resolve a repeated header only with a closed, typed integer
            // comparison. Never turn exhaustion into an assumed loop exit.
            if let TerminatorKind::SwitchInt { discr, targets } = &term.kind {
                let condition = self.eval_operand(discr, &local_env, term.source_info.span)?;
                if let Some(value) = constant_test(&condition) {
                    return self.lower_block(targets.target_for_value(value as u128), local_env, &mut HashSet::from([bb]));
                }
            }
            return Err("loop header requires an inductive invariant".into());
        }
        let result = match &term.kind {
            TerminatorKind::Goto { target } => self.lower_block(*target, local_env, visiting),
            TerminatorKind::Return => {
                if local_env.values().any(|value| matches!(value, SymVal::Loan(_) | SymVal::Guard(_))) {
                    return Err("a live loan or guard escaped cleanup".into());
                }
                let ret_place = Place::from(Local::from_usize(0));
                let ret_val = self.eval_place(&ret_place, &local_env, term.source_info.span)?;
                let mut result = vec![
                    ("id", Json::Str(self.fresh_id())),
                    ("op", Json::Str("return".into())),
                    ("source", span_to_json(self.tcx, term.source_info.span)),
                    ("type", output_type(self.tcx, self.body.return_ty())),
                    ("value", ret_val),
                ];
                let mut state = BTreeMap::new();
                for sym in local_env.values() {
                    match sym {
                        SymVal::Mutable { parameter, value } => {
                            state.insert(parameter.clone(), value.clone());
                        }
                        SymVal::Projected { exclusive, values, .. } => {
                            state.extend(exclusive.iter().cloned().zip(values.iter().cloned()));
                        }
                        _ => {}
                    }
                }
                if !state.is_empty() {
                    result.push(("state", Json::Obj(state)));
                }
                Ok(Json::obj(result))
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                let discr_ty = discr.ty(self.body, self.tcx);
                if matches!(discr_ty.kind(), TyKind::Uint(_) | TyKind::Int(_)) {
                    let span = term.source_info.span;
                    let value = self.eval_operand(discr, &local_env, span)?;
                    // Only valid variant tags inhabit the source type. Select
                    // every inhabited arm, including any wildcard, and refine
                    // the active payload before lowering that arm.
                    let source = match discr {
                        Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => match local_env.get(&p.local) {
                            Some(SymVal::Discriminant { source, .. }) => Some(*source),
                            _ => None,
                        },
                        _ => None,
                    };
                    let mut arms: Vec<_> = if let Some(local) = source {
                        let Some(SymVal::Enum { payloads, .. }) = local_env.get(&local) else {
                            return Err("enum changed between discriminant and switch".into());
                        };
                        (0..payloads.len() as u128).map(|i| (i, targets.target_for_value(i))).collect()
                    } else {
                        targets.iter().collect()
                    };
                    let mut arm = |this: &mut Self, bits: u128, target| {
                        let mut branch = local_env.clone();
                        if let Some(local) = source {
                            if let Some(SymVal::Enum { active, .. }) = branch.get_mut(&local) {
                                *active = Some(bits as usize);
                            }
                        }
                        this.lower_block(target, branch, visiting)
                    };
                    let mut cases = if source.is_some() {
                        let (bits, target) = arms.pop().ok_or("empty enum")?;
                        arm(self, bits, target)?
                    } else {
                        arm(self, 0, targets.otherwise())?
                    };
                    let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                    for (bits, target) in arms {
                        let literal = match discr_ty.kind() {
                            TyKind::Int(kind) => Json::Int(signed_value(self.tcx, *kind, bits)),
                            _ => Json::Uint(bits),
                        };
                        let condition = Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str("==".into())),
                            ("left", value.clone()),
                            ("right", Json::obj(vec![
                                ("id", Json::Str(self.fresh_id())),
                                ("op", Json::Str("literal".into())),
                                ("type", ty_to_json(self.tcx, discr_ty)),
                                ("source", span_to_json(self.tcx, span)),
                                ("value", literal),
                            ])),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", bool_ty.clone()),
                                ("overflow", Json::Str("not-applicable".into())),
                            ])),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ]);
                        cases = Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("if".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", output_type(self.tcx, self.body.return_ty())),
                            ("condition", condition),
                            ("then", arm(self, bits, target)?),
                            ("else", cases),
                        ]);
                    }
                    Ok(cases)
                } else if !matches!(discr_ty.kind(), TyKind::Bool) {
                    Err(format!("non-boolean switchInt on `{discr_ty}` is outside the scalar subset"))
                } else {
                    let cond = self.eval_operand(discr, &local_env, term.source_info.span)?;
                    if let Some(value) = constant_test(&cond) {
                        let next = self.lower_block(targets.target_for_value(value as u128), local_env, visiting);
                        visiting.remove(&bb);
                        return next;
                    }
                    let mut false_bb = None;
                    let mut true_bb = None;
                    for (val, target) in targets.iter() {
                        if val == 0 {
                            false_bb = Some(target);
                        } else if val == 1 {
                            true_bb = Some(target);
                        }
                    }
                    let otherwise = targets.otherwise();
                    let then_bb = true_bb.unwrap_or(otherwise);
                    let else_bb = false_bb.unwrap_or(otherwise);
                    let then_stmt = if let Some(info) = self.counted.as_ref().filter(|info| info.header == bb) {
                        // The inductive obligation proves termination at the bound
                        // on this arm, including safety of every checked addition.
                        let (counter, bound) = (info.counter, info.bound);
                        let mut done = local_env.clone();
                        let value = self.eval_place(&Place::from(bound), &local_env, term.source_info.span)?;
                        done.insert(counter, SymVal::Expr(value));
                        self.lower_block(else_bb, done, visiting)?
                    } else {
                        self.lower_block(then_bb, local_env.clone(), visiting)?
                    };
                    let else_stmt = self.lower_block(else_bb, local_env, visiting)?;
                    Ok(Json::obj(vec![
                        ("id", Json::Str(self.fresh_id())),
                        ("op", Json::Str("if".into())),
                        ("source", span_to_json(self.tcx, term.source_info.span)),
                        ("type", output_type(self.tcx, self.body.return_ty())),
                        ("condition", cond),
                        ("then", then_stmt),
                        ("else", else_stmt),
                    ]))
                }
            }
            TerminatorKind::Assert { cond, expected, msg, target, .. } => {
                // Preserve the assertion independently of subsequent reads of
                // the result. Even a discarded addition can panic.
                let condition = match &**msg {
                    AssertKind::Overflow(BinOp::Add | BinOp::Sub | BinOp::Mul, ..) if !*expected => {
                        let (Operand::Copy(place) | Operand::Move(place)) = cond else {
                            return Err("overflow assert requires a checked MIR tuple".into());
                        };
                        if !matches!(place.projection.as_ref(), [mir::ProjectionElem::Field(f, _)] if f.index() == 1) {
                            return Err("overflow assert does not read the overflow flag".into());
                        }
                        let Some(SymVal::CheckedTuple { op, left, right, ty, guarded, .. }) =
                            local_env.get_mut(&place.local) else {
                            return Err("missing checked arithmetic for overflow assertion".into());
                        };
                        *guarded = true;
                        Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("fits".into())),
                            ("type", ty_to_json(self.tcx, self.tcx.types.bool)),
                            ("source", span_to_json(self.tcx, term.source_info.span)),
                            ("machine", ty.clone()),
                            ("operator", Json::Str((*op).into())),
                            ("left", left.clone()),
                            ("right", right.clone()),
                        ])
                    }
                    AssertKind::BoundsCheck { .. } | AssertKind::Overflow(BinOp::Shl | BinOp::Shr, ..) if *expected => {
                        self.eval_operand(cond, &local_env, term.source_info.span)?
                    }
                    AssertKind::DivisionByZero(_) | AssertKind::RemainderByZero(_) | AssertKind::OverflowNeg(_)
                    | AssertKind::Overflow(BinOp::Div | BinOp::Rem, ..) if !*expected => {
                        let test = self.eval_operand(cond, &local_env, term.source_info.span)?;
                        let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                        Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("unary".into())),
                            ("source", span_to_json(self.tcx, term.source_info.span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str("!".into())),
                            ("operand", test),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", bool_ty),
                                ("overflow", Json::Str("not-applicable".into())),
                            ])),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ])
                    }
                    other => return Err(format!("abnormal runtime assert `{other:?}` is outside the scalar subset")),
                };
                let next = self.lower_block(*target, local_env, visiting)?;
                Ok(Json::obj(vec![
                    ("id", Json::Str(self.fresh_id())),
                    ("op", Json::Str("assert".into())),
                    ("source", span_to_json(self.tcx, term.source_info.span)),
                    ("type", output_type(self.tcx, self.body.return_ty())),
                    ("condition", condition),
                    ("failure", Json::Str("panic".into())),
                    ("then", next),
                ]))
            }
            TerminatorKind::Call { func, args, destination, target, .. } => {
                let func_ty = func.ty(self.body, self.tcx);
                if let TyKind::FnDef(callee_def_id, _substs) = func_ty.kind() {
                    let callee_path = self.tcx.def_path_str(*callee_def_id);
                    let krate = self.tcx.crate_name(callee_def_id.krate).to_string();
                    let wrapping_op = if krate == "core" {
                        if callee_path.ends_with("::wrapping_add") {
                            Some("+")
                        } else if callee_path.ends_with("::wrapping_sub") {
                            Some("-")
                        } else if callee_path.ends_with("::wrapping_mul") {
                            Some("*")
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if self.tcx.is_diagnostic_item(rustc_span::sym::mem_drop, *callee_def_id) {
                        let Some(Operand::Move(arg)) = args.first().map(|a| &a.node) else {
                            return Err("explicit drop must consume one owner".into());
                        };
                        let owner = arg.as_local().ok_or("explicit drop requires a local")?;
                        self.cleanups.push(ownership::destroy(self.tcx, &mut local_env, owner, term.source_info.span, true)?);
                        if !destination.projection.is_empty() { return Err("projected drop destination".into()); }
                        local_env.insert(destination.local, SymVal::Expr(Json::obj(vec![
                            ("id", Json::Str(self.fresh_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, term.source_info.span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.u8)),
                            ("value", Json::Uint(0)),
                        ])));
                        self.lower_block(target.ok_or("missing drop continuation")?, local_env, visiting)
                    } else if nonzero_get(self.tcx, self.body, &term.kind) {
                        let dest = destination.as_local().ok_or("projected NonZero result")?;
                        let value = self.eval_operand(&args[0].node, &local_env, term.source_info.span)?;
                        local_env.insert(dest, SymVal::Expr(value));
                        self.lower_block(target.ok_or("missing NonZero continuation")?, local_env, visiting)
                    } else if Some(*callee_def_id) == self.tcx.lang_items().slice_len_fn() {
                        if args.len() != 1 || !destination.projection.is_empty() {
                            return Err("unexpected slice length call".into());
                        }
                        let length = Self::slice_length(&args[0].node, &local_env)?;
                        local_env.insert(destination.local, SymVal::Expr(length));
                        self.lower_block(target.ok_or("missing slice length continuation")?, local_env, visiting)
                    } else if let (Some(op_str), Some(next_bb)) = (wrapping_op, *target) {
                        if args.len() != 2 || !destination.projection.is_empty() {
                            Err(format!("unexpected wrapping call shape for `{callee_path}`"))
                        } else {
                            let dest_ty = self.body.local_decls[destination.local].ty;
                            if !matches!(dest_ty.kind(), TyKind::Uint(_) | TyKind::Int(_)) {
                                Err(format!("wrapping call on non-integer type `{dest_ty}` is unsupported"))
                            } else {
                                let lhs = self.eval_operand(&args[0].node, &local_env, term.source_info.span)?;
                                let rhs = self.eval_operand(&args[1].node, &local_env, term.source_info.span)?;
                                let ty_j = ty_to_json(self.tcx, dest_ty);
                                let expr = Json::obj(vec![
                                    ("id", Json::Str(self.fresh_id())),
                                    ("op", Json::Str("binary".into())),
                                    ("source", span_to_json(self.tcx, term.source_info.span)),
                                    ("type", ty_j.clone()),
                                    ("operator", Json::Str(op_str.into())),
                                    ("left", lhs),
                                    ("right", rhs),
                                    (
                                        "domain",
                                        Json::obj(vec![
                                            ("arithmetic", Json::Str("machine".into())),
                                            ("type", ty_j),
                                            ("overflow", Json::Str("modulo-2^bits".into())),
                                        ]),
                                    ),
                                    ("requires", Json::Arr(vec![])),
                                    ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                                ]);
                                local_env.insert(destination.local, SymVal::Expr(expr));
                                self.lower_block(next_bb, local_env, visiting)
                            }
                        }
                    } else if callee_def_id.as_local().is_some_and(|local| {
                        self.tcx.generics_of(*callee_def_id).count() == 0
                            && !extract_doc_contracts(self.tcx, local).is_empty()
                    }) {
                        let Some(next) = *target else {
                            return Err("non-returning call requires an outcome proof".into());
                        };
                        if !destination.projection.is_empty() || matches!(local_env.get(&destination.local),
                            Some(SymVal::Mutable { .. })) {
                            return Err("projected call result requires an effect model".into());
                        }
                        let span = term.source_info.span;
                        let slot = self.fresh_id();
                        let ty = ty_to_json(self.tcx, self.body.local_decls[destination.local].ty);
                        let values = args.iter().map(|arg|
                            self.eval_operand(&arg.node, &local_env, arg.span)
                        ).collect::<Result<Vec<_>, _>>()?;
                        local_env.insert(destination.local, SymVal::Expr(Json::obj(vec![
                            ("op", Json::Str("call-result".into())),
                            ("slot", Json::Str(slot.clone())),
                            ("type", ty.clone()),
                        ])));
                        // Retain even a call whose result is discarded. Its
                        // preconditions and panic paths still apply.
                        Ok(Json::obj(vec![
                            ("op", Json::Str("invoke".into())),
                            ("callee", Json::Str(format!("{}", self.tcx.def_path_hash(*callee_def_id).0))),
                            ("slot", Json::Str(slot)),
                            ("arguments", Json::Arr(values)),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty),
                            ("then", self.lower_block(next, local_env, visiting)?),
                        ]))
                    } else {
                        let dep_kind = if callee_def_id.is_local() { "internal" } else { "external" };
                        let def_hash = format!("{}", self.tcx.def_path_hash(*callee_def_id).0);
                        self.deps.push(Json::obj(vec![
                            ("callee_path", Json::Str(callee_path.clone())),
                            ("crate_name", Json::Str(krate)),
                            ("def_hash", Json::Str(def_hash)),
                            ("kind", Json::Str(dep_kind.into())),
                        ]));
                        Err(format!("function call `{callee_path}` is outside the scalar fragment"))
                    }
                } else {
                    Err("indirect function call is outside the scalar fragment".into())
                }
            }
            TerminatorKind::Drop { place, target, .. } => {
                let ty = place.ty(self.body, self.tcx).ty;
                let typing_env = ty::TypingEnv::post_analysis(self.tcx, self.body.source.def_id());
                if place.projection.is_empty() && matches!(local_env.get(&place.local), Some(SymVal::Guard(_))) {
                    self.cleanups.push(ownership::destroy(self.tcx, &mut local_env, place.local, term.source_info.span, false)?);
                } else if ty.needs_drop(self.tcx, typing_env) {
                    return Err(format!("destruction of `{ty}` requires a checked cleanup model"));
                }
                self.lower_block(*target, local_env, visiting)
            }
            other => Err(format!("unsupported MIR terminator `{other:?}`")),
        };

        visiting.remove(&bb);
        result
    }
}

fn nonzero_unsigned<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let TyKind::Adt(def, args) = ty.kind() else { return None; };
    if !tcx.is_diagnostic_item(rustc_span::sym::NonZero, def.did()) {
        return None;
    }
    args.types().next().filter(|t| matches!(t.kind(), TyKind::Uint(_)))
}

fn nonzero_get<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, term: &TerminatorKind<'tcx>) -> bool {
    let TerminatorKind::Call { func, args, destination, .. } = term else { return false; };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else { return false; };
    args.len() == 1 && tcx.crate_name(id.krate).as_str() == "core"
        && tcx.trait_of_assoc(id).is_none()
        && tcx.opt_item_name(id).is_some_and(|name| name.as_str() == "get")
        && nonzero_unsigned(tcx, args[0].node.ty(body, tcx)) == Some(destination.ty(body, tcx).ty)
}

fn collect_all_callees<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Vec<Json> {
    let mut seen = HashSet::new();
    let mut deps = Vec::new();
    for bb_data in body.basic_blocks.iter() {
        if let TerminatorKind::Call { func, .. } = &bb_data.terminator().kind {
            let func_ty = func.ty(body, tcx);
            if let TyKind::FnDef(callee_def_id, _) = func_ty.kind() {
                let callee_path = tcx.def_path_str(*callee_def_id);
                let krate = tcx.crate_name(callee_def_id.krate).to_string();
                if Some(*callee_def_id) == tcx.lang_items().slice_len_fn()
                    || nonzero_get(tcx, body, &bb_data.terminator().kind) {
                    continue;
                }
                if krate == "core"
                    && (callee_path.ends_with("::wrapping_add")
                        || callee_path.ends_with("::wrapping_sub")
                        || callee_path.ends_with("::wrapping_mul"))
                {
                    continue;
                }
                let def_hash = format!("{}", tcx.def_path_hash(*callee_def_id).0);
                if seen.insert(def_hash.clone()) {
                    let dep_kind = if callee_def_id.is_local() { "internal" } else { "external" };
                    deps.push(Json::obj(vec![
                        ("callee_path", Json::Str(callee_path)),
                        ("crate_name", Json::Str(krate)),
                        ("def_hash", Json::Str(def_hash)),
                        ("kind", Json::Str(dep_kind.into())),
                    ]));
                }
            }
        }
    }
    deps
}

struct UnsafeBlockFinder {
    found_unsafe: bool,
}

impl<'tcx> Visitor<'tcx> for UnsafeBlockFinder {
    fn visit_block(&mut self, block: &'tcx rustc_hir::Block<'tcx>) {
        if matches!(block.rules, rustc_hir::BlockCheckMode::UnsafeBlock(_)) {
            self.found_unsafe = true;
            return;
        }
        intravisit::walk_block(self, block);
    }
}

fn body_contains_unsafe(tcx: TyCtxt<'_>, local_def_id: LocalDefId) -> bool {
    let body = tcx.hir_body_owned_by(local_def_id);
    let mut finder = UnsafeBlockFinder { found_unsafe: false };
    finder.visit_body(body);
    finder.found_unsafe
}

#[allow(deprecated)]
fn extract_doc_contracts(tcx: TyCtxt<'_>, local_def_id: LocalDefId) -> Vec<String> {
    let mut out = Vec::new();
    for attr in tcx.get_all_attrs(local_def_id) {
        if let Some(doc_sym) = attr.doc_str() {
            let s = doc_sym.as_str();
            if s.starts_with("cpp-contracts:") {
                out.push(s.to_string());
            }
        }
    }
    out
}

// A parameter can be flattened only when all observable state is captured
// by its integer fields. No arbitrary reference, union or destructor is erased.
struct Projection<'tcx> {
    shared: bool,
    record: bool,
    fields: Vec<(String, Ty<'tcx>)>,
    variants: Vec<(String, Option<usize>)>,
}

fn projected_inputs<'tcx>(
    tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, name: &str,
) -> Option<Projection<'tcx>> {
    let (shared, inner) = match ty.kind() {
        TyKind::Ref(_, pointee, mutability) if !mutability.is_mut() => (true, *pointee),
        TyKind::Ref(_, pointee, _) if matches!(pointee.kind(), TyKind::Adt(def, _) if def.is_struct()) => (false, *pointee),
        _ => (false, ty),
    };
    match inner.kind() {
        TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_) if shared => Some(Projection {
            shared, record: false, fields: vec![(name.into(), inner)], variants: vec![],
        }),
        TyKind::Array(element, count) if matches!(element.kind(), TyKind::Int(_) | TyKind::Uint(_)) => {
            let length = count.try_to_target_usize(tcx)?;
            // A flat proof binds one argument per element and expands dynamic
            // indices into a chain of conditionals. Bound the expansion.
            if !(1..=64).contains(&length) { return None; }
            let fields = (0..length).map(|i| (format!("{name}[{i}]"), *element)).collect();
            Some(Projection { shared, record: false, fields, variants: vec![] })
        }
        // A discriminant observation through a shared borrow does not
        // transfer, inspect, or destroy the payload. Reject unknown or
        // impossible payloads so a concrete tag witness is meaningful.
        TyKind::Adt(def, args) if shared && def.is_enum() && def.did().is_local() && args.is_empty() => {
            // The shared projection has no payload bindings to refine.
            // Index tags by compiler discriminant even for reordered repr
            // enums. The source domain is still exactly 0..variant_count.
            let mut variants = vec![None; def.variants().len()];
            for (index, variant) in def.variants().iter_enumerated() {
                let tag = usize::try_from(def.discriminant_for_variant(tcx, index).val).ok()?;
                if variant.fields.iter().any(|f| !f.ty(tcx, args).skip_norm_wip()
                        .is_opsem_inhabited(tcx, ty::TypingEnv::fully_monomorphized())) {
                    return None;
                }
                *variants.get_mut(tag)? = Some((variant.name.to_string(), None));
            }
            let variants = variants.into_iter().collect::<Option<Vec<_>>>()?;
            (!variants.is_empty()).then_some(Projection {
                shared, record: false,
                fields: vec![(format!("{name}.tag"), inner.discriminant_ty(tcx))], variants,
            })
        }
        TyKind::Adt(def, args) if !shared && def.is_enum() && !def.has_dtor(tcx) => {
            let mut fields = vec![(format!("{name}.tag"), inner.discriminant_ty(tcx))];
            let mut variants = Vec::new();
            for (index, variant) in def.variants().iter_enumerated() {
                if def.discriminant_for_variant(tcx, index).val != index.index() as u128 {
                    return None;
                }
                let binding = match variant.fields.len() {
                    0 => None,
                    1 if variant.name.as_str() != "tag" => {
                        let payload = variant.fields.iter().next()?.ty(tcx, args).skip_norm_wip();
                        if !matches!(payload.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
                            return None;
                        }
                        let binding = fields.len();
                        fields.push((format!("{name}.{}", variant.name), payload));
                        Some(binding)
                    }
                    _ => return None,
                };
                variants.push((variant.name.to_string(), binding));
            }
            (!variants.is_empty()).then_some(Projection { shared, record: false, fields, variants })
        }
        TyKind::Adt(def, args) if def.is_struct() && !def.has_dtor(tcx) && args.is_empty() => {
            let mut fields = Vec::new();
            for field in &def.non_enum_variant().fields {
                let field_ty = field.ty(tcx, args).skip_norm_wip();
                if !(matches!(field_ty.kind(), TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_))
                        || (shared && nonzero_unsigned(tcx, field_ty).is_some()))
                    || field.name.as_str().starts_with(|c: char| c.is_ascii_digit()) {
                    return None;
                }
                fields.push((format!("{name}.{}", field.name), field_ty));
            }
            (!fields.is_empty()).then_some(Projection { shared, record: true, fields, variants: vec![] })
        }
        _ => None,
    }
}

// A fixed offset is an observation of a slice, not a bound on its length.
// Different reads of the same offset share one symbolic byte.
fn slice_offsets<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Vec<u128> {
    let mut offsets = Vec::new();
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            if let StatementKind::Assign(assign) = &statement.kind {
                if let Rvalue::Use(Operand::Constant(c), _) = &assign.1 {
                    if c.const_.ty() == tcx.types.usize {
                        if let Some(i) = c.const_.try_eval_bits(tcx, ty::TypingEnv::fully_monomorphized()) {
                            offsets.push(i);
                        }
                    }
                }
            }
        }
    }
    offsets.sort_unstable();
    offsets.dedup();
    offsets
}

fn extract_function<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId) -> Option<Json> {
    let def_id = local_def_id.to_def_id();
    let def_kind = tcx.def_kind(def_id);
    if !matches!(def_kind, rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn) {
        return None;
    }

    let crate_name = tcx.crate_name(def_id.krate).to_string();
    let def_path = tcx.def_path_str(def_id);
    let qualified_name = format!("{crate_name}::{def_path}");
    let def_hash = format!("{}", tcx.def_path_hash(def_id).0);
    // def_span stops at the signature. Evidence must also change on a
    // body-only edit, even when the typed MIR happens to stay identical.
    let span = tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(local_def_id));
    let contracts = extract_doc_contracts(tcx, local_def_id);
    let exits = env::var("CPP_CONTRACTS_RUST_EXIT_ROOTS")
        .is_ok_and(|names| names.lines().any(|name| name == qualified_name));

    let preserve = env::var("CPP_CONTRACTS_RUST_PRESERVATION_ROOTS")
        .is_ok_and(|names| names.lines().any(|name| name == qualified_name));
    let generics = tcx.generics_of(def_id);
    let is_generic = generics.count() > 0;
    let is_async = tcx.asyncness(def_id).is_async();

    let sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
    let is_unsafe = sig.safety() == Safety::Unsafe;
    let arg_idents = tcx.fn_arg_idents(def_id);

    let body = tcx.mir_drops_elaborated_and_const_checked(local_def_id).borrow();
    let mut params_json = Vec::new();
    let mut param_map = HashMap::new();
    let mut entry = HashMap::new();
    let atomic_word = sig.inputs().first().and_then(|t| atomic::word_type(tcx, *t));
    let mut atomic_event = Json::Null;
    let mut cursor_split = Json::Null;
    let mut cleanups = Vec::new();
    let mut projections = Vec::new();
    let mut mutable = Vec::new();
    for (idx, (ty, ident_opt)) in sig.inputs().iter().zip(arg_idents.iter()).enumerate() {
        let name = ident_opt.map(|id| id.name.to_string()).unwrap_or_default();
        let local = Local::from_usize(idx + 1);
        let pspan = ident_opt.map(|id| id.span).unwrap_or(span);
        if let (0, Some(word)) = (idx, atomic_word) {
            params_json.push(Json::obj(vec![
                ("id", Json::Str("p0".into())),
                ("name", Json::Str(name)),
                ("type", ty_to_json(tcx, word)),
                ("source", span_to_json(tcx, pspan)),
            ]));
            continue;
        }
        if !is_generic && !name.is_empty() {
            let mut observations = None;
            let shape = match ty.kind() {
                _ if preserve && idx == 0 && ty.to_string() == "&mut (&mut [u8], usize)" => {
                    Some(Projection { shared: false, record: true, variants: vec![], fields: vec![
                        (format!("{name}.cap"), tcx.types.usize),
                        (format!("{name}.len"), tcx.types.usize),
                        (format!("{name}.byte"), tcx.types.u8),
                    ]})
                }
                _ if preserve && idx == 0 && ty.to_string() == "&[u8]" => {
                    Some(Projection { shared: true, record: true, variants: vec![], fields: vec![
                        (format!("{name}.len"), tcx.types.usize),
                        (format!("{name}.byte"), tcx.types.u8),
                    ]})
                }
                TyKind::Ref(_, inner, mode) if !mode.is_mut() && matches!(inner.kind(),
                    TyKind::Slice(element) if *element == tcx.types.u8) => {
                    let offsets = slice_offsets(tcx, &body);
                    let mut fields = vec![(format!("{name}.len"), tcx.types.usize)];
                    fields.extend(offsets.iter().map(|i| (format!("{name}[{i}]"), tcx.types.u8)));
                    observations = Some(offsets);
                    Some(Projection { shared: true, record: false, fields, variants: vec![] })
                }
                _ => projected_inputs(tcx, *ty, &name),
            };
            if let Some(Projection { shared, record, fields, variants }) = shape {
                let mut values = Vec::new();
                let mut bindings = Vec::new();
                let mut exclusive = Vec::new();
                for (index, (field, field_ty)) in fields.into_iter().enumerate() {
                    let pid = format!("p{idx}_{index}");
                    if matches!(ty.kind(), TyKind::Ref(_, _, mode) if mode.is_mut()) {
                        exclusive.push(pid.clone());
                        mutable.push(Json::Str(pid.clone()));
                    }
                    let nonzero = nonzero_unsigned(tcx, field_ty);
                    let field_type = ty_to_json(tcx, nonzero.unwrap_or(field_ty));
                    bindings.push(Json::obj(vec![
                        ("nonzero", Json::Bool(nonzero.is_some())),
                        ("parameter", Json::Str(pid.clone())),
                        ("name", Json::Str(field.clone())),
                        ("index", Json::Uint(index as u128)),
                        ("type", field_type.clone()),
                    ]));
                    params_json.push(Json::obj(vec![
                        ("id", Json::Str(pid.clone())),
                        ("name", Json::Str(field)),
                        ("type", field_type.clone()),
                        ("source", span_to_json(tcx, pspan)),
                    ]));
                    values.push(Json::obj(vec![
                        ("id", Json::Str(String::new())),
                        ("op", Json::Str("parameter".into())),
                        ("source", span_to_json(tcx, pspan)),
                        ("type", field_type),
                        ("parameter", Json::Str(pid)),
                        ("requires", Json::Arr(vec![Json::Str("object-alive".into()), Json::Str("initialized".into())])),
                    ]));
                }
                let variant_map = variants.iter().enumerate().map(|(tag, (name, binding))| {
                    Json::obj(vec![
                        ("tag", Json::Uint(tag as u128)),
                        ("name", Json::Str(name.clone())),
                        ("payload_index", binding.map_or(Json::Null, |n| Json::Uint(n as u128))),
                    ])
                }).collect();
                projections.push(Json::obj(vec![
                    ("variants", Json::Arr(variant_map)),
                    ("slice_offsets", observations.as_ref().map_or(Json::Null, |indices|
                        Json::Arr(indices.iter().copied().map(Json::Uint).collect()))),
                    ("argument", Json::Uint(idx as u128)),
                    ("source_type", Json::Str(ty.to_string())),
                    ("shared", Json::Bool(shared)),
                    ("exclusive", Json::Bool(!exclusive.is_empty())),
                    ("record", Json::Bool(record)),
                    ("bindings", Json::Arr(bindings)),
                ]));
                let projected_ty = match ty.kind() {
                    TyKind::Ref(_, inner, _) => *inner,
                    _ => *ty,
                };
                let input = if let Some(offsets) = observations {
                    let length = values[0].clone();
                    let bytes = offsets.into_iter().zip(values.into_iter().skip(1)).collect();
                    SymVal::ByteSlice { length, bytes }
                } else if matches!(projected_ty.kind(), TyKind::Array(..)) {
                    SymVal::Array { shared, elements: values }
                } else if variants.is_empty() {
                    SymVal::Projected { shared, record, exclusive, values }
                } else {
                    let payloads = variants.into_iter().map(|(_, i)| i.map(|n| values[n].clone())).collect();
                    SymVal::Enum { shared, tag: values[0].clone(), payloads, active: None }
                };
                entry.insert(local, input);
                continue;
            }
        }
        let pid = format!("p{idx}");
        let ty_j = match ty.kind() {
            TyKind::Ref(_, inner, mode) if mode.is_mut() && matches!(inner.kind(), TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_)) => {
                let ty = ty_to_json(tcx, *inner);
                mutable.push(Json::Str(pid.clone()));
                let value = Json::obj(vec![
                    ("id", Json::Str(String::new())),
                    ("op", Json::Str("parameter".into())),
                    ("source", span_to_json(tcx, pspan)),
                    ("type", ty.clone()),
                    ("parameter", Json::Str(pid.clone())),
                    ("requires", Json::Arr(vec![Json::Str("object-alive".into()), Json::Str("initialized".into())])),
                ]);
                entry.insert(local, SymVal::Mutable { parameter: pid.clone(), value });
                ty
            }
            _ => {
                let ty = ty_to_json(tcx, *ty);
                param_map.insert(local, (pid.clone(), ty.clone()));
                ty
            }
        };
        params_json.push(Json::obj(vec![
            ("id", Json::Str(pid)),
            ("name", Json::Str(name)),
            ("type", ty_j),
            ("source", span_to_json(tcx, pspan)),
        ]));
    }
    let ret_ty_json = output_type(tcx, sig.output());
    let result_variants = enum_output(tcx, sig.output()).map_or(Json::Null, |def| {
        Json::Arr(def.variants().iter_enumerated().map(|(index, variant)| Json::obj(vec![
            ("name", Json::Str(variant.name.to_string())),
            ("tag", Json::Uint(def.discriminant_for_variant(tcx, index).val)),
        ])).collect())
    });

    let mut extraction_status = "extracted";
    let mut unsupported_reason: Option<String> = None;
    let mut body_json = Json::Null;
    let mut unrolled = 0;
    let mut induction = Json::Null;
    // Record direct call edges even when scalar lowering refuses the signature.
    // An async constructor alone does not describe calls in the future's poll body.
    let mut deps_json = collect_all_callees(tcx, &body);

    if is_async {
        extraction_status = "unsupported";
        unsupported_reason = Some("async functions are outside the scalar fragment".into());
    } else if is_unsafe {
        extraction_status = "unsupported";
        unsupported_reason = Some("unsafe functions are outside the scalar fragment".into());
    } else if is_generic {
        extraction_status = "unsupported";
        unsupported_reason = Some("generic functions are outside the monomorphic scalar fragment".into());
    } else {
        if body_contains_unsafe(tcx, local_def_id) {
            extraction_status = "unsupported";
            unsupported_reason = Some("unsafe block inside function body is outside the scalar fragment".into());

        } else {
            cursor_split = cursor::inspect(tcx, sig, &body).unwrap_or(Json::Null);
            let mut lowerer = MirLowerer {
                tcx,
                body: &body,
                param_map,
                next_id: 1,
                deps: Vec::new(),
                unrolled: 0,
                counted: counted::inspect(tcx, &body),
                cleanups: Vec::new(),
            };
            let mut visiting = HashSet::new();
            let lowered = if let Some(word) = atomic_word {
                atomic::lower(tcx, &body, word).map(|(stmt, event, writes)| {
                    atomic_event = event;
                    if writes { mutable.push(Json::Str("p0".into())); }
                    deps_json.clear();
                    stmt
                })
            } else {
                lowerer.lower_block(BasicBlock::from_usize(0), entry, &mut visiting)
            };
            match lowered {
                Ok(stmt) => {
                    unrolled = lowerer.unrolled;
                    induction = lowerer.counted.map_or(Json::Null, |info| info.receipt);
                    cleanups = lowerer.cleanups;
                    if !cleanups.is_empty() {
                        if let Some(drop) = tcx.get_diagnostic_item(rustc_span::sym::mem_drop) {
                            let hash = format!("{}", tcx.def_path_hash(drop).0);
                            deps_json.retain(|dep| !matches!(dep, Json::Obj(fields)
                                if matches!(fields.get("def_hash"), Some(Json::Str(h)) if *h == hash)));
                        }
                    }
                    body_json = Json::obj(vec![
                        ("id", Json::Str("m0".into())),
                        ("op", Json::Str("scope".into())),
                        ("source", span_to_json(tcx, span)),
                        ("type", ret_ty_json.clone()),
                        (
                            "cleanup",
                            Json::obj(vec![
                                ("order", Json::Str("reverse-completed-declarations".into())),
                                ("transition", Json::Str("end-scalar-lifetime".into())),
                            ]),
                        ),
                        ("statements", Json::Arr(vec![stmt])),
                    ]);
                }
                Err(reason) => {
                    extraction_status = "unsupported";
                    unsupported_reason = Some(reason);
                }
            }
        }
    }

    body_json.number_nodes(&mut 0);
    Some(Json::obj(vec![
        ("crate_name", Json::Str(crate_name)),
        ("def_path", Json::Str(def_path)),
        ("qualified_name", Json::Str(qualified_name)),
        ("def_hash", Json::Str(def_hash)),
        ("source", span_to_json(tcx, span)),
        ("source_text", tcx.sess.source_map().span_to_snippet(span).map_or(Json::Null, Json::Str)),
        ("contract_docs", Json::Arr(contracts.into_iter().map(Json::Str).collect())),
        ("parameters", Json::Arr(params_json)),
        ("projections", Json::Arr(projections)),
        ("mutable_parameters", Json::Arr(mutable)),
        ("atomic_event", atomic_event),
        ("cursor_split", cursor_split),
        ("cleanups", Json::Arr(cleanups)),
        ("induction", induction),
        ("unrolled_backedges", Json::Uint(unrolled as u128)),
        ("result_type", ret_ty_json),
        ("result_variants", result_variants),
        ("synchronization", sync::graph(tcx, &body)),
        ("constructor", take::constructor(tcx, &body).unwrap_or(Json::Null)),
        ("guarded_take", take::inspect(tcx, &body).unwrap_or(Json::Null)),
        ("reader_paths", reader::inspect(tcx, sig, &body).unwrap_or(Json::Null)),
        ("effects", effects::inspect(tcx, &body).unwrap_or(Json::Null)),
        ("preservation", if preserve && !is_unsafe && !is_generic && !is_async && !body_contains_unsafe(tcx, local_def_id) {
            Json::obj(vec![
                ("source", preservation::capture(tcx, local_def_id).unwrap_or(Json::Null)),
                ("mir", lowering::stage(tcx, &body, MIR_STAGE).unwrap_or(Json::Null)),
            ])
        } else {
            Json::Null
        }),
        ("exits", if exits && !is_unsafe && !is_generic && !is_async && !body_contains_unsafe(tcx, local_def_id) {
            effects::exits(tcx, &body).unwrap_or(Json::Null)
        } else {
            Json::Null
        }),
        ("extraction_status", Json::Str(extraction_status.into())),
        (
            "unsupported_reason",
            match unsupported_reason {
                Some(r) => Json::Str(r),
                None => Json::Null,
            },
        ),
        ("body", body_json),
        ("dependencies", Json::Arr(deps_json)),
        ("is_unsafe", Json::Bool(is_unsafe)),
        ("is_async", Json::Bool(is_async)),
        ("is_generic", Json::Bool(is_generic)),
    ]))
}

struct ExtractCallbacks {
    out_path: PathBuf,
    nonce: String,
    rustc_args: Vec<String>,
    coverage: bool,
}

impl Callbacks for ExtractCallbacks {
    fn config(&mut self, config: &mut interface::Config) {
        // Asking for --emit llvm-ir on the command line can force one CGU
        // and disable ThinLTO. Add the observation after option parsing.
        if env::var_os("CPP_CONTRACTS_RUST_LLVM").is_some() && !self.coverage {
            use rustc_session::config::{OutputType, OutputTypes};
            let mut outputs = config.opts.output_types.iter()
                .map(|(k, v)| (*k, v.clone())).collect::<Vec<_>>();
            outputs.push((OutputType::LlvmAssembly, None));
            config.opts.output_types = OutputTypes::new(&outputs);
        }
        if self.coverage {
            suspension::install::<true>(config);
        } else {
            suspension::install::<false>(config);
        }
    }

    fn after_analysis<'tcx>(&mut self, _compiler: &interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let crate_name = tcx.crate_name(rustc_span::def_id::LOCAL_CRATE).to_string();
        let target_triple = tcx.sess.opts.target_triple.tuple().to_string();
        let opt_level = format!("{:?}", tcx.sess.opts.optimize);
        let overflow_checks = tcx.sess.overflow_checks();
        let debug_assertions = tcx.sess.opts.debug_assertions;

        let mut cfg: Vec<_> = tcx.sess.config.iter().map(|(name, value)| {
            (name.to_string(), value.map(|symbol| symbol.to_string()))
        }).collect();
        cfg.sort();
        let mut features = Vec::new();
        let mut i = 0;
        while i < self.rustc_args.len() {
            if self.rustc_args[i] == "--cfg" {
                if let Some(cfg_val) = self.rustc_args.get(i + 1) {
                    if let Some(rest) = cfg_val.strip_prefix("feature=\"") {
                        if let Some(feat) = rest.strip_suffix('"') {
                            features.push(feat.to_string());
                        }
                    }
                }
                i += 2;
                continue;
            }
            i += 1;
        }
        features.sort();
        features.dedup();

        let mut source_files = Vec::new();
        for sf in tcx.sess.source_map().files().iter() {
            if let rustc_span::FileName::Real(real) = &sf.name {
                if let Some(local_path) = real.local_path() {
                    source_files.push(local_path.to_string_lossy().into_owned());
                }
            }
        }
        source_files.sort();
        source_files.dedup();

        let (field, records) = if self.coverage {
            ("coverage", coverage::collect(tcx))
        } else {
            let mut coroutines = suspension::collect(tcx);
            let mut functions = Vec::new();
            let mut selected = Vec::new();
            for local_def_id in tcx.hir_body_owners() {
                if let Some(mut fn_json) = extract_function(tcx, local_def_id) {
                    if let Json::Obj(fields) = &mut fn_json {
                        if matches!(fields.get("preservation"), Some(Json::Obj(_))) {
                            selected.push((local_def_id, functions.len()));
                        }
                        fields.insert("coroutines".into(), Json::Arr(coroutines.remove(&local_def_id).unwrap_or_default()));
                    }
                    functions.push(fn_json);
                }
            }
            // Collect every drop-elaborated graph before rustc steals any of
            // them to optimize and inline local callees.
            if env::var_os("CPP_CONTRACTS_RUST_CODEGEN").is_some() {
                lowering::capture(tcx, selected, &mut functions);
            }
            ("functions", Json::Arr(functions))
        };

        let payload = Json::obj(vec![
            ("schema_version", Json::Int(1)),
            ("kind", Json::Str("rust-mir-extraction".into())),
            ("driver_version", Json::Str(DRIVER_VERSION.into())),
            ("mir_stage", Json::Str(MIR_STAGE.into())),
            ("nonce", Json::Str(self.nonce.clone())),
            ("crate_name", Json::Str(crate_name)),
            ("target_triple", Json::Str(target_triple)),
            ("opt_level", Json::Str(opt_level)),
            ("panic", Json::Str(if tcx.sess.panic_strategy().unwinds() { "unwind" } else { "abort" }.into())),
            ("cfg", Json::Arr(cfg.into_iter().map(|(key, value)| {
                Json::Arr(vec![Json::Str(key), value.map_or(Json::Null, Json::Str)])
            }).collect())),
            ("overflow_checks", Json::Bool(overflow_checks)),
            ("debug_assertions", Json::Bool(debug_assertions)),
            ("features", Json::Arr(features.into_iter().map(Json::Str).collect())),
            ("source_files", Json::Arr(source_files.into_iter().map(Json::Str).collect())),
            ("pointer_width", Json::Uint(tcx.data_layout.pointer_size().bits() as u128)),
            ("rustc_args", Json::Arr(self.rustc_args.iter().cloned().map(Json::Str).collect())),
            (field, records),
            ("events", events::capture(tcx)),
        ]);

        if let Some(parent) = self.out_path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let tmp = self.out_path.with_extension("json.tmp");
        if let Err(err) = fs::write(&tmp, payload.to_string() + "\n") {
            eprintln!("cpp-contracts-rustc-driver: failed to write extraction output: {err}");
            process::exit(2);
        }
        if let Err(err) = fs::rename(&tmp, &self.out_path) {
            eprintln!("cpp-contracts-rustc-driver: failed to finalize extraction output: {err}");
            process::exit(2);
        }

        Compilation::Continue
    }
}

fn find_arg_value<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == flag {
            return args.get(i + 1).map(|s| s.as_str());
        }
        if let Some(rest) = args[i].strip_prefix(&format!("{flag}=")) {
            return Some(rest);
        }
        i += 1;
    }
    None
}

fn is_probe_invocation(args: &[String]) -> bool {
    args.iter().any(|a| a == "-vV" || a == "--version" || a.starts_with("--print"))
}

fn pass_through(rustc: &str, args: &[String]) -> ! {
    let status = Command::new(rustc)
        .args(args)
        .status()
        .unwrap_or_else(|e| {
            eprintln!("cpp-contracts-rustc-driver: failed to invoke {rustc}: {e}");
            process::exit(2);
        });
    process::exit(status.code().unwrap_or(1));
}

fn main() {
    let raw_args: Vec<String> = env::args().collect();
    if raw_args.len() < 2 {
        eprintln!("usage: cpp-contracts-rustc-driver <rustc> [rustc-args...]");
        process::exit(2);
    }

    let actual_rustc = &raw_args[1];
    let rustc_args = &raw_args[2..];

    let out_env = env::var("CPP_CONTRACTS_RUST_EXTRACT_OUT").ok();
    let target_crate = env::var("CPP_CONTRACTS_RUST_TARGET_CRATE").ok();
    let is_primary = env::var("CARGO_PRIMARY_PACKAGE").ok().as_deref() == Some("1");
    let nonce = env::var("CPP_CONTRACTS_RUST_EXTRACT_NONCE").unwrap_or_default();

    let coverage = env::var_os("CPP_CONTRACTS_RUST_COVERAGE").is_some();
    if out_env.is_none() || is_probe_invocation(rustc_args) || (!is_primary && !coverage) {
        pass_through(actual_rustc, rustc_args);
    }

    // The coverage build also inventories selected proc-macro crates.
    let crate_type = find_arg_value(rustc_args, "--crate-type").unwrap_or("");
    let crate_name = find_arg_value(rustc_args, "--crate-name").unwrap_or("");
    if (crate_type == "proc-macro" && !coverage) || crate_name == "build_script_build" {
        pass_through(actual_rustc, rustc_args);
    }
    if let Some(ref wanted) = target_crate {
        if !wanted.split(',').any(|name| name == crate_name) {
            pass_through(actual_rustc, rustc_args);
        }
    }

    // Build arguments for rustc_driver (argv[0] = actual_rustc, followed by rustc_args).
    let mut driver_args = Vec::with_capacity(rustc_args.len() + 1);
    driver_args.push(actual_rustc.clone());
    driver_args.extend(rustc_args.iter().cloned());

    let mut callbacks = ExtractCallbacks {
        coverage,
        out_path: if coverage {
            // Release can compile a proc macro twice (host dependency and
            // selected library). A single per-crate path would drop one build.
            let unit = rustc_args.iter()
                .find_map(|arg| arg.strip_prefix("metadata="))
                .expect("expected Cargo metadata disambiguator");
            assert!(unit.chars().all(|c| c.is_ascii_hexdigit()));
            PathBuf::from(out_env.unwrap()).join(format!("{crate_name}-{unit}.json"))
        } else {
            PathBuf::from(out_env.unwrap())
        },
        nonce,
        rustc_args: rustc_args.to_vec(),
    };
    rustc_driver::run_compiler(&driver_args, &mut callbacks);
}
