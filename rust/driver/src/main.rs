#![feature(rustc_private)]

mod boundaries;
mod scalar_calls;
mod box_checks;
mod box_cleanup;
mod external;
mod atomic;
mod coverage;
mod compiler_items;
mod specialization;
mod structured;
mod sequence;
mod transaction;
mod dispatch;
mod derive_methods;
mod cursor;
mod counted;
mod rank;
mod finite;
mod suspension;
mod poll_state;
mod poll_forward;
mod poll_factory;
mod poll_instances;
mod await_protocol;
mod frame;
mod guarded_call;
mod cleanup;
mod edges;
mod sync;
mod waker;
mod take;
mod reader;
mod shrink;
mod effects;
mod preservation;
mod lowering;
mod mir_inventory;
mod events;
mod ownership;
mod loans;
mod memory;
mod origins;
mod pinning;
mod proc_macro_audit;
mod safety_analysis;

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_hashes;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_trait_selection;

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::Safety;
use rustc_interface::interface;
use rustc_middle::mir::{
    self, AssertKind, BasicBlock, BinOp, Body, Local, Operand, Place, Rvalue, StatementKind,
    TerminatorKind, UnOp,
};
use rustc_middle::ty::{self, IntTy, Ty, TyCtxt, TyKind, TypeVisitableExt, UintTy};
use rustc_span::{def_id::LocalDefId, Span};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::{self, Command};

const DRIVER_VERSION: &str = env!("CARGO_PKG_VERSION");
const MIR_STAGE: &str = "mir_drops_elaborated_and_const_checked";

// Minimal zero-dependency JSON builder
#[derive(Debug, Clone, PartialEq)]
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
                if map.contains_key("op") {
                    if let Some(id) = map.get_mut("id") {
                        *id = Json::Str(format!("m{next}"));
                        *next += 1;
                    }
                }
                for value in map.values_mut() { value.number_nodes(next); }
            }
            Json::Arr(values) => {
                for value in values { value.number_nodes(next); }
            }
            _ => {}
        }
    }

    fn write_string(out: &mut impl Write, value: &str) -> io::Result<()> {
        out.write_all(b"\"")?;
        let bytes = value.as_bytes();
        let mut start = 0;
        for (i, &byte) in bytes.iter().enumerate() {
            // Only ASCII needs escaping, so every split is a UTF-8 boundary.
            if byte >= 0x20 && byte != b'"' && byte != b'\\' {
                continue;
            }
            out.write_all(&bytes[start..i])?;
            match byte {
                b'"' => out.write_all(b"\\\"")?,
                b'\\' => out.write_all(b"\\\\")?,
                b'\n' => out.write_all(b"\\n")?,
                b'\r' => out.write_all(b"\\r")?,
                b'\t' => out.write_all(b"\\t")?,
                _ => write!(out, "\\u{byte:04x}")?,
            }
            start = i + 1;
        }
        out.write_all(&bytes[start..])?;
        out.write_all(b"\"")
    }

    fn write_to(&self, out: &mut impl Write) -> io::Result<()> {
        match self {
            Json::Null => out.write_all(b"null"),
            Json::Bool(b) => out.write_all(if *b { b"true" } else { b"false" }),
            Json::Int(n) => write!(out, "{n}"),
            Json::Uint(n) => write!(out, "{n}"),
            Json::Str(s) => Self::write_string(out, s),
            Json::Arr(items) => {
                out.write_all(b"[")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.write_all(b",")?;
                    }
                    item.write_to(out)?;
                }
                out.write_all(b"]")
            }
            Json::Obj(map) => {
                out.write_all(b"{")?;
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.write_all(b",")?;
                    }
                    Self::write_string(out, k)?;
                    out.write_all(b":")?;
                    v.write_to(out)?;
                }
                out.write_all(b"}")
            }
        }
    }

    fn write_receipt(&self, writer: impl Write) -> io::Result<()> {
        let mut out = io::BufWriter::with_capacity(64 * 1024, writer);
        self.write_to(&mut out)?;
        out.write_all(b"\n")?;
        // A failed flush must prevent publication of the temporary file.
        out.flush()
    }
}

#[cfg(test)]
mod receipt_tests {
    use super::*;

    #[test]
    fn compact_receipt_preserves_order_escapes_and_integer_widths() {
        let payload = Json::obj(vec![
            ("z", Json::Arr(vec![Json::Int(i128::MIN), Json::Uint(u128::MAX)])),
            ("a\"", Json::Arr(vec![
                Json::Null, Json::Bool(true), Json::Bool(false),
                Json::Str("λ\\\n\r\t\x00\x08\x0c\x1f🦀".into()), Json::obj(vec![]),
            ])),
        ]);
        let mut bytes = Vec::new();
        payload.write_receipt(&mut bytes).unwrap();
        let expected = concat!(
            r#"{"a\"":[null,true,false,"λ\\\n\r\t\u0000\u0008\u000c\u001f🦀",{}],"#,
            r#""z":[-170141183460469231731687303715884105728,340282366920938463463374607431768211455]}"#,
            "\n",
        );
        assert_eq!(bytes, expected.as_bytes());
    }

    #[test]
    fn numbering_distinguishes_cloned_nodes_and_keeps_slot_references() {
        let node = Json::obj(vec![
            ("id", Json::Str(String::new())),
            ("op", Json::Str("literal".into())),
        ]);
        let mut nodes = Json::Arr(vec![
            node.clone(),
            Json::obj(vec![("id", Json::Str("p0".into()))]),
            Json::obj(vec![
                ("op", Json::Str("call-result".into())),
                ("slot", Json::Str("m7".into())),
            ]),
            node,
        ]);
        nodes.number_nodes(&mut 0);
        let mut bytes = Vec::new();
        nodes.write_to(&mut bytes).unwrap();
        assert_eq!(bytes, concat!(
            r#"[{"id":"m0","op":"literal"},{"id":"p0"},"#,
            r#"{"op":"call-result","slot":"m7"},"#,
            r#"{"id":"m1","op":"literal"}]"#,
        ).as_bytes());
    }

    #[test]
    fn receipt_propagates_flush_errors() {
        struct FailFlush;
        impl Write for FailFlush {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                Ok(bytes.len())
            }

            fn flush(&mut self) -> io::Result<()> {
                Err(io::Error::other("flush failed"))
            }
        }
        assert_eq!(Json::Null.write_receipt(FailFlush).unwrap_err().to_string(), "flush failed");
    }

    #[test]
    fn long_strings_and_short_writes() {
        let value = "α".repeat(70_000);
        let mut bytes = Vec::new();
        let payload = Json::Str(value.clone());
        payload.write_receipt(&mut bytes).unwrap();
        assert_eq!(bytes, format!("\"{value}\"\n").as_bytes());
        assert_eq!(
            payload.write_receipt(&mut [0u8; 8][..]).unwrap_err().kind(),
            io::ErrorKind::WriteZero,
        );
    }
}

fn effective_source_span(span: Span) -> Span {
    if span.from_expansion() {
        let cs = span.source_callsite();
        if cs.is_dummy() { span } else { cs }
    } else {
        span
    }
}

/// Normalize a rustc source filename into a clean repository-relative POSIX path
/// acceptable by `contracts-schema` (e.g. rewriting external Cargo registry/git
/// dependency paths under `--verify-dep` into `deps/<crate-ver>/<rel>`).
fn normalize_source_file_path(raw: &str) -> String {
    let posix = raw.replace('\\', "/");
    let stripped = if let Some(idx) = posix.find("/registry/src/") {
        // `/.../registry/src/<index-hash>/<crate-ver>/<rel...>` -> `deps/<crate-ver>/<rel...>`
        let after = &posix[idx + "/registry/src/".len()..];
        let rel = after
            .split_once('/')
            .map(|(_, rest)| rest)
            .unwrap_or(after);
        format!("deps/{rel}")
    } else if let Some(idx) = posix.find("/git/checkouts/") {
        let after = &posix[idx + "/git/checkouts/".len()..];
        format!("deps/git/{after}")
    } else if let Some(rest) = posix.strip_prefix('/') {
        format!("external/{rest}")
    } else {
        posix
    };
    let mut parts: Vec<&str> = Vec::new();
    for seg in stripped.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            s => parts.push(s),
        }
    }
    if parts.is_empty() {
        "unknown.rs".to_string()
    } else {
        parts.join("/")
    }
}

fn span_to_json(tcx: TyCtxt<'_>, span: Span) -> Json {
    original_span_to_json(tcx, effective_source_span(span))
}

fn original_span_to_json(tcx: TyCtxt<'_>, effective: Span) -> Json {
    let sm = tcx.sess.source_map();
    let lo = sm.lookup_char_pos(effective.lo());
    let hi = sm.lookup_char_pos(effective.hi());
    let file_lo = normalize_source_file_path(&lo.file.name.prefer_remapped_unconditionally().to_string());
    let file_hi = normalize_source_file_path(&hi.file.name.prefer_remapped_unconditionally().to_string());
    let base = lo.file.start_pos.0;
    let off_lo = effective.lo().0.saturating_sub(base) as i128;
    let off_hi = effective.hi().0.saturating_sub(base) as i128;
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

// A fieldless, non-dropping enum with integer repr is observed by its
// logical discriminant. Keep the mapping alongside the typed MIR receipt.
fn enum_output<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<ty::AdtDef<'tcx>> {
    let TyKind::Adt(def, args) = ty.kind() else { return None; };
    (def.is_enum()
        && args.types().next().is_none()
        && args.consts().next().is_none()
        && !def.has_dtor(tcx)
        && def.variants().iter().all(|v| v.fields.is_empty())
        && matches!(ty.discriminant_ty(tcx).kind(), TyKind::Uint(_) | TyKind::Int(_)))
    .then_some(*def)
}

// A 1-field non-dropping newtype struct wrapping a scalar or fieldless enum
// (excluding `NonZero<T>`, which carries an additional nonzero invariant).
fn scalar_newtype_inner<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let TyKind::Adt(def, args) = ty.kind() else { return None; };
    if !def.is_struct()
        || def.has_dtor(tcx)
        || tcx.is_diagnostic_item(rustc_span::sym::NonZero, def.did())
    {
        return None;
    }
    let fields = &def.non_enum_variant().fields;
    if fields.len() != 1 {
        return None;
    }
    let inner = fields[rustc_abi::FieldIdx::from_usize(0)]
        .ty(tcx, args)
        .skip_norm_wip();
    (matches!(inner.kind(), TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_))
        || enum_output(tcx, inner).is_some())
    .then_some(inner)
}

fn has_type_or_const_generics(tcx: TyCtxt<'_>, def_id: rustc_hir::def_id::DefId) -> bool {
    let mut cur = Some(def_id);
    while let Some(id) = cur {
        let g = tcx.generics_of(id);
        if g.own_params
            .iter()
            .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
        {
            return true;
        }
        cur = g.parent;
    }
    false
}

fn discriminant_json<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, bits: u128) -> Json {
    match ty.discriminant_ty(tcx).kind() {
        TyKind::Int(kind) => Json::Int(signed_value(tcx, *kind, bits)),
        _ => Json::Uint(bits),
    }
}

// A monomorphic non-dropping enum with integer repr where at least one variant
// carries a single scalar (or fieldless-enum / 1-field scalar-newtype) payload
// and every other variant has 0 or 1 scalar payload (e.g. `Option<T>`, `Result<T, E>`).
struct TaggedEnumInfo<'tcx> {
    discr_ty: Ty<'tcx>,
    /// (discriminant_bits, variant_name, Option<scalar_payload_ty>)
    variants: Vec<(u128, String, Option<Ty<'tcx>>)>,
}

fn tagged_scalar_enum_info<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<TaggedEnumInfo<'tcx>> {
    let TyKind::Adt(def, args) = ty.kind() else { return None; };
    if !def.is_enum()
        || def.has_dtor(tcx)
        || enum_output(tcx, ty).is_some()
        || !matches!(ty.discriminant_ty(tcx).kind(), TyKind::Uint(_) | TyKind::Int(_))
    {
        return None;
    }
    if def.variants().is_empty() {
        return None;
    }
    let mut variants = Vec::new();
    let mut seen_names = HashSet::new();
    let mut any_payload = false;
    for (index, variant) in def.variants().iter_enumerated() {
        let bits = def.discriminant_for_variant(tcx, index).val;
        let vname = variant.name.to_string();
        if vname == "tag" || !seen_names.insert(vname.clone()) {
            return None;
        }
        let payload_ty = match variant.fields.len() {
            0 => None,
            1 => {
                let fty = variant.fields.iter().next()?.ty(tcx, args).skip_norm_wip();
                let scalar = projectable_scalar_field(tcx, fty, true)?;
                any_payload = true;
                Some(scalar)
            }
            _ => return None,
        };
        variants.push((bits, vname, payload_ty));
    }
    any_payload.then_some(TaggedEnumInfo {
        discr_ty: ty.discriminant_ty(tcx),
        variants,
    })
}

fn default_scalar_literal<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, id: String, span: Span) -> Json {
    let ty_eff = nonzero_scalar(tcx, ty).unwrap_or(ty);
    let ty_j = output_type(tcx, ty_eff);
    let val = match ty_eff.kind() {
        TyKind::Bool => Json::Bool(false),
        TyKind::Int(_) => Json::Int(0),
        _ if enum_output(tcx, ty_eff).is_some() => {
            let def = enum_output(tcx, ty_eff).unwrap();
            let bits = def
                .variants()
                .iter_enumerated()
                .next()
                .map(|(i, _)| def.discriminant_for_variant(tcx, i).val)
                .unwrap_or(0);
            discriminant_json(tcx, ty_eff, bits)
        }
        _ => Json::Uint(0),
    };
    Json::obj(vec![
        ("id", Json::Str(id)),
        ("op", Json::Str("literal".into())),
        ("source", span_to_json(tcx, span)),
        ("type", ty_j),
        ("value", val),
    ])
}

// A non-dropping struct with >= 2 fields where every field is a projectable
// scalar (e.g., `FrameParams`, `BatchRoutingHint`, `CqlDuration`, `Duration`).
fn scalar_struct_output<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Vec<(String, Ty<'tcx>)>> {
    let TyKind::Adt(def, args) = ty.kind() else { return None; };
    if !def.is_struct() || def.has_dtor(tcx) {
        return None;
    }
    let fields = &def.non_enum_variant().fields;
    if fields.len() < 2 {
        return None;
    }
    let mut out = Vec::with_capacity(fields.len());
    let mut seen = HashSet::new();
    for field in fields {
        let name = field.name.to_string();
        if name == "tag" || !seen.insert(name.clone()) {
            return None;
        }
        let fty = field.ty(tcx, args).skip_norm_wip();
        let scalar = projectable_scalar_field(tcx, fty, true)?;
        out.push((name, scalar));
    }
    Some(out)
}

fn output_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Json {
    if enum_output(tcx, ty).is_some() || tagged_scalar_enum_info(tcx, ty).is_some() {
        ty_to_json(tcx, ty.discriminant_ty(tcx))
    } else if let Some(inner) = scalar_newtype_inner(tcx, ty) {
        output_type(tcx, inner)
    } else if scalar_struct_output(tcx, ty).is_some() {
        ty_to_json(tcx, tcx.types.u8)
    } else {
        ty_to_json(tcx, ty)
    }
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
struct TaggedFieldSlots {
    tag_slot: usize,
    discriminants: Vec<u128>,
    /// (variant_name, slot_index_in_values)
    payload_slots: Vec<(String, usize)>,
    /// variant_idx -> index in payload_slots
    payload_by_variant: Vec<Option<usize>>,
}

#[derive(Debug, Clone)]
enum SymVal {
    Expr(Json),
    SharedScalar(Json),
    SharedVecLen(Json),
    SharedSliceLen(Json),
    Mutable { parameter: String, value: Json },
    Guard(ownership::Guard),
    Loan(Local),
    Array { shared: bool, elements: Vec<Json> },
    ByteSlice { length: Json, bytes: BTreeMap<u128, Json> },
    // A non-escaping parameter. Only scalar fields (and optional 1-level nested
    // scalar struct / tagged-enum / Vec::len fields) are projected; unprojected fields fail closed on read/write.
    Projected {
        shared: bool,
        record: bool,
        exclusive: Vec<String>,
        values: Vec<Json>,
        field_slots: Vec<Option<usize>>,
        nested_fields: HashMap<(usize, usize), usize>,
        tagged_fields: HashMap<Vec<usize>, TaggedFieldSlots>,
        slice_len_slots: HashMap<usize, usize>,
        vec_len_slots: HashMap<Vec<usize>, usize>,
    },
    Enum {
        shared: bool,
        tag: Json,
        discriminants: Vec<u128>,
        payloads: Vec<Option<Json>>,
        active: Option<usize>,
    },
    TaggedValue {
        tag: Json,
        discriminants: Vec<u128>,
        payload_fields: Vec<(String, Json)>,
        payload_by_variant: Vec<Option<usize>>,
        active: Option<usize>,
    },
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
    // number_nodes assigns final IDs after lowering can duplicate or discard
    // nodes. Still reserve each position because call slots share this counter.
    fn pending_id(&mut self) -> String {
        self.next_id += 1;
        String::new()
    }

    fn fresh_slot(&mut self) -> String {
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
            ("id", Json::Str(self.pending_id())),
            ("op", Json::Str("binary".into())),
            ("source", span_to_json(self.tcx, span)),
            ("type", bool_ty.clone()),
            ("operator", Json::Str("==".into())),
            ("left", index.clone()),
            ("right", Json::obj(vec![
                ("id", Json::Str(self.pending_id())),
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
            ("id", Json::Str(self.pending_id())),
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
        if let Some(SymVal::SharedScalar(value)) = env.get(&place.local) {
            if matches!(place.projection.as_ref(), [mir::ProjectionElem::Deref]) {
                return Ok(value.clone());
            }
            return Err("shared scalar reference may only be dereferenced".into());
        }
        if let Some(SymVal::SharedVecLen(_) | SymVal::SharedSliceLen(_)) = env.get(&place.local) {
            return Err("shared collection reference may only be queried for length".into());
        }
        if let Some(SymVal::Mutable { value, .. }) = env.get(&place.local) {
            if matches!(place.projection.as_ref(), [mir::ProjectionElem::Deref]) {
                return Ok(value.clone());
            }
            return Err("moving or reborrowing an exclusive reference requires a lifetime proof".into());
        }
        if let Some(SymVal::Enum { shared, tag, payloads, active, .. }) = env.get(&place.local) {
            let proj = place.projection.as_ref();
            let direct_payload = match (*shared, proj) {
                (false, [mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _)])
                | (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _)])
                    if *active == Some(variant.index()) && field.index() == 0 =>
                {
                    Some(variant.index())
                }
                (false, [mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _), mir::ProjectionElem::Field(inner, _)])
                | (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _), mir::ProjectionElem::Field(inner, _)])
                    if *active == Some(variant.index()) && field.index() == 0 && inner.index() == 0 =>
                {
                    Some(variant.index())
                }
                _ => None,
            };
            if let Some(v_idx) = direct_payload {
                return payloads[v_idx].clone().ok_or("missing enum payload".into());
            }
            if payloads.iter().all(|p| p.is_none())
                && matches!((*shared, proj), (false, []) | (true, [mir::ProjectionElem::Deref]))
            {
                return Ok(tag.clone());
            }
            return Err("payload access requires a matching discriminant branch".into());
        }
        if let Some(SymVal::TaggedValue { payload_fields, payload_by_variant, active, .. }) = env.get(&place.local) {
            let proj = place.projection.as_ref();
            if let [mir::ProjectionElem::Field(field, _)] = proj {
                if let Some((_, val)) = payload_fields.get(field.index()) {
                    return Ok(val.clone());
                }
            }
            let hit = match proj {
                [mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _)]
                    if *active == Some(variant.index()) && field.index() == 0 =>
                {
                    Some(variant.index())
                }
                [mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _), mir::ProjectionElem::Field(inner, _)]
                    if *active == Some(variant.index()) && field.index() == 0 && inner.index() == 0 =>
                {
                    Some(variant.index())
                }
                _ => None,
            };
            if let Some(v_idx) = hit {
                if let Some(Some(p_idx)) = payload_by_variant.get(v_idx) {
                    return Ok(payload_fields[*p_idx].1.clone());
                }
            }
            return Err("tagged value payload access requires a matching discriminant branch".into());
        }
        if let Some(SymVal::Projected { shared, record, exclusive, values, field_slots, nested_fields, tagged_fields, .. }) = env.get(&place.local) {
            use mir::ProjectionElem::{Deref, Downcast, Field};
            let by_ref = *shared || !exclusive.is_empty();
            let slot = match (by_ref, *record, place.projection.as_ref()) {
                // A whole-value move of a scalar newtype transfers its one
                // projected field, including in a direct record assignment.
                // Do not infer this from the number of tracked fields alone.
                (false, true, []) | (true, true, [Deref])
                    if scalar_newtype_inner(self.tcx, place.ty(self.body, self.tcx).ty).is_some()
                        && field_slots.as_slice() == [Some(0)]
                        && values.len() == 1 =>
                {
                    Some(0)
                }
                (true, false, [Deref]) => Some(0),
                (true, true, [Deref, Field(field, _)]) | (false, true, [Field(field, _)]) => {
                    field_slots.get(field.index()).copied().flatten()
                }
                (true, true, [Deref, Field(f1, _), Field(f2, _)])
                | (false, true, [Field(f1, _), Field(f2, _)]) => {
                    if let Some(&s) = nested_fields.get(&(f1.index(), f2.index())) {
                        Some(s)
                    } else if f2.index() == 0 {
                        // Unwrapping a 1-field scalar newtype stored directly in f1.
                        field_slots.get(f1.index()).copied().flatten()
                    } else {
                        None
                    }
                }
                (true, true, [Deref, Field(f1, _), Downcast(_, v), Field(inner, _)])
                | (false, true, [Field(f1, _), Downcast(_, v), Field(inner, _)])
                    if inner.index() == 0 =>
                {
                    tagged_fields.get(&vec![f1.index()]).and_then(|tf| {
                        tf.payload_by_variant
                            .get(v.index())
                            .copied()
                            .flatten()
                            .map(|pi| tf.payload_slots[pi].1)
                    })
                }
                (true, true, [Deref, Field(f1, _), Field(f2, _), Downcast(_, v), Field(inner, _)])
                | (false, true, [Field(f1, _), Field(f2, _), Downcast(_, v), Field(inner, _)])
                    if inner.index() == 0 =>
                {
                    tagged_fields
                        .get(&vec![f1.index(), f2.index()])
                        .and_then(|tf| {
                            tf.payload_by_variant
                                .get(v.index())
                                .copied()
                                .flatten()
                                .map(|pi| tf.payload_slots[pi].1)
                        })
                }
                _ => None,
            };
            let index = slot.ok_or("projected input may only be read as a scalar")?;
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
                                ("id", Json::Str(self.pending_id())),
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
                    if field_idx.index() == 0
                        && scalar_newtype_inner(self.tcx, self.body.local_decls[place.local].ty).is_some()
                    {
                        if let Some(SymVal::Expr(e)) = env.get(&place.local) {
                            return Ok(e.clone());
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
                SymVal::SharedScalar(_) | SymVal::SharedVecLen(_) | SymVal::SharedSliceLen(_) | SymVal::TaggedValue { .. } | SymVal::ByteSlice { .. } | SymVal::Array { .. } | SymVal::Projected { .. } | SymVal::Enum { .. } | SymVal::Mutable { .. } => unreachable!(),
                SymVal::CheckedTuple { .. } => return Err("unexpected direct read of checked-overflow tuple".into()),
            }
        }
        if let Some((param_id, param_ty)) = self.param_map.get(&place.local).cloned() {
            let id = self.pending_id();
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
        let val = if c.has_non_region_param() || c.has_aliases() {
            None
        } else {
            c.try_eval_bits(self.tcx, self.body.typing_env(self.tcx))
        };
        match (ty.kind(), val) {
            (TyKind::Bool, Some(bits)) => Ok(Json::obj(vec![
                ("id", Json::Str(self.pending_id())),
                ("op", Json::Str("literal".into())),
                ("source", span_to_json(self.tcx, span)),
                ("type", ty_to_json(self.tcx, ty)),
                ("value", Json::Bool(bits != 0)),
            ])),
            (TyKind::Int(kind), Some(bits)) => {
                let value = signed_value(self.tcx, *kind, bits);
                Ok(Json::obj(vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("literal".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ty_to_json(self.tcx, ty)),
                    ("value", Json::Int(value)),
                ]))
            }
            (TyKind::Uint(_), Some(bits)) => Ok(Json::obj(vec![
                ("id", Json::Str(self.pending_id())),
                ("op", Json::Str("literal".into())),
                ("source", span_to_json(self.tcx, span)),
                ("type", ty_to_json(self.tcx, ty)),
                ("value", Json::Uint(bits)),
            ])),
            (_, Some(bits)) if enum_output(self.tcx, ty).is_some() => Ok(Json::obj(vec![
                ("id", Json::Str(self.pending_id())),
                ("op", Json::Str("literal".into())),
                ("source", span_to_json(self.tcx, span)),
                ("type", output_type(self.tcx, ty)),
                ("value", discriminant_json(self.tcx, ty, bits)),
            ])),
            _ => Err(format!("unsupported constant `{c}` of type `{ty}`")),
        }
    }

    fn slice_length(op: &Operand<'tcx>, env: &HashMap<Local, SymVal>) -> Result<Json, String> {
        if let Operand::Copy(place) | Operand::Move(place) = op {
            if place.projection.is_empty() {
                if let Some(SymVal::ByteSlice { length, .. } | SymVal::SharedSliceLen(length)) = env.get(&place.local) {
                    return Ok(length.clone());
                }
            }
        }
        Err("metadata requires a supported slice".into())
    }

    fn eval_rvalue(&mut self, rvalue: &Rvalue<'tcx>, target_ty: Ty<'tcx>, env: &HashMap<Local, SymVal>, span: Span) -> Result<SymVal, String> {
        match rvalue {
            Rvalue::CopyForDeref(place)
            | Rvalue::Use(Operand::Copy(place) | Operand::Move(place), _)
                if is_shared_slice(target_ty) && !place.projection.is_empty() =>
            {
                let [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(field, ty)] =
                    place.projection.as_ref() else {
                        return Err("unsupported slice reference projection".into());
                    };
                let Some(SymVal::Projected { shared: true, slice_len_slots, values, .. }) =
                    env.get(&place.local) else {
                        return Err("slice field requires a shared input".into());
                    };
                if !is_shared_slice(*ty) {
                    return Err("slice field must be an immutable slice reference".into());
                }
                let slot = slice_len_slots.get(&field.index()).ok_or("untracked slice field")?;
                Ok(SymVal::SharedSliceLen(values[*slot].clone()))
            }
            Rvalue::Ref(_, mir::BorrowKind::Shared, place) => {
                if matches!(place.projection.as_ref(), [mir::ProjectionElem::Deref]) {
                    match env.get(&place.local) {
                        Some(slice @ (SymVal::ByteSlice { .. } | SymVal::SharedSliceLen(_))) => return Ok(slice.clone()),
                        Some(en @ SymVal::Enum { shared: true, .. }) => return Ok(en.clone()),
                        Some(proj @ SymVal::Projected { shared: true, exclusive, .. })
                            if exclusive.is_empty() =>
                        {
                            return Ok(proj.clone());
                        }
                        Some(SymVal::SharedScalar(v)) => return Ok(SymVal::SharedScalar(v.clone())),
                        _ => {}
                    }
                }
                if place.projection.is_empty() {
                    if let Some(SymVal::Enum { shared: false, tag, discriminants, payloads, active }) = env.get(&place.local) {
                        return Ok(SymVal::Enum {
                            shared: true,
                            tag: tag.clone(),
                            discriminants: discriminants.clone(),
                            payloads: payloads.clone(),
                            active: *active,
                        });
                    }
                    if let Some(SymVal::Projected { shared: false, record, exclusive, values, field_slots, nested_fields, tagged_fields, slice_len_slots, vec_len_slots }) = env.get(&place.local) {
                        if exclusive.is_empty() {
                            return Ok(SymVal::Projected {
                                shared: true,
                                record: *record,
                                exclusive: Vec::new(),
                                values: values.clone(),
                                field_slots: field_slots.clone(),
                                nested_fields: nested_fields.clone(),
                                tagged_fields: tagged_fields.clone(),
                                slice_len_slots: slice_len_slots.clone(),
                                vec_len_slots: vec_len_slots.clone(),
                            });
                        }
                    }
                    if let Some(tv @ SymVal::TaggedValue { .. }) = env.get(&place.local) {
                        return Ok(tv.clone());
                    }
                }
                if let Some(SymVal::Projected { shared, exclusive, values, tagged_fields, vec_len_slots, .. }) = env.get(&place.local) {
                    let by_ref = *shared || !exclusive.is_empty();
                    let key = match (by_ref, place.projection.as_ref()) {
                        (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)])
                        | (false, [mir::ProjectionElem::Field(f, _)]) => Some(vec![f.index()]),
                        (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, _)])
                        | (false, [mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, _)]) => {
                            Some(vec![f1.index(), f2.index()])
                        }
                        _ => None,
                    };
                    if let Some(k) = key {
                        if let Some(&len_slot) = vec_len_slots.get(&k) {
                            return Ok(SymVal::SharedVecLen(values[len_slot].clone()));
                        }
                        if let Some(tf) = tagged_fields.get(&k) {
                            let payload_fields = tf
                                .payload_slots
                                .iter()
                                .map(|(vname, slot)| (vname.clone(), values[*slot].clone()))
                                .collect();
                            return Ok(SymVal::TaggedValue {
                                tag: values[tf.tag_slot].clone(),
                                discriminants: tf.discriminants.clone(),
                                payload_fields,
                                payload_by_variant: tf.payload_by_variant.clone(),
                                active: None,
                            });
                        }
                    }
                }
                if let Ok(val) = self.eval_place(place, env, span) {
                    return Ok(SymVal::SharedScalar(val));
                }
                Err("unmodelled shared reborrow".into())
            }
            Rvalue::Aggregate(kind, _) if enum_output(self.tcx, target_ty).is_some() => {
                let def = enum_output(self.tcx, target_ty).unwrap();
                let mir::AggregateKind::Adt(_, variant, ..) = **kind else {
                    return Err("expected an enum constructor".into());
                };
                let bits = def.discriminant_for_variant(self.tcx, variant).val;
                Ok(SymVal::Expr(Json::obj(vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("literal".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", output_type(self.tcx, target_ty)),
                    ("value", discriminant_json(self.tcx, target_ty, bits)),
                ])))
            }
            Rvalue::Aggregate(kind, operands)
                if tagged_scalar_enum_info(self.tcx, target_ty).is_some() =>
            {
                let info = tagged_scalar_enum_info(self.tcx, target_ty).unwrap();
                let mir::AggregateKind::Adt(_, variant, ..) = **kind else {
                    return Err("expected a tagged enum constructor".into());
                };
                let v_idx = variant.index();
                let (bits, _, _) = info.variants.get(v_idx).ok_or("invalid enum variant")?;
                let tag = Json::obj(vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("literal".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ty_to_json(self.tcx, info.discr_ty)),
                    ("value", discriminant_json(self.tcx, target_ty, *bits)),
                ]);
                let discriminants = info.variants.iter().map(|(b, _, _)| *b).collect();
                let mut payload_fields = Vec::new();
                let mut payload_by_variant = Vec::new();
                for (i, (_, vname, pty_opt)) in info.variants.iter().enumerate() {
                    if let Some(pty) = pty_opt {
                        let p_idx = payload_fields.len();
                        let val = if i == v_idx {
                            let op = operands
                                .get(rustc_abi::FieldIdx::from_usize(0))
                                .ok_or("missing tagged enum payload operand")?;
                            self.eval_operand(op, env, span)?
                        } else {
                            let id = self.pending_id();
                            default_scalar_literal(self.tcx, *pty, id, span)
                        };
                        payload_fields.push((vname.clone(), val));
                        payload_by_variant.push(Some(p_idx));
                    } else {
                        payload_by_variant.push(None);
                    }
                }
                Ok(SymVal::TaggedValue {
                    tag,
                    discriminants,
                    payload_fields,
                    payload_by_variant,
                    active: Some(v_idx),
                })
            }
            Rvalue::Aggregate(kind, operands)
                if scalar_struct_output(self.tcx, target_ty).is_some() =>
            {
                let fields = scalar_struct_output(self.tcx, target_ty).unwrap();
                let mir::AggregateKind::Adt(..) = **kind else {
                    return Err("expected a struct constructor".into());
                };
                if operands.len() != fields.len() {
                    return Err("mismatched struct field count".into());
                }
                let mut payload_fields = Vec::with_capacity(fields.len());
                for (i, (fname, _)) in fields.into_iter().enumerate() {
                    let val = self.eval_operand(&operands[rustc_abi::FieldIdx::from_usize(i)], env, span)?;
                    payload_fields.push((fname, val));
                }
                let tag = Json::obj(vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("literal".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ty_to_json(self.tcx, self.tcx.types.u8)),
                    ("value", Json::Uint(0)),
                ]);
                Ok(SymVal::TaggedValue {
                    tag,
                    discriminants: vec![0],
                    payload_fields,
                    payload_by_variant: vec![None],
                    active: Some(0),
                })
            }
            Rvalue::Aggregate(kind, operands)
                if scalar_newtype_inner(self.tcx, target_ty).is_some() && operands.len() == 1 =>
            {
                let mir::AggregateKind::Adt(..) = **kind else {
                    return Err("expected a struct constructor".into());
                };
                let inner = self.eval_operand(&operands[rustc_abi::FieldIdx::from_usize(0)], env, span)?;
                Ok(SymVal::Expr(inner))
            }
            Rvalue::UnaryOp(UnOp::PtrMetadata, op) => {
                Ok(SymVal::Expr(Self::slice_length(op, env)?))
            }
            Rvalue::Discriminant(place) => {
                if let Some(SymVal::Enum { shared, tag, .. }) = env.get(&place.local) {
                    if matches!((*shared, place.projection.as_ref()),
                        (false, []) | (true, [mir::ProjectionElem::Deref])) {
                        return Ok(SymVal::Discriminant { source: place.local, tag: tag.clone() });
                    }
                    return Err("enum discriminant must refer to the original input".into());
                }
                if let Some(SymVal::TaggedValue { tag, .. }) = env.get(&place.local) {
                    if place.projection.is_empty() {
                        return Ok(SymVal::Discriminant { source: place.local, tag: tag.clone() });
                    }
                }
                if let Some(SymVal::Projected { shared, exclusive, values, tagged_fields, .. }) = env.get(&place.local) {
                    let by_ref = *shared || !exclusive.is_empty();
                    let key = match (by_ref, place.projection.as_ref()) {
                        (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)])
                        | (false, [mir::ProjectionElem::Field(f, _)]) => Some(vec![f.index()]),
                        (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, _)])
                        | (false, [mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, _)]) => {
                            Some(vec![f1.index(), f2.index()])
                        }
                        _ => None,
                    };
                    if let Some(k) = key {
                        if let Some(tf) = tagged_fields.get(&k) {
                            return Ok(SymVal::Expr(values[tf.tag_slot].clone()));
                        }
                    }
                }
                // Fieldless enum stored in a projected struct field or scalar expression.
                if enum_output(self.tcx, place.ty(self.body, self.tcx).ty).is_some() {
                    if let Ok(tag) = self.eval_place(place, env, span) {
                        return Ok(SymVal::Expr(tag));
                    }
                }
                Err("discriminant requires a supported enum input".into())
            }
            Rvalue::Use(op, _) => {
                if let Operand::Copy(place) | Operand::Move(place) = op {
                    if place.projection.is_empty() {
                        if let Some(tv @ SymVal::TaggedValue { .. }) = env.get(&place.local) {
                            return Ok(tv.clone());
                        }
                        if let Some(SymVal::Enum { shared: false, tag, discriminants, payloads, active }) = env.get(&place.local) {
                            if let Some(info) = tagged_scalar_enum_info(self.tcx, target_ty) {
                                let mut payload_fields = Vec::new();
                                let mut payload_by_variant = Vec::new();
                                for (i, (_, vname, pty_opt)) in info.variants.iter().enumerate() {
                                    if pty_opt.is_some() {
                                        let p_idx = payload_fields.len();
                                        let val = payloads
                                            .get(i)
                                            .and_then(|o| o.clone())
                                            .ok_or("missing enum payload for copy")?;
                                        payload_fields.push((vname.clone(), val));
                                        payload_by_variant.push(Some(p_idx));
                                    } else {
                                        payload_by_variant.push(None);
                                    }
                                }
                                return Ok(SymVal::TaggedValue {
                                    tag: tag.clone(),
                                    discriminants: discriminants.clone(),
                                    payload_fields,
                                    payload_by_variant,
                                    active: *active,
                                });
                            }
                        }
                    }
                    if let Some(SymVal::Projected { shared, exclusive, values, tagged_fields, .. }) = env.get(&place.local) {
                        let by_ref = *shared || !exclusive.is_empty();
                        let key = match (by_ref, place.projection.as_ref()) {
                            (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)])
                            | (false, [mir::ProjectionElem::Field(f, _)]) => Some(vec![f.index()]),
                            (true, [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, _)])
                            | (false, [mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, _)]) => {
                                Some(vec![f1.index(), f2.index()])
                            }
                            _ => None,
                        };
                        if let Some(k) = key {
                            if let Some(tf) = tagged_fields.get(&k) {
                                let payload_fields = tf
                                    .payload_slots
                                    .iter()
                                    .map(|(vname, slot)| (vname.clone(), values[*slot].clone()))
                                    .collect();
                                return Ok(SymVal::TaggedValue {
                                    tag: values[tf.tag_slot].clone(),
                                    discriminants: tf.discriminants.clone(),
                                    payload_fields,
                                    payload_by_variant: tf.payload_by_variant.clone(),
                                    active: None,
                                });
                            }
                        }
                    }
                }
                Ok(SymVal::Expr(self.eval_operand(op, env, span)?))
            }
            Rvalue::UnaryOp(UnOp::Not, op) => {
                let operand = self.eval_operand(op, env, span)?;
                let ty_j = ty_to_json(self.tcx, target_ty);
                if matches!(target_ty.kind(), TyKind::Bool) {
                    Ok(SymVal::Expr(Json::obj(vec![
                        ("id", Json::Str(self.pending_id())),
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
                        ("id", Json::Str(self.pending_id())),
                        ("op", Json::Str("literal".into())),
                        ("source", source.clone()),
                        ("type", ty_j.clone()),
                        ("value", Json::Uint(u128::MAX >> (128 - width))),
                    ]);
                    Ok(SymVal::Expr(Json::obj(vec![
                        ("id", Json::Str(self.pending_id())),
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
                    ("id", Json::Str(self.pending_id())),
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
                            ("id", Json::Str(self.pending_id())),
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
                            ("id", Json::Str(self.pending_id())),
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
                            ("id", Json::Str(self.pending_id())),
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
                        ("id", Json::Str(self.pending_id())),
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
                    if let Some(SymVal::Projected { exclusive, field_slots, nested_fields, tagged_fields, .. }) = local_env.get(&place.local) {
                        if !exclusive.is_empty() {
                            let (scalar_slot, tagged_key, ty) = match place.projection.as_ref() {
                                [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(field, ty)] => (
                                    field_slots.get(field.index()).copied().flatten(),
                                    Some(vec![field.index()]),
                                    *ty,
                                ),
                                [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f1, _), mir::ProjectionElem::Field(f2, ty)] => (
                                    nested_fields.get(&(f1.index(), f2.index())).copied(),
                                    Some(vec![f1.index(), f2.index()]),
                                    *ty,
                                ),
                                _ => return Err("exclusive record requires a direct field update".into()),
                            };
                            if let Some(slot) = scalar_slot {
                                let SymVal::Expr(value) = self.eval_rvalue(rvalue, ty, &local_env, stmt.source_info.span)? else {
                                    return Err("record update requires a scalar value".into());
                                };
                                let Some(SymVal::Projected { values, .. }) = local_env.get_mut(&place.local) else { unreachable!() };
                                *values.get_mut(slot).ok_or("unknown exclusive field")? = value;
                                continue;
                            }
                            if let Some(tf) = tagged_key.and_then(|k| tagged_fields.get(&k).cloned()) {
                                let SymVal::TaggedValue { tag, payload_fields, .. } =
                                    self.eval_rvalue(rvalue, ty, &local_env, stmt.source_info.span)?
                                else {
                                    return Err("tagged record field update requires a tagged scalar value".into());
                                };
                                let Some(SymVal::Projected { values, .. }) = local_env.get_mut(&place.local) else { unreachable!() };
                                values[tf.tag_slot] = tag;
                                for ((expected_name, slot), (actual_name, val)) in
                                    tf.payload_slots.iter().zip(payload_fields.into_iter())
                                {
                                    if expected_name != &actual_name {
                                        return Err("mismatched tagged field payload".into());
                                    }
                                    values[*slot] = val;
                                }
                                continue;
                            }
                            return Err("unknown exclusive field".into());
                        }
                    }
                    if let [mir::ProjectionElem::Field(field, ty)] = place.projection.as_ref() {
                        let SymVal::Expr(value) = self.eval_rvalue(rvalue, *ty, &local_env, stmt.source_info.span)? else {
                            return Err("field update must store an integer".into());
                        };
                        let Some(SymVal::Projected { shared: false, record: true, values, field_slots, .. }) = local_env.get_mut(&place.local) else {
                            return Err("field update requires an owned scalar record".into());
                        };
                        let slot = field_slots.get(field.index()).copied().flatten().ok_or("unknown field in assignment")?;
                        *values.get_mut(slot).ok_or("unknown field in assignment")? = value;
                        continue;
                    }
                    if !place.projection.is_empty() {
                        visiting.remove(&bb);
                        return Err("assignment to projected place (field/deref/index) is outside the scalar fragment".into());
                    }
                    let target_ty = self.body.local_decls[place.local].ty;
                    if place.local == mir::RETURN_PLACE {
                        if let Some(def) = enum_output(self.tcx, target_ty) {
                            if let Rvalue::Aggregate(kind, _) = rvalue {
                                let mir::AggregateKind::Adt(_, variant, ..) = **kind else {
                                    return Err("expected an enum constructor".into());
                                };
                                let bits = def.discriminant_for_variant(self.tcx, variant).val;
                                local_env.insert(place.local, SymVal::Expr(Json::obj(vec![
                                    ("id", Json::Str(self.pending_id())),
                                    ("op", Json::Str("literal".into())),
                                    ("source", span_to_json(self.tcx, stmt.source_info.span)),
                                    ("type", output_type(self.tcx, target_ty)),
                                    ("value", discriminant_json(self.tcx, target_ty, bits)),
                                ])));
                                continue;
                            }
                        }
                    }
                    if *place == Place::from(mir::RETURN_PLACE) && target_ty.is_unit()
                        && matches!(rvalue, Rvalue::Use(Operand::Constant(_), _)) {
                        local_env.insert(place.local, SymVal::Expr(Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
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
                let (ret_val, result_fields_opt) = if let Some(SymVal::TaggedValue { tag, payload_fields, .. }) =
                    local_env.get(&ret_place.local)
                {
                    let mut rf = BTreeMap::new();
                    rf.insert("tag".to_string(), tag.clone());
                    for (vname, expr) in payload_fields {
                        rf.insert(vname.clone(), expr.clone());
                    }
                    (tag.clone(), Some(rf))
                } else {
                    (self.eval_place(&ret_place, &local_env, term.source_info.span)?, None)
                };
                let mut result = vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("return".into())),
                    ("source", span_to_json(self.tcx, term.source_info.span)),
                    ("type", output_type(self.tcx, self.body.return_ty())),
                    ("value", ret_val),
                ];
                if let Some(rf) = result_fields_opt {
                    result.push(("result_fields", Json::Obj(rf)));
                }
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
                    let mut arms: Vec<(u128, usize, BasicBlock)> = if let Some(local) = source {
                        let discriminants = match local_env.get(&local) {
                            Some(SymVal::Enum { discriminants, .. })
                            | Some(SymVal::TaggedValue { discriminants, .. }) => discriminants,
                            _ => return Err("enum changed between discriminant and switch".into()),
                        };
                        discriminants
                            .iter()
                            .enumerate()
                            .map(|(v_idx, &bits)| (bits, v_idx, targets.target_for_value(bits)))
                            .collect()
                    } else {
                        targets.iter().map(|(bits, target)| (bits, 0, target)).collect()
                    };
                    let mut arm = |this: &mut Self, v_idx: usize, target| {
                        let mut branch = local_env.clone();
                        if let Some(local) = source {
                            match branch.get_mut(&local) {
                                Some(SymVal::Enum { active, .. })
                                | Some(SymVal::TaggedValue { active, .. }) => {
                                    *active = Some(v_idx);
                                }
                                _ => {}
                            }
                        }
                        this.lower_block(target, branch, visiting)
                    };
                    let mut cases = if source.is_some() {
                        let (_, v_idx, target) = arms.pop().ok_or("empty enum")?;
                        arm(self, v_idx, target)?
                    } else {
                        arm(self, 0, targets.otherwise())?
                    };
                    let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                    for (bits, v_idx, target) in arms {
                        let literal = match discr_ty.kind() {
                            TyKind::Int(kind) => Json::Int(signed_value(self.tcx, *kind, bits)),
                            _ => Json::Uint(bits),
                        };
                        let condition = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str("==".into())),
                            ("left", value.clone()),
                            ("right", Json::obj(vec![
                                ("id", Json::Str(self.pending_id())),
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
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("if".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", output_type(self.tcx, self.body.return_ty())),
                            ("condition", condition),
                            ("then", arm(self, v_idx, target)?),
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
                        ("id", Json::Str(self.pending_id())),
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
                            ("id", Json::Str(self.pending_id())),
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
                            ("id", Json::Str(self.pending_id())),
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
                    ("id", Json::Str(self.pending_id())),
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
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, term.source_info.span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.u8)),
                            ("value", Json::Uint(0)),
                        ])));
                        self.lower_block(target.ok_or("missing drop continuation")?, local_env, visiting)
                    } else if scalar_calls::unsigned_saturating_sub(self.tcx, self.body, &term.kind) {
                        let dest = destination.as_local().ok_or("projected saturating subtraction")?;
                        let value = self.saturating_difference(&args[0].node, &args[1].node, &local_env, term.source_info.span)?;
                        local_env.insert(dest, SymVal::Expr(value));
                        self.lower_block(target.ok_or("missing saturating subtraction continuation")?, local_env, visiting)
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
                    } else if krate == "alloc"
                        && (callee_path.ends_with("::vec::Vec::<T>::len")
                            || callee_path.ends_with("::vec::Vec::<T, A>::len"))
                        && args.len() == 1
                        && destination.projection.is_empty()
                    {
                        let next_bb = target.ok_or("missing Vec::len continuation")?;
                        let len_expr = match &args[0].node {
                            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
                                match local_env.get(&p.local) {
                                    Some(SymVal::SharedVecLen(l)) => l.clone(),
                                    _ => return Err("Vec::len requires a projected Vec field".into()),
                                }
                            }
                            _ => return Err("Vec::len requires a local reference".into()),
                        };
                        local_env.insert(destination.local, SymVal::Expr(len_expr));
                        self.lower_block(next_bb, local_env, visiting)
                    } else if krate == "alloc"
                        && (callee_path.ends_with("::vec::Vec::<T>::is_empty")
                            || callee_path.ends_with("::vec::Vec::<T, A>::is_empty"))
                        && args.len() == 1
                        && destination.projection.is_empty()
                    {
                        let next_bb = target.ok_or("missing Vec::is_empty continuation")?;
                        let span = term.source_info.span;
                        let len_expr = match &args[0].node {
                            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
                                match local_env.get(&p.local) {
                                    Some(SymVal::SharedVecLen(l)) => l.clone(),
                                    _ => return Err("Vec::is_empty requires a projected Vec field".into()),
                                }
                            }
                            _ => return Err("Vec::is_empty requires a local reference".into()),
                        };
                        let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                        let zero = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.usize)),
                            ("value", Json::Uint(0)),
                        ]);
                        let eq = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str("==".into())),
                            ("left", len_expr),
                            ("right", zero),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", bool_ty),
                                ("overflow", Json::Str("not-applicable".into())),
                            ])),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ]);
                        local_env.insert(destination.local, SymVal::Expr(eq));
                        self.lower_block(next_bb, local_env, visiting)
                    } else if slice_is_empty(self.tcx, self.body, &term.kind)
                        && destination.projection.is_empty()
                    {
                        let next_bb = target.ok_or("missing slice::is_empty continuation")?;
                        let span = term.source_info.span;
                        let length = Self::slice_length(&args[0].node, &local_env)?;
                        let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                        let zero = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.usize)),
                            ("value", Json::Uint(0)),
                        ]);
                        let eq = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str("==".into())),
                            ("left", length),
                            ("right", zero),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", bool_ty),
                                ("overflow", Json::Str("not-applicable".into())),
                            ])),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ]);
                        local_env.insert(destination.local, SymVal::Expr(eq));
                        self.lower_block(next_bb, local_env, visiting)
                    } else if krate == "core"
                        && (callee_path.ends_with("::option::Option::<T>::is_some")
                            || callee_path.ends_with("::option::Option::<T>::is_none")
                            || callee_path.ends_with("::result::Result::<T, E>::is_ok")
                            || callee_path.ends_with("::result::Result::<T, E>::is_err"))
                        && args.len() == 1
                        && destination.projection.is_empty()
                    {
                        let next_bb = target.ok_or("missing Option/Result predicate continuation")?;
                        let span = term.source_info.span;
                        let tag_expr = match &args[0].node {
                            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
                                match local_env.get(&p.local) {
                                    Some(SymVal::Enum { tag, .. })
                                    | Some(SymVal::TaggedValue { tag, .. }) => tag.clone(),
                                    _ => return Err("Option/Result predicate requires a projected enum".into()),
                                }
                            }
                            _ => return Err("Option/Result predicate requires a local".into()),
                        };
                        let expected_tag: i128 = if callee_path.ends_with("::is_some")
                            || callee_path.ends_with("::is_err")
                        {
                            1
                        } else {
                            0
                        };
                        let tag_ty = match &tag_expr {
                            Json::Obj(m) => m.get("type").cloned().unwrap_or_else(|| ty_to_json(self.tcx, self.tcx.types.isize)),
                            _ => ty_to_json(self.tcx, self.tcx.types.isize),
                        };
                        let tag_lit_val = match &tag_ty {
                            Json::Obj(m) if matches!(m.get("signed"), Some(Json::Bool(false))) => {
                                Json::Uint(expected_tag as u128)
                            }
                            _ => Json::Int(expected_tag),
                        };
                        let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                        let eq = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str("==".into())),
                            ("left", tag_expr),
                            ("right", Json::obj(vec![
                                ("id", Json::Str(self.pending_id())),
                                ("op", Json::Str("literal".into())),
                                ("source", span_to_json(self.tcx, span)),
                                ("type", tag_ty),
                                ("value", tag_lit_val),
                            ])),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", bool_ty),
                                ("overflow", Json::Str("not-applicable".into())),
                            ])),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ]);
                        local_env.insert(destination.local, SymVal::Expr(eq));
                        self.lower_block(next_bb, local_env, visiting)
                    } else if krate == "core"
                        && callee_path.ends_with("::option::Option::<T>::unwrap_or")
                        && args.len() == 2
                        && destination.projection.is_empty()
                    {
                        let next_bb = target.ok_or("missing Option::unwrap_or continuation")?;
                        let span = term.source_info.span;
                        let (tag_expr, some_expr) = match &args[0].node {
                            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => {
                                match local_env.get(&p.local) {
                                    Some(SymVal::TaggedValue { tag, payload_fields, .. })
                                        if payload_fields.len() == 1 =>
                                    {
                                        (tag.clone(), payload_fields[0].1.clone())
                                    }
                                    Some(SymVal::Enum { tag, payloads, .. }) => {
                                        let some = payloads
                                            .get(1)
                                            .and_then(|o| o.clone())
                                            .ok_or("Option::unwrap_or missing Some payload")?;
                                        (tag.clone(), some)
                                    }
                                    _ => return Err("Option::unwrap_or requires a scalar Option".into()),
                                }
                            }
                            _ => return Err("Option::unwrap_or requires a local Option".into()),
                        };
                        let default_expr = self.eval_operand(&args[1].node, &local_env, span)?;
                        let tag_ty = match &tag_expr {
                            Json::Obj(m) => m.get("type").cloned().unwrap_or_else(|| ty_to_json(self.tcx, self.tcx.types.isize)),
                            _ => ty_to_json(self.tcx, self.tcx.types.isize),
                        };
                        let one_val = match &tag_ty {
                            Json::Obj(m) if matches!(m.get("signed"), Some(Json::Bool(false))) => Json::Uint(1),
                            _ => Json::Int(1),
                        };
                        let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                        let cond = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str("==".into())),
                            ("left", tag_expr),
                            ("right", Json::obj(vec![
                                ("id", Json::Str(self.pending_id())),
                                ("op", Json::Str("literal".into())),
                                ("source", span_to_json(self.tcx, span)),
                                ("type", tag_ty),
                                ("value", one_val),
                            ])),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", bool_ty),
                                ("overflow", Json::Str("not-applicable".into())),
                            ])),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ]);
                        let dest_ty = output_type(self.tcx, self.body.local_decls[destination.local].ty);
                        let expr = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("conditional".into())),
                            ("type", dest_ty),
                            ("source", span_to_json(self.tcx, span)),
                            ("condition", cond),
                            ("then", some_expr),
                            ("else", default_expr),
                        ]);
                        local_env.insert(destination.local, SymVal::Expr(expr));
                        self.lower_block(next_bb, local_env, visiting)
                    } else if krate == "core"
                        && callee_path.ends_with("::bool::<impl bool>::then_some")
                        && args.len() == 2
                        && destination.projection.is_empty()
                        && tagged_scalar_enum_info(self.tcx, self.body.local_decls[destination.local].ty).is_some()
                    {
                        let next_bb = target.ok_or("missing bool::then_some continuation")?;
                        let span = term.source_info.span;
                        let dest_ty = self.body.local_decls[destination.local].ty;
                        let info = tagged_scalar_enum_info(self.tcx, dest_ty).unwrap();
                        let cond = self.eval_operand(&args[0].node, &local_env, span)?;
                        let val = self.eval_operand(&args[1].node, &local_env, span)?;
                        let discr_j = ty_to_json(self.tcx, info.discr_ty);
                        let (b0, b1) = (info.variants[0].0, info.variants[1].0);
                        let tag = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("conditional".into())),
                            ("type", discr_j.clone()),
                            ("source", span_to_json(self.tcx, span)),
                            ("condition", cond),
                            ("then", Json::obj(vec![
                                ("id", Json::Str(self.pending_id())),
                                ("op", Json::Str("literal".into())),
                                ("source", span_to_json(self.tcx, span)),
                                ("type", discr_j.clone()),
                                ("value", discriminant_json(self.tcx, dest_ty, b1)),
                            ])),
                            ("else", Json::obj(vec![
                                ("id", Json::Str(self.pending_id())),
                                ("op", Json::Str("literal".into())),
                                ("source", span_to_json(self.tcx, span)),
                                ("type", discr_j),
                                ("value", discriminant_json(self.tcx, dest_ty, b0)),
                            ])),
                        ]);
                        local_env.insert(destination.local, SymVal::TaggedValue {
                            tag,
                            discriminants: vec![b0, b1],
                            payload_fields: vec![("Some".to_string(), val)],
                            payload_by_variant: vec![None, Some(0)],
                            active: None,
                        });
                        self.lower_block(next_bb, local_env, visiting)
                    } else if krate == "core"
                        && callee_path.ends_with("::time::Duration::from_secs")
                        && args.len() == 1
                        && destination.projection.is_empty()
                    {
                        let next_bb = target.ok_or("missing Duration::from_secs continuation")?;
                        let span = term.source_info.span;
                        let secs = self.eval_operand(&args[0].node, &local_env, span)?;
                        let nanos = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.u32)),
                            ("value", Json::Uint(0)),
                        ]);
                        let tag = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.u8)),
                            ("value", Json::Uint(0)),
                        ]);
                        local_env.insert(destination.local, SymVal::TaggedValue {
                            tag,
                            discriminants: vec![0],
                            payload_fields: vec![("secs".into(), secs), ("nanos".into(), nanos)],
                            payload_by_variant: vec![None],
                            active: Some(0),
                        });
                        self.lower_block(next_bb, local_env, visiting)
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
                                    ("id", Json::Str(self.pending_id())),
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
                    } else if let (Some(cmp_op), Some(next_bb)) = (
                        if krate == "core" && callee_path.ends_with("::cmp::PartialEq::eq") {
                            Some("==")
                        } else if krate == "core" && callee_path.ends_with("::cmp::PartialEq::ne") {
                            Some("!=")
                        } else {
                            None
                        },
                        *target,
                    ) {
                        if args.len() != 2 || !destination.projection.is_empty() {
                            Err(format!("unexpected equality call shape for `{callee_path}`"))
                        } else {
                            let eval_ref_scalar = |this: &mut Self, op: &Operand<'tcx>, span: Span| -> Result<Json, String> {
                                if let Operand::Copy(p) | Operand::Move(p) = op {
                                    if p.projection.is_empty() {
                                        match local_env.get(&p.local) {
                                            Some(SymVal::SharedScalar(v)) => return Ok(v.clone()),
                                            Some(SymVal::Enum { tag, payloads, .. })
                                                if payloads.iter().all(|x| x.is_none()) =>
                                            {
                                                return Ok(tag.clone());
                                            }
                                            Some(SymVal::Projected { shared: true, record: false, values, .. })
                                                if values.len() == 1 =>
                                            {
                                                return Ok(values[0].clone());
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                                this.eval_operand(op, &local_env, span)
                            };
                            let span = term.source_info.span;
                            let lhs = eval_ref_scalar(self, &args[0].node, span)?;
                            let rhs = eval_ref_scalar(self, &args[1].node, span)?;
                            let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                            let expr = Json::obj(vec![
                                ("id", Json::Str(self.pending_id())),
                                ("op", Json::Str("binary".into())),
                                ("source", span_to_json(self.tcx, span)),
                                ("type", bool_ty.clone()),
                                ("operator", Json::Str(cmp_op.into())),
                                ("left", lhs),
                                ("right", rhs),
                                ("domain", Json::obj(vec![
                                    ("arithmetic", Json::Str("non-arithmetic".into())),
                                    ("type", bool_ty),
                                    ("overflow", Json::Str("not-applicable".into())),
                                ])),
                                ("requires", Json::Arr(vec![])),
                                ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                            ]);
                            local_env.insert(destination.local, SymVal::Expr(expr));
                            self.lower_block(next_bb, local_env, visiting)
                        }
                    } else if krate == "core"
                        && (callee_path.ends_with("::cmp::min") || callee_path.ends_with("::cmp::max"))
                        && args.len() == 2
                        && destination.projection.is_empty()
                        && matches!(
                            self.body.local_decls[destination.local].ty.kind(),
                            TyKind::Uint(_) | TyKind::Int(_)
                        )
                    {
                        let next_bb = target.ok_or("missing min/max continuation")?;
                        let span = term.source_info.span;
                        let lhs = self.eval_operand(&args[0].node, &local_env, span)?;
                        let rhs = self.eval_operand(&args[1].node, &local_env, span)?;
                        let dest_ty = ty_to_json(self.tcx, self.body.local_decls[destination.local].ty);
                        let bool_ty = ty_to_json(self.tcx, self.tcx.types.bool);
                        let op_str = if callee_path.ends_with("::min") { "<=" } else { ">=" };
                        let cond = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("binary".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", bool_ty.clone()),
                            ("operator", Json::Str(op_str.into())),
                            ("left", lhs.clone()),
                            ("right", rhs.clone()),
                            ("domain", Json::obj(vec![
                                ("arithmetic", Json::Str("non-arithmetic".into())),
                                ("type", bool_ty),
                                ("overflow", Json::Str("not-applicable".into())),
                            ])),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ]);
                        let expr = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("conditional".into())),
                            ("type", dest_ty),
                            ("source", span_to_json(self.tcx, span)),
                            ("condition", cond),
                            ("then", lhs),
                            ("else", rhs),
                        ]);
                        local_env.insert(destination.local, SymVal::Expr(expr));
                        self.lower_block(next_bb, local_env, visiting)
                    } else if krate == "core"
                        && callee_path.ends_with("::convert::From::from")
                        && args.len() == 1
                        && destination.projection.is_empty()
                        && matches!(
                            args[0].node.ty(self.body, self.tcx).kind(),
                            TyKind::Uint(_) | TyKind::Int(_)
                        )
                        && matches!(
                            self.body.local_decls[destination.local].ty.kind(),
                            TyKind::Uint(_) | TyKind::Int(_)
                        )
                    {
                        let next_bb = target.ok_or("missing From::from continuation")?;
                        let span = term.source_info.span;
                        let inner = self.eval_operand(&args[0].node, &local_env, span)?;
                        let dest_ty = self.body.local_decls[destination.local].ty;
                        let expr = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("convert".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_to_json(self.tcx, dest_ty)),
                            ("value", inner),
                            ("rule", Json::Str("congruent-modulo-destination-width".into())),
                            ("requires", Json::Arr(vec![])),
                            ("outcomes", Json::Arr(vec![Json::Str("normal".into())])),
                        ]);
                        local_env.insert(destination.local, SymVal::Expr(expr));
                        self.lower_block(next_bb, local_env, visiting)
                    } else if callee_def_id.as_local().is_some_and(|local| {
                        !has_type_or_const_generics(self.tcx, *callee_def_id)
                            && !self.tcx.asyncness(*callee_def_id).is_async()
                            && self.tcx.fn_sig(*callee_def_id).instantiate_identity().skip_binder().safety()
                                != Safety::Unsafe
                            && !extract_doc_contracts(self.tcx, local, &safety_analysis::TraitContractTable::empty()).is_empty()
                    }) {
                        let Some(next) = *target else {
                            return Err("non-returning call requires an outcome proof".into());
                        };
                        if !destination.projection.is_empty() || matches!(local_env.get(&destination.local),
                            Some(SymVal::Mutable { .. })) {
                            return Err("projected call result requires an effect model".into());
                        }
                        let span = term.source_info.span;
                        let slot = self.fresh_slot();
                        let ty = output_type(self.tcx, self.body.local_decls[destination.local].ty);
                        let projected = if let [arg] = args.as_ref() {
                            self.shared_record_arguments(*callee_def_id, &arg.node, &local_env)
                        } else { None };
                        let values = if let Some(fields) = projected {
                            fields
                        } else {
                            args.iter().map(|arg| {
                                if let Operand::Copy(p) | Operand::Move(p) = &arg.node {
                                    if p.projection.is_empty() {
                                        match local_env.get(&p.local) {
                                            Some(SymVal::SharedScalar(v)) => return Ok(v.clone()),
                                            Some(SymVal::Enum { tag, payloads, .. })
                                                if payloads.iter().all(|x| x.is_none()) =>
                                            {
                                                return Ok(tag.clone());
                                            }
                                            Some(SymVal::Projected {
                                                shared: true,
                                                values,
                                                ..
                                            }) if values.len() == 1 => {
                                                return Ok(values[0].clone());
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                                self.eval_operand(&arg.node, &local_env, arg.span)
                            })
                            .collect::<Result<Vec<_>, _>>()?
                        };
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
                    } else if target.is_none()
                        && krate == "core"
                        && (callee_path.contains("::panicking::")
                            || callee_path.ends_with("::panic_fmt")
                            || callee_path.ends_with("::panic")
                            || callee_path.ends_with("::assert_failed"))
                    {
                        let span = term.source_info.span;
                        let ret_ty = self.body.return_ty();
                        let ret_j = output_type(self.tcx, ret_ty);
                        let mut ret_entries = vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("return".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ret_j.clone()),
                            (
                                "value",
                                Json::obj(vec![
                                    ("id", Json::Str(self.pending_id())),
                                    ("op", Json::Str("literal".into())),
                                    ("source", span_to_json(self.tcx, span)),
                                    ("type", ret_j.clone()),
                                    ("value", match ret_ty.kind() {
                                        TyKind::Bool => Json::Bool(false),
                                        TyKind::Int(_) => Json::Int(0),
                                        _ => Json::Uint(0),
                                    }),
                                ]),
                            ),
                        ];
                        if let Some(fields) = scalar_struct_output(self.tcx, ret_ty) {
                            let mut rf = Vec::new();
                            rf.push((
                                "tag".to_string(),
                                Json::obj(vec![
                                    ("id", Json::Str(self.pending_id())),
                                    ("op", Json::Str("literal".into())),
                                    ("source", span_to_json(self.tcx, span)),
                                    ("type", ret_j.clone()),
                                    ("value", Json::Uint(0)),
                                ]),
                            ));
                            for (fname, fty) in fields {
                                let fj = output_type(self.tcx, fty);
                                rf.push((
                                    fname,
                                    Json::obj(vec![
                                        ("id", Json::Str(self.pending_id())),
                                        ("op", Json::Str("literal".into())),
                                        ("source", span_to_json(self.tcx, span)),
                                        ("type", fj),
                                        ("value", match fty.kind() {
                                            TyKind::Bool => Json::Bool(false),
                                            TyKind::Int(_) => Json::Int(0),
                                            _ => Json::Uint(0),
                                        }),
                                    ]),
                                ));
                            }
                            ret_entries.push((
                                "result_fields",
                                Json::Obj(rf.into_iter().collect()),
                            ));
                        }
                        let ret_stmt = Json::obj(ret_entries);
                        let false_lit = Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ty_to_json(self.tcx, self.tcx.types.bool)),
                            ("value", Json::Bool(false)),
                        ]);
                        Ok(Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("assert".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ret_j),
                            ("condition", false_lit),
                            ("failure", Json::Str("panic".into())),
                            ("then", ret_stmt),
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
            TerminatorKind::Unreachable => {
                let span = term.source_info.span;
                let ret_ty = self.body.return_ty();
                let ret_j = output_type(self.tcx, ret_ty);
                let dummy = match ret_ty.kind() {
                    TyKind::Bool => Json::Bool(false),
                    TyKind::Int(_) => Json::Int(0),
                    _ if enum_output(self.tcx, ret_ty).is_some() => {
                        let def = enum_output(self.tcx, ret_ty).unwrap();
                        let bits = def
                            .variants()
                            .iter_enumerated()
                            .next()
                            .map(|(idx, _)| def.discriminant_for_variant(self.tcx, idx).val)
                            .unwrap_or(0);
                        discriminant_json(self.tcx, ret_ty, bits)
                    }
                    _ => Json::Uint(0),
                };
                let ret_stmt = Json::obj(vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("return".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ret_j.clone()),
                    (
                        "value",
                        Json::obj(vec![
                            ("id", Json::Str(self.pending_id())),
                            ("op", Json::Str("literal".into())),
                            ("source", span_to_json(self.tcx, span)),
                            ("type", ret_j.clone()),
                            ("value", dummy),
                        ]),
                    ),
                ]);
                let false_lit = Json::obj(vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("literal".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ty_to_json(self.tcx, self.tcx.types.bool)),
                    ("value", Json::Bool(false)),
                ]);
                Ok(Json::obj(vec![
                    ("id", Json::Str(self.pending_id())),
                    ("op", Json::Str("assert".into())),
                    ("source", span_to_json(self.tcx, span)),
                    ("type", ret_j),
                    ("condition", false_lit),
                    ("failure", Json::Str("panic".into())),
                    ("then", ret_stmt),
                ]))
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

fn nonzero_scalar<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let TyKind::Adt(def, args) = ty.kind() else { return None; };
    if !tcx.is_diagnostic_item(rustc_span::sym::NonZero, def.did()) {
        return None;
    }
    args.types().next().filter(|t| matches!(t.kind(), TyKind::Uint(_) | TyKind::Int(_)))
}

fn nonzero_get<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, term: &TerminatorKind<'tcx>) -> bool {
    let TerminatorKind::Call { func, args, destination, .. } = term else { return false; };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else { return false; };
    args.len() == 1 && tcx.crate_name(id.krate).as_str() == "core"
        && tcx.trait_of_assoc(id).is_none()
        && tcx.opt_item_name(id).is_some_and(|name| name.as_str() == "get")
        && nonzero_scalar(tcx, args[0].node.ty(body, tcx)) == Some(destination.ty(body, tcx).ty)
}

fn is_shared_slice(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, inner, mode)
        if !mode.is_mut() && matches!(inner.kind(), TyKind::Slice(_)))
}

fn slice_is_empty<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, term: &TerminatorKind<'tcx>) -> bool {
    let TerminatorKind::Call { func, args, destination, .. } = term else { return false; };
    let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else { return false; };
    let Some(owner) = tcx.impl_of_assoc(id) else { return false; };
    tcx.crate_name(id.krate).as_str() == "core"
        && tcx.trait_of_assoc(id).is_none()
        && matches!(tcx.type_of(owner).instantiate_identity().skip_norm_wip().kind(), TyKind::Slice(_))
        && tcx.opt_item_name(id).is_some_and(|name| name.as_str() == "is_empty")
        && args.len() == 1
        && is_shared_slice(args[0].node.ty(body, tcx))
        && destination.ty(body, tcx).ty == tcx.types.bool
}

fn collect_all_callees<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Vec<Json> {
    let mut seen = HashSet::new();
    let mut deps = Vec::new();
    for bb_data in body.basic_blocks.iter() {
        if let TerminatorKind::Call { func, args, destination, .. } = &bb_data.terminator().kind {
            let func_ty = func.ty(body, tcx);
            if let TyKind::FnDef(callee_def_id, _) = func_ty.kind() {
                let callee_path = tcx.def_path_str(*callee_def_id);
                let krate = tcx.crate_name(callee_def_id.krate).to_string();
                if Some(*callee_def_id) == tcx.lang_items().slice_len_fn()
                    || scalar_calls::unsigned_saturating_sub(tcx, body, &bb_data.terminator().kind)
                    || nonzero_get(tcx, body, &bb_data.terminator().kind) {
                    continue;
                }
                if (krate == "alloc"
                    && (callee_path.ends_with("::vec::Vec::<T>::len")
                        || callee_path.ends_with("::vec::Vec::<T, A>::len")
                        || callee_path.ends_with("::vec::Vec::<T>::is_empty")
                        || callee_path.ends_with("::vec::Vec::<T, A>::is_empty")))
                    || (krate == "core"
                        && (callee_path.ends_with("::wrapping_add")
                            || callee_path.ends_with("::wrapping_sub")
                            || callee_path.ends_with("::wrapping_mul")
                            || callee_path.ends_with("::cmp::PartialEq::eq")
                            || callee_path.ends_with("::cmp::PartialEq::ne")
                            || slice_is_empty(tcx, body, &bb_data.terminator().kind)
                            || callee_path.ends_with("::option::Option::<T>::is_some")
                            || callee_path.ends_with("::option::Option::<T>::is_none")
                            || callee_path.ends_with("::option::Option::<T>::unwrap_or")
                            || callee_path.ends_with("::result::Result::<T, E>::is_ok")
                            || callee_path.ends_with("::result::Result::<T, E>::is_err")
                            || callee_path.ends_with("::bool::<impl bool>::then_some")
                            || callee_path.ends_with("::time::Duration::from_secs")
                            || ((callee_path.ends_with("::cmp::min") || callee_path.ends_with("::cmp::max"))
                                && matches!(
                                    body.local_decls[destination.local].ty.kind(),
                                    TyKind::Uint(_) | TyKind::Int(_)
                                ))
                            || (callee_path.ends_with("::convert::From::from")
                                && args.len() == 1
                                && matches!(
                                    args[0].node.ty(body, tcx).kind(),
                                    TyKind::Uint(_) | TyKind::Int(_)
                                )
                                && matches!(
                                    body.local_decls[destination.local].ty.kind(),
                                    TyKind::Uint(_) | TyKind::Int(_)
                                ))))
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
        if matches!(
            block.rules,
            rustc_hir::BlockCheckMode::UnsafeBlock(rustc_hir::UnsafeSource::UserProvided)
        ) {
            self.found_unsafe = true;
            return;
        }
        intravisit::walk_block(self, block);
    }
}

fn body_contains_unsafe(tcx: TyCtxt<'_>, local_def_id: LocalDefId) -> bool {
    // rustc creates the by-move body from the async closure's HIR.
    // Inspect the source coroutine, since the synthetic copy owns no HIR.
    if matches!(
        tcx.def_kind(local_def_id),
        rustc_hir::def::DefKind::SyntheticCoroutineBody
    ) {
        let owner = tcx
            .opt_local_parent(local_def_id)
            .expect("synthetic coroutine owner");
        let mut sources = tcx.hir_body_owners().filter(|&id| {
            tcx.opt_local_parent(id) == Some(owner)
                && matches!(tcx.def_kind(id), rustc_hir::def::DefKind::Closure)
                && tcx.coroutine_kind(id).is_some()
                && tcx.needs_coroutine_by_move_body_def_id(id.to_def_id())
                && tcx.coroutine_by_move_body_def_id(id) == local_def_id.to_def_id()
        });
        return match (sources.next(), sources.next()) {
            (Some(source), None) => body_contains_unsafe(tcx, source),
            _ => true,
        };
    }
    let body = tcx.hir_body_owned_by(local_def_id);
    let mut finder = UnsafeBlockFinder { found_unsafe: false };
    finder.visit_body(body);
    finder.found_unsafe
}

fn variant_is_trivially_uninhabited<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt_def: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    variant_idx: rustc_abi::VariantIdx,
) -> bool {
    adt_def.variant(variant_idx).fields.iter().any(|field| {
        let fty = field.ty(tcx, args).skip_norm_wip();
        // A disabled implementation can be wrapped in one or more
        // aggregates. Use rustc's actual layout for concrete fields only.
        fty.is_never()
            || matches!(fty.kind(), TyKind::Adt(inner, _) if inner.is_enum() && inner.variants().is_empty())
            || (matches!(fty.kind(), TyKind::Adt(..) | TyKind::Tuple(..))
                && !fty.has_non_region_param()
                && !fty.has_aliases()
                && !fty.has_bound_vars()
                && tcx.layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(fty))
                    .is_ok_and(|layout| layout.is_uninhabited()))
    })
}

fn ty_is_trivially_uninhabited_depth<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut ty: Ty<'tcx>,
    depth: u8,
) -> bool {
    if depth == 0 {
        return false;
    }
    loop {
        if ty.is_never() {
            return true;
        }
        match ty.kind() {
            TyKind::Ref(_, inner, _) => ty = *inner,
            TyKind::Adt(def, args) => {
                if def.is_enum() {
                    if def.variants().is_empty() {
                        return true;
                    }
                    return def.variants().iter().all(|v| {
                        v.fields.iter().any(|f| {
                            let fty = f.ty(tcx, args).skip_norm_wip();
                            ty_is_trivially_uninhabited_depth(tcx, fty, depth - 1)
                        })
                    });
                }
                if def.is_struct() {
                    return def.non_enum_variant().fields.iter().any(|f| {
                        let fty = f.ty(tcx, args).skip_norm_wip();
                        ty_is_trivially_uninhabited_depth(tcx, fty, depth - 1)
                    });
                }
                return false;
            }
            TyKind::Tuple(fields) => {
                return fields
                    .iter()
                    .any(|f| ty_is_trivially_uninhabited_depth(tcx, f, depth - 1));
            }
            _ => return false,
        }
    }
}

fn ty_is_trivially_uninhabited<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty_is_trivially_uninhabited_depth(tcx, ty, 6)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum IntervalPlace {
    Local(Local),
    Field(Local, bool, u32),
    Len(Local),
}

impl IntervalPlace {
    fn root_local(self) -> Local {
        match self {
            IntervalPlace::Local(l) | IntervalPlace::Field(l, _, _) | IntervalPlace::Len(l) => l,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Interval {
    lo: i128,
    hi: i128,
}

impl Interval {
    fn constant(v: i128) -> Self {
        Self { lo: v, hi: v }
    }
    fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }
    fn intersect(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        (lo <= hi).then_some(Self { lo, hi })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CmpFact {
    key: IntervalPlace,
    op: BinOp,
    rhs: i128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct EqFact {
    lhs: IntervalPlace,
    rhs: IntervalPlace,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LocalBounds {
    local: Option<Interval>,
    len: Option<Interval>,
    /// Sorted by `(is_deref, field_idx)`.
    fields: Vec<(bool, u32, Interval)>,
}

impl LocalBounds {
    fn is_empty(&self) -> bool {
        self.local.is_none() && self.len.is_none() && self.fields.is_empty()
    }

    fn get(&self, place: IntervalPlace) -> Option<Interval> {
        match place {
            IntervalPlace::Local(_) => self.local,
            IntervalPlace::Len(_) => self.len,
            IntervalPlace::Field(_, deref, idx) => self
                .fields
                .binary_search_by_key(&(deref, idx), |&(d, i, _)| (d, i))
                .ok()
                .map(|pos| self.fields[pos].2),
        }
    }

    fn insert(&mut self, place: IntervalPlace, iv: Interval) {
        match place {
            IntervalPlace::Local(_) => self.local = Some(iv),
            IntervalPlace::Len(_) => self.len = Some(iv),
            IntervalPlace::Field(_, deref, idx) => match self
                .fields
                .binary_search_by_key(&(deref, idx), |&(d, i, _)| (d, i))
            {
                Ok(pos) => self.fields[pos].2 = iv,
                Err(pos) => self.fields.insert(pos, (deref, idx, iv)),
            },
        }
    }

    fn remove(&mut self, place: IntervalPlace) {
        match place {
            IntervalPlace::Local(_) => self.local = None,
            IntervalPlace::Len(_) => self.len = None,
            IntervalPlace::Field(_, deref, idx) => {
                if let Ok(pos) = self
                    .fields
                    .binary_search_by_key(&(deref, idx), |&(d, i, _)| (d, i))
                {
                    self.fields.remove(pos);
                }
            }
        }
    }

    fn join(&self, other: &Self, widen: bool) -> Self {
        let join_opt = |a: Option<Interval>, b: Option<Interval>| match (a, b) {
            (Some(va), Some(vb)) if !widen || va == vb => Some(va.join(vb)),
            _ => None,
        };
        let mut fields = Vec::new();
        for &(d, i, va) in &self.fields {
            if let Ok(pos) = other
                .fields
                .binary_search_by_key(&(d, i), |&(od, oi, _)| (od, oi))
            {
                let vb = other.fields[pos].2;
                if !widen || va == vb {
                    fields.push((d, i, va.join(vb)));
                }
            }
        }
        Self {
            local: join_opt(self.local, other.local),
            len: join_opt(self.len, other.len),
            fields,
        }
    }
}

fn push_unique_local(map: &mut HashMap<Local, Vec<Local>>, key: Local, val: Local) {
    let entry = map.entry(key).or_default();
    if !entry.contains(&val) {
        entry.push(val);
    }
}

fn insert_sorted_pair(
    map: &mut HashMap<Local, Vec<(IntervalPlace, IntervalPlace)>>,
    pair: (IntervalPlace, IntervalPlace),
) {
    let ra = pair.0.root_local();
    let rb = pair.1.root_local();
    let insert_in = |bucket: &mut Vec<(IntervalPlace, IntervalPlace)>| {
        if let Err(pos) = bucket.binary_search(&pair) {
            bucket.insert(pos, pair);
        }
    };
    insert_in(map.entry(ra).or_default());
    if rb != ra {
        insert_in(map.entry(rb).or_default());
    }
}

fn remove_root_pairs(
    map: &mut HashMap<Local, Vec<(IntervalPlace, IntervalPlace)>>,
    root: Local,
) {
    if let Some(removed) = map.remove(&root) {
        for (a, b) in removed {
            let other = if a.root_local() == root {
                b.root_local()
            } else {
                a.root_local()
            };
            if other != root {
                if let Some(bucket) = map.get_mut(&other) {
                    bucket.retain(|(pa, pb)| pa.root_local() != root && pb.root_local() != root);
                    if bucket.is_empty() {
                        map.remove(&other);
                    }
                }
            }
        }
    }
}

fn remove_place_pairs(
    map: &mut HashMap<Local, Vec<(IntervalPlace, IntervalPlace)>>,
    place: IntervalPlace,
) {
    let root = place.root_local();
    let mut removed = Vec::new();
    if let Some(bucket) = map.get_mut(&root) {
        bucket.retain(|&(a, b)| {
            if a == place || b == place {
                removed.push((a, b));
                false
            } else {
                true
            }
        });
        if bucket.is_empty() {
            map.remove(&root);
        }
    }
    for (a, b) in removed {
        let other = if a.root_local() == root {
            b.root_local()
        } else {
            a.root_local()
        };
        if other != root {
            if let Some(bucket) = map.get_mut(&other) {
                bucket.retain(|&(pa, pb)| pa != place && pb != place);
                if bucket.is_empty() {
                    map.remove(&other);
                }
            }
        }
    }
}

const DOM_DUR_NONZERO: u8 = 1 << 0;
const DOM_DUR_SECS_GE1: u8 = 1 << 1;
const DOM_FLT_FINITE: u8 = 1 << 2;
const DOM_FLT_POS: u8 = 1 << 3;
const DOM_FLT_NONNEG: u8 = 1 << 4;

fn domain_flags_to_json(flags: u8) -> Vec<Json> {
    let mut out = Vec::new();
    if flags & DOM_DUR_NONZERO != 0 {
        out.push(Json::Str("duration_nonzero".into()));
    }
    if flags & DOM_DUR_SECS_GE1 != 0 {
        out.push(Json::Str("duration_secs_ge1".into()));
    }
    if flags & DOM_FLT_FINITE != 0 {
        out.push(Json::Str("float_finite".into()));
    }
    if flags & DOM_FLT_POS != 0 {
        out.push(Json::Str("float_pos".into()));
    }
    if flags & DOM_FLT_NONNEG != 0 {
        out.push(Json::Str("float_nonneg".into()));
    }
    out
}

fn eval_float_const<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, op: &Operand<'tcx>) -> Option<f64> {
    let Operand::Constant(c) = op else {
        return None;
    };
    if c.const_.has_non_region_param() || c.const_.has_aliases() {
        return None;
    }
    let ty = c.const_.ty();
    let bits = c.const_.try_eval_bits(tcx, body.typing_env(tcx))?;
    match ty.kind() {
        TyKind::Float(ty::FloatTy::F32) => Some(f32::from_bits(bits as u32) as f64),
        TyKind::Float(ty::FloatTy::F64) => Some(f64::from_bits(bits as u64)),
        _ => None,
    }
}

#[derive(Clone, Debug, Default)]
struct IntervalState<'tcx> {
    bounds: HashMap<Local, LocalBounds>,
    cmps: HashMap<Local, CmpFact>,
    cmps_by_root: HashMap<Local, Vec<Local>>,
    eqs: HashMap<Local, EqFact>,
    eqs_by_root: HashMap<Local, Vec<Local>>,
    /// Indexed by both `a.root_local()` and `b.root_local()`; each bucket is sorted & deduplicated.
    active_eqs: HashMap<Local, Vec<(IntervalPlace, IntervalPlace)>>,
    /// Maps a local holding a `Discriminant<T>` or `Rvalue::Discriminant(place)`
    /// back to the place whose enum discriminant was observed.
    discr_origins: HashMap<Local, IntervalPlace>,
    discr_origins_by_root: HashMap<Local, Vec<Local>>,
    /// Maps a shared reference place (`&x`, `&*x`, or tuple field `(_5.0)`) back to the underlying local `x`,
    /// indexed by `place.root_local()` (each bucket sorted by `IntervalPlace`).
    ref_origins: HashMap<Local, Vec<(IntervalPlace, Local)>>,
    ref_origins_by_target: HashMap<Local, Vec<Local>>,
    /// Pairs of enum root places known to have equal discriminants on this path,
    /// indexed by both endpoints' root locals (sorted & deduplicated per bucket).
    eq_discr_roots: HashMap<Local, Vec<(IntervalPlace, IntervalPlace)>>,
    /// Maps an `Ordering` local returned by `Ord::cmp(&d1, &d2)` to the pair of
    /// enum root places whose discriminants were compared.
    ord_cmp_origins: HashMap<Local, (IntervalPlace, IntervalPlace)>,
    ord_cmp_origins_by_root: HashMap<Local, Vec<Local>>,
    /// Maps a discriminant local to the enum `Ty` it was extracted from, so
    /// exhaustiveness holds even when rustc hoists `Rvalue::Discriminant` to an earlier block.
    discr_enum_tys: HashMap<Local, Ty<'tcx>>,
    /// Relational bounds `(lhs, rhs, offset)` encoding `lhs + offset <= rhs` (#501 B-3),
    /// indexed by `lhs.root_local()` (sorted by `(lhs, rhs)` per bucket).
    rel_le: HashMap<Local, Vec<(IntervalPlace, IntervalPlace, i128)>>,
    rel_le_by_rhs: HashMap<Local, Vec<Local>>,
    rel_le_count: usize,
    /// Records relational comparisons `(lhs, op, rhs)` stored into a boolean local.
    rel_cmps: HashMap<Local, (IntervalPlace, BinOp, IntervalPlace)>,
    rel_cmps_by_root: HashMap<Local, Vec<Local>>,
    /// WS-5: Domain-level facts (`Duration` non-zero / >= 1s, `f32`/`f64` finite / > 0 / >= 0).
    domain_facts: HashMap<IntervalPlace, u8>,
    /// WS-5: Boolean locals recording a domain check `(target_place, flag_bits, when_bool_val)`.
    domain_bools: HashMap<Local, (IntervalPlace, u8, bool)>,
    /// WS-5: Scalar locals holding `Duration::as_nanos/as_secs/as_millis/as_micros(&d)`:
    /// maps result local -> `(duration_place, is_secs_unit)`.
    duration_accessor_origins: HashMap<Local, (IntervalPlace, bool)>,
    /// Snapshot of an immutable scalar borrow. Keep pointee facts separate
    /// from facts about the reference and retain only identical snapshots at joins.
    borrowed_scalars: HashMap<Local, (Option<Interval>, u8)>,
}

impl<'tcx> PartialEq for IntervalState<'tcx> {
    fn eq(&self, other: &Self) -> bool {
        self.bounds == other.bounds
            && self.cmps == other.cmps
            && self.eqs == other.eqs
            && self.active_eqs == other.active_eqs
            && self.discr_origins == other.discr_origins
            && self.ref_origins == other.ref_origins
            && self.eq_discr_roots == other.eq_discr_roots
            && self.ord_cmp_origins == other.ord_cmp_origins
            && self.discr_enum_tys == other.discr_enum_tys
            && self.rel_le == other.rel_le
            && self.rel_cmps == other.rel_cmps
            && self.domain_facts == other.domain_facts
            && self.domain_bools == other.domain_bools
            && self.duration_accessor_origins == other.duration_accessor_origins
            && self.borrowed_scalars == other.borrowed_scalars
    }
}

impl<'tcx> Eq for IntervalState<'tcx> {}

impl<'tcx> IntervalState<'tcx> {
    fn get_bound(&self, place: IntervalPlace) -> Option<Interval> {
        self.bounds.get(&place.root_local())?.get(place)
    }

    fn contains_bound(&self, place: IntervalPlace) -> bool {
        self.get_bound(place).is_some()
    }

    fn insert_bound(&mut self, place: IntervalPlace, iv: Interval) {
        self.bounds
            .entry(place.root_local())
            .or_default()
            .insert(place, iv);
    }

    fn remove_bound(&mut self, place: IntervalPlace) {
        let root = place.root_local();
        if let Some(entry) = self.bounds.get_mut(&root) {
            entry.remove(place);
            if entry.is_empty() {
                self.bounds.remove(&root);
            }
        }
    }

    fn insert_cmp(&mut self, local: Local, fact: CmpFact) {
        self.cmps.insert(local, fact);
        push_unique_local(&mut self.cmps_by_root, fact.key.root_local(), local);
    }

    fn insert_eq(&mut self, local: Local, fact: EqFact) {
        self.eqs.insert(local, fact);
        push_unique_local(&mut self.eqs_by_root, fact.lhs.root_local(), local);
        push_unique_local(&mut self.eqs_by_root, fact.rhs.root_local(), local);
    }

    fn insert_active_eq(&mut self, lhs: IntervalPlace, rhs: IntervalPlace) {
        insert_sorted_pair(&mut self.active_eqs, (lhs, rhs));
    }

    fn insert_discr_origin(&mut self, local: Local, orig: IntervalPlace) {
        self.discr_origins.insert(local, orig);
        push_unique_local(&mut self.discr_origins_by_root, orig.root_local(), local);
    }

    fn get_ref_origin(&self, place: IntervalPlace) -> Option<Local> {
        let bucket = self.ref_origins.get(&place.root_local())?;
        bucket
            .binary_search_by_key(&place, |&(p, _)| p)
            .ok()
            .map(|pos| bucket[pos].1)
    }

    fn insert_ref_origin(&mut self, place: IntervalPlace, target: Local) {
        let root = place.root_local();
        let bucket = self.ref_origins.entry(root).or_default();
        match bucket.binary_search_by_key(&place, |&(p, _)| p) {
            Ok(pos) => bucket[pos].1 = target,
            Err(pos) => bucket.insert(pos, (place, target)),
        }
        push_unique_local(&mut self.ref_origins_by_target, target, root);
    }

    fn insert_eq_discr_root(&mut self, a: IntervalPlace, b: IntervalPlace) {
        insert_sorted_pair(&mut self.eq_discr_roots, (a, b));
    }

    fn insert_ord_cmp_origin(&mut self, local: Local, pair: (IntervalPlace, IntervalPlace)) {
        self.ord_cmp_origins.insert(local, pair);
        push_unique_local(&mut self.ord_cmp_origins_by_root, pair.0.root_local(), local);
        push_unique_local(&mut self.ord_cmp_origins_by_root, pair.1.root_local(), local);
    }

    fn insert_rel_cmp(&mut self, local: Local, fact: (IntervalPlace, BinOp, IntervalPlace)) {
        self.rel_cmps.insert(local, fact);
        push_unique_local(&mut self.rel_cmps_by_root, fact.0.root_local(), local);
        push_unique_local(&mut self.rel_cmps_by_root, fact.2.root_local(), local);
    }

    fn active_eq_partners(&self, place: IntervalPlace) -> Vec<IntervalPlace> {
        let mut out = Vec::new();
        if let Some(bucket) = self.active_eqs.get(&place.root_local()) {
            for &(a, b) in bucket {
                if a == place && !out.contains(&b) {
                    out.push(b);
                } else if b == place && !out.contains(&a) {
                    out.push(a);
                }
            }
        }
        out
    }

    fn get_domain_flags(&self, place: IntervalPlace) -> u8 {
        self.domain_facts.get(&place).copied().unwrap_or(0)
    }

    fn add_domain_flags(&mut self, place: IntervalPlace, flags: u8) {
        if flags != 0 {
            *self.domain_facts.entry(place).or_insert(0) |= flags;
        }
    }

    fn havoc_place(&mut self, k: IntervalPlace) {
        self.remove_bound(k);
        self.domain_facts.remove(&k);
        self.domain_bools.retain(|_, (p, _, _)| *p != k);
        self.duration_accessor_origins.retain(|_, (p, _)| *p != k);
        let root = k.root_local();
        if let Some(locals) = self.cmps_by_root.get(&root) {
            let to_remove: Vec<Local> = locals
                .iter()
                .copied()
                .filter(|l| self.cmps.get(l).is_some_and(|f| f.key == k))
                .collect();
            for l in to_remove {
                self.cmps.remove(&l);
            }
        }
        if let Some(locals) = self.eqs_by_root.get(&root) {
            let to_remove: Vec<Local> = locals
                .iter()
                .copied()
                .filter(|l| self.eqs.get(l).is_some_and(|f| f.lhs == k || f.rhs == k))
                .collect();
            for l in to_remove {
                self.eqs.remove(&l);
            }
        }
        remove_place_pairs(&mut self.active_eqs, k);
        self.rel_cmps
            .retain(|_, (lhs, _, rhs)| *lhs != k && *rhs != k);
        self.rel_le.retain(|_, bucket| {
            let before = bucket.len();
            bucket.retain(|&(lhs, rhs, _)| lhs != k && rhs != k);
            self.rel_le_count -= before - bucket.len();
            !bucket.is_empty()
        });
    }
}

fn add_rel_le(state: &mut IntervalState<'_>, lhs: IntervalPlace, rhs: IntervalPlace, offset: i128) {
    if lhs == rhs {
        return;
    }
    let lroot = lhs.root_local();
    let bucket = state.rel_le.entry(lroot).or_default();
    match bucket.binary_search_by_key(&(lhs, rhs), |&(a, b, _)| (a, b)) {
        Ok(pos) => {
            if offset > bucket[pos].2 {
                bucket[pos].2 = offset;
            }
        }
        Err(pos) => {
            if state.rel_le_count < 64 {
                bucket.insert(pos, (lhs, rhs, offset));
                state.rel_le_count += 1;
                push_unique_local(&mut state.rel_le_by_rhs, rhs.root_local(), lroot);
            } else if bucket.is_empty() {
                state.rel_le.remove(&lroot);
            }
        }
    }
}

fn apply_rel_cmp(state: &mut IntervalState<'_>, lhs: IntervalPlace, op: BinOp, rhs: IntervalPlace) {
    match op {
        BinOp::Lt => add_rel_le(state, lhs, rhs, 1),
        BinOp::Le => add_rel_le(state, lhs, rhs, 0),
        BinOp::Gt => add_rel_le(state, rhs, lhs, 1),
        BinOp::Ge => add_rel_le(state, rhs, lhs, 0),
        BinOp::Eq => {
            add_rel_le(state, lhs, rhs, 0);
            add_rel_le(state, rhs, lhs, 0);
            state.insert_active_eq(lhs, rhs);
        }
        _ => {}
    }
}

/// Checks if `lhs + min_offset <= rhs` is implied by `state.rel_le` (including 1-hop
/// transitivity and `active_eqs` equivalence!).
fn rel_proves_le(
    state: &IntervalState<'_>,
    lhs: IntervalPlace,
    rhs: IntervalPlace,
    min_offset: i128,
) -> bool {
    let equiv = |p: IntervalPlace| -> Vec<IntervalPlace> {
        let mut out = vec![p];
        // The comparison and the call may each have their own temporary
        // copied from the same local. Follow the live copies in both directions.
        let mut next = 0;
        while next < out.len() && out.len() < 64 {
            for partner in state.active_eq_partners(out[next]) {
                if !out.contains(&partner) {
                    out.push(partner);
                }
            }
            next += 1;
        }
        out
    };
    let lhs_set = equiv(lhs);
    let rhs_set = equiv(rhs);
    if min_offset <= 0 && lhs_set.iter().any(|l| rhs_set.contains(l)) {
        return true;
    }
    for &l in &lhs_set {
        let Some(l_bucket) = state.rel_le.get(&l.root_local()) else {
            continue;
        };
        for &(a, b, off) in l_bucket {
            if a != l {
                continue;
            }
            if rhs_set.contains(&b) && off >= min_offset {
                return true;
            }
            // 1-hop transitivity: l + o1 <= mid && mid + o2 <= r => l + (o1+o2) <= r
            if let Some(mid_bucket) = state.rel_le.get(&b.root_local()) {
                for &(mid2, r, o2) in mid_bucket {
                    if mid2 == b && rhs_set.contains(&r) {
                        if let Some(sum) = off.checked_add(o2) {
                            if sum >= min_offset {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

fn int_type_bounds<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Interval> {
    if ty == tcx.types.bool {
        return Some(Interval { lo: 0, hi: 1 });
    }
    match ty.kind() {
        TyKind::Uint(u) => {
            let bits = u
                .bit_width()
                .unwrap_or(tcx.data_layout.pointer_size().bits());
            if bits >= 127 {
                None
            } else {
                Some(Interval {
                    lo: 0,
                    hi: (1i128 << bits) - 1,
                })
            }
        }
        TyKind::Int(i) => {
            let bits = i
                .bit_width()
                .unwrap_or(tcx.data_layout.pointer_size().bits());
            if bits >= 128 {
                Some(Interval {
                    lo: i128::MIN,
                    hi: i128::MAX,
                })
            } else {
                let half = 1i128 << (bits - 1);
                Some(Interval {
                    lo: -half,
                    hi: half - 1,
                })
            }
        }
        _ => None,
    }
}

enum DurationOperation {
    SaturatingMul,
    Min,
}

fn duration_operation<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: rustc_span::def_id::DefId,
    ty: Ty<'tcx>,
) -> Option<DurationOperation> {
    let TyKind::Adt(adt, _) = ty.kind() else {
        return None;
    };
    if tcx.crate_name(did.krate).as_str() != "core"
        || tcx.crate_name(adt.did().krate).as_str() != "core"
        || !matches!(
            tcx.def_path_str(adt.did()).as_str(),
            "std::time::Duration" | "core::time::Duration"
        )
    {
        return None;
    }
    match tcx.def_path_str(did).as_str() {
        "std::time::Duration::saturating_mul" | "core::time::Duration::saturating_mul" => {
            Some(DurationOperation::SaturatingMul)
        }
        "std::cmp::min" | "core::cmp::min" => Some(DurationOperation::Min),
        _ => None,
    }
}

fn place_key(p: Place<'_>) -> Option<IntervalPlace> {
    match p.projection.as_slice() {
        [] => Some(IntervalPlace::Local(p.local)),
        [mir::ProjectionElem::Field(f, _)] => {
            Some(IntervalPlace::Field(p.local, false, f.index() as u32))
        }
        [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)] => {
            Some(IntervalPlace::Field(p.local, true, f.index() as u32))
        }
        _ => None,
    }
}

fn eval_operand_interval<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    state: &IntervalState<'tcx>,
    op: &Operand<'tcx>,
) -> Option<Interval> {
    match op {
        Operand::Copy(p) | Operand::Move(p) => {
            if let Some(k) = place_key(*p) {
                if let Some(iv) = state.get_bound(k) {
                    return Some(iv);
                }
            }
            int_type_bounds(tcx, p.ty(body, tcx).ty)
        }
        Operand::Constant(c) => {
            let ty = c.const_.ty();
            if ty != tcx.types.bool && !matches!(ty.kind(), TyKind::Int(_) | TyKind::Uint(_)) {
                return None;
            }
            if c.const_.has_non_region_param() || c.const_.has_aliases() {
                return None;
            }
            let bits = c.const_.try_eval_bits(tcx, body.typing_env(tcx))?;
            if ty == tcx.types.bool {
                return Some(Interval::constant(if bits != 0 { 1 } else { 0 }));
            }
            match ty.kind() {
                TyKind::Int(k) => Some(Interval::constant(signed_value(tcx, *k, bits))),
                TyKind::Uint(_) => (bits <= i128::MAX as u128).then_some(Interval::constant(bits as i128)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn invert_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Lt => Some(BinOp::Ge),
        BinOp::Le => Some(BinOp::Gt),
        BinOp::Gt => Some(BinOp::Le),
        BinOp::Ge => Some(BinOp::Lt),
        BinOp::Eq => Some(BinOp::Ne),
        BinOp::Ne => Some(BinOp::Eq),
        _ => None,
    }
}

fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        _ => None,
    }
}

fn refine_place_with_cmp(state: &mut IntervalState<'_>, key: IntervalPlace, op: BinOp, rhs: i128) {
    let apply_one = |state: &mut IntervalState, target: IntervalPlace| {
        let cur = state.get_bound(target).unwrap_or(Interval {
            lo: if matches!(target, IntervalPlace::Len(_)) {
                0
            } else {
                i128::MIN
            },
            hi: i128::MAX,
        });
        let constraint = match op {
            BinOp::Lt => rhs.checked_sub(1).map(|h| Interval { lo: i128::MIN, hi: h }),
            BinOp::Le => Some(Interval { lo: i128::MIN, hi: rhs }),
            BinOp::Gt => rhs.checked_add(1).map(|l| Interval { lo: l, hi: i128::MAX }),
            BinOp::Ge => Some(Interval { lo: rhs, hi: i128::MAX }),
            BinOp::Eq => Some(Interval::constant(rhs)),
            BinOp::Ne => {
                if cur.lo == rhs && cur.lo < cur.hi {
                    Some(Interval { lo: cur.lo + 1, hi: cur.hi })
                } else if cur.hi == rhs && cur.lo < cur.hi {
                    Some(Interval { lo: cur.lo, hi: cur.hi - 1 })
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(c) = constraint {
            if let Some(next) = cur.intersect(c) {
                state.insert_bound(target, next);
            }
        }
    };
    apply_one(state, key);
    let partners = state.active_eq_partners(key);
    for p in partners {
        apply_one(state, p);
    }
}

fn havoc_root(state: &mut IntervalState<'_>, root: Local) {
    state.bounds.remove(&root);
    state.domain_facts.retain(|p, _| p.root_local() != root);
    state.domain_bools.remove(&root);
    state
        .domain_bools
        .retain(|_, (p, _, _)| p.root_local() != root);
    state.borrowed_scalars.remove(&root);
    state.duration_accessor_origins.remove(&root);
    state
        .duration_accessor_origins
        .retain(|_, (p, _)| p.root_local() != root);

    state.cmps.remove(&root);
    if let Some(deps) = state.cmps_by_root.remove(&root) {
        for l in deps {
            if state.cmps.get(&l).is_some_and(|f| f.key.root_local() == root) {
                state.cmps.remove(&l);
            }
        }
    }

    state.eqs.remove(&root);
    if let Some(deps) = state.eqs_by_root.remove(&root) {
        for l in deps {
            if state
                .eqs
                .get(&l)
                .is_some_and(|f| f.lhs.root_local() == root || f.rhs.root_local() == root)
            {
                state.eqs.remove(&l);
            }
        }
    }

    remove_root_pairs(&mut state.active_eqs, root);

    state.discr_origins.remove(&root);
    if let Some(deps) = state.discr_origins_by_root.remove(&root) {
        for l in deps {
            if state
                .discr_origins
                .get(&l)
                .is_some_and(|orig| orig.root_local() == root)
            {
                state.discr_origins.remove(&l);
            }
        }
    }

    state.ref_origins.remove(&root);
    if let Some(place_roots) = state.ref_origins_by_target.remove(&root) {
        for pr in place_roots {
            if let Some(bucket) = state.ref_origins.get_mut(&pr) {
                bucket.retain(|&(_, orig)| orig != root);
                if bucket.is_empty() {
                    state.ref_origins.remove(&pr);
                }
            }
        }
    }

    remove_root_pairs(&mut state.eq_discr_roots, root);

    state.ord_cmp_origins.remove(&root);
    if let Some(deps) = state.ord_cmp_origins_by_root.remove(&root) {
        for l in deps {
            if state
                .ord_cmp_origins
                .get(&l)
                .is_some_and(|(a, b)| a.root_local() == root || b.root_local() == root)
            {
                state.ord_cmp_origins.remove(&l);
            }
        }
    }

    state.discr_enum_tys.remove(&root);

    if let Some(removed) = state.rel_le.remove(&root) {
        state.rel_le_count = state.rel_le_count.saturating_sub(removed.len());
    }
    if let Some(lhs_roots) = state.rel_le_by_rhs.remove(&root) {
        for lr in lhs_roots {
            if let Some(bucket) = state.rel_le.get_mut(&lr) {
                let before = bucket.len();
                bucket.retain(|&(_, b, _)| b.root_local() != root);
                state.rel_le_count = state.rel_le_count.saturating_sub(before - bucket.len());
                if bucket.is_empty() {
                    state.rel_le.remove(&lr);
                }
            }
        }
    }

    state.rel_cmps.remove(&root);
    if let Some(deps) = state.rel_cmps_by_root.remove(&root) {
        for l in deps {
            if state
                .rel_cmps
                .get(&l)
                .is_some_and(|(a, _, b)| a.root_local() == root || b.root_local() == root)
            {
                state.rel_cmps.remove(&l);
            }
        }
    }
}

fn is_scalar_clone_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    match ty.kind() {
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => true,
        TyKind::Adt(adt, _) => {
            tcx.crate_name(adt.did().krate).as_str() == "core"
                && matches!(
                    tcx.def_path_str(adt.did()).as_str(),
                    "std::time::Duration" | "core::time::Duration"
                )
        }
        _ => false,
    }
}

/// A direct mutable borrow of one struct field cannot reach disjoint
/// scalar siblings. Drop all relations and aliases for the aggregate first,
/// then restore only the independent scalar bounds. Unions, raw pointers,
/// nested projections and whole-value borrows have no such frame rule here.
fn borrow_mutably<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    state: &mut IntervalState<'tcx>,
    target: Place<'tcx>,
) {
    let root = target.local;
    let Some(IntervalPlace::Field(_, deref, borrowed)) = place_key(target) else {
        return havoc_root(state, root);
    };
    let mut ty = body.local_decls[root].ty;
    if deref {
        let TyKind::Ref(_, referent, mutability) = ty.kind() else {
            return havoc_root(state, root);
        };
        if !mutability.is_mut() {
            return havoc_root(state, root);
        }
        ty = *referent;
    }
    let TyKind::Adt(def, args) = ty.kind() else {
        return havoc_root(state, root);
    };
    if !def.is_struct() {
        return havoc_root(state, root);
    }
    let mut saved = Vec::new();
    for (idx, field) in def.non_enum_variant().fields.iter_enumerated() {
        let key = IntervalPlace::Field(root, deref, idx.as_u32());
        let bound = state.get_bound(key);
        let flags = state.get_domain_flags(key);
        if idx.as_u32() != borrowed
            && (bound.is_some() || flags != 0)
            && is_scalar_clone_type(tcx, field.ty(tcx, args).skip_norm_wip())
        {
            saved.push((key, bound, flags));
        }
    }
    havoc_root(state, root);
    for (key, bound, flags) in saved {
        if let Some(iv) = bound {
            state.insert_bound(key, iv);
        }
        state.add_domain_flags(key, flags);
    }
}

fn transfer_statement<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    state: &mut IntervalState<'tcx>,
    stmt: &mir::Statement<'tcx>,
) {
    let StatementKind::Assign(assign) = &stmt.kind else {
        return;
    };
    let (dest, rval) = assign.as_ref();
    let dest_key = place_key(*dest);
    // Any write to a place invalidates previous facts about that root local or field.
    match dest_key {
        Some(IntervalPlace::Local(l)) => havoc_root(state, l),
        Some(k) => state.havoc_place(k),
        None => havoc_root(state, dest.local),
    }

    // Creating a mutable reference or raw mutable pointer may mutate the target later.
    match rval {
        Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, target) => {
            // Reborrowing the unsized slice permits element mutations, but
            // cannot replace the reference or change its length metadata.
            if matches!(dest_key, Some(IntervalPlace::Local(_)))
                && matches!(target.projection.as_slice(), [mir::ProjectionElem::Deref])
                && matches!(body.local_decls[target.local].ty.kind(),
                    TyKind::Ref(_, slice, mutbl) if mutbl.is_mut() && matches!(slice.kind(), TyKind::Slice(_)))
            {
                let key = IntervalPlace::Local(target.local);
                let root = state.get_ref_origin(key).unwrap_or(target.local);
                state.insert_ref_origin(IntervalPlace::Local(dest.local), root);
                return;
            }
            borrow_mutably(tcx, body, state, *target);
            return;
        }
        Rvalue::RawPtr(mir::RawPtrKind::Mut, target) => {
            havoc_root(state, target.local);
            return;
        }
        Rvalue::Ref(_, _, target) => {
            if let Some(IntervalPlace::Local(dl)) = dest_key {
                if is_scalar_clone_type(tcx, target.ty(body, tcx).ty) {
                    let snapshot = match target.projection.as_slice() {
                        [mir::ProjectionElem::Deref] => {
                            state.borrowed_scalars.get(&target.local).copied()
                        }
                        _ => place_key(*target)
                            .map(|src| (state.get_bound(src), state.get_domain_flags(src))),
                    };
                    if let Some(value) = snapshot.filter(|v| *v != (None, 0)) {
                        state.borrowed_scalars.insert(dl, value);
                    }
                }
            }
            if let Some(dk) = dest_key {
                let root = match target.projection.as_slice() {
                    [] | [mir::ProjectionElem::Deref] => state
                        .get_ref_origin(IntervalPlace::Local(target.local))
                        .unwrap_or(target.local),
                    [mir::ProjectionElem::Field(f, _)]
                    | [mir::ProjectionElem::Field(f, _), mir::ProjectionElem::Deref] => state
                        .get_ref_origin(IntervalPlace::Field(target.local, false, f.index() as u32))
                        .unwrap_or(target.local),
                    _ => return,
                };
                state.insert_ref_origin(dk, root);
            }
            return;
        }
        Rvalue::Aggregate(kind, fields) if matches!(**kind, mir::AggregateKind::Tuple) => {
            if let Some(IntervalPlace::Local(dl)) = dest_key {
                for (fidx, op) in fields.iter_enumerated() {
                    if let Operand::Copy(sp) | Operand::Move(sp) = op {
                        if let Some(sk) = place_key(*sp) {
                            let root = state.get_ref_origin(sk).unwrap_or(sp.local);
                            state.insert_ref_origin(
                                IntervalPlace::Field(dl, false, fidx.index() as u32),
                                root,
                            );
                        }
                    }
                }
            }
            return;
        }
        Rvalue::Aggregate(kind, fields) => {
            if let mir::AggregateKind::Adt(adt_did, _, _, _, _) = **kind {
                if let Some(IntervalPlace::Local(dl)) = dest_key {
                    let adt_def = tcx.adt_def(adt_did);
                    if adt_def.is_struct() {
                        for (fidx, op) in fields.iter_enumerated() {
                            let fk = IntervalPlace::Field(dl, false, fidx.index() as u32);
                            if let Some(iv) = eval_operand_interval(tcx, body, state, op) {
                                state.insert_bound(fk, iv);
                            }
                            if let Some(fv) = eval_float_const(tcx, body, op) {
                                let mut flags = 0u8;
                                if fv.is_finite() {
                                    flags |= DOM_FLT_FINITE;
                                }
                                if fv > 0.0 {
                                    flags |= DOM_FLT_POS | DOM_FLT_NONNEG;
                                } else if fv >= 0.0 {
                                    flags |= DOM_FLT_NONNEG;
                                }
                                state.add_domain_flags(fk, flags);
                            } else if let Operand::Copy(sp) | Operand::Move(sp) = op {
                                if let Some(sk) = place_key(*sp) {
                                    let f = state.get_domain_flags(sk);
                                    state.add_domain_flags(fk, f);
                                }
                            }
                        }
                    }
                }
            }
            return;
        }
        Rvalue::Discriminant(target) => {
            if let Some(IntervalPlace::Local(dl)) = dest_key {
                let enum_ty = target.ty(body, tcx).ty;
                if matches!(enum_ty.kind(), TyKind::Adt(def, _) if def.is_enum()) {
                    state.discr_enum_tys.insert(dl, enum_ty);
                }
                let root = match target.projection.as_slice() {
                    [] | [mir::ProjectionElem::Deref] => IntervalPlace::Local(
                        state
                            .get_ref_origin(IntervalPlace::Local(target.local))
                            .unwrap_or(target.local),
                    ),
                    [mir::ProjectionElem::Field(f, _)] => {
                        let fk = IntervalPlace::Field(target.local, false, f.index() as u32);
                        state
                            .get_ref_origin(fk)
                            .map(IntervalPlace::Local)
                            .unwrap_or(fk)
                    }
                    [mir::ProjectionElem::Field(f, _), mir::ProjectionElem::Deref] => {
                        let Some(r) = state
                            .get_ref_origin(IntervalPlace::Field(target.local, false, f.index() as u32))
                        else {
                            return;
                        };
                        IntervalPlace::Local(r)
                    }
                    _ => return,
                };
                state.insert_discr_origin(dl, root);
                // Link against any existing discriminant local whose root equals `root` via `eq_discr_roots`.
                let mut matching_roots = vec![root];
                if let Some(eq_bucket) = state.eq_discr_roots.get(&root.root_local()) {
                    for &(a, b) in eq_bucket {
                        if a == root && !matching_roots.contains(&b) {
                            matching_roots.push(b);
                        } else if b == root && !matching_roots.contains(&a) {
                            matching_roots.push(a);
                        }
                    }
                }
                let mut links = Vec::new();
                for cand_root in matching_roots {
                    if let Some(other_locals) = state.discr_origins_by_root.get(&cand_root.root_local()) {
                        for &other_l in other_locals {
                            if other_l != dl && state.discr_origins.get(&other_l) == Some(&cand_root) {
                                links.push((IntervalPlace::Local(dl), IntervalPlace::Local(other_l)));
                            }
                        }
                    }
                }
                for (a, b) in links {
                    if let Some(iv) = state.get_bound(b) {
                        let next = state
                            .get_bound(a)
                            .and_then(|cur| cur.intersect(iv))
                            .unwrap_or(iv);
                        state.insert_bound(a, next);
                    }
                    state.insert_active_eq(a, b);
                }
            }
            return;
        }
        _ => {}
    }

    let Some(dk) = dest_key else {
        return;
    };

    match rval {
        Rvalue::UnaryOp(UnOp::PtrMetadata, op) => {
            if let Operand::Copy(target) | Operand::Move(target) = op {
                let root = state
                    .get_ref_origin(IntervalPlace::Local(target.local))
                    .unwrap_or(target.local);
                let len_place = IntervalPlace::Len(root);
                state.insert_active_eq(dk, len_place);
                if let Some(iv) = state.get_bound(len_place) {
                    state.insert_bound(dk, iv);
                } else if let Some(tb) = int_type_bounds(tcx, tcx.types.usize) {
                    state.insert_bound(dk, tb);
                }
            }
        }
        Rvalue::CopyForDeref(sp) => {
            if let Some(sk) = place_key(*sp) {
                if let Some(orig) = state.get_ref_origin(sk) {
                    state.insert_ref_origin(dk, orig);
                }
            }
        }
        Rvalue::Use(op, _) => {
            if let Some(iv) = eval_operand_interval(tcx, body, state, op) {
                state.insert_bound(dk, iv);
            }
            if let Some(fv) = eval_float_const(tcx, body, op) {
                let mut flags = 0u8;
                if fv.is_finite() {
                    flags |= DOM_FLT_FINITE;
                }
                if fv > 0.0 {
                    flags |= DOM_FLT_POS | DOM_FLT_NONNEG;
                } else if fv >= 0.0 {
                    flags |= DOM_FLT_NONNEG;
                }
                state.add_domain_flags(dk, flags);
            } else if let Operand::Copy(sp) | Operand::Move(sp) = op {
                if let Some(sk) = place_key(*sp) {
                    let f = state.get_domain_flags(sk);
                    state.add_domain_flags(dk, f);
                }
            }
            if let (IntervalPlace::Local(dl), Operand::Copy(sp) | Operand::Move(sp)) = (dk, op) {
                if let Some(sk) = place_key(*sp) {
                    let orig = state.get_ref_origin(sk).unwrap_or(sp.local);
                    state.insert_ref_origin(dk, orig);
                    if let IntervalPlace::Local(sl) = sk {
                        if let Some(&cf) = state.cmps.get(&sl) {
                            state.insert_cmp(dl, cf);
                        }
                        if let Some(&ef) = state.eqs.get(&sl) {
                            state.insert_eq(dl, ef);
                        }
                        if let Some(&rc) = state.rel_cmps.get(&sl) {
                            state.insert_rel_cmp(dl, rc);
                        }
                        if let Some(&orig) = state.discr_origins.get(&sl) {
                            state.insert_discr_origin(dl, orig);
                        }
                        if let Some(&pair) = state.ord_cmp_origins.get(&sl) {
                            state.insert_ord_cmp_origin(dl, pair);
                        }
                        if let Some(&ety) = state.discr_enum_tys.get(&sl) {
                            state.discr_enum_tys.insert(dl, ety);
                        }
                        if let Some(&db) = state.domain_bools.get(&sl) {
                            state.domain_bools.insert(dl, db);
                        }
                        if let Some(&da) = state.duration_accessor_origins.get(&sl) {
                            state.duration_accessor_origins.insert(dl, da);
                        }
                    }
                    state.insert_active_eq(dk, sk);
                }
            }
        }
        Rvalue::Cast(mir::CastKind::IntToInt, op, target_ty) => {
            if let (Some(iv), Some(tb)) = (
                eval_operand_interval(tcx, body, state, op),
                int_type_bounds(tcx, *target_ty),
            ) {
                if iv.lo >= tb.lo && iv.hi <= tb.hi {
                    state.insert_bound(dk, iv);
                } else {
                    state.insert_bound(dk, tb);
                }
            }
        }
        Rvalue::UnaryOp(UnOp::Not, op) => {
            if let Some(iv) = eval_operand_interval(tcx, body, state, op) {
                if op.ty(body, tcx) == tcx.types.bool {
                    if iv == Interval::constant(0) {
                        state.insert_bound(dk, Interval::constant(1));
                    } else if iv == Interval::constant(1) {
                        state.insert_bound(dk, Interval::constant(0));
                    }
                }
            }
            if let (IntervalPlace::Local(dl), Operand::Copy(sp) | Operand::Move(sp)) = (dk, op) {
                if sp.projection.is_empty() {
                    if let Some(&cf) = state.cmps.get(&sp.local) {
                        if let Some(inv) = invert_cmp(cf.op) {
                            state.insert_cmp(dl, CmpFact { op: inv, ..cf });
                        }
                    }
                    if let Some(&(la, rop, lb)) = state.rel_cmps.get(&sp.local) {
                        if let Some(inv) = invert_cmp(rop) {
                            state.insert_rel_cmp(dl, (la, inv, lb));
                        }
                    }
                    if let Some(&(dp, flags, expected)) = state.domain_bools.get(&sp.local) {
                        state.domain_bools.insert(dl, (dp, flags, !expected));
                    }
                }
            }
        }
        Rvalue::BinaryOp(op, args) => {
            let lhs_iv = eval_operand_interval(tcx, body, state, &args.0);
            let rhs_iv = eval_operand_interval(tcx, body, state, &args.1);
            let lhs_ty = args.0.ty(body, tcx);
            let tb = int_type_bounds(tcx, lhs_ty);

            match op {
                BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow => {
                    if let (IntervalPlace::Local(dl), Some(a), Some(b), Some(t)) =
                        (dk, lhs_iv, rhs_iv, tb)
                    {
                        let checked = match op {
                            BinOp::AddWithOverflow => a
                                .lo
                                .checked_add(b.lo)
                                .zip(a.hi.checked_add(b.hi))
                                .filter(|&(lo, hi)| lo >= t.lo && hi <= t.hi)
                                .map(|(lo, hi)| Interval { lo, hi }),
                            BinOp::SubWithOverflow => a
                                .lo
                                .checked_sub(b.hi)
                                .zip(a.hi.checked_sub(b.lo))
                                .filter(|&(lo, hi)| lo >= t.lo && hi <= t.hi)
                                .map(|(lo, hi)| Interval { lo, hi }),
                            BinOp::MulWithOverflow => {
                                if a.lo >= 0 && b.lo >= 0 {
                                    a.lo.checked_mul(b.lo)
                                        .zip(a.hi.checked_mul(b.hi))
                                        .filter(|&(lo, hi)| lo >= t.lo && hi <= t.hi)
                                        .map(|(lo, hi)| Interval { lo, hi })
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        if let Some(res_iv) = checked {
                            state.insert_bound(IntervalPlace::Field(dl, false, 0), res_iv);
                            state.insert_bound(
                                IntervalPlace::Field(dl, false, 1),
                                Interval::constant(0),
                            );
                        } else {
                            // B-3 relational overflow discharge: for unsigned `a - b`, if `b <= a`
                            // in `rel_le`, subtraction cannot underflow!
                            let rel_no_underflow = matches!(op, BinOp::SubWithOverflow)
                                && t.lo == 0
                                && matches!((&args.0, &args.1), (Operand::Copy(pa) | Operand::Move(pa), Operand::Copy(pb) | Operand::Move(pb))
                                    if place_key(*pa).zip(place_key(*pb)).is_some_and(|(ka, kb)| rel_proves_le(state, kb, ka, 0)));
                            state.insert_bound(IntervalPlace::Field(dl, false, 0), t);
                            state.insert_bound(
                                IntervalPlace::Field(dl, false, 1),
                                if rel_no_underflow {
                                    Interval::constant(0)
                                } else {
                                    Interval { lo: 0, hi: 1 }
                                },
                            );
                        }
                    }
                }
                BinOp::Div if matches!(lhs_ty.kind(), TyKind::Uint(_)) => {
                    if let (Some(a), Some(b)) = (lhs_iv, rhs_iv) {
                        // Unsigned division increases with the numerator and
                        // decreases with the positive denominator.
                        if a.lo >= 0 && b.lo > 0 {
                            state.insert_bound(
                                dk,
                                Interval {
                                    lo: a.lo / b.hi,
                                    hi: a.hi / b.lo,
                                },
                            );
                        }
                    }
                }
                BinOp::BitAnd | BinOp::Rem if matches!(lhs_ty.kind(), TyKind::Uint(_)) => {
                    if let (Some(a), Some(b)) = (lhs_iv, rhs_iv) {
                        // Clearing bits cannot increase either unsigned operand.
                        // Keep a possibly zero divisor's panic obligation separate.
                        let hi = match op {
                            BinOp::BitAnd => Some(a.hi.min(b.hi)),
                            BinOp::Rem if b.lo > 0 => Some(a.hi.min(b.hi - 1)),
                            _ => None,
                        };
                        if let Some(hi) = hi {
                            state.insert_bound(dk, Interval { lo: 0, hi });
                        }
                    }
                }
                BinOp::Add | BinOp::AddUnchecked => {
                    if let (Some(a), Some(b), Some(t)) = (lhs_iv, rhs_iv, tb) {
                        if let (Some(lo), Some(hi)) = (a.lo.checked_add(b.lo), a.hi.checked_add(b.hi)) {
                            if lo >= t.lo && hi <= t.hi {
                                state.insert_bound(dk, Interval { lo, hi });
                            }
                        }
                    }
                }
                BinOp::Sub | BinOp::SubUnchecked => {
                    if let (Some(a), Some(b), Some(t)) = (lhs_iv, rhs_iv, tb) {
                        if let (Some(lo), Some(hi)) = (a.lo.checked_sub(b.hi), a.hi.checked_sub(b.lo)) {
                            if lo >= t.lo && hi <= t.hi {
                                state.insert_bound(dk, Interval { lo, hi });
                            }
                        }
                    }
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne => {
                    if let (Some(a), Some(b)) = (lhs_iv, rhs_iv) {
                        let res = match op {
                            BinOp::Lt if a.hi < b.lo => Some(1),
                            BinOp::Lt if a.lo >= b.hi => Some(0),
                            BinOp::Le if a.hi <= b.lo => Some(1),
                            BinOp::Le if a.lo > b.hi => Some(0),
                            BinOp::Gt if a.lo > b.hi => Some(1),
                            BinOp::Gt if a.hi <= b.lo => Some(0),
                            BinOp::Ge if a.lo >= b.hi => Some(1),
                            BinOp::Ge if a.hi < b.lo => Some(0),
                            BinOp::Eq if a.lo == a.hi && a == b => Some(1),
                            BinOp::Eq if a.hi < b.lo || b.hi < a.lo => Some(0),
                            BinOp::Ne if a.hi < b.lo || b.hi < a.lo => Some(1),
                            BinOp::Ne if a.lo == a.hi && a == b => Some(0),
                            _ => None,
                        };
                        if let Some(v) = res {
                            state.insert_bound(dk, Interval::constant(v));
                        }
                    }
                    if let IntervalPlace::Local(dl) = dk {
                        let lp = match &args.0 {
                            Operand::Copy(p) | Operand::Move(p) => place_key(*p),
                            _ => None,
                        };
                        let rp = match &args.1 {
                            Operand::Copy(p) | Operand::Move(p) => place_key(*p),
                            _ => None,
                        };
                        if let (Some(lk), Some(b)) = (lp, rhs_iv) {
                            if b.lo == b.hi {
                                state.insert_cmp(dl, CmpFact { key: lk, op: *op, rhs: b.lo });
                                // WS-5: Track Duration accessor comparisons (`d.as_nanos() > 0`, `d.as_secs() >= 1`).
                                if let IntervalPlace::Local(ll) = lk {
                                    if let Some(&(dur_place, is_secs)) =
                                        state.duration_accessor_origins.get(&ll)
                                    {
                                        let pos_flags = if is_secs {
                                            DOM_DUR_NONZERO | DOM_DUR_SECS_GE1
                                        } else {
                                            DOM_DUR_NONZERO
                                        };
                                        match (op, b.lo) {
                                            (BinOp::Gt, v) if v >= 0 => {
                                                state.domain_bools.insert(dl, (dur_place, pos_flags, true));
                                            }
                                            (BinOp::Ge, v) if v >= 1 => {
                                                state.domain_bools.insert(dl, (dur_place, pos_flags, true));
                                            }
                                            (BinOp::Ne, 0) => {
                                                state.domain_bools.insert(dl, (dur_place, pos_flags, true));
                                            }
                                            (BinOp::Eq, 0) | (BinOp::Le, 0) => {
                                                state.domain_bools.insert(dl, (dur_place, pos_flags, false));
                                            }
                                            _ => {}
                                        }
                                    }
                                }
                            }
                        } else if let (Some(a), Some(rk)) = (lhs_iv, rp) {
                            if a.lo == a.hi {
                                if let Some(flipped) = flip_cmp(*op) {
                                    state.insert_cmp(
                                        dl,
                                        CmpFact {
                                            key: rk,
                                            op: flipped,
                                            rhs: a.lo,
                                        },
                                    );
                                }
                            }
                        }
                        // WS-5: Track float constant comparisons (`x > 0.0`, `x >= 0.0`, `x <= 0.0`, `x < 0.0`).
                        if matches!(lhs_ty.kind(), TyKind::Float(_)) {
                            let rhs_f = eval_float_const(tcx, body, &args.1);
                            let lhs_f = eval_float_const(tcx, body, &args.0);
                            if let (Some(lk), Some(fv)) = (lp, rhs_f) {
                                match (op, fv) {
                                    // A false <= comparison also admits NaN unless
                                    // this exact operand is already known finite.
                                    (BinOp::Le, v)
                                        if v >= 0.0
                                            && state.get_domain_flags(lk) & DOM_FLT_FINITE != 0 =>
                                    {
                                        state
                                            .domain_bools
                                            .insert(dl, (lk, DOM_FLT_POS | DOM_FLT_NONNEG, false));
                                    }
                                    (BinOp::Gt, v) if v >= 0.0 => {
                                        state.domain_bools.insert(
                                            dl,
                                            (lk, DOM_FLT_POS | DOM_FLT_NONNEG, true),
                                        );
                                    }
                                    (BinOp::Ge, v) if v > 0.0 => {
                                        state.domain_bools.insert(
                                            dl,
                                            (lk, DOM_FLT_POS | DOM_FLT_NONNEG, true),
                                        );
                                    }
                                    (BinOp::Ge, v) if v == 0.0 => {
                                        state.domain_bools.insert(dl, (lk, DOM_FLT_NONNEG, true));
                                    }
                                    _ => {}
                                }
                            } else if let (Some(fv), Some(rk)) = (lhs_f, rp) {
                                match (op, fv) {
                                    (BinOp::Lt, v) if v >= 0.0 => {
                                        state.domain_bools.insert(
                                            dl,
                                            (rk, DOM_FLT_POS | DOM_FLT_NONNEG, true),
                                        );
                                    }
                                    (BinOp::Le, v) if v > 0.0 => {
                                        state.domain_bools.insert(
                                            dl,
                                            (rk, DOM_FLT_POS | DOM_FLT_NONNEG, true),
                                        );
                                    }
                                    (BinOp::Le, v) if v == 0.0 => {
                                        state.domain_bools.insert(dl, (rk, DOM_FLT_NONNEG, true));
                                    }
                                    _ => {}
                                }
                            }
                        }
                        if matches!(op, BinOp::Eq) {
                            if let (Some(lk), Some(rk)) = (lp, rp) {
                                state.insert_eq(dl, EqFact { lhs: lk, rhs: rk });
                            }
                        }
                        if let (Some(lk), Some(rk)) = (lp, rp) {
                            if matches!(lhs_ty.kind(), TyKind::Float(_)) {
                                // Branch inversion assumes a total order.
                                return;
                            }
                            state.insert_rel_cmp(dl, (lk, *op, rk));
                            // Also discharge boolean comparison immediately if `rel_le` implies it!
                            let implied = match op {
                                BinOp::Lt if rel_proves_le(state, lk, rk, 1) => Some(1),
                                BinOp::Le if rel_proves_le(state, lk, rk, 0) => Some(1),
                                BinOp::Gt if rel_proves_le(state, rk, lk, 1) => Some(1),
                                BinOp::Ge if rel_proves_le(state, rk, lk, 0) => Some(1),
                                _ => None,
                            };
                            if let Some(v) = implied {
                                state.insert_bound(dk, Interval::constant(v));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

fn join_interval_states<'tcx>(
    a: &IntervalState<'tcx>,
    b: &IntervalState<'tcx>,
    widen: bool,
) -> IntervalState<'tcx> {
    let mut joined = IntervalState::default();
    for (&local, ba) in &a.bounds {
        if let Some(bb) = b.bounds.get(&local) {
            let jb = ba.join(bb, widen);
            if !jb.is_empty() {
                joined.bounds.insert(local, jb);
            }
        }
    }
    for (&l, &fa) in &a.cmps {
        if b.cmps.get(&l) == Some(&fa) {
            joined.insert_cmp(l, fa);
        }
    }
    for (&l, &ea) in &a.eqs {
        if b.eqs.get(&l) == Some(&ea) {
            joined.insert_eq(l, ea);
        }
    }
    for (&root, pairs_a) in &a.active_eqs {
        if let Some(pairs_b) = b.active_eqs.get(&root) {
            for &pair in pairs_a {
                if pair.0.root_local() == root && pairs_b.binary_search(&pair).is_ok() {
                    joined.insert_active_eq(pair.0, pair.1);
                }
            }
        }
    }
    for (&l, &o) in &a.discr_origins {
        if b.discr_origins.get(&l) == Some(&o) {
            joined.insert_discr_origin(l, o);
        }
    }
    for (&root, bucket_a) in &a.ref_origins {
        if let Some(bucket_b) = b.ref_origins.get(&root) {
            for &(place, orig) in bucket_a {
                if bucket_b
                    .binary_search_by_key(&place, |&(p, _)| p)
                    .ok()
                    .is_some_and(|pos| bucket_b[pos].1 == orig)
                {
                    joined.insert_ref_origin(place, orig);
                }
            }
        }
    }
    for (&root, pairs_a) in &a.eq_discr_roots {
        if let Some(pairs_b) = b.eq_discr_roots.get(&root) {
            for &pair in pairs_a {
                if pair.0.root_local() == root && pairs_b.binary_search(&pair).is_ok() {
                    joined.insert_eq_discr_root(pair.0, pair.1);
                }
            }
        }
    }
    for (&l, &pair) in &a.ord_cmp_origins {
        if b.ord_cmp_origins.get(&l) == Some(&pair) {
            joined.insert_ord_cmp_origin(l, pair);
        }
    }
    for (&l, &ety) in &a.discr_enum_tys {
        if b.discr_enum_tys.get(&l) == Some(&ety) {
            joined.discr_enum_tys.insert(l, ety);
        }
    }
    for (&lroot, bucket_a) in &a.rel_le {
        if let Some(bucket_b) = b.rel_le.get(&lroot) {
            for &(la, ra, oa) in bucket_a {
                if let Ok(pos) = bucket_b.binary_search_by_key(&(la, ra), |&(lb, rb, _)| (lb, rb)) {
                    let ob = bucket_b[pos].2;
                    add_rel_le(&mut joined, la, ra, oa.min(ob));
                }
            }
        }
    }
    for (&l, &rc) in &a.rel_cmps {
        if b.rel_cmps.get(&l) == Some(&rc) {
            joined.insert_rel_cmp(l, rc);
        }
    }
    for (&p, &fa) in &a.domain_facts {
        if let Some(&fb) = b.domain_facts.get(&p) {
            let inter = fa & fb;
            if inter != 0 {
                joined.domain_facts.insert(p, inter);
            }
        }
    }
    for (&l, &dba) in &a.domain_bools {
        if b.domain_bools.get(&l) == Some(&dba) {
            joined.domain_bools.insert(l, dba);
        }
    }
    for (&local, snapshot) in &a.borrowed_scalars {
        if b.borrowed_scalars.get(&local) == Some(snapshot) {
            joined.borrowed_scalars.insert(local, *snapshot);
        }
    }
    for (&l, &daa) in &a.duration_accessor_origins {
        if b.duration_accessor_origins.get(&l) == Some(&daa) {
            joined.duration_accessor_origins.insert(l, daa);
        }
    }
    joined
}

fn propagate_equal_interval(state: &mut IntervalState<'_>, key: IntervalPlace, iv: Interval) {
    state.insert_bound(key, iv);
    let partners = state.active_eq_partners(key);
    for partner in partners {
        let next = state
            .get_bound(partner)
            .and_then(|cur| cur.intersect(iv))
            .unwrap_or(iv);
        state.insert_bound(partner, next);
    }
}

fn resolve_hint_place<'tcx>(
    _tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    name: &str,
) -> Option<IntervalPlace> {
    let find_param_local = |ident: &str| -> Option<Local> {
        for dbg in &body.var_debug_info {
            if dbg.name.as_str() == ident {
                if let mir::VarDebugInfoContents::Place(p) = dbg.value {
                    if p.projection.is_empty() && body.args_iter().any(|a| a == p.local) {
                        return Some(p.local);
                    }
                }
            }
        }
        if ident == "self" {
            return body.args_iter().next();
        }
        None
    };

    if let Some((base, suffix)) = name.split_once('.') {
        let local = find_param_local(base)?;
        if suffix == "len()" || suffix == "len" {
            return Some(IntervalPlace::Len(local));
        }
        let mut ty = body.local_decls[local].ty;
        let is_ref = matches!(ty.kind(), TyKind::Ref(..));
        if let TyKind::Ref(_, inner, _) = ty.kind() {
            ty = *inner;
        }
        if let TyKind::Adt(adt_def, _) = ty.kind() {
            if adt_def.is_struct() {
                for (fidx, field) in adt_def.non_enum_variant().fields.iter().enumerate() {
                    if field.name.as_str() == suffix {
                        return Some(IntervalPlace::Field(local, is_ref, fidx as u32));
                    }
                }
            }
        }
        None
    } else {
        find_param_local(name).map(IntervalPlace::Local)
    }
}

// Reanalyze a direct, argument-free local factory without assuming its
// postconditions. Import only scalar field facts common to every return.
// Nested summaries are disabled so recursion cannot justify itself.
fn transfer_factory_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: rustc_span::def_id::DefId,
    dest: Local,
    ty: Ty<'tcx>,
    state: &mut IntervalState<'tcx>,
) {
    use rustc_hir::def::DefKind;
    let TyKind::Adt(adt, args) = ty.kind() else {
        return;
    };
    let Some(local) = callee.as_local() else {
        return;
    };
    if !adt.is_struct()
        || !adt.did().is_local()
        || !matches!(tcx.def_kind(callee), DefKind::Fn | DefKind::AssocFn)
        || tcx.generics_of(callee).count() != 0
        || tcx.trait_of_assoc(callee).is_some()
        || safety_analysis::extract_adt_invariant_exprs(tcx, *adt).is_empty()
        || !tcx.is_mir_available(callee)
    {
        return;
    }
    let mir = tcx.mir_drops_elaborated_and_const_checked(local);
    if mir.is_stolen() {
        return;
    }
    let body = mir.borrow();
    if body.arg_count != 0 || body.return_ty() != ty {
        return;
    }
    let mut violations = Vec::new();
    let exits = analyze_mir_intervals(tcx, local, &body, &[], &mut violations, false);
    if !violations.is_empty() {
        return;
    }
    let mut common = None;
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if !matches!(data.terminator().kind, TerminatorKind::Return) {
            continue;
        }
        let Some(exit) = exits.get(&bb) else { return };
        common = Some(match common {
            None => exit.clone(),
            Some(prev) => join_interval_states(&prev, exit, false),
        });
    }
    let Some(facts) = common else { return };
    for (idx, field) in adt.non_enum_variant().fields.iter_enumerated() {
        if !is_scalar_clone_type(tcx, field.ty(tcx, args).skip_norm_wip()) {
            continue;
        }
        let source = IntervalPlace::Field(mir::RETURN_PLACE, false, idx.as_u32());
        let target = IntervalPlace::Field(dest, false, idx.as_u32());
        if let Some(bound) = facts.get_bound(source) {
            state.insert_bound(target, bound);
        }
        state.add_domain_flags(target, facts.get_domain_flags(source));
    }
}

fn analyze_mir_intervals<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
    contract_docs: &[String],
    invariant_violations: &mut Vec<String>,
    summarize_factories: bool,
) -> HashMap<BasicBlock, IntervalState<'tcx>> {
    use std::collections::VecDeque;

    let mut entry_states: HashMap<BasicBlock, IntervalState<'tcx>> = HashMap::new();
    let mut visits: HashMap<BasicBlock, usize> = HashMap::new();
    let mut worklist: VecDeque<BasicBlock> = VecDeque::new();

    if body.basic_blocks.is_empty() || body.basic_blocks[mir::START_BLOCK].is_cleanup {
        return entry_states;
    }

    let mut init = IntervalState::default();
    for (local, decl) in body.local_decls.iter_enumerated() {
        if let Some(tb) = int_type_bounds(tcx, decl.ty) {
            init.insert_bound(IntervalPlace::Local(local), tb);
        }
    }
    // B-3 (#501): Seed entry intervals & relational bounds from `requires(...)` and
    // `#[contract_invariant(...)]` so precondition-guarded assertions & struct invariants
    // discharge panic checks soundly.
    for hint in safety_analysis::extract_entry_bound_hints(tcx, local_def_id, contract_docs) {
        match hint {
            safety_analysis::ParsedBoundHint::ConstCmp { name, op, val } => {
                // WS-5: Duration accessor hints (`d.as_nanos() > 0`, `self.timeout.as_secs() >= 1`).
                let dur_base = name
                    .strip_suffix(".as_nanos()")
                    .map(|b| (b, false))
                    .or_else(|| name.strip_suffix(".as_micros()").map(|b| (b, false)))
                    .or_else(|| name.strip_suffix(".as_millis()").map(|b| (b, false)))
                    .or_else(|| name.strip_suffix(".as_secs()").map(|b| (b, true)));
                if let Some((base, is_secs)) = dur_base {
                    if let Some(pk) = resolve_hint_place(tcx, body, base) {
                        let is_pos = (matches!(op, BinOp::Gt) && val >= 0)
                            || (matches!(op, BinOp::Ge) && val >= 1)
                            || (matches!(op, BinOp::Ne) && val == 0);
                        if is_pos {
                            let flags = if is_secs {
                                DOM_DUR_NONZERO | DOM_DUR_SECS_GE1
                            } else {
                                DOM_DUR_NONZERO
                            };
                            init.add_domain_flags(pk, flags);
                        }
                    }
                } else if let Some(pk) = resolve_hint_place(tcx, body, &name) {
                    if !init.contains_bound(pk) {
                        if let Some(tb) = int_type_bounds(tcx, tcx.types.usize) {
                            init.insert_bound(pk, tb);
                        }
                    }
                    refine_place_with_cmp(&mut init, pk, op, val);
                }
            }
            safety_analysis::ParsedBoundHint::PlaceCmp { lhs, op, rhs } => {
                if let (Some(lk), Some(rk)) = (
                    resolve_hint_place(tcx, body, &lhs),
                    resolve_hint_place(tcx, body, &rhs),
                ) {
                    apply_rel_cmp(&mut init, lk, op, rk);
                }
            }
            safety_analysis::ParsedBoundHint::DomainPred { name, pred } => {
                if let Some(pk) = resolve_hint_place(tcx, body, &name) {
                    if pred == "is_finite" {
                        init.add_domain_flags(pk, DOM_FLT_FINITE);
                    }
                }
            }
            safety_analysis::ParsedBoundHint::FloatCmp { name, op, val } => {
                if let Some(pk) = resolve_hint_place(tcx, body, &name) {
                    match (op, val) {
                        (BinOp::Gt, v) if v >= 0.0 => {
                            init.add_domain_flags(pk, DOM_FLT_POS | DOM_FLT_NONNEG);
                        }
                        (BinOp::Ge, v) if v > 0.0 => {
                            init.add_domain_flags(pk, DOM_FLT_POS | DOM_FLT_NONNEG);
                        }
                        (BinOp::Ge, v) if v == 0.0 => {
                            init.add_domain_flags(pk, DOM_FLT_NONNEG);
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    entry_states.insert(mir::START_BLOCK, init);
    worklist.push_back(mir::START_BLOCK);

    let mut pred_count: HashMap<BasicBlock, usize> = HashMap::new();
    for data in body.basic_blocks.iter() {
        if data.is_cleanup {
            continue;
        }
        for succ in data.terminator().successors() {
            if !body.basic_blocks[succ].is_cleanup {
                *pred_count.entry(succ).or_insert(0) += 1;
            }
        }
    }

    let push_edge = |mut target: BasicBlock,
                         edge_state: IntervalState<'tcx>,
                         entry_states: &mut HashMap<BasicBlock, IntervalState<'tcx>>,
                         visits: &mut HashMap<BasicBlock, usize>,
                         worklist: &mut VecDeque<BasicBlock>| {
        // Sound jump-threading: if `target` has no assignments and branches via
        // `SwitchInt` on a place whose interval is already a known constant in
        // `edge_state`, route directly to the single feasible successor so
        // infeasible paths cannot pollute merge blocks.
        for _ in 0..4 {
            if body.basic_blocks[target].is_cleanup {
                return;
            }
            let data = &body.basic_blocks[target];
            let pure_meta = data.statements.iter().all(|s| {
                matches!(
                    s.kind,
                    StatementKind::Nop
                        | StatementKind::StorageLive(_)
                        | StatementKind::StorageDead(_)
                        | StatementKind::PlaceMention(_)
                        | StatementKind::FakeRead(_)
                )
            });
            if !pure_meta {
                break;
            }
            if let TerminatorKind::SwitchInt { discr, targets } = &data.terminator().kind {
                if let Some(iv) = eval_operand_interval(tcx, body, &edge_state, discr) {
                    if iv.lo == iv.hi && iv.lo >= 0 {
                        let next = targets.target_for_value(iv.lo as u128);
                        if next == target {
                            break;
                        }
                        target = next;
                        continue;
                    }
                }
            }
            break;
        }
        if body.basic_blocks[target].is_cleanup {
            return;
        }
        let v = visits.entry(target).or_insert(0);
        match entry_states.get(&target) {
            None => {
                entry_states.insert(target, edge_state);
                *v += 1;
                worklist.push_back(target);
            }
            Some(existing) => {
                let widen = *v > pred_count.get(&target).copied().unwrap_or(1) + 2;
                let joined = join_interval_states(existing, &edge_state, widen);
                if joined != *existing {
                    entry_states.insert(target, joined);
                    *v += 1;
                    worklist.push_back(target);
                }
            }
        }
    };

    while let Some(bb) = worklist.pop_front() {
        let mut state = entry_states[&bb].clone();
        let data = &body.basic_blocks[bb];
        for stmt in &data.statements {
            transfer_statement(tcx, body, &mut state, stmt);
        }
        match &data.terminator().kind {
            TerminatorKind::Goto { target } => {
                push_edge(*target, state, &mut entry_states, &mut visits, &mut worklist);
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                let discr_key = match discr {
                    Operand::Copy(p) | Operand::Move(p) => place_key(*p),
                    _ => None,
                };
                let discr_is_bool = discr.ty(body, tcx) == tcx.types.bool;
                let discr_local = match discr_key {
                    Some(IntervalPlace::Local(l)) => Some(l),
                    _ => None,
                };
                let mut seen_zero = false;
                let mut seen_one = false;
                for (val, target) in targets.iter() {
                    if val == 0 {
                        seen_zero = true;
                    } else if val == 1 {
                        seen_one = true;
                    }
                    let mut edge = state.clone();
                    if val <= i128::MAX as u128 {
                        if let Some(dk) = discr_key {
                            propagate_equal_interval(&mut edge, dk, Interval::constant(val as i128));
                        }
                        // `Ordering::Equal` has discriminant 0: if switching on discriminant of
                        // `Ord::cmp(&d1, &d2)`, arm `0` establishes `d1 == d2`!
                        if val == 0 {
                            if let Some(dl) = discr_local {
                                if let Some(&IntervalPlace::Local(ord_local)) =
                                    state.discr_origins.get(&dl)
                                {
                                    if let Some(&(ra, rb)) = state.ord_cmp_origins.get(&ord_local) {
                                        edge.insert_eq_discr_root(ra, rb);
                                    }
                                }
                            }
                        }
                        if discr_is_bool {
                            if let Some(dl) = discr_local {
                                if let Some(&cf) = state.cmps.get(&dl) {
                                    let eff_op = if val != 0 { Some(cf.op) } else { invert_cmp(cf.op) };
                                    if let Some(op) = eff_op {
                                        refine_place_with_cmp(&mut edge, cf.key, op, cf.rhs);
                                    }
                                }
                                if let Some(&(la, rop, lb)) = state.rel_cmps.get(&dl) {
                                    let eff_op = if val != 0 { Some(rop) } else { invert_cmp(rop) };
                                    if let Some(op) = eff_op {
                                        apply_rel_cmp(&mut edge, la, op, lb);
                                    }
                                }
                                if let Some(&(dp, flags, when_true)) = state.domain_bools.get(&dl) {
                                    if (val != 0) == when_true {
                                        edge.add_domain_flags(dp, flags);
                                        for partner in state.active_eq_partners(dp) {
                                            edge.add_domain_flags(partner, flags);
                                        }
                                    }
                                }
                                if val != 0 {
                                    if let Some(&ef) = state.eqs.get(&dl) {
                                        edge.insert_active_eq(ef.lhs, ef.rhs);
                                        if let (IntervalPlace::Local(la), IntervalPlace::Local(lb)) = (ef.lhs, ef.rhs) {
                                            if let (Some(&ra), Some(&rb)) = (state.discr_origins.get(&la), state.discr_origins.get(&lb)) {
                                                edge.insert_eq_discr_root(ra, rb);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    push_edge(target, edge, &mut entry_states, &mut visits, &mut worklist);
                }
                let mut otherwise_edge = state.clone();
                if let (Some(dk), Some(dl)) = (discr_key, discr_local) {
                    if let Some(&ety) = state.discr_enum_tys.get(&dl) {
                        if let TyKind::Adt(adt_def, args) = ety.kind() {
                            if adt_def.is_enum() {
                                let covered: HashSet<u128> =
                                    targets.iter().map(|(v, _)| v).collect();
                                let remaining: Vec<u128> = adt_def
                                    .discriminants(tcx)
                                    .filter(|(vidx, d)| {
                                        !covered.contains(&d.val)
                                            && !variant_is_trivially_uninhabited(
                                                tcx, *adt_def, args, *vidx,
                                            )
                                    })
                                    .map(|(_, d)| d.val)
                                    .collect();
                                if remaining.len() == 1 && remaining[0] <= i128::MAX as u128 {
                                    propagate_equal_interval(
                                        &mut otherwise_edge,
                                        dk,
                                        Interval::constant(remaining[0] as i128),
                                    );
                                }
                            }
                        }
                    }
                }
                if discr_is_bool && (seen_zero ^ seen_one) {
                    let val = if seen_zero { 1i128 } else { 0i128 };
                    if let Some(dk) = discr_key {
                        propagate_equal_interval(&mut otherwise_edge, dk, Interval::constant(val));
                    }
                    if let Some(dl) = discr_local {
                        if let Some(&cf) = state.cmps.get(&dl) {
                            let eff_op = if val != 0 { Some(cf.op) } else { invert_cmp(cf.op) };
                            if let Some(op) = eff_op {
                                refine_place_with_cmp(&mut otherwise_edge, cf.key, op, cf.rhs);
                            }
                        }
                        if let Some(&(la, rop, lb)) = state.rel_cmps.get(&dl) {
                            let eff_op = if val != 0 { Some(rop) } else { invert_cmp(rop) };
                            if let Some(op) = eff_op {
                                apply_rel_cmp(&mut otherwise_edge, la, op, lb);
                            }
                        }
                        if let Some(&(dp, flags, when_true)) = state.domain_bools.get(&dl) {
                            if (val != 0) == when_true {
                                otherwise_edge.add_domain_flags(dp, flags);
                                for partner in state.active_eq_partners(dp) {
                                    otherwise_edge.add_domain_flags(partner, flags);
                                }
                            }
                        }
                        if val != 0 {
                            if let Some(&ef) = state.eqs.get(&dl) {
                                otherwise_edge.insert_active_eq(ef.lhs, ef.rhs);
                                if let (IntervalPlace::Local(la), IntervalPlace::Local(lb)) = (ef.lhs, ef.rhs) {
                                    if let (Some(&ra), Some(&rb)) = (state.discr_origins.get(&la), state.discr_origins.get(&lb)) {
                                        otherwise_edge.insert_eq_discr_root(ra, rb);
                                    }
                                }
                            }
                        }
                    }
                }
                push_edge(
                    targets.otherwise(),
                    otherwise_edge,
                    &mut entry_states,
                    &mut visits,
                    &mut worklist,
                );
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                // Any mutable-reference argument may mutate its referent; havoc conservatively.
                for a in args {
                    if let Operand::Copy(p) | Operand::Move(p) = &a.node {
                        if matches!(p.ty(body, tcx).ty.kind(), TyKind::Ref(_, _, m) if m.is_mut()) {
                            havoc_root(&mut state, p.local);
                        }
                    }
                }
                havoc_root(&mut state, destination.local);
                let mut cloned_bound = None;
                let dest_ty = destination.ty(body, tcx).ty;
                if let TyKind::FnDef(callee_id, _) = func.ty(body, tcx).kind() {
                    let krate = tcx.crate_name(callee_id.krate);
                    let path = tcx.def_path_str(*callee_id);
                    if summarize_factories && args.is_empty() && destination.projection.is_empty() {
                        transfer_factory_return(
                            tcx,
                            *callee_id,
                            destination.local,
                            dest_ty,
                            &mut state,
                        );
                    }
                    if args.len() == 1
                        && destination.projection.is_empty()
                        && krate.as_str() == "core"
                        && tcx.trait_of_assoc(*callee_id).is_some()
                        && tcx.trait_of_assoc(*callee_id) == tcx.lang_items().clone_trait()
                        && tcx
                            .opt_item_name(*callee_id)
                            .is_some_and(|name| name.as_str() == "clone")
                        && is_scalar_clone_type(tcx, dest_ty)
                    {
                        if let Operand::Copy(p) | Operand::Move(p) = &args[0].node {
                            if p.projection.is_empty() {
                                if let Some(&(bound, flags)) = state.borrowed_scalars.get(&p.local)
                                {
                                    let key = IntervalPlace::Local(destination.local);
                                    cloned_bound = bound;
                                    state.add_domain_flags(key, flags);
                                }
                            }
                        }
                    } else if matches!(krate.as_str(), "core" | "alloc")
                        && (path.ends_with("::mem::discriminant")
                            || path.ends_with("::discriminant_value"))
                        && args.len() == 1
                    {
                        if let Operand::Copy(p) | Operand::Move(p) = &args[0].node {
                            if p.projection.is_empty() {
                                let root = state
                                    .get_ref_origin(IntervalPlace::Local(p.local))
                                    .unwrap_or(p.local);
                                state.insert_discr_origin(
                                    destination.local,
                                    IntervalPlace::Local(root),
                                );
                            }
                        }
                    } else if matches!(krate.as_str(), "core" | "alloc")
                        && path.ends_with("PartialEq::eq")
                        && args.len() == 2
                    {
                        if let (
                            Operand::Copy(pa) | Operand::Move(pa),
                            Operand::Copy(pb) | Operand::Move(pb),
                        ) = (&args[0].node, &args[1].node)
                        {
                            if pa.projection.is_empty() && pb.projection.is_empty() {
                                let la = state
                                    .get_ref_origin(IntervalPlace::Local(pa.local))
                                    .unwrap_or(pa.local);
                                let lb = state
                                    .get_ref_origin(IntervalPlace::Local(pb.local))
                                    .unwrap_or(pb.local);
                                if state.discr_origins.contains_key(&la)
                                    && state.discr_origins.contains_key(&lb)
                                {
                                    state.insert_eq(
                                        destination.local,
                                        EqFact {
                                            lhs: IntervalPlace::Local(la),
                                            rhs: IntervalPlace::Local(lb),
                                        },
                                    );
                                }
                            }
                        }
                    } else if matches!(krate.as_str(), "core" | "alloc")
                        && path.ends_with("Ord::cmp")
                        && args.len() == 2
                    {
                        if let (
                            Operand::Copy(pa) | Operand::Move(pa),
                            Operand::Copy(pb) | Operand::Move(pb),
                        ) = (&args[0].node, &args[1].node)
                        {
                            if pa.projection.is_empty() && pb.projection.is_empty() {
                                let la = state
                                    .get_ref_origin(IntervalPlace::Local(pa.local))
                                    .unwrap_or(pa.local);
                                let lb = state
                                    .get_ref_origin(IntervalPlace::Local(pb.local))
                                    .unwrap_or(pb.local);
                                if let (Some(&ra), Some(&rb)) =
                                    (state.discr_origins.get(&la), state.discr_origins.get(&lb))
                                {
                                    state.insert_ord_cmp_origin(destination.local, (ra, rb));
                                }
                            }
                        }
                    } else if krate.as_str() == "core"
                        && tcx
                            .opt_item_name(*callee_id)
                            .is_some_and(|n| n.as_str() == "is_empty")
                        && tcx.trait_of_assoc(*callee_id).is_none()
                        && args.len() == 1
                        && dest_ty == tcx.types.bool
                        && destination.projection.is_empty()
                        && matches!(
                            args[0].node.ty(body, tcx).peel_refs().kind(),
                            TyKind::Slice(_)
                        )
                    {
                        if let Some(local) = args[0].node.place().and_then(|p| p.as_local()) {
                            let root = state
                                .get_ref_origin(IntervalPlace::Local(local))
                                .unwrap_or(local);
                            if matches!(
                                body.local_decls[root].ty.peel_refs().kind(),
                                TyKind::Slice(_)
                            ) {
                                state.insert_cmp(
                                    destination.local,
                                    CmpFact {
                                        key: IntervalPlace::Len(root),
                                        op: BinOp::Eq,
                                        rhs: 0,
                                    },
                                );
                            }
                        }
                    } else if matches!(krate.as_str(), "core" | "alloc" | "bytes")
                        && path.ends_with("::len")
                        && args.len() == 1
                        && dest_ty == tcx.types.usize
                    {
                        if let Operand::Copy(p) | Operand::Move(p) = &args[0].node {
                            let root = state
                                .get_ref_origin(IntervalPlace::Local(p.local))
                                .unwrap_or(p.local);
                            let lp = IntervalPlace::Len(root);
                            state.insert_active_eq(IntervalPlace::Local(destination.local), lp);
                            if let Some(iv) = state.get_bound(lp) {
                                state.insert_bound(IntervalPlace::Local(destination.local), iv);
                            }
                        }
                    } else if let Some(operation) = duration_operation(tcx, *callee_id, dest_ty) {
                        if args.len() == 2 && destination.projection.is_empty() {
                            let duration_flags = |op: &Operand<'tcx>| match op {
                                Operand::Copy(p) | Operand::Move(p) => {
                                    place_key(*p)
                                        .map(|key| state.get_domain_flags(key))
                                        .unwrap_or_default()
                                        & (DOM_DUR_NONZERO | DOM_DUR_SECS_GE1)
                                }
                                _ => 0,
                            };
                            let lhs = duration_flags(&args[0].node);
                            let flags = match operation {
                                DurationOperation::Min => lhs & duration_flags(&args[1].node),
                                DurationOperation::SaturatingMul => {
                                    if eval_operand_interval(tcx, body, &state, &args[1].node)
                                        .is_some_and(|iv| iv.lo >= 1)
                                    {
                                        lhs
                                    } else {
                                        0
                                    }
                                }
                            };
                            state.add_domain_flags(IntervalPlace::Local(destination.local), flags);
                        }
                    } else if matches!(krate.as_str(), "core" | "std") && path.contains("Duration::") {
                        // WS-5: Track Duration constructor and predicate domain facts.
                        if (path.ends_with("::from_secs")
                            || path.ends_with("::from_millis")
                            || path.ends_with("::from_micros")
                            || path.ends_with("::from_nanos"))
                            && args.len() == 1
                        {
                            if let Some(iv) = eval_operand_interval(tcx, body, &state, &args[0].node)
                            {
                                let mut flags = 0u8;
                                if iv.lo >= 1 {
                                    flags |= DOM_DUR_NONZERO;
                                }
                                if (path.ends_with("::from_secs") && iv.lo >= 1)
                                    || (path.ends_with("::from_millis") && iv.lo >= 1_000)
                                    || (path.ends_with("::from_micros") && iv.lo >= 1_000_000)
                                    || (path.ends_with("::from_nanos") && iv.lo >= 1_000_000_000)
                                {
                                    flags |= DOM_DUR_SECS_GE1;
                                }
                                state.add_domain_flags(
                                    IntervalPlace::Local(destination.local),
                                    flags,
                                );
                            }
                        } else if path.ends_with("::new") && args.len() == 2 {
                            let s_iv = eval_operand_interval(tcx, body, &state, &args[0].node);
                            let n_iv = eval_operand_interval(tcx, body, &state, &args[1].node);
                            let mut flags = 0u8;
                            if s_iv.is_some_and(|iv| iv.lo >= 1) {
                                flags |= DOM_DUR_NONZERO | DOM_DUR_SECS_GE1;
                            } else if n_iv.is_some_and(|iv| iv.lo >= 1) {
                                flags |= DOM_DUR_NONZERO;
                            }
                            state.add_domain_flags(IntervalPlace::Local(destination.local), flags);
                        } else if path.ends_with("::is_zero") && args.len() == 1 {
                            if let Operand::Copy(p) | Operand::Move(p) = &args[0].node {
                                let target_place = state
                                    .get_ref_origin(IntervalPlace::Local(p.local))
                                    .map(IntervalPlace::Local)
                                    .or_else(|| place_key(*p))
                                    .unwrap_or(IntervalPlace::Local(p.local));
                                state.domain_bools.insert(
                                    destination.local,
                                    (target_place, DOM_DUR_NONZERO, false),
                                );
                            }
                        } else if (path.ends_with("::as_nanos")
                            || path.ends_with("::as_micros")
                            || path.ends_with("::as_millis")
                            || path.ends_with("::as_secs"))
                            && args.len() == 1
                        {
                            if let Operand::Copy(p) | Operand::Move(p) = &args[0].node {
                                let target_place = state
                                    .get_ref_origin(IntervalPlace::Local(p.local))
                                    .map(IntervalPlace::Local)
                                    .or_else(|| place_key(*p))
                                    .unwrap_or(IntervalPlace::Local(p.local));
                                state.duration_accessor_origins.insert(
                                    destination.local,
                                    (target_place, path.ends_with("::as_secs")),
                                );
                            }
                        }
                    } else if matches!(krate.as_str(), "core" | "std")
                        && path.ends_with("::is_finite")
                        && args.len() == 1
                        && matches!(args[0].node.ty(body, tcx).kind(), TyKind::Float(_))
                        && destination.projection.is_empty()
                    {
                        if let Operand::Copy(p) | Operand::Move(p) = &args[0].node {
                            if let Some(target_place) = place_key(*p) {
                                state.domain_bools.insert(
                                    destination.local,
                                    (target_place, DOM_FLT_FINITE, true),
                                );
                            }
                        }
                    }
                }
                if let Some(tb) = int_type_bounds(tcx, dest_ty) {
                    let mut refined = cloned_bound.and_then(|iv| tb.intersect(iv)).unwrap_or(tb);
                    if let TyKind::FnDef(callee_id, _) = func.ty(body, tcx).kind() {
                        let krate = tcx.crate_name(callee_id.krate);
                        let path = tcx.def_path_str(*callee_id);
                        if matches!(krate.as_str(), "core" | "alloc" | "std") {
                            if nonzero_get(tcx, body, &data.terminator().kind)
                                && refined.lo == 0
                            {
                                refined.lo = 1;
                            } else if (path.ends_with("::leading_zeros")
                                || path.ends_with("::leading_ones")
                                || path.ends_with("::trailing_zeros")
                                || path.ends_with("::trailing_ones")
                                || path.ends_with("::count_ones")
                                || path.ends_with("::count_zeros")
                                || path.ends_with("::intrinsics::ctlz")
                                || path.ends_with("::intrinsics::ctlz_nonzero")
                                || path.ends_with("::intrinsics::cttz")
                                || path.ends_with("::intrinsics::cttz_nonzero")
                                || path.ends_with("::intrinsics::ctpop"))
                                && args.len() == 1
                            {
                                let arg_ty = args[0].node.ty(body, tcx);
                                let width = match arg_ty.kind() {
                                    TyKind::Int(i) => Some(i.bit_width()),
                                    TyKind::Uint(u) => Some(u.bit_width()),
                                    _ => None,
                                };
                                if let Some(bits) = width {
                                    let bits =
                                        bits.unwrap_or(tcx.data_layout.pointer_size().bits());
                                    refined.lo = refined.lo.max(0);
                                    refined.hi = refined.hi.min(i128::from(bits));
                                }
                            } else if path.ends_with("::saturating_sub") && args.len() == 2 {
                                if let (Some(a_iv), Some(b_iv)) = (
                                    eval_operand_interval(tcx, body, &state, &args[0].node),
                                    eval_operand_interval(tcx, body, &state, &args[1].node),
                                ) {
                                    refined.lo =
                                        a_iv.lo.saturating_sub(b_iv.hi).clamp(tb.lo, tb.hi);
                                    refined.hi =
                                        a_iv.hi.saturating_sub(b_iv.lo).clamp(tb.lo, tb.hi);
                                }
                            } else if path.ends_with("::saturating_add") && args.len() == 2 {
                                if let (Some(a_iv), Some(b_iv)) = (
                                    eval_operand_interval(tcx, body, &state, &args[0].node),
                                    eval_operand_interval(tcx, body, &state, &args[1].node),
                                ) {
                                    refined.lo =
                                        a_iv.lo.saturating_add(b_iv.lo).clamp(tb.lo, tb.hi);
                                    refined.hi =
                                        a_iv.hi.saturating_add(b_iv.hi).clamp(tb.lo, tb.hi);
                                }
                            }
                        }
                    }
                    state.insert_bound(IntervalPlace::Local(destination.local), refined);
                }
                if let Some(t) = target {
                    push_edge(*t, state, &mut entry_states, &mut visits, &mut worklist);
                }
            }
            TerminatorKind::Drop { place, target, .. } => {
                havoc_root(&mut state, place.local);
                push_edge(*target, state, &mut entry_states, &mut visits, &mut worklist);
            }
            TerminatorKind::Assert { target, .. } => {
                push_edge(*target, state, &mut entry_states, &mut visits, &mut worklist);
            }
            TerminatorKind::FalseEdge { real_target, .. } => {
                push_edge(*real_target, state, &mut entry_states, &mut visits, &mut worklist);
            }
            TerminatorKind::FalseUnwind { real_target, .. } => {
                push_edge(*real_target, state, &mut entry_states, &mut visits, &mut worklist);
            }
            _ => {}
        }
    }

    // Store post-statement states so terminator checks see assignments in the same block.
    let mut exit_states = HashMap::new();
    for (bb, mut st) in entry_states {
        for stmt in &body.basic_blocks[bb].statements {
            transfer_statement(tcx, body, &mut st, stmt);
            // A value may escape inside an enum, another aggregate or a call
            // without ever being assigned to RETURN_PLACE as a bare struct.
            let StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dest, Rvalue::Aggregate(kind, _)) = assign.as_ref() else {
                continue;
            };
            let mir::AggregateKind::Adt(id, ..) = **kind else {
                continue;
            };
            if !id.is_local() {
                continue;
            }
            let adt = tcx.adt_def(id);
            if !adt.is_struct() {
                continue;
            }
            let exprs = safety_analysis::extract_adt_invariant_exprs(tcx, adt);
            if exprs.is_empty() {
                continue;
            }
            invariant_violations.extend(safety_analysis::check_adt_invariant_pub_fields(
                tcx, adt, &exprs,
            ));
            if !dest.projection.is_empty() {
                invariant_violations.push(format!(
                    "cannot establish invariants for projected construction of `{}` at bb{}",
                    tcx.def_path_str(id),
                    bb.index()
                ));
                continue;
            }
            check_value_invariants(
                tcx,
                adt,
                &exprs,
                dest.local,
                false,
                bb,
                &st,
                invariant_violations,
            );
        }
        exit_states.insert(bb, st);
    }
    exit_states
}

/// Optimized drop paths can switch a second time on a discriminant
/// computed several blocks earlier, even on paths pruned by interval
/// analysis. Recover its enum type only for a single dominating store
/// to a temporary that is never borrowed or written by another operation.
fn dominating_discriminant<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    local: Local,
    switch: BasicBlock,
) -> Option<Ty<'tcx>> {
    use mir::visit::{MutatingUseContext as M, NonMutatingUseContext as N, PlaceContext, Visitor};
    struct Writes {
        local: Local,
        store: Option<mir::Location>,
        escaped: bool,
    }
    impl<'tcx> Visitor<'tcx> for Writes {
        fn visit_place(
            &mut self,
            place: &mir::Place<'tcx>,
            context: PlaceContext,
            at: mir::Location,
        ) {
            if place.local != self.local {
                return;
            }
            match context {
                PlaceContext::NonMutatingUse(N::Copy | N::Move | N::Inspect)
                | PlaceContext::NonUse(_) => {}
                PlaceContext::MutatingUse(M::Store)
                    if place.projection.is_empty() && self.store.is_none() =>
                {
                    self.store = Some(at)
                }
                _ => self.escaped = true,
            }
        }
    }
    if local.index() <= body.arg_count {
        return None;
    }
    let mut writes = Writes {
        local,
        store: None,
        escaped: false,
    };
    writes.visit_body(body);
    let store = writes.store?;
    if writes.escaped
        || !body
            .basic_blocks
            .dominators()
            .dominates(store.block, switch)
    {
        return None;
    }
    let StatementKind::Assign(pair) = &body.basic_blocks[store.block]
        .statements
        .get(store.statement_index)?
        .kind
    else {
        return None;
    };
    let Rvalue::Discriminant(place) = pair.1 else {
        return None;
    };
    let ty = place.ty(body, tcx).ty;
    matches!(ty.kind(), TyKind::Adt(def, _) if def.is_enum()).then_some(ty)
}

fn is_compiler_exhaustive_unreachable<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    preds: &HashMap<BasicBlock, Vec<BasicBlock>>,
    exit_states: &HashMap<BasicBlock, IntervalState<'tcx>>,
) -> bool {
    if bb == mir::START_BLOCK {
        return false;
    }
    if body.basic_blocks[bb].statements.iter().any(|s| {
        !matches!(
            s.kind,
            StatementKind::Nop
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::FakeRead(_)
                | StatementKind::AscribeUserType(..)
                | StatementKind::Coverage(_)
                | StatementKind::ConstEvalCounter
                | StatementKind::BackwardIncompatibleDropHint { .. }
        )
    }) {
        return false;
    }
    let Some(pred_list) = preds.get(&bb) else {
        return false;
    };
    if pred_list.is_empty() {
        return false;
    }
    pred_list.iter().all(|&pred_bb| {
        let TerminatorKind::SwitchInt { discr, targets } =
            &body.basic_blocks[pred_bb].terminator().kind
        else {
            return false;
        };
        if targets.otherwise() != bb || targets.iter().any(|(_, target)| target == bb) {
            return false;
        }
        let covered: HashSet<u128> = targets.iter().map(|(val, _)| val).collect();
        let discr_ty = discr.ty(body, tcx);
        if discr_ty == tcx.types.bool {
            return covered.contains(&0) && covered.contains(&1);
        }
        if let Some(st) = exit_states.get(&pred_bb) {
            if let Some(iv) = eval_operand_interval(tcx, body, st, discr) {
                if iv.lo >= 0
                    && iv.hi - iv.lo <= 64
                    && (iv.lo..=iv.hi).all(|v| covered.contains(&(v as u128)))
                {
                    return true;
                }
            }
        }
        let discr_place = match discr {
            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => *p,
            _ => return false,
        };
        let enum_ty = body.basic_blocks[pred_bb]
            .statements
            .iter()
            .rev()
            .find_map(|stmt| match &stmt.kind {
                StatementKind::Assign(assign) if assign.0 == discr_place => match &assign.1 {
                    Rvalue::Discriminant(enum_place) => Some(enum_place.ty(body, tcx).ty),
                    _ => None,
                },
                _ => None,
            })
            .or_else(|| {
                exit_states
                    .get(&pred_bb)
                    .and_then(|st| st.discr_enum_tys.get(&discr_place.local).copied())
            })
            .or_else(|| dominating_discriminant(tcx, body, discr_place.local, pred_bb));
        let Some(enum_ty) = enum_ty else {
            return false;
        };
        match enum_ty.kind() {
            TyKind::Adt(adt_def, args) if adt_def.is_enum() => {
                adt_def.discriminants(tcx).all(|(variant_idx, discr)| {
                    covered.contains(&discr.val)
                        || variant_is_trivially_uninhabited(tcx, *adt_def, args, variant_idx)
                })
            }
            // Match rustc's MIR validator. A by-move shim has its own
            // definition but a FnOnce instantiation of the source coroutine.
            TyKind::Coroutine(id, args)
                if *id == body.source.def_id()
                    || (tcx.needs_coroutine_by_move_body_def_id(*id)
                        && args.as_coroutine().kind_ty().to_opt_closure_kind()
                            == Some(ty::ClosureKind::FnOnce)
                        && tcx.coroutine_by_move_body_def_id(*id) == body.source.def_id()) =>
            {
                use rustc_middle::ty::CoroutineArgsExt;
                // `rustc`'s coroutine state-machine transform emits an exhaustive
                // `SwitchInt` on `Rvalue::Discriminant(coro)` covering every state
                // variant with `otherwise -> Unreachable`.
                body.coroutine_layout_raw().is_some_and(|layout| {
                    layout
                        .variant_fields
                        .indices()
                        .all(|variant_idx| {
                            if covered.contains(&(variant_idx.as_u32() as u128)) { return true; }
                            // A leaf coroutine without any cleanup paths cannot
                            // enter the poison state. Check the transformed
                            // body itself for explicit state writes too.
                            pred_bb == mir::START_BLOCK
                                && layout.variant_fields.len() == 3
                                && variant_idx.index() == ty::CoroutineArgs::POISONED
                                && body.basic_blocks.iter().all(|block| {
                                    !block.is_cleanup && block.statements.iter().all(|stmt|
                                        !matches!(stmt.kind, StatementKind::SetDiscriminant {variant_index, ..} if variant_index == variant_idx))
                                })
                        })
                })
            }
            _ => false,
        }
    })
}

struct BodyFacts {
    has_unsafe_block: bool,
    has_uninhabited_param: bool,
}

impl BodyFacts {
    fn collect<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId, body: &Body<'tcx>) -> Self {
        Self {
            has_unsafe_block: body_contains_unsafe(tcx, local_def_id),
            has_uninhabited_param: body
                .args_iter()
                .any(|arg| ty_is_trivially_uninhabited(tcx, body.local_decls[arg].ty)),
        }
    }
}

fn interval_satisfies_cmp(iv: Interval, op: BinOp, val: i128) -> bool {
    match op {
        BinOp::Lt => iv.hi < val,
        BinOp::Le => iv.hi <= val,
        BinOp::Gt => iv.lo > val,
        BinOp::Ge => iv.lo >= val,
        BinOp::Eq => iv.lo == val && iv.hi == val,
        BinOp::Ne => iv.hi < val || iv.lo > val,
        _ => false,
    }
}

fn check_struct_invariants_on_exit<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
    reachable: &HashSet<BasicBlock>,
    exit_states: &HashMap<BasicBlock, IntervalState<'tcx>>,
) -> Vec<String> {
    let mut violations = Vec::new();
    let mut checked_adts: HashSet<rustc_span::def_id::DefId> = HashSet::new();

    // 1. Check `pub`-field soundness on receiver ADT and return ADT (if struct with #[contract_invariant])
    let mut candidate_targets: Vec<(ty::AdtDef<'tcx>, mir::Local, bool, bool)> = Vec::new(); // (adt, local, is_deref, is_ctor_return)

    // Receiver ADT (for `&mut self` mutators or `&self` methods)
    if body.arg_count >= 1 {
        let arg1 = Local::from_usize(1);
        let arg1_ty = body.local_decls[arg1].ty;
        match arg1_ty.kind() {
            TyKind::Ref(_, inner, mutbl) => {
                if let TyKind::Adt(adt_def, _) = inner.kind() {
                    if adt_def.is_struct() {
                        let exprs = safety_analysis::extract_adt_invariant_exprs(tcx, *adt_def);
                        if !exprs.is_empty() && checked_adts.insert(adt_def.did()) {
                            violations.extend(safety_analysis::check_adt_invariant_pub_fields(
                                tcx, *adt_def, &exprs,
                            ));
                        }
                        if mutbl.is_mut() && !exprs.is_empty() {
                            candidate_targets.push((*adt_def, arg1, true, false));
                        }
                    }
                }
            }
            TyKind::Adt(adt_def, _) if adt_def.is_struct() => {
                let exprs = safety_analysis::extract_adt_invariant_exprs(tcx, *adt_def);
                if !exprs.is_empty() && checked_adts.insert(adt_def.did()) {
                    violations.extend(safety_analysis::check_adt_invariant_pub_fields(
                        tcx, *adt_def, &exprs,
                    ));
                }
            }
            _ => {}
        }
    }

    // Return ADT (for constructors returning `Self` directly)
    let ret_ty = body.local_decls[mir::RETURN_PLACE].ty;
    if let TyKind::Adt(adt_def, _) = ret_ty.kind() {
        if adt_def.is_struct() {
            let exprs = safety_analysis::extract_adt_invariant_exprs(tcx, *adt_def);
            if !exprs.is_empty() {
                if checked_adts.insert(adt_def.did()) {
                    violations.extend(safety_analysis::check_adt_invariant_pub_fields(
                        tcx, *adt_def, &exprs,
                    ));
                }
                candidate_targets.push((*adt_def, mir::RETURN_PLACE, false, true));
            }
        }
    }

    // 2. Verify each invariant conjunct holds at every reachable Return block
    if candidate_targets.is_empty() {
        return violations;
    }
    let typing_env = ty::TypingEnv::post_analysis(tcx, local_def_id);
    let _ = typing_env;

    for bb in body.basic_blocks.indices() {
        if !reachable.contains(&bb) {
            continue;
        }
        if !matches!(body.basic_blocks[bb].terminator().kind, TerminatorKind::Return) {
            continue;
        }
        let Some(st) = exit_states.get(&bb) else {
            continue;
        };
        for &(adt_def, local, is_deref, _is_ctor) in &candidate_targets {
            let exprs = safety_analysis::extract_adt_invariant_exprs(tcx, adt_def);
            check_value_invariants(
                tcx,
                adt_def,
                &exprs,
                local,
                is_deref,
                bb,
                st,
                &mut violations,
            );
        }
    }

    violations
}

fn check_value_invariants<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt_def: ty::AdtDef<'tcx>,
    exprs: &[String],
    local: Local,
    is_deref: bool,
    bb: BasicBlock,
    st: &IntervalState<'tcx>,
    violations: &mut Vec<String>,
) {
    let variant = adt_def.non_enum_variant();
    for expr in exprs {
        for hint in safety_analysis::parse_bound_conjuncts_public(expr) {
            match hint {
                safety_analysis::ParsedBoundHint::ConstCmp { name, op, val } => {
                    let dur_base = name
                        .strip_suffix(".as_nanos()")
                        .map(|b| (b, false))
                        .or_else(|| name.strip_suffix(".as_micros()").map(|b| (b, false)))
                        .or_else(|| name.strip_suffix(".as_millis()").map(|b| (b, false)))
                        .or_else(|| name.strip_suffix(".as_secs()").map(|b| (b, true)));
                    if let Some((base, is_secs)) = dur_base {
                        let Some(fname) = base.strip_prefix("self.") else {
                            continue;
                        };
                        let Some((fidx, _)) = variant
                            .fields
                            .iter_enumerated()
                            .find(|(_, f)| f.name.as_str() == fname)
                        else {
                            continue;
                        };
                        let place = IntervalPlace::Field(local, is_deref, fidx.as_u32());
                        let flags = st.get_domain_flags(place);
                        let needs_pos = (matches!(op, BinOp::Gt) && val >= 0)
                            || (matches!(op, BinOp::Ge) && val >= 1)
                            || (matches!(op, BinOp::Ne) && val == 0);
                        if needs_pos {
                            let req_flag = if is_secs {
                                DOM_DUR_SECS_GE1
                            } else {
                                DOM_DUR_NONZERO
                            };
                            if flags & req_flag == 0 {
                                violations.push(format!(
                                    "struct invariant `{expr}` not established on exit at bb{}: Duration field `{base}` is not proven {}",
                                    bb.index(),
                                    if is_secs { ">= 1s" } else { "non-zero" }
                                ));
                            }
                        }
                        continue;
                    }
                    let Some(fname) = name.strip_prefix("self.") else {
                        continue;
                    };
                    let Some((fidx, field)) = variant
                        .fields
                        .iter_enumerated()
                        .find(|(_, f)| f.name.as_str() == fname)
                    else {
                        continue;
                    };
                    let field_ty = tcx
                        .type_of(field.did)
                        .instantiate_identity()
                        .skip_norm_wip();
                    let place = IntervalPlace::Field(local, is_deref, fidx.as_u32());
                    let iv_opt = st
                        .get_bound(place)
                        .or_else(|| int_type_bounds(tcx, field_ty));
                    let ok = iv_opt.is_some_and(|iv| interval_satisfies_cmp(iv, op, val));
                    if !ok {
                        let iv_desc = iv_opt
                            .map(|iv| format!("[{}, {}]", iv.lo, iv.hi))
                            .unwrap_or_else(|| "unknown".into());
                        violations.push(format!(
                            "struct invariant `{expr}` not established on exit at bb{}: `{name}` has interval {iv_desc}",
                            bb.index()
                        ));
                    }
                }
                safety_analysis::ParsedBoundHint::DomainPred { name, pred } => {
                    let Some(fname) = name.strip_prefix("self.") else {
                        continue;
                    };
                    let Some((fidx, _)) = variant
                        .fields
                        .iter_enumerated()
                        .find(|(_, f)| f.name.as_str() == fname)
                    else {
                        continue;
                    };
                    let place = IntervalPlace::Field(local, is_deref, fidx.as_u32());
                    let flags = st.get_domain_flags(place);
                    if pred == "is_finite" && (flags & DOM_FLT_FINITE == 0) {
                        violations.push(format!(
                            "struct invariant `{expr}` not established on exit at bb{}: float field `{name}` is not proven finite",
                            bb.index()
                        ));
                    }
                }
                safety_analysis::ParsedBoundHint::FloatCmp { name, op, val } => {
                    let Some(fname) = name.strip_prefix("self.") else {
                        continue;
                    };
                    let Some((fidx, _)) = variant
                        .fields
                        .iter_enumerated()
                        .find(|(_, f)| f.name.as_str() == fname)
                    else {
                        continue;
                    };
                    let place = IntervalPlace::Field(local, is_deref, fidx.as_u32());
                    let flags = st.get_domain_flags(place);
                    let req_flag = match (op, val) {
                        (BinOp::Gt, v) if v >= 0.0 => Some((DOM_FLT_POS, "> 0.0")),
                        (BinOp::Ge, v) if v > 0.0 => Some((DOM_FLT_POS, "> 0.0")),
                        (BinOp::Ge, v) if v == 0.0 => Some((DOM_FLT_NONNEG, ">= 0.0")),
                        _ => None,
                    };
                    if let Some((req, label)) = req_flag {
                        if flags & req == 0 {
                            violations.push(format!(
                                "struct invariant `{expr}` not established on exit at bb{}: float field `{name}` is not proven {label}",
                                bb.index()
                            ));
                        }
                    }
                }
                safety_analysis::ParsedBoundHint::PlaceCmp { .. } => {}
            }
        }
    }
}

/// MIR can hide a closure behind a promotion or an async closure shim.
/// Index actual compiler ownership once, before optimization can erase the
/// aggregate construction. Synthetic by-move bodies have their own MIR.
type NestedBodies = HashMap<LocalDefId, Vec<LocalDefId>>;

fn nested_bodies(tcx: TyCtxt<'_>) -> NestedBodies {
    use rustc_hir::def::DefKind;
    let mut children = NestedBodies::new();
    for local in tcx.iter_local_def_id() {
        if matches!(
            tcx.def_kind(local),
            DefKind::Closure | DefKind::SyntheticCoroutineBody
        ) && tcx.mir_keys(()).contains(&local)
        {
            if let Some(owner) = tcx.opt_local_parent(local) {
                children.entry(owner).or_default().push(local);
            }
        }
    }
    children
}

fn extract_mir_safety<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    body: &Body<'tcx>,
    facts: BodyFacts,
    contract_docs: &[String],
    sysroot_cache: &mut HashMap<rustc_span::def_id::DefId, safety_analysis::SysrootCalleeClass>,
    extern_contracts: &safety_analysis::ExternContractTable,
    is_coroutine_body: bool,
    nested: &NestedBodies,
) -> Json {
    use std::collections::{BTreeSet, VecDeque};

    let BodyFacts { has_unsafe_block, has_uninhabited_param } = facts;
    let typing_env = ty::TypingEnv::post_analysis(tcx, local_def_id);
    let mut invariant_exit_violations = Vec::new();
    let exit_states = analyze_mir_intervals(
        tcx,
        local_def_id,
        body,
        contract_docs,
        &mut invariant_exit_violations,
        true,
    );
    let is_acyclic = safety_analysis::cfg_is_acyclic(body);

    // Compute reachable normal basic blocks from START_BLOCK.
    let mut reachable: HashSet<BasicBlock> = HashSet::new();
    let mut queue: VecDeque<BasicBlock> = VecDeque::new();
    let mut preds: HashMap<BasicBlock, Vec<BasicBlock>> = HashMap::new();
    if !body.basic_blocks.is_empty() && !body.basic_blocks[mir::START_BLOCK].is_cleanup {
        reachable.insert(mir::START_BLOCK);
        queue.push_back(mir::START_BLOCK);
    }
    while let Some(bb) = queue.pop_front() {
        let data = &body.basic_blocks[bb];
        for succ in data.terminator().successors() {
            if body.basic_blocks[succ].is_cleanup {
                continue;
            }
            preds.entry(succ).or_default().push(bb);
            if reachable.insert(succ) {
                queue.push_back(succ);
            }
        }
    }

    let pin_calls = if has_unsafe_block {
        pinning::checked_calls(tcx, local_def_id, body, &reachable)
    } else {
        BTreeMap::new()
    };
    let mut delegated_pin_names = BTreeSet::new();

    let mut has_normal_return = false;
    let mut asserts = Vec::new();
    let mut discharged_asserts: usize = 0;
    let mut discharged_assert_blocks: HashSet<BasicBlock> = HashSet::new();
    let mut non_exhaustive_unreachables = Vec::new();
    let mut callees: BTreeSet<String> = BTreeSet::new();
    let mut callee_qualified_names: BTreeSet<String> = BTreeSet::new();
    let mut verified_sysroot_callees: BTreeSet<String> = BTreeSet::new();
    let mut known_panicking_sysroot_callees: BTreeSet<String> = BTreeSet::new();
    let mut verified_uninhabited_unwraps: BTreeSet<String> = BTreeSet::new();
    let mut matched_extern_boundaries: BTreeMap<String, String> = BTreeMap::new();
    let mut undeclared_extern_callees: BTreeSet<String> = BTreeSet::new();
    let feature_target = env::var_os("CPP_CONTRACTS_RUST_FEATURE_TARGET").map(PathBuf::from);
    let mut undeclared_sites = Vec::new();
    let mut may_panic_extern_callees: BTreeSet<String> = BTreeSet::new();
    let mut normal_drops: BTreeSet<String> = BTreeSet::new();
    let mut checked_calls = HashSet::new();
    let mut call_boundaries = HashMap::new();
    let mut inline_asm_blocks = Vec::new();
    let mut other_terminators = Vec::new();
    let (coroutine_bodies, closures): (Vec<_>, Vec<_>) = nested
        .get(&local_def_id)
        .into_iter()
        .flatten()
        .copied()
        .partition(|&id| {
            matches!(
                tcx.def_kind(id),
                rustc_hir::def::DefKind::SyntheticCoroutineBody
            ) || tcx.coroutine_kind(id).is_some()
        });
    let mut coroutine_resume_guards: usize = 0;
    let mut call_sites: Vec<Json> = Vec::new();
    // Preserve each reachable successor, including the otherwise arm of a
    // switch. Omit the whole graph if any terminator needs extra semantics.
    let mut termination_cfg = Vec::new();
    let mut termination_calls = Vec::new();
    let mut termination_subtractions = Vec::new();

    for bb in body.basic_blocks.indices() {
        if !reachable.contains(&bb) {
            continue;
        }
        let data = &body.basic_blocks[bb];
        match &data.terminator().kind {
            TerminatorKind::Return => {
                has_normal_return = true;
                termination_cfg.push(Json::Arr(vec![Json::Uint(bb.index() as u128)]));
            }
            TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } => {
                let row = std::iter::once(bb)
                    .chain(data.terminator().successors())
                    .map(|id| Json::Uint(id.index() as u128))
                    .collect();
                termination_cfg.push(Json::Arr(row));
            }
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                msg,
                ..
            } => {
                if let Some(fact) = counted::guarded_subtraction(tcx, body, bb, &preds) {
                    termination_subtractions.push(fact);
                    termination_cfg.push(Json::Arr(vec![
                        Json::Uint(bb.index() as u128),
                        Json::Uint(target.index() as u128),
                    ]));
                }
                let discharged_interval = exit_states.get(&bb).is_some_and(|st| {
                    eval_operand_interval(tcx, body, st, cond).is_some_and(|iv| {
                        let target_val = if *expected { 1 } else { 0 };
                        iv == Interval::constant(target_val)
                    })
                });
                let discharged_relational = !discharged_interval
                    && exit_states.get(&bb).is_some_and(|st| match **msg {
                        AssertKind::BoundsCheck { ref len, ref index } => {
                            let lp = match len {
                                Operand::Copy(p) | Operand::Move(p) => place_key(*p),
                                _ => None,
                            };
                            let ip = match index {
                                Operand::Copy(p) | Operand::Move(p) => place_key(*p),
                                _ => None,
                            };
                            lp.zip(ip)
                                .is_some_and(|(lk, ik)| rel_proves_le(st, ik, lk, 1))
                        }
                        AssertKind::DivisionByZero(ref op) | AssertKind::RemainderByZero(ref op) => {
                            eval_operand_interval(tcx, body, st, op)
                                .is_some_and(|iv| iv.lo > 0 || iv.hi < 0)
                        }
                        _ => false,
                    });
                if is_coroutine_body
                    && matches!(
                        **msg,
                        AssertKind::ResumedAfterReturn(_)
                            | AssertKind::ResumedAfterPanic(_)
                            | AssertKind::ResumedAfterDrop(_)
                    )
                {
                    coroutine_resume_guards += 1;
                    discharged_assert_blocks.insert(bb);
                } else if discharged_interval
                    || discharged_relational
                    || (!has_unsafe_block && box_checks::proven(tcx, body, bb))
                {
                    discharged_asserts += 1;
                    discharged_assert_blocks.insert(bb);
                } else {
                    let kind = match **msg {
                        AssertKind::BoundsCheck { .. } => "BoundsCheck",
                        AssertKind::Overflow(..) => "Overflow",
                        AssertKind::OverflowNeg(_) => "OverflowNeg",
                        AssertKind::DivisionByZero(_) => "DivisionByZero",
                        AssertKind::RemainderByZero(_) => "RemainderByZero",
                        AssertKind::ResumedAfterReturn(_) => "ResumedAfterReturn",
                        AssertKind::ResumedAfterPanic(_) => "ResumedAfterPanic",
                        AssertKind::ResumedAfterDrop(_) => "ResumedAfterDrop",
                        AssertKind::MisalignedPointerDereference { .. } => {
                            "MisalignedPointerDereference"
                        }
                        AssertKind::NullPointerDereference => "NullPointerDereference",
                        AssertKind::NullReferenceConstructed => "NullReferenceConstructed",
                        AssertKind::InvalidEnumConstruction(_) => "InvalidEnumConstruction",
                    };
                    asserts.push(Json::obj(vec![
                        ("block", Json::Uint(bb.index() as u128)),
                        ("kind", Json::Str(kind.into())),
                    ]));
                }
            }
            TerminatorKind::Unreachable => {
                if !is_compiler_exhaustive_unreachable(tcx, body, bb, &preds, &exit_states) {
                    non_exhaustive_unreachables.push(Json::Uint(bb.index() as u128));
                }
            }
            TerminatorKind::Call { func, args, target, .. } => {
                if let TyKind::FnDef(callee_id, callee_args) = func.ty(body, tcx).kind() {
                    let callee_args_ref = callee_args.skip_binder();
                    let display_path = tcx.def_path_str(*callee_id);
                    // Direct, resolved items only. A proof of normal return
                    // for the exact callee is required before using target.
                    let instance =
                        ty::Instance::try_resolve(tcx, typing_env, *callee_id, callee_args_ref)
                            .ok()
                            .flatten();
                    let resolved_item = instance
                        .filter(|inst| matches!(inst.def, ty::InstanceKind::Item(_)))
                        .map(|inst| inst.def_id());
                    let direct = target.and_then(|next| {
                        let item = resolved_item?;
                        // Region substitution cannot change the callee's control
                        // flow. Keep excluding type and const parameters on the
                        // method and its enclosing impl, including inherited ones.
                        (item.is_local() && !has_type_or_const_generics(tcx, item))
                            .then_some((next, item))
                    });
                    if let Some((next, item)) = direct {
                        termination_calls.push(Json::obj(vec![
                            ("block", Json::Uint(bb.index() as u128)),
                            ("callee", Json::Str(tcx.def_path_hash(item).0.to_string())),
                        ]));
                        termination_cfg.push(Json::Arr(vec![
                            Json::Uint(bb.index() as u128),
                            Json::Uint(next.index() as u128),
                        ]));
                    }
                    if safety_analysis::is_uninhabited_err_unwrap(tcx, *callee_id, callee_args_ref) {
                        verified_uninhabited_unwraps.insert(display_path);
                        checked_calls.insert(bb);
                    } else {
                        let (resolved, qname) = safety_analysis::resolve_callee(
                            tcx,
                            typing_env,
                            *callee_id,
                            callee_args_ref,
                        );
                        // WS-3: Capture call-site argument intervals, struct-field intervals,
                        // and pairwise relational bounds for non-sysroot callees so the
                        // inter-procedural verifier can check callee `requires(...)`.
                        let callee_krate = tcx.crate_name(callee_id.krate);
                        if !edges::sysroot(tcx, resolved) {
                            let st_opt = exit_states.get(&bb);
                            let mut arg_entries = Vec::with_capacity(args.len());
                            let mut arg_places: Vec<Option<IntervalPlace>> =
                                Vec::with_capacity(args.len());
                            for arg in args.iter() {
                                let arg_ty = arg.node.ty(body, tcx);
                                let pk = match &arg.node {
                                    Operand::Copy(p) | Operand::Move(p) => place_key(*p),
                                    _ => None,
                                };
                                arg_places.push(pk);
                                let iv_json = st_opt
                                    .and_then(|st| eval_operand_interval(tcx, body, st, &arg.node))
                                    .or_else(|| int_type_bounds(tcx, arg_ty))
                                    .map(|iv| {
                                        Json::Arr(vec![
                                            Json::Str(iv.lo.to_string()),
                                            Json::Str(iv.hi.to_string()),
                                        ])
                                    })
                                    .unwrap_or(Json::Null);

                                // Extract scalar field intervals if arg is a struct or &/&mut struct
                                let mut field_entries: Vec<(String, Json)> = Vec::new();
                                let (inner_ty, via_ref) = match arg_ty.kind() {
                                    TyKind::Ref(_, inner, _) => (*inner, true),
                                    _ => (arg_ty, false),
                                };
                                if let TyKind::Adt(adt_def, _) = inner_ty.kind() {
                                    if adt_def.is_struct() {
                                        let root_local = match &arg.node {
                                            Operand::Copy(p) | Operand::Move(p) => {
                                                let base = p.local;
                                                st_opt
                                                    .and_then(|st| {
                                                        st.get_ref_origin(IntervalPlace::Local(
                                                            base,
                                                        ))
                                                    })
                                                    .unwrap_or(base)
                                            }
                                            _ => mir::RETURN_PLACE,
                                        };
                                        let orig_local = match &arg.node {
                                            Operand::Copy(p) | Operand::Move(p) => Some(p.local),
                                            _ => None,
                                        };
                                        for (fidx, field) in
                                            adt_def.non_enum_variant().fields.iter_enumerated()
                                        {
                                            let fty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
                                            let Some(type_iv) = int_type_bounds(tcx, fty) else {
                                                continue;
                                            };
                                            let f_iv = st_opt
                                                .and_then(|st| {
                                                    let p1 = IntervalPlace::Field(
                                                        root_local,
                                                        false,
                                                        fidx.as_u32(),
                                                    );
                                                    let p2 = IntervalPlace::Field(
                                                        root_local,
                                                        true,
                                                        fidx.as_u32(),
                                                    );
                                                    st.get_bound(p1)
                                                        .or_else(|| st.get_bound(p2))
                                                        .or_else(|| {
                                                            orig_local.and_then(|ol| {
                                                                st.get_bound(IntervalPlace::Field(
                                                                    ol,
                                                                    via_ref,
                                                                    fidx.as_u32(),
                                                                ))
                                                            })
                                                        })
                                                })
                                                .unwrap_or(type_iv);
                                            field_entries.push((
                                                field.name.as_str().to_string(),
                                                Json::Arr(vec![
                                                    Json::Str(f_iv.lo.to_string()),
                                                    Json::Str(f_iv.hi.to_string()),
                                                ]),
                                            ));
                                        }
                                    }
                                }
                                let mut a_obj = vec![("interval", iv_json)];
                                let arg_dom_flags = {
                                    let mut f = pk
                                        .and_then(|k| st_opt.map(|st| st.get_domain_flags(k)))
                                        .unwrap_or(0);
                                    if let Some(fv) = eval_float_const(tcx, body, &arg.node) {
                                        if fv.is_finite() {
                                            f |= DOM_FLT_FINITE;
                                        }
                                        if fv > 0.0 {
                                            f |= DOM_FLT_POS | DOM_FLT_NONNEG;
                                        } else if fv >= 0.0 {
                                            f |= DOM_FLT_NONNEG;
                                        }
                                    }
                                    f
                                };
                                let dom_arr = domain_flags_to_json(arg_dom_flags);
                                if !dom_arr.is_empty() {
                                    a_obj.push(("domain_facts", Json::Arr(dom_arr)));
                                }
                                if !field_entries.is_empty() {
                                    a_obj.push((
                                        "fields",
                                        Json::Obj(field_entries.into_iter().collect()),
                                    ));
                                }
                                arg_entries.push(Json::obj(a_obj));
                            }
                            let mut arg_rels = Vec::new();
                            if let Some(st) = st_opt {
                                for i in 0..arg_places.len() {
                                    let Some(pi) = arg_places[i] else { continue };
                                    for j in 0..arg_places.len() {
                                        if i == j {
                                            continue;
                                        }
                                        let Some(pj) = arg_places[j] else { continue };
                                        if rel_proves_le(st, pi, pj, 1) {
                                            arg_rels.push(Json::Arr(vec![
                                                Json::Uint(i as u128),
                                                Json::Uint(j as u128),
                                                Json::Int(1),
                                            ]));
                                        } else if rel_proves_le(st, pi, pj, 0) {
                                            arg_rels.push(Json::Arr(vec![
                                                Json::Uint(i as u128),
                                                Json::Uint(j as u128),
                                                Json::Int(0),
                                            ]));
                                        }
                                    }
                                }
                            }
                            call_sites.push(Json::obj(vec![
                                ("block", Json::Uint(bb.index() as u128)),
                                ("callee", Json::Str(qname.clone())),
                                ("callee_def_hash", resolved_item.map_or(Json::Null, |id| {
                                    Json::Str(tcx.def_path_hash(id).0.to_string())
                                })),
                                ("callee_provider", resolved_item.map_or(Json::Null, |id| {
                                    Json::Str(origins::safety_provider(tcx, id))
                                })),
                                ("args", Json::Arr(arg_entries)),
                                ("arg_rels", Json::Arr(arg_rels)),
                            ]));
                        }
                        // The sysroot can compile a panic branch into a helper without
                        // available MIR. Check the resolved method and receiver type
                        // here so an opaque helper cannot hide a zero-size call.
                        let method = tcx.opt_item_name(*callee_id);
                        let method = method.as_ref().map(|name| name.as_str()).unwrap_or("");
                        let core_binary = args.len() == 2 && callee_krate.as_str() == "core";
                        let needs_positive_size = core_binary
                            && matches!(
                                args[0].node.ty(body, tcx).peel_refs().kind(),
                                TyKind::Slice(_)
                            )
                            && matches!(
                                method,
                                "windows"
                                    | "chunks"
                                    | "chunks_exact"
                                    | "chunks_mut"
                                    | "chunks_exact_mut"
                                    | "rchunks"
                                    | "rchunks_exact"
                                    | "rchunks_mut"
                                    | "rchunks_exact_mut"
                            );
                        let const_width = safety_analysis::const_slice_width(tcx, body, bb);
                        let scales_duration = core_binary
                            && method == "mul_f64"
                            && matches!(args[0].node.ty(body, tcx).kind(), TyKind::Adt(adt, _)
                                if tcx.def_path_str(adt.did()) == "std::time::Duration"
                                    || tcx.def_path_str(adt.did()) == "core::time::Duration");
                        // B-3 (#501) + WS-2: Relational/interval precondition discharge for
                        // `split_at`/`split_at_mut` (`mid <= slice.len`) and non-zero chunk/window
                        // slice iterators (`windows`, `chunks*`, `rchunks*` with `size >= 1`).
                        let discharged_sysroot_op = scalar_calls::unsigned_saturating_sub(tcx, body, &data.terminator().kind)
                            || exit_states.get(&bb).is_some_and(|st| {
                            if !matches!(callee_krate.as_str(), "core" | "alloc" | "std") {
                                return false;
                            }
                            // A byte bound alone does not prove a UTF-8 boundary for str.
                            if core_binary
                                && matches!(
                                    method,
                                    "split_at" | "split_at_mut" | "rotate_left" | "rotate_right"
                                )
                                && tcx.trait_of_assoc(*callee_id).is_none()
                                && matches!(
                                    args[0].node.ty(body, tcx).peel_refs().kind(),
                                    TyKind::Slice(_)
                                )
                            {
                                let Some(slice) = args[0].node.place().and_then(|p| p.as_local())
                                else {
                                    return false;
                                };
                                let root = st
                                    .get_ref_origin(IntervalPlace::Local(slice))
                                    .unwrap_or(slice);
                                if !matches!(
                                    body.local_decls[root].ty.peel_refs().kind(),
                                    TyKind::Slice(_)
                                ) {
                                    return false;
                                }
                                let len = IntervalPlace::Len(root);
                                if let Some(key) = args[1].node.place().and_then(place_key) {
                                    if rel_proves_le(st, key, len, 0) {
                                        return true;
                                    }
                                }
                                // Constants have no MIR place. A live lower bound
                                // on this slice also suffices for a bounded offset.
                                let minimum = st.get_bound(len).map_or(0, |iv| iv.lo.max(0));
                                return eval_operand_interval(tcx, body, st, &args[1].node)
                                    .is_some_and(|iv| iv.lo >= 0 && iv.hi <= minimum);
                            }
                            if let Some(positive) = const_width {
                                return positive;
                            }
                            if needs_positive_size {
                                return eval_operand_interval(tcx, body, st, &args[1].node)
                                    .is_some_and(|iv| iv.lo >= 1);
                            }
                            if (display_path.ends_with("::wrapping_div")
                                || display_path.ends_with("::wrapping_rem")
                                || display_path.ends_with("::wrapping_div_euclid")
                                || display_path.ends_with("::wrapping_rem_euclid"))
                                && args.len() == 2
                            {
                                return eval_operand_interval(tcx, body, st, &args[1].node)
                                    .is_some_and(|iv| iv.lo > 0 || iv.hi < 0);
                            }
                            if display_path.ends_with("::from_str_radix") && args.len() == 2 {
                                return eval_operand_interval(tcx, body, st, &args[1].node)
                                    .is_some_and(|iv| iv.lo >= 2 && iv.hi <= 36);
                            }
                            false
                        });
                        if discharged_sysroot_op {
                            checked_calls.insert(bb);
                            verified_sysroot_callees.insert(display_path.clone());
                            verified_sysroot_callees.insert(qname.clone());
                        } else {
                            callees.insert(display_path.clone());
                            callee_qualified_names.insert(qname.clone());
                            let class = if needs_positive_size
                                || const_width.is_some()
                                || scales_duration
                            {
                                safety_analysis::SysrootCalleeClass::KnownMayPanic
                            } else if safety_analysis::constant_fence(tcx, body, bb, *callee_id) {
                                safety_analysis::SysrootCalleeClass::Opaque
                            } else {
                                safety_analysis::classify_sysroot_callee_mir(
                                    tcx,
                                    *callee_id,
                                    sysroot_cache,
                                    0,
                                )
                            };
                            // A trait declaration may have no MIR, or its default
                            // method may be overridden. A panic in a concrete
                            // implementation is an obligation at this call site.
                            // Do not mark the shared trait path safe on this basis.
                            use safety_analysis::SysrootCalleeClass::{KnownMayPanic, Opaque};
                            let class = if class != KnownMayPanic
                                && resolved != *callee_id
                                && tcx.trait_of_assoc(*callee_id).is_some()
                                && matches!(
                                    tcx.crate_name(resolved.krate).as_str(),
                                    "core" | "alloc" | "std"
                                ) {
                                match safety_analysis::classify_sysroot_callee_mir(
                                    tcx,
                                    resolved,
                                    sysroot_cache,
                                    0,
                                ) {
                                    KnownMayPanic => KnownMayPanic,
                                    _ => Opaque,
                                }
                            } else {
                                class
                            };
                            match class {
                                // Keep the sysroot safety assumption visible to call-graph closure.
                                safety_analysis::SysrootCalleeClass::PanicFree
                                    if pin_calls.contains_key(&bb) => {
                                        delegated_pin_names.insert(display_path);
                                        delegated_pin_names.insert(qname);
                                    }
                                safety_analysis::SysrootCalleeClass::PanicFree => {
                                    checked_calls.insert(bb);
                                    verified_sysroot_callees.insert(display_path);
                                    verified_sysroot_callees.insert(qname);
                                }
                                safety_analysis::SysrootCalleeClass::KnownMayPanic => {
                                    known_panicking_sysroot_callees.insert(display_path);
                                }
                                safety_analysis::SysrootCalleeClass::Opaque => {
                                    if !callee_id.is_local() {
                                        let krate_name = tcx.crate_name(callee_id.krate);
                                        let ks = krate_name.as_str();
                                        if !matches!(ks, "core" | "alloc" | "std" | "proc_macro") {
                                            if let Some(eb) =
                                                extern_contracts.match_callee(ks, &qname)
                                            {
                                                call_boundaries.insert(bb, eb.id.clone());
                                                matched_extern_boundaries
                                                    .insert(eb.id.clone(), eb.safety.clone());
                                                if eb.matches_may_panic(&display_path, &qname) {
                                                    may_panic_extern_callees.insert(qname);
                                                }
                                            } else if !extern_contracts.is_empty() {
                                                if let Some(target) = &feature_target {
                                                    undeclared_sites.push(
                                                        external::undeclared_site(
                                                            tcx,
                                                            target,
                                                            local_def_id,
                                                            bb,
                                                            &qname,
                                                            *callee_id,
                                                            instance,
                                                        ),
                                                    );
                                                }
                                                undeclared_extern_callees.insert(qname);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else {
                    callees.insert("<indirect-call>".into());
                    callee_qualified_names.insert("<indirect-call>".into());
                }
            }
            TerminatorKind::Drop { place, target, .. } => {
                let drop_ty = place.ty(body, tcx).ty;
                if drop_ty.needs_drop(tcx, typing_env) {
                    normal_drops.insert(drop_ty.to_string());
                } else {
                    termination_cfg.push(Json::Arr(vec![
                        Json::Uint(bb.index() as u128),
                        Json::Uint(target.index() as u128),
                    ]));
                }
            }
            TerminatorKind::InlineAsm { .. } => {
                inline_asm_blocks.push(Json::Uint(bb.index() as u128));
            }
            TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. }
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate(_) => {}
            TerminatorKind::Yield { .. } | TerminatorKind::CoroutineDrop => {
                if is_coroutine_body {
                    // Inside a coroutine body, Yield is a normal Poll::Pending return
                    // and CoroutineDrop is normal drop elaboration.
                    has_normal_return = true;
                } else {
                    other_terminators.push(Json::Uint(bb.index() as u128));
                }
            }
            TerminatorKind::TailCall { .. } => {
                other_terminators.push(Json::Uint(bb.index() as u128));
            }
        }
    }

    // A discharged call site cannot excuse another call to the same method.
    verified_sysroot_callees.retain(|name| {
        !known_panicking_sysroot_callees.contains(name) && !delegated_pin_names.contains(name)
    });

    let extract_child = |local: LocalDefId,
                         child_is_coro: bool,
                         sysroot_cache: &mut HashMap<
        rustc_span::def_id::DefId,
        safety_analysis::SysrootCalleeClass,
    >| {
        let def = local.to_def_id();
        let mut fields = vec![
            ("def_path", Json::Str(tcx.def_path_str(def))),
            ("def_hash", Json::Str(coverage::id(tcx, def))),
            ("parent_hash", Json::Str(coverage::id(tcx, tcx.parent(def)))),
            ("source", span_to_json(tcx, tcx.def_span(def))),
        ];
        let mir = tcx.mir_drops_elaborated_and_const_checked(local);
        // rustc may already have consumed the pre-optimization child body.
        let borrowed;
        let child_body = if !mir.is_stolen() {
            fields.push(("stage", Json::Str(MIR_STAGE.into())));
            borrowed = mir.borrow();
            &*borrowed
        } else if tcx.is_mir_available(def) {
            fields.push(("stage", Json::Str("optimized_mir".into())));
            tcx.optimized_mir(def)
        } else {
            fields.push(("missing", Json::Bool(true)));
            return Json::obj(fields);
        };
        let child = extract_mir_safety(
            tcx,
            local,
            child_body,
            BodyFacts::collect(tcx, local, child_body),
            if child_is_coro { contract_docs } else { &[] },
            sysroot_cache,
            extern_contracts,
            child_is_coro,
            nested,
        );
        fields.push(("mir_safety", child));
        Json::obj(fields)
    };

    let closure_entries: Vec<Json> = closures
        .into_iter()
        .map(|local| extract_child(local, false, sysroot_cache))
        .collect();
    let coroutine_body_entries: Vec<Json> = coroutine_bodies
        .into_iter()
        .map(|local| extract_child(local, true, sysroot_cache))
        .collect();

    let mir_sha256 = safety_analysis::compute_mir_sha256(tcx, body);
    let sig_is_unsafe = matches!(
        tcx.def_kind(local_def_id),
        rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
    ) && tcx
        .fn_sig(local_def_id)
        .instantiate_identity()
        .skip_binder()
        .safety()
        .is_unsafe();
    let covariant_lifetime_erasure = if has_unsafe_block || sig_is_unsafe {
        safety_analysis::analyze_covariant_lifetime_erasure(tcx, local_def_id, body)
    } else {
        Json::Null
    };

    let mem_forget_paths = safety_analysis::analyze_mem_forget_paths(
        tcx,
        local_def_id,
        body,
        &reachable,
        &discharged_assert_blocks,
    );

    if !is_coroutine_body {
        invariant_exit_violations.extend(check_struct_invariants_on_exit(
            tcx,
            local_def_id,
            body,
            &reachable,
            &exit_states,
        ));
    }
    invariant_exit_violations.sort_unstable();
    invariant_exit_violations.dedup();

    let param_names: Vec<Json> = if matches!(
        tcx.def_kind(local_def_id),
        rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
    ) {
        tcx.fn_arg_idents(local_def_id)
            .iter()
            .enumerate()
            .map(|(idx, id_opt)| {
                let s = id_opt
                    .map(|id| id.name.to_string())
                    .unwrap_or_else(|| format!("arg{idx}"));
                Json::Str(s)
            })
            .collect()
    } else {
        Vec::new()
    };
    let is_public_api = !is_coroutine_body
        && matches!(
            tcx.def_kind(local_def_id),
            rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
        )
        && tcx.effective_visibilities(()).is_exported(local_def_id);

    let is_proc_macro_crate = tcx
        .crate_types()
        .iter()
        .any(|ct| matches!(ct, rustc_session::config::CrateType::ProcMacro));
    let proc_macro_audit = if is_proc_macro_crate && !is_coroutine_body {
        proc_macro_audit::audit_proc_macro_function(tcx, local_def_id)
    } else {
        Json::Null
    };

    let anti_masking_warnings = if !is_coroutine_body {
        safety_analysis::extract_anti_masking_warnings(tcx, body)
    } else {
        Vec::new()
    };
    let missing_error_source_fields = if !is_coroutine_body {
        safety_analysis::extract_missing_error_source_fields(tcx, local_def_id, body)
    } else {
        Vec::new()
    };

    let edges::Inventory {
        sites, calls: delegated_providers, drops: local_drop_callees,
        open: open_dispatch, unknown_drop: has_external_drop, box_cleanup: _,
    } = edges::collect(tcx, typing_env, body, &checked_calls, &call_boundaries);
    let mut fields = vec![
        ("interaction_sites", Json::Arr(sites)),
        ("has_unsafe_syntax", Json::Bool(has_unsafe_block)),
        (
            "has_unsafe_block",
            Json::Bool(has_unsafe_block && pin_calls.is_empty()),
        ),
        (
            "delegated_pin_calls",
            Json::Arr(pin_calls.into_values().collect()),
        ),
        ("is_public_api", Json::Bool(is_public_api)),
        ("param_names", Json::Arr(param_names)),
        ("call_sites", Json::Arr(call_sites)),
        ("proc_macro_audit", proc_macro_audit),
        (
            "anti_masking_warnings",
            Json::Arr(anti_masking_warnings.into_iter().map(Json::Str).collect()),
        ),
        (
            "missing_error_source_fields",
            Json::Arr(
                missing_error_source_fields
                    .into_iter()
                    .map(Json::Str)
                    .collect(),
            ),
        ),
        (
            "invariant_exit_violations",
            Json::Arr(invariant_exit_violations.into_iter().map(Json::Str).collect()),
        ),
        ("mir_sha256", Json::Str(mir_sha256)),
        ("covariant_lifetime_erasure", covariant_lifetime_erasure),
        ("mem_forget_paths", Json::Arr(mem_forget_paths)),
        ("has_uninhabited_param", Json::Bool(has_uninhabited_param)),
        ("block_count", Json::Uint(reachable.len() as u128)),
        ("finite_returns", if !is_coroutine_body && is_acyclic && !has_unsafe_block
            && has_normal_return && closure_entries.is_empty() && coroutine_body_entries.is_empty()
            && normal_drops.is_empty() && asserts.is_empty()
            && (termination_cfg.len() != reachable.len() || !termination_calls.is_empty()) {
            finite::extract(tcx, body).unwrap_or(Json::Null)
        } else { Json::Null }),
        ("termination_cfg", if termination_cfg.len() == reachable.len() {
            Json::obj(vec![
                ("blocks", Json::Arr(termination_cfg)),
                ("calls", Json::Arr(termination_calls)),
                ("guarded_subtractions", Json::Arr(termination_subtractions)),
            ])
        } else {
            Json::Null
        }),
        ("has_normal_return", Json::Bool(has_normal_return)),
        ("returns_never", Json::Bool(body.return_ty().is_never())),
        ("asserts", Json::Arr(asserts)),
        ("discharged_asserts", Json::Uint(discharged_asserts as u128)),
        (
            "coroutine_resume_guards",
            Json::Uint(coroutine_resume_guards as u128),
        ),
        (
            "non_exhaustive_unreachables",
            Json::Arr(non_exhaustive_unreachables),
        ),
        (
            "callees",
            Json::Arr(callees.into_iter().map(Json::Str).collect()),
        ),
        (
            "callee_qualified_names",
            Json::Arr(callee_qualified_names.into_iter().map(Json::Str).collect()),
        ),
        (
            "verified_sysroot_callees",
            Json::Arr(verified_sysroot_callees.into_iter().map(Json::Str).collect()),
        ),
        (
            "known_panicking_sysroot_callees",
            Json::Arr(
                known_panicking_sysroot_callees
                    .into_iter()
                    .map(Json::Str)
                    .collect(),
            ),
        ),
        (
            "verified_uninhabited_unwraps",
            Json::Arr(verified_uninhabited_unwraps.into_iter().map(Json::Str).collect()),
        ),
        ("extern_boundaries", {
            let mut entries = vec![
                ("enforced", Json::Bool(!extern_contracts.is_empty())),
                (
                    "matched",
                    Json::Arr(
                        matched_extern_boundaries
                            .into_iter()
                            .map(|(id, safety)| {
                                Json::obj(vec![
                                    ("id", Json::Str(id)),
                                    ("safety", Json::Str(safety)),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "undeclared",
                    Json::Arr(undeclared_extern_callees.into_iter().map(Json::Str).collect()),
                ),
                (
                    "may_panic_calls",
                    Json::Arr(may_panic_extern_callees.into_iter().map(Json::Str).collect()),
                ),
            ];
            if feature_target.is_some() {
                entries.push(("undeclared_sites", Json::Arr(undeclared_sites)));
            }
            Json::obj(entries)
        }),
        (
            "normal_drops",
            Json::Arr(normal_drops.into_iter().map(Json::Str).collect()),
        ),
        ("direct_contract", direct_contract_site(tcx, local_def_id)),
        ("provider_hash", Json::Str(origins::safety_provider(tcx, local_def_id.to_def_id()))),
        (
            "call_providers",
            Json::Obj(delegated_providers.iter()
                .map(|(def, provider)| (def.clone(), Json::Str(provider.clone())))
                .collect()),
        ),
        (
            "delegated_def_hashes",
            if open_dispatch {
                Json::Null
            } else {
                Json::Arr(delegated_providers.into_keys().map(Json::Str).collect())
            },
        ),
        (
            "drop_glue_info",
            Json::obj(vec![
                (
                    "drop_providers",
                    Json::Obj(local_drop_callees.iter()
                        .map(|(_, def, provider)| (def.clone(), Json::Str(provider.clone())))
                        .collect()),
                ),
                (
                    "local_drop_hashes",
                    Json::Arr(
                        local_drop_callees
                            .iter()
                            .map(|(_, hash, _)| Json::Str(hash.clone()))
                            .collect(),
                    ),
                ),
                (
                    "local_drops",
                    Json::Arr(
                        local_drop_callees
                            .into_iter()
                            .map(|(name, _, _)| Json::Str(name))
                            .collect(),
                    ),
                ),
                ("has_external_drop", Json::Bool(has_external_drop)),
            ]),
        ),
        ("is_acyclic", Json::Bool(is_acyclic)),
        (
            "builder_field_equalities",
            safety_analysis::extract_builder_field_equalities(tcx, body),
        ),
        (
            "functional_facts",
            safety_analysis::extract_functional_mir_facts(tcx, local_def_id, body, contract_docs),
        ),
        (
            "iterator_progress",
            safety_analysis::extract_iterator_progress_facts(tcx, local_def_id, body),
        ),
        (
            "loop_progress",
            safety_analysis::extract_loop_progress_facts(tcx, body),
        ),
        ("inline_asm_blocks", Json::Arr(inline_asm_blocks)),
        ("other_terminators", Json::Arr(other_terminators)),
        ("closures", Json::Arr(closure_entries)),
        ("coroutine_bodies", Json::Arr(coroutine_body_entries)),
    ];
    if !is_coroutine_body && !has_unsafe_block && !sig_is_unsafe {
        if is_acyclic && has_normal_return {
            if let Some(registration) = waker::capture(tcx, body, &reachable) {
                fields.push(("waker_registration", registration));
            }
        }
        if let Some(resolution) = waker::resolution::capture(tcx, body, &reachable) {
            fields.push(("waker_resolution", resolution));
        }
    }
    if is_coroutine_body && !has_unsafe_block {
        if let Some((protocol, origins)) = await_protocol::get(local_def_id) {
            fields.push(("await_protocol", protocol));
            if let Some(sites) = origins {
                fields.push(("poll_origins", sites));
            }
        }
    }
    let poll = if let Some((state, machine)) = poll_state::capture(tcx, body) {
        fields.push(("poll_enum", Json::Str(coverage::id(tcx, state))));
        Some(("poll_state", machine))
    } else if let Some(forward) = poll_forward::capture(tcx, body) {
        Some(("poll_forward", forward))
    } else if is_acyclic && !is_coroutine_body && !has_unsafe_block {
        poll_factory::capture(tcx, body, &reachable).map(|p| ("poll_factory", p))
    } else {
        None
    };
    if let Some(poll) = poll {
        if poll.0 != "poll_factory" && poll_instances::enabled() {
            fields.push(("poll_origins", poll_instances::origins(tcx, body, false)));
        }
        // Check the specialized transfer graph against the independent
        // all-successor traversal used by the ordinary safety analysis.
        let cfg = body.basic_blocks.indices().filter(|bb| reachable.contains(bb))
            .map(|bb| Json::Arr(std::iter::once(bb)
                .chain(body.basic_blocks[bb].terminator().successors()
                    .filter(|next| !body.basic_blocks[*next].is_cleanup))
                .map(|b| Json::Uint(b.index() as u128)).collect()))
            .collect();
        fields.push(("poll_cfg", Json::Arr(cfg)));
        fields.push(poll);
    }
    if !is_coroutine_body && env::var_os("CPP_CONTRACTS_RUST_MEMORY").is_some() {
        fields.push(("memory_trace", memory::capture(tcx, local_def_id, body).unwrap_or(Json::Null)));
    }
    Json::obj(fields)
}

/// A proc macro produces the metadata attribute. Preserve the site of that
/// invocation inside a macro definition, before recursively remapping to
/// outer invocations. Multiple expansions count once.
#[allow(deprecated)]
fn direct_contract_site(tcx: TyCtxt<'_>, local_def_id: LocalDefId) -> Json {
    tcx.get_all_attrs(local_def_id)
        .iter()
        .find_map(|a| {
            if !a.doc_str()?.as_str().starts_with("cpp-contracts:") {
                return None;
            }
            let invocation = a.span().ctxt().outer_expn_data().call_site;
            (!invocation.is_dummy()).then(|| original_span_to_json(tcx, invocation))
        })
        .unwrap_or(Json::Null)
}

fn extract_doc_contracts(
    tcx: TyCtxt<'_>,
    local_def_id: LocalDefId,
    trait_contracts: &safety_analysis::TraitContractTable,
) -> Vec<String> {
    safety_analysis::extract_doc_contracts_with_traits(tcx, local_def_id, trait_contracts)
}

// A parameter can be flattened only when its accessed scalar state is captured
// explicitly. Unprojected fields on borrowed structs remain framed and fail
// closed if accessed; owned structs require every field to be projected.
struct Projection<'tcx> {
    shared: bool,
    record: bool,
    fields: Vec<(String, Ty<'tcx>)>,
    variants: Vec<(u128, String, Option<usize>)>,
    field_slots: Vec<Option<usize>>,
    nested_fields: HashMap<(usize, usize), usize>,
    tagged_fields: HashMap<Vec<usize>, TaggedFieldSlots>,
    slice_len_slots: HashMap<usize, usize>,
    vec_len_slots: HashMap<Vec<usize>, usize>,
    field_variants: HashMap<usize, (Ty<'tcx>, Vec<(u128, String)>)>,
}

fn projectable_scalar_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    allow_nonzero: bool,
) -> Option<Ty<'tcx>> {
    if matches!(ty.kind(), TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_)) {
        return Some(ty);
    }
    if allow_nonzero && nonzero_scalar(tcx, ty).is_some() {
        return Some(ty);
    }
    if enum_output(tcx, ty).is_some() {
        return Some(ty);
    }
    if let Some(inner) = scalar_newtype_inner(tcx, ty) {
        return Some(inner);
    }
    None
}

fn projected_inputs<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: rustc_hir::def_id::DefId,
    ty: Ty<'tcx>,
    name: &str,
    generic_record: bool,
) -> Option<Projection<'tcx>> {
    let (shared, is_mut_ref, inner) = match ty.kind() {
        TyKind::Ref(_, pointee, mutability) if !mutability.is_mut() => (true, false, *pointee),
        TyKind::Ref(_, pointee, _) if matches!(pointee.kind(), TyKind::Adt(def, _) if def.is_struct()) => {
            (false, true, *pointee)
        }
        _ => (false, false, ty),
    };
    let typing_env = ty::TypingEnv::post_analysis(tcx, def_id);
    match inner.kind() {
        TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_) if shared => Some(Projection {
            shared,
            record: false,
            fields: vec![(name.into(), inner)],
            variants: vec![],
            field_slots: vec![Some(0)],
            nested_fields: HashMap::new(),
            tagged_fields: HashMap::new(),
            slice_len_slots: HashMap::new(),
            vec_len_slots: HashMap::new(),
            field_variants: HashMap::new(),
        }),
        TyKind::Array(element, count) if matches!(element.kind(), TyKind::Int(_) | TyKind::Uint(_)) => {
            let length = count.try_to_target_usize(tcx)?;
            // A flat proof binds one argument per element and expands dynamic
            // indices into a chain of conditionals. Bound the expansion.
            if !(1..=64).contains(&length) { return None; }
            let fields: Vec<_> = (0..length).map(|i| (format!("{name}[{i}]"), *element)).collect();
            let field_slots = (0..fields.len()).map(Some).collect();
            Some(Projection {
                shared,
                record: false,
                fields,
                variants: vec![],
                field_slots,
                nested_fields: HashMap::new(),
                tagged_fields: HashMap::new(),
                slice_len_slots: HashMap::new(),
                vec_len_slots: HashMap::new(),
                field_variants: HashMap::new(),
            })
        }
        // Any monomorphic enum (local or external, contiguous or explicit repr
        // discriminants): shared borrows may also carry non-scalar variants as
        // tag-only arms while binding 1-scalar-field variants; owned enums
        // require every variant payload to be scalar/empty and non-dropping.
        TyKind::Adt(def, args)
            if def.is_enum()
                && (shared || !def.has_dtor(tcx))
                && matches!(inner.discriminant_ty(tcx).kind(), TyKind::Uint(_) | TyKind::Int(_)) =>
        {
            if def.variants().is_empty() {
                return None;
            }
            let mut fields = vec![(format!("{name}.tag"), inner.discriminant_ty(tcx))];
            let mut variants = Vec::new();
            let mut used_names = HashSet::new();
            used_names.insert(format!("{name}.tag"));
            for (index, variant) in def.variants().iter_enumerated() {
                let bits = def.discriminant_for_variant(tcx, index).val;
                if variant.fields.iter().any(|f| {
                    let raw_fty = f.ty(tcx, args);
                    let Ok(fty) = tcx.try_normalize_erasing_regions(typing_env, raw_fty) else {
                        return true;
                    };
                    if fty.has_non_region_param()
                        || fty.has_aliases()
                        || fty.has_escaping_bound_vars()
                    {
                        ty_is_trivially_uninhabited(tcx, fty)
                    } else {
                        !fty.is_opsem_inhabited(tcx, typing_env)
                    }
                }) {
                    return None;
                }
                let binding = match variant.fields.len() {
                    0 => None,
                    1 if variant.name.as_str() != "tag" => {
                        let payload = variant.fields.iter().next()?.ty(tcx, args).skip_norm_wip();
                        if let Some(scalar_ty) = projectable_scalar_field(tcx, payload, shared) {
                            let fname = format!("{name}.{}", variant.name);
                            if used_names.insert(fname.clone()) {
                                let binding = fields.len();
                                fields.push((fname, scalar_ty));
                                Some(binding)
                            } else if shared {
                                None
                            } else {
                                return None;
                            }
                        } else if shared {
                            None
                        } else {
                            return None;
                        }
                    }
                    _ if shared => None,
                    _ => return None,
                };
                variants.push((bits, variant.name.to_string(), binding));
            }
            let field_slots = (0..fields.len()).map(Some).collect();
            Some(Projection {
                shared,
                record: false,
                fields,
                variants,
                field_slots,
                nested_fields: HashMap::new(),
                tagged_fields: HashMap::new(),
                slice_len_slots: HashMap::new(),
                vec_len_slots: HashMap::new(),
                field_variants: HashMap::new(),
            })
        }
        TyKind::Adt(def, args) if def.is_struct() && (shared || is_mut_ref || !def.has_dtor(tcx)) => {
            let mut fields = Vec::new();
            let mut field_slots = Vec::new();
            let mut nested_fields = HashMap::new();
            let mut tagged_fields = HashMap::new();
            let mut slice_len_slots = HashMap::new();
            let mut vec_len_slots = HashMap::new();
            let mut field_variants = HashMap::new();
            let mut all_projected = true;
            let project_tagged = |prefix: String,
                                  field_ty: Ty<'tcx>,
                                  info: TaggedEnumInfo<'tcx>,
                                  key: Vec<usize>,
                                  fields: &mut Vec<(String, Ty<'tcx>)>,
                                  tagged_fields: &mut HashMap<Vec<usize>, TaggedFieldSlots>,
                                  field_variants: &mut HashMap<usize, (Ty<'tcx>, Vec<(u128, String)>)>| {
                let tag_slot = fields.len();
                fields.push((format!("{prefix}.tag"), info.discr_ty));
                let fv: Vec<(u128, String)> = info
                    .variants
                    .iter()
                    .map(|(bits, vname, _)| (*bits, vname.clone()))
                    .collect();
                field_variants.insert(tag_slot, (field_ty, fv));
                let discriminants = info.variants.iter().map(|(b, _, _)| *b).collect();
                let mut payload_slots = Vec::new();
                let mut payload_by_variant = Vec::new();
                for (_, vname, pty_opt) in info.variants {
                    if let Some(pty) = pty_opt {
                        let slot = fields.len();
                        fields.push((format!("{prefix}.{vname}"), pty));
                        let pi = payload_slots.len();
                        payload_slots.push((vname, slot));
                        payload_by_variant.push(Some(pi));
                    } else {
                        payload_by_variant.push(None);
                    }
                }
                tagged_fields.insert(
                    key,
                    TaggedFieldSlots {
                        tag_slot,
                        discriminants,
                        payload_slots,
                        payload_by_variant,
                    },
                );
            };
            for (f_idx, field) in def.non_enum_variant().fields.iter().enumerate() {
                let field_ty = field.ty(tcx, args).skip_norm_wip();
                if let Some(scalar_ty) = projectable_scalar_field(tcx, field_ty, shared) {
                    let slot = fields.len();
                    fields.push((format!("{name}.{}", field.name), scalar_ty));
                    field_slots.push(Some(slot));
                } else if generic_record
                    && matches!(field_ty.kind(), TyKind::Ref(_, _, mode) if !mode.is_mut())
                {
                    // No symbol is allocated for the borrow. Every read of
                    // this slot fails during projection lowering.
                    field_slots.push(None);
                } else if shared && is_shared_slice(field_ty) {
                    // A shared slice exposes metadata only. No element, pointer,
                    // or whole-field expression can be read through this slot.
                    slice_len_slots.insert(f_idx, fields.len());
                    fields.push((format!("{name}.{}.len", field.name), tcx.types.usize));
                    field_slots.push(None);
                    all_projected = false;
                } else if (shared || is_mut_ref) && tagged_scalar_enum_info(tcx, field_ty).is_some() {
                    let info = tagged_scalar_enum_info(tcx, field_ty).unwrap();
                    field_slots.push(None);
                    all_projected = false;
                    project_tagged(
                        format!("{name}.{}", field.name),
                        field_ty,
                        info,
                        vec![f_idx],
                        &mut fields,
                        &mut tagged_fields,
                        &mut field_variants,
                    );
                } else if (shared || is_mut_ref)
                    && matches!(field_ty.kind(), TyKind::Adt(sub_def, _) if sub_def.is_struct())
                {
                    // Project 1-level nested scalar & tagged-enum fields of borrowed structs.
                    let TyKind::Adt(sub_def, sub_args) = field_ty.kind() else { unreachable!() };
                    let is_vec = tcx.is_diagnostic_item(rustc_span::sym::Vec, sub_def.did());
                    field_slots.push(None);
                    all_projected = false;
                    for (sub_idx, sub_field) in sub_def.non_enum_variant().fields.iter().enumerate() {
                        let sub_ty = sub_field.ty(tcx, sub_args).skip_norm_wip();
                        if let Some(scalar_ty) = projectable_scalar_field(tcx, sub_ty, shared) {
                            let slot = fields.len();
                            fields.push((format!("{name}.{}.{}", field.name, sub_field.name), scalar_ty));
                            nested_fields.insert((f_idx, sub_idx), slot);
                            if is_vec && sub_field.name.as_str() == "len" {
                                vec_len_slots.insert(vec![f_idx], slot);
                            }
                        } else if let Some(info) = tagged_scalar_enum_info(tcx, sub_ty) {
                            project_tagged(
                                format!("{name}.{}.{}", field.name, sub_field.name),
                                sub_ty,
                                info,
                                vec![f_idx, sub_idx],
                                &mut fields,
                                &mut tagged_fields,
                                &mut field_variants,
                            );
                        }
                    }
                } else {
                    field_slots.push(None);
                    all_projected = false;
                }
            }
            if fields.is_empty() || (!shared && !is_mut_ref && !all_projected) {
                return None;
            }
            Some(Projection {
                shared,
                record: true,
                fields,
                variants: vec![],
                field_slots,
                nested_fields,
                tagged_fields,
                slice_len_slots,
                vec_len_slots,
                field_variants,
            })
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
                    if c.const_.ty() == tcx.types.usize
                        && !c.const_.has_non_region_param()
                        && !c.const_.has_aliases()
                    {
                        if let Some(i) = c.const_.try_eval_bits(tcx, body.typing_env(tcx)) {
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

/// Reading scalar fields of an owned record is independent of the referents
/// of its shared borrows. No callbacks, drop glue or generic arithmetic is
/// allowed. The normal MIR lowerer rejects reads of unprojected fields and
/// constants which cannot be evaluated without a substitution.
fn generic_record_input<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> bool {
    if body.arg_count != 1
        || !matches!(body.return_ty().kind(), TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_))
        || !body.basic_blocks.iter().all(|bb| scalar_calls::unsigned_saturating_sub(tcx, body, &bb.terminator().kind)
            || matches!(bb.terminator().kind,
            TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Return | TerminatorKind::Assert { .. }
            | TerminatorKind::Unreachable))
    {
        return false;
    }
    let TyKind::Adt(def, args) = body.local_decls[Local::from_usize(1)].ty.kind() else {
        return false;
    };
    if !def.is_struct() || def.has_dtor(tcx) {
        return false;
    }
    let mut scalar = false;
    for field in &def.non_enum_variant().fields {
        match field.ty(tcx, args).skip_norm_wip().kind() {
            TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_) => scalar = true,
            TyKind::Ref(_, _, mode) if !mode.is_mut() => {}
            _ => return false,
        }
    }
    scalar
}

fn extract_function<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    trait_contracts: &safety_analysis::TraitContractTable,
    sysroot_cache: &mut HashMap<rustc_span::def_id::DefId, safety_analysis::SysrootCalleeClass>,
    extern_contracts: &safety_analysis::ExternContractTable,
    nested: &NestedBodies,
) -> Option<Json> {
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
    let contracts = extract_doc_contracts(tcx, local_def_id, trait_contracts);
    let exits = env::var("CPP_CONTRACTS_RUST_EXIT_ROOTS")
        .is_ok_and(|names| names.lines().any(|name| name == qualified_name));

    let is_generic = has_type_or_const_generics(tcx, def_id);
    let is_async = tcx.asyncness(def_id).is_async();

    let sig = tcx.fn_sig(def_id).instantiate_identity().skip_binder();
    let is_unsafe = sig.safety() == Safety::Unsafe;
    let arg_idents = tcx.fn_arg_idents(def_id);

    let body = tcx.mir_drops_elaborated_and_const_checked(local_def_id).borrow();
    let generic_record = is_generic && generic_record_input(tcx, &body);
    // Discover candidates from the compiler's types, including the byte
    // buffer projections used by the preservation extractor.
    let byte_slice = |ty: Ty<'tcx>, mutable: bool| {
        matches!(ty.kind(), TyKind::Ref(_, inner, mode)
            if mode.is_mut() == mutable && matches!(inner.kind(), TyKind::Slice(elem) if *elem == tcx.types.u8))
    };
    let byte_cursor = |ty: Ty<'tcx>| {
        matches!(ty.kind(), TyKind::Ref(_, inner, mode)
            if mode.is_mut() && matches!(inner.kind(), TyKind::Tuple(fields)
                if fields.len() == 2 && byte_slice(fields[0], true) && fields[1] == tcx.types.usize))
    };
    // Unsupported bodies and absent instances remain in the inventory.
    let preserve = env::var_os("CPP_CONTRACTS_RUST_CODEGEN").is_some()
        && !is_generic
        && !is_async
        && !is_unsafe
        && (lowering::object_abi(tcx, &body).is_some()
            || sig
                .inputs_and_output
                .iter()
                .all(|ty| matches!(ty.kind(), TyKind::Bool | TyKind::Int(_) | TyKind::Uint(_)))
            || sig.inputs().first().is_some_and(|ty| {
                byte_cursor(*ty) || byte_slice(*ty, false) || lowering::word_pair(tcx, *ty)
            }));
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
        if (!is_generic || generic_record) && !name.is_empty() {
            let mut observations = None;
            let shape = match ty.kind() {
                _ if preserve && idx == 0 && byte_cursor(*ty) => Some(Projection {
                    shared: false,
                    record: true,
                    variants: vec![],
                    fields: vec![
                        (format!("{name}.cap"), tcx.types.usize),
                        (format!("{name}.len"), tcx.types.usize),
                        (format!("{name}.byte"), tcx.types.u8),
                    ],
                    field_slots: vec![Some(0), Some(1), Some(2)],
                    nested_fields: HashMap::new(),
                    tagged_fields: HashMap::new(),
                    slice_len_slots: HashMap::new(),
                    vec_len_slots: HashMap::new(),
                    field_variants: HashMap::new(),
                }),
                _ if preserve && idx == 0 && byte_slice(*ty, false) => Some(Projection {
                    shared: true,
                    record: true,
                    variants: vec![],
                    fields: vec![
                        (format!("{name}.len"), tcx.types.usize),
                        (format!("{name}.byte"), tcx.types.u8),
                    ],
                    field_slots: vec![Some(0), Some(1)],
                    nested_fields: HashMap::new(),
                    tagged_fields: HashMap::new(),
                    slice_len_slots: HashMap::new(),
                    vec_len_slots: HashMap::new(),
                    field_variants: HashMap::new(),
                }),
                TyKind::Ref(_, inner, mode)
                    if !mode.is_mut()
                        && matches!(inner.kind(),
                    TyKind::Slice(element) if *element == tcx.types.u8) =>
                {
                    let offsets = slice_offsets(tcx, &body);
                    let mut fields = vec![(format!("{name}.len"), tcx.types.usize)];
                    fields.extend(offsets.iter().map(|i| (format!("{name}[{i}]"), tcx.types.u8)));
                    let field_slots = (0..fields.len()).map(Some).collect();
                    observations = Some(offsets);
                    Some(Projection {
                        shared: true,
                        record: false,
                        fields,
                        variants: vec![],
                        field_slots,
                        nested_fields: HashMap::new(),
                        tagged_fields: HashMap::new(),
                        slice_len_slots: HashMap::new(),
                        vec_len_slots: HashMap::new(),
                        field_variants: HashMap::new(),
                    })
                }
                _ => projected_inputs(tcx, def_id, *ty, &name, generic_record),
            };
            if let Some(Projection {
                shared,
                record,
                fields,
                variants,
                field_slots,
                nested_fields,
                tagged_fields,
                slice_len_slots,
                vec_len_slots,
                field_variants,
            }) = shape {
                let mut values = Vec::new();
                let mut bindings = Vec::new();
                let mut exclusive = Vec::new();
                for (index, (field, field_ty)) in fields.into_iter().enumerate() {
                    let pid = format!("p{idx}_{index}");
                    if matches!(ty.kind(), TyKind::Ref(_, _, mode) if mode.is_mut()) {
                        exclusive.push(pid.clone());
                        mutable.push(Json::Str(pid.clone()));
                    }
                    let nonzero = nonzero_scalar(tcx, field_ty);
                    let enum_def = enum_output(tcx, field_ty);
                    let field_type = if enum_def.is_some() {
                        ty_to_json(tcx, field_ty.discriminant_ty(tcx))
                    } else {
                        ty_to_json(tcx, nonzero.unwrap_or(field_ty))
                    };
                    let mut b_entries = vec![
                        ("nonzero", Json::Bool(nonzero.is_some())),
                        ("parameter", Json::Str(pid.clone())),
                        ("name", Json::Str(field.clone())),
                        ("index", Json::Uint(index as u128)),
                        ("type", field_type.clone()),
                    ];
                    if let Some(def) = enum_def {
                        let fv: Vec<Json> = def
                            .variants()
                            .iter_enumerated()
                            .map(|(v_idx, v)| {
                                Json::obj(vec![
                                    ("name", Json::Str(v.name.to_string())),
                                    ("tag", discriminant_json(tcx, field_ty, def.discriminant_for_variant(tcx, v_idx).val)),
                                ])
                            })
                            .collect();
                        b_entries.push(("variants", Json::Arr(fv)));
                    } else if let Some((enum_ty, fvs)) = field_variants.get(&index) {
                        let fv: Vec<Json> = fvs
                            .iter()
                            .map(|(bits, vname)| {
                                Json::obj(vec![
                                    ("name", Json::Str(vname.clone())),
                                    ("tag", discriminant_json(tcx, *enum_ty, *bits)),
                                ])
                            })
                            .collect();
                        b_entries.push(("variants", Json::Arr(fv)));
                    }
                    bindings.push(Json::obj(b_entries));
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
                let projected_ty = match ty.kind() {
                    TyKind::Ref(_, inner, _) => *inner,
                    _ => *ty,
                };
                let variant_map = variants.iter().map(|(bits, name, binding)| {
                    Json::obj(vec![
                        ("tag", discriminant_json(tcx, projected_ty, *bits)),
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
                let input = if let Some(offsets) = observations {
                    let length = values[0].clone();
                    let bytes = offsets.into_iter().zip(values.into_iter().skip(1)).collect();
                    SymVal::ByteSlice { length, bytes }
                } else if matches!(projected_ty.kind(), TyKind::Array(..)) {
                    SymVal::Array { shared, elements: values }
                } else if variants.is_empty() {
                    SymVal::Projected {
                        shared,
                        record,
                        exclusive,
                        values,
                        field_slots,
                        nested_fields,
                        tagged_fields,
                        slice_len_slots,
                        vec_len_slots,
                    }
                } else {
                    let discriminants = variants.iter().map(|(bits, _, _)| *bits).collect();
                    let payloads = variants.into_iter().map(|(_, _, i)| i.map(|n| values[n].clone())).collect();
                    SymVal::Enum {
                        shared,
                        tag: values[0].clone(),
                        discriminants,
                        payloads,
                        active: None,
                    }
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
    // The declared signature can still contain an associated type such
    // as Self::Error. Use the same concrete return place as MIR lowering
    // when exporting the discriminant and payload types.
    let output = body.return_ty();
    let ret_ty_json = output_type(tcx, output);
    let result_variants = if let Some(def) = enum_output(tcx, output) {
        Json::Arr(def.variants().iter_enumerated().map(|(index, variant)| Json::obj(vec![
            ("name", Json::Str(variant.name.to_string())),
            ("tag", discriminant_json(tcx, output, def.discriminant_for_variant(tcx, index).val)),
        ])).collect())
    } else if let Some(info) = tagged_scalar_enum_info(tcx, output) {
        Json::Arr(info.variants.iter().map(|(bits, name, payload_ty)| {
            let pt = match payload_ty {
                Some(pty) => output_type(tcx, nonzero_scalar(tcx, *pty).unwrap_or(*pty)),
                None => Json::Null,
            };
            Json::obj(vec![
                ("name", Json::Str(name.clone())),
                ("tag", discriminant_json(tcx, output, *bits)),
                ("payload_type", pt),
            ])
        }).collect())
    } else if let Some(fields) = scalar_struct_output(tcx, output) {
        Json::Arr(fields.into_iter().enumerate().map(|(idx, (fname, fty))| {
            let pt = output_type(tcx, nonzero_scalar(tcx, fty).unwrap_or(fty));
            Json::obj(vec![
                ("name", Json::Str(fname)),
                ("tag", Json::Uint(idx as u128)),
                ("payload_type", pt),
            ])
        }).collect())
    } else {
        Json::Null
    };

    let mut extraction_status = "extracted";
    let mut unsupported_reason: Option<String> = None;
    let mut body_json = Json::Null;
    let mut unrolled = 0;
    let mut induction = Json::Null;
    // Record direct call edges even when scalar lowering refuses the signature.
    // An async constructor alone does not describe calls in the future's poll body.
    let mut deps_json = collect_all_callees(tcx, &body);

    let facts = BodyFacts::collect(tcx, local_def_id, &body);
    if is_async {
        extraction_status = "unsupported";
        unsupported_reason = Some("async functions are outside the scalar fragment".into());
    } else if is_unsafe {
        extraction_status = "unsupported";
        unsupported_reason = Some("unsafe functions are outside the scalar fragment".into());
    } else if is_generic && (atomic_word.is_some()
        || (!(generic_record && projections.len() == 1) && !scalar_calls::constant_result(&body)))
    {
        extraction_status = "unsupported";
        unsupported_reason = Some("generic functions are outside the monomorphic scalar fragment".into());
    } else if facts.has_uninhabited_param {
        extraction_status = "unsupported";
        unsupported_reason = Some("uninhabited parameter types are verified via structural vacuous totality".into());
    } else {
        if facts.has_unsafe_block {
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
                        ("id", Json::Str(String::new())),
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
        ("source_text", tcx.sess.source_map().span_to_snippet(effective_source_span(span)).map_or(Json::Null, Json::Str)),
        ("contract_docs", Json::Arr(contracts.iter().cloned().map(Json::Str).collect())),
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
        ("preservation", if preserve && !is_unsafe && !is_generic && !is_async && !facts.has_unsafe_block {
            Json::obj(vec![
                ("source", preservation::capture(tcx, local_def_id).unwrap_or(Json::Null)),
                (
                    "mir",
                    lowering::stage(tcx, &body, MIR_STAGE, lowering::graph_mode())
                        .unwrap_or(Json::Null),
                ),
            ])
        } else {
            Json::Null
        }),
        ("exits", if exits && !is_unsafe && !is_generic && !is_async && !facts.has_unsafe_block {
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
        (
            "mir_safety",
            extract_mir_safety(
                tcx,
                local_def_id,
                &body,
                facts,
                &contracts,
                sysroot_cache,
                extern_contracts,
                false,
                nested,
            ),
        ),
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
        // rustc's default callbacks enable this tracked option. An extraction
        // must yield the same crate hash as a normal Cargo dependency build.
        config.opts.trimmed_def_paths = true;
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
        // Evidence uses full paths regardless of diagnostic preferences.
        rustc_middle::ty::print::with_no_trimmed_paths!(self.extract(tcx))
    }
}

impl ExtractCallbacks {
    fn extract(&mut self, tcx: TyCtxt<'_>) -> Compilation {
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
                    let raw_path = local_path.to_string_lossy();
                    if self.coverage {
                        source_files.push(raw_path.into_owned());
                    } else {
                        source_files.push(normalize_source_file_path(&raw_path));
                    }
                }
            }
        }
        source_files.sort();
        source_files.dedup();

        let mut inventory = None;
        let (field, records) = if self.coverage {
            ("coverage", coverage::collect(tcx))
        } else {
            let trait_contracts = safety_analysis::TraitContractTable::collect(tcx);
            let extern_contracts = safety_analysis::ExternContractTable::collect(tcx);
            let mut sysroot_cache: HashMap<
                rustc_span::def_id::DefId,
                safety_analysis::SysrootCalleeClass,
            > = HashMap::new();
            let nested = nested_bodies(tcx);
            let mut coroutines = suspension::collect(tcx);
            let mut functions = Vec::new();
            let mut selected = Vec::new();
            let entry = env::var_os("CPP_CONTRACTS_RUST_LINK").and_then(|_| tcx.entry_fn(()));
            let mut entry_index = None;
            for local_def_id in tcx.hir_body_owners() {
                if let Some(mut fn_json) = extract_function(
                    tcx,
                    local_def_id,
                    &trait_contracts,
                    &mut sysroot_cache,
                    &extern_contracts,
                    &nested,
                ) {
                    if entry.is_some_and(|(id, _)| id == local_def_id.to_def_id()) {
                        entry_index = Some((local_def_id, functions.len()));
                    }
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
            if env::var_os("CPP_CONTRACTS_RUST_CHECK_MIR").is_some() {
                inventory = Some(mir_inventory::collect(tcx));
            } else if env::var_os("CPP_CONTRACTS_RUST_CODEGEN").is_some() {
                lowering::capture(tcx, selected, &mut functions);
            }
            // The binary entry comes from rustc, even if no scalar rule
            // applies to its signature. Read optimized scopes only after
            // every post-drop MIR body has been captured.
            if let Some((id, index)) = entry_index {
                if let Json::Obj(fields) = &mut functions[index] {
                    let slot = fields.entry("preservation".into()).or_insert(Json::Null);
                    if !matches!(slot, Json::Obj(_)) {
                        *slot = Json::Obj(Default::default());
                    }
                    if let Json::Obj(pair) = slot {
                        let origins = tcx.optimized_mir(id).source_scopes.iter()
                            .filter_map(|scope| {
                                let (callee, _) = scope.inlined?;
                                Some(Json::Str(coverage::id(tcx, callee.def_id())))
                            })
                            .collect();
                        pair.insert("linked_entry".into(), Json::Arr(origins));
                    }
                }
            }
            if poll_instances::enabled() {
                poll_instances::attach(tcx, &mut functions);
            }
            ("functions", Json::Arr(functions))
        };

        let proc_macros = if !self.coverage
            && tcx
                .crate_types()
                .iter()
                .any(|ct| matches!(ct, rustc_session::config::CrateType::ProcMacro))
        {
            proc_macro_audit::collect_exported_proc_macros(tcx)
        } else {
            Vec::new()
        };

        let missing_error_sources = if !self.coverage {
            safety_analysis::collect_defaulted_error_source_omissions(tcx)
        } else {
            Vec::new()
        };

        let mut payload_fields = vec![
            ("schema_version", Json::Int(1)),
            ("kind", Json::Str("rust-mir-extraction".into())),
            ("driver_version", Json::Str(DRIVER_VERSION.into())),
            ("mir_stage", Json::Str(MIR_STAGE.into())),
            ("nonce", Json::Str(self.nonce.clone())),
            ("crate_name", Json::Str(crate_name)),
            ("target_triple", Json::Str(target_triple)),
            ("opt_level", Json::Str(opt_level)),
            ("proc_macros", Json::Arr(proc_macros)),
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
        ];
        if !self.coverage && env::var_os("CPP_CONTRACTS_RUST_VERIFY_DEPS").is_some() {
            // Compiler-loaded providers include indirect dependencies. Cargo
            // can also build unused and host crates with the requested name.
            let mut providers: Vec<_> = tcx.crates(()).iter().map(|&krate| {
                (tcx.crate_name(krate).to_string(), tcx.crate_hash(krate).to_string())
            }).collect();
            providers.sort();
            payload_fields.push(("resolved_providers", Json::Arr(providers.into_iter().map(|(name, hash)| {
                Json::Arr(vec![Json::Str(name), Json::Str(hash)])
            }).collect())));
        }
        let verify_inventory = env::var_os("CPP_CONTRACTS_RUST_VERIFY_INVENTORY").is_some();
        if !self.coverage && (verify_inventory || env::var_os("CPP_CONTRACTS_RUST_LIBRARY_UNITS").is_some()) {
            payload_fields.push(("compiler_items", compiler_items::collect(tcx)));
        }
        if let Some(inventory) = inventory {
            payload_fields.push(("mir_inventory", inventory));
        }
        if !self.coverage && env::var_os("CPP_CONTRACTS_RUST_SPECIALIZATIONS").is_some() {
            payload_fields.push(("specializations", dispatch::inventory(tcx)));
        }
        if !self.coverage && verify_inventory {
            payload_fields.push(("definition_ids", coverage::definition_ids(tcx)));
        }
        if !self.coverage && env::var_os("CPP_CONTRACTS_RUST_VERIFY_INSTANCES").is_some() {
            payload_fields.push(("instance_ids", coverage::instance_ids(tcx)));
        }
        if !self.coverage && env::var_os("CPP_CONTRACTS_RUST_LLVM").is_some() {
            payload_fields.push(("codegen_outputs", lowering::outputs(tcx)));
            payload_fields.push(("codegen_instances", lowering::instances(tcx)));
        }
        if !missing_error_sources.is_empty() {
            payload_fields.push(("missing_error_sources", Json::Arr(missing_error_sources)));
        }
        let payload = Json::obj(payload_fields);

        if let Some(parent) = self.out_path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let tmp = self.out_path.with_extension("json.tmp");
        let written = fs::File::create(&tmp).and_then(|file| payload.write_receipt(file));
        if let Err(err) = written {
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

// A build script may invoke the wrapper to check a compiler feature.
// Its scratch metadata has no Cargo unit identity, even if the script
// uses the actual dependency's crate name. Requiring a receipt here can
// change the build script's cfg decision and thus the code under test.
fn is_build_script_probe(args: &[String], out_dir: &std::path::Path) -> bool {
    let Some(output) = find_arg_value(args, "--out-dir") else {
        return false;
    };
    let Some(emit) = find_arg_value(args, "--emit") else {
        return false;
    };
    let output = std::path::Path::new(output);
    out_dir.is_absolute()
        && output.starts_with(out_dir)
        && !output.components().any(|c| c == std::path::Component::ParentDir)
        && !args.iter().any(|arg| arg.contains("metadata="))
        && emit.split(',').any(|e| e == "metadata")
        && emit.split(',').all(|e| matches!(e, "dep-info" | "metadata"))
}

#[test]
fn cargo_units_and_other_outputs_are_not_scratch_probes() {
    let root = std::env::temp_dir();
    let args = vec![
        "--emit=metadata".to_string(),
        "--out-dir".to_string(),
        root.join("check").display().to_string(),
    ];
    assert!(is_build_script_probe(&args, &root));
    assert!(!is_build_script_probe(&args, &root.join("unrelated")));
    for extra in ["metadata=bade", "-Cmetadata=bade", "--codegen=metadata=bade"] {
        let mut cargo = args.clone();
        cargo.push(extra.to_string());
        assert!(!is_build_script_probe(&cargo, &root));
    }
    let mut outside = args.clone();
    outside[2] = root.join("../sibling").display().to_string();
    assert!(!is_build_script_probe(&outside, &root));
    let mut linked = args;
    linked[0] = "--emit=metadata,link".to_string();
    assert!(!is_build_script_probe(&linked, &root));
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
    let verify_deps = env::var("CPP_CONTRACTS_RUST_VERIFY_DEPS").ok();
    let verify_deps_dir = env::var("CPP_CONTRACTS_RUST_VERIFY_DEPS_DIR").ok();
    let is_primary = env::var("CARGO_PRIMARY_PACKAGE").ok().as_deref() == Some("1");
    let nonce = env::var("CPP_CONTRACTS_RUST_EXTRACT_NONCE").unwrap_or_default();

    let coverage = env::var_os("CPP_CONTRACTS_RUST_COVERAGE").is_some();
    let joint = env::var_os("CPP_CONTRACTS_RUST_LIBRARY_UNITS").is_some();
    // A primary package can have an example named after one of its
    // dependencies. Multiplex output files without selecting dependencies.
    let primary_units = env::var_os("CPP_CONTRACTS_RUST_PRIMARY_UNITS").is_some();
    let crate_type = find_arg_value(rustc_args, "--crate-type").unwrap_or("");
    let crate_name = find_arg_value(rustc_args, "--crate-name").unwrap_or("");
    let requested_package = verify_deps.as_deref().and_then(|list| {
        list.split(',').find(|dep| !dep.is_empty() && dep.replace('-', "_") == crate_name)
    });
    let is_verified_dep = !is_primary && !coverage && requested_package.is_some();

    if out_env.is_none()
        || is_probe_invocation(rustc_args)
        || env::var_os("OUT_DIR")
            .is_some_and(|dir| is_build_script_probe(rustc_args, std::path::Path::new(&dir)))
        || (!is_primary && !coverage && !joint && !is_verified_dep)
    {
        pass_through(actual_rustc, rustc_args);
    }

    // Cargo --benches may build implicit lib/bin test harnesses alongside
    // explicit bench targets. When requested, extract only the latter in
    // test mode. The caller reconciles each production unit against Cargo.
    if let Some(paths) = env::var_os("CPP_CONTRACTS_RUST_BENCH_PATHS") {
        if rustc_args.iter().any(|arg| arg == "--test") {
            let cwd = env::current_dir().expect("expected Cargo working directory");
            if !env::split_paths(&paths).any(|src| rustc_args.iter().any(|arg| cwd.join(arg) == src)) {
                pass_through(actual_rustc, rustc_args);
            }
        }
    }

    // The coverage build and explicit proc-macro verification also extract proc-macro crates.
    let explicitly_targeted = target_crate
        .as_deref()
        .is_some_and(|wanted| wanted.split(',').any(|name| name == crate_name));
    let include_proc_macros =
        coverage || explicitly_targeted || env::var_os("CPP_CONTRACTS_RUST_INCLUDE_PROC_MACROS").is_some();
    if (crate_type == "proc-macro" && !include_proc_macros)
        || (crate_type == "bin" && crate_name == "build_script_build")
    {
        pass_through(actual_rustc, rustc_args);
    }
    if !is_verified_dep {
        if let Some(ref wanted) = target_crate {
            if !wanted.split(',').any(|name| name == crate_name) {
                pass_through(actual_rustc, rustc_args);
            }
        }
    }

    // Build arguments for rustc_driver (argv[0] = actual_rustc, followed by rustc_args).
    let mut driver_args = Vec::with_capacity(rustc_args.len() + 1);
    driver_args.push(actual_rustc.clone());
    driver_args.extend(rustc_args.iter().cloned());

    let mut callbacks = ExtractCallbacks {
        coverage,
        out_path: if is_verified_dep {
            let dir = verify_deps_dir
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from(out_env.as_deref().unwrap()).parent().unwrap().to_path_buf());
            let package = env::var("CARGO_PKG_NAME").unwrap_or_default();
            if requested_package != Some(package.as_str()) {
                eprintln!("dependency crate {crate_name} belongs to unexpected package {package}");
                process::exit(2);
            }
            // Cargo can compile the same crate for both a host tool and
            // the parent. Retain each invocation until the parent reports
            // the exact provider hash that it loaded.
            let unit = rustc_args.iter().find_map(|arg| arg.strip_prefix("metadata="))
                .filter(|v| !v.is_empty() && v.chars().all(|c| c.is_ascii_hexdigit()))
                .expect("expected Cargo metadata disambiguator");
            let claim = dir.join(format!("dep-{crate_name}-{unit}.claim"));
            if let Err(e) = fs::File::create_new(&claim) {
                eprintln!("cannot uniquely identify dependency {crate_name} unit {unit}: {e}");
                process::exit(2);
            }
            dir.join(format!("dep-{crate_name}")).join(format!("{unit}.json"))
        } else if coverage || joint || primary_units {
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

#[cfg(test)]
mod interval_state_tests {
    use super::*;

    fn loc(i: usize) -> Local {
        Local::from_usize(i)
    }

    #[test]
    fn havoc_root_invalidates_only_target_local_and_dependent_facts() {
        let mut state = IntervalState::default();
        let a = loc(1);
        let b = loc(2);
        let c = loc(3);
        let cmp_ab = loc(4);
        let cmp_c = loc(5);
        let eq_ab = loc(6);
        let eq_bc = loc(7);
        let discr_a = loc(8);
        let discr_c = loc(9);
        let ord_ac = loc(10);
        let rel_cmp_ab = loc(11);
        let rel_cmp_bc = loc(12);

        state.insert_bound(IntervalPlace::Local(a), Interval { lo: 0, hi: 10 });
        state.insert_bound(IntervalPlace::Field(a, false, 0), Interval { lo: 1, hi: 5 });
        state.insert_bound(IntervalPlace::Len(a), Interval::constant(4));
        state.insert_bound(IntervalPlace::Local(b), Interval { lo: 2, hi: 8 });
        state.insert_bound(IntervalPlace::Local(c), Interval { lo: 3, hi: 9 });

        state.insert_cmp(
            cmp_ab,
            CmpFact {
                key: IntervalPlace::Local(a),
                op: BinOp::Lt,
                rhs: 10,
            },
        );
        state.insert_cmp(
            cmp_c,
            CmpFact {
                key: IntervalPlace::Local(c),
                op: BinOp::Ge,
                rhs: 3,
            },
        );
        state.insert_eq(
            eq_ab,
            EqFact {
                lhs: IntervalPlace::Local(a),
                rhs: IntervalPlace::Local(b),
            },
        );
        state.insert_eq(
            eq_bc,
            EqFact {
                lhs: IntervalPlace::Local(b),
                rhs: IntervalPlace::Local(c),
            },
        );
        state.insert_active_eq(IntervalPlace::Local(a), IntervalPlace::Local(b));
        state.insert_active_eq(IntervalPlace::Local(b), IntervalPlace::Local(c));
        state.insert_discr_origin(discr_a, IntervalPlace::Local(a));
        state.insert_discr_origin(discr_c, IntervalPlace::Local(c));
        state.insert_ref_origin(IntervalPlace::Local(b), a);
        state.insert_ref_origin(IntervalPlace::Local(c), c);
        state.insert_eq_discr_root(IntervalPlace::Local(a), IntervalPlace::Local(c));
        state.insert_ord_cmp_origin(ord_ac, (IntervalPlace::Local(a), IntervalPlace::Local(c)));
        add_rel_le(&mut state, IntervalPlace::Local(a), IntervalPlace::Local(b), 1);
        add_rel_le(&mut state, IntervalPlace::Local(b), IntervalPlace::Local(c), 1);
        state.insert_rel_cmp(
            rel_cmp_ab,
            (IntervalPlace::Local(a), BinOp::Lt, IntervalPlace::Local(b)),
        );
        state.insert_rel_cmp(
            rel_cmp_bc,
            (IntervalPlace::Local(b), BinOp::Lt, IntervalPlace::Local(c)),
        );

        assert!(rel_proves_le(
            &state,
            IntervalPlace::Local(a),
            IntervalPlace::Local(c),
            2
        ));

        havoc_root(&mut state, a);

        // Facts rooted at `a` or referencing `a` are invalidated.
        assert_eq!(state.get_bound(IntervalPlace::Local(a)), None);
        assert_eq!(state.get_bound(IntervalPlace::Field(a, false, 0)), None);
        assert_eq!(state.get_bound(IntervalPlace::Len(a)), None);
        assert!(!state.cmps.contains_key(&cmp_ab));
        assert!(!state.eqs.contains_key(&eq_ab));
        assert!(!state.discr_origins.contains_key(&discr_a));
        assert_eq!(state.get_ref_origin(IntervalPlace::Local(b)), None);
        assert!(!state.ord_cmp_origins.contains_key(&ord_ac));
        assert!(!state.rel_cmps.contains_key(&rel_cmp_ab));
        assert!(!rel_proves_le(
            &state,
            IntervalPlace::Local(a),
            IntervalPlace::Local(b),
            1
        ));
        assert_eq!(state.active_eq_partners(IntervalPlace::Local(a)), vec![]);
        assert_eq!(
            state.active_eq_partners(IntervalPlace::Local(b)),
            vec![IntervalPlace::Local(c)]
        );
        assert!(state.eq_discr_roots.is_empty());

        // Unrelated facts for `b` and `c` are completely preserved.
        assert_eq!(
            state.get_bound(IntervalPlace::Local(b)),
            Some(Interval { lo: 2, hi: 8 })
        );
        assert_eq!(
            state.get_bound(IntervalPlace::Local(c)),
            Some(Interval { lo: 3, hi: 9 })
        );
        assert!(state.cmps.contains_key(&cmp_c));
        assert!(state.eqs.contains_key(&eq_bc));
        assert!(state.discr_origins.contains_key(&discr_c));
        assert_eq!(state.get_ref_origin(IntervalPlace::Local(c)), Some(c));
        assert!(state.rel_cmps.contains_key(&rel_cmp_bc));
        assert!(rel_proves_le(
            &state,
            IntervalPlace::Local(b),
            IntervalPlace::Local(c),
            1
        ));
        assert_eq!(state.rel_le_count, 1);
    }

    #[test]
    fn field_havoc_and_join_preserve_exact_semantics() {
        let mut s1 = IntervalState::default();
        let x = loc(1);
        let y = loc(2);
        let f0 = IntervalPlace::Field(x, false, 0);
        let f1 = IntervalPlace::Field(x, false, 1);
        s1.insert_bound(f0, Interval { lo: 0, hi: 5 });
        s1.insert_bound(f1, Interval { lo: 10, hi: 20 });
        s1.insert_bound(IntervalPlace::Local(y), Interval { lo: 1, hi: 3 });
        s1.insert_active_eq(f0, IntervalPlace::Local(y));
        s1.insert_cmp(
            loc(3),
            CmpFact {
                key: f0,
                op: BinOp::Lt,
                rhs: 6,
            },
        );
        s1.insert_cmp(
            loc(4),
            CmpFact {
                key: f1,
                op: BinOp::Ge,
                rhs: 10,
            },
        );

        s1.insert_rel_cmp(loc(5), (f0, BinOp::Lt, f1));
        add_rel_le(&mut s1, f0, f1, 1);
        add_rel_le(&mut s1, IntervalPlace::Local(loc(6)), f0, 0);
        let mut s2 = s1.clone();
        s1.havoc_place(f0);
        assert!(!s1.rel_cmps.contains_key(&loc(5)));
        assert!(!rel_proves_le(&s1, f0, f1, 1));
        assert_eq!(s1.rel_le_count, 0);
        assert_eq!(s1.get_bound(f0), None);
        assert_eq!(s1.get_bound(f1), Some(Interval { lo: 10, hi: 20 }));
        assert!(!s1.cmps.contains_key(&loc(3)));
        assert!(s1.cmps.contains_key(&loc(4)));
        assert!(s1.active_eq_partners(IntervalPlace::Local(y)).is_empty());

        s2.insert_bound(f1, Interval { lo: 15, hi: 30 });
        let joined = join_interval_states(&s1, &s2, false);
        assert_eq!(joined.get_bound(f0), None);
        assert_eq!(joined.get_bound(f1), Some(Interval { lo: 10, hi: 30 }));
        assert_eq!(
            joined.get_bound(IntervalPlace::Local(y)),
            Some(Interval { lo: 1, hi: 3 })
        );
        assert!(joined.cmps.contains_key(&loc(4)));
        assert!(!joined.cmps.contains_key(&loc(3)));

        let widened = join_interval_states(&s1, &s2, true);
        assert_eq!(widened.get_bound(f1), None);
        assert_eq!(
            widened.get_bound(IntervalPlace::Local(y)),
            Some(Interval { lo: 1, hi: 3 })
        );
    }

    #[test]
    fn repeated_local_writes_remain_local_indexed_with_many_unrelated_locals() {
        let mut state = IntervalState::default();
        for i in 1..=2_000 {
            let l = loc(i);
            state.insert_bound(IntervalPlace::Local(l), Interval { lo: 0, hi: i as i128 });
            state.insert_ref_origin(IntervalPlace::Local(l), l);
        }
        let hot = loc(1);
        for step in 0..2_000 {
            havoc_root(&mut state, hot);
            state.insert_bound(IntervalPlace::Local(hot), Interval::constant(step));
            propagate_equal_interval(&mut state, IntervalPlace::Local(hot), Interval::constant(step));
        }
        assert_eq!(
            state.get_bound(IntervalPlace::Local(hot)),
            Some(Interval::constant(1_999))
        );
        assert_eq!(
            state.get_bound(IntervalPlace::Local(loc(2_000))),
            Some(Interval { lo: 0, hi: 2_000 })
        );
        assert_eq!(state.bounds.len(), 2_000);
    }
}
