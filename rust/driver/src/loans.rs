//! Keep an entry-block prefix, its typed arguments and rustc layout. A caller
//! may check a complete return only when the end marker is an actual Return.
use super::*;
use mir::ProjectionElem::{Deref, Field};
use rustc_middle::mir::visit::{PlaceContext, Visitor as MirVisitor};
use rustc_middle::ty::TypeVisitableExt;

// Follow precisely the nested structs used in two-field projections.
// Expanding all fields recursively would include unrelated dependency types.
#[derive(Default)]
struct Nested(HashSet<(Local, usize)>);

impl<'tcx> MirVisitor<'tcx> for Nested {
    fn visit_place(&mut self, place: &Place<'tcx>, _: PlaceContext, _: mir::Location) {
        if let [Deref, Field(i, _), Field(..)] | [Field(i, _), Field(..)] =
            place.projection.as_ref()
        {
            self.0.insert((place.local, i.index()));
        }
    }
}

fn text(s: &str) -> Json {
    Json::Str(s.into())
}

fn number(n: u64) -> Json {
    Json::Uint(n.into())
}

pub(super) fn nominal<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Json {
    match ty.kind() {
        // A nominal identity alone cannot distinguish specialization on
        // type or const parameters. Permit lifetime-only substitutions.
        TyKind::Adt(def, args)
            if args.types().next().is_none() && args.consts().next().is_none() =>
        {
            text(&coverage::id(tcx, def.did()))
        }
        _ => Json::Null,
    }
}

// A field index is a declaration index. repr(Rust) need not have monotone
// offsets. Only non-union, non-variant projections have a single layout here.
fn layout<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, nested: Option<(&Nested, Local)>) -> Option<Json> {
    if ty.has_non_region_param() || ty.has_aliases() {
        return None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let data = tcx.layout_of(env.as_query_input(ty)).ok()?;
    if !data.is_sized() {
        return None;
    }
    let mut fields = vec![];
    if let TyKind::Adt(def, args) = *ty.kind() {
        if def.is_struct() {
            for (i, field) in def.non_enum_variant().fields.iter_enumerated() {
                let ft = field.ty(tcx, args).skip_norm_wip();
                let size = tcx.layout_of(env.as_query_input(ft)).ok()?;
                let key = if field.name.as_str().parse::<usize>().is_ok() {
                    number(i.index() as u64)
                } else {
                    text(&format!(".{}", field.name))
                };
                let mut cols = vec![
                    ("field", key),
                    ("type", text(&ft.to_string())),
                    ("offset", number(data.fields.offset(i.index()).bytes())),
                    ("size", number(size.size.bytes())),
                    ("align", number(size.align.abi.bytes())),
                ];
                if nested.is_some_and(|(ns, local)| ns.0.contains(&(local, i.index()))) {
                    cols.push(("nested", layout(tcx, ft, None).unwrap_or(Json::Null)));
                }
                fields.push(Json::obj(cols));
            }
        }
    }
    Some(Json::obj(vec![
        ("type", text(&ty.to_string())),
        ("adt", nominal(tcx, ty)),
        ("size", number(data.size.bytes())),
        ("align", number(data.align.abi.bytes())),
        ("fields", Json::Arr(fields)),
    ]))
}

fn argument<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, local: Local, nested: &Nested) -> Json {
    let (mode, target) = match *ty.kind() {
        TyKind::Ref(_, t, mode) if mode.is_mut() => ("unique", t),
        TyKind::Ref(_, t, _) => ("shared", t),
        _ => ("owned", ty),
    };
    Json::obj(vec![
        ("mode", text(mode)),
        (
            "layout",
            layout(tcx, target, Some((nested, local))).unwrap_or(Json::Null),
        ),
    ])
}

fn statement<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    stmt: &mir::Statement<'tcx>,
) -> Option<Json> {
    match &stmt.kind {
        StatementKind::StorageLive(l) => Some(Json::obj(vec![("live", number(l.index() as u64))])),
        StatementKind::StorageDead(l) => Some(Json::obj(vec![("dead", number(l.index() as u64))])),
        StatementKind::Assign(pair) => {
            let (dest, value) = pair.as_ref();
            match value {
                Rvalue::Ref(_, mir::BorrowKind::Shared | mir::BorrowKind::Mut { .. }, _)
                | Rvalue::Use(..)
                | Rvalue::Aggregate(..) => (),
                _ => return None,
            }
            Some(Json::obj(vec![
                ("dest", effects::place(tcx, body, *dest)?),
                ("value", effects::exit_value(tcx, body, value, false)?),
            ]))
        }
        _ => None,
    }
}

fn statements<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, block: BasicBlock) -> (Vec<Json>, bool) {
    let mut rows = vec![];
    for stmt in &body.basic_blocks[block].statements {
        if matches!(stmt.kind, StatementKind::Nop) {
            continue;
        }
        let Some(row) = statement(tcx, body, stmt) else {
            return (rows, false);
        };
        rows.push(row);
    }
    (rows, true)
}

// Only retain an adapter when one normal successor leads straight to
// return. Cleanup and delegated behavior are distinct proof obligations.
fn continuation<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let end = &body.basic_blocks[mir::START_BLOCK].terminator().kind;
    let (next, mut fields) = match end {
        TerminatorKind::Return => return Some(text("return")),
        TerminatorKind::Drop { place, target, .. } => {
            (*target, vec![("drop", effects::place(tcx, body, *place)?)])
        }
        TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(target),
            ..
        } => {
            let TyKind::FnDef(id, _) = *func.ty(body, tcx).kind() else {
                return None;
            };
            if tcx.crate_name(id.krate).as_str() != "core"
                || !matches!(
                    tcx.def_path_str(id).as_str(),
                    "std::clone::Clone::clone"
                        | "std::ops::Deref::deref"
                        | "std::ops::Index::index"
                )
            {
                return None;
            }
            let operands = args
                .iter()
                .map(|a| effects::exit_operand(tcx, body, &a.node, false))
                .collect::<Option<Vec<_>>>()?;
            (
                *target,
                vec![
                    ("call", text(&coverage::id(tcx, id))),
                    ("target", effects::resolved_impl(tcx, body, func)?),
                    ("args", Json::Arr(operands)),
                    ("dest", number(destination.as_local()?.index() as u64)),
                ],
            )
        }
        _ => return None,
    };
    if !matches!(
        body.basic_blocks[next].terminator().kind,
        TerminatorKind::Return
    ) {
        return None;
    }
    let (tail, complete) = statements(tcx, body, next);
    fields.push(("return", Json::Arr(tail)));
    complete.then(|| Json::obj(fields))
}

pub(super) fn observe(tcx: TyCtxt<'_>, local: LocalDefId) -> Option<Json> {
    let query = tcx.mir_drops_elaborated_and_const_checked(local);
    if query.is_stolen() {
        return None;
    }
    let body = query.borrow();
    let (rows, complete) = statements(tcx, &body, mir::START_BLOCK);
    if !rows
        .iter()
        .any(|r| matches!(r, Json::Obj(items) if items.contains_key("dest")))
    {
        return None;
    }
    let mut nested = Nested::default();
    nested.visit_basic_block_data(mir::START_BLOCK, &body.basic_blocks[mir::START_BLOCK]);
    let args = body
        .args_iter()
        .map(|a| argument(tcx, body.local_decls[a].ty, a, &nested))
        .collect();
    let end = complete.then(|| continuation(tcx, &body)).flatten();
    let clone_method = matches!(tcx.def_kind(local), rustc_hir::def::DefKind::AssocFn)
        && tcx.trait_item_of(local.to_def_id()).is_some_and(|item| {
            tcx.crate_name(item.krate).as_str() == "core"
                && tcx.def_path_str(item) == "std::clone::Clone::clone"
        });
    Some(Json::obj(vec![
        ("clone_method", Json::Bool(clone_method)),
        ("definition", text(&coverage::id(tcx, local.to_def_id()))),
        ("arguments", Json::Arr(args)),
        ("result", text(&body.return_ty().to_string())),
        ("result_adt", nominal(tcx, body.return_ty())),
        ("entry", Json::Arr(rows)),
        ("end", end.unwrap_or(Json::Null)),
    ]))
}
