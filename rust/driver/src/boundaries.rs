//! Observe pre-inlining MIR calls at their individual source locations. The
//! normal dependency graph coalesces these and cannot justify argument flow.
mod callbacks;
use super::*;
use crate::coverage::{id, name};
use rustc_hir::{BlockCheckMode, ItemKind, Mutability, Node};
use rustc_middle::mir::visit::{PlaceContext, Visitor as MirVisitor};
use rustc_middle::mir::{BorrowKind, ProjectionElem::Deref, UnwindAction};
use rustc_span::def_id::DefId;

// Taking a function's address carries the same ABI and safety obligations
// as a direct call, but does not determine a later indirect call target.
pub(super) fn callable(tcx: TyCtxt<'_>, def: DefId) -> [(&'static str, Json); 5] {
    let sig = tcx
        .fn_sig(def)
        .instantiate_identity()
        .skip_norm_wip()
        .skip_binder();
    [
        ("crate", Json::Str(tcx.crate_name(def.krate).to_string())),
        ("unsafe", Json::Bool(sig.safety() == Safety::Unsafe)),
        ("abi", Json::Str(sig.abi().as_str().to_string())),
        ("ffi", Json::Bool(!sig.abi().is_rustic_abi())),
        ("foreign", Json::Bool(tcx.is_foreign_item(def))),
    ]
}

pub(super) fn unsafe_impls(tcx: TyCtxt<'_>) -> Json {
    let mut rows = vec![];
    for local in tcx.iter_local_def_id() {
        if !matches!(tcx.def_kind(local), rustc_hir::def::DefKind::Impl { .. }) {
            continue;
        }
        let Node::Item(item) = tcx.hir_node_by_def_id(local) else {
            continue;
        };
        let ItemKind::Impl(implementation) = item.kind else {
            continue;
        };
        let Some(header) = implementation.of_trait else {
            continue;
        };
        if header.safety == Safety::Unsafe {
            let def = header.trait_ref.trait_def_id().unwrap();
            rows.push(Json::obj(vec![
                ("id", Json::Str(id(tcx, local.to_def_id()))),
                ("source", span_to_json(tcx, item.span)),
                ("trait", Json::Str(id(tcx, def))),
                (
                    "self_adt",
                    loans::nominal(tcx, tcx.type_of(local).instantiate_identity().skip_norm_wip()),
                ),
                ("name", Json::Str(tcx.def_path_str(def))),
                ("crate", Json::Str(tcx.crate_name(def.krate).to_string())),
                (
                    "type",
                    Json::Str(
                        tcx.type_of(local)
                            .instantiate_identity()
                            .skip_norm_wip()
                            .to_string(),
                    ),
                ),
            ]));
        }
    }
    Json::Arr(rows)
}

struct Blocks<'tcx> {
    tcx: TyCtxt<'tcx>,
    spans: Vec<Json>,
}

impl<'tcx> Visitor<'tcx> for Blocks<'tcx> {
    fn visit_block(&mut self, block: &'tcx rustc_hir::Block<'tcx>) {
        if matches!(block.rules, BlockCheckMode::UnsafeBlock(_)) {
            self.spans.push(span_to_json(self.tcx, block.span));
        }
        intravisit::walk_block(self, block);
    }
}

struct RawUses<'a, 'tcx> {
    body: &'a Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    sites: &'a mut Sites,
}

impl<'tcx> RawUses<'_, 'tcx> {
    fn record(
        &mut self,
        kind: &'static str,
        place: &Place<'tcx>,
        context: String,
        location: mir::Location,
    ) {
        self.sites.raw.push(Json::obj(vec![
            ("kind", Json::Str(kind.into())),
            ("body", Json::Uint(self.sites.bodies as u128)),
            ("block", Json::Uint(location.block.as_u32() as u128)),
            ("statement", Json::Uint(location.statement_index as u128)),
            ("context", Json::Str(context)),
            ("place", Json::Str(format!("{place:?}"))),
            (
                "source",
                span_to_json(self.tcx, self.body.source_info(location).span),
            ),
        ]));
    }
}

impl<'tcx> MirVisitor<'tcx> for RawUses<'_, 'tcx> {
    fn visit_const_operand(&mut self, op: &mir::ConstOperand<'tcx>, loc: mir::Location) {
        if let Some(item) = external::reference(self.tcx, self.body, self.sites.bodies, op, loc) {
            self.sites.references.push(item);
        }
    }

    fn visit_rvalue(&mut self, value: &Rvalue<'tcx>, location: mir::Location) {
        if let Rvalue::RawPtr(kind, place) = value {
            self.record("raw-address", place, format!("{kind:?}"), location);
        }
        self.super_rvalue(value, location);
    }

    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: mir::Location) {
        if matches!(place.projection.first(), Some(Deref))
            && matches!(
                self.body.local_decls[place.local].ty.kind(),
                TyKind::RawPtr(..)
            )
        {
            self.record("raw-place", place, format!("{context:?}"), location);
        }
        self.super_place(place, context, location);
    }
}

#[derive(Default)]
pub(super) struct Sites {
    references: Vec<Json>,
    raw: Vec<Json>,
    calls: Vec<Json>,
    bodies: usize,
    exit_flow: Vec<Json>,
    adapter: Option<Json>,
    captures: Vec<Json>,
    callback: Option<Json>,
}

impl Sites {
    pub(super) fn scan<'tcx>(&mut self, tcx: TyCtxt<'tcx>, body: &Body<'tcx>) {
        self.bodies += 1;
        callbacks::captures(tcx, body, self.bodies, &mut self.captures);
        if cleanup::enabled() {
            self.exit_flow.push(cleanup::source(tcx, body));
        }
        if self.bodies == 1 {
            self.adapter = buffer_adapter(tcx, body);
            self.callback = callbacks::linear(tcx, body);
        } else {
            // A promoted body or coroutine drop would require its own check.
            self.adapter = None;
            self.callback = None;
        }
        // Address formation can write into a projected field without
        // introducing any raw pointer locals.
        RawUses {
            body,
            tcx,
            sites: self,
        }
        .visit_body(body);
        for (block, data) in body.basic_blocks.iter_enumerated() {
            let term = data.terminator();
            let func = match &term.kind {
                TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => func,
                _ => continue,
            };
            let ty = func.ty(body, tcx);
            let mut row = vec![
                ("body", Json::Uint(self.bodies as u128)),
                ("block", Json::Uint(block.as_u32() as u128)),
                ("source", span_to_json(tcx, term.source_info.span)),
            ];
            if let TyKind::FnDef(def, _) = *ty.kind() {
                row.push(("target", Json::Str(id(tcx, def))));
                row.push(("name", Json::Str(name(tcx, def))));
                row.extend(callable(tcx, def));
                if !def.is_local() {
                    row.push(("external", external::call(tcx, body, &term.kind)));
                }
            } else {
                row.push(("indirect", Json::Str(ty.to_string())));
            }
            row.extend(callbacks::call(tcx, body, block));
            self.calls.push(Json::obj(row));
        }
    }

    pub(super) fn finish(self, tcx: TyCtxt<'_>, local: LocalDefId) -> Json {
        let mut blocks = Blocks { tcx, spans: vec![] };
        if !tcx.is_synthetic_mir(local) {
            if let Some(body) = tcx.hir_maybe_body_owned_by(local) {
                blocks.visit_body(body);
            }
        }
        Json::obj(vec![
            ("unsafe_blocks", Json::Arr(blocks.spans)),
            ("calls", Json::Arr(self.calls)),
            ("captures", Json::Arr(self.captures)),
            ("callback", self.callback.unwrap_or(Json::Null)),
            ("references", Json::Arr(self.references)),
            ("raw_uses", Json::Arr(self.raw)),
            ("exit_flow", Json::Arr(self.exit_flow)),
            ("adapter", self.adapter.unwrap_or(Json::Null)),
        ])
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Value {
    Shared,
    Unique,
    Length,
    Pointer,
    Status,
}

fn value(values: &HashMap<Local, Value>, op: &Operand<'_>) -> Option<Value> {
    match op {
        Operand::Move(p) | Operand::Copy(p) => values.get(&p.as_local()?).copied(),
        _ => None,
    }
}

// Check the entire body, including the return. In particular the length
// reborrow must precede creation of the raw pointer and there must be no
// further slice access, escaping alias, cleanup edge or unexamined branch.
fn buffer_adapter<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let forward = body.basic_blocks.len() == 2;
    if body.arg_count != 1
        || (!forward && body.basic_blocks.len() != 4)
        || body.return_ty() != tcx.types.isize
    {
        return None;
    }
    let input = Local::from_u32(1);
    let TyKind::Ref(_, slice, Mutability::Mut) = *body.local_decls[input].ty.kind() else {
        return None;
    };
    let TyKind::Slice(elem) = *slice.kind() else {
        return None;
    };
    let TyKind::Adt(adt, args) = *elem.kind() else {
        return None;
    };
    if Some(adt.did()) != tcx.lang_items().maybe_uninit() || args.type_at(0) != tcx.types.u8 {
        return None;
    }
    let mut values = HashMap::new();
    let mut next = mir::START_BLOCK;
    let mut sites = vec![];
    let mut seen = HashSet::new();
    for stage in 0..body.basic_blocks.len() {
        if !seen.insert(next) {
            return None;
        }
        let data = &body.basic_blocks[next];
        for s in &data.statements {
            match &s.kind {
                StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                    values.remove(l);
                }
                StatementKind::Nop => (),
                StatementKind::Assign(pair) => {
                    let v = match &pair.1 {
                        Rvalue::Ref(_, kind, p)
                            if p.local == input && matches!(p.projection[..], [Deref]) =>
                        {
                            match (stage, kind) {
                                (0, BorrowKind::Mut { .. }) if forward => Value::Unique,
                                (0, BorrowKind::Shared) => Value::Shared,
                                (1, BorrowKind::Mut { .. }) => Value::Unique,
                                _ => return None,
                            }
                        }
                        Rvalue::Use(op, _) if value(&values, op)? == Value::Length => Value::Length,
                        _ => return None,
                    };
                    let dest = pair.0.as_local()?;
                    if dest == input || values.insert(dest, v).is_some() {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        let term = &data.terminator().kind;
        if stage + 1 == body.basic_blocks.len() {
            return (matches!(term, TerminatorKind::Return)
                && values.get(&mir::RETURN_PLACE) == Some(&Value::Status))
            .then_some(Json::Arr(sites));
        }
        let TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(target),
            unwind,
            ..
        } = term
        else {
            return None;
        };
        if !matches!(unwind, UnwindAction::Continue | UnwindAction::Unreachable) {
            return None;
        }
        let TyKind::FnDef(def, _) = *func.ty(body, tcx).kind() else {
            return None;
        };
        let sig = tcx
            .fn_sig(def)
            .instantiate_identity()
            .skip_norm_wip()
            .skip_binder();
        let operands = args
            .iter()
            .map(|a| value(&values, &a.node))
            .collect::<Option<Vec<_>>>()?;
        let result = match (stage, operands.as_slice()) {
            (0, [Value::Unique]) if forward && def.is_local() && sig.safety() == Safety::Safe => {
                Value::Status
            }
            (0, [Value::Shared]) if Some(def) == tcx.lang_items().slice_len_fn() => Value::Length,
            (1, [Value::Unique])
                if def.krate == adt.did().krate
                    && matches!(tcx.def_kind(def), rustc_hir::def::DefKind::AssocFn)
                    && tcx.item_name(def).as_str() == "as_mut_ptr"
                    && tcx.trait_of_assoc(def).is_none() =>
            {
                Value::Pointer
            }
            (2, [Value::Pointer, Value::Length])
                if sig.safety() == Safety::Unsafe
                    && sig.abi().as_str() == "C"
                    && !sig.c_variadic()
                    && !tcx.is_foreign_item(def)
                    && !def.is_local()
                    && tcx.generics_of(def).count() == 0
                    && matches!(sig.inputs(), [ptr, size] if matches!(ptr.kind(),
                    TyKind::RawPtr(pointee, Mutability::Mut) if *pointee == elem)
                    && *size == tcx.types.usize)
                    && sig.output() == tcx.types.isize =>
            {
                Value::Status
            }
            _ => return None,
        };
        if values.insert(destination.as_local()?, result).is_some() {
            return None;
        }
        sites.push(Json::Uint(next.as_u32() as u128));
        next = *target;
    }
    None
}
