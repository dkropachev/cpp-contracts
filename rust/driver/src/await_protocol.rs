//! A direct constructor().await in the state machine emitted by rustc.
//! Track the frame place (including its physical saved-local identity), the
//! result of this particular poll and the exact Pending/resume/Ready paths.
//! This is only a normal-flow protocol. Cleanup and progress stay separate.
use super::*;
use cleanup::block;
use mir::visit::{MutatingUseContext as M, NonMutatingUseContext as N, PlaceContext, Visitor};
use mir::ProjectionElem::{Deref, Downcast, Field};
use rustc_hir::def::DefKind;
use rustc_span::def_id::DefId;
use std::sync::{LazyLock, Mutex};
use ty::{CoroutineArgs, CoroutineArgsExt};

// Snapshot before rustc steals the transformed MIR for optimization. Never
// use the optimized body's block numbers for these edges or call sites.
type Snapshot = (Json, Option<Json>);
static SNAPSHOTS: LazyLock<Mutex<HashMap<LocalDefId, Snapshot>>> = LazyLock::new(Default::default);

pub(super) fn snapshot<'tcx>(tcx: TyCtxt<'tcx>, local: LocalDefId, body: &Body<'tcx>) {
    if let Some(facts) = capture(tcx, body) {
        let origins = poll_instances::enabled().then(|| poll_instances::origins(tcx, body, false));
        SNAPSHOTS.lock().unwrap().insert(local, (facts, origins));
    }
}

pub(super) fn get(local: LocalDefId) -> Option<Snapshot> {
    SNAPSHOTS.lock().unwrap().get(&local).cloned()
}

fn index(i: usize) -> Json {
    Json::Uint(i as u128)
}

fn moved(op: &Operand<'_>) -> Option<Local> {
    let Operand::Move(p) = op else { return None };
    p.as_local()
}

fn statements<'a, 'tcx>(
    body: &'a Body<'tcx>,
    bb: BasicBlock,
) -> impl Iterator<Item = &'a StatementKind<'tcx>> {
    body.basic_blocks[bb]
        .statements
        .iter()
        .map(|s| &s.kind)
        .filter(|s| {
            !matches!(
                s,
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop
            )
        })
}

fn assignments<'a, 'tcx>(
    body: &'a Body<'tcx>,
    bb: BasicBlock,
) -> Option<Vec<(Place<'tcx>, &'a Rvalue<'tcx>)>> {
    statements(body, bb)
        .map(|s| match s {
            StatementKind::Assign(a) => Some((a.0, &a.1)),
            _ => None,
        })
        .collect()
}

fn goto(body: &Body<'_>, bb: BasicBlock) -> Option<BasicBlock> {
    let TerminatorKind::Goto { target } = body.basic_blocks[bb].terminator().kind else {
        return None;
    };
    Some(target)
}

fn predecessor(body: &Body<'_>, bb: BasicBlock) -> Option<BasicBlock> {
    let [pred] = body.basic_blocks.predecessors()[bb].as_slice() else {
        return None;
    };
    Some(*pred)
}

struct Call<'a, 'tcx> {
    bb: BasicBlock,
    method: DefId,
    implementation: DefId,
    args: Vec<&'a Operand<'tcx>>,
    result: Local,
    next: BasicBlock,
}

impl<'a, 'tcx> Call<'a, 'tcx> {
    fn read(tcx: TyCtxt<'tcx>, body: &'a Body<'tcx>, bb: BasicBlock) -> Option<Self> {
        let TerminatorKind::Call {
            func,
            args,
            destination,
            target: Some(next),
            ..
        } = &body.basic_blocks[bb].terminator().kind
        else {
            return None;
        };
        let TyKind::FnDef(method, types) = *func.ty(body, tcx).kind() else {
            return None;
        };
        let env = ty::TypingEnv::post_analysis(tcx, body.source.def_id());
        let instance = ty::Instance::try_resolve(tcx, env, method, types.skip_binder()).ok()??;
        let ty::InstanceKind::Item(implementation) = instance.def else {
            return None;
        };
        if predecessor(body, *next)? != bb {
            return None;
        }
        Some(Self {
            bb,
            method,
            implementation,
            args: args.iter().map(|a| &a.node).collect(),
            result: destination.as_local()?,
            next: *next,
        })
    }

    fn json(&self, tcx: TyCtxt<'_>) -> Json {
        Json::obj(vec![
            ("block", block(self.bb)),
            ("callee", Json::Str(coverage::id(tcx, self.implementation))),
            (
                "provider",
                Json::Str(origins::safety_provider(tcx, self.implementation)),
            ),
        ])
    }
}

struct Entry<'a> {
    frame: Local,
    context: Local,
    dispatch: &'a mir::SwitchTargets,
    // For each suspend tag rustc moves the incoming resume argument into
    // a fresh local, then restores that exact local before continuing.
    resumes: BTreeMap<usize, BasicBlock>,
    resume_blocks: HashSet<BasicBlock>,
}

fn entry<'a, 'tcx>(tcx: TyCtxt<'tcx>, body: &'a Body<'tcx>) -> Option<Entry<'a>> {
    let start = mir::START_BLOCK;
    let TerminatorKind::SwitchInt { discr, targets } = &body.basic_blocks[start].terminator().kind
    else {
        return None;
    };
    let setup = assignments(body, start)?;
    let [cast, wrap, receiver, inspect] = setup.as_slice() else {
        return None;
    };
    let (pointer, Rvalue::Cast(mir::CastKind::Transmute, incoming, _)) = cast else {
        return None;
    };
    let (context, Rvalue::Aggregate(kind, args)) = wrap else {
        return None;
    };
    let (frame, Rvalue::Use(Operand::Copy(pin), _)) = receiver else {
        return None;
    };
    let (tag, Rvalue::Discriminant(source)) = inspect else {
        return None;
    };
    let context = context.as_local()?;
    let frame = frame.as_local()?;
    let TyKind::Ref(_, coro, mode) = *body.local_decls[frame].ty.kind() else {
        return None;
    };
    let TyKind::Ref(_, cx, borrow) = *body.local_decls[Local::arg(1)].ty.kind() else {
        return None;
    };
    if !mode.is_mut()
        || !borrow.is_mut()
        || !matches!(coro.kind(), TyKind::Coroutine(id, _) if *id == body.source.def_id())
        || !matches!(cx.kind(), TyKind::Adt(adt, _) if Some(adt.did())==tcx.lang_items().context())
        || !matches!(body.local_decls[Local::arg(0)].ty.kind(), TyKind::Adt(adt, _) if Some(adt.did())==tcx.lang_items().pin_type())
        || moved(incoming)? != Local::arg(1)
        || !matches!(**kind, mir::AggregateKind::Adt(id, ..) if Some(id)==tcx.lang_items().resume_ty())
        || args.len() != 1
        || moved(args.iter().next()?)? != pointer.as_local()?
        || pin.local != Local::arg(0)
        || !matches!(pin.projection.as_ref(), [Field(i,_)] if i.index()==0)
        || source.local != frame
        || !matches!(source.projection.as_ref(), [Deref])
        || tag.as_local()? != moved(discr)?
        || !matches!(
            body.basic_blocks[targets.otherwise()].terminator().kind,
            TerminatorKind::Unreachable
        )
    {
        return None;
    }
    let mut resumes = BTreeMap::new();
    for (tag, first) in targets.iter() {
        let tag = usize::try_from(tag).ok()?;
        if tag < CoroutineArgs::RESERVED_VARIANTS {
            continue;
        }
        let setup = assignments(body, first)?;
        let [(temp, Rvalue::Use(op, _)), (dest, Rvalue::Use(back, _)), (unit, Rvalue::Use(Operand::Constant(_), _))] =
            setup.as_slice()
        else {
            return None;
        };
        if predecessor(body, first)? != start
            || moved(op)? != context
            || moved(back)? != temp.as_local()?
            || dest.as_local()? != context
            || !body.local_decls[unit.as_local()?].ty.is_unit()
        {
            return None;
        }
        resumes.insert(tag, first);
    }
    Some(Entry {
        frame,
        context,
        dispatch: targets,
        resume_blocks: resumes.values().copied().collect(),
        resumes,
    })
}

// The only uses of this field on normal edges must be its initialization,
// the pin's mutable borrow and the Ready drop. Other projections can name
// the same saved local via a different variant. Reject whole-frame aliases,
// context replacement and any extra write of this suspension tag too.
struct Audit<'a, 'tcx> {
    body: &'a Body<'tcx>,
    entry: &'a Entry<'a>,
    layout: &'a mir::CoroutineLayout<'tcx>,
    saved: usize,
    // Each temporary must occur exactly twice, once at its definition and
    // once in the checked transfer. No reborrow may escape the poll.
    temporaries: HashMap<Local, usize>,
    valid: bool,
    uses: Vec<(BasicBlock, PlaceContext)>,
}

impl<'tcx> Visitor<'tcx> for Audit<'_, 'tcx> {
    fn visit_place(&mut self, p: &Place<'tcx>, ctx: PlaceContext, loc: mir::Location) {
        use PlaceContext::{MutatingUse as Write, NonMutatingUse as Read};
        let bb = loc.block;
        if let Some(count) = self.temporaries.get_mut(&p.local) {
            *count += 1;
        }
        if p.local == self.entry.frame {
            self.valid &= match p.projection.as_ref() {
                [] => bb == mir::START_BLOCK && ctx == Write(M::Store),
                [Deref] => {
                    (bb == mir::START_BLOCK && ctx == Read(N::Inspect))
                        || ctx == Write(M::SetDiscriminant)
                }
                [Deref, Field(..), ..] => true, // a captured argument
                [Deref, Downcast(_, v), Field(f, _), rest @ ..] => {
                    let Some(id) = self
                        .layout
                        .variant_fields
                        .get(*v)
                        .and_then(|fields| fields.get(*f))
                    else {
                        self.valid = false;
                        return;
                    };
                    if id.index() == self.saved {
                        self.uses.push((bb, ctx));
                        rest.is_empty()
                    } else {
                        true
                    }
                }
                _ => false,
            };
        } else if p.local == self.entry.context {
            self.valid &= p.as_local().is_some()
                && match ctx {
                    Read(N::Copy) => true,
                    Read(N::Move) => self.entry.resume_blocks.contains(&bb),
                    Write(M::Store) => {
                        bb == mir::START_BLOCK || self.entry.resume_blocks.contains(&bb)
                    }
                    _ => false,
                };
        } else if p.local == Local::arg(0) || p.local == Local::arg(1) {
            self.valid &= bb == mir::START_BLOCK;
        }
    }
}

impl Audit<'_, '_> {
    fn check(
        mut self,
        variant: usize,
        store: BasicBlock,
        pin: BasicBlock,
        pending: BasicBlock,
        drop: BasicBlock,
    ) -> bool {
        use PlaceContext::MutatingUse as Write;
        for (bb, data) in mir::traversal::preorder(self.body).filter(|(_, data)| !data.is_cleanup) {
            for s in &data.statements {
                if matches!(&s.kind, StatementKind::SetDiscriminant { place, variant_index }
                    if place.local == self.entry.frame && matches!(place.projection.as_ref(), [Deref])
                    && variant_index.index() == variant && bb != pending)
                {
                    return false;
                }
            }
            self.visit_basic_block_data(bb, data);
        }
        self.valid
            && self.temporaries.values().all(|count| *count == 2)
            && self.uses.len() == 3
            && self.uses.contains(&(store, Write(M::Store)))
            && self.uses.contains(&(pin, Write(M::Borrow)))
            && self.uses.contains(&(drop, Write(M::Drop)))
    }
}

// On Pending the only effects admitted before returning to the executor
// are unit temporaries, the outer Poll::Pending and the matching state tag.
fn pending<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    mut previous: BasicBlock,
    mut bb: BasicBlock,
    frame: Local,
    variant: usize,
) -> Option<Vec<BasicBlock>> {
    let mut path = Vec::new();
    let mut returned = false;
    let mut suspended = false;
    loop {
        if predecessor(body, bb)? != previous || path.contains(&bb) {
            return None;
        }
        path.push(bb);
        for stmt in statements(body, bb) {
            match stmt {
                StatementKind::Assign(a) if a.0 == Place::return_place() && !returned => {
                    let Rvalue::Aggregate(kind, args) = &a.1 else {
                        return None;
                    };
                    let mir::AggregateKind::Adt(id, v, ..) = **kind else {
                        return None;
                    };
                    if !args.is_empty()
                        || id != tcx.lang_items().poll()?
                        || tcx.adt_def(id).variant(v).def_id
                            != tcx.lang_items().poll_pending_variant()?
                    {
                        return None;
                    }
                    returned = true;
                }
                StatementKind::Assign(a)
                    if body.local_decls[a.0.as_local()?].ty.is_unit()
                        && (matches!(a.1, Rvalue::Use(Operand::Constant(_), _))
                            || matches!(&a.1, Rvalue::Aggregate(_, ops) if ops.is_empty())) => {}
                StatementKind::SetDiscriminant {
                    place,
                    variant_index,
                } if returned
                    && !suspended
                    && place.local == frame
                    && matches!(place.projection.as_ref(), [Deref])
                    && variant_index.index() == variant =>
                {
                    suspended = true;
                }
                _ => return None,
            }
        }
        match body.basic_blocks[bb].terminator().kind {
            TerminatorKind::Return if suspended => return Some(path),
            TerminatorKind::Goto { target } => {
                previous = bb;
                bb = target;
            }
            _ => return None,
        }
    }
}

// Do not infer destruction from the end of a local lifetime. Require the
// normal Ready edge to drop precisely this frame field before another call.
fn ready<'tcx>(
    body: &Body<'tcx>,
    mut previous: BasicBlock,
    mut bb: BasicBlock,
    field: Place<'tcx>,
) -> Option<Vec<BasicBlock>> {
    let mut path = Vec::new();
    loop {
        if predecessor(body, bb)? != previous || path.contains(&bb) {
            return None;
        }
        path.push(bb);
        for (p, value) in assignments(body, bb)? {
            if p.as_local()? == mir::RETURN_PLACE || !matches!(value, Rvalue::Use(..)) {
                return None;
            }
        }
        match body.basic_blocks[bb].terminator().kind {
            TerminatorKind::Drop { place, .. } if place == field => return Some(path),
            TerminatorKind::Goto { target } => {
                previous = bb;
                bb = target;
            }
            _ => return None,
        }
    }
}

fn site<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    entry: &Entry<'_>,
    bb: BasicBlock,
) -> Option<Json> {
    let lang = tcx.lang_items();
    let TerminatorKind::Call {
        func, destination, ..
    } = &body.basic_blocks[bb].terminator().kind
    else {
        return None;
    };
    let TyKind::Adt(wrapper, _) = *destination.ty(body, tcx).ty.kind() else {
        return None;
    };
    if !wrapper.is_struct()
        || !matches!(func.ty(body, tcx).kind(), TyKind::FnDef(id, _) if Some(*id) == lang.into_future_fn())
    {
        return None;
    }
    let into = Call::read(tcx, body, bb)?;
    let [arg] = into.args.as_slice() else {
        return None;
    };
    let ctor = Call::read(tcx, body, predecessor(body, bb)?)?;
    // Identity IntoFuture is the core blanket implementation for a Future,
    // never a user-provided conversion, even one with an identical output.
    if into.implementation.krate != into.method.krate
        || tcx
            .opt_associated_item(into.implementation)?
            .trait_item_def_id()?
            != into.method
        || ctor.next != bb
        || moved(arg)? != ctor.result
        || statements(body, bb).next().is_some()
        || body.local_decls[ctor.result].ty != body.local_decls[into.result].ty
        || !matches!(
            tcx.def_kind(ctor.implementation),
            DefKind::Fn | DefKind::AssocFn
        )
    {
        return None;
    }
    let store = into.next;
    let init = assignments(body, store)?;
    let [(slot, Rvalue::Use(value, _))] = init.as_slice() else {
        return None;
    };
    let [Deref, Downcast(_, variant), Field(field, ty)] = slot.projection.as_ref() else {
        return None;
    };
    let layout = body.coroutine_layout_raw()?;
    let saved = *layout.variant_fields.get(*variant)?.get(*field)?;
    if slot.local != entry.frame
        || moved(value)? != into.result
        || *ty != body.local_decls[into.result].ty
        || layout.field_tys[saved].ty != *ty
    {
        return None;
    }
    let resume = *entry.resumes.get(&variant.index())?;
    let pin_bb = goto(body, store)?;
    let incoming = &body.basic_blocks.predecessors()[pin_bb];
    if goto(body, resume)? != pin_bb
        || incoming.len() != 2
        || !incoming.contains(&store)
        || !incoming.contains(&resume)
    {
        return None;
    }
    let pin = Call::read(tcx, body, pin_bb)?;
    let [arg] = pin.args.as_slice() else {
        return None;
    };
    let refs = assignments(body, pin.bb)?;
    let [(borrow, Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p)), (reborrow, Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, q))] =
        refs.as_slice()
    else {
        return None;
    };
    if pin.method != lang.new_unchecked_fn()?
        || p != slot
        || q.local != borrow.as_local()?
        || !matches!(q.projection.as_ref(), [Deref])
        || moved(arg)? != reborrow.as_local()?
    {
        return None;
    }

    // The generated get_context lowering takes the original ResumeTy back
    // to a Context. The poll must receive exactly that mutable reborrow.
    let context = assignments(body, pin.next)?;
    let [copy, cast, reference] = context.as_slice() else {
        return None;
    };
    let (tmp, Rvalue::Use(Operand::Copy(src), _)) = copy else {
        return None;
    };
    let (cx, Rvalue::Cast(mir::CastKind::Transmute, Operand::Copy(ptr), _)) = cast else {
        return None;
    };
    let (arg, Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p)) = reference else {
        return None;
    };
    if src.as_local()? != entry.context
        || ptr.local != tmp.as_local()?
        || !matches!(ptr.projection.as_ref(), [Field(f, _)] if f.index() == 0)
    {
        return None;
    }
    let poll = Call::read(tcx, body, pin.next)?;
    let [receiver, context] = poll.args.as_slice() else {
        return None;
    };
    if poll.method != lang.future_poll_fn()?
        || tcx
            .opt_associated_item(poll.implementation)?
            .trait_item_def_id()?
            != poll.method
        || moved(receiver)? != pin.result
        || moved(context)? != arg.as_local()?
        || p.local != cx.as_local()?
        || !matches!(p.projection.as_ref(), [Deref])
    {
        return None;
    }
    let test = assignments(body, poll.next)?;
    let [(tag, Rvalue::Discriminant(result))] = test.as_slice() else {
        return None;
    };
    let TerminatorKind::SwitchInt { discr, targets } =
        &body.basic_blocks[poll.next].terminator().kind
    else {
        return None;
    };
    let TyKind::Adt(output, _) = *body.local_decls[poll.result].ty.kind() else {
        return None;
    };
    if result.as_local()? != poll.result
        || output.did() != lang.poll()?
        || moved(discr)? != tag.as_local()?
        || targets.iter().count() != 2
        || !matches!(
            body.basic_blocks[targets.otherwise()].terminator().kind,
            TerminatorKind::Unreachable
        )
    {
        return None;
    }
    let arm = |def| {
        let (v, _) = output
            .variants()
            .iter_enumerated()
            .find(|(_, a)| a.def_id == def)?;
        let tag = output.discriminant_for_variant(tcx, v).val;
        targets.iter().find_map(|(n, bb)| (n == tag).then_some(bb))
    };
    let pending = pending(
        tcx,
        body,
        poll.next,
        arm(lang.poll_pending_variant()?)?,
        entry.frame,
        variant.index(),
    )?;
    let ready = ready(body, poll.next, arm(lang.poll_ready_variant()?)?, *slot)?;
    let locals = [
        ctor.result,
        into.result,
        borrow.as_local()?,
        reborrow.as_local()?,
        pin.result,
        tmp.as_local()?,
        cx.as_local()?,
        arg.as_local()?,
        tag.as_local()?,
    ];
    let temporaries: HashMap<_, _> = locals.into_iter().map(|l| (l, 0)).collect();
    if temporaries.len() != locals.len() {
        return None;
    }
    let audit = Audit {
        body,
        entry,
        layout,
        temporaries,
        saved: saved.index(),
        valid: true,
        uses: Vec::new(),
    };
    if !audit.check(
        variant.index(),
        store,
        pin.bb,
        *pending.last()?,
        *ready.last()?,
    ) {
        return None;
    }
    let path = |bbs: Vec<BasicBlock>| Json::Arr(bbs.into_iter().map(block).collect());
    Some(Json::obj(vec![
        ("variant", index(variant.index())),
        ("field", index(field.index())),
        ("saved", index(saved.index())),
        ("wrapper", Json::Str(coverage::id(tcx, wrapper.did()))),
        ("constructor", ctor.json(tcx)),
        ("into_future", into.json(tcx)),
        ("store", block(store)),
        ("pin", pin.json(tcx)),
        // The reborrow is in the poll block, with no intermediate blocks.
        ("context", Json::Arr(Vec::new())),
        ("poll", poll.json(tcx)),
        ("switch", block(poll.next)),
        ("fallback", block(targets.otherwise())),
        ("pending", path(pending)),
        ("ready", path(ready)),
        ("resume", path(vec![resume])),
    ]))
}

fn capture<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    if body.arg_count != 2 || body.coroutine_layout_raw().is_none() {
        return None;
    }
    let entry = entry(tcx, body)?;
    // Reconcile the specialized trace with the ordinary call collector and
    // the compiler traversal, including normal blocks outside this await.
    let normal = || mir::traversal::preorder(body).filter(|(_, data)| !data.is_cleanup);
    let sites: Vec<_> = normal()
        .filter_map(|(bb, _)| site(tcx, body, &entry, bb))
        .collect();
    if sites.is_empty() {
        return None;
    }
    let mut cfg = Vec::new();
    for (bb, data) in normal() {
        let successors = data
            .terminator()
            .successors()
            .filter(|b| !body.basic_blocks[*b].is_cleanup);
        cfg.push(Json::Arr(
            std::iter::once(bb).chain(successors).map(block).collect(),
        ));
    }
    let def = body.source.def_id();
    let env = ty::TypingEnv::post_analysis(tcx, def);
    let inventory = edges::collect(tcx, env, body, &HashSet::new(), &HashMap::new());
    let dispatch = entry
        .dispatch
        .iter()
        .map(|(tag, b)| Json::Arr(vec![Json::Uint(tag), block(b)]))
        .collect();
    Some(Json::obj(vec![
        ("stage", Json::Str(MIR_STAGE.into())),
        ("def_hash", Json::Str(coverage::id(tcx, def))),
        ("provider", Json::Str(origins::safety_provider(tcx, def))),
        (
            "mir_sha256",
            Json::Str(safety_analysis::compute_mir_sha256(tcx, body)),
        ),
        ("block_count", index(cfg.len())),
        ("cfg", Json::Arr(cfg)),
        ("dispatch", Json::Arr(dispatch)),
        ("interaction_sites", Json::Arr(inventory.sites)),
        ("sites", Json::Arr(sites)),
    ]))
}
