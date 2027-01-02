//! Close synchronous MIR graphs over compiler-selected item bodies. No
//! diagnostic name or safety verdict supplies a return edge.
mod guards;

use super::*;
use crate::coverage::id;
use rustc_hir::def::DefKind;
use rustc_middle::mir::visit::{PlaceContext, Visitor as MirVisitor};
use rustc_middle::ty::{Instance, InstanceKind, TypingEnv};
use rustc_span::def_id::DefId;
use std::collections::{BTreeSet, VecDeque};

fn number(n: usize) -> Json {
    Json::Uint(n as u128)
}

// Inlined external MIR has no local HIR unsafe-block inventory. Do not
// infer normal return through raw dereferences, unchecked arithmetic,
// TLS initialization or non-diverging intrinsics such as assume.
struct Unsupported<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    found: bool,
}

impl<'tcx> MirVisitor<'tcx> for Unsupported<'_, 'tcx> {
    fn visit_place(&mut self, p: &Place<'tcx>, _: PlaceContext, _: mir::Location) {
        let mut base = mir::PlaceTy::from_ty(self.body.local_decls[p.local].ty);
        for step in p.projection {
            use mir::ProjectionElem::*;
            self.found |= match (step, base.ty.kind()) {
                (Deref, TyKind::RawPtr(..)) | (UnwrapUnsafeBinder(_), _) => true,
                (Field(..), TyKind::Adt(adt, _)) => unsupported_adt(*adt),
                _ => false,
            };
            base = base.projection_ty(self.tcx, step);
        }
    }

    fn visit_const_operand(&mut self, op: &mir::ConstOperand<'tcx>, _: mir::Location) {
        if let Some(def) = op.check_static_ptr(self.tcx) {
            self.found |= self.tcx.is_foreign_item(def)
                || matches!(
                    self.tcx.def_kind(def), DefKind::Static { mutability, .. } if mutability.is_mut()
                );
        }
    }

    fn visit_rvalue(&mut self, value: &Rvalue<'tcx>, loc: mir::Location) {
        use BinOp::*;
        if let Rvalue::Aggregate(kind, _) = value {
            if let mir::AggregateKind::Adt(def, ..) = **kind {
                self.found |= unsupported_adt(self.tcx.adt_def(def));
            }
        }
        self.found |= matches!(
            value,
            Rvalue::ThreadLocalRef(_)
                | Rvalue::WrapUnsafeBinder(..)
                | Rvalue::Cast(mir::CastKind::Transmute, ..)
                | Rvalue::BinaryOp(
                    Offset
                        | AddUnchecked
                        | SubUnchecked
                        | MulUnchecked
                        | ShlUnchecked
                        | ShrUnchecked,
                    _
                )
        );
        self.super_rvalue(value, loc);
    }
}

fn unsupported_adt(adt: ty::AdtDef<'_>) -> bool {
    adt.is_union()
        || adt
            .variants()
            .iter()
            .any(|variant| variant.has_unsafe_fields())
}

fn safe_item(tcx: TyCtxt<'_>, instance: Instance<'_>) -> bool {
    let InstanceKind::Item(def) = instance.def else {
        return false;
    };
    if !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
        || tcx.asyncness(def).is_async()
        || tcx.is_foreign_item(def)
    {
        return false;
    }
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    !sig.safety().is_unsafe() && sig.abi().is_rustic_abi()
}

// Eliminate an otherwise edge only when every tag occurs explicitly.
// Read a fresh discriminant immediately before this switch. In particular
// an arbitrary integer with the same type is not an enum discriminant.
pub(super) fn exhausted<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    discr: &Operand<'tcx>,
    targets: &mir::SwitchTargets,
) -> Option<Json> {
    let default = targets.otherwise();
    let block = &body.basic_blocks[default];
    if !matches!(block.terminator().kind, TerminatorKind::Unreachable)
        || !block.statements.is_empty()
        || targets.iter().any(|(_, dest)| dest == default)
    {
        return None;
    }
    let place = discr.place()?.as_local()?;
    let StatementKind::Assign(assign) = &body.basic_blocks[bb].statements.last()?.kind else {
        return None;
    };
    let Rvalue::Discriminant(source) = assign.1 else {
        return None;
    };
    let TyKind::Adt(adt, _) = source.ty(body, tcx).ty.kind() else {
        return None;
    };
    if assign.0.as_local() != Some(place) || !adt.is_enum() {
        return None;
    }
    let actual: BTreeSet<_> = targets.iter().map(|(v, _)| v).collect();
    let tags: BTreeSet<_> = adt.discriminants(tcx).map(|(_, d)| d.val).collect();
    if actual.is_empty() || actual != tags {
        return None;
    }
    Some(Json::obj(vec![
        ("definition", Json::Str(id(tcx, adt.did()))),
        (
            "tags",
            Json::Arr(tags.iter().map(|v| Json::Str(v.to_string())).collect()),
        ),
    ]))
}

struct Builder<'tcx> {
    tcx: TyCtxt<'tcx>,
    active: HashSet<DefId>,
    finished: HashMap<Instance<'tcx>, usize>,
    graphs: Vec<Json>,
    remaining: usize,
}

impl<'tcx> Builder<'tcx> {
    fn callee(
        &mut self,
        func: &Operand<'tcx>,
        body: &Body<'tcx>,
    ) -> Option<(usize, Instance<'tcx>)> {
        let tcx = self.tcx;
        let TyKind::FnDef(def, args) = *func.ty(body, tcx).kind() else {
            return None;
        };
        let args = args.skip_binder();
        if args.has_non_region_param() || args.has_aliases() {
            return None;
        }
        let env = TypingEnv::fully_monomorphized();
        let instance = Instance::try_resolve(tcx, env, def, args).ok()??;
        let InstanceKind::Item(def) = instance.def else {
            return None;
        };
        if let Some(&index) = self.finished.get(&instance) {
            return Some((index, instance));
        }
        if !safe_item(tcx, instance)
            || instance.args.has_non_region_param()
            || instance.args.has_aliases()
            || !tcx.is_mir_available(def)
            || self.active.len() >= 12
            || !self.active.insert(def)
        {
            return None;
        }
        let (original, stage) = if let Some(local) = def.as_local() {
            let stored = tcx.mir_drops_elaborated_and_const_checked(local);
            if stored.is_stolen() || body_contains_unsafe(tcx, local) {
                return None;
            }
            (stored.borrow().clone(), MIR_STAGE)
        } else {
            (tcx.optimized_mir(def).clone(), "optimized_mir")
        };
        if original.basic_blocks.len() > self.remaining {
            return None;
        }
        let called = instance
            .try_instantiate_mir_and_normalize_erasing_regions(
                tcx,
                env,
                ty::EarlyBinder::bind(tcx, original),
            )
            .ok()?;
        if called.source.def_id() != def {
            return None;
        }
        let index = self.graph(
            &called,
            stage,
            specialization::fingerprint(tcx, instance.args),
        )?;
        self.active.remove(&def);
        self.finished.insert(instance, index);
        Some((index, instance))
    }

    fn graph(&mut self, body: &Body<'tcx>, stage: &str, substitution: Json) -> Option<usize> {
        let tcx = self.tcx;
        let definition = body.source.def_id();
        self.remaining = self.remaining.checked_sub(body.basic_blocks.len())?;
        let mut queue = VecDeque::from([mir::START_BLOCK]);
        let mut seen = HashSet::new();
        let mut rows = Vec::new();
        // Even an inlined unsafe function reduced to a plain copy must
        // satisfy the same admission check as an explicit call.
        if body.source_scopes.iter().any(|s| {
            s.inlined
                .is_some_and(|(instance, _)| !safe_item(tcx, instance))
        }) {
            return None;
        }
        let mut unsupported = Unsupported {
            tcx,
            body,
            found: false,
        };
        while let Some(bb) = queue.pop_front() {
            if !seen.insert(bb) {
                continue;
            }
            let data = &body.basic_blocks[bb];
            unsupported.visit_basic_block_data(bb, data);
            if data.is_cleanup
                || unsupported.found
                || data
                    .statements
                    .iter()
                    .any(|s| matches!(s.kind, StatementKind::Intrinsic(_)))
            {
                return None;
            }
            let mut push = |dest: BasicBlock| {
                queue.push_back(dest);
                number(dest.index())
            };
            let exit = match &data.terminator().kind {
                TerminatorKind::Return => Json::Str("Return".into()),
                TerminatorKind::Goto { target } => Json::obj(vec![("Jump", push(*target))]),
                TerminatorKind::SwitchInt { discr, targets } => {
                    let arms = targets
                        .iter()
                        .map(|(tag, dest)| Json::Arr(vec![Json::Str(tag.to_string()), push(dest)]))
                        .collect();
                    let tags = exhausted(tcx, body, bb, discr, targets);
                    let default = targets.otherwise();
                    let otherwise = if tags.is_some() {
                        number(default.index())
                    } else {
                        push(default)
                    };
                    Json::obj(vec![(
                        "Switch",
                        Json::obj(vec![
                            ("arms", Json::Arr(arms)),
                            ("otherwise", otherwise),
                            ("exhaustive", tags.unwrap_or(Json::Null)),
                        ]),
                    )])
                }
                TerminatorKind::Drop { place, target, .. }
                    if !place.ty(body, tcx).ty.needs_drop(tcx, body.typing_env(tcx)) =>
                {
                    Json::obj(vec![("Jump", push(*target))])
                }
                TerminatorKind::Assert { target, .. } => {
                    let exit = guards::extract(tcx, body, bb)?;
                    queue.push_back(*target);
                    exit
                }
                TerminatorKind::Call {
                    func,
                    destination,
                    target: Some(target),
                    ..
                } if scalar_calls::unsigned_saturating_sub(tcx, body, &data.terminator().kind) => {
                    // The wrapper has exactly one intrinsic and one normal return.
                    // Preserve the wrapper identity and the caller's continuation.
                    let TyKind::FnDef(def, _) = *func.ty(body, tcx).kind() else {
                        return None;
                    };
                    let TyKind::Uint(kind) = destination.ty(body, tcx).ty.kind() else {
                        return None;
                    };
                    let width = kind
                        .bit_width()
                        .unwrap_or(tcx.data_layout.pointer_size().bits());
                    let mir = safety_analysis::compute_mir_sha256(tcx, tcx.optimized_mir(def));
                    Json::obj(vec![(
                        "SaturatingSub",
                        Json::obj(vec![
                            ("target", push(*target)),
                            ("width", Json::Uint(width.into())),
                            ("definition", Json::Str(id(tcx, def))),
                            ("provider", Json::Str(origins::safety_provider(tcx, def))),
                            ("mir", Json::Str(mir)),
                        ]),
                    )])
                }
                TerminatorKind::Call {
                    func,
                    target: Some(target),
                    ..
                } => {
                    let (index, instance) = self.callee(func, body)?;
                    let def = instance.def_id();
                    Json::obj(vec![(
                        "Call",
                        Json::obj(vec![
                            ("callee", number(index)),
                            ("target", push(*target)),
                            ("definition", Json::Str(id(tcx, def))),
                            ("provider", Json::Str(origins::safety_provider(tcx, def))),
                            (
                                "substitution",
                                specialization::fingerprint(tcx, instance.args),
                            ),
                        ]),
                    )])
                }
                _ => return None,
            };
            rows.push(Json::Arr(vec![number(bb.index()), exit]));
        }
        // Inventory each body's reachable assertions directly from MIR in
        // block order, independently of the exits serialized above.
        let mut checked_asserts = Vec::new();
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if seen.contains(&bb) && matches!(data.terminator().kind, TerminatorKind::Assert { .. })
            {
                checked_asserts.push(Json::Arr(vec![
                    number(bb.index()),
                    guards::extract(tcx, body, bb)?,
                ]));
            }
        }
        let index = self.graphs.len();
        self.graphs.push(Json::obj(vec![
            ("definition", Json::Str(id(tcx, definition))),
            (
                "provider",
                Json::Str(origins::safety_provider(tcx, definition)),
            ),
            ("substitution", substitution),
            ("stage", Json::Str(stage.into())),
            (
                "mir",
                Json::Str(safety_analysis::compute_mir_sha256(tcx, body)),
            ),
            ("checked_asserts", Json::Arr(checked_asserts)),
            ("blocks", Json::Arr(rows)),
        ]));
        Some(index)
    }
}

pub(super) fn extract<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<Json> {
    let def = body.source.def_id();
    if !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let mut builder = Builder {
        tcx,
        active: HashSet::from([def]),
        finished: HashMap::new(),
        graphs: vec![],
        remaining: 256,
    };
    builder.graph(body, MIR_STAGE, Json::Null)?;
    Some(Json::Arr(builder.graphs))
}
