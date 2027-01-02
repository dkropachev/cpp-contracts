//! Observe instantiated drop glue for an owned trait object. The dynamic
//! destructor remains an unknown drop. Neither a future's source MIR nor
//! the method's display name can tell us which paths invoke Box::drop.
use super::*;
use cleanup::{block, unwind};
use mir::ProjectionElem::{Deref, Field};
use poll_instances::identity;
use rustc_span::def_id::DefId;
use specialization::fingerprint;
use ty::{Instance, InstanceKind, ShimKind, TypingEnv};

fn id(tcx: TyCtxt<'_>, def: DefId) -> Json {
    Json::Str(coverage::id(tcx, def))
}

fn local(l: Local) -> Json {
    Json::Uint(l.index() as u128)
}

fn resolve<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<Instance<'tcx>> {
    let instance =
        Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), def, args).ok()??;
    matches!(instance.def, InstanceKind::Item(_)).then_some(instance)
}

// Infer the unique ownership path from the declaration, independently of
// the projection in the shim. The pinned compiler's Unique<T> is a transparent
// core structure containing just NonNull<T> and PhantomData<T>. There is no
// lang item for Unique. Custom allocators and ambiguous layouts stay open.
fn ownership<'tcx>(tcx: TyCtxt<'tcx>, boxed: Ty<'tcx>, pointee: Ty<'tcx>) -> Option<[DefId; 2]> {
    let TyKind::Adt(adt, args) = *boxed.kind() else {
        return None;
    };
    let lang = tcx.lang_items();
    if !boxed.is_box_global(tcx) || adt.non_enum_variant().fields.len() != 2 {
        return None;
    }
    let mut path = None;
    let mut global = None;
    for field in &adt.non_enum_variant().fields {
        let outer = field.ty(tcx, args).skip_norm_wip();
        let TyKind::Adt(owner, inner) = *outer.kind() else {
            return None;
        };
        if owner.did() == lang.global_alloc_ty()? {
            if global.replace(field.did).is_some() {
                return None;
            }
            continue;
        }
        if !owner.is_struct()
            || !owner.repr().transparent()
            || owner.did().krate != lang.non_null_trait()?.krate
            || inner.len() != 1
            || inner.types().next()? != pointee
            || owner.non_enum_variant().fields.len() != 2
        {
            return None;
        }
        for member in &owner.non_enum_variant().fields {
            let ty = member.ty(tcx, inner).skip_norm_wip();
            let TyKind::Adt(leaf, types) = *ty.kind() else {
                return None;
            };
            if types.len() != 1 || types.types().next()? != pointee {
                return None;
            }
            if leaf.did() == lang.phantom_data()? {
                continue;
            }
            if leaf.did() != lang.non_null_trait()?
                || path.replace([field.did, member.did]).is_some()
            {
                return None;
            }
        }
    }
    global?;
    path
}

struct Glue<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    emitted: &'a HashSet<Instance<'tcx>>,
}

impl<'tcx> Glue<'_, 'tcx> {
    fn local_type(&self, l: Local) -> Ty<'tcx> {
        self.body.local_decls[l].ty
    }

    // A projection must carry both the observed field identity and the
    // instantiated field type from its declaration. Local numbers alone
    // do not distinguish the owner from the allocator or a sibling field.
    fn path(&self, place: Place<'tcx>, pointee: Ty<'tcx>) -> Option<Vec<Json>> {
        let TyKind::Ref(_, mut ty, mode) = *self.local_type(place.local).kind() else {
            return None;
        };
        let [Deref, fields @ ..] = place.projection.as_ref() else {
            return None;
        };
        if !mode.is_mut() {
            return None;
        }
        let mut observed = Vec::new();
        for projection in fields {
            let Field(i, actual) = projection else {
                return None;
            };
            let TyKind::Adt(adt, args) = *ty.kind() else {
                return None;
            };
            if !adt.is_struct() {
                return None;
            }
            let member = adt.non_enum_variant().fields.get(*i)?;
            ty = member.ty(self.tcx, args).skip_norm_wip();
            if ty != *actual {
                return None;
            }
            observed.push(id(self.tcx, member.did));
        }
        let TyKind::Adt(adt, args) = *ty.kind() else {
            return None;
        };
        (adt.did() == self.tcx.lang_items().non_null_trait()? && args.types().next()? == pointee)
            .then_some(observed)
    }

    fn effect(&self, stmt: &StatementKind<'tcx>) -> Option<Json> {
        let StatementKind::Assign(a) = stmt else {
            return None;
        };
        let dest = a.0.as_local()?;
        match &a.1 {
            Rvalue::Cast(mir::CastKind::Transmute, Operand::Copy(src), ptr) => {
                let TyKind::RawPtr(pointee, mode) = *ptr.kind() else {
                    return None;
                };
                if mode.is_mut() || self.local_type(dest) != *ptr {
                    return None;
                }
                Some(Json::obj(vec![
                    ("kind", Json::Str("transmute".into())),
                    ("dest", local(dest)),
                    ("source", local(src.local)),
                    ("fields", Json::Arr(self.path(*src, pointee)?)),
                    ("pointee", fingerprint(self.tcx, pointee)),
                ]))
            }
            Rvalue::Use(Operand::Copy(src), _)
                if self.local_type(src.as_local()?) == self.local_type(dest) =>
            {
                Some(Json::obj(vec![
                    ("kind", Json::Str("copy".into())),
                    ("dest", local(dest)),
                    ("source", local(src.local)),
                ]))
            }
            _ => None,
        }
    }

    fn transfer(&self, term: &TerminatorKind<'tcx>) -> Option<Vec<(&'static str, Json)>> {
        let mut row = Vec::new();
        let kind = match term {
            TerminatorKind::Drop {
                place,
                target,
                unwind: u,
                replace: false,
                drop: None,
            } => {
                let TyKind::RawPtr(pointee, mode) = *self.local_type(place.local).kind() else {
                    return None;
                };
                if mode.is_mut() || !matches!(place.projection.as_ref(), [Deref]) {
                    return None;
                }
                row.extend([
                    ("pointer", local(place.local)),
                    ("pointee", fingerprint(self.tcx, pointee)),
                    ("normal", block(*target)),
                    ("unwind", unwind(*u)),
                ]);
                "drop"
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                unwind: u,
                ..
            } => {
                let [arg] = args.as_ref() else {
                    return None;
                };
                let Operand::Move(receiver) = arg.node else {
                    return None;
                };
                let receiver = receiver.as_local()?;
                let dest = destination.as_local()?;
                let TyKind::Ref(_, owner, mode) = *self.local_type(receiver).kind() else {
                    return None;
                };
                if !matches!(func, Operand::Constant(_))
                    || !mode.is_mut()
                    || !self.local_type(dest).is_unit()
                {
                    return None;
                }
                let TyKind::FnDef(method, types) = *func.ty(self.body, self.tcx).kind() else {
                    return None;
                };
                let inst = resolve(self.tcx, method, types.skip_binder())?;
                row.extend([
                    ("callee", identity(self.tcx, inst, self.emitted)),
                    ("receiver", local(receiver)),
                    ("box_type", fingerprint(self.tcx, owner)),
                    ("dest", local(dest)),
                    ("normal", target.map_or(Json::Null, block)),
                    ("unwind", unwind(*u)),
                ]);
                "call"
            }
            TerminatorKind::UnwindResume => "resume",
            TerminatorKind::UnwindTerminate(_) => "abort",
            TerminatorKind::Return => "return",
            TerminatorKind::Goto { .. } => "goto",
            TerminatorKind::Unreachable => "unreachable",
            _ => return None,
        };
        row.push(("kind", Json::Str(kind.into())));
        Some(row)
    }

    fn blocks(&self) -> Json {
        let mut blocks = Vec::new();
        for (bb, data) in self.body.basic_blocks.iter_enumerated() {
            let term = data.terminator();
            let mut row = self.transfer(&term.kind).unwrap_or_else(|| {
                vec![
                    ("kind", Json::Str("unsupported".into())),
                    ("fingerprint", fingerprint(self.tcx, &term.kind)),
                ]
            });
            let statements = data
                .statements
                .iter()
                .map(|s| {
                    self.effect(&s.kind).unwrap_or_else(|| {
                        Json::obj(vec![
                            ("kind", Json::Str("unsupported".into())),
                            ("fingerprint", fingerprint(self.tcx, &s.kind)),
                        ])
                    })
                })
                .collect();
            row.extend([
                ("block", block(bb)),
                ("cleanup", Json::Bool(data.is_cleanup)),
                ("statements", Json::Arr(statements)),
                (
                    "successors",
                    Json::Arr(term.successors().map(block).collect()),
                ),
            ]);
            blocks.push(Json::obj(row));
        }
        Json::Arr(blocks)
    }
}

pub(super) fn capture<'tcx>(
    tcx: TyCtxt<'tcx>,
    inst: Instance<'tcx>,
    body: &Body<'tcx>,
    shim: &str,
    digest: &str,
    emitted: &HashSet<Instance<'tcx>>,
) -> Option<Json> {
    let InstanceKind::Shim(ShimKind::DropGlue(def, Some(boxed))) = inst.def else {
        return None;
    };
    let lang = tcx.lang_items();
    let pointee = boxed.boxed_ty()?;
    let adt = boxed.ty_adt_def()?;
    let mut arguments = body.args_iter();
    let argument = arguments.next()?;
    if arguments.next().is_some() {
        return None;
    }
    let TyKind::Ref(_, input, mode) = *body.local_decls[argument].ty.kind() else {
        return None;
    };
    if def != lang.drop_glue_fn()?
        || boxed != inst.args.type_at(0)
        || adt.did() != lang.owned_box()?
        || !matches!(pointee.kind(), TyKind::Dynamic(..))
        || !body.return_ty().is_unit()
        || !mode.is_mut()
        || input != boxed
    {
        return None;
    }
    let drop_trait = lang.drop_trait()?;
    // Drop also declares a pinned receiver. Select exactly the &mut Self
    // method of the language trait, separately from the actual shim calls.
    let args = tcx.mk_args(&[boxed.into()]);
    let mut methods = tcx
        .associated_items(drop_trait)
        .in_definition_order()
        .filter(|m| {
            if !m.is_fn() || tcx.generics_of(m.def_id).count() != args.len() {
                return false;
            }
            let sig = tcx.fn_sig(m.def_id).instantiate(tcx, args).skip_binder();
            let [receiver] = sig.inputs() else {return false;};
            sig.output().is_unit()
                && matches!(receiver.kind(), TyKind::Ref(_, ty, mode) if mode.is_mut() && *ty == boxed)
        });
    let method = methods.next()?.def_id;
    if methods.next().is_some() {
        return None;
    }
    let destructor = resolve(tcx, method, args)?;
    if destructor.def_id() != adt.destructor(tcx)?.did {
        return None;
    }
    let path = ownership(tcx, boxed, pointee)
        .into_iter()
        .flatten()
        .map(|f| id(tcx, f))
        .collect();
    let graph = Glue { tcx, body, emitted };
    Some(Json::obj(vec![
        ("shim", Json::Str(shim.into())),
        ("mir_sha256", Json::Str(digest.into())),
        ("glue", identity(tcx, inst, emitted)),
        ("destructor", identity(tcx, destructor, emitted)),
        ("box_def", id(tcx, adt.did())),
        ("drop_trait", id(tcx, drop_trait)),
        ("drop_method", id(tcx, method)),
        ("box_type", fingerprint(tcx, boxed)),
        ("pointee", fingerprint(tcx, pointee)),
        ("field_path", Json::Arr(path)),
        ("argument", local(argument)),
        ("entry", block(mir::START_BLOCK)),
        ("block_count", Json::Uint(body.basic_blocks.len() as u128)),
        ("blocks", graph.blocks()),
    ]))
}
