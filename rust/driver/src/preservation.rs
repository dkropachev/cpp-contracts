//! Serialize the typed source tree without consulting MIR, including
//! expression evaluation order, lexical scopes and resolved identities.
use super::*;
use rustc_ast::LitKind;
use rustc_hir::{def::Res, Expr, ExprKind, Pat, PatKind, StmtKind};
use rustc_span::def_id::DefId;

fn slot(id: rustc_hir::HirId) -> Json {
    Json::Uint(id.local_id.as_u32().into())
}

fn binding(pat: &Pat<'_>) -> Option<Json> {
    let PatKind::Binding(mode, id, ident, None) = pat.kind else {
        return None;
    };
    if mode.0 != rustc_hir::ByRef::No {
        return None;
    }
    Some(Json::obj(vec![
        ("local", slot(id)),
        ("name", Json::Str(ident.to_string())),
    ]))
}

struct Source<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: &'tcx ty::TypeckResults<'tcx>,
    instance: Option<ty::Instance<'tcx>>,
}

impl<'tcx> Source<'tcx> {
    fn ty(&self, ty: Ty<'tcx>) -> Option<Json> {
        let ty = match self.instance {
            Some(instance) => instance
                .try_instantiate_mir_and_normalize_erasing_regions(
                    self.tcx,
                    ty::TypingEnv::fully_monomorphized(),
                    ty::EarlyBinder::bind(self.tcx, ty),
                )
                .ok()?,
            None => ty,
        };
        Some(Json::Str(ty.to_string()))
    }

    fn call(
        &self,
        id: DefId,
        args: impl Iterator<Item = &'tcx Expr<'tcx>>,
    ) -> Option<Vec<(&'static str, Json)>> {
        let tcx = self.tcx;
        let lang = tcx.lang_items();
        if !id.is_local()
            && ![lang.slice_len_fn(), lang.owned_box()]
                .into_iter()
                .flatten()
                .any(|item| item.krate == id.krate)
        {
            return None;
        }
        Some(vec![
            ("callee", Json::Str(tcx.def_path_str(id))),
            ("crate", Json::Str(tcx.crate_name(id.krate).to_string())),
            ("def_hash", Json::Str(tcx.def_path_hash(id).0.to_string())),
            ("internal", Json::Bool(id.is_local())),
            (
                "args",
                Json::Arr(args.map(|a| self.expr(a)).collect::<Option<_>>()?),
            ),
        ])
    }

    fn expr(&self, e: &'tcx Expr<'tcx>) -> Option<Json> {
        self.typed(e, false)
    }

    fn typed(&self, e: &'tcx Expr<'tcx>, slice_base: bool) -> Option<Json> {
        // Autoderef, unsizing and other invisible coercions need their own rules.
        let ty = self.types.expr_ty(e);
        if slice_base {
            // Builtin indexing and slice::len dereference the byte slice
            // reference and may reborrow it. No user-defined receiver.
            if !matches!(ty.kind(), TyKind::Ref(_, inner, _) if matches!(inner.kind(),
                TyKind::Slice(t) if *t == self.tcx.types.u8))
            {
                return None;
            }
        } else if !ty.is_never() && !self.types.expr_adjustments(e).is_empty() {
            return None;
        }
        let mut fields = match e.kind {
            ExprKind::Block(block, None) => {
                let mut statements = Vec::new();
                for stmt in block.stmts {
                    statements.push(match stmt.kind {
                        StmtKind::Let(l) if l.els.is_none() => Json::obj(vec![
                            ("let", binding(l.pat)?),
                            ("init", self.expr(l.init?)?),
                        ]),
                        StmtKind::Expr(x) | StmtKind::Semi(x) => self.expr(x)?,
                        _ => return None,
                    });
                }
                vec![
                    ("statements", Json::Arr(statements)),
                    (
                        "tail",
                        match block.expr {
                            Some(x) => self.expr(x)?,
                            None => Json::Null,
                        },
                    ),
                ]
            }
            ExprKind::Tup(fields) => vec![(
                "tuple",
                Json::Arr(fields.iter().map(|x| self.expr(x)).collect::<Option<_>>()?),
            )],
            ExprKind::Field(x, field)
                if matches!(self.types.expr_ty(x).kind(), TyKind::Tuple(_)) =>
            {
                vec![
                    ("base", self.expr(x)?),
                    ("field", Json::Uint(field.name.as_str().parse().ok()?)),
                ]
            }
            ExprKind::DropTemps(x) => vec![("temporary", self.expr(x)?)],
            ExprKind::If(c, t, f) => vec![
                ("if", self.expr(c)?),
                ("then", self.expr(t)?),
                (
                    "else",
                    match f {
                        Some(x) => self.expr(x)?,
                        None => Json::Null,
                    },
                ),
            ],
            ExprKind::Ret(Some(x)) => vec![("return", self.expr(x)?)],
            ExprKind::Assign(place, value, _) => {
                vec![("assign", self.expr(place)?), ("value", self.expr(value)?)]
            }
            ExprKind::Path(ref path) => {
                let Res::Local(id) = self.types.qpath_res(path, e.hir_id) else {
                    return None;
                };
                vec![("local", slot(id))]
            }
            ExprKind::Lit(lit) => vec![(
                "literal",
                match lit.node {
                    LitKind::Int(n, _) => Json::Uint(n.get()),
                    LitKind::Bool(b) => Json::Bool(b),
                    _ => return None,
                },
            )],
            ExprKind::Binary(op, a, b) if self.types.type_dependent_def_id(e.hir_id).is_none() => {
                vec![
                    ("binary", Json::Str(op.node.as_str().into())),
                    ("left", self.expr(a)?),
                    ("right", self.expr(b)?),
                ]
            }
            ExprKind::Unary(rustc_hir::UnOp::Deref, x)
                if self.types.type_dependent_def_id(e.hir_id).is_none() =>
            {
                vec![("deref", self.expr(x)?)]
            }
            ExprKind::Cast(x, _) => vec![("cast", self.expr(x)?)],
            ExprKind::Call(callee, args) => {
                let TyKind::FnDef(id, _) = self.types.expr_ty(callee).kind() else {
                    return None;
                };
                if !matches!(callee.kind, ExprKind::Path(..)) {
                    return None;
                }
                self.call(*id, args.iter())?
            }
            ExprKind::Index(base, index, _)
                if self.types.type_dependent_def_id(e.hir_id).is_none() =>
            {
                vec![
                    ("slice", self.typed(base, true)?),
                    ("index", self.expr(index)?),
                ]
            }
            ExprKind::MethodCall(_, receiver, [], _)
                if Some(self.types.type_dependent_def_id(e.hir_id)?)
                    == self.tcx.lang_items().slice_len_fn() =>
            {
                vec![("length", self.typed(receiver, true)?)]
            }
            ExprKind::MethodCall(_, receiver, args, _) => self.call(
                self.types.type_dependent_def_id(e.hir_id)?,
                std::iter::once(receiver).chain(args),
            )?,
            _ => return None,
        };
        fields.push(("type", self.ty(ty)?));
        Some(Json::obj(fields))
    }
}

pub(super) fn capture(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<Json> {
    capture_instance(tcx, id, None)
}

pub(super) fn capture_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: LocalDefId,
    instance: Option<ty::Instance<'tcx>>,
) -> Option<Json> {
    let body = tcx.hir_body_owned_by(id);
    let source = Source {
        tcx,
        types: tcx.typeck(id),
        instance,
    };
    let mut args = Vec::new();
    for arg in body.params {
        args.push(Json::obj(vec![
            ("binding", binding(arg.pat)?),
            ("type", source.ty(source.types.pat_ty(arg.pat))?),
        ]));
    }
    Some(Json::obj(vec![
        ("parameters", Json::Arr(args)),
        ("body", source.expr(body.value)?),
    ]))
}
