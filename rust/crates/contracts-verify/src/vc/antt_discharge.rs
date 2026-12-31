//! Constructive dual-kernel AnTT discharge for proved symbolic verification conditions.
//!
//! Emit the universally quantified VC, or a conservative linear projection
//! of it. Solver strategies and traces carry no proof authority.
mod linearize;

use contracts_antt::AnTTProjectInput;
use contracts_ir::{CfgFunction, OverflowMode};
use contracts_schema::canonical_json_sha256;
use std::collections::{BTreeMap, BTreeSet};

use crate::error::VerifyError;
use crate::vc::expr::{int_bounds, ArithOp, CmpOp, VcExpr, VcType};
use crate::vc::solver::VcOutcome;
use crate::vc::vcgen::VerificationCondition;
use crate::vc::VcResult;

/// Classification of the constructive AnTT discharge emitted for one proved VC.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnTTDischargeTier {
    /// Independently kernel-verified universal theorem over `native.Int.ℤ` (`omega linear`).
    KernelOmegaLinear,
    /// Kernel theorem over a stronger, linear obligation.
    KernelLinearProjection,
}

/// Summary of generated AnTT theorems for a function's proved VCs.
#[derive(Debug, Clone)]
pub struct VcAnTTProject {
    pub project: AnTTProjectInput,
    pub theorem_tiers: BTreeMap<String, AnTTDischargeTier>,
    pub vc_bundle_sha256: String,
}

/// Build a self-contained, zero-axiom, zero-hole dual-kernel [`AnTTProjectInput`]
/// constructively discharging every proved [`VcResult`] of `cfg`.
///
/// Fails closed if `results` is empty or if ANY VC in `results` is not `VcOutcome::Proved`.
pub fn build_vc_antt_project(
    project_name: &str,
    cfg: &CfgFunction,
    results: &[VcResult],
) -> Result<VcAnTTProject, VerifyError> {
    if results.is_empty() {
        return Err(VerifyError::IntegrityViolation(format!(
            "cannot build semantic VC AnTT proof for `{}`: zero verification conditions generated",
            cfg.symbol
        )));
    }

    let cfg_fp = cfg.compute_fingerprint()?;
    let bundle_digest = canonical_json_sha256(&(&cfg.id, &cfg.symbol, &cfg_fp, results))?;

    let mut project = AnTTProjectInput::new(project_name);
    let mut theorem_tiers = BTreeMap::new();
    let mut body_decls = String::new();
    let mut used_int_syms: BTreeSet<&'static str> = BTreeSet::new();
    let mut used_logic_syms: BTreeSet<&'static str> = BTreeSet::new();
    let mut used_path_syms: BTreeSet<&'static str> = BTreeSet::new();

    for (idx, result) in results.iter().enumerate() {
        let thm_ident = format!("vc_{idx}");
        let full_name = format!("{project_name}.{thm_ident}");
        let (decl, tier) = emit_theorem(
            cfg,
            &thm_ident,
            result,
            &mut used_int_syms,
            &mut used_logic_syms,
            &mut used_path_syms,
        )?;
        body_decls.push_str(&decl);
        theorem_tiers.insert(full_name.clone(), tier);
        project.show_theorem(full_name);
    }

    let mut lib = format!(
        "-- Constructive Semantic VC Proof Module (Issue #633 / VC-4)\n\
         -- Function: {} ({})\n\
         -- CFG SHA-256: {cfg_fp}\n\
         -- VC Bundle SHA-256: {bundle_digest}\n\
         -- Theorem strength: semantic-vc-proved (zero axioms, zero holes)\n",
        cfg.symbol, cfg.id
    );

    if !used_int_syms.is_empty() {
        let list: Vec<&str> = used_int_syms.into_iter().collect();
        lib.push_str(&format!("from native.Int use {}\n", list.join(", ")));
    }
    if !used_logic_syms.is_empty() {
        let list: Vec<&str> = used_logic_syms.into_iter().collect();
        lib.push_str(&format!("from std.Logic use {}\n", list.join(", ")));
    }
    if !used_path_syms.is_empty() {
        let list: Vec<&str> = used_path_syms.into_iter().collect();
        lib.push_str(&format!("from std.Path use {}\n", list.join(", ")));
    }
    lib.push('\n');

    lib.push_str(&body_decls);
    project.add_file("src/Lib.antt", lib);

    Ok(VcAnTTProject {
        project,
        theorem_tiers,
        vc_bundle_sha256: bundle_digest,
    })
}

/// Build a single batched dual-kernel [`AnTTProjectInput`] for multiple functions'
/// proved VCs (used by `contracts-verify::cpp_functional` batch discharge).
pub fn build_batched_vc_antt_project(
    project_name: &str,
    evidence_digest: &str,
    items: &[(&CfgFunction, &[VcResult])],
) -> Result<AnTTProjectInput, VerifyError> {
    if items.is_empty() {
        return Err(VerifyError::IntegrityViolation(
            "cannot build batched semantic VC AnTT project with zero targets".to_string(),
        ));
    }

    let mut project = AnTTProjectInput::new(project_name);
    let mut body_decls = String::new();
    let mut used_int_syms: BTreeSet<&'static str> = BTreeSet::new();
    let mut used_logic_syms: BTreeSet<&'static str> = BTreeSet::new();
    let mut used_path_syms: BTreeSet<&'static str> = BTreeSet::new();

    for (fn_idx, (cfg, results)) in items.iter().enumerate() {
        if results.is_empty() {
            return Err(VerifyError::IntegrityViolation(format!(
                "cannot emit batched semantic VC theorem for `{}`: zero VCs",
                cfg.symbol
            )));
        }
        for (vc_idx, result) in results.iter().enumerate() {
            let thm_ident = format!("fn_{fn_idx}_vc_{vc_idx}");
            let (decl, _) = emit_theorem(
                cfg,
                &thm_ident,
                result,
                &mut used_int_syms,
                &mut used_logic_syms,
                &mut used_path_syms,
            )?;
            body_decls.push_str(&decl);
            project.show_theorem(format!("{project_name}.{thm_ident}"));
        }
    }

    let mut lib = format!(
        "-- Batched Constructive Semantic VC Proof Module (Issue #633 / VC-4)\n\
         -- Bound Evidence SHA-256: {evidence_digest}\n\
         -- Theorem strength: semantic-vc-proved (zero axioms, zero holes)\n"
    );

    if !used_int_syms.is_empty() {
        let list: Vec<&str> = used_int_syms.into_iter().collect();
        lib.push_str(&format!("from native.Int use {}\n", list.join(", ")));
    }
    if !used_logic_syms.is_empty() {
        let list: Vec<&str> = used_logic_syms.into_iter().collect();
        lib.push_str(&format!("from std.Logic use {}\n", list.join(", ")));
    }
    if !used_path_syms.is_empty() {
        let list: Vec<&str> = used_path_syms.into_iter().collect();
        lib.push_str(&format!("from std.Path use {}\n", list.join(", ")));
    }
    lib.push('\n');

    lib.push_str(&body_decls);
    project.add_file("src/Lib.antt", lib);
    Ok(project)
}

fn emit_theorem(
    cfg: &CfgFunction,
    name: &str,
    result: &VcResult,
    ints: &mut BTreeSet<&'static str>,
    logic: &mut BTreeSet<&'static str>,
    paths: &mut BTreeSet<&'static str>,
) -> Result<(String, AnTTDischargeTier), VerifyError> {
    let vc = &result.vc;
    if !matches!(result.outcome, VcOutcome::Proved(_)) {
        return Err(VerifyError::IntegrityViolation(format!(
            "cannot emit semantic VC theorem for `{}`: {} is not proved",
            cfg.symbol, vc.id
        )));
    }
    let mut emit = |obligation: &VerificationCondition| {
        try_emit_omega_linear_theorem(name, obligation, ints, logic, paths)
    };
    if let Some(decl) = emit(vc) {
        return Ok((decl, AnTTDischargeTier::KernelOmegaLinear));
    }
    if let Some(decl) = linearize::project(vc).and_then(|p| emit(&p)) {
        return Ok((decl, AnTTDischargeTier::KernelLinearProjection));
    }
    Err(VerifyError::IntegrityViolation(format!(
        "cannot express semantic VC theorem for `{}`: {} is outside the kernel fragment",
        cfg.symbol, vc.id
    )))
}

fn try_emit_omega_linear_theorem(
    thm_ident: &str,
    vc: &VerificationCondition,
    used_int_syms: &mut BTreeSet<&'static str>,
    used_logic_syms: &mut BTreeSet<&'static str>,
    used_path_syms: &mut BTreeSet<&'static str>,
) -> Option<String> {
    if vc.free_vars.len() > 24 || vc.premises.len() > 48 {
        return None;
    }
    // Reject array / opaque free variables in Tier 1.
    for ty in vc.free_vars.values() {
        if matches!(ty, VcType::Array { .. } | VcType::Opaque { .. }) {
            return None;
        }
    }

    let mut local_int: BTreeSet<&'static str> = BTreeSet::new();
    let mut local_logic: BTreeSet<&'static str> = BTreeSet::new();
    let mut local_path: BTreeSet<&'static str> = BTreeSet::new();

    // Every free variable (Int, Pointer, or Bool encoded as 0/1) is universally quantified over `ℤ`.
    let mut var_map: BTreeMap<String, String> = BTreeMap::new();
    let mut binders: Vec<String> = Vec::new();
    let mut extra_bool_premises: Vec<String> = Vec::new();

    for (idx, (orig_name, ty)) in vc.free_vars.iter().enumerate() {
        let antt_name = sanitize_antt_var(orig_name, idx);
        var_map.insert(orig_name.clone(), antt_name.clone());
        binders.push(antt_name.clone());
        if ty.is_bool() {
            local_int.insert("of_nat");
            local_path.insert("◌≡◌");
            local_logic.insert("◌⊎◌");
            extra_bool_premises.push(format!(
                "({antt_name} ≡ of_nat 0) ⊎ ({antt_name} ≡ of_nat 1)"
            ));
        }
    }

    let mut ctx = OmegaEmitCtx {
        var_map: &var_map,
        int_syms: &mut local_int,
        logic_syms: &mut local_logic,
        path_syms: &mut local_path,
        ite_splits: 0,
    };

    let mut hyp_types = extra_bool_premises;
    for p in &vc.premises {
        let expanded = expand_for_omega(p)?;
        let s = expanded.simplify();
        if s == VcExpr::BoolLit(true) {
            continue;
        }
        let p_str = ctx.emit_prop(&s, true)?;
        hyp_types.push(p_str);
    }

    let expanded_goal = expand_for_omega(&vc.goal)?;
    let goal_simp = expanded_goal.simplify();
    let goal_str = ctx.emit_prop(&goal_simp, false)?;

    // Ensure `ite` expansion did not blow up term size.
    if ctx.ite_splits > 8 {
        return None;
    }

    local_int.insert("ℤ");
    local_int.insert("linear");

    // Merge local imports into the module-level import sets.
    used_int_syms.extend(local_int);
    used_logic_syms.extend(local_logic);
    used_path_syms.extend(local_path);

    let mut type_parts = Vec::new();
    let mut arg_names = Vec::new();

    if !binders.is_empty() {
        type_parts.push(format!("({} : ℤ)", binders.join(" ")));
        arg_names.extend(binders);
    }
    for (hi, h) in hyp_types.iter().enumerate() {
        type_parts.push(format!("({h})"));
        arg_names.push(format!("h_{hi}"));
    }
    type_parts.push(format!("({goal_str})"));

    let sig = type_parts.join(" → ");
    let lhs = if arg_names.is_empty() {
        thm_ident.to_string()
    } else {
        format!("{thm_ident} {}", arg_names.join(" "))
    };
    let clean_clause = sanitize_comment(&vc.clause_text);
    let path_str: Vec<String> = vc.cfg_path.iter().map(ToString::to_string).collect();

    Some(format!(
        "-- VC: {} | kind: {} | path: [{}] | kernel-checked universal theorem\n\
         -- clause: {clean_clause}\n\
         pub {thm_ident} : {sig}\n\
         {lhs} = omega linear\n\n",
        vc.id,
        vc.kind.as_str(),
        path_str.join(" -> ")
    ))
}

/// Expand `BinaryFits`, `Fits`, `Modulo2Bits` unsigned `+`/`-`, and widening/same-width casts
/// into pure mathematical linear/boolean/ite expressions suitable for `native.Int` `omega linear`.
fn expand_for_omega(expr: &VcExpr) -> Option<VcExpr> {
    let s = expr.simplify();
    match s {
        VcExpr::BoolLit(_) | VcExpr::IntLit { .. } | VcExpr::NullLit | VcExpr::Var { .. } => {
            Some(s)
        }
        VcExpr::Not(e) => Some(VcExpr::not(expand_for_omega(&e)?).simplify()),
        VcExpr::And(items) => {
            let mut out = Vec::with_capacity(items.len());
            for i in items {
                out.push(expand_for_omega(&i)?);
            }
            Some(VcExpr::and(out).simplify())
        }
        VcExpr::Or(items) => {
            let mut out = Vec::with_capacity(items.len());
            for i in items {
                out.push(expand_for_omega(&i)?);
            }
            Some(VcExpr::or(out).simplify())
        }
        VcExpr::Implies(a, b) => {
            let la = expand_for_omega(&a)?;
            let lb = expand_for_omega(&b)?;
            Some(VcExpr::or(vec![VcExpr::not(la).simplify(), lb]).simplify())
        }
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ty,
        } => Some(
            VcExpr::Ite {
                cond: Box::new(expand_for_omega(&cond)?),
                then_e: Box::new(expand_for_omega(&then_e)?),
                else_e: Box::new(expand_for_omega(&else_e)?),
                ty,
            }
            .simplify(),
        ),
        VcExpr::Cmp { op, lhs, rhs } => {
            Some(VcExpr::cmp(op, expand_for_omega(&lhs)?, expand_for_omega(&rhs)?).simplify())
        }
        VcExpr::Fits {
            expr,
            target_bits,
            target_signed,
        } => {
            let e = expand_for_omega(&expr)?;
            let (lo, hi) = int_bounds(target_bits, target_signed);
            Some(
                VcExpr::and(vec![
                    VcExpr::cmp(CmpOp::Ge, e.clone(), VcExpr::int_lit(lo)),
                    VcExpr::cmp(CmpOp::Le, e, VcExpr::int_lit(hi)),
                ])
                .simplify(),
            )
        }
        VcExpr::BinaryFits {
            op,
            lhs,
            rhs,
            bits,
            signed,
        } => {
            let l = expand_for_omega(&lhs)?;
            let r = expand_for_omega(&rhs)?;
            let (lo, hi) = int_bounds(bits, signed);
            match op {
                ArithOp::Add | ArithOp::Sub => {
                    let exact = VcExpr::Arith {
                        op,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    };
                    Some(
                        VcExpr::and(vec![
                            VcExpr::cmp(CmpOp::Ge, exact.clone(), VcExpr::int_lit(lo)),
                            VcExpr::cmp(CmpOp::Le, exact, VcExpr::int_lit(hi)),
                        ])
                        .simplify(),
                    )
                }
                ArithOp::Mul => {
                    if l.as_int_lit().is_none() && r.as_int_lit().is_none() {
                        return None;
                    }
                    let exact = VcExpr::Arith {
                        op: ArithOp::Mul,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    };
                    Some(
                        VcExpr::and(vec![
                            VcExpr::cmp(CmpOp::Ge, exact.clone(), VcExpr::int_lit(lo)),
                            VcExpr::cmp(CmpOp::Le, exact, VcExpr::int_lit(hi)),
                        ])
                        .simplify(),
                    )
                }
                ArithOp::Div | ArithOp::Mod => {
                    let nonzero = VcExpr::cmp(CmpOp::Ne, r.clone(), VcExpr::int_lit(0));
                    if signed {
                        let no_min = VcExpr::or(vec![
                            VcExpr::cmp(CmpOp::Ne, l, VcExpr::int_lit(lo)),
                            VcExpr::cmp(CmpOp::Ne, r, VcExpr::int_lit(-1)),
                        ]);
                        Some(VcExpr::and(vec![nonzero, no_min]).simplify())
                    } else {
                        Some(nonzero.simplify())
                    }
                }
                _ => None,
            }
        }
        VcExpr::Arith {
            op,
            lhs,
            rhs,
            bits,
            signed,
            overflow,
        } => {
            let l = expand_for_omega(&lhs)?;
            let r = expand_for_omega(&rhs)?;
            if overflow == OverflowMode::Modulo2Bits && !signed {
                let b = bits?;
                if b > 64 {
                    return None;
                }
                let modulus = 1i128 << b;
                let ty = VcType::machine_int(b, false);
                return match op {
                    ArithOp::Add => {
                        let sum = VcExpr::add_math(l, r);
                        Some(VcExpr::Ite {
                            cond: Box::new(VcExpr::cmp(
                                CmpOp::Lt,
                                sum.clone(),
                                VcExpr::int_lit(modulus),
                            )),
                            then_e: Box::new(sum.clone()),
                            else_e: Box::new(VcExpr::sub_math(sum, VcExpr::int_lit(modulus))),
                            ty,
                        })
                    }
                    ArithOp::Sub => {
                        let diff = VcExpr::sub_math(l.clone(), r.clone());
                        Some(VcExpr::Ite {
                            cond: Box::new(VcExpr::cmp(CmpOp::Ge, l, r)),
                            then_e: Box::new(diff.clone()),
                            else_e: Box::new(VcExpr::add_math(diff, VcExpr::int_lit(modulus))),
                            ty,
                        })
                    }
                    _ => None,
                };
            }
            match op {
                ArithOp::Add | ArithOp::Sub => Some(VcExpr::Arith {
                    op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    bits: None,
                    signed: true,
                    overflow: OverflowMode::NotApplicable,
                }),
                ArithOp::Mul => {
                    if l.as_int_lit().is_some() || r.as_int_lit().is_some() {
                        Some(VcExpr::Arith {
                            op: ArithOp::Mul,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                            bits: None,
                            signed: true,
                            overflow: OverflowMode::NotApplicable,
                        })
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        VcExpr::Neg { expr, overflow, .. } => {
            if overflow == OverflowMode::Modulo2Bits {
                return None;
            }
            Some(VcExpr::Neg {
                expr: Box::new(expand_for_omega(&expr)?),
                bits: None,
                signed: true,
                overflow: OverflowMode::NotApplicable,
            })
        }
        VcExpr::Cast {
            expr,
            target_bits,
            target_signed,
            rule,
        } => {
            let sub = expand_for_omega(&expr)?;
            if rule == "nonzero" {
                return Some(VcExpr::cmp(CmpOp::Ne, sub, VcExpr::int_lit(0)).simplify());
            }
            if let VcType::Int {
                bits: Some(src_bits),
                signed: src_signed,
            } = expr.ty()
            {
                let (slo, shi) = int_bounds(src_bits, src_signed);
                let (dlo, dhi) = int_bounds(target_bits, target_signed);
                if slo >= dlo && shi <= dhi {
                    return Some(sub);
                }
                if src_bits == target_bits && target_bits <= 64 {
                    let modulus = 1i128 << target_bits;
                    let ty = VcType::machine_int(target_bits, target_signed);
                    if src_signed && !target_signed {
                        return Some(VcExpr::Ite {
                            cond: Box::new(VcExpr::cmp(CmpOp::Ge, sub.clone(), VcExpr::int_lit(0))),
                            then_e: Box::new(sub.clone()),
                            else_e: Box::new(VcExpr::add_math(sub, VcExpr::int_lit(modulus))),
                            ty,
                        });
                    }
                    if !src_signed && target_signed {
                        return Some(VcExpr::Ite {
                            cond: Box::new(VcExpr::cmp(
                                CmpOp::Le,
                                sub.clone(),
                                VcExpr::int_lit(dhi),
                            )),
                            then_e: Box::new(sub.clone()),
                            else_e: Box::new(VcExpr::sub_math(sub, VcExpr::int_lit(modulus))),
                            ty,
                        });
                    }
                }
            }
            None
        }
        _ => None,
    }
}

struct OmegaEmitCtx<'a> {
    var_map: &'a BTreeMap<String, String>,
    int_syms: &'a mut BTreeSet<&'static str>,
    logic_syms: &'a mut BTreeSet<&'static str>,
    path_syms: &'a mut BTreeSet<&'static str>,
    ite_splits: usize,
}

impl<'a> OmegaEmitCtx<'a> {
    /// Emit a boolean proposition in `native.Int` (`ℤ`) logic, lifting any nested `Ite`
    /// via case-splitting (`(c × P(t)) ⊎ (¬c × P(e))` in premises, `(c → P(t)) × (¬c → P(e))` in goals).
    fn emit_prop(&mut self, expr: &VcExpr, in_premise: bool) -> Option<String> {
        // Lift the first `Ite` inside `expr` into propositional case split!
        if let Some((cond, t_branch, e_branch)) = find_first_ite_omega(expr) {
            self.ite_splits += 1;
            if self.ite_splits > 8 {
                return None;
            }
            let p_then = replace_first_ite_omega(expr, &t_branch).simplify();
            let p_else = replace_first_ite_omega(expr, &e_branch).simplify();
            let neg_cond = VcExpr::not(cond.clone()).simplify();
            if in_premise {
                let c_s = self.emit_prop(&cond, true)?;
                let nc_s = self.emit_prop(&neg_cond, true)?;
                let t_s = self.emit_prop(&p_then, true)?;
                let e_s = self.emit_prop(&p_else, true)?;
                self.logic_syms.insert("◌⊎◌");
                return Some(format!("(({c_s}) × ({t_s})) ⊎ (({nc_s}) × ({e_s}))"));
            } else {
                let c_s = self.emit_prop(&cond, true)?;
                let nc_s = self.emit_prop(&neg_cond, true)?;
                let t_s = self.emit_prop(&p_then, false)?;
                let e_s = self.emit_prop(&p_else, false)?;
                return Some(format!("((({c_s}) → ({t_s})) × (({nc_s}) → ({e_s})))"));
            }
        }

        match expr {
            VcExpr::BoolLit(true) => {
                self.int_syms.insert("of_nat");
                self.path_syms.insert("◌≡◌");
                Some("of_nat 0 ≡ of_nat 0".to_string())
            }
            VcExpr::BoolLit(false) => Some("⊥".to_string()),
            VcExpr::Var { name, ty } if ty.is_bool() => {
                let v = self.var_map.get(name)?;
                self.int_syms.insert("of_nat");
                self.path_syms.insert("◌≡◌");
                Some(format!("{v} ≡ of_nat 1"))
            }
            VcExpr::Not(inner) => match inner.as_ref() {
                VcExpr::BoolLit(true) => Some("⊥".to_string()),
                VcExpr::BoolLit(false) => {
                    self.int_syms.insert("of_nat");
                    self.path_syms.insert("◌≡◌");
                    Some("of_nat 0 ≡ of_nat 0".to_string())
                }
                VcExpr::Var { name, ty } if ty.is_bool() => {
                    let v = self.var_map.get(name)?;
                    self.int_syms.insert("of_nat");
                    self.path_syms.insert("◌≡◌");
                    Some(format!("{v} ≡ of_nat 0"))
                }
                VcExpr::Not(x) => self.emit_prop(x, in_premise),
                VcExpr::And(items) => {
                    let negs: Vec<VcExpr> = items
                        .iter()
                        .map(|i| VcExpr::not(i.clone()).simplify())
                        .collect();
                    self.emit_prop(&VcExpr::or(negs).simplify(), in_premise)
                }
                VcExpr::Or(items) => {
                    let negs: Vec<VcExpr> = items
                        .iter()
                        .map(|i| VcExpr::not(i.clone()).simplify())
                        .collect();
                    self.emit_prop(&VcExpr::and(negs).simplify(), in_premise)
                }
                VcExpr::Implies(a, b) => {
                    let conj =
                        VcExpr::and(vec![(**a).clone(), VcExpr::not((**b).clone())]).simplify();
                    self.emit_prop(&conj, in_premise)
                }
                VcExpr::Cmp { op, lhs, rhs } => self.emit_prop(
                    &VcExpr::cmp(op.negate(), (**lhs).clone(), (**rhs).clone()),
                    in_premise,
                ),
                other => {
                    let sub = self.emit_prop(other, !in_premise)?;
                    Some(format!("¬ ({sub})"))
                }
            },
            VcExpr::And(items) => {
                if items.is_empty() {
                    self.int_syms.insert("of_nat");
                    self.path_syms.insert("◌≡◌");
                    return Some("of_nat 0 ≡ of_nat 0".to_string());
                }
                let mut parts = Vec::with_capacity(items.len());
                for i in items {
                    parts.push(format!("({})", self.emit_prop(i, in_premise)?));
                }
                Some(parts.join(" × "))
            }
            VcExpr::Or(items) => {
                if items.is_empty() {
                    return Some("⊥".to_string());
                }
                if !in_premise && items.len() > 1 {
                    // Integer comparisons are decidable. Move the complement
                    // of the first alternative to the antecedent.
                    let a = self.emit_prop(&VcExpr::not(items[0].clone()).simplify(), true)?;
                    let b = self.emit_prop(&VcExpr::or(items[1..].to_vec()).simplify(), false)?;
                    return Some(format!("({a}) → ({b})"));
                }
                if items.len() > 1 {
                    self.logic_syms.insert("◌⊎◌");
                }
                let mut parts = Vec::with_capacity(items.len());
                for i in items {
                    parts.push(format!("({})", self.emit_prop(i, in_premise)?));
                }
                Some(parts.join(" ⊎ "))
            }
            VcExpr::Implies(a, b) => {
                if in_premise {
                    let na = VcExpr::not((**a).clone()).simplify();
                    self.emit_prop(&VcExpr::or(vec![na, (**b).clone()]).simplify(), true)
                } else {
                    let la = self.emit_prop(a, true)?;
                    let lb = self.emit_prop(b, false)?;
                    Some(format!("({la}) → ({lb})"))
                }
            }
            VcExpr::Cmp { op, lhs, rhs } => {
                if lhs.ty().is_bool() || rhs.ty().is_bool() {
                    if *op == CmpOp::Eq {
                        let a = (**lhs).clone();
                        let b = (**rhs).clone();
                        let eq_prop = VcExpr::or(vec![
                            VcExpr::and(vec![a.clone(), b.clone()]),
                            VcExpr::and(vec![VcExpr::not(a), VcExpr::not(b)]),
                        ])
                        .simplify();
                        return self.emit_prop(&eq_prop, in_premise);
                    }
                    if *op == CmpOp::Ne {
                        let a = (**lhs).clone();
                        let b = (**rhs).clone();
                        let ne_prop = VcExpr::or(vec![
                            VcExpr::and(vec![a.clone(), VcExpr::not(b.clone())]),
                            VcExpr::and(vec![VcExpr::not(a), b]),
                        ])
                        .simplify();
                        return self.emit_prop(&ne_prop, in_premise);
                    }
                    return None;
                }
                let l = self.emit_int_term(lhs)?;
                let r = self.emit_int_term(rhs)?;
                match op {
                    CmpOp::Eq => {
                        self.path_syms.insert("◌≡◌");
                        Some(format!("{l} ≡ {r}"))
                    }
                    CmpOp::Ne => {
                        self.logic_syms.insert("◌≢◌");
                        Some(format!("{l} ≢ {r}"))
                    }
                    CmpOp::Le => {
                        self.int_syms.insert("◌≤◌");
                        Some(format!("{l} ≤ {r}"))
                    }
                    CmpOp::Lt => {
                        self.int_syms.insert("◌<◌");
                        Some(format!("{l} < {r}"))
                    }
                    CmpOp::Ge => {
                        self.int_syms.insert("◌≤◌");
                        Some(format!("{r} ≤ {l}"))
                    }
                    CmpOp::Gt => {
                        self.int_syms.insert("◌<◌");
                        Some(format!("{r} < {l}"))
                    }
                }
            }
            _ => None,
        }
    }

    fn emit_int_term(&mut self, expr: &VcExpr) -> Option<String> {
        match expr {
            VcExpr::IntLit { value, .. } => {
                if *value < 0 {
                    self.int_syms.insert("neg_of_nat");
                    Some(format!("(neg_of_nat {})", value.unsigned_abs()))
                } else {
                    self.int_syms.insert("of_nat");
                    Some(format!("(of_nat {value})"))
                }
            }
            VcExpr::NullLit => {
                self.int_syms.insert("of_nat");
                Some("(of_nat 0)".to_string())
            }
            VcExpr::Var { name, ty } if ty.is_int() || matches!(ty, VcType::Pointer) => {
                self.var_map.get(name).cloned()
            }
            VcExpr::Neg { expr, .. } => {
                let s = self.emit_int_term(expr)?;
                self.int_syms.insert("neg");
                Some(format!("(neg {s})"))
            }
            VcExpr::Arith { op, lhs, rhs, .. } => {
                let l = self.emit_int_term(lhs)?;
                let r = self.emit_int_term(rhs)?;
                match op {
                    ArithOp::Add => {
                        self.int_syms.insert("◌+◌");
                        Some(format!("({l} + {r})"))
                    }
                    ArithOp::Sub => {
                        self.int_syms.insert("◌-◌");
                        Some(format!("({l} - {r})"))
                    }
                    ArithOp::Mul => {
                        self.int_syms.insert("◌*◌");
                        Some(format!("({l} * {r})"))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

fn find_first_ite_omega(expr: &VcExpr) -> Option<(VcExpr, VcExpr, VcExpr)> {
    match expr {
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ..
        } => Some(((**cond).clone(), (**then_e).clone(), (**else_e).clone())),
        VcExpr::Not(e) | VcExpr::Neg { expr: e, .. } => find_first_ite_omega(e),
        VcExpr::And(items) | VcExpr::Or(items) => items.iter().find_map(find_first_ite_omega),
        VcExpr::Implies(a, b)
        | VcExpr::Cmp { lhs: a, rhs: b, .. }
        | VcExpr::Arith { lhs: a, rhs: b, .. } => {
            find_first_ite_omega(a).or_else(|| find_first_ite_omega(b))
        }
        _ => None,
    }
}

fn replace_first_ite_omega(expr: &VcExpr, replacement: &VcExpr) -> VcExpr {
    let mut done = false;
    fn go(expr: &VcExpr, replacement: &VcExpr, done: &mut bool) -> VcExpr {
        if *done {
            return expr.clone();
        }
        match expr {
            VcExpr::Ite { .. } => {
                *done = true;
                replacement.clone()
            }
            VcExpr::Not(e) => VcExpr::Not(Box::new(go(e, replacement, done))),
            VcExpr::And(items) => {
                VcExpr::And(items.iter().map(|i| go(i, replacement, done)).collect())
            }
            VcExpr::Or(items) => {
                VcExpr::Or(items.iter().map(|i| go(i, replacement, done)).collect())
            }
            VcExpr::Implies(a, b) => VcExpr::Implies(
                Box::new(go(a, replacement, done)),
                Box::new(go(b, replacement, done)),
            ),
            VcExpr::Cmp { op, lhs, rhs } => VcExpr::Cmp {
                op: *op,
                lhs: Box::new(go(lhs, replacement, done)),
                rhs: Box::new(go(rhs, replacement, done)),
            },
            VcExpr::Arith {
                op,
                lhs,
                rhs,
                bits,
                signed,
                overflow,
            } => VcExpr::Arith {
                op: *op,
                lhs: Box::new(go(lhs, replacement, done)),
                rhs: Box::new(go(rhs, replacement, done)),
                bits: *bits,
                signed: *signed,
                overflow: *overflow,
            },
            VcExpr::Neg {
                expr,
                bits,
                signed,
                overflow,
            } => VcExpr::Neg {
                expr: Box::new(go(expr, replacement, done)),
                bits: *bits,
                signed: *signed,
                overflow: *overflow,
            },
            other => other.clone(),
        }
    }
    go(expr, replacement, &mut done)
}

fn sanitize_antt_var(name: &str, idx: usize) -> String {
    let mut out = String::from("v_");
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out.push('_');
    out.push_str(&idx.to_string());
    out
}

fn sanitize_comment(text: &str) -> String {
    text.replace(['\n', '\r'], " ")
}
