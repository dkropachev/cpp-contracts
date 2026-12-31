//! Emit the quantified proposition for each VC. Solver strategies are hints only.
//! An unsupported translation cannot be credited by either proof path.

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
    /// Independently kernel-verified universal theorem over `native.Int.ℤ`.
    KernelInteger,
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
    build_project(project_name, None, &[(cfg, results)])
}

/// Emit the same kernel obligations for a source adapter that supplies its own
/// source and extraction digest. This checks the given VCs only. It does not
/// establish that they cover the entire function.
pub fn build_obligation_project(
    project_name: &str,
    symbol: &str,
    input_sha256: &str,
    results: &[VcResult],
) -> Result<VcAnTTProject, VerifyError> {
    if results.is_empty()
        || symbol.trim().is_empty()
        || !contracts_schema::is_valid_sha256_hex(input_sha256)
    {
        return Err(VerifyError::IntegrityViolation(
            "missing obligations or invalid source binding".into(),
        ));
    }
    let fingerprint = canonical_json_sha256(&(symbol, input_sha256))?;
    emit_project(project_name, None, &[(fingerprint, results)])
}

pub fn build_batched_vc_antt_project(
    project_name: &str,
    evidence_digest: &str,
    items: &[(&CfgFunction, &[VcResult])],
) -> Result<AnTTProjectInput, VerifyError> {
    Ok(build_project(project_name, Some(evidence_digest), items)?.project)
}

fn build_project(
    project_name: &str,
    evidence_digest: Option<&str>,
    items: &[(&CfgFunction, &[VcResult])],
) -> Result<VcAnTTProject, VerifyError> {
    if items.is_empty() || items.iter().any(|(_, results)| results.is_empty()) {
        return Err(VerifyError::IntegrityViolation(
            "empty semantic VC input".into(),
        ));
    }
    let inputs = items
        .iter()
        .map(|(cfg, results)| Ok((cfg.compute_fingerprint()?, *results)))
        .collect::<Result<Vec<_>, VerifyError>>()?;
    emit_project(project_name, evidence_digest, &inputs)
}

pub(crate) fn emit_project(
    project_name: &str,
    evidence_digest: Option<&str>,
    items: &[(String, &[VcResult])],
) -> Result<VcAnTTProject, VerifyError> {
    let mut project = AnTTProjectInput::new(project_name);
    let mut theorem_tiers = BTreeMap::new();
    let mut body_decls = String::new();
    let mut used_int_syms = BTreeSet::new();
    let mut used_logic_syms = BTreeSet::new();
    let mut used_path_syms = BTreeSet::new();
    let mut digests = Vec::new();

    for (index, (fingerprint, results)) in items.iter().enumerate() {
        for (i, result) in results.iter().enumerate() {
            let vc = &result.vc;
            if !matches!(result.outcome, VcOutcome::Proved(_)) {
                return Err(VerifyError::IntegrityViolation(format!(
                    "{} is not proved",
                    vc.id
                )));
            }
            let ident = if evidence_digest.is_some() {
                format!("fn_{index}_vc_{i}")
            } else {
                format!("vc_{i}")
            };
            let decl = emit_integer_theorem(
                &ident,
                vc,
                &mut used_int_syms,
                &mut used_logic_syms,
                &mut used_path_syms,
            )
            .ok_or_else(|| VerifyError::Unsupported {
                target: fingerprint.clone(),
                reason: format!("{} has no kernel-checkable translation", vc.id),
            })?;
            let name = format!("{project_name}.{ident}");
            let digest = canonical_json_sha256(&(&fingerprint, &name, vc))?;
            body_decls.push_str(&format!("-- obligation SHA-256: {digest}\n{decl}"));
            digests.push(digest);
            theorem_tiers.insert(name.clone(), AnTTDischargeTier::KernelInteger);
            project.show_theorem(name);
        }
    }
    let bundle_digest = canonical_json_sha256(&(evidence_digest, digests))?;
    let mut lib = format!("-- semantic-vc-proved\n-- VC Bundle SHA-256: {bundle_digest}\n");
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

/// Emit the universal implication over native integers. Use linear arithmetic,
/// division lemmas or explicit product bounds as required by the expression.
/// Reject any conclusion outside the supported fragment.
fn emit_integer_theorem(
    thm_ident: &str,
    vc: &VerificationCondition,
    used_int_syms: &mut BTreeSet<&'static str>,
    used_logic_syms: &mut BTreeSet<&'static str>,
    used_path_syms: &mut BTreeSet<&'static str>,
) -> Option<String> {
    if vc.free_vars.len() > 24 || vc.premises.len() > 48 {
        return None;
    }
    // Unsupported assumptions can be omitted only to prove a stronger theorem.
    let mut local_int: BTreeSet<&'static str> = BTreeSet::new();
    let mut local_logic: BTreeSet<&'static str> = BTreeSet::new();
    let mut local_path: BTreeSet<&'static str> = BTreeSet::new();

    // Every free variable (Int, Pointer, or Bool encoded as 0/1) is universally quantified over `ℤ`.
    let mut var_map: BTreeMap<String, String> = BTreeMap::new();
    let mut binders: Vec<String> = Vec::new();
    let mut extra_bool_premises: Vec<String> = Vec::new();

    for (idx, (orig_name, ty)) in vc.free_vars.iter().enumerate() {
        if matches!(ty, VcType::Array { .. } | VcType::Opaque { .. }) {
            continue;
        }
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
        remaining_terms: 16_384,
        goal_disjunction: false,
    };

    let mut hyp_types = extra_bool_premises;
    for p in &vc.premises {
        // Omitting an array-copy hypothesis strengthens the obligation.
        // If any array access is needed in the conclusion it still fails translation.
        if matches!(p, VcExpr::Forall { .. }) || vc.goal == VcExpr::BoolLit(true) {
            continue;
        }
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

    // A checked unsigned product can be bounded via the actual positive-divisor
    // theorem. Omega checks the sign and quotient guard using the path hypotheses.
    let mut proof = None;
    if let VcExpr::BinaryFits {
        op: ArithOp::Mul,
        lhs,
        rhs,
        signed: false,
        bits,
    } = &vc.goal
    {
        if lhs.as_int_lit().is_none() && rhs.as_int_lit().is_none() {
            let a = ctx.emit_int_term(&expand_for_omega(lhs)?)?;
            let b = ctx.emit_int_term(&expand_for_omega(rhs)?)?;
            let max = int_bounds(*bits, false).1;
            let zero = vc.premises.iter().any(|p| matches!(p, VcExpr::Cmp { op: CmpOp::Eq, lhs: x, rhs: y } if x == rhs && y.as_int_lit() == Some(0)));
            ctx.int_syms.insert("mul_nonneg");
            let upper = if zero {
                ctx.int_syms.insert("mul-zero");
                ctx.int_syms.insert("𝟘");
                ctx.path_syms.insert("◌≡◌");
                format!("let z : {b} ≡ 𝟘 = omega linear in rw (z, mul-zero) (omega linear)")
            } else {
                ctx.int_syms.insert("≤-div_iff_mul-≤");
                format!("(≤-div_iff_mul-≤ {{a = of_nat {max}}} {{b = {b}}} {{c = {a}}} (omega linear)).0 (omega linear)")
            };
            proof = Some(format!(
                "(mul_nonneg (omega linear) (omega linear), {upper})"
            ));
        }
    }
    // Ensure `ite` expansion did not blow up term size.
    if ctx.ite_splits > 8 {
        return None;
    }

    let tactic = if ctx.goal_disjunction {
        "grind"
    } else {
        "omega"
    };
    local_int.insert("ℤ");
    local_int.insert("linear");

    let rules = if local_int.contains("division") {
        "(linear, division)"
    } else {
        "linear"
    };
    let proof = proof.unwrap_or_else(|| {
        format!(
            "{tactic} {rules}{}",
            if tactic == "grind" {
                " steps 12800000"
            } else {
                ""
            }
        )
    });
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
         {lhs} = {proof}\n\n",
        sanitize_comment(&vc.id),
        vc.kind.as_str(),
        path_str.join(" -> ")
    ))
}

/// Expand `BinaryFits`, `Fits`, `Modulo2Bits` unsigned `+`/`-`, and widening/same-width casts
/// into pure mathematical linear/boolean/ite expressions suitable for `native.Int` `omega linear`.
fn expand_for_omega(expr: &VcExpr) -> Option<VcExpr> {
    let mut remaining = 16_384;
    expand_bounded(expr, 1, &mut remaining)
}

// Count projected copies of source nodes before cloning any expanded operand.
// A wrapping sum uses each operand three times (guard and both branches).
// Boolean equality and inequality emit each operand in both polarities.
// The later case-split limit only bounds work on an already expanded tree.
fn expand_bounded(expr: &VcExpr, copies: usize, remaining: &mut usize) -> Option<VcExpr> {
    *remaining = remaining.checked_sub(copies)?;
    let s = expr.simplify();
    let child_copies = match &s {
        VcExpr::Arith {
            op: ArithOp::Add | ArithOp::Sub,
            signed: false,
            overflow: OverflowMode::Modulo2Bits,
            ..
        } => copies * 3,
        VcExpr::Cast {
            expr,
            target_bits,
            target_signed,
            ..
        } if matches!(expr.ty(), VcType::Int { bits: Some(bits), signed }
                if bits == *target_bits && signed != *target_signed) =>
        {
            copies * 3
        }
        VcExpr::Fits { .. } | VcExpr::BinaryFits { .. } => copies * 2,
        VcExpr::Cmp {
            op: CmpOp::Eq | CmpOp::Ne,
            lhs,
            rhs,
        } if lhs.ty().is_bool() || rhs.ty().is_bool() => copies * 2,
        _ => copies,
    };
    let mut expand = |child: &VcExpr| expand_bounded(child, child_copies, remaining);
    match s {
        VcExpr::BoolLit(_) | VcExpr::IntLit { .. } | VcExpr::NullLit | VcExpr::Var { .. } => {
            Some(s)
        }
        VcExpr::Not(e) => Some(VcExpr::not(expand(&e)?).simplify()),
        VcExpr::And(items) => {
            let mut out = Vec::with_capacity(items.len());
            for i in items {
                out.push(expand(&i)?);
            }
            Some(VcExpr::and(out).simplify())
        }
        VcExpr::Or(items) => {
            let mut out = Vec::with_capacity(items.len());
            for i in items {
                out.push(expand(&i)?);
            }
            Some(VcExpr::or(out).simplify())
        }
        VcExpr::Implies(a, b) => {
            let la = expand(&a)?;
            let lb = expand(&b)?;
            Some(VcExpr::Implies(Box::new(la), Box::new(lb)))
        }
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ty,
        } => Some(
            VcExpr::Ite {
                cond: Box::new(expand(&cond)?),
                then_e: Box::new(expand(&then_e)?),
                else_e: Box::new(expand(&else_e)?),
                ty,
            }
            .simplify(),
        ),
        VcExpr::Cmp { op, lhs, rhs } => {
            Some(VcExpr::cmp(op, expand(&lhs)?, expand(&rhs)?).simplify())
        }
        VcExpr::Fits {
            expr,
            target_bits,
            target_signed,
        } => {
            let e = expand(&expr)?;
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
            let l = expand(&lhs)?;
            let r = expand(&rhs)?;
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
                    if signed && l.as_int_lit().is_none() && r.as_int_lit().is_none() {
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
            let l = expand(&lhs)?;
            let r = expand(&rhs)?;
            // On unsigned values, a contiguous low mask is Euclidean remainder.
            // Native Int.division derives the quotient and remainder laws in both kernels.
            if !signed && matches!(op, ArithOp::BitAnd | ArithOp::Div | ArithOp::Mod) {
                if op == ArithOp::Div && r.as_int_lit().is_none() {
                    return Some(VcExpr::Arith {
                        op,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                        bits,
                        signed,
                        overflow,
                    });
                }
                let mut divisor = r.as_int_lit()?;
                let mut operation = op;
                if op == ArithOp::BitAnd {
                    divisor = divisor.checked_add(1)?;
                    if divisor <= 0 || !(divisor as u128).is_power_of_two() {
                        return None;
                    }
                    operation = ArithOp::Mod;
                }
                if divisor <= 0 {
                    return None;
                }
                return Some(VcExpr::Arith {
                    op: operation,
                    lhs: Box::new(l),
                    rhs: Box::new(VcExpr::int_lit(divisor)),
                    bits: None,
                    signed: true,
                    overflow: OverflowMode::NotApplicable,
                });
            }
            if overflow == OverflowMode::Modulo2Bits && !signed {
                let b = bits?;
                if b > 64 {
                    return None;
                }
                let modulus = 1i128 << b;
                let ty = VcType::machine_int(b, false);
                return match op {
                    ArithOp::Mul => Some(VcExpr::Arith {
                        op: ArithOp::Mod,
                        lhs: Box::new(VcExpr::Arith {
                            op,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                            bits: None,
                            signed: true,
                            overflow: OverflowMode::NotApplicable,
                        }),
                        rhs: Box::new(VcExpr::int_lit(modulus)),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    }),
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
        VcExpr::Neg {
            expr, overflow, ..
        } => {
            if overflow == OverflowMode::Modulo2Bits {
                return None;
            }
            Some(VcExpr::Neg {
                expr: Box::new(expand(&expr)?),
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
            let sub = expand(&expr)?;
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
                if src_bits > target_bits && target_bits <= 64 && target_bits > 0 {
                    let modulus = VcExpr::int_lit(1i128 << target_bits);
                    let offset = VcExpr::int_lit(-dlo);
                    let residue = VcExpr::Arith {
                        op: ArithOp::Mod,
                        lhs: Box::new(VcExpr::add_math(sub, offset.clone())),
                        rhs: Box::new(modulus),
                        bits: None,
                        signed: true,
                        overflow: OverflowMode::NotApplicable,
                    };
                    return Some(VcExpr::sub_math(residue, offset));
                }
                if src_bits == target_bits && target_bits <= 64 {
                    let modulus = 1i128 << target_bits;
                    let ty = VcType::machine_int(target_bits, target_signed);
                    if src_signed && !target_signed {
                        return Some(VcExpr::Ite {
                            cond: Box::new(VcExpr::cmp(
                                CmpOp::Ge,
                                sub.clone(),
                                VcExpr::int_lit(0),
                            )),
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
    remaining_terms: usize,
    goal_disjunction: bool,
}

impl<'a> OmegaEmitCtx<'a> {
    /// Emit a boolean proposition in `native.Int` (`ℤ`) logic, lifting any nested `Ite`
    /// via case-splitting (`(c × P(t)) ⊎ (¬c × P(e))` in premises, `(c → P(t)) × (¬c → P(e))` in goals).
    fn emit_prop(&mut self, expr: &VcExpr, in_premise: bool) -> Option<String> {
        // Include every recursive emission, even when splitting an ITE or
        // normalizing a negation creates more work than the initial estimate.
        self.remaining_terms = self.remaining_terms.checked_sub(1)?;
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
                    let conj = VcExpr::and(vec![(**a).clone(), VcExpr::not((**b).clone())]).simplify();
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

                if items.len() > 1 {
                    self.goal_disjunction |= !in_premise;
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
        self.remaining_terms = self.remaining_terms.checked_sub(1)?;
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
                    ArithOp::Div | ArithOp::Mod => {
                        self.int_syms.insert("division");
                        self.int_syms.insert(if *op == ArithOp::Div {
                            "◌/◌"
                        } else {
                            "◌%◌"
                        });
                        Some(format!("({l} {} {r})", op.as_str()))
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
        VcExpr::Implies(a, b) | VcExpr::Cmp { lhs: a, rhs: b, .. } | VcExpr::Arith { lhs: a, rhs: b, .. } => {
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
            VcExpr::And(items) => VcExpr::And(items.iter().map(|i| go(i, replacement, done)).collect()),
            VcExpr::Or(items) => VcExpr::Or(items.iter().map(|i| go(i, replacement, done)).collect()),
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
    // The index keeps identifiers distinct even for long common prefixes.
    for ch in name.chars().take(96) {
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


#[test]
fn reject_exponential_boolean_expansion_before_emission() {
    for op in [CmpOp::Eq, CmpOp::Ne] {
        let mut chain = VcExpr::var("x", VcType::Bool);
        for i in 0..28 {
            chain = VcExpr::cmp(op, chain, VcExpr::var("y", VcType::Bool));
            if i == 0 {
                assert!(expand_for_omega(&chain).is_some());
            }
        }
        assert!(expand_for_omega(&chain).is_none());
    }
}

#[test]
fn reject_excessive_wrap_expansion_before_case_splitting() {
    for op in [ArithOp::Add, ArithOp::Sub] {
        let mut chain = VcExpr::var("x", VcType::machine_int(32, false));
        for i in 0..18 {
            chain = VcExpr::Arith {
                op,
                lhs: Box::new(chain),
                rhs: Box::new(VcExpr::int_lit(1)),
                bits: Some(32),
                signed: false,
                overflow: OverflowMode::Modulo2Bits,
            };
            if i == 0 {
                assert!(matches!(expand_for_omega(&chain), Some(VcExpr::Ite { .. })));
            }
        }
        assert!(expand_for_omega(&chain).is_none());
    }
}
