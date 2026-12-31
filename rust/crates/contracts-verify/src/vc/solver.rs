//! Pure-Rust decision procedure and verified concrete counterexample extractor
//! for symbolic [`VerificationCondition`] obligations.
//!
//! Architecture:
//! 1. Exact bitvector/machine-arithmetic lowering (`BinaryFits`, `Fits`,
//!    `OverflowMode::Modulo2Bits` piecewise `ite`, widening/narrowing `Cast`,
//!    McCarthy array `Select(Store(...))` expansion, `Forall` skolemization).
//! 2. DPLL boolean & `ite` case splitting with algebraic simplification.
//! 3. Exact linear integer arithmetic solver:
//!    - GCD-normalized linear inequalities (`sum(a_i * v_i) <= b`)
//!    - Fixed-point interval propagation & bound tightening
//!    - Difference-logic Bellman-Ford negative cycle detection
//!    - Exact Fourier-Motzkin variable elimination (checked `i128` math)
//!    - Integer branch-and-bound back-substitution
//! 4. Sound bitwise/div-mod linear relaxations + boundary-guided concrete model search
//!    + exact finite-domain exhaustive verification (`<= 4096` states).
//! 5. **Zero-false-positive counterexample guarantee**: EVERY candidate counterexample
//!    is concretely evaluated via [`eval_vc_under_model`] against the original,
//!    unsimplified VC before returning `VcOutcome::Refuted`.
//! 6. **Fail-closed soundness guarantee**: ONLY returns `VcOutcome::Proved` on a
//!    sound unsatisfiability proof or verified exhaustive check — never guesses.

use contracts_ir::{BlockId, OverflowMode, SourceSpan};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

use crate::vc::expr::{
    eval_expr, eval_vc_under_model, int_bounds, vc_to_smt2, ArithOp, CmpOp, ConcreteModel,
    ConcreteValue, ModelEvalOutcome, VcExpr, VcType,
};
use crate::vc::vcgen::{VcKind, VerificationCondition};

/// Configuration for the VC decision procedure.
#[derive(Debug, Clone)]
pub struct SolverOptions {
    /// Maximum DPLL case-split branches per VC before failing closed as `Unknown`.
    pub max_branches: usize,
    /// Maximum Fourier-Motzkin intermediate inequalities before stopping elimination.
    pub max_fm_inequalities: usize,
    /// Maximum Cartesian domain size for exhaustive finite verification.
    pub max_exhaustive_states: u128,
    /// Whether to attach SMT-LIB2 rendering to proof certificates.
    pub include_smt2: bool,
    /// Optional external SMT-LIB2 solver binary (never invoked unless explicitly set).
    pub external_solver: Option<PathBuf>,
}

impl Default for SolverOptions {
    fn default() -> Self {
        Self {
            max_branches: 256,
            max_fm_inequalities: 512,
            max_exhaustive_states: 4096,
            include_smt2: false,
            external_solver: None,
        }
    }
}

/// Sound proof strategy that discharged a VC.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProofStrategy {
    Tautology,
    LinearArithmeticUnsat,
    BitvectorIntervalUnsat,
    CaseSplitTree,
    FiniteExhaustive,
    ArrayStoreSelectClosure,
    ExternalSmtUnsat,
}

impl ProofStrategy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tautology => "tautology",
            Self::LinearArithmeticUnsat => "linear-arithmetic-unsat",
            Self::BitvectorIntervalUnsat => "bitvector-interval-unsat",
            Self::CaseSplitTree => "case-split-tree",
            Self::FiniteExhaustive => "finite-exhaustive",
            Self::ArrayStoreSelectClosure => "array-store-select-closure",
            Self::ExternalSmtUnsat => "external-smt-unsat",
        }
    }
}

/// Auditable proof certificate returned when a VC is soundly proved valid.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofCertificate {
    pub strategy: ProofStrategy,
    pub summary: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_steps: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub smt2_query: Option<String>,
}

/// Concretely verified counterexample demonstrating a real contract violation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConcreteCounterexample {
    pub vc_id: String,
    pub vc_kind: VcKind,
    /// Concrete parameter input values (`a`, `b`, `n`, ...).
    pub inputs: BTreeMap<String, ConcreteValue>,
    /// Concrete pre-state object/struct field values (`self.count`, `self.x`, ...).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub field_inputs: BTreeMap<String, ConcreteValue>,
    /// Concrete intermediate / post-state bindings (`result`, modified fields, ...).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub intermediate_bindings: BTreeMap<String, ConcreteValue>,
    /// Failing CFG basic-block execution trace.
    pub cfg_path: Vec<BlockId>,
    /// Exact violated contract/assertion clause text.
    pub violated_clause: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_span: Option<SourceSpan>,
    /// Concise human-readable explanation of the concrete violation.
    pub explanation: String,
}

/// Final outcome for a single [`VerificationCondition`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum VcOutcome {
    Proved(ProofCertificate),
    Refuted(ConcreteCounterexample),
    Unsupported {
        construct: String,
        reason: String,
        block: BlockId,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    Unknown {
        reason: String,
    },
}

impl VcOutcome {
    pub fn is_proved(&self) -> bool {
        matches!(self, Self::Proved(_))
    }

    pub fn is_refuted(&self) -> bool {
        matches!(self, Self::Refuted(_))
    }
}

/// Internal branch refutation result.
#[derive(Debug, Clone)]
enum BranchResult {
    Unsat {
        strategy: ProofStrategy,
        witness: String,
    },
    Sat(Box<ConcreteCounterexample>),
    Unknown(String),
}

/// Prove or refute `vc` (`vc.premises => vc.goal`) by checking satisfiability of
/// `vc.premises && !vc.goal`.
pub fn solve_vc(vc: &VerificationCondition, options: &SolverOptions) -> VcOutcome {
    if !VcExpr::quantifier_budget_ok(vc.premises.iter().chain([&vc.goal])) {
        return VcOutcome::Unknown {
            reason: "quantifier expansion exceeds the symbolic expression budget".into(),
        };
    }
    let goal_simp = vc.goal.simplify();
    if goal_simp == VcExpr::BoolLit(true) {
        return VcOutcome::Proved(ProofCertificate {
            strategy: ProofStrategy::Tautology,
            summary: format!("{} simplified directly to `true`", vc.id),
            witness_steps: vec!["goal == true".to_string()],
            smt2_query: options
                .include_smt2
                .then(|| vc_to_smt2(&vc.free_vars, &vc.premises, &vc.goal)),
        });
    }

    // Check if any premise is directly `false` (vacuously true path).
    for p in &vc.premises {
        if p.simplify() == VcExpr::BoolLit(false) {
            return VcOutcome::Proved(ProofCertificate {
                strategy: ProofStrategy::Tautology,
                summary: format!("{} has contradictory premise `false` (unreachable path)", vc.id),
                witness_steps: vec!["premise == false".to_string()],
                smt2_query: options
                    .include_smt2
                    .then(|| vc_to_smt2(&vc.free_vars, &vc.premises, &vc.goal)),
            });
        }
    }

    // Build refutation conjunction: `premises && !goal`, lowered for the decision procedure.
    let mut lowerer = SolverLowerer::new(&vc.free_vars);
    let mut conjuncts = Vec::new();
    for p in &vc.premises {
        let lp = lowerer.lower_bool(p);
        flatten_and(lp, &mut conjuncts);
    }
    let neg_goal = lowerer.lower_bool(&VcExpr::not(goal_simp));
    flatten_and(neg_goal, &mut conjuncts);
    // Add any auxiliary linear constraints produced during lowering (div/mod/bitwise/array congruence).
    for aux in lowerer.extra_constraints.clone() {
        flatten_and(aux, &mut conjuncts);
    }

    let mut runner = DpllRunner {
        vc,
        options,
        all_vars: lowerer.vars,
        branches_used: 0,
        witness_steps: Vec::new(),
        used_array_closure: lowerer.used_array_closure,
    };

    match runner.solve_branch(conjuncts, BTreeMap::new(), 0) {
        BranchResult::Unsat { strategy, witness } => {
            if !witness.is_empty() {
                runner.witness_steps.push(witness);
            }
            let final_strategy = if runner.used_array_closure {
                ProofStrategy::ArrayStoreSelectClosure
            } else if runner.branches_used > 1 {
                ProofStrategy::CaseSplitTree
            } else {
                strategy
            };
            VcOutcome::Proved(ProofCertificate {
                strategy: final_strategy,
                summary: format!(
                    "{} proved unsatisfiable across {} branch(es) via {}",
                    vc.id,
                    runner.branches_used.max(1),
                    final_strategy.as_str()
                ),
                witness_steps: runner.witness_steps,
                smt2_query: options
                    .include_smt2
                    .then(|| vc_to_smt2(&vc.free_vars, &vc.premises, &vc.goal)),
            })
        }
        BranchResult::Sat(cex) => VcOutcome::Refuted(*cex),
        BranchResult::Unknown(reason) => {
            // Try global finite exhaustive check over original VC variables if domain is small.
            if let Some(exhaustive) = try_exhaustive_vc_check(vc, options) {
                return exhaustive;
            }
            // Try global boundary-seeded concrete counterexample search as a last check
            // before reporting Unknown.
            if let Some(cex) = global_concrete_search(vc) {
                return VcOutcome::Refuted(cex);
            }
            // Optional external SMT solver fallback (only when explicitly configured).
            if let Some(ref solver_bin) = options.external_solver {
                if let Some(ext) = try_external_smt_solver(vc, solver_bin, options) {
                    return ext;
                }
            }
            VcOutcome::Unknown { reason }
        }
    }
}

/// Lowers `VcExpr` into a solver-friendly form expanding `BinaryFits`, `Fits`,
/// `Modulo2Bits` wrap-around, narrowing casts, McCarthy array read-over-write,
/// constant div/mod, bitwise mask bounds, and quantifier skolemization/instantiation.
struct SolverLowerer {
    vars: BTreeMap<String, VcType>,
    extra_constraints: Vec<VcExpr>,
    array_selects: Vec<(String, VcExpr, String)>,
    next_aux: usize,
    used_array_closure: bool,
}

impl SolverLowerer {
    fn new(free_vars: &BTreeMap<String, VcType>) -> Self {
        Self {
            vars: free_vars.clone(),
            extra_constraints: Vec::new(),
            array_selects: Vec::new(),
            next_aux: 0,
            used_array_closure: false,
        }
    }

    fn fresh_int(&mut self, prefix: &str) -> VcExpr {
        loop {
            let name = format!("__aux_{prefix}_{}", self.next_aux);
            self.next_aux += 1;
            if let std::collections::btree_map::Entry::Vacant(slot) = self.vars.entry(name.clone())
            {
                slot.insert(VcType::math_int());
                return VcExpr::var(name, VcType::math_int());
            }
        }
    }

    // Each wrap uses its inputs in a comparison and two alternative results.
    // Bind nested piecewise expressions once to keep a chain of sums linear
    // in size before DPLL's branch budget takes effect.
    fn wrap_operand(&mut self, operand: VcExpr) -> VcExpr {
        if !contains_ite(&operand) {
            return operand;
        }
        let value = self.fresh_int("wrap");
        self.extra_constraints
            .push(VcExpr::cmp(CmpOp::Eq, value.clone(), operand));
        value
    }

    fn lower_bool(&mut self, expr: &VcExpr) -> VcExpr {
        let s = expr.simplify();
        match s {
            VcExpr::BoolLit(b) => VcExpr::BoolLit(b),
            VcExpr::Var { .. } => s,
            VcExpr::Not(inner) => match *inner {
                VcExpr::BoolLit(b) => VcExpr::BoolLit(!b),
                VcExpr::Not(x) => self.lower_bool(&x),
                VcExpr::And(items) => {
                    let negated: Vec<VcExpr> = items
                        .into_iter()
                        .map(|i| self.lower_bool(&VcExpr::not(i)))
                        .collect();
                    VcExpr::or(negated).simplify()
                }
                VcExpr::Or(items) => {
                    let negated: Vec<VcExpr> = items
                        .into_iter()
                        .map(|i| self.lower_bool(&VcExpr::not(i)))
                        .collect();
                    VcExpr::and(negated).simplify()
                }
                VcExpr::Implies(a, b) => {
                    let la = self.lower_bool(&a);
                    let lb = self.lower_bool(&VcExpr::not(*b));
                    VcExpr::and(vec![la, lb]).simplify()
                }
                VcExpr::Cmp { op, lhs, rhs } => {
                    let l = self.lower_term(&lhs);
                    let r = self.lower_term(&rhs);
                    VcExpr::cmp(op.negate(), l, r).simplify()
                }
                VcExpr::Ite {
                    cond,
                    then_e,
                    else_e,
                    ty,
                } => {
                    let c = self.lower_bool(&cond);
                    let t = self.lower_bool(&VcExpr::not(*then_e));
                    let e = self.lower_bool(&VcExpr::not(*else_e));
                    VcExpr::Ite {
                        cond: Box::new(c),
                        then_e: Box::new(t),
                        else_e: Box::new(e),
                        ty,
                    }
                    .simplify()
                }
                VcExpr::Fits {
                    expr,
                    target_bits,
                    target_signed,
                } => {
                    let expanded = self.expand_fits(&expr, target_bits, target_signed);
                    self.lower_bool(&VcExpr::not(expanded))
                }
                VcExpr::BinaryFits {
                    op,
                    lhs,
                    rhs,
                    bits,
                    signed,
                } => {
                    let expanded = self.expand_binary_fits(op, &lhs, &rhs, bits, signed);
                    self.lower_bool(&VcExpr::not(expanded))
                }
                VcExpr::Forall {
                    var,
                    lower,
                    upper,
                    inclusive,
                    body,
                } => {
                    // `!(forall v in lo..hi: P(v))` == `exists v: lo <= v < hi && !P(v)` -> skolemize!
                    let sk = self.fresh_int(&format!("sk_{var}"));
                    let lo = self.lower_term(&lower);
                    let hi = self.lower_term(&upper);
                    let upper_cmp = if inclusive { CmpOp::Le } else { CmpOp::Lt };
                    let inst = body.substitute(&var, &sk);
                    let neg_body = self.lower_bool(&VcExpr::not(inst));
                    VcExpr::and(vec![
                        VcExpr::cmp(CmpOp::Le, lo, sk.clone()),
                        VcExpr::cmp(upper_cmp, sk, hi),
                        neg_body,
                    ])
                    .simplify()
                }
                VcExpr::Exists {
                    var,
                    lower,
                    upper,
                    inclusive,
                    body,
                } => {
                    // `!(exists v in lo..hi: P(v))` == `forall v in lo..hi: !P(v)`
                    let as_forall = VcExpr::Forall {
                        var,
                        lower,
                        upper,
                        inclusive,
                        body: Box::new(VcExpr::not(*body)),
                    };
                    self.lower_bool(&as_forall)
                }
                other => VcExpr::not(self.lower_bool(&other)).simplify(),
            },
            VcExpr::And(items) => {
                let lowered: Vec<VcExpr> = items.iter().map(|i| self.lower_bool(i)).collect();
                VcExpr::and(lowered).simplify()
            }
            VcExpr::Or(items) => {
                let lowered: Vec<VcExpr> = items.iter().map(|i| self.lower_bool(i)).collect();
                VcExpr::or(lowered).simplify()
            }
            VcExpr::Implies(a, b) => {
                let na = self.lower_bool(&VcExpr::not(*a));
                let lb = self.lower_bool(&b);
                VcExpr::or(vec![na, lb]).simplify()
            }
            VcExpr::Ite {
                cond,
                then_e,
                else_e,
                ty,
            } => {
                let c = self.lower_bool(&cond);
                let t = self.lower_bool(&then_e);
                let e = self.lower_bool(&else_e);
                VcExpr::Ite {
                    cond: Box::new(c),
                    then_e: Box::new(t),
                    else_e: Box::new(e),
                    ty,
                }
                .simplify()
            }
            VcExpr::Cmp { op, lhs, rhs } => {
                let l = self.lower_term(&lhs);
                let r = self.lower_term(&rhs);
                VcExpr::cmp(op, l, r).simplify()
            }
            VcExpr::Fits {
                expr,
                target_bits,
                target_signed,
            } => {
                let expanded = self.expand_fits(&expr, target_bits, target_signed);
                self.lower_bool(&expanded)
            }
            VcExpr::BinaryFits {
                op,
                lhs,
                rhs,
                bits,
                signed,
            } => {
                let expanded = self.expand_binary_fits(op, &lhs, &rhs, bits, signed);
                self.lower_bool(&expanded)
            }
            VcExpr::Exists {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => {
                // Positive existential in a refutation query can be skolemized directly!
                let sk = self.fresh_int(&format!("ex_{var}"));
                let lo = self.lower_term(&lower);
                let hi = self.lower_term(&upper);
                let upper_cmp = if inclusive { CmpOp::Le } else { CmpOp::Lt };
                let inst = body.substitute(&var, &sk);
                let lb = self.lower_bool(&inst);
                VcExpr::and(vec![
                    VcExpr::cmp(CmpOp::Le, lo, sk.clone()),
                    VcExpr::cmp(upper_cmp, sk, hi),
                    lb,
                ])
                .simplify()
            }
            VcExpr::Forall {
                var,
                lower,
                upper,
                inclusive,
                body,
            } => {
                // Instantiate universal premise at key boundary terms (sound for UNSAT).
                let lo = self.lower_term(&lower);
                let hi = self.lower_term(&upper);
                let upper_cmp = if inclusive { CmpOp::Le } else { CmpOp::Lt };
                let mut candidates = vec![lo.clone(), VcExpr::int_lit(0)];
                if inclusive {
                    candidates.push(hi.clone());
                } else {
                    candidates.push(VcExpr::sub_math(hi.clone(), VcExpr::int_lit(1)).simplify());
                }
                // Also instantiate at any integer variable already known.
                let var_names: Vec<String> = self
                    .vars
                    .iter()
                    .filter(|(n, t)| t.is_int() && !n.starts_with("__aux_"))
                    .map(|(n, _)| n.clone())
                    .take(8)
                    .collect();
                for vn in var_names {
                    candidates.push(VcExpr::var(vn, VcType::math_int()));
                }
                let mut insts = Vec::new();
                for cand in candidates {
                    let guard = VcExpr::and(vec![
                        VcExpr::cmp(CmpOp::Le, lo.clone(), cand.clone()),
                        VcExpr::cmp(upper_cmp, cand.clone(), hi.clone()),
                    ]);
                    let inst = body.substitute(&var, &cand);
                    let imp = VcExpr::implies(guard, inst);
                    insts.push(self.lower_bool(&imp));
                }
                VcExpr::and(insts).simplify()
            }
            other => self.lower_term(&other),
        }
    }

    fn expand_fits(&mut self, expr: &VcExpr, bits: u16, signed: bool) -> VcExpr {
        let e = self.lower_term(expr);
        let (lo, hi) = int_bounds(bits, signed);
        VcExpr::and(vec![
            VcExpr::cmp(CmpOp::Ge, e.clone(), VcExpr::int_lit(lo)),
            VcExpr::cmp(CmpOp::Le, e, VcExpr::int_lit(hi)),
        ])
    }

    fn expand_binary_fits(
        &mut self,
        op: ArithOp,
        lhs: &VcExpr,
        rhs: &VcExpr,
        bits: u16,
        signed: bool,
    ) -> VcExpr {
        let l = self.lower_term(lhs);
        let r = self.lower_term(rhs);
        let (lo, hi) = int_bounds(bits, signed);
        match op {
            ArithOp::Add | ArithOp::Sub | ArithOp::Mul => {
                let exact = VcExpr::Arith {
                    op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    bits: None,
                    signed: true,
                    overflow: OverflowMode::NotApplicable,
                };
                VcExpr::and(vec![
                    VcExpr::cmp(CmpOp::Ge, exact.clone(), VcExpr::int_lit(lo)),
                    VcExpr::cmp(CmpOp::Le, exact, VcExpr::int_lit(hi)),
                ])
            }
            ArithOp::Div | ArithOp::Mod => {
                let nonzero = VcExpr::cmp(CmpOp::Ne, r.clone(), VcExpr::int_lit(0));
                if signed {
                    let no_min_div_neg1 = VcExpr::or(vec![
                        VcExpr::cmp(CmpOp::Ne, l, VcExpr::int_lit(lo)),
                        VcExpr::cmp(CmpOp::Ne, r, VcExpr::int_lit(-1)),
                    ]);
                    VcExpr::and(vec![nonzero, no_min_div_neg1])
                } else {
                    nonzero
                }
            }
            ArithOp::Shl => {
                let mut checks = vec![
                    VcExpr::cmp(CmpOp::Ge, r.clone(), VcExpr::int_lit(0)),
                    VcExpr::cmp(CmpOp::Lt, r.clone(), VcExpr::int_lit(i128::from(bits))),
                ];
                if signed {
                    checks.push(VcExpr::cmp(CmpOp::Ge, l.clone(), VcExpr::int_lit(0)));
                }
                if let Some(shift) = r.as_int_lit() {
                    if (0..126).contains(&shift) {
                        let factor = 1i128 << (shift as u32);
                        let prod = VcExpr::Arith {
                            op: ArithOp::Mul,
                            lhs: Box::new(l),
                            rhs: Box::new(VcExpr::int_lit(factor)),
                            bits: None,
                            signed: true,
                            overflow: OverflowMode::NotApplicable,
                        };
                        checks.push(VcExpr::cmp(CmpOp::Le, prod, VcExpr::int_lit(hi)));
                    }
                }
                VcExpr::and(checks)
            }
            ArithOp::Shr => VcExpr::and(vec![
                VcExpr::cmp(CmpOp::Ge, r.clone(), VcExpr::int_lit(0)),
                VcExpr::cmp(CmpOp::Lt, r, VcExpr::int_lit(i128::from(bits))),
            ]),
            ArithOp::BitAnd | ArithOp::BitOr | ArithOp::BitXor => VcExpr::BoolLit(true),
        }
    }

    fn lower_term(&mut self, expr: &VcExpr) -> VcExpr {
        let s = expr.simplify();
        match s {
            VcExpr::BoolLit(_) | VcExpr::IntLit { .. } | VcExpr::NullLit | VcExpr::Var { .. } => s,
            VcExpr::Ite {
                cond,
                then_e,
                else_e,
                ty,
            } => {
                let c = self.lower_bool(&cond);
                let t = self.lower_term(&then_e);
                let e = self.lower_term(&else_e);
                VcExpr::Ite {
                    cond: Box::new(c),
                    then_e: Box::new(t),
                    else_e: Box::new(e),
                    ty,
                }
                .simplify()
            }
            VcExpr::Arith {
                op,
                lhs,
                rhs,
                bits,
                signed,
                overflow,
            } => {
                let l = self.lower_term(&lhs);
                let r = self.lower_term(&rhs);
                // Exact piecewise linear encoding of unsigned wrapping `+` and `-`!
                if overflow == OverflowMode::Modulo2Bits && !signed {
                    if let Some(b) = bits {
                        if b <= 64 && matches!(op, ArithOp::Add | ArithOp::Sub) {
                            let l = self.wrap_operand(l);
                            let r = self.wrap_operand(r);
                            let modulus = 1i128 << b;
                            let ty = VcType::machine_int(b, false);
                            match op {
                                ArithOp::Add => {
                                    let sum = VcExpr::add_math(l, r);
                                    return VcExpr::Ite {
                                        cond: Box::new(VcExpr::cmp(
                                            CmpOp::Lt,
                                            sum.clone(),
                                            VcExpr::int_lit(modulus),
                                        )),
                                        then_e: Box::new(sum.clone()),
                                        else_e: Box::new(VcExpr::sub_math(
                                            sum,
                                            VcExpr::int_lit(modulus),
                                        )),
                                        ty,
                                    }
                                    .simplify();
                                }
                                ArithOp::Sub => {
                                    let diff = VcExpr::sub_math(l.clone(), r.clone());
                                    return VcExpr::Ite {
                                        cond: Box::new(VcExpr::cmp(CmpOp::Ge, l, r)),
                                        then_e: Box::new(diff.clone()),
                                        else_e: Box::new(VcExpr::add_math(
                                            diff,
                                            VcExpr::int_lit(modulus),
                                        )),
                                        ty,
                                    }
                                    .simplify();
                                }
                                _ => unreachable!(),
                            }
                        }
                    }
                }
                // Exact linear encoding of division / modulo by positive constant `d > 0`.
                if matches!(op, ArithOp::Div | ArithOp::Mod) {
                    if let Some(d) = r.as_int_lit() {
                        if d > 0 {
                            let q = self.fresh_int("div_q");
                            let rem = self.fresh_int("div_r");
                            let eq = VcExpr::cmp(
                                CmpOp::Eq,
                                l.clone(),
                                VcExpr::add_math(
                                    VcExpr::Arith {
                                        op: ArithOp::Mul,
                                        lhs: Box::new(VcExpr::int_lit(d)),
                                        rhs: Box::new(q.clone()),
                                        bits: None,
                                        signed: true,
                                        overflow: OverflowMode::NotApplicable,
                                    },
                                    rem.clone(),
                                ),
                            );
                            let nonneg_rem = VcExpr::and(vec![
                                VcExpr::cmp(CmpOp::Ge, rem.clone(), VcExpr::int_lit(0)),
                                VcExpr::cmp(CmpOp::Lt, rem.clone(), VcExpr::int_lit(d)),
                            ]);
                            let neg_rem = VcExpr::and(vec![
                                VcExpr::cmp(CmpOp::Gt, rem.clone(), VcExpr::int_lit(-d)),
                                VcExpr::cmp(CmpOp::Le, rem.clone(), VcExpr::int_lit(0)),
                            ]);
                            self.extra_constraints.push(eq);
                            if !signed {
                                self.extra_constraints.push(nonneg_rem);
                            } else {
                                self.extra_constraints.push(VcExpr::Ite {
                                    cond: Box::new(VcExpr::cmp(
                                        CmpOp::Ge,
                                        l,
                                        VcExpr::int_lit(0),
                                    )),
                                    then_e: Box::new(nonneg_rem),
                                    else_e: Box::new(neg_rem),
                                    ty: VcType::Bool,
                                });
                            }
                            return if op == ArithOp::Div { q } else { rem };
                        }
                    }
                }
                // Sound linear upper/lower bounds for unsigned bitwise AND with constant mask `m >= 0`.
                if op == ArithOp::BitAnd && !signed {
                    if let Some(m) = r.as_int_lit() {
                        if m >= 0 {
                            let bv = self.fresh_int("bitand");
                            self.extra_constraints.push(VcExpr::cmp(
                                CmpOp::Ge,
                                bv.clone(),
                                VcExpr::int_lit(0),
                            ));
                            self.extra_constraints.push(VcExpr::cmp(
                                CmpOp::Le,
                                bv.clone(),
                                VcExpr::int_lit(m),
                            ));
                            self.extra_constraints
                                .push(VcExpr::cmp(CmpOp::Le, bv.clone(), l));
                            return bv;
                        }
                    }
                }
                // Exact constant shift-right for unsigned integers: `x >> k == x / 2^k`.
                if op == ArithOp::Shr && !signed {
                    if let Some(k) = r.as_int_lit() {
                        if (0..=62).contains(&k) {
                            let divisor = 1i128 << (k as u32);
                            return self.lower_term(&VcExpr::Arith {
                                op: ArithOp::Div,
                                lhs: Box::new(l),
                                rhs: Box::new(VcExpr::int_lit(divisor)),
                                bits,
                                signed: false,
                                overflow: OverflowMode::NotApplicable,
                            });
                        }
                    }
                }
                VcExpr::Arith {
                    op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    bits,
                    signed,
                    overflow,
                }
                .simplify()
            }
            VcExpr::Neg {
                expr,
                bits,
                signed,
                overflow,
            } => {
                let sub = self.lower_term(&expr);
                VcExpr::Neg {
                    expr: Box::new(sub),
                    bits,
                    signed,
                    overflow,
                }
                .simplify()
            }
            VcExpr::Cast {
                expr,
                target_bits,
                target_signed,
                rule,
            } => {
                let sub = self.lower_term(&expr);
                if rule == "nonzero" {
                    return VcExpr::cmp(CmpOp::Ne, sub, VcExpr::int_lit(0)).simplify();
                }
                if let VcType::Int {
                    bits: Some(src_bits),
                    signed: src_signed,
                } = sub.ty()
                {
                    let (src_lo, src_hi) = int_bounds(src_bits, src_signed);
                    let (dst_lo, dst_hi) = int_bounds(target_bits, target_signed);
                    // Widening cast: exact identity!
                    if src_lo >= dst_lo && src_hi <= dst_hi {
                        return sub;
                    }
                    // Same-width signed <-> unsigned cast (<= 64 bits): exact piecewise linear!
                    if src_bits == target_bits && target_bits <= 64 {
                        let modulus = 1i128 << target_bits;
                        let ty = VcType::machine_int(target_bits, target_signed);
                        if src_signed && !target_signed {
                            return VcExpr::Ite {
                                cond: Box::new(VcExpr::cmp(
                                    CmpOp::Ge,
                                    sub.clone(),
                                    VcExpr::int_lit(0),
                                )),
                                then_e: Box::new(sub.clone()),
                                else_e: Box::new(VcExpr::add_math(sub, VcExpr::int_lit(modulus))),
                                ty,
                            }
                            .simplify();
                        }
                        if !src_signed && target_signed {
                            return VcExpr::Ite {
                                cond: Box::new(VcExpr::cmp(
                                    CmpOp::Le,
                                    sub.clone(),
                                    VcExpr::int_lit(dst_hi),
                                )),
                                then_e: Box::new(sub.clone()),
                                else_e: Box::new(VcExpr::sub_math(sub, VcExpr::int_lit(modulus))),
                                ty,
                            }
                            .simplify();
                        }
                    }
                }
                // Narrowing cast: if value is inside `[dst_lo, dst_hi]`, identity.
                let (dst_lo, dst_hi) = int_bounds(target_bits, target_signed);
                if target_bits <= 64 {
                    let wrapped = self.fresh_int("cast_narrow");
                    self.extra_constraints.push(VcExpr::cmp(
                        CmpOp::Ge,
                        wrapped.clone(),
                        VcExpr::int_lit(dst_lo),
                    ));
                    self.extra_constraints.push(VcExpr::cmp(
                        CmpOp::Le,
                        wrapped.clone(),
                        VcExpr::int_lit(dst_hi),
                    ));
                    // If `dst_lo <= sub <= dst_hi`, then `wrapped == sub`!
                    let narrow_imp = VcExpr::implies(
                        VcExpr::and(vec![
                            VcExpr::cmp(CmpOp::Ge, sub.clone(), VcExpr::int_lit(dst_lo)),
                            VcExpr::cmp(CmpOp::Le, sub.clone(), VcExpr::int_lit(dst_hi)),
                        ]),
                        VcExpr::cmp(CmpOp::Eq, wrapped.clone(), sub),
                    );
                    let lowered_imp = self.lower_bool(&narrow_imp);
                    self.extra_constraints.push(lowered_imp);
                    return wrapped;
                }
                sub
            }
            VcExpr::Select {
                array,
                index,
                elem_ty,
            } => {
                self.used_array_closure = true;
                let idx = self.lower_term(&index);
                self.lower_select(&array, &idx, &elem_ty)
            }
            VcExpr::ArrayLen { array } => {
                if let VcExpr::Var { name, .. } = array.as_ref() {
                    let len_name = format!("len::{name}");
                    self.vars
                        .entry(len_name.clone())
                        .or_insert_with(|| VcType::machine_int(64, false));
                    let v = VcExpr::var(len_name, VcType::machine_int(64, false));
                    self.extra_constraints
                        .push(VcExpr::cmp(CmpOp::Ge, v.clone(), VcExpr::int_lit(0)));
                    v
                } else {
                    self.fresh_int("arr_len")
                }
            }
            other => other,
        }
    }

    /// McCarthy read-over-write axiom expansion + EUF congruence closure for array reads.
    fn lower_select(&mut self, array: &VcExpr, index: &VcExpr, elem_ty: &VcType) -> VcExpr {
        match array {
            VcExpr::Store {
                array: prev,
                index: store_idx,
                value,
            } => {
                let si = self.lower_term(store_idx);
                let val = self.lower_term(value);
                if si == *index {
                    return val;
                }
                let fallback = self.lower_select(prev, index, elem_ty);
                VcExpr::Ite {
                    cond: Box::new(VcExpr::cmp(CmpOp::Eq, si, index.clone())),
                    then_e: Box::new(val),
                    else_e: Box::new(fallback),
                    ty: elem_ty.clone(),
                }
                .simplify()
            }
            VcExpr::Var { name, .. } => {
                // Reuse existing select variable if exact same `(array, index)`.
                for (arr_n, prev_idx, var_n) in &self.array_selects {
                    if arr_n == name && prev_idx == index {
                        return VcExpr::var(var_n.clone(), elem_ty.clone());
                    }
                }
                let sel_var = self.fresh_int(&format!("sel_{name}"));
                let sel_name = match &sel_var {
                    VcExpr::Var { name, .. } => name.clone(),
                    _ => unreachable!(),
                };
                // Emit congruence axioms: `index == prev_idx ==> sel_var == prev_var`.
                let existing: Vec<(VcExpr, String)> = self
                    .array_selects
                    .iter()
                    .filter(|(arr_n, _, _)| arr_n == name)
                    .map(|(_, pi, vn)| (pi.clone(), vn.clone()))
                    .collect();
                for (prev_idx, prev_var) in existing {
                    let eq_idx = VcExpr::cmp(CmpOp::Eq, index.clone(), prev_idx);
                    let eq_val = VcExpr::cmp(
                        CmpOp::Eq,
                        sel_var.clone(),
                        VcExpr::var(prev_var, elem_ty.clone()),
                    );
                    let cong = self.lower_bool(&VcExpr::implies(eq_idx, eq_val));
                    self.extra_constraints.push(cong);
                }
                self.array_selects
                    .push((name.clone(), index.clone(), sel_name));
                sel_var
            }
            _ => self.fresh_int("sel"),
        }
    }
}

struct DpllRunner<'a> {
    vc: &'a VerificationCondition,
    options: &'a SolverOptions,
    all_vars: BTreeMap<String, VcType>,
    branches_used: usize,
    witness_steps: Vec<String>,
    used_array_closure: bool,
}

impl<'a> DpllRunner<'a> {
    fn solve_branch(
        &mut self,
        raw_conjuncts: Vec<VcExpr>,
        mut bool_assign: BTreeMap<String, bool>,
        depth: usize,
    ) -> BranchResult {
        if self.branches_used >= self.options.max_branches {
            return BranchResult::Unknown(format!(
                "exceeded DPLL case-split budget ({})",
                self.options.max_branches
            ));
        }

        // 1. Flatten & simplify conjuncts, propagate boolean unit literals.
        let mut conjuncts = Vec::new();
        for c in raw_conjuncts {
            flatten_and(c.simplify(), &mut conjuncts);
        }

        loop {
            let mut changed = false;
            let mut next = Vec::with_capacity(conjuncts.len());
            for c in conjuncts {
                let mut cur = c;
                for (bv, val) in &bool_assign {
                    cur = cur.substitute(bv, &VcExpr::BoolLit(*val));
                }
                let s = cur.simplify();
                match s {
                    VcExpr::BoolLit(false) => {
                        self.branches_used += 1;
                        return BranchResult::Unsat {
                            strategy: ProofStrategy::Tautology,
                            witness: "boolean contradiction (`false`)".to_string(),
                        };
                    }
                    VcExpr::BoolLit(true) => continue,
                    VcExpr::Var { name, ty } if ty.is_bool() => {
                        if let Some(&prev) = bool_assign.get(&name) {
                            if !prev {
                                self.branches_used += 1;
                                return BranchResult::Unsat {
                                    strategy: ProofStrategy::Tautology,
                                    witness: format!("boolean contradiction on `{name}`"),
                                };
                            }
                        } else {
                            bool_assign.insert(name, true);
                            changed = true;
                        }
                    }
                    VcExpr::Not(inner)
                        if matches!(inner.as_ref(), VcExpr::Var { ty, .. } if ty.is_bool()) =>
                    {
                        if let VcExpr::Var { name, .. } = *inner {
                            if let Some(&prev) = bool_assign.get(&name) {
                                if prev {
                                    self.branches_used += 1;
                                    return BranchResult::Unsat {
                                        strategy: ProofStrategy::Tautology,
                                        witness: format!("boolean contradiction on `{name}`"),
                                    };
                                }
                            } else {
                                bool_assign.insert(name, false);
                                changed = true;
                            }
                        }
                    }
                    VcExpr::And(sub) => {
                        next.extend(sub);
                        changed = true;
                    }
                    VcExpr::Implies(a, b) => {
                        next.push(VcExpr::or(vec![VcExpr::not(*a).simplify(), *b]).simplify());
                        changed = true;
                    }
                    other => next.push(other),
                }
            }
            conjuncts = next;
            if !changed {
                break;
            }
        }

        // 2. Check for direct syntactic contradictions (`A` and `!A`).
        let mut seen = BTreeSet::new();
        for c in &conjuncts {
            let neg = VcExpr::not(c.clone()).simplify();
            if seen.contains(&format!("{neg}")) {
                self.branches_used += 1;
                return BranchResult::Unsat {
                    strategy: ProofStrategy::Tautology,
                    witness: format!("complementary literals `{c}` and `{neg}`"),
                };
            }
            seen.insert(format!("{c}"));
        }

        // 3. Fast atomic linear pruning BEFORE splitting on `Ite`/`Or`/`!=`.
        let pure_atoms: Vec<&VcExpr> = conjuncts
            .iter()
            .filter(|c| is_pure_atomic_constraint(c))
            .collect();
        if !pure_atoms.is_empty() {
            if let Some(unsat) = quick_linear_unsat_check(&pure_atoms, &self.all_vars, self.options)
            {
                self.branches_used += 1;
                return unsat;
            }
        }

        // 4. Split on the first `Ite` embedded anywhere in a conjunct.
        if let Some((idx, cond, then_e, else_e)) = find_first_ite(&conjuncts) {
            let mut b1 = conjuncts.clone();
            b1[idx] = replace_first_ite(&b1[idx], &then_e);
            b1.push(cond.clone());

            let mut b2 = conjuncts;
            b2[idx] = replace_first_ite(&b2[idx], &else_e);
            b2.push(VcExpr::not(cond).simplify());

            return self.split_disjunction(vec![b1, b2], &bool_assign, depth + 1);
        }

        // 5. Split on the smallest `Or` conjunct.
        if let Some((idx, _)) = conjuncts
            .iter()
            .enumerate()
            .filter_map(|(i, c)| match c {
                VcExpr::Or(items) => Some((i, items.len())),
                _ => None,
            })
            .min_by_key(|(_, len)| *len)
        {
            let or_expr = conjuncts.remove(idx);
            if let VcExpr::Or(options) = or_expr {
                let branches: Vec<Vec<VcExpr>> = options
                    .into_iter()
                    .map(|opt| {
                        let mut b = conjuncts.clone();
                        b.push(opt);
                        b
                    })
                    .collect();
                return self.split_disjunction(branches, &bool_assign, depth + 1);
            }
        }

        // 6. Split on integer disequality `lhs != rhs` into `(lhs < rhs)` OR `(lhs > rhs)`.
        if let Some(idx) = conjuncts.iter().position(|c| {
            matches!(
                c,
                VcExpr::Cmp {
                    op: CmpOp::Ne,
                    lhs,
                    rhs,
                } if !lhs.ty().is_bool() && !rhs.ty().is_bool()
            )
        }) {
            let ne_expr = conjuncts.remove(idx);
            if let VcExpr::Cmp { lhs, rhs, .. } = ne_expr {
                let mut b1 = conjuncts.clone();
                b1.push(VcExpr::cmp(CmpOp::Lt, (*lhs).clone(), (*rhs).clone()));
                let mut b2 = conjuncts;
                b2.push(VcExpr::cmp(CmpOp::Gt, *lhs, *rhs));
                return self.split_disjunction(vec![b1, b2], &bool_assign, depth + 1);
            }
        }

        // 7. Split on boolean equality/disequality `b1 == b2` / `b1 != b2` where both sides are bool.
        if let Some(idx) = conjuncts.iter().position(|c| {
            matches!(
                c,
                VcExpr::Cmp {
                    op: CmpOp::Eq | CmpOp::Ne,
                    lhs,
                    rhs,
                } if lhs.ty().is_bool() || rhs.ty().is_bool()
            )
        }) {
            let eq_expr = conjuncts.remove(idx);
            if let VcExpr::Cmp { op, lhs, rhs } = eq_expr {
                let (b1, b2) = if op == CmpOp::Eq {
                    let mut x = conjuncts.clone();
                    x.push((*lhs).clone());
                    x.push((*rhs).clone());
                    let mut y = conjuncts;
                    y.push(VcExpr::not(*lhs).simplify());
                    y.push(VcExpr::not(*rhs).simplify());
                    (x, y)
                } else {
                    let mut x = conjuncts.clone();
                    x.push((*lhs).clone());
                    x.push(VcExpr::not((*rhs).clone()).simplify());
                    let mut y = conjuncts;
                    y.push(VcExpr::not(*lhs).simplify());
                    y.push(*rhs);
                    (x, y)
                };
                return self.split_disjunction(vec![b1, b2], &bool_assign, depth + 1);
            }
        }

        // 8. Pure atomic conjunction -> solve with linear arithmetic + interval + model extractor!
        self.branches_used += 1;
        solve_atomic_conjunction(
            self.vc,
            &conjuncts,
            &bool_assign,
            &self.all_vars,
            self.options,
        )
    }

    fn split_disjunction(
        &mut self,
        branches: Vec<Vec<VcExpr>>,
        bool_assign: &BTreeMap<String, bool>,
        depth: usize,
    ) -> BranchResult {
        if depth > 48 {
            return BranchResult::Unknown("case-split recursion depth limit reached".to_string());
        }
        let mut first_unknown: Option<String> = None;
        let mut combined_strategy = ProofStrategy::Tautology;
        for b in branches {
            match self.solve_branch(b, bool_assign.clone(), depth) {
                BranchResult::Sat(cex) => return BranchResult::Sat(cex),
                BranchResult::Unsat { strategy, witness } => {
                    if !witness.is_empty() && self.witness_steps.len() < 16 {
                        self.witness_steps.push(witness);
                    }
                    if matches!(
                        strategy,
                        ProofStrategy::LinearArithmeticUnsat | ProofStrategy::BitvectorIntervalUnsat
                    ) {
                        combined_strategy = strategy;
                    }
                }
                BranchResult::Unknown(reason) => {
                    if first_unknown.is_none() {
                        first_unknown = Some(reason);
                    }
                }
            }
        }
        if let Some(reason) = first_unknown {
            BranchResult::Unknown(reason)
        } else {
            BranchResult::Unsat {
                strategy: combined_strategy,
                witness: String::new(),
            }
        }
    }
}

/// Canonical linear integer inequality `sum(coeffs[v] * v) <= rhs`.
#[derive(Debug, Clone, PartialEq, Eq)]
struct LinIneq {
    coeffs: BTreeMap<String, i128>,
    rhs: i128,
}

impl LinIneq {
    /// Normalize by dropping zero coefficients and dividing by GCD (tightening `rhs` via floor div).
    fn normalize(mut self) -> Option<Self> {
        self.coeffs.retain(|_, c| *c != 0);
        if self.coeffs.is_empty() {
            return Some(self);
        }
        let mut g = 0u128;
        for &c in self.coeffs.values() {
            g = gcd_u128(g, c.unsigned_abs());
            if g == 1 {
                break;
            }
        }
        if g > 1 {
            let gi = i128::try_from(g).ok()?;
            for c in self.coeffs.values_mut() {
                *c /= gi;
            }
            self.rhs = floor_div_i128(self.rhs, gi)?;
        }
        Some(self)
    }

    fn is_contradiction(&self) -> bool {
        self.coeffs.is_empty() && self.rhs < 0
    }

    fn is_tautology(&self) -> bool {
        self.coeffs.is_empty() && self.rhs >= 0
    }

    fn eval_lhs(&self, assign: &BTreeMap<String, i128>) -> Option<i128> {
        let mut acc = 0i128;
        for (v, &c) in &self.coeffs {
            let val = *assign.get(v)?;
            let term = c.checked_mul(val)?;
            acc = acc.checked_add(term)?;
        }
        Some(acc)
    }
}

/// Linear expression `constant + sum(coeffs[v] * v)`.
#[derive(Debug, Clone)]
struct LinExpr {
    constant: i128,
    coeffs: BTreeMap<String, i128>,
}

impl LinExpr {
    fn from_const(c: i128) -> Self {
        Self {
            constant: c,
            coeffs: BTreeMap::new(),
        }
    }

    fn from_var(name: String) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name, 1);
        Self {
            constant: 0,
            coeffs,
        }
    }

    fn add(&self, other: &Self) -> Option<Self> {
        let constant = self.constant.checked_add(other.constant)?;
        let mut coeffs = self.coeffs.clone();
        for (v, &c) in &other.coeffs {
            let entry = coeffs.entry(v.clone()).or_insert(0);
            *entry = entry.checked_add(c)?;
        }
        coeffs.retain(|_, c| *c != 0);
        Some(Self { constant, coeffs })
    }

    fn neg(&self) -> Option<Self> {
        let constant = self.constant.checked_neg()?;
        let mut coeffs = BTreeMap::new();
        for (v, &c) in &self.coeffs {
            coeffs.insert(v.clone(), c.checked_neg()?);
        }
        Some(Self { constant, coeffs })
    }

    fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.neg()?)
    }

    fn scale(&self, k: i128) -> Option<Self> {
        if k == 0 {
            return Some(Self::from_const(0));
        }
        let constant = self.constant.checked_mul(k)?;
        let mut coeffs = BTreeMap::new();
        for (v, &c) in &self.coeffs {
            coeffs.insert(v.clone(), c.checked_mul(k)?);
        }
        Some(Self { constant, coeffs })
    }

    /// Convert `self <= 0` into `sum(coeffs * v) <= -constant`.
    fn into_le_zero(self) -> Option<LinIneq> {
        let rhs = self.constant.checked_neg()?;
        LinIneq {
            coeffs: self.coeffs,
            rhs,
        }
        .normalize()
    }
}

/// Extract a linear expression from a `VcExpr` (returns `None` if nonlinear/wrapping/bitwise).
fn try_extract_linear(expr: &VcExpr) -> Option<LinExpr> {
    match expr {
        VcExpr::IntLit { value, .. } => Some(LinExpr::from_const(*value)),
        VcExpr::NullLit => Some(LinExpr::from_const(0)),
        VcExpr::Var { name, ty } if ty.is_int() || matches!(ty, VcType::Pointer) => {
            Some(LinExpr::from_var(name.clone()))
        }
        VcExpr::Neg {
            expr: inner,
            overflow,
            ..
        } if *overflow != OverflowMode::Modulo2Bits => try_extract_linear(inner)?.neg(),
        VcExpr::Arith {
            op,
            lhs,
            rhs,
            overflow,
            ..
        } if *overflow != OverflowMode::Modulo2Bits => match op {
            ArithOp::Add => try_extract_linear(lhs)?.add(&try_extract_linear(rhs)?),
            ArithOp::Sub => try_extract_linear(lhs)?.sub(&try_extract_linear(rhs)?),
            ArithOp::Mul => {
                let l = try_extract_linear(lhs)?;
                let r = try_extract_linear(rhs)?;
                if l.coeffs.is_empty() {
                    r.scale(l.constant)
                } else if r.coeffs.is_empty() {
                    l.scale(r.constant)
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Extract linear inequalities from an atomic comparison. Returns `Ok(ineqs)` if fully linear,
/// or `Err(())` if the constraint is nonlinear/non-arithmetic.
fn extract_atom_ineqs(expr: &VcExpr) -> Result<Vec<LinIneq>, ()> {
    let VcExpr::Cmp { op, lhs, rhs } = expr else {
        return Err(());
    };
    let Some(l) = try_extract_linear(lhs) else {
        return Err(());
    };
    let Some(r) = try_extract_linear(rhs) else {
        return Err(());
    };
    let Some(diff) = l.sub(&r) else {
        return Err(());
    };
    let one = LinExpr::from_const(1);
    match op {
        CmpOp::Le => Ok(vec![diff.into_le_zero().ok_or(())?]),
        CmpOp::Lt => Ok(vec![diff.add(&one).ok_or(())?.into_le_zero().ok_or(())?]),
        CmpOp::Ge => Ok(vec![diff.neg().ok_or(())?.into_le_zero().ok_or(())?]),
        CmpOp::Gt => Ok(vec![diff
            .neg()
            .ok_or(())?
            .add(&one)
            .ok_or(())?
            .into_le_zero()
            .ok_or(())?]),
        CmpOp::Eq => {
            let a = diff.clone().into_le_zero().ok_or(())?;
            let b = diff.neg().ok_or(())?.into_le_zero().ok_or(())?;
            Ok(vec![a, b])
        }
        CmpOp::Ne => Err(()),
    }
}

fn quick_linear_unsat_check(
    atoms: &[&VcExpr],
    all_vars: &BTreeMap<String, VcType>,
    options: &SolverOptions,
) -> Option<BranchResult> {
    let mut ineqs = Vec::new();
    for a in atoms {
        if let Ok(list) = extract_atom_ineqs(a) {
            for ineq in list {
                if ineq.is_contradiction() {
                    return Some(BranchResult::Unsat {
                        strategy: ProofStrategy::LinearArithmeticUnsat,
                        witness: format!("direct linear contradiction `0 <= {}`", ineq.rhs),
                    });
                }
                if !ineq.is_tautology() {
                    ineqs.push(ineq);
                }
            }
        }
    }
    if ineqs.is_empty() {
        return None;
    }

    let mut bounds = initial_var_bounds(all_vars);
    if !propagate_intervals(&ineqs, &mut bounds) {
        return Some(BranchResult::Unsat {
            strategy: ProofStrategy::BitvectorIntervalUnsat,
            witness: "empty variable interval after bound propagation".to_string(),
        });
    }
    if let Err(msg) = check_difference_logic(&ineqs, &bounds) {
        return Some(BranchResult::Unsat {
            strategy: ProofStrategy::LinearArithmeticUnsat,
            witness: msg,
        });
    }
    if ineqs.len() <= 64 {
        if let FmOutcome::Unsat(msg) = fourier_motzkin(&ineqs, &bounds, options.max_fm_inequalities)
        {
            return Some(BranchResult::Unsat {
                strategy: ProofStrategy::LinearArithmeticUnsat,
                witness: msg,
            });
        }
    }
    None
}

fn solve_atomic_conjunction(
    vc: &VerificationCondition,
    conjuncts: &[VcExpr],
    bool_assign: &BTreeMap<String, bool>,
    all_vars: &BTreeMap<String, VcType>,
    options: &SolverOptions,
) -> BranchResult {
    let mut ineqs = Vec::new();
    let mut nonlinear = Vec::new();

    for c in conjuncts {
        match extract_atom_ineqs(c) {
            Ok(list) => {
                for ineq in list {
                    if ineq.is_contradiction() {
                        return BranchResult::Unsat {
                            strategy: ProofStrategy::LinearArithmeticUnsat,
                            witness: format!("direct linear contradiction `0 <= {}`", ineq.rhs),
                        };
                    }
                    if !ineq.is_tautology() {
                        ineqs.push(ineq);
                    }
                }
            }
            Err(()) => nonlinear.push(c.clone()),
        }
    }

    let mut bounds = initial_var_bounds(all_vars);
    if !propagate_intervals(&ineqs, &mut bounds) {
        return BranchResult::Unsat {
            strategy: ProofStrategy::BitvectorIntervalUnsat,
            witness: "empty variable interval after bound propagation".to_string(),
        };
    }

    // Sound interval-arithmetic & div/mul monotonicity refutation for nonlinear atoms
    // (handles checked allocation multiplies `count <= MAX / elem_size`, bounded products,
    // and loop-progress rounding `(n + k - 1) / k >= 1`).
    if !nonlinear.is_empty() {
        if let Some(unsat) = check_nonlinear_sound_unsat(&nonlinear, &ineqs, &bounds, options) {
            return unsat;
        }
    }

    // Check difference-logic fragment.
    let dl_model = match check_difference_logic(&ineqs, &bounds) {
        Ok(m) => Some(m),
        Err(msg) => {
            return BranchResult::Unsat {
                strategy: ProofStrategy::LinearArithmeticUnsat,
                witness: msg,
            };
        }
    };

    // Run exact Fourier-Motzkin elimination over all linear inequalities.
    let fm_outcome = fourier_motzkin(&ineqs, &bounds, options.max_fm_inequalities);
    match fm_outcome {
        FmOutcome::Unsat(msg) => {
            return BranchResult::Unsat {
                strategy: ProofStrategy::LinearArithmeticUnsat,
                witness: msg,
            };
        }
        FmOutcome::Feasible(fm_assign) => {
            // Try concrete verification of the Fourier-Motzkin integer assignment!
            if let Some(cex) = verify_candidate_assignment(vc, &fm_assign, bool_assign, &bounds) {
                return BranchResult::Sat(Box::new(cex));
            }
        }
        FmOutcome::BoundedOut | FmOutcome::IntegerGap => {}
    }

    // Try concrete verification of difference-logic assignment if available.
    if let Some(ref dl) = dl_model {
        if let Some(cex) = verify_candidate_assignment(vc, dl, bool_assign, &bounds) {
            return BranchResult::Sat(Box::new(cex));
        }
    }

    // Try targeted concrete model synthesis from interval bounds + constants in the VC.
    if let Some(cex) = guided_model_search(vc, &ineqs, &bounds, bool_assign) {
        return BranchResult::Sat(Box::new(cex));
    }

    // If the branch has small finite domains on all variables, run exact branch-level exhaustive check!
    if let Some(res) = try_exhaustive_branch_check(vc, conjuncts, &bounds, bool_assign, options) {
        return res;
    }

    if !nonlinear.is_empty() {
        let preview: Vec<String> = nonlinear.iter().take(3).map(ToString::to_string).collect();
        BranchResult::Unknown(format!(
            "undecided nonlinear/uninterpreted constraint(s): {}",
            preview.join("; ")
        ))
    } else {
        BranchResult::Unknown(
            "linear integer relaxation feasible but no verified concrete counterexample found"
                .to_string(),
        )
    }
}

/// Sound interval evaluator `[lo, hi]` over `i128` for nonlinear arithmetic terms.
fn eval_expr_interval(
    expr: &VcExpr,
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
) -> (Option<i128>, Option<i128>) {
    match expr {
        VcExpr::IntLit { value, .. } => (Some(*value), Some(*value)),
        VcExpr::NullLit => (Some(0), Some(0)),
        VcExpr::Var { name, .. } => bounds.get(name).copied().unwrap_or((None, None)),
        VcExpr::Neg {
            expr: inner,
            overflow,
            ..
        } if *overflow != OverflowMode::Modulo2Bits => {
            let (lo, hi) = eval_expr_interval(inner, bounds);
            (hi.and_then(i128::checked_neg), lo.and_then(i128::checked_neg))
        }
        VcExpr::Arith {
            bits: Some(b),
            signed,
            overflow: OverflowMode::Modulo2Bits,
            ..
        } if *b < 128 => {
            let (lo, hi) = int_bounds(*b, *signed);
            (Some(lo), Some(hi))
        }
        VcExpr::Arith {
            op,
            lhs,
            rhs,
            overflow,
            ..
        } if *overflow != OverflowMode::Modulo2Bits => {
            let (l_lo, l_hi) = eval_expr_interval(lhs, bounds);
            let (r_lo, r_hi) = eval_expr_interval(rhs, bounds);
            match op {
                ArithOp::Add => (
                    l_lo.zip(r_lo).and_then(|(a, b)| a.checked_add(b)),
                    l_hi.zip(r_hi).and_then(|(a, b)| a.checked_add(b)),
                ),
                ArithOp::Sub => (
                    l_lo.zip(r_hi).and_then(|(a, b)| a.checked_sub(b)),
                    l_hi.zip(r_lo).and_then(|(a, b)| a.checked_sub(b)),
                ),
                ArithOp::Mul => {
                    if let (Some(a1), Some(a2), Some(b1), Some(b2)) = (l_lo, l_hi, r_lo, r_hi) {
                        let corners = [
                            a1.checked_mul(b1),
                            a1.checked_mul(b2),
                            a2.checked_mul(b1),
                            a2.checked_mul(b2),
                        ];
                        if corners.iter().all(Option::is_some) {
                            let vals: Vec<i128> = corners.into_iter().flatten().collect();
                            return (vals.iter().copied().min(), vals.iter().copied().max());
                        }
                    }
                    if l_lo.is_some_and(|l| l >= 0) && r_lo.is_some_and(|r| r >= 0) {
                        let lo = l_lo.zip(r_lo).and_then(|(a, b)| a.checked_mul(b));
                        let hi = l_hi.zip(r_hi).and_then(|(a, b)| a.checked_mul(b));
                        (lo, hi)
                    } else {
                        (None, None)
                    }
                }
                ArithOp::Div => {
                    if r_lo.is_some_and(|d| d >= 1) && l_lo.is_some_and(|n| n >= 0) {
                        let lo = l_lo
                            .zip(r_hi)
                            .and_then(|(n, d)| if d > 0 { n.checked_div(d) } else { None });
                        let hi = l_hi
                            .zip(r_lo)
                            .and_then(|(n, d)| if d > 0 { n.checked_div(d) } else { None });
                        return (lo.or(Some(0)), hi);
                    }
                    (None, None)
                }
                ArithOp::Mod => {
                    if l_lo.is_some_and(|n| n >= 0) && r_lo.is_some_and(|d| d >= 1) {
                        let hi = r_hi.and_then(|d| d.checked_sub(1));
                        return (Some(0), hi);
                    }
                    (None, None)
                }
                _ => (None, None),
            }
        }
        _ => (None, None),
    }
}

/// Soundly prove UNSAT for nonlinear comparisons via interval arithmetic,
/// checked-multiply/division duality (`a <= M / b && b > 0 ==> a * b <= M`),
/// and non-negative division progress (`num >= den && den > 0 ==> num / den >= 1`).
fn check_nonlinear_sound_unsat(
    nonlinear: &[VcExpr],
    base_ineqs: &[LinIneq],
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
    options: &SolverOptions,
) -> Option<BranchResult> {
    // 1. Direct sound interval refutation for each nonlinear comparison.
    for atom in nonlinear {
        if let VcExpr::Cmp { op, lhs, rhs } = atom {
            let (l_lo, l_hi) = eval_expr_interval(lhs, bounds);
            let (r_lo, r_hi) = eval_expr_interval(rhs, bounds);
            let impossible = match op {
                CmpOp::Gt => l_hi.zip(r_lo).is_some_and(|(lh, rl)| lh <= rl),
                CmpOp::Ge => l_hi.zip(r_lo).is_some_and(|(lh, rl)| lh < rl),
                CmpOp::Lt => l_lo.zip(r_hi).is_some_and(|(ll, rh)| ll >= rh),
                CmpOp::Le => l_lo.zip(r_hi).is_some_and(|(ll, rh)| ll > rh),
                CmpOp::Eq => {
                    l_hi.zip(r_lo).is_some_and(|(lh, rl)| lh < rl)
                        || r_hi.zip(l_lo).is_some_and(|(rh, ll)| rh < ll)
                }
                CmpOp::Ne => {
                    l_lo.zip(l_hi)
                        .zip(r_lo.zip(r_hi))
                        .is_some_and(|((ll, lh), (rl, rh))| ll == lh && rl == rh && ll == rl)
                }
            };
            if impossible {
                return Some(BranchResult::Unsat {
                    strategy: ProofStrategy::BitvectorIntervalUnsat,
                    witness: format!("interval arithmetic refuted `{atom}`"),
                });
            }
        }
    }

    // 2. Checked-multiply duality: collect `a <= floor(M / b)` / `a < floor(M / b)` bounds
    //    (with `a >= 0, b >= 1, M >= 0`) and check against `a * b > M` / `a * b >= M`.
    fn extract_div_ub<'a>(
        a: &'a VcExpr,
        div_side: &'a VcExpr,
        strict: bool,
        bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
    ) -> Option<(&'a VcExpr, &'a VcExpr, &'a VcExpr, bool)> {
        if let VcExpr::Arith {
            op: ArithOp::Div,
            lhs: m_expr,
            rhs: b_expr,
            ..
        } = div_side
        {
            let a_nonneg = eval_expr_interval(a, bounds).0.is_some_and(|v| v >= 0);
            let b_pos = eval_expr_interval(b_expr, bounds).0.is_some_and(|v| v >= 1);
            let m_nonneg = eval_expr_interval(m_expr, bounds).0.is_some_and(|v| v >= 0);
            if a_nonneg && b_pos && m_nonneg {
                return Some((a, b_expr.as_ref(), m_expr.as_ref(), strict));
            }
        }
        None
    }

    let mut div_upper_bounds: Vec<(&VcExpr, &VcExpr, &VcExpr, bool)> = Vec::new();
    for atom in nonlinear {
        let VcExpr::Cmp { op, lhs, rhs } = atom else {
            continue;
        };
        match op {
            CmpOp::Le => {
                if let Some(t) = extract_div_ub(lhs, rhs, false, bounds) {
                    div_upper_bounds.push(t);
                }
            }
            CmpOp::Lt => {
                if let Some(t) = extract_div_ub(lhs, rhs, true, bounds) {
                    div_upper_bounds.push(t);
                }
            }
            CmpOp::Ge => {
                if let Some(t) = extract_div_ub(rhs, lhs, false, bounds) {
                    div_upper_bounds.push(t);
                }
            }
            CmpOp::Gt => {
                if let Some(t) = extract_div_ub(rhs, lhs, true, bounds) {
                    div_upper_bounds.push(t);
                }
            }
            _ => {}
        }
    }

    if !div_upper_bounds.is_empty() {
        for atom in nonlinear {
            let VcExpr::Cmp { op, lhs, rhs } = atom else {
                continue;
            };
            let check_mul_vs_bound = |mul_expr: &VcExpr, bound_expr: &VcExpr, is_gt: bool| {
                let VcExpr::Arith {
                    op: ArithOp::Mul,
                    lhs: f1,
                    rhs: f2,
                    ..
                } = mul_expr
                else {
                    return false;
                };
                for &(a, b, m, strict) in &div_upper_bounds {
                    let same_factors = (f1.as_ref() == a && f2.as_ref() == b)
                        || (f1.as_ref() == b && f2.as_ref() == a);
                    if !same_factors {
                        continue;
                    }
                    if bound_expr == m && (is_gt || strict) {
                        return true;
                    }
                    if let (Some(m_val), Some(b_val)) = (m.as_int_lit(), bound_expr.as_int_lit()) {
                        if (is_gt && b_val >= m_val)
                            || (!is_gt && b_val > m_val)
                            || (strict && !is_gt && b_val >= m_val)
                        {
                            return true;
                        }
                    }
                }
                false
            };
            let hit = match op {
                CmpOp::Gt => check_mul_vs_bound(lhs, rhs, true),
                CmpOp::Ge => check_mul_vs_bound(lhs, rhs, false),
                CmpOp::Lt => check_mul_vs_bound(rhs, lhs, true),
                CmpOp::Le => check_mul_vs_bound(rhs, lhs, false),
                _ => false,
            };
            if hit {
                return Some(BranchResult::Unsat {
                    strategy: ProofStrategy::BitvectorIntervalUnsat,
                    witness: format!("checked-multiply bound `a <= M / b` refuted `{atom}`"),
                });
            }
        }
    }

    // 3. Exact non-negative integer division progress equivalence:
    //    For `num >= 0, den >= 1`:
    //      `num / den <= 0` / `num / den < 1` / `num / den == 0`  <==>  `num < den`
    //      `num / den >= 1` / `num / den > 0`                     <==>  `num >= den`
    let mut derived_ineqs = Vec::new();
    for atom in nonlinear {
        let VcExpr::Cmp { op, lhs, rhs } = atom else {
            continue;
        };
        let mut try_div_zero_equiv = |div_expr: &VcExpr, cmp_op: CmpOp, c_expr: &VcExpr| {
            let VcExpr::Arith {
                op: ArithOp::Div,
                lhs: num,
                rhs: den,
                ..
            } = div_expr
            else {
                return;
            };
            let Some(c_val) = c_expr.as_int_lit() else {
                return;
            };
            let num_nonneg = eval_expr_interval(num, bounds).0.is_some_and(|v| v >= 0);
            let den_pos = eval_expr_interval(den, bounds).0.is_some_and(|v| v >= 1);
            if !num_nonneg || !den_pos {
                return;
            }
            let equiv_cmp = match (cmp_op, c_val) {
                (CmpOp::Le, 0) | (CmpOp::Eq, 0) | (CmpOp::Lt, 1) => {
                    Some(VcExpr::cmp(CmpOp::Lt, (**num).clone(), (**den).clone()))
                }
                (CmpOp::Ge, 1) | (CmpOp::Gt, 0) => {
                    Some(VcExpr::cmp(CmpOp::Ge, (**num).clone(), (**den).clone()))
                }
                _ => None,
            };
            if let Some(ec) = equiv_cmp {
                if let Ok(list) = extract_atom_ineqs(&ec) {
                    derived_ineqs.extend(list);
                }
            }
        };
        try_div_zero_equiv(lhs, *op, rhs);
        let flipped = match op {
            CmpOp::Lt => CmpOp::Gt,
            CmpOp::Le => CmpOp::Ge,
            CmpOp::Gt => CmpOp::Lt,
            CmpOp::Ge => CmpOp::Le,
            CmpOp::Eq => CmpOp::Eq,
            CmpOp::Ne => CmpOp::Ne,
        };
        try_div_zero_equiv(rhs, flipped, lhs);
    }

    if !derived_ineqs.is_empty() {
        let mut combined = base_ineqs.to_vec();
        combined.extend(derived_ineqs);
        let mut local_bounds = bounds.clone();
        if !propagate_intervals(&combined, &mut local_bounds) {
            return Some(BranchResult::Unsat {
                strategy: ProofStrategy::LinearArithmeticUnsat,
                witness: "division progress equivalence derived empty interval".to_string(),
            });
        }
        if let FmOutcome::Unsat(msg) =
            fourier_motzkin(&combined, &local_bounds, options.max_fm_inequalities)
        {
            return Some(BranchResult::Unsat {
                strategy: ProofStrategy::LinearArithmeticUnsat,
                witness: format!("division progress equivalence: {msg}"),
            });
        }
    }

    // 4. Sound uninterpreted subterm abstraction for linear arithmetic:
    //    Replace syntactically identical nonlinear / modular subterms with fresh
    //    integer variables carrying their sound interval bounds `[lo, hi]`.
    //    If the abstracted linear system is UNSAT over all integers, the original
    //    conjunction is soundly UNSAT by congruence.
    fn abstract_nl_term(expr: &VcExpr, map: &mut Vec<(VcExpr, String)>) -> VcExpr {
        match expr {
            VcExpr::IntLit { .. } | VcExpr::NullLit | VcExpr::Var { .. } => expr.clone(),
            VcExpr::Neg {
                expr: inner,
                bits,
                signed,
                overflow,
            } if *overflow != OverflowMode::Modulo2Bits => VcExpr::Neg {
                expr: Box::new(abstract_nl_term(inner, map)),
                bits: *bits,
                signed: *signed,
                overflow: *overflow,
            },
            VcExpr::Arith {
                op: op @ (ArithOp::Add | ArithOp::Sub),
                lhs,
                rhs,
                bits,
                signed,
                overflow,
            } if *overflow != OverflowMode::Modulo2Bits => VcExpr::Arith {
                op: *op,
                lhs: Box::new(abstract_nl_term(lhs, map)),
                rhs: Box::new(abstract_nl_term(rhs, map)),
                bits: *bits,
                signed: *signed,
                overflow: *overflow,
            },
            VcExpr::Arith {
                op: ArithOp::Mul,
                lhs,
                rhs,
                bits,
                signed,
                overflow,
            } if *overflow != OverflowMode::Modulo2Bits
                && (lhs.as_int_lit().is_some() || rhs.as_int_lit().is_some()) =>
            {
                VcExpr::Arith {
                    op: ArithOp::Mul,
                    lhs: Box::new(abstract_nl_term(lhs, map)),
                    rhs: Box::new(abstract_nl_term(rhs, map)),
                    bits: *bits,
                    signed: *signed,
                    overflow: *overflow,
                }
            }
            _ => {
                if let Some((_, existing)) = map.iter().find(|(e, _)| e == expr) {
                    return VcExpr::var(existing.clone(), VcType::math_int());
                }
                let name = format!("__nl_abs_{}", map.len());
                map.push((expr.clone(), name.clone()));
                VcExpr::var(name, VcType::math_int())
            }
        }
    }

    let mut nl_map: Vec<(VcExpr, String)> = Vec::new();
    let mut abs_ineqs = Vec::new();
    for atom in nonlinear {
        if let VcExpr::Cmp { op, lhs, rhs } = atom {
            if *op != CmpOp::Ne {
                let abs_atom = VcExpr::cmp(
                    *op,
                    abstract_nl_term(lhs, &mut nl_map),
                    abstract_nl_term(rhs, &mut nl_map),
                );
                if let Ok(list) = extract_atom_ineqs(&abs_atom) {
                    abs_ineqs.extend(list);
                }
            }
        }
    }
    if !abs_ineqs.is_empty() && !nl_map.is_empty() {
        let mut combined = base_ineqs.to_vec();
        combined.extend(abs_ineqs);
        let mut local_bounds = bounds.clone();
        for (orig, var_name) in &nl_map {
            local_bounds.insert(var_name.clone(), eval_expr_interval(orig, bounds));
        }
        if !propagate_intervals(&combined, &mut local_bounds) {
            return Some(BranchResult::Unsat {
                strategy: ProofStrategy::LinearArithmeticUnsat,
                witness: "nonlinear subterm abstraction derived empty interval".to_string(),
            });
        }
        if let FmOutcome::Unsat(msg) =
            fourier_motzkin(&combined, &local_bounds, options.max_fm_inequalities)
        {
            return Some(BranchResult::Unsat {
                strategy: ProofStrategy::LinearArithmeticUnsat,
                witness: format!("nonlinear subterm abstraction: {msg}"),
            });
        }
    }

    None
}

fn initial_var_bounds(
    all_vars: &BTreeMap<String, VcType>,
) -> BTreeMap<String, (Option<i128>, Option<i128>)> {
    let mut bounds = BTreeMap::new();
    for (name, ty) in all_vars {
        match ty {
            VcType::Int {
                bits: Some(b),
                signed,
            } => {
                let (lo, hi) = int_bounds(*b, *signed);
                bounds.insert(name.clone(), (Some(lo), Some(hi)));
            }
            VcType::Int { bits: None, .. } => {
                bounds.insert(name.clone(), (None, None));
            }
            VcType::Pointer => {
                bounds.insert(name.clone(), (Some(0), Some(i64::MAX as i128)));
            }
            _ => {}
        }
    }
    bounds
}

/// Fixed-point interval propagation over `ineqs`. Returns `false` iff a variable interval
/// becomes empty (`lo > hi`).
fn propagate_intervals(
    ineqs: &[LinIneq],
    bounds: &mut BTreeMap<String, (Option<i128>, Option<i128>)>,
) -> bool {
    for ineq in ineqs {
        for v in ineq.coeffs.keys() {
            bounds.entry(v.clone()).or_insert((None, None));
        }
    }

    for _round in 0..32 {
        let mut changed = false;
        for ineq in ineqs {
            if ineq.coeffs.is_empty() {
                if ineq.rhs < 0 {
                    return false;
                }
                continue;
            }
            // Tighten single-variable constraints directly first.
            if ineq.coeffs.len() == 1 {
                let (v, &c) = ineq.coeffs.iter().next().unwrap();
                let entry = bounds.entry(v.clone()).or_insert((None, None));
                if c > 0 {
                    if let Some(ub) = floor_div_i128(ineq.rhs, c) {
                        if entry.1.is_none_or(|old| ub < old) {
                            entry.1 = Some(ub);
                            changed = true;
                        }
                    }
                } else if c < 0 {
                    // c * v <= rhs  =>  (-c) * v >= -rhs  =>  v >= ceil(-rhs / (-c))
                    if let (Some(neg_rhs), Some(pos_c)) = (ineq.rhs.checked_neg(), c.checked_neg())
                    {
                        if let Some(lb) = ceil_div_i128(neg_rhs, pos_c) {
                            if entry.0.is_none_or(|old| lb > old) {
                                entry.0 = Some(lb);
                                changed = true;
                            }
                        }
                    }
                }
                if let (Some(lo), Some(hi)) = *entry {
                    if lo > hi {
                        return false;
                    }
                }
                continue;
            }

            // General multi-variable interval tightening:
            // For each variable `v_k` with coeff `c_k`, compute min possible value of sum_{j != k} c_j * v_j.
            for (vk, &ck) in &ineq.coeffs {
                let mut other_min: Option<i128> = Some(0);
                for (vj, &cj) in &ineq.coeffs {
                    if vj == vk {
                        continue;
                    }
                    let (lo, hi) = bounds.get(vj).copied().unwrap_or((None, None));
                    let term_min = if cj > 0 {
                        lo.and_then(|l| cj.checked_mul(l))
                    } else {
                        hi.and_then(|h| cj.checked_mul(h))
                    };
                    other_min = other_min.and_then(|acc| term_min.and_then(|t| acc.checked_add(t)));
                    if other_min.is_none() {
                        break;
                    }
                }
                let Some(min_others) = other_min else {
                    continue;
                };
                // ck * vk <= rhs - min_others
                let Some(rem_rhs) = ineq.rhs.checked_sub(min_others) else {
                    continue;
                };
                let entry = bounds.entry(vk.clone()).or_insert((None, None));
                if ck > 0 {
                    if let Some(ub) = floor_div_i128(rem_rhs, ck) {
                        if entry.1.is_none_or(|old| ub < old) {
                            entry.1 = Some(ub);
                            changed = true;
                        }
                    }
                } else if ck < 0 {
                    if let (Some(neg_r), Some(pos_c)) = (rem_rhs.checked_neg(), ck.checked_neg()) {
                        if let Some(lb) = ceil_div_i128(neg_r, pos_c) {
                            if entry.0.is_none_or(|old| lb > old) {
                                entry.0 = Some(lb);
                                changed = true;
                            }
                        }
                    }
                }
                if let (Some(lo), Some(hi)) = *entry {
                    if lo > hi {
                        return false;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    true
}

/// Bellman-Ford difference-logic solver over all 1- and 2-variable unit-difference
/// constraints (`x - y <= c`, `x <= c`, `-x <= c`).
/// Returns `Err(witness)` on negative cycle (UNSAT), or `Ok(model)` satisfying all difference edges.
fn check_difference_logic(
    ineqs: &[LinIneq],
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
) -> Result<BTreeMap<String, i128>, String> {
    let mut node_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut idx_name: Vec<String> = vec!["__zero__".to_string()];
    let mut get_node = |name: &str| -> usize {
        if let Some(&i) = node_idx.get(name) {
            i
        } else {
            let i = idx_name.len();
            idx_name.push(name.to_string());
            node_idx.insert(name.to_string(), i);
            i
        }
    };

    // Edge `(u, v, w)` means `dist[v] - dist[u] <= w` (i.e. `x_v - x_u <= w`).
    let mut edges: Vec<(usize, usize, i128)> = Vec::new();
    for (v, &(lo, hi)) in bounds {
        let vid = get_node(v);
        if let Some(h) = hi {
            // v - 0 <= h
            edges.push((0, vid, h));
        }
        if let Some(l) = lo {
            // 0 - v <= -l
            if let Some(neg_l) = l.checked_neg() {
                edges.push((vid, 0, neg_l));
            }
        }
    }

    for ineq in ineqs {
        if ineq.coeffs.len() == 2 {
            let mut it = ineq.coeffs.iter();
            let (v1, &c1) = it.next().unwrap();
            let (v2, &c2) = it.next().unwrap();
            if c1 == 1 && c2 == -1 {
                let id1 = get_node(v1);
                let id2 = get_node(v2);
                edges.push((id2, id1, ineq.rhs));
            } else if c1 == -1 && c2 == 1 {
                let id1 = get_node(v1);
                let id2 = get_node(v2);
                edges.push((id1, id2, ineq.rhs));
            }
        }
    }

    let n = idx_name.len();
    let mut dist = vec![0i128; n];
    for _ in 0..n {
        let mut updated = false;
        for &(u, v, w) in &edges {
            if let Some(cand) = dist[u].checked_add(w) {
                if cand < dist[v] {
                    dist[v] = cand;
                    updated = true;
                }
            }
        }
        if !updated {
            break;
        }
    }

    // One extra relaxation pass detects any negative cycle (100% sound UNSAT proof!).
    for &(u, v, w) in &edges {
        if let Some(cand) = dist[u].checked_add(w) {
            if cand < dist[v] {
                return Err(format!(
                    "difference-logic negative cycle involving `{}` and `{}`",
                    idx_name[u], idx_name[v]
                ));
            }
        }
    }

    // Shift by `dist[0]` so `__zero__` is anchored at `0`.
    let base = dist[0];
    let mut assign = BTreeMap::new();
    for (name, &id) in &node_idx {
        if let Some(val) = dist[id].checked_sub(base) {
            assign.insert(name.clone(), val);
        }
    }
    Ok(assign)
}

enum FmOutcome {
    Unsat(String),
    Feasible(BTreeMap<String, i128>),
    IntegerGap,
    BoundedOut,
}

/// Exact Fourier-Motzkin variable elimination over `i128` linear inequalities,
/// with GCD tightening and integer back-substitution.
fn fourier_motzkin(
    base_ineqs: &[LinIneq],
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
    max_ineqs: usize,
) -> FmOutcome {
    let mut active = base_ineqs.to_vec();
    // Include known variable bounds as explicit inequalities.
    for (v, &(lo, hi)) in bounds {
        if let Some(h) = hi {
            let mut c = BTreeMap::new();
            c.insert(v.clone(), 1);
            active.push(LinIneq { coeffs: c, rhs: h });
        }
        if let Some(l) = lo {
            if let Some(neg_l) = l.checked_neg() {
                let mut c = BTreeMap::new();
                c.insert(v.clone(), -1);
                active.push(LinIneq {
                    coeffs: c,
                    rhs: neg_l,
                });
            }
        }
    }

    // Deduplicate identical inequalities.
    dedup_ineqs(&mut active);

    // Track eliminated variable order and the constraints mentioning each eliminated var
    // so we can reconstruct a concrete integer solution via back-substitution.
    let mut elim_stack: Vec<(String, Vec<LinIneq>)> = Vec::new();

    loop {
        for ineq in &active {
            if ineq.is_contradiction() {
                return FmOutcome::Unsat(format!(
                    "Fourier-Motzkin derived contradiction `0 <= {}`",
                    ineq.rhs
                ));
            }
        }

        // Collect remaining variables and pick the one minimizing `pos * neg` combinations.
        let mut counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        for ineq in &active {
            for (v, &c) in &ineq.coeffs {
                let entry = counts.entry(v.clone()).or_insert((0, 0));
                if c > 0 {
                    entry.0 += 1;
                } else if c < 0 {
                    entry.1 += 1;
                }
            }
        }
        if counts.is_empty() {
            break;
        }
        let chosen = counts
            .into_iter()
            .min_by_key(|(name, (p, n))| (p * n, *p + *n, name.clone()))
            .unwrap()
            .0;

        let mut pos = Vec::new();
        let mut neg = Vec::new();
        let mut rest = Vec::new();
        let mut mentioning = Vec::new();

        for ineq in active {
            match ineq.coeffs.get(&chosen).copied() {
                Some(c) if c > 0 => {
                    mentioning.push(ineq.clone());
                    pos.push((c, ineq));
                }
                Some(c) if c < 0 => {
                    mentioning.push(ineq.clone());
                    neg.push((-c, ineq));
                }
                _ => rest.push(ineq),
            }
        }

        elim_stack.push((chosen.clone(), mentioning));

        // Combine every `(c_p * v + rest_p <= rhs_p)` and `(-c_n * v + rest_n <= rhs_n)`
        // by forming `c_n * pos_ineq + c_p * neg_ineq` (cancelling `v` exactly!).
        for (cp, pi) in &pos {
            for (cn, ni) in &neg {
                let g = gcd_u128(*cp as u128, *cn as u128) as i128;
                let mp = cn / g;
                let mn = cp / g;

                let Some(comb) = combine_ineqs(pi, mp, ni, mn, &chosen) else {
                    return FmOutcome::BoundedOut;
                };
                if comb.is_contradiction() {
                    return FmOutcome::Unsat(format!(
                        "Fourier-Motzkin eliminated `{chosen}` -> contradiction `0 <= {}`",
                        comb.rhs
                    ));
                }
                if !comb.is_tautology() {
                    rest.push(comb);
                    if rest.len() > max_ineqs {
                        return FmOutcome::BoundedOut;
                    }
                }
            }
        }

        dedup_ineqs(&mut rest);
        active = rest;
    }

    // Back-substitute in reverse elimination order to synthesize a concrete integer model!
    let mut assign: BTreeMap<String, i128> = BTreeMap::new();
    for (var, constraints) in elim_stack.into_iter().rev() {
        let mut lo: Option<i128> = None;
        let mut hi: Option<i128> = None;

        for ineq in &constraints {
            let Some(&c) = ineq.coeffs.get(&var) else {
                continue;
            };
            // Evaluate all other variables already in `assign`.
            let mut other_sum = 0i128;
            let mut ok = true;
            for (ov, &oc) in &ineq.coeffs {
                if ov == &var {
                    continue;
                }
                let Some(&val) = assign.get(ov) else {
                    ok = false;
                    break;
                };
                let Some(prod) = oc.checked_mul(val) else {
                    ok = false;
                    break;
                };
                let Some(next) = other_sum.checked_add(prod) else {
                    ok = false;
                    break;
                };
                other_sum = next;
            }
            if !ok {
                continue;
            }
            let Some(rem) = ineq.rhs.checked_sub(other_sum) else {
                continue;
            };
            if c > 0 {
                if let Some(ub) = floor_div_i128(rem, c) {
                    if hi.is_none_or(|old| ub < old) {
                        hi = Some(ub);
                    }
                }
            } else if c < 0 {
                if let (Some(neg_r), Some(pos_c)) = (rem.checked_neg(), c.checked_neg()) {
                    if let Some(lb) = ceil_div_i128(neg_r, pos_c) {
                        if lo.is_none_or(|old| lb > old) {
                            lo = Some(lb);
                        }
                    }
                }
            }
        }

        let val = match (lo, hi) {
            (Some(l), Some(h)) => {
                if l > h {
                    return FmOutcome::IntegerGap;
                }
                // Prefer simple human-readable counterexample values (`0`, `1`, `-1`, `l`, `h`).
                if l <= 0 && 0 <= h {
                    0
                } else if l <= 1 && 1 <= h {
                    1
                } else if l <= -1 && -1 <= h {
                    -1
                } else {
                    l
                }
            }
            (Some(l), None) => l.max(0),
            (None, Some(h)) => h.min(0),
            (None, None) => 0,
        };
        assign.insert(var, val);
    }

    // Verify all original linear inequalities hold under `assign`.
    for ineq in base_ineqs {
        if ineq.eval_lhs(&assign).is_none_or(|lhs| lhs > ineq.rhs) {
            return FmOutcome::IntegerGap;
        }
    }

    FmOutcome::Feasible(assign)
}

fn combine_ineqs(
    a: &LinIneq,
    ma: i128,
    b: &LinIneq,
    mb: i128,
    eliminated: &str,
) -> Option<LinIneq> {
    let mut coeffs = BTreeMap::new();
    for (v, &c) in &a.coeffs {
        if v == eliminated {
            continue;
        }
        coeffs.insert(v.clone(), c.checked_mul(ma)?);
    }
    for (v, &c) in &b.coeffs {
        if v == eliminated {
            continue;
        }
        let prod = c.checked_mul(mb)?;
        let entry = coeffs.entry(v.clone()).or_insert(0);
        *entry = entry.checked_add(prod)?;
    }
    let rhs = a.rhs.checked_mul(ma)?.checked_add(b.rhs.checked_mul(mb)?)?;
    LinIneq { coeffs, rhs }.normalize()
}

fn dedup_ineqs(ineqs: &mut Vec<LinIneq>) {
    // Keep tightest RHS for identical coefficient vectors.
    let mut best: BTreeMap<Vec<(String, i128)>, i128> = BTreeMap::new();
    for ineq in ineqs.drain(..) {
        let key: Vec<(String, i128)> = ineq
            .coeffs
            .into_iter()
            .filter(|(_, c)| *c != 0)
            .collect();
        best.entry(key)
            .and_modify(|rhs| {
                if ineq.rhs < *rhs {
                    *rhs = ineq.rhs;
                }
            })
            .or_insert(ineq.rhs);
    }
    for (key, rhs) in best {
        ineqs.push(LinIneq {
            coeffs: key.into_iter().collect(),
            rhs,
        });
    }
}

/// Build a `ConcreteModel` from integer + boolean assignments and **concretely verify**
/// it against the ORIGINAL `VerificationCondition` (`eval_vc_under_model`).
///
/// Only returns `Some(ConcreteCounterexample)` when EVERY premise evaluates to `true`
/// AND the goal evaluates to `false`!
fn verify_candidate_assignment(
    vc: &VerificationCondition,
    int_assign: &BTreeMap<String, i128>,
    bool_assign: &BTreeMap<String, bool>,
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
) -> Option<ConcreteCounterexample> {
    let mut model = ConcreteModel::new();
    for (name, ty) in &vc.free_vars {
        match ty {
            VcType::Bool => {
                let b = bool_assign
                    .get(name)
                    .copied()
                    .or_else(|| int_assign.get(name).map(|&v| v != 0))
                    .unwrap_or(false);
                model.set_bool(name.clone(), b);
            }
            VcType::Int { bits, signed } => {
                let mut val = int_assign.get(name).copied().unwrap_or_else(|| {
                    let (lo, hi) = bounds.get(name).copied().unwrap_or((None, None));
                    pick_default_in_bounds(lo, hi)
                });
                if let Some(b) = bits {
                    let (lo, hi) = int_bounds(*b, *signed);
                    val = val.clamp(lo, hi);
                }
                model.set_int(name.clone(), val);
            }
            VcType::Pointer => {
                let val = int_assign.get(name).copied().unwrap_or(0x1000).max(0) as u64;
                model.set_ptr(name.clone(), val);
            }
            VcType::Array { elem } => {
                // Reconstruct concrete array entries from any `sel_<arr>` / `len::<arr>` assignments.
                let default = match elem.as_ref() {
                    VcType::Bool => ConcreteValue::Bool { value: false },
                    _ => ConcreteValue::int(0),
                };
                model.values.insert(
                    name.clone(),
                    ConcreteValue::Array {
                        entries: BTreeMap::new(),
                        default: Box::new(default),
                    },
                );
                if let Some(&len) = int_assign.get(&format!("len::{name}")) {
                    model.array_lens.insert(name.clone(), len.max(0));
                }
            }
            VcType::Opaque { .. } => {
                model.set_int(name.clone(), int_assign.get(name).copied().unwrap_or(0));
            }
        }
    }

    if eval_vc_under_model(&vc.premises, &vc.goal, &vc.free_vars, &model)
        == ModelEvalOutcome::ViolatesGoal
    {
        return Some(build_counterexample(vc, &model));
    }
    None
}

fn build_counterexample(
    vc: &VerificationCondition,
    model: &ConcreteModel,
) -> ConcreteCounterexample {
    let mut inputs = BTreeMap::new();
    let mut field_inputs = BTreeMap::new();
    let mut intermediate_bindings = BTreeMap::new();

    for (name, val) in &model.values {
        if let Some(rest) = name.strip_prefix("field::") {
            let pretty = rest.replace("::", ".");
            field_inputs.insert(pretty, val.clone());
        } else if name.starts_with("__aux_") || name.starts_with("loop_") || name.starts_with("call_")
        {
            intermediate_bindings.insert(name.clone(), val.clone());
        } else if name != "this" {
            inputs.insert(name.clone(), val.clone());
        }
    }

    // Evaluate recorded post-state / return observable expressions under the verified model.
    for (label, expr) in &vc.observed_exprs {
        if let Some(v) = eval_expr(expr, model) {
            intermediate_bindings.insert(label.clone(), v);
        }
    }

    let mut summary_parts = Vec::new();
    for (k, v) in &inputs {
        summary_parts.push(format!("{k} = {v}"));
    }
    for (k, v) in &field_inputs {
        summary_parts.push(format!("old({k}) = {v}"));
    }
    let path_str: Vec<String> = vc.cfg_path.iter().map(ToString::to_string).collect();
    let explanation = format!(
        "{} ({}) refuted on path [{}] with [{}]: violated `{}`",
        vc.id,
        vc.kind.as_str(),
        path_str.join(" -> "),
        summary_parts.join(", "),
        vc.clause_text
    );

    ConcreteCounterexample {
        vc_id: vc.id.clone(),
        vc_kind: vc.kind,
        inputs,
        field_inputs,
        intermediate_bindings,
        cfg_path: vc.cfg_path.clone(),
        violated_clause: vc.clause_text.clone(),
        source_span: vc.source_span.clone(),
        explanation,
    }
}

/// Guided concrete counterexample search using boundary values derived from the VC
/// and interval bounds (handles nonlinear/bitwise/overflow counterexamples cleanly).
fn guided_model_search(
    vc: &VerificationCondition,
    _ineqs: &[LinIneq],
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
    bool_assign: &BTreeMap<String, bool>,
) -> Option<ConcreteCounterexample> {
    let mut constants = BTreeSet::new();
    constants.insert(0i128);
    constants.insert(1);
    constants.insert(-1);
    constants.insert(2);
    for p in &vc.premises {
        collect_expr_constants(p, &mut constants);
    }
    collect_expr_constants(&vc.goal, &mut constants);

    let var_list: Vec<(String, VcType)> = vc
        .free_vars
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if var_list.is_empty() {
        return verify_candidate_assignment(vc, &BTreeMap::new(), bool_assign, bounds);
    }

    // Build per-variable candidate value list.
    let mut cand_lists: Vec<(String, Vec<i128>)> = Vec::new();
    for (name, ty) in &var_list {
        let mut vals = BTreeSet::new();
        match ty {
            VcType::Bool => {
                if let Some(&b) = bool_assign.get(name) {
                    vals.insert(i128::from(b));
                } else {
                    vals.insert(0);
                    vals.insert(1);
                }
            }
            VcType::Int { bits, signed } => {
                let (tlo, thi) = bits
                    .map(|b| int_bounds(b, *signed))
                    .unwrap_or((i64::MIN as i128, i64::MAX as i128));
                let (blo, bhi) = bounds.get(name).copied().unwrap_or((None, None));
                let lo = blo.map_or(tlo, |b| b.max(tlo));
                let hi = bhi.map_or(thi, |b| b.min(thi));
                if lo > hi {
                    return None;
                }
                for c in [lo, hi, 0, 1, -1, 2, -2] {
                    if c >= lo && c <= hi {
                        vals.insert(c);
                    }
                }
                if let Some(lp1) = lo.checked_add(1) {
                    if lp1 <= hi {
                        vals.insert(lp1);
                    }
                }
                if let Some(hm1) = hi.checked_sub(1) {
                    if hm1 >= lo {
                        vals.insert(hm1);
                    }
                }
                for &c in &constants {
                    for delta in [-1i128, 0, 1] {
                        if let Some(v) = c.checked_add(delta) {
                            if v >= lo && v <= hi {
                                vals.insert(v);
                            }
                        }
                    }
                }
                // Cap candidate list per variable to keep Cartesian grid fast.
                if vals.len() > 12 {
                    let v: Vec<i128> = vals.into_iter().collect();
                    let mut pruned = BTreeSet::new();
                    for &x in v.iter().take(6) {
                        pruned.insert(x);
                    }
                    for &x in v.iter().rev().take(6) {
                        pruned.insert(x);
                    }
                    vals = pruned;
                }
            }
            VcType::Pointer => {
                vals.insert(0x1000);
                vals.insert(0);
            }
            _ => {
                vals.insert(0);
            }
        }
        cand_lists.push((name.clone(), vals.into_iter().collect()));
    }

    // Bounded backtracking over candidate grid (at most 1024 evaluations).
    let mut assign = BTreeMap::new();
    let mut evals = 0usize;
    fn dfs(
        idx: usize,
        cands: &[(String, Vec<i128>)],
        assign: &mut BTreeMap<String, i128>,
        vc: &VerificationCondition,
        bool_assign: &BTreeMap<String, bool>,
        bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
        evals: &mut usize,
    ) -> Option<ConcreteCounterexample> {
        if *evals >= 1024 {
            return None;
        }
        if idx == cands.len() {
            *evals += 1;
            return verify_candidate_assignment(vc, assign, bool_assign, bounds);
        }
        let (ref name, ref vals) = cands[idx];
        for &v in vals {
            assign.insert(name.clone(), v);
            if let Some(cex) = dfs(idx + 1, cands, assign, vc, bool_assign, bounds, evals) {
                return Some(cex);
            }
            if *evals >= 1024 {
                return None;
            }
        }
        assign.remove(name);
        None
    }

    dfs(0, &cand_lists, &mut assign, vc, bool_assign, bounds, &mut evals)
}

fn global_concrete_search(vc: &VerificationCondition) -> Option<ConcreteCounterexample> {
    let bounds = initial_var_bounds(&vc.free_vars);
    guided_model_search(vc, &[], &bounds, &BTreeMap::new())
}

/// Exact exhaustive check over a small finite domain for the entire VC.
fn try_exhaustive_vc_check(
    vc: &VerificationCondition,
    options: &SolverOptions,
) -> Option<VcOutcome> {
    let mut bounds = initial_var_bounds(&vc.free_vars);
    let mut ineqs = Vec::new();
    for p in &vc.premises {
        if let Ok(list) = extract_atom_ineqs(p) {
            ineqs.extend(list);
        }
    }
    if !propagate_intervals(&ineqs, &mut bounds) {
        return Some(VcOutcome::Proved(ProofCertificate {
            strategy: ProofStrategy::BitvectorIntervalUnsat,
            summary: format!("{} proved via empty global interval domain", vc.id),
            witness_steps: vec!["global interval propagation empty".to_string()],
            smt2_query: options
                .include_smt2
                .then(|| vc_to_smt2(&vc.free_vars, &vc.premises, &vc.goal)),
        }));
    }

    let domains = compute_small_domains(&vc.free_vars, &bounds, options.max_exhaustive_states)?;
    let mut assign = BTreeMap::new();
    let mut had_indeterminate = false;
    let mut states_checked = 0usize;

    fn recurse(
        idx: usize,
        domains: &[(String, Vec<i128>)],
        assign: &mut BTreeMap<String, i128>,
        vc: &VerificationCondition,
        had_indeterminate: &mut bool,
        states_checked: &mut usize,
    ) -> Option<ConcreteCounterexample> {
        if idx == domains.len() {
            *states_checked += 1;
            let mut model = ConcreteModel::new();
            for (name, ty) in &vc.free_vars {
                let v = assign.get(name).copied().unwrap_or(0);
                match ty {
                    VcType::Bool => model.set_bool(name.clone(), v != 0),
                    VcType::Pointer => model.set_ptr(name.clone(), v.max(0) as u64),
                    _ => model.set_int(name.clone(), v),
                }
            }
            match eval_vc_under_model(&vc.premises, &vc.goal, &vc.free_vars, &model) {
                ModelEvalOutcome::ViolatesGoal => return Some(build_counterexample(vc, &model)),
                ModelEvalOutcome::Indeterminate => *had_indeterminate = true,
                ModelEvalOutcome::SatisfiesGoal | ModelEvalOutcome::PremisesNotSatisfied => {}
            }
            return None;
        }
        let (ref name, ref vals) = domains[idx];
        for &v in vals {
            assign.insert(name.clone(), v);
            if let Some(cex) = recurse(
                idx + 1,
                domains,
                assign,
                vc,
                had_indeterminate,
                states_checked,
            ) {
                return Some(cex);
            }
        }
        assign.remove(name);
        None
    }

    if let Some(cex) = recurse(
        0,
        &domains,
        &mut assign,
        vc,
        &mut had_indeterminate,
        &mut states_checked,
    ) {
        return Some(VcOutcome::Refuted(cex));
    }

    if !had_indeterminate {
        return Some(VcOutcome::Proved(ProofCertificate {
            strategy: ProofStrategy::FiniteExhaustive,
            summary: format!(
                "{} proved by exact finite exhaustive check over {states_checked} state(s)",
                vc.id
            ),
            witness_steps: vec![format!("exhaustive_states={states_checked}")],
            smt2_query: options
                .include_smt2
                .then(|| vc_to_smt2(&vc.free_vars, &vc.premises, &vc.goal)),
        }));
    }
    None
}

fn try_exhaustive_branch_check(
    vc: &VerificationCondition,
    conjuncts: &[VcExpr],
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
    bool_assign: &BTreeMap<String, bool>,
    options: &SolverOptions,
) -> Option<BranchResult> {
    let mut branch_vars = BTreeMap::new();
    for c in conjuncts {
        c.collect_free_vars(&mut branch_vars);
    }
    let domains = compute_small_domains(&branch_vars, bounds, options.max_exhaustive_states)?;
    let mut assign = BTreeMap::new();
    let mut had_indeterminate = false;

    #[allow(clippy::too_many_arguments)]
    fn recurse(
        idx: usize,
        domains: &[(String, Vec<i128>)],
        assign: &mut BTreeMap<String, i128>,
        vc: &VerificationCondition,
        conjuncts: &[VcExpr],
        bool_assign: &BTreeMap<String, bool>,
        bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
        had_indeterminate: &mut bool,
    ) -> Option<ConcreteCounterexample> {
        if idx == domains.len() {
            let mut model = ConcreteModel::new();
            for (k, &v) in assign.iter() {
                model.set_int(k.clone(), v);
            }
            for (k, &b) in bool_assign {
                model.set_bool(k.clone(), b);
            }
            let mut all_sat = true;
            for c in conjuncts {
                match eval_expr(c, &model).and_then(|v| v.as_bool()) {
                    Some(true) => {}
                    Some(false) => {
                        all_sat = false;
                        break;
                    }
                    None => {
                        *had_indeterminate = true;
                        all_sat = false;
                        break;
                    }
                }
            }
            if all_sat {
                if let Some(cex) = verify_candidate_assignment(vc, assign, bool_assign, bounds) {
                    return Some(cex);
                }
                *had_indeterminate = true;
            }
            return None;
        }
        let (ref name, ref vals) = domains[idx];
        for &v in vals {
            assign.insert(name.clone(), v);
            if let Some(cex) = recurse(
                idx + 1,
                domains,
                assign,
                vc,
                conjuncts,
                bool_assign,
                bounds,
                had_indeterminate,
            ) {
                return Some(cex);
            }
        }
        assign.remove(name);
        None
    }

    if let Some(cex) = recurse(
        0,
        &domains,
        &mut assign,
        vc,
        conjuncts,
        bool_assign,
        bounds,
        &mut had_indeterminate,
    ) {
        return Some(BranchResult::Sat(Box::new(cex)));
    }

    if !had_indeterminate {
        return Some(BranchResult::Unsat {
            strategy: ProofStrategy::FiniteExhaustive,
            witness: "branch proved UNSAT via exact finite exhaustive enumeration".to_string(),
        });
    }
    None
}

fn compute_small_domains(
    vars: &BTreeMap<String, VcType>,
    bounds: &BTreeMap<String, (Option<i128>, Option<i128>)>,
    max_states: u128,
) -> Option<Vec<(String, Vec<i128>)>> {
    let mut total: u128 = 1;
    let mut out = Vec::new();
    for (name, ty) in vars {
        let vals = match ty {
            VcType::Bool => vec![0, 1],
            VcType::Int { .. } => {
                let (Some(lo), Some(hi)) = bounds.get(name).copied().unwrap_or((None, None)) else {
                    return None;
                };
                if lo > hi {
                    return Some(vec![(name.clone(), Vec::new())]);
                }
                let span = hi.checked_sub(lo)?.checked_add(1)?;
                let span_u = u128::try_from(span).ok()?;
                total = total.checked_mul(span_u)?;
                if total > max_states {
                    return None;
                }
                (lo..=hi).collect()
            }
            _ => return None,
        };
        if matches!(ty, VcType::Bool) {
            total = total.checked_mul(2)?;
            if total > max_states {
                return None;
            }
        }
        out.push((name.clone(), vals));
    }
    Some(out)
}

/// Optional external SMT-LIB2 solver hook (only invoked when `options.external_solver` is `Some`).
fn try_external_smt_solver(
    vc: &VerificationCondition,
    solver_bin: &PathBuf,
    options: &SolverOptions,
) -> Option<VcOutcome> {
    let smt2 = vc_to_smt2(&vc.free_vars, &vc.premises, &vc.goal);
    let tmp = tempfile::NamedTempFile::new().ok()?;
    std::fs::write(tmp.path(), &smt2).ok()?;
    let output = Command::new(solver_bin).arg(tmp.path()).output().ok()?;
    if !output.status.success() {
        return None;
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let first_line = stdout.lines().next()?.trim();
    if first_line == "unsat" {
        return Some(VcOutcome::Proved(ProofCertificate {
            strategy: ProofStrategy::ExternalSmtUnsat,
            summary: format!(
                "{} proved UNSAT by external SMT solver `{}`",
                vc.id,
                solver_bin.display()
            ),
            witness_steps: vec!["external_smt=unsat".to_string()],
            smt2_query: options.include_smt2.then_some(smt2),
        }));
    }
    None
}

fn flatten_and(expr: VcExpr, out: &mut Vec<VcExpr>) {
    match expr {
        VcExpr::And(items) => {
            for i in items {
                flatten_and(i, out);
            }
        }
        VcExpr::BoolLit(true) => {}
        other => out.push(other),
    }
}

fn is_pure_atomic_constraint(expr: &VcExpr) -> bool {
    match expr {
        VcExpr::Cmp { op, lhs, rhs } if *op != CmpOp::Ne => {
            !contains_ite(lhs) && !contains_ite(rhs)
        }
        _ => false,
    }
}

fn contains_ite(expr: &VcExpr) -> bool {
    match expr {
        VcExpr::Ite { .. } => true,
        VcExpr::Not(e)
        | VcExpr::Neg { expr: e, .. }
        | VcExpr::BitNot { expr: e, .. }
        | VcExpr::Cast { expr: e, .. }
        | VcExpr::Fits { expr: e, .. }
        | VcExpr::ArrayLen { array: e } => contains_ite(e),
        VcExpr::And(items) | VcExpr::Or(items) => items.iter().any(contains_ite),
        VcExpr::Implies(a, b)
        | VcExpr::Cmp { lhs: a, rhs: b, .. }
        | VcExpr::Arith { lhs: a, rhs: b, .. }
        | VcExpr::BinaryFits { lhs: a, rhs: b, .. }
        | VcExpr::Select {
            array: a, index: b, ..
        } => contains_ite(a) || contains_ite(b),
        VcExpr::Store {
            array,
            index,
            value,
        } => contains_ite(array) || contains_ite(index) || contains_ite(value),
        VcExpr::UninterpretedCall { args, .. } => args.iter().any(contains_ite),
        _ => false,
    }
}

fn find_ite_in_expr(expr: &VcExpr) -> Option<(VcExpr, VcExpr, VcExpr)> {
    match expr {
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ..
        } => Some(((**cond).clone(), (**then_e).clone(), (**else_e).clone())),
        VcExpr::Not(e)
        | VcExpr::Neg { expr: e, .. }
        | VcExpr::BitNot { expr: e, .. }
        | VcExpr::Cast { expr: e, .. }
        | VcExpr::Fits { expr: e, .. }
        | VcExpr::ArrayLen { array: e } => find_ite_in_expr(e),
        VcExpr::And(items) | VcExpr::Or(items) => items.iter().find_map(find_ite_in_expr),
        VcExpr::Implies(a, b)
        | VcExpr::Cmp { lhs: a, rhs: b, .. }
        | VcExpr::Arith { lhs: a, rhs: b, .. }
        | VcExpr::BinaryFits { lhs: a, rhs: b, .. }
        | VcExpr::Select {
            array: a, index: b, ..
        } => find_ite_in_expr(a).or_else(|| find_ite_in_expr(b)),
        VcExpr::Store {
            array,
            index,
            value,
        } => find_ite_in_expr(array)
            .or_else(|| find_ite_in_expr(index))
            .or_else(|| find_ite_in_expr(value)),
        VcExpr::UninterpretedCall { args, .. } => args.iter().find_map(find_ite_in_expr),
        _ => None,
    }
}

fn find_first_ite(conjuncts: &[VcExpr]) -> Option<(usize, VcExpr, VcExpr, VcExpr)> {
    for (i, c) in conjuncts.iter().enumerate() {
        if let Some((cond, t, e)) = find_ite_in_expr(c) {
            return Some((i, cond, t, e));
        }
    }
    None
}

fn replace_first_ite(expr: &VcExpr, replacement: &VcExpr) -> VcExpr {
    let mut replaced = false;
    replace_first_ite_inner(expr, replacement, &mut replaced)
}

fn replace_first_ite_inner(expr: &VcExpr, replacement: &VcExpr, replaced: &mut bool) -> VcExpr {
    if *replaced {
        return expr.clone();
    }
    match expr {
        VcExpr::Ite { .. } => {
            *replaced = true;
            replacement.clone()
        }
        VcExpr::Not(e) => VcExpr::Not(Box::new(replace_first_ite_inner(e, replacement, replaced))),
        VcExpr::And(items) => VcExpr::And(
            items
                .iter()
                .map(|i| replace_first_ite_inner(i, replacement, replaced))
                .collect(),
        ),
        VcExpr::Or(items) => VcExpr::Or(
            items
                .iter()
                .map(|i| replace_first_ite_inner(i, replacement, replaced))
                .collect(),
        ),
        VcExpr::Implies(a, b) => VcExpr::Implies(
            Box::new(replace_first_ite_inner(a, replacement, replaced)),
            Box::new(replace_first_ite_inner(b, replacement, replaced)),
        ),
        VcExpr::Cmp { op, lhs, rhs } => VcExpr::Cmp {
            op: *op,
            lhs: Box::new(replace_first_ite_inner(lhs, replacement, replaced)),
            rhs: Box::new(replace_first_ite_inner(rhs, replacement, replaced)),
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
            lhs: Box::new(replace_first_ite_inner(lhs, replacement, replaced)),
            rhs: Box::new(replace_first_ite_inner(rhs, replacement, replaced)),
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
            expr: Box::new(replace_first_ite_inner(expr, replacement, replaced)),
            bits: *bits,
            signed: *signed,
            overflow: *overflow,
        },
        VcExpr::BitNot { expr, bits, signed } => VcExpr::BitNot {
            expr: Box::new(replace_first_ite_inner(expr, replacement, replaced)),
            bits: *bits,
            signed: *signed,
        },
        VcExpr::Cast {
            expr,
            target_bits,
            target_signed,
            rule,
        } => VcExpr::Cast {
            expr: Box::new(replace_first_ite_inner(expr, replacement, replaced)),
            target_bits: *target_bits,
            target_signed: *target_signed,
            rule: rule.clone(),
        },
        VcExpr::Fits {
            expr,
            target_bits,
            target_signed,
        } => VcExpr::Fits {
            expr: Box::new(replace_first_ite_inner(expr, replacement, replaced)),
            target_bits: *target_bits,
            target_signed: *target_signed,
        },
        VcExpr::BinaryFits {
            op,
            lhs,
            rhs,
            bits,
            signed,
        } => VcExpr::BinaryFits {
            op: *op,
            lhs: Box::new(replace_first_ite_inner(lhs, replacement, replaced)),
            rhs: Box::new(replace_first_ite_inner(rhs, replacement, replaced)),
            bits: *bits,
            signed: *signed,
        },
        VcExpr::Select {
            array,
            index,
            elem_ty,
        } => VcExpr::Select {
            array: Box::new(replace_first_ite_inner(array, replacement, replaced)),
            index: Box::new(replace_first_ite_inner(index, replacement, replaced)),
            elem_ty: elem_ty.clone(),
        },
        VcExpr::Store {
            array,
            index,
            value,
        } => VcExpr::Store {
            array: Box::new(replace_first_ite_inner(array, replacement, replaced)),
            index: Box::new(replace_first_ite_inner(index, replacement, replaced)),
            value: Box::new(replace_first_ite_inner(value, replacement, replaced)),
        },
        VcExpr::ArrayLen { array } => VcExpr::ArrayLen {
            array: Box::new(replace_first_ite_inner(array, replacement, replaced)),
        },
        VcExpr::UninterpretedCall { name, args, ty } => VcExpr::UninterpretedCall {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| replace_first_ite_inner(a, replacement, replaced))
                .collect(),
            ty: ty.clone(),
        },
        other => other.clone(),
    }
}

fn collect_expr_constants(expr: &VcExpr, out: &mut BTreeSet<i128>) {
    match expr {
        VcExpr::IntLit { value, .. } => {
            out.insert(*value);
        }
        VcExpr::Not(e)
        | VcExpr::Neg { expr: e, .. }
        | VcExpr::BitNot { expr: e, .. }
        | VcExpr::Cast { expr: e, .. }
        | VcExpr::Fits { expr: e, .. }
        | VcExpr::ArrayLen { array: e } => collect_expr_constants(e, out),
        VcExpr::And(items) | VcExpr::Or(items) => {
            for i in items {
                collect_expr_constants(i, out);
            }
        }
        VcExpr::Implies(a, b)
        | VcExpr::Cmp { lhs: a, rhs: b, .. }
        | VcExpr::Arith { lhs: a, rhs: b, .. }
        | VcExpr::BinaryFits { lhs: a, rhs: b, .. }
        | VcExpr::Select {
            array: a, index: b, ..
        } => {
            collect_expr_constants(a, out);
            collect_expr_constants(b, out);
        }
        VcExpr::Ite {
            cond,
            then_e,
            else_e,
            ..
        } => {
            collect_expr_constants(cond, out);
            collect_expr_constants(then_e, out);
            collect_expr_constants(else_e, out);
        }
        VcExpr::Store {
            array,
            index,
            value,
        } => {
            collect_expr_constants(array, out);
            collect_expr_constants(index, out);
            collect_expr_constants(value, out);
        }
        VcExpr::Forall {
            lower, upper, body, ..
        }
        | VcExpr::Exists {
            lower, upper, body, ..
        } => {
            collect_expr_constants(lower, out);
            collect_expr_constants(upper, out);
            collect_expr_constants(body, out);
        }
        VcExpr::UninterpretedCall { args, .. } => {
            for a in args {
                collect_expr_constants(a, out);
            }
        }
        _ => {}
    }
}

fn pick_default_in_bounds(lo: Option<i128>, hi: Option<i128>) -> i128 {
    match (lo, hi) {
        (Some(l), Some(h)) => {
            if l <= 0 && 0 <= h {
                0
            } else {
                l
            }
        }
        (Some(l), None) => l.max(0),
        (None, Some(h)) => h.min(0),
        (None, None) => 0,
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn floor_div_i128(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r < 0 {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

fn ceil_div_i128(a: i128, b: i128) -> Option<i128> {
    if b <= 0 {
        return None;
    }
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r > 0 {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

#[test]
fn nested_wrap_lowering_retains_one_definition_per_intermediate() {
    let ty = VcType::machine_int(32, false);
    let x = VcExpr::var("__aux_wrap_0", ty.clone());
    for op in [ArithOp::Add, ArithOp::Sub] {
        let mut lowerer =
            SolverLowerer::new(&BTreeMap::from([("__aux_wrap_0".into(), ty.clone())]));
        let chain = (1..19).fold(x.clone(), |lhs, _| VcExpr::Arith {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(VcExpr::int_lit(1)),
            bits: Some(32),
            signed: false,
            overflow: OverflowMode::Modulo2Bits,
        });
        let result = lowerer.lower_term(&chain);
        assert!(matches!(result, VcExpr::Ite { .. }));
        assert_eq!(lowerer.extra_constraints.len(), 17);
        assert_eq!(lowerer.vars["__aux_wrap_0"], ty);
        assert_eq!(lowerer.vars.len(), 18);
    }
}

#[test]
fn nested_quantifiers_exceed_the_combined_budget_before_substitution() {
    let int = |name: &str| VcExpr::var(name, VcType::math_int());
    let nested = |width| {
        let sum = VcExpr::add_math(int("i"), VcExpr::add_math(int("j"), int("k")));
        let predicate = VcExpr::cmp(CmpOp::Le, sum, int("x"));
        ["k", "j", "i"]
            .into_iter()
            .fold(predicate, |body, var| VcExpr::Forall {
                var: var.into(),
                lower: Box::new(VcExpr::int_lit(0)),
                upper: Box::new(VcExpr::int_lit(width)),
                inclusive: false,
                body: Box::new(body),
            })
    };
    let small = nested(2);
    assert!(VcExpr::quantifier_budget_ok([&small]));
    assert!(matches!(small.simplify(), VcExpr::And(_)));

    let goal = nested(64);
    assert!(!VcExpr::quantifier_budget_ok([&goal]));
    assert_eq!(goal.simplify(), goal);
    let vc = VerificationCondition {
        id: "nested".into(),
        kind: VcKind::Assertion,
        description: "nested finite quantifiers".into(),
        clause_text: goal.to_string(),
        source_span: None,
        cfg_path: vec![BlockId(0)],
        free_vars: BTreeMap::from([("x".into(), VcType::math_int())]),
        premises: vec![],
        goal,
        observed_exprs: BTreeMap::new(),
    };
    assert!(matches!(
        solve_vc(&vc, &SolverOptions::default()),
        VcOutcome::Unknown { reason } if reason.contains("quantifier expansion")
    ));
}
