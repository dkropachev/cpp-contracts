//! AnTT theorem and project emitters for all 22 verification domains across
//! `verification/*`, `lifetime/*`, `asynchronous/*`, and `preservation/*`.
//!
//! Every emitted project targets the exact SHA-256 pinned `.antt` libraries in
//! `contracts-antt` and produces constructive theorems discharged by both
//! `antt check` and `antt-core --kernel both` (zero axioms, zero holes).

use contracts_antt::{find_library, AnTTProjectInput};

use crate::error::VerifyError;
use crate::model::{ObligationSpec, ScalarExpr, VerificationDomain, VerificationTarget};

fn render_scalar_expr(expr: &ScalarExpr) -> String {
    match expr {
        ScalarExpr::Literal { value } => format!("(literal {value})"),
        ScalarExpr::Parameter { index } => format!("(parameter {index})"),
        ScalarExpr::Add {
            modulus,
            left,
            right,
        } => format!(
            "(add {modulus} {} {})",
            render_scalar_expr(left),
            render_scalar_expr(right)
        ),
        ScalarExpr::Subtract {
            modulus,
            left,
            right,
        } => format!(
            "(subtract {modulus} {} {})",
            render_scalar_expr(left),
            render_scalar_expr(right)
        ),
        ScalarExpr::Multiply {
            modulus,
            left,
            right,
        } => format!(
            "(multiply {modulus} {} {})",
            render_scalar_expr(left),
            render_scalar_expr(right)
        ),
        ScalarExpr::Less { left, right } => {
            format!(
                "(less {} {})",
                render_scalar_expr(left),
                render_scalar_expr(right)
            )
        }
        ScalarExpr::LessEqual { left, right } => format!(
            "(less_equal {} {})",
            render_scalar_expr(left),
            render_scalar_expr(right)
        ),
        ScalarExpr::Equal { left, right } => {
            format!(
                "(equal {} {})",
                render_scalar_expr(left),
                render_scalar_expr(right)
            )
        }
        ScalarExpr::Select {
            condition,
            then_expr,
            else_expr,
        } => format!(
            "(select {} {} {})",
            render_scalar_expr(condition),
            render_scalar_expr(then_expr),
            render_scalar_expr(else_expr)
        ),
    }
}

fn nest_unary(op: &str, count: u64, base: &str) -> String {
    let mut acc = base.to_string();
    for _ in 0..count {
        acc = format!("({op} {acc})");
    }
    acc
}

fn antt_bool(b: bool) -> &'static str {
    if b { "true" } else { "false" }
}

fn validate_domain_obligation_match(
    domain: VerificationDomain,
    obligation: &ObligationSpec,
) -> Result<(), VerifyError> {
    let expected = match obligation {
        ObligationSpec::RawAdversarial { .. } => return Ok(()),
        ObligationSpec::SharedScalarUnit { .. } => VerificationDomain::Scalar,
        ObligationSpec::ScalarEval { .. } => VerificationDomain::Scalar,
        ObligationSpec::StructuredDowncast { .. } => VerificationDomain::Structured,
        ObligationSpec::CollectionHandle { .. } => VerificationDomain::Collections,
        ObligationSpec::CleanupDescent { .. } => VerificationDomain::Cleanup,
        ObligationSpec::BoundaryPublish { .. } => VerificationDomain::Boundary,
        ObligationSpec::CallbackAdmit { .. } => VerificationDomain::Callback,
        ObligationSpec::ExitsOwnership { .. } => VerificationDomain::Exits,
        ObligationSpec::ExternalResume { .. } => VerificationDomain::External,
        ObligationSpec::InterferenceOrder { .. } => VerificationDomain::Interference,
        ObligationSpec::LoansDisjoint { .. } => VerificationDomain::Loans,
        ObligationSpec::MemoryBitProjection { .. } => VerificationDomain::Memory,
        ObligationSpec::EventsTerminalPath { .. } => VerificationDomain::Events,
        ObligationSpec::SpecializationFinish { .. } => VerificationDomain::Specialization,
        ObligationSpec::TransferProgress { .. } => VerificationDomain::Transfer,
        ObligationSpec::LifetimeStateWrite { .. } => VerificationDomain::Lifetime,
        ObligationSpec::LoopInvariant { .. } => VerificationDomain::Loops,
        ObligationSpec::AsyncFrameTransition { .. } => VerificationDomain::AsyncFrameLifetime,
        ObligationSpec::AsyncTemporalSafety { .. } => VerificationDomain::AsyncTemporalSafety,
        ObligationSpec::AsyncConditionalProgress { .. } => {
            VerificationDomain::AsyncConditionalProgress
        }
        ObligationSpec::PreservationScalarEq { .. } => VerificationDomain::PreservationScalar,
        ObligationSpec::PreservationStateEq { .. } => VerificationDomain::PreservationState,
        ObligationSpec::PreservationLoopEq { .. } => VerificationDomain::PreservationLoops,
    };
    if domain != expected {
        return Err(VerifyError::IntegrityViolation(format!(
            "domain `{domain}` does not match obligation kind (expected domain `{expected}`)"
        )));
    }
    Ok(())
}

/// Emit a complete self-contained `AnTTProjectInput` targeting the exact packaged
/// `.antt` libraries required by `target.domain` and `target.obligation`.
pub fn emit_antt_project(target: &VerificationTarget) -> Result<AnTTProjectInput, VerifyError> {
    validate_domain_obligation_match(target.domain, &target.obligation)?;
    match &target.obligation {
        ObligationSpec::SharedScalarUnit { unit } => {
            let artifacts = crate::shared_scalar::generate_shared_scalar_artifacts(unit)?;
            Ok(artifacts.project)
        }

        ObligationSpec::ScalarEval {
            expr,
            env_default,
            expected,
            guard_expr,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Scalar")?;
            let expr_s = render_scalar_expr(expr);
            let body_code = match guard_expr {
                Some(g) => format!("(scope (guard {} (returns {expr_s})))", render_scalar_expr(g)),
                None => format!("(scope (returns {expr_s}))"),
            };
            let lib = format!(
                "pub mod Scalar\n\
                 from Prim.Native.Nat use ℕ\n\
                 from std.Bool use Bool, true, ◌&&◌\n\
                 from native.Bool use eqb\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Scalar use Expr, Code, literal, parameter, add, subtract, multiply, equal, less, less_equal, select, scope, returns, guard, run, succeeds\n\n\
                 abbrev pub target_code : Code\n\
                 target_code = {body_code}\n\n\
                 pub source_contract : (succeeds target_code (λ _. {env_default}) && eqb (run target_code (λ _. {env_default})) {expected}) ≡ true\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::StructuredDowncast {
            active_tag,
            required_tag,
            payload,
            expect_valid,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Structured")?;
            let expected_val = if *expect_valid {
                format!("(integer {payload})")
            } else {
                "invalid".to_string()
            };
            let lib = format!(
                "pub mod Structured\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Structured use Value, integer, invalid, downcast\n\n\
                 pub source_contract : downcast {active_tag} {required_tag} (integer {payload}) ≡ {expected_val}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::CollectionHandle {
            handle,
            payload,
            expect_alive_before,
            expect_alive_after_erase,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Collections")?;
            let before = antt_bool(*expect_alive_before);
            let after = antt_bool(*expect_alive_after_erase);
            let lib = format!(
                "pub mod Collections\n\
                 from std.Bool use Bool, true, false, beq, ◌&&◌\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Collections use Links, nil, link, alive, erase\n\n\
                 pub source_contract : (beq (alive (link {handle} {payload} nil) {payload}) {before} && beq (alive (erase (link {handle} {payload} nil) {handle}) {payload}) {after}) ≡ true\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::CleanupDescent {
            rank,
            field_ranks,
            expect_valid,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Cleanup")?;
            let mut fields_term = "nil".to_string();
            for &r in field_ranks.iter().rev() {
                fields_term = format!("(add {r} {fields_term})");
            }
            let expected = antt_bool(*expect_valid);
            let lib = format!(
                "pub mod Cleanup\n\
                 from std.Bool use Bool, true, false\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Cleanup use Fields, nil, add, descent\n\n\
                 pub source_contract : descent {rank} {fields_term} ≡ {expected}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::BoundaryPublish {
            base,
            written,
            expected_prefix,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Boundary")?;
            let lib = format!(
                "pub mod Boundary\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Boundary use Reply, success, publish\n\n\
                 pub source_contract : publish {base} (success {written}) ≡ {expected_prefix}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::CallbackAdmit {
            target: target_id,
            known_targets,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Callback")?;
            let mut targets_term = "outside".to_string();
            for &t in known_targets.iter().rev() {
                targets_term = format!("(also {t} {targets_term})");
            }
            let proof_term = match known_targets.iter().position(|&t| t == *target_id) {
                Some(idx) => nest_unary("tail", idx as u64, "(head refl)"),
                None => "(extension refl)".to_string(),
            };
            let lib = format!(
                "pub mod Callback\n\
                 from std.Bool use Bool, false\n\
                 from std.Path use refl\n\
                 from Callback use Targets, outside, also, Admits, head, tail, extension\n\n\
                 pub source_contract : Admits (λ _. false) {target_id} {targets_term}\n\
                 source_contract = {proof_term}\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::ExitsOwnership {
            site,
            initial_bytes,
            capacity,
            expected_result,
        } => {
            let mut proj = AnTTProjectInput::new("exits");
            proj.add_packaged_library("verification/Scalar")?;
            proj.add_packaged_library("verification/Collections")?;
            proj.add_packaged_library("verification/Boundary")?;
            proj.add_packaged_library("verification/Exits")?;
            let lib = format!(
                "pub mod Scalar\n\
                 pub mod Collections\n\
                 pub mod Boundary\n\
                 pub mod Exits\n\
                 from native.Bool use eqb\n\
                 from std.Bool use Bool, true, ◌&&◌\n\
                 from std.Path use refl, ◌≡◌\n\
                 from exits.Scalar use literal\n\
                 from exits.Collections use nil\n\
                 from exits.Exits use Program, acquire, store, release, finish, accepts\n\n\
                 pub source_contract : accepts true (acquire {site} {initial_bytes} (store {site} (literal {capacity}) (release {site} (literal {capacity}) (finish 0 (literal {expected_result}))))) nil (λ _. 0) (λ tag val. eqb tag 0 && eqb val {expected_result}) ≡ true\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("exits.source_contract");
            Ok(proj)
        }

        ObligationSpec::ExternalResume {
            pc,
            dst,
            state,
            work,
            payload,
            expected_work,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/External")?;
            let lib = format!(
                "pub mod External\n\
                 from std.Path use refl, ◌≡◌\n\
                 from External use Value, word, Run, returns, Step, advanced, resume\n\n\
                 pub source_contract : resume {pc} {dst} (returns {state} {work} (word {payload})) ≡ advanced {pc} {dst} {state} {expected_work} (word {payload})\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::InterferenceOrder {
            actor_rank,
            lock_rank,
            ordered_atomic,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            let memory_lib = find_library("verification/Memory").ok_or_else(|| {
                VerifyError::IntegrityViolation("missing packaged verification/Memory".to_string())
            })?;
            let interf_lib = find_library("verification/Interference").ok_or_else(|| {
                VerifyError::IntegrityViolation(
                    "missing packaged verification/Interference".to_string(),
                )
            })?;
            let r0_level = nest_unary("above", *actor_rank, "base");
            let r1_level = nest_unary("above", *lock_rank, "base");
            let inc_proof = nest_unary("lift", *actor_rank, "bottom");
            let ord_str = antt_bool(*ordered_atomic);
            let instance_block = format!(
                "pub data Resource : Type 0 where\n\
                 \x20 r0 r1 : Resource\n\n\
                 pub data Need : Resource → Resource → Type 0 where\n\
                 \x20 e0 : Need r0 r1\n\n\
                 abbrev pub rank : Resource → Level\n\
                 rank r0 = {r0_level}\n\
                 rank r1 = {r1_level}\n\n\
                 pub increasing : {{x y : Resource}} → Need x y → Below (rank x) (rank y)\n\
                 increasing e0 = {inc_proof}\n"
            );
            let instantiated = interf_lib.content.replace("-- INSTANCE", &instance_block);
            let lib = format!(
                "{}\n{}\n\
                 pub source_contract : Checked (program r0 (lock r1 (access r1 (acquire {ord_str} (unlock r1 stop)))) end)\n\
                 source_contract = checked (enter e0 done (use_guard top (win refl (leave finish)))) complete\n",
                memory_lib.content, instantiated
            );
            proj.packaged_libraries.push("verification/Memory".to_string());
            proj.packaged_libraries
                .push("verification/Interference".to_string());
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::LoansDisjoint {
            start_a,
            len_a,
            start_b,
            len_b,
            expect_apart,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Loans")?;
            let expected = antt_bool(*expect_apart);
            let lib = format!(
                "pub mod Loans\n\
                 from std.Bool use Bool, true, false\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Loans use apart\n\n\
                 pub source_contract : apart {start_a} {len_a} {start_b} {len_b} ≡ {expected}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::MemoryBitProjection {
            same_bit,
            new_value,
            old_value,
            expected,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Memory")?;
            let lib = format!(
                "pub mod Memory\n\
                 from std.Bool use Bool, true, false\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Memory use project_bit\n\n\
                 pub source_contract : project_bit {} {} {} ≡ {}\n\
                 source_contract = refl\n",
                antt_bool(*same_bit),
                antt_bool(*new_value),
                antt_bool(*old_value),
                antt_bool(*expected)
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::EventsTerminalPath {
            expect_success_release,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Events")?;
            let expected = antt_bool(*expect_success_release);
            let lib = format!(
                "pub mod Events\n\
                 from std.Bool use Bool, true, false\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Events use Path, stop, release, dispose, Exit, success, finish\n\n\
                 pub source_contract : finish success 0 (release (dispose stop)) ≡ {expected}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::SpecializationFinish {
            release,
            dtor_ok,
            expect_dropped_normal,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Specialization")?;
            let cleanup_ctor = if *release { "release" } else { "propagate" };
            let ok_str = antt_bool(*dtor_ok);
            let expected = if *expect_dropped_normal {
                "dropped (normal 0)"
            } else {
                "dropped unwind"
            };
            let lib = format!(
                "pub mod Specialization\n\
                 from std.Bool use Bool, true, false\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Specialization use Cleanup, release, propagate, Exit, normal, unwind, Trace, dropped, finish\n\n\
                 pub source_contract : finish {cleanup_ctor} {ok_str} (normal 0) ≡ {expected}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::TransferProgress {
            steps,
            expect_eventual,
        } => {
            let mut proj = AnTTProjectInput::new("transfer");
            proj.add_packaged_library("asynchronous/Temporal")?;
            proj.add_packaged_library("verification/Transfer")?;
            let witness = if *expect_eventual {
                nest_unary("later", *steps, "(now refl)")
            } else {
                "now refl".to_string()
            };
            let target_tick = if *expect_eventual { *steps } else { steps + 1 };
            let lib = format!(
                "pub mod Temporal\n\
                 pub mod Transfer\n\
                 from Prim.Native.Nat use ℕ\n\
                 from native.Bool use eqb\n\
                 from std.Bool use true\n\
                 from std.Path use refl, ◌≡◌\n\
                 from transfer.Temporal use Eventually, now, later\n\n\
                 pub source_contract : Eventually (λ t. eqb t {target_tick} ≡ true) 0\n\
                 source_contract = {witness}\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("transfer.source_contract");
            Ok(proj)
        }

        ObligationSpec::LifetimeStateWrite {
            cell_addr,
            written_value,
            expected_value,
            expected_status,
        } => {
            let mut proj = AnTTProjectInput::new("cpp_contracts_checked");
            proj.add_packaged_library("lifetime/Lifetime")?;
            proj.add_packaged_library("lifetime/ProofLemmas")?;
            let lib = format!(
                "pub mod Lifetime\n\
                 pub mod ProofLemmas\n\
                 from native.Bool use eqb\n\
                 from std.Bool use Bool, true, ◌&&◌\n\
                 from std.Path use refl, ◌≡◌\n\
                 from cpp_contracts_checked.Lifetime use Code, Expr, literal, write, run\n\n\
                 abbrev pub final_mem : ℕ → ℕ\n\
                 final_mem = run (write (literal {cell_addr}) (literal {written_value})) (λ _. 0) (λ _. 0)\n\n\
                 pub source_contract : (eqb (final_mem {cell_addr}) {expected_value} && eqb (final_mem 0) {expected_status}) ≡ true\n\
                 source_contract = refl\n"
            );
            // `ℕ` needs to be in scope
            let lib = format!("from Prim.Native.Nat use ℕ\n{lib}");
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("cpp_contracts_checked.source_contract");
            Ok(proj)
        }

        ObligationSpec::LoopInvariant {
            fuel,
            init_counter,
            limit,
            expected_final,
        } => {
            let mut proj = AnTTProjectInput::new("cpp_contracts_checked");
            proj.add_packaged_library("lifetime/Lifetime")?;
            proj.add_packaged_library("lifetime/Loops")?;
            proj.add_packaged_library("lifetime/ProofLemmas")?;
            let lib = format!(
                "pub mod Lifetime\n\
                 pub mod Loops\n\
                 pub mod ProofLemmas\n\
                 from Prim.Native.Nat use ℕ\n\
                 from native.Bool use eqb\n\
                 from std.Bool use Bool, true, ◌&&◌\n\
                 from std.Path use refl, ◌≡◌\n\
                 from cpp_contracts_checked.Lifetime use Code, Expr, literal, cell, add, less, skip, write, sequence, run, put\n\
                 from cpp_contracts_checked.Loops use unroll\n\n\
                 abbrev pub loop_code : Code\n\
                 loop_code = unroll {fuel} skip (less (cell (literal 4)) (literal {limit})) (write (literal 4) (add 256 (cell (literal 4)) (literal 1)))\n\n\
                 abbrev pub final_mem : ℕ → ℕ\n\
                 final_mem = run loop_code (λ _. 0) (put (λ _. 0) 4 {init_counter})\n\n\
                 pub source_contract : (eqb (final_mem 4) {expected_final} && eqb (final_mem 0) 0) ≡ true\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("cpp_contracts_checked.source_contract");
            Ok(proj)
        }

        ObligationSpec::AsyncFrameTransition {
            initial_state,
            initial_pc,
            next_pc,
            expected_pc,
        } => {
            let mut proj = AnTTProjectInput::new("cpp_contracts_checked");
            proj.add_packaged_library_as("lifetime/Lifetime", "src/ScalarLifetime.antt")?;
            proj.add_packaged_library_as("asynchronous/FrameLifetime", "src/Lifetime.antt")?;
            proj.add_packaged_library("asynchronous/FrameRules")?;
            let lib = format!(
                "pub mod ScalarLifetime\n\
                 pub mod Lifetime\n\
                 pub mod FrameRules\n\
                 from Prim.Native.Nat use ℕ\n\
                 from native.Bool use eqb\n\
                 from std.Bool use Bool, true, ◌&&◌\n\
                 from std.Path use refl, ◌≡◌\n\
                 from cpp_contracts_checked.Lifetime use skip, run, put, frame_step\n\n\
                 abbrev pub init_mem : ℕ → ℕ\n\
                 init_mem = put (put (λ _. 0) 4 {initial_state}) 5 {initial_pc}\n\n\
                 abbrev pub stepped : ℕ → ℕ\n\
                 stepped = run (frame_step 4 5 {initial_pc} {next_pc} skip) (λ _. 0) init_mem\n\n\
                 pub source_contract : (eqb (stepped 5) {expected_pc} && eqb (stepped 0) 0) ≡ true\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("cpp_contracts_checked.source_contract");
            Ok(proj)
        }

        ObligationSpec::AsyncTemporalSafety {
            cell_addr,
            value,
            expected_value,
        } => {
            let mut proj = AnTTProjectInput::new("cpp_contracts_checked");
            proj.add_packaged_library("lifetime/Lifetime")?;
            proj.add_packaged_library("asynchronous/StateRules")?;
            proj.add_packaged_library("asynchronous/Temporal")?;
            let lib = format!(
                "pub mod Lifetime\n\
                 pub mod StateRules\n\
                 pub mod Temporal\n\
                 from Prim.Native.Nat use ℕ\n\
                 from std.Path use refl, ◌≡◌\n\
                 from cpp_contracts_checked.Lifetime use literal, write, skip, sequence, run\n\
                 from cpp_contracts_checked.StateRules use sequence_go\n\n\
                 pub source_contract : run (sequence (write (literal {cell_addr}) (literal {value})) skip) (λ _. 0) (λ _. 0) {cell_addr} ≡ {expected_value}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("cpp_contracts_checked.source_contract");
            Ok(proj)
        }

        ObligationSpec::AsyncConditionalProgress {
            delay_ticks,
            expect_eventual,
        } => {
            let mut proj = AnTTProjectInput::new("transfer");
            proj.add_packaged_library("asynchronous/Temporal")?;
            proj.add_packaged_library("verification/Transfer")?;
            let witness = if *expect_eventual {
                nest_unary("later", *delay_ticks, "(now refl)")
            } else {
                "now refl".to_string()
            };
            let target_tick = if *expect_eventual {
                *delay_ticks
            } else {
                delay_ticks + 1
            };
            let lib = format!(
                "pub mod Temporal\n\
                 pub mod Transfer\n\
                 from Prim.Native.Nat use ℕ\n\
                 from native.Bool use eqb\n\
                 from std.Bool use true\n\
                 from std.Path use refl, ◌≡◌\n\
                 from transfer.Temporal use Eventually, Leads, now, later, compose\n\n\
                 pub source_contract : Eventually (λ t. eqb t {target_tick} ≡ true) 0\n\
                 source_contract = {witness}\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("transfer.source_contract");
            Ok(proj)
        }

        ObligationSpec::PreservationScalarEq {
            modulus,
            lhs,
            rhs,
            expected_equal,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_packaged_library("verification/Scalar")?;
            proj.add_packaged_library("preservation/AstScalar")?;
            let expected = antt_bool(*expected_equal);
            let lib = format!(
                "pub mod Scalar\n\
                 pub mod AstScalar\n\
                 from native.Bool use eqb\n\
                 from std.Bool use Bool, true, false\n\
                 from std.Path use refl, ◌≡◌\n\
                 from Scalar use eval, add, literal\n\
                 from AstScalar use value, sum, constant\n\n\
                 pub source_contract : eqb (value (sum {modulus} (constant {lhs}) (constant {rhs})) (λ _. 0)) (eval (add {modulus} (literal {lhs}) (literal {rhs})) (λ _. 0)) ≡ {expected}\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("obligations.source_contract");
            Ok(proj)
        }

        ObligationSpec::PreservationStateEq {
            slot,
            value,
            expected_value,
        } => {
            let mut proj = AnTTProjectInput::new("preservation");
            proj.add_packaged_library("verification/Scalar")?;
            proj.add_packaged_library("verification/Collections")?;
            proj.add_packaged_library("verification/Preservation")?;
            proj.add_packaged_library("preservation/AstState")?;
            let lib = format!(
                "pub mod Scalar\n\
                 pub mod Collections\n\
                 pub mod Preservation\n\
                 pub mod AstState\n\
                 from Prim.Native.Nat use ℕ\n\
                 from native.Bool use eqb\n\
                 from std.Bool use Bool, true, ◌&&◌\n\
                 from std.Path use refl, ◌≡◌\n\
                 from preservation.AstState use Action, Term, number, save_value, execute\n\n\
                 abbrev pub ast_mem : ℕ → ℕ\n\
                 ast_mem = execute (save_value (number {slot}) (number {value})) (λ _. 0) (λ _. 0)\n\n\
                 pub source_contract : (eqb (ast_mem {slot}) {expected_value} && eqb (ast_mem 0) 0) ≡ true\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("preservation.source_contract");
            Ok(proj)
        }

        ObligationSpec::PreservationLoopEq {
            fuel,
            expected_status,
        } => {
            let mut proj = AnTTProjectInput::new("preservation");
            proj.add_packaged_library("lifetime/Lifetime")?;
            // Mirror `cpp_contracts/preservation/loop_generate.py`: re-namespace `Loops.antt` into `preservation`.
            let loops_lib = find_library("lifetime/Loops").ok_or_else(|| {
                VerifyError::IntegrityViolation("missing packaged lifetime/Loops".to_string())
            })?;
            let renamespaced_loops = loops_lib
                .content
                .replace("cpp_contracts_checked.", "preservation.");
            proj.add_file("src/Loops.antt", renamespaced_loops);
            proj.packaged_libraries.push("lifetime/Loops".to_string());
            proj.add_packaged_library("preservation/AstState")?;
            proj.add_packaged_library("preservation/AstLoops")?;
            let lib = format!(
                "pub mod Lifetime\n\
                 pub mod Loops\n\
                 pub mod AstState\n\
                 pub mod AstLoops\n\
                 from Prim.Native.Nat use ℕ\n\
                 from native.Bool use eqb\n\
                 from std.Bool use Bool, true\n\
                 from std.Path use refl, ◌≡◌\n\
                 from preservation.AstState use Action, Term, nothing, number, execute\n\
                 from preservation.AstLoops use source_unroll\n\n\
                 abbrev pub unrolled_mem : ℕ → ℕ\n\
                 unrolled_mem = execute (source_unroll {fuel} nothing (number 0) nothing) (λ _. 0) (λ _. 0)\n\n\
                 pub source_contract : eqb (unrolled_mem 0) {expected_status} ≡ true\n\
                 source_contract = refl\n"
            );
            proj.add_file("src/Lib.antt", lib);
            proj.show_theorem("preservation.source_contract");
            Ok(proj)
        }

        ObligationSpec::RawAdversarial {
            source_override,
            theorem_name,
        } => {
            let mut proj = AnTTProjectInput::new("obligations");
            proj.add_file("src/Lib.antt", source_override.clone());
            proj.show_theorem(theorem_name.clone());
            Ok(proj)
        }
    }
}
