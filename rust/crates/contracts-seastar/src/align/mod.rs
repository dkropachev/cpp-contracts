//! Return-bit correspondence for the u64 specialization only. The reviewed
//! instruction patterns are part of the trusted translation to arithmetic.
mod linked;

use crate::{run_seastar_pilot, verify_seastar_pilot_receipt, SeastarError, SeastarPilotKind};
use contracts_antt::{AnTTProjectInput, AnTTRunner, DualKernelVerdict};
use contracts_exec::target_x86_64::parse_elf64_object;
use contracts_schema::{canonical_json_sha256, read_regular_to_string, sha256_bytes};
use serde_json::{json, Value};
use std::path::Path;

type Result<T> = std::result::Result<T, SeastarError>;

// Match complete definitions. Dev keeps the out-of-line template, while
// release inlines it in the two wrappers. The dev stack slots hold v and a.
const DEV_PREFIX: &str = "  %3 = alloca i64, align 8
  %4 = alloca i64, align 8
  store i64 %0, ptr %3, align 8
  store i64 %1, ptr %4, align 8
  %5 = load i64, ptr %3, align 8
  %6 = load i64, ptr %4, align 8
";
const DEV_UP: &str = "  %7 = add i64 %5, %6
  %8 = sub i64 %7, 1
  %9 = load i64, ptr %4, align 8
  %10 = sub i64 %9, 1
  %11 = xor i64 %10, -1
  %12 = and i64 %8, %11
  ret i64 %12";
const DEV_DOWN: &str = "  %7 = sub i64 %6, 1
  %8 = xor i64 %7, -1
  %9 = and i64 %5, %8
  ret i64 %9";
const RELEASE_UP: &str = "  %3 = add i64 %0, -1
  %4 = add i64 %3, %1
  %5 = sub i64 0, %1
  %6 = and i64 %4, %5
  ret i64 %6";
const RELEASE_DOWN: &str = "  %3 = sub i64 0, %1
  %4 = and i64 %0, %3
  ret i64 %4";

struct Pattern {
    symbol: &'static str,
    definition: String,
    code: Vec<u8>,
}

fn patterns(release: bool) -> [Pattern; 2] {
    [true, false].map(|up| pattern(release, up))
}

fn pattern(release: bool, up: bool) -> Pattern {
    let (symbol, definition, code) = if release {
        let (symbol, body, code): (_, _, &[u8]) = if up {
            // LEA v+a, DEC, NEG a, AND, RET
            (
                "pilot_align_up_u64",
                RELEASE_UP,
                &[
                    0x48, 0x8d, 0x04, 0x37, 0x48, 0xff, 0xc8, 0x48, 0xf7, 0xde, 0x48, 0x21, 0xf0,
                    0xc3,
                ],
            )
        } else {
            // MOV a, NEG, AND v, RET
            (
                "pilot_align_down_u64",
                RELEASE_DOWN,
                &[0x48, 0x89, 0xf0, 0x48, 0xf7, 0xd8, 0x48, 0x21, 0xf8, 0xc3],
            )
        };
        (symbol, format!("define dso_local noundef i64 @{symbol}(i64 noundef %0, i64 noundef %1) local_unnamed_addr #0 {{\n{body}\n}}"), code.to_vec())
    } else {
        let (symbol, body) = if up {
            ("_ZN7seastar8align_upImEET_S1_S1_", DEV_UP)
        } else {
            ("_ZN7seastar10align_downImEET_S1_S1_", DEV_DOWN)
        };
        // Save rbp, spill arguments, load v. For up, add a and subtract 1.
        let mut code = vec![
            0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x7d, 0xf8, 0x48, 0x89, 0x75, 0xf0, 0x48, 0x8b,
            0x45, 0xf8,
        ];
        if up {
            code.extend([0x48, 0x03, 0x45, 0xf0, 0x48, 0x83, 0xe8, 0x01]);
        }
        // Load a, SUB 1, XOR -1, AND, restore rbp, RET.
        code.extend([
            0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x83, 0xe9, 0x01, 0x48, 0x83, 0xf1, 0xff, 0x48, 0x21,
            0xc8, 0x5d, 0xc3,
        ]);
        (symbol, format!("define linkonce_odr dso_local noundef i64 @{symbol}(i64 noundef %0, i64 noundef %1) #0 comdat {{\n{DEV_PREFIX}{body}\n}}"), code)
    };
    Pattern {
        symbol,
        definition,
        code,
    }
}

impl Pattern {
    fn check(&self, ir: &str, code: &[u8]) -> Result<()> {
        if !ir.split("\n\n").any(|part| {
            part.lines()
                .skip_while(|line| line.starts_with(';'))
                .eq(self.definition.lines())
        }) || code != self.code
        {
            return Err(SeastarError::Pilot(format!(
                "unrecognized LLVM or x86-64 alignment body for {}",
                self.symbol
            )));
        }
        Ok(())
    }
}

pub fn verify(root: &Path, profile: &str, output: &Path) -> Result<Value> {
    let runner = AnTTRunner::discover()?;
    let run = run_seastar_pilot(
        root,
        SeastarPilotKind::Align,
        profile,
        output,
        &runner,
        None,
        vec![],
        true,
    )?;
    let replay =
        verify_seastar_pilot_receipt(&run.receipt, root, &run.workspace_dir, &run.pilot_config);
    if !replay.valid {
        return Err(SeastarError::Pilot(format!(
            "alignment replay failed: {:?}",
            replay.diagnostics
        )));
    }
    verify_replayed_run(&run, &runner)
}

/// Both callers replay the receipt against the workspace before checking its object.
pub(crate) fn verify_replayed_run(
    run: &crate::SeastarPilotRunResult,
    runner: &AnTTRunner,
) -> Result<Value> {
    let receipt = &run.receipt;
    let profile = &receipt.profile_id;
    if run.pilot != SeastarPilotKind::Align || !crate::PILOT_PROFILES.contains(&profile.as_str()) {
        return Err(SeastarError::Pilot(
            "expected a supported alignment pilot".into(),
        ));
    }
    if receipt.stage1_source.header_sha256
        != "c65279e149c76593fd6ace34f195e98477402c67728253cb6f0be302ccc57333"
        || receipt.stage1_source.harness_sha256
            != "9f8324f64b857ffd0045e72ca84913290da7e73e1d3595179c8d7a3c4afd75d6"
        || receipt.toolchain.compiler.binary_sha256 != crate::CLANG_SHA256
    {
        return Err(SeastarError::Pilot(
            "unreviewed alignment source or toolchain".into(),
        ));
    }
    let ir = read_regular_to_string(Path::new(&receipt.stage2_llvm_ir.llvm_ir_path))?;
    let obj = parse_elf64_object(Path::new(&receipt.stage3_x86_64.object_path))?;
    if obj.object_sha256 != receipt.stage3_x86_64.object_sha256
        || sha256_bytes(ir.as_bytes()) != receipt.stage2_llvm_ir.llvm_ir_sha256
    {
        return Err(SeastarError::Pilot("alignment build changed".into()));
    }
    let release = profile.ends_with("-release");
    let mut symbols = Vec::new();
    for shape in patterns(release) {
        let sym = obj.get_function(shape.symbol)?;
        if !sym.relocations.is_empty() {
            return Err(SeastarError::Pilot(
                "unexpected alignment relocation".into(),
            ));
        }
        shape.check(&ir, &sym.raw_bytes)?;
        symbols.push(
            json!({"symbol":shape.symbol,"instructions":shape.definition,"bytes":shape.code}),
        );
    }
    let linked_image = match (
        run.pilot_config.link_pie_executable,
        &receipt.stage3_x86_64.executable_inspection,
    ) {
        (true, Some(image)) => {
            let bytes = contracts_schema::read_regular_bytes(Path::new(&image.file_path))?;
            Some(linked::check(&bytes, &image.sha256, release)?)
        }
        (false, None) => None,
        _ => {
            return Err(SeastarError::Pilot(
                "inconsistent alignment link request".into(),
            ))
        }
    };
    let evidence = json!({"profile":profile, "pilot_receipt_sha256":receipt.receipt_sha256, "functions":symbols, "linked_image":linked_image,
        "assumptions":["Reviewed translation of the two complete instruction sequences to unsigned arithmetic",
        "System V x86-64 register arguments, valid private stack and red zone, normal return",
        "Bitwise complement of a 64-bit word x is UINT64_MAX minus x"]});
    let binding = canonical_json_sha256(&evidence)?;
    let mut project = AnTTProjectInput::new("align_values");
    project.add_file(
        "src/Lib.antt",
        format!(
            "-- Reviewed instructions {binding}\n{}",
            include_str!("values.antt")
        ),
    );
    let names: &[&str] = if release {
        &["up_ir", "up_object", "down_ir", "down_object"]
    } else {
        &["up_mask", "down_ir"]
    };
    for name in names {
        project.show_theorem(format!("align_values.{name}"));
    }
    let proof = runner.verify_project(&project)?;
    proof.verify_integrity()?;
    if proof.verdict != DualKernelVerdict::Passed
        || proof.dual_kernel.shown_theorems != project.shown_theorems
        || proof.dual_kernel.axioms_none_count != names.len()
        || !proof.dual_kernel.terminal_passed
        || proof.allow_axioms_used
        || proof.allow_holes_used
        || proof.tools.antt_sha256 != crate::ANTT_SHA256
        || proof.tools.antt_core_sha256 != crate::ANTT_CORE_SHA256
    {
        return Err(SeastarError::Pilot(
            "alignment proof or toolchain mismatch".into(),
        ));
    }
    Ok(
        json!({"schema_version":1,"kind":"seastar-align-u64-return-bits","return_bits":"conditional",
        "executable_outcome":"unproved","whole_project_complete":false,"evidence":evidence,"pilot_receipt":receipt,"antt_receipt":proof}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn changes_to_either_representation_are_rejected() {
        for shape in patterns(true).into_iter().chain(patterns(false)) {
            shape.check(&shape.definition, &shape.code).unwrap();
            assert!(shape
                .check(&shape.definition.replace("and i64", "or i64"), &shape.code)
                .is_err());
            let mut bytes = shape.code.clone();
            let i = bytes.iter().rposition(|b| *b == 0x21).unwrap();
            bytes[i] = 0x09;
            assert!(shape.check(&shape.definition, &bytes).is_err());
        }
    }
    #[test]
    fn alignment_pilot_matrix() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let root = std::path::PathBuf::from(std::env::var_os("SEASTAR_ROOT").unwrap());
        let dir = tempfile::tempdir().unwrap();
        let work = std::env::var_os("SEASTAR_PROOF_OUTPUT")
            .map(|p| Path::new(&p).join("alignment"))
            .unwrap_or_else(|| dir.path().to_owned());
        let runner = AnTTRunner::discover().unwrap();
        let matrix =
            crate::run_seastar_executable_matrix(&root, &work, &runner, None, Vec::new(), true)
                .unwrap();
        assert_eq!(
            matrix.overall_verdict,
            contracts_exec::matrix::MatrixVerdict::Incomplete
        );
        assert_eq!(matrix.pilot_runs.len(), crate::PILOT_PROFILES.len() * 2);
        assert_eq!(matrix.bitfield_getter_checks.len(), crate::PILOT_PROFILES.len());
        for &prof in crate::PILOT_PROFILES {
            let entry = &matrix.bitfield_getter_checks[prof];
            assert_eq!(entry["profile"], prof);
            assert_eq!(entry["executable_outcome"], "unproved");
            assert_eq!(entry["whole_project_complete"], false);
            assert_eq!(entry["status"], "conditional");
            let batch = &entry["batch"];
            assert_eq!(batch["projections"].as_array().unwrap().len(), 7);
            let locations = batch["linked_image"]["locations"].as_array().unwrap();
            if prof.ends_with("-debug") {
                assert_eq!(locations.len(), 14);
                assert_eq!(batch["sanitizers"]["shadow_reads"], 2);
                assert_eq!(batch["sanitizers"]["shadow_values"], 256);
            } else {
                assert_eq!(locations.len(), 7);
                assert!(batch.get("sanitizers").is_none());
            }
        }
        assert_eq!(
            matrix.frame_header_method_checks.len(),
            crate::PILOT_PROFILES.len()
        );
        for &prof in crate::PILOT_PROFILES {
            let entry = &matrix.frame_header_method_checks[prof];
            assert_eq!(entry["profile"], prof);
            assert_eq!(entry["executable_outcome"], "unproved");
            assert_eq!(entry["whole_project_complete"], false);
            assert_eq!(entry["status"], "conditional");
            assert_eq!(entry["batch"]["methods"].as_array().unwrap().len(), 2);
            let locations = entry["batch"]["linked_image"]["locations"]
                .as_array()
                .unwrap();
            if prof.ends_with("-debug") {
                assert_eq!(locations.len(), 4);
                assert_eq!(entry["batch"]["sanitizers"]["shadow_reads"], 2);
                assert_eq!(entry["batch"]["sanitizers"]["shadow_values"], 256);
            } else {
                assert_eq!(locations.len(), 2);
                assert!(entry["batch"].get("sanitizers").is_none());
            }
        }
        assert!(matrix.matrix_report.clean_equals_incremental);
        assert_eq!(matrix.replayed_receipts.len(), matrix.pilot_runs.len());
        for (cell, hash) in matrix.pilot_runs.iter().rev().zip(&matrix.replayed_receipts) {
            assert_eq!(hash, &cell.receipt_sha256);
        }
        for cell in &matrix.pilot_runs {
            assert_eq!(
                cell.executable_outcome,
                contracts_schema::ProofStatus::Unproved
            );
            if cell.pilot == SeastarPilotKind::Gate {
                assert!(cell.align_return_bits.is_none());
                let observation = cell.gate_observation.as_ref().unwrap();
                let evidence = &observation["proof"]["evidence"]["observer"];
                assert_eq!(evidence["pilot_receipt_sha256"], cell.receipt_sha256);
                let path = work.join(format!("gate_{}.bin", cell.profile_id));
                crate::gate::observer::test_link(observation, &path, cell.profile_id.ends_with("-release"));
                continue;
            }
            let profile = &cell.profile_id;
            let report = cell.align_return_bits.as_ref().unwrap();
            assert_eq!(report["evidence"]["profile"], profile.as_str());
            assert_eq!(
                report["evidence"]["pilot_receipt_sha256"],
                cell.receipt_sha256
            );
            assert_eq!(report["evidence"]["functions"].as_array().unwrap().len(), 2);
            let image = &report["pilot_receipt"]["stage3_x86_64"]["executable_inspection"];
            let linked = &report["evidence"]["linked_image"];
            assert_eq!(linked["sha256"], image["sha256"]);
            assert_eq!(linked["locations"].as_array().unwrap().len(), 2);
            let bytes = std::fs::read(image["file_path"].as_str().unwrap()).unwrap();
            for location in linked["locations"].as_array().unwrap() {
                let mut changed = bytes.clone();
                changed[location["file_offset"].as_u64().unwrap() as usize] ^= 1;
                // Recompute the digest to exercise the symbol check independently.
                assert!(linked::check(
                    &changed,
                    &sha256_bytes(&changed),
                    profile.ends_with("-release")
                )
                .is_err());
            }
            // Moving the file mapping must fail even when the symbol bytes still match.
            let mut misplaced = bytes.clone();
            let table = u64::from_le_bytes(bytes[32..40].try_into().unwrap()) as usize;
            let segment = linked["locations"][0]["segment"].as_u64().unwrap() as usize;
            misplaced[table + 56 * segment + 8] ^= 1;
            assert!(linked::check(
                &misplaced,
                &sha256_bytes(&misplaced),
                profile.ends_with("-release")
            )
            .is_err());
            let count = if profile.ends_with("-release") { 4 } else { 2 };
            assert_eq!(
                report["antt_receipt"]["dual_kernel"]["axioms_none_count"],
                count
            );
            assert_eq!(report["return_bits"], "conditional");
            assert_eq!(report["executable_outcome"], "unproved");
            if let Some(out) = std::env::var_os("SEASTAR_PROOF_OUTPUT") {
                contracts_schema::atomic_write_json(
                    &Path::new(&out).join(format!("align-{profile}.json")),
                    report,
                )
                .unwrap();
            }
        }

        // Copy only a receipt into a separate workspace. A wrong digest
        // must fail before validation, and the right digest alone cannot
        // stand in for missing live artifacts.
        let cell = &matrix.pilot_runs[0];
        let scratch = tempfile::tempdir().unwrap();
        let cfg = crate::build_seastar_pilot_config(
            &root, cell.pilot, &cell.profile_id, scratch.path(), None, vec![], true,
        ).unwrap();
        let name = format!("{}_{}_receipt.json", cfg.pilot_name, cfg.profile_id);
        std::fs::copy(work.join(&name), scratch.path().join(&name)).unwrap();
        use contracts_exec::pilot::PilotEvidenceReceipt;
        assert!(PilotEvidenceReceipt::replay(&cfg, &"0".repeat(64), |_| panic!()).is_err());
        assert!(PilotEvidenceReceipt::replay(&cfg, &cell.receipt_sha256, |r| {
            verify_seastar_pilot_receipt(r, &root, scratch.path(), &cfg)
        }).is_err());
    }
}
