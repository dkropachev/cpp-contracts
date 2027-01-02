use super::*;
use crate::exec_cmd::{
    replay_rust_m2_antt_certificate, run_rust_m2_pipeline, validate_rust_m2_receipt,
};
use contracts_antt::AnTTToolchain;
use std::{fs, process::Command};

// Compile normally. The unoptimized body has exception spills and separate
// calls to drop glue. The optimized body merges the returns with a phi and
// calls the destructor directly. No instruction text is supplied as a proof.
const SOURCE: &str = r#"
#[inline(never)]
pub fn clear(word:u64, bits:u64) -> u64 {
    word & !bits
}

#[inline(never)]
pub fn shrink(signed:i64) -> i64 {
    signed >> 5
}

#[inline(never)]
pub fn negate(value:i64) -> i64 {
    -value
}

pub struct Owner(pub u64);
impl Drop for Owner {
    #[inline(never)]
    fn drop(&mut self) {
        if self.0 == 0 { panic!() }
    }
}

pub fn update(pair: &mut (u64, u64), limit: u64, _owner: Owner) -> u64 {
    let saved = pair.0;
    if saved < limit {
        let next = pair.1 + limit;
        pair.1 = next;
        return next;
    }
    pair.0 = limit;
    saved
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[test]
    fn effects_are_visible_on_returns_and_unwinds() {
        let mut pair = (4, 5);
        assert_eq!(update(&mut pair, 3, Owner(1)), 4);
        assert_eq!(pair, (3, 5));
        assert_eq!(update(&mut pair, 8, Owner(1)), 13);
        assert_eq!(pair, (3, 13));
        assert!(catch_unwind(AssertUnwindSafe(||update(&mut pair, u64::MAX, Owner(1)))).is_err());
        assert_eq!(pair, (3, 13));
        assert!(catch_unwind(AssertUnwindSafe(||update(&mut pair, 4, Owner(0)))).is_err());
        assert_eq!(pair, (3, 17));
    }
}
"#;

#[test]
#[ignore = "requires the pinned compiler driver and both AnTT kernels"]
fn changes_to_optimized_mir_paths_and_llvm_are_rejected_in_both_profiles() {
    let work = tempfile::tempdir().unwrap();
    let root = work.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        r#"
[package]
name="path_checks"
version="0.1.0"
edition="2021"
[profile.dev]
debug=0
[profile.release]
overflow-checks=true
"#,
    )
    .unwrap();
    fs::write(root.join("src/lib.rs"), SOURCE).unwrap();
    let cargo = |args: &[&str]| {
        assert!(Command::new("cargo")
            .arg("+nightly-2026-08-20")
            .args(args)
            .current_dir(root)
            .status()
            .unwrap()
            .success())
    };
    cargo(&["generate-lockfile", "--offline"]);
    for mode in ["dev", "release"] {
        cargo(&["test", "--offline", "--locked", "--lib", "--profile", mode]);
    }
    let tc = AnTTToolchain::discover().unwrap();
    let build = || {
        run_rust_m2_pipeline(
            None,
            root,
            Path::new("Cargo.toml"),
            "path_checks",
            &["rust-dev".into(), "rust-release".into()],
            &[],
            false,
            None,
            Some(&tc),
        )
        .unwrap()
    };
    let receipt = build();
    validate_rust_m2_receipt(&receipt).unwrap();
    let encoded = serde_json::to_vec(&receipt).unwrap();
    let decoded = serde_json::from_slice(&encoded).unwrap();
    validate_rust_m2_receipt(&decoded).unwrap();
    let repeated = build();
    assert_eq!(receipt.receipt_sha256, repeated.receipt_sha256);
    eprintln!("matched fresh builds {}", receipt.receipt_sha256);
    let certificate = receipt.antt_receipt.as_ref().unwrap();
    assert!(certificate.dual_kernel.saw_kernel_new && certificate.dual_kernel.saw_kernel_proved);
    assert!(certificate
        .oantt_digests
        .values()
        .all(|o| o.holes_count == 0 && o.axioms_count == 0));
    let checked = receipt
        .profiles
        .iter()
        .flat_map(|p| p.mir_to_llvm.values())
        .filter(|r| matches!(r, Row::WordPaths { .. }))
        .count();
    let object_count = receipt
        .profiles
        .iter()
        .flat_map(|p| &p.llvm_to_machine)
        .filter(|r| crate::exec_cmd::object::proved_code(r).is_some())
        .count();
    assert!(object_count > 0, "expected a complete, closed machine body");
    assert_eq!(
        certificate.dual_kernel.shown_theorems.len(),
        1 + 2 * checked + object_count
    );
    assert_eq!(
        certificate.dual_kernel.axioms_none_count,
        1 + 2 * checked + object_count
    );
    for (i, p) in receipt.profiles.iter().enumerate() {
        assert_eq!(p.mir_to_llvm.len(), p.total_mir_functions);
        assert_eq!(p.executable_unproved_341, p.total_mir_functions);
        assert!(p.source_to_optimized.is_empty());
        let scalars = p
            .mir_to_llvm
            .values()
            .filter_map(|row| match row {
                Row::WordPaths {
                    relation, input, ..
                } if input.referent.is_none() => Some(relation),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(
            scalars
                .iter()
                .any(|r| r.mir.contains("bit_xor") && r.boundaries.is_empty()),
            "{:?}",
            p.mir_to_llvm
        );
        if p.cargo_profile == "dev" {
            assert!(scalars.iter().any(|r| r.mir.contains("negatedMinimum")));
            assert!(scalars.iter().any(|r| r.mir.contains("bit_or")));
        }
        let Some((
            id,
            Row::WordPaths {
                input, relation, ..
            },
        )) = p
            .mir_to_llvm
            .iter()
            .find(|(_, r)| matches!(r, Row::WordPaths { input,.. } if input.referent.is_some()))
        else {
            panic!(
                "missing path correspondence for {}: {:?}",
                p.profile, p.mir_to_llvm
            )
        };
        assert_eq!(relation.mir, relation.llvm);
        assert_eq!(relation.boundaries.len(), 3);
        let pos = p
            .llvm_instances
            .iter()
            .position(|r| r.symbol == input.symbol)
            .unwrap();
        let instance = &p.llvm_instances[pos];
        assert_eq!(&instance.definition, id);
        assert_eq!(instance.unit, input.unit);
        // An identically named copy in another unit is a separate obligation.
        let mut ids = p
            .llvm_instances
            .iter()
            .map(|i| (i.unit.clone(), i.symbol.clone(), i.definition.clone()))
            .collect::<Vec<_>>();
        let other = format!("{}.other", instance.unit);
        ids.push((other.clone(), instance.symbol.clone(), id.clone()));
        ids.sort();
        let with_copy = instances(ids, &p.mir_to_llvm, &p.source_to_optimized).unwrap();
        assert!(with_copy
            .iter()
            .any(|i| i.unit == other && i.status == ProofStatus::Unproved));
        assert_eq!(instance.status, ProofStatus::Conditional);
        assert!(p
            .llvm_instances
            .iter()
            .any(|r| r.status == ProofStatus::Proved));
        assert!(p
            .llvm_instances
            .iter()
            .any(|r| r.status == ProofStatus::Unproved));
        let mut missing = receipt.profiles.clone();
        missing[i].llvm_instances.remove(pos);
        assert!(replay_rust_m2_antt_certificate(&tc, &missing)
            .unwrap_err()
            .contains(&instance.symbol));
        let mut promoted = receipt.profiles.clone();
        promoted[i].llvm_instances[pos].status = ProofStatus::Proved;
        assert!(replay_rust_m2_antt_certificate(&tc, &promoted)
            .unwrap_err()
            .contains("instance status"));
        assert!(relation
            .mir
            .contains("overflowedWord (droppedWord owner (resumedWord x y) (terminatedWord x y))"));
        assert!(relation.mir.contains("storedWord 0") && relation.mir.contains("storedWord 1"));
        eprintln!(
            "{} {} {} {} {} MIR blocks {} LLVM blocks {}",
            p.profile,
            id,
            p.compiler_sha256,
            input.symbol,
            relation.mir_blocks.len(),
            relation.llvm_blocks.len(),
            input.emitted.body_sha256
        );
        for (original, replacement, reason) in [
            ("icmp ult i64", "icmp slt i64", "comparison slt"),
            (", i64 8\n", ", i64 16\n", "field offset"),
            (
                "unwind label %cleanup",
                "unwind label %unreachable",
                "continuation",
            ),
            ("add i64", "add nuw i64", "poison-sensitive"),
            ("align 8", "align 4", "pointer ABI"),
            ("unnamed_addr", "unnamed_addr nounwind", "inline attributes"),
        ] {
            let mut changed = receipt.profiles.clone();
            let Row::WordPaths { input, .. } = changed[i].mir_to_llvm.get_mut(id).unwrap() else {
                unreachable!()
            };
            let e = &mut input.emitted;
            let body = e.body.replacen(original, replacement, 1);
            assert_ne!(body, e.body, "missing {original}");
            e.body = body;
            e.body_sha256 = sha256_bytes(e.body.as_bytes());
            let error = replay_rust_m2_antt_certificate(&tc, &changed).unwrap_err();
            eprintln!("{} {original} rejection: {error}", p.profile);
            assert!(error.contains(id) && error.contains(reason), "{error}");
        }
        // A different *supported* comparison remains a well-typed program.
        // Recompute all observations and submit it to the kernels.
        let mut changed = receipt.profiles.clone();
        let Row::WordPaths {
            input, relation, ..
        } = changed[i].mir_to_llvm.get_mut(id).unwrap()
        else {
            unreachable!()
        };
        let e = &mut input.emitted;
        e.body = e.body.replacen("icmp ult i64", "icmp ugt i64", 1);
        e.body_sha256 = sha256_bytes(e.body.as_bytes());
        *relation = input.relation().unwrap();
        assert_ne!(relation.mir, relation.llvm);
        let err = replay_rust_m2_antt_certificate(&tc, &changed).unwrap_err();
        assert!(err.contains("dual-kernel AnTT certificate failed"), "{err}");
        eprintln!("{} {id} changed comparison failed path equality", p.profile);
        let mut missing = receipt.clone();
        missing.profiles[i].mir_to_llvm.remove(id);
        missing.receipt_sha256.clear();
        missing.receipt_sha256 = canonical_json_sha256(&missing).unwrap();
        assert!(validate_rust_m2_receipt(&missing).is_err());
    }
}
