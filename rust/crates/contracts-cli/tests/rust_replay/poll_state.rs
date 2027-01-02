use super::*;
use contracts_schema::ProofStatus;

const MACHINE: &str = r#"
use std::{future::Future, pin::Pin, task::{Context, Poll}};

pub enum Queue { Empty, Done, Item(u32) }

impl Future for Queue {
    type Output = u32;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
        let slot = self.get_mut();
        match std::mem::replace(slot, Self::Done) {
            Self::Empty => {
                *slot = Self::Item(17);
                cx.waker().wake_by_ref();
                Poll::Pending
            }
            Self::Item(n) => Poll::Ready(n),
            Self::Done => panic!("completed"),
        }
    }
}
"#;

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn check_poll_restoration_without_authorizing_repoll() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    create_workspace(root);
    let dep = root.join("queue");
    fs::create_dir_all(dep.join("src")).unwrap();
    fs::write(
        dep.join("Cargo.toml"),
        "[package]\nname='queue'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    let manifest = root.join("Cargo.toml");
    fs::write(
        &manifest,
        fs::read_to_string(&manifest).unwrap() + "\nqueue={path='queue'}\n",
    )
    .unwrap();
    let source = dep.join("src/lib.rs");
    fs::write(&source, MACHINE).unwrap();
    let lib = root.join("src/lib.rs");
    fs::write(
        &lib,
        fs::read_to_string(&lib).unwrap() + "\npub use queue::Queue;\n",
    )
    .unwrap();
    let config = root.join("contracts.toml");
    fs::write(&config,fs::read_to_string(&config).unwrap()+
        "\n[rust_dependencies.slot]\nprofile='instrumented'\npackage='envelope'\ndependencies=['queue']\n").unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let verify = |profile: &str, filename: &str, group: bool| {
        let mut args = vec![
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--target-dir",
            "target",
            "--cache-dir",
            "proofs",
            "--output",
            filename,
            "--json",
        ];
        if group {
            args.extend(["--dependency-group", "slot"]);
        } else {
            args.extend(["--profile", profile, "--all-targets"]);
        }
        let report: VerificationReceipt =
            serde_json::from_value(contracts(root, &args).unwrap()).unwrap();
        report.verify_integrity().unwrap();
        report
    };
    verify("instrumented", "dev.json", false);
    verify("shipping", "release.json", false);
    let mut original = verify("instrumented", "dep.json", true);
    let replay = || {
        contracts(
            root,
            &[
                "scorecard",
                "--rust-target-dir",
                "target",
                "--verify",
                "dev.json",
                "--verify",
                "release.json",
                "--dep-verify",
                "dep.json",
            ],
        )
    };
    let derived = |v: &contracts_verify::TargetVerdict| {
        v.theorem_names
            .iter()
            .any(|s| s.starts_with("obligations.poll_state_"))
    };
    let v = original
        .verdicts
        .iter_mut()
        .find(|v| derived(v))
        .unwrap_or_else(|| panic!("missing poll state proof"));
    assert_eq!(v.proof_status, ProofStatus::Conditional);
    assert_eq!(v.progress.outcome, ProofStatus::Unproved);
    assert!(v
        .active_boundaries
        .iter()
        .any(|b| b.boundary_id == "mir-exits-unwind-cleanup-only"));
    let proof = v
        .conjunct_receipts
        .iter()
        .find(|r| {
            r.dual_kernel
                .shown_theorems
                .iter()
                .any(|s| s.starts_with("obligations.poll_state_"))
        })
        .unwrap();
    assert!(
        proof.dual_kernel.terminal_passed && !proof.allow_axioms_used && !proof.allow_holes_used
    );
    assert_eq!(proof.dual_kernel.axioms_none_count, 1);
    replay().unwrap();
    let id = v.target_id.clone();
    v.theorem_names
        .retain(|s| !s.starts_with("obligations.poll_state_"));
    v.conjunct_receipts.retain(|r| {
        !r.dual_kernel
            .shown_theorems
            .iter()
            .any(|s| s.starts_with("obligations.poll_state_"))
    });
    original.receipt_sha256 = original.compute_sha256().unwrap();
    original.verify_integrity().unwrap();
    fs::write(
        root.join("dep.json"),
        serde_json::to_vec(&original).unwrap(),
    )
    .unwrap();
    let err = replay().unwrap_err();
    assert!(err.contains("rust_dependencies.slot"), "{err}");
    for (from, to) in [
        ("*slot = Self::Item(17);", ""),
        (
            "match std::mem::replace(slot, Self::Done) {\n            Self::Empty => {\n                *slot = Self::Item(17);",
            "let mut old = std::mem::replace(slot, Self::Done); match old {
             Self::Empty => {
                 if std::hint::black_box(true) { old = Self::Item(17); }
                 *slot = old;",
        ),
        (
            "Self::Item(n) => Poll::Ready(n)",
            "Self::Item(_) => panic!(\"unexpected\")",
        ),
        ("Poll::Ready(n)", "{ *slot=Self::Empty; Poll::Ready(n) }"),
        (
            "cx.waker()",
            "*std::hint::black_box(&mut *slot)=Self::Done; cx.waker()",
        ),
    ] {
        assert!(MACHINE.contains(from));
        fs::write(&source, MACHINE.replace(from, to)).unwrap();
        let changed = verify("instrumented", "edited.json", true);
        assert!(changed.verdicts.iter().any(|v| v.target_id == id));
        assert!(!changed.verdicts.iter().any(derived), "{to}");
    }
    fs::write(&source, MACHINE).unwrap();
    let restored = verify("instrumented", "restored.json", true);
    assert!(restored.verdicts.iter().any(derived));
}
