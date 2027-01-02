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

fn prepare(root: &Path, machine: &str) -> std::path::PathBuf {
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
    fs::write(&source, machine).unwrap();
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
    source
}

fn verify_report(root: &Path, profile: &str, filename: &str, group: bool) -> VerificationReceipt {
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
}

fn replay_report(root: &Path) -> Result<Value, String> {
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
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn check_poll_restoration_without_authorizing_repoll() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let source = prepare(root, MACHINE);
    let verify =
        |profile: &str, filename: &str, group: bool| verify_report(root, profile, filename, group);
    let replay = || replay_report(root);
    verify("instrumented", "dev.json", false);
    verify("shipping", "release.json", false);
    let mut original = verify("instrumented", "dep.json", true);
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

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn compose_the_verified_field_poll_with_a_forwarding_wrapper() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let machine = MACHINE
        .replace("type Output = u32;", "type Output = Result<u32, (u8, u8)>;")
        .replace("Poll<u32>", "Poll<Self::Output>")
        .replace("Poll::Ready(n)", "Poll::Ready(Ok(n))");
    let wrappers = r#"
pub struct Direct(pub Queue);
impl Future for Direct {
    type Output = <Queue as Future>::Output;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        Pin::new(&mut self.0).poll(cx)
    }
}
pub struct Adapt(pub u8, pub Queue);
impl Future for Adapt {
    type Output = Result<u32,u8>;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        Pin::new(&mut self.1).poll(cx).map_err(|(e, _)| e)
    }
}
"#;
    let program = machine + wrappers;
    let source = prepare(root, &program);
    verify_report(root, "instrumented", "dev.json", false);
    verify_report(root, "shipping", "release.json", false);
    let mut original = verify_report(root, "", "dep.json", true);
    let forwarded = |v: &&contracts_verify::TargetVerdict| {
        v.theorem_names
            .iter()
            .any(|n| n.starts_with("obligations.poll_forward_"))
    };
    let checked: Vec<_> = original.verdicts.iter().filter(forwarded).collect();
    assert_eq!(
        checked.len(),
        2,
        "{:?}",
        original
            .verdicts
            .iter()
            .map(|v| &v.diagnostic)
            .collect::<Vec<_>>()
    );
    for v in &checked {
        assert_eq!(v.proof_status, ProofStatus::Conditional);
        assert_eq!(v.progress.outcome, ProofStatus::Unproved);
        assert!(v
            .active_boundaries
            .iter()
            .any(|b| b.boundary_id == "mir-exits-unwind-cleanup-only"));
        assert!(v.conjunct_receipts.iter().any(|r| r
            .dual_kernel
            .shown_theorems
            .iter()
            .any(|n| n.starts_with("obligations.poll_forward_"))
            && r.dual_kernel.terminal_passed
            && !r.allow_axioms_used
            && !r.allow_holes_used
            && r.dual_kernel.axioms_none_count == 1));
    }
    let mapped = checked
        .iter()
        .find(|v| v.diagnostic.as_deref().unwrap().contains("Poll::map_err"))
        .unwrap();
    let id = mapped.target_id.clone();
    assert!(mapped.diagnostic.as_deref().unwrap().contains("field 1"));
    replay_report(root).unwrap();
    let entry = original
        .verdicts
        .iter_mut()
        .find(|v| v.target_id == id)
        .unwrap();
    entry
        .theorem_names
        .retain(|n| !n.starts_with("obligations.poll_forward_"));
    entry.conjunct_receipts.retain(|r| {
        !r.dual_kernel
            .shown_theorems
            .iter()
            .any(|n| n.starts_with("obligations.poll_forward_"))
    });
    original.receipt_sha256 = original.compute_sha256().unwrap();
    original.verify_integrity().unwrap();
    fs::write(
        root.join("dep.json"),
        serde_json::to_vec(&original).unwrap(),
    )
    .unwrap();
    assert!(replay_report(root)
        .unwrap_err()
        .contains("rust_dependencies.slot"));
    let call = "Pin::new(&mut self.1).poll(cx).map_err(|(e, _)| e)";
    for (from, to, remaining) in [
        (call, "let _ = Pin::new(&mut self.1).poll(cx); Poll::Pending", 1),
        (call, "let _ = Pin::new(&mut self.1).poll(cx); Pin::new(&mut self.1).poll(cx).map_err(|(e, _)| e)", 1),
        (call, "let r = Pin::new(&mut self.1).poll(cx); self.1 = Queue::Done; r.map_err(|(e, _)| e)", 1),
        ("|(e, _)| e", "|(e, _)| { self.1 = Queue::Done; e }", 1),
        ("*slot = Self::Item(17);", "", 0),
    ] {
        assert!(program.contains(from));
        fs::write(&source, program.replace(from,to)).unwrap();
        let changed = verify_report(root, "", "edited.json",true);
        assert!(changed.verdicts.iter().any(|v|v.target_id==id));
        assert_eq!(changed.verdicts.iter().filter(forwarded).count(), remaining, "{to}");
        assert!(!changed.verdicts.iter().filter(forwarded).any(|v|v.target_id==id));
    }
}

const FACTORIES: &str = r#"
pub struct Envelope(pub u8, pub Queue);

impl Future for Envelope {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        Pin::new(&mut self.1).poll(cx)
    }
}

pub fn make(flag: bool) -> Envelope {
    if flag { Envelope(1, Queue::Item(7)) } else { Envelope(2, Queue::Empty) }
}
pub fn start(flag: bool) -> Envelope { make(flag) }
pub fn unknown(input: Queue) -> Envelope { Envelope(3, input) }

// Compiling this return type does not require solving a Future obligation.
// Speculative codegen resolution overflows the recursive trait bound.
pub trait Recursive {}
impl<T: Recursive> Recursive for T {}
pub struct Unrelated<T>(Option<T>);
impl<T: Recursive> Future for Unrelated<T> {
    type Output = ();
    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { Poll::Ready(()) }
}
pub fn unrelated() -> Unrelated<u32> { Unrelated(None) }
"#;

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn verify_initial_poll_state_on_every_return() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let program = MACHINE.to_owned() + FACTORIES;
    let source = prepare(root, &program);
    verify_report(root, "instrumented", "dev.json", false);
    verify_report(root, "shipping", "release.json", false);
    let mut original = verify_report(root, "", "dep.json", true);
    let entry = |s: &String| s.starts_with("obligations.poll_entry_");
    let names = |report: &VerificationReceipt| {
        let mut names = Vec::new();
        for v in &report.verdicts {
            if !v.theorem_names.iter().any(entry) {
                continue;
            }
            assert!(v.conjunct_receipts.iter().any(|r| {
                r.dual_kernel.shown_theorems.iter().any(entry)
                    && r.dual_kernel.terminal_passed
                    && !r.allow_axioms_used
                    && !r.allow_holes_used
                    && r.dual_kernel.axioms_none_count == 1
            }));
            names.push(v.qualified_name.clone());
        }
        names.sort();
        names
    };
    assert_eq!(names(&original), ["queue::make", "queue::start"]);
    replay_report(root).unwrap();
    let helper = original
        .verdicts
        .iter_mut()
        .find(|v| v.qualified_name == "queue::make")
        .unwrap();
    helper.theorem_names.retain(|s| !entry(s));
    helper
        .conjunct_receipts
        .retain(|r| !r.dual_kernel.shown_theorems.iter().any(entry));
    original.receipt_sha256 = original.compute_sha256().unwrap();
    original.verify_integrity().unwrap();
    fs::write(
        root.join("dep.json"),
        serde_json::to_vec(&original).unwrap(),
    )
    .unwrap();
    assert!(replay_report(root)
        .unwrap_err()
        .contains("rust_dependencies.slot"));

    for (from, to, expected) in [
        ("Queue::Empty)", "Queue::Done)", vec![]),
        ("Queue::Item(7)", "Queue::Done", vec![]),
        ("*slot = Self::Item(17);", "", vec![]),
        (
            "{ make(flag) }",
            "{ let mut f = make(flag); f.1 = Queue::Done; f }",
            vec!["queue::make"],
        ),
        (
            "{ make(flag) }",
            "{ unknown(Queue::Done) }",
            vec!["queue::make"],
        ),
    ] {
        assert!(program.contains(from));
        fs::write(&source, program.replace(from, to)).unwrap();
        let changed = verify_report(root, "", "edited.json", true);
        assert_eq!(names(&changed), expected, "{to}");
    }
    fs::write(&source, program).unwrap();
    let restored = verify_report(root, "", "restored.json", true);
    assert_eq!(
        names(&restored),
        names(&verify_report(root, "", "warm.json", true))
    );
    assert_eq!(names(&restored), ["queue::make", "queue::start"]);
}

fn run_group(root: &Path) -> VerificationReceipt {
    let result = invoke(
        root,
        &[
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--target-dir",
            "target",
            "--cache-dir",
            "proofs",
            "--dependency-group",
            "slot",
            "--json",
        ],
    );
    assert!(
        matches!(result.status.code(), Some(0 | 1)),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let report: VerificationReceipt = serde_json::from_slice(&result.stdout).unwrap();
    report.verify_integrity().unwrap();
    report
}

fn check_replay(root: &Path, report: &VerificationReceipt, status: i32) {
    fs::write(root.join("dep.json"), serde_json::to_vec(report).unwrap()).unwrap();
    let out = invoke(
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
    );
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(status), "{err}");
    if status == 2 {
        assert!(err.contains("rust_dependencies.slot"), "{err}");
    }
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn check_direct_await_against_a_verified_constructor() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let program = MACHINE.to_owned()
        + FACTORIES
        + r#"
impl Drop for Envelope { fn drop(&mut self) {} }
"#;
    let source = prepare(root, &program);
    let lib = root.join("src/lib.rs");
    let code = fs::read_to_string(&lib).unwrap()
        + r#"
#[contract(ensures(true))]
pub async fn consume(flag: bool) -> u32 { queue::start(flag).await }
"#;
    fs::write(&lib, &code).unwrap();
    let run = || run_group(root);
    let credit = |r: &VerificationReceipt| {
        r.verdicts
            .iter()
            .flat_map(|v| {
                v.conjunct_receipts.iter().filter_map(|p| {
                    let proof = p
                        .dual_kernel
                        .shown_theorems
                        .iter()
                        .find(|s| s.starts_with("obligations.await_poll_"))?;
                    assert_eq!(v.qualified_name, "queue::start");
                    assert!(v.theorem_names.contains(proof));
                    assert!(
                        p.dual_kernel.terminal_passed
                            && !p.allow_axioms_used
                            && !p.allow_holes_used
                    );
                    assert_eq!(p.dual_kernel.axioms_none_count, 1);
                    Some(proof.clone())
                })
            })
            .collect::<Vec<_>>()
    };
    let mut report = run();
    let proofs = credit(&report);
    assert_eq!(
        proofs.len(),
        1,
        "{:?}",
        report
            .verdicts
            .iter()
            .map(|v| (&v.qualified_name, &v.diagnostic))
            .collect::<Vec<_>>()
    );
    assert_eq!(proofs, credit(&run()));
    let caller = report
        .verdicts
        .iter()
        .find(|v| v.qualified_name == "envelope::consume")
        .unwrap();
    assert_eq!(
        caller.proof_status,
        ProofStatus::Violated,
        "{:?}",
        caller.diagnostic
    );
    assert_eq!(caller.progress.outcome, ProofStatus::Unproved);
    assert!(caller
        .diagnostic
        .as_deref()
        .unwrap()
        .contains("unwind violation"));
    // A real failed report must replay as a violation. Removing only the
    // supplementary proof must cause an integrity error instead.
    verify_report(root, "instrumented", "dev.json", false);
    verify_report(root, "shipping", "release.json", false);
    check_replay(root, &report, 1);
    let constructor = report
        .verdicts
        .iter_mut()
        .find(|v| v.qualified_name == "queue::start")
        .unwrap();
    constructor
        .theorem_names
        .retain(|name| !proofs.contains(name));
    constructor
        .conjunct_receipts
        .retain(|r| r.dual_kernel.shown_theorems != proofs);
    report.receipt_sha256 = report.compute_sha256().unwrap();
    report.verify_integrity().unwrap();
    check_replay(root, &report, 2);

    let two = code.replace(
        "queue::start(flag).await",
        "let _ = queue::start(flag).await; queue::start(!flag).await",
    );
    fs::write(&lib, two).unwrap();
    let multiple = credit(&run());
    assert_eq!(multiple.len(), 2);
    assert_ne!(multiple[0], multiple[1]);
    for change in [
        "let _ = queue::start(flag).await; let mut x = queue::start(flag); x.1 = Queue::Done; x.await",
        "let mut x = queue::start(flag); x.1 = Queue::Done; x.await",
        "let x = queue::start(flag); std::hint::black_box(x).await",
        "queue::unknown(Queue::Done).await",
    ] {
        fs::write(&lib, code.replace("queue::start(flag).await", change)).unwrap();
        assert!(credit(&run()).is_empty(), "{change}");
    }
    fs::write(&lib, &code).unwrap();
    for (from, to) in [
        ("Queue::Empty)", "Queue::Done)"),
        ("*slot = Self::Item(17);", ""),
        ("impl Drop for Envelope { fn drop(&mut self) {} }", ""),
    ] {
        assert!(program.contains(from));
        fs::write(&source, program.replace(from, to)).unwrap();
        assert!(credit(&run()).is_empty(), "{from}");
    }
    // A mapped poll uses the tag-preservation premise on the resume step.
    let mapped = program
        .replacen(
            "type Output = u32;",
            "type Output = Result<u32, (u8,u8)>;",
            1,
        )
        .replace("Poll<u32>", "Poll<Self::Output>")
        .replace("Poll::Ready(n)", "Poll::Ready(Ok(n))")
        .replace("type Output = u32;", "type Output = Result<u32, u8>;")
        .replace(
            "Pin::new(&mut self.1).poll(cx)",
            "Pin::new(&mut self.1).poll(cx).map_err(|(e, _)| e)",
        );
    fs::write(&source, mapped).unwrap();
    fs::write(&lib, code.replace("-> u32", "-> Result<u32, u8>")).unwrap();
    let adapted = run();
    assert_eq!(credit(&adapted).len(), 1);
    assert!(adapted
        .verdicts
        .iter()
        .any(|v| v.qualified_name == "queue::start"
            && v.diagnostic.as_deref().unwrap().contains("Poll::map_err")));
    fs::write(&lib, code).unwrap();
    fs::write(&source, program).unwrap();
    assert_eq!(proofs, credit(&run()));
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn resolve_emitted_poll_calls_and_drops_per_substitution() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let provider = r#"
use std::{future::Future,pin::Pin,task::{Context,Poll}};
pub trait Inspect { fn ready(&mut self) -> bool { false } }
pub enum Queue<T> { Start(T), Done, Waiting(T) }
impl<T: Inspect + Unpin> Future for Queue<T> {
    type Output = bool;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<bool> {
        let slot = self.get_mut();
        match std::mem::replace(slot, Self::Done) {
            Self::Start(mut item) => {
                if item.ready() { return Poll::Ready(true); }
                *slot = Self::Waiting(item);
                cx.waker().wake_by_ref();
                Poll::Pending
            }
            Self::Waiting(mut item) => Poll::Ready(item.ready()),
            Self::Done => panic!("already done"),
        }
    }
}

pub struct Handle<T>(Queue<T>);
impl<T: Inspect + Unpin> Future for Handle<T> {
    type Output = bool;
    fn poll(mut self: Pin<&mut Self>, cx:&mut Context<'_>) -> Poll<bool> {
        Pin::new(&mut self.0).poll(cx)
    }
}
pub fn start<T: Inspect + Unpin>(x:T) -> Handle<T> { Handle(Queue::Start(x)) }
"#;
    let source = prepare(root, provider);
    let lib = root.join("src/lib.rs");
    let base = fs::read_to_string(&lib).unwrap();
    let code = base.clone()
        + r#"
use std::{future::Future,task::{Context,Poll}};
pub struct First(pub u8);
pub struct Second(pub u8, pub Box<dyn queue::Inspect + Unpin>);
impl queue::Inspect for First {}
impl queue::Inspect for Second { #[contract(ensures(true))] fn ready(&mut self) -> bool { self.0 == 1 } }
impl Drop for First { #[contract(modifies(self), ensures(true))] fn drop(&mut self) { self.0=0; } }
impl Drop for Second { #[contract(modifies(self), ensures(true))] fn drop(&mut self) { self.0=0; } }

#[contract(ensures(true))]
pub async fn receive<T: queue::Inspect + Unpin>(x:T)->bool { queue::start(x).await }

#[contract(ensures(true))]
pub fn one(x: First,cx: &mut Context<'_>) -> Poll<bool> {
    std::pin::pin!(receive(x)).poll(cx)
}
#[contract(ensures(true))]
pub fn two(x: Second,cx: &mut Context<'_>) -> Poll<bool> {
    std::pin::pin!(receive(x)).poll(cx)
}
"#;
    fs::write(&lib, &code).unwrap();
    let run = || run_group(root);
    let report = run();
    let rows = &report.rust_builds[0].poll_dispatch;
    assert_eq!(
        rows.len(),
        2,
        "{:?}",
        report
            .verdicts
            .iter()
            .map(|v| (&v.qualified_name, &v.diagnostic))
            .collect::<Vec<_>>()
    );
    let assert_proved = |proof: &String| {
        assert!(report
            .verdicts
            .iter()
            .any(|v| v.theorem_names.contains(proof)
                && v.conjunct_receipts.iter().any(|p| p
                    .dual_kernel
                    .shown_theorems
                    .contains(proof)
                    && p.dual_kernel.terminal_passed
                    && p.dual_kernel.axioms_none_count == 1
                    && !p.allow_axioms_used
                    && !p.allow_holes_used)));
    };
    let mut selected = std::collections::BTreeSet::new();
    for r in rows {
        assert!(
            r.diagnostic.is_none(),
            "{:?} {:?}",
            r.diagnostic,
            r.sites
                .iter()
                .map(|s| (s.source_block, &s.diagnostic))
                .collect::<Vec<_>>()
        );
        assert!(r
            .sites
            .iter()
            .any(|s| s.cleanup && s.origin["kind"] == "drop"));
        assert!(r
            .sites
            .iter()
            .any(|s| !s.cleanup && s.origin["kind"] == "drop"));
        let target = &r
            .sites
            .iter()
            .find(|s| s.origin["kind"] == "call")
            .unwrap()
            .candidates[0]
            .edge;
        selected.insert(target["callee"].as_str().unwrap());
        if target["callee"] == target["trait_item"] {
            assert!(r.box_cleanup.is_empty());
        } else {
            // The concrete owner contains a trait object. The box method
            // must be invoked after return or unwind. The vtable target
            // itself remains unknown.
            assert!(r.unknown_drop);
            let [cleanup] = r.box_cleanup.as_slice() else {
                panic!("missing or duplicate box cleanup: {:?}", r.box_cleanup);
            };
            let proof = cleanup
                .theorem
                .as_ref()
                .unwrap_or_else(|| panic!("{cleanup:?}"));
            assert!(proof.starts_with("obligations.box_cleanup_"));
            let mut edges = r
                .interactions
                .iter()
                .filter(|e| e["caller"] == cleanup.shim);
            assert_eq!(
                edges
                    .clone()
                    .filter(|e| e["kind"] == "unknown-drop")
                    .count(),
                1
            );
            assert!(edges.clone().any(|e| e["kind"] == "destructor"
                && e["cleanup"] == false
                && e["unwind"] == "resume"));
            assert!(edges.any(|e| e["kind"] == "destructor"
                && e["cleanup"] == true
                && e["unwind"] == "abort"));
            assert_proved(proof);
        }
        assert_proved(r.theorem.as_ref().unwrap());
    }
    assert_eq!(selected.len(), 2);
    assert_ne!(
        rows[0].inner.as_ref().unwrap().substitution,
        rows[1].inner.as_ref().unwrap().substitution
    );
    assert_eq!(report, run());

    // Replay from live Cargo builds. A re-sealed edit must be an integrity
    // error, distinct from the genuine caller's unwind violation.
    verify_report(root, "instrumented", "dev.json", false);
    verify_report(root, "shipping", "release.json", false);
    let replay = |mut candidate: VerificationReceipt, status| {
        candidate.receipt_sha256 = candidate.compute_sha256().unwrap();
        candidate.verify_integrity().unwrap();
        check_replay(root, &candidate, status);
    };
    replay(report.clone(), 1);
    let mut missing = report.clone();
    missing.rust_builds[0].poll_dispatch[0]
        .sites
        .retain(|s| !s.cleanup);
    replay(missing, 2);
    let mut substituted = report.clone();
    substituted.rust_builds[0].poll_dispatch[0].inner = rows[1].inner.clone();
    replay(substituted, 2);
    // Insert a second destructor between cleanup and resume, keeping
    // the successor list and block count consistent with the new edge.
    let mut duplicate = report.clone();
    let trace = duplicate.rust_builds[0]
        .poll_dispatch
        .iter_mut()
        .flat_map(|r| &mut r.box_cleanup)
        .next()
        .unwrap()
        .trace
        .as_mut()
        .unwrap();
    let blocks = trace["blocks"].as_array_mut().unwrap();
    let next = blocks.len();
    let cleanup = blocks
        .iter_mut()
        .find(|b| b["kind"] == "call" && b["cleanup"] == true)
        .unwrap();
    let mut call = cleanup.clone();
    call["block"] = Value::from(next);
    cleanup["normal"] = Value::from(next);
    cleanup["successors"][0] = Value::from(next);
    blocks.push(call);
    trace["block_count"] = Value::from(next + 1);
    replay(duplicate, 2);
    // An instantiation whose fields require no destruction cannot inherit
    // a drop shim from the other instantiation of the same function.
    fs::write(
        &lib,
        code.replace(
            "impl Drop for First { #[contract(modifies(self), ensures(true))] fn drop(&mut self) { self.0=0; } }",
            "",
        ),
    )
    .unwrap();
    let changed = run();
    let changed = &changed.rust_builds[0].poll_dispatch;
    assert_eq!(changed.len(), 2);
    let mut defaults = 0;
    for row in changed {
        assert!(row.theorem.is_some(), "{:?}", row.diagnostic);
        let method = &row
            .sites
            .iter()
            .find(|s| s.origin["kind"] == "call")
            .unwrap()
            .candidates[0]
            .edge;
        let default = method["callee"] == method["trait_item"];
        let expected = if default {
            defaults += 1;
            assert_eq!(method["provider"], row.inner.as_ref().unwrap().provider);
            "noop-drop"
        } else {
            assert_eq!(method["provider"], row.coroutine.as_ref().unwrap().provider);
            "glue"
        };
        let mut drops = row
            .sites
            .iter()
            .filter(|s| s.origin["kind"] == "drop")
            .flat_map(|s| &s.candidates);
        assert!(drops.clone().next().is_some());
        assert!(drops.all(|choice| choice.edge["kind"] == expected));
    }
    assert_eq!(defaults, 1);
    fs::write(&lib, &code).unwrap();
    fs::write(
        &source,
        provider.replace("*slot = Self::Waiting(item);", ""),
    )
    .unwrap();
    assert!(run().rust_builds[0].poll_dispatch.is_empty());

    // Only the example emits the consumer. The library is built first and
    // already caused Cargo to compile the verified dependency.
    fs::write(&source, provider).unwrap();
    fs::write(&lib, base).unwrap();
    let manifest = root.join("contracts.toml");
    fs::write(
        &manifest,
        fs::read_to_string(&manifest).unwrap().replace(
            "target_kinds=[\"lib\"]",
            "target_kinds=[\"lib\",\"example\"]",
        ),
    )
    .unwrap();
    fs::create_dir(root.join("examples")).unwrap();
    fs::write(
        root.join("examples/emit.rs"),
        code + r#"
fn main() {
    let mut cx=Context::from_waker(std::task::Waker::noop());
    let _ = one(First(0), &mut cx);
    let _ = two(Second(0, Box::new(First(1))), &mut cx);
}
"#,
    )
    .unwrap();
    let multi = run();
    assert_eq!(multi.rust_builds.len(), 2);
    let library = &multi.rust_builds[0];
    assert_eq!(library.dependencies.len(), 1);
    assert!(library.poll_dispatch.is_empty());
    let example = &multi.rust_builds[1];
    assert_eq!(example.target, ["--example", "emit"]);
    assert_eq!(example.poll_dispatch.len(), 2);
    assert!(
        example.poll_dispatch.iter().all(|r| r.theorem.is_some()),
        "{:?}",
        example
            .poll_dispatch
            .iter()
            .map(|r| &r.diagnostic)
            .collect::<Vec<_>>()
    );
}
