//! Exercise a real compiler invocation for every edit and replay. No stored
//! report is a proof input, even when the caller recalculates its outer seal.
use contracts_schema::ProofStatus;
use contracts_verify::{rust_mir::memory::Report, VerificationReceipt};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
pub struct Guard<'a>(&'a mut bool);
impl Drop for Guard<'_> {
    fn drop(&mut self) { *self.0 = true; }
}
#[inline(never)]
fn store(x:&mut u32) { *x = 7; }
pub fn delegated(slot:&mut u32) -> u32 { let child=&mut *slot; store(child); *slot }
pub fn guard(marker:&mut bool, f: fn()) { let _owner=Guard(marker); f(); }
pub fn transfer(marker:&mut bool, f: fn()) { let owner=Guard(marker); let _other=owner; f(); }
pub fn raw(slot:&mut u32) -> u32 { let p=&raw mut *slot; unsafe { *p = 42; *p } }
pub struct Anchored(pub u32, pub std::marker::PhantomPinned);
pub fn pinned(value:Anchored, f:fn()) { let owner=Box::pin(value); let _moved=owner; f(); }
pub fn boxed(value:u32, f:fn()) { let _owner=Box::new(value); f(); }
use std::sync::atomic::{AtomicU32,AtomicBool,Ordering};
pub struct Shared { data: AtomicU32, flag: AtomicBool }
pub fn send(cell:&Shared, value:u32) { cell.data.store(value,Ordering::Relaxed); cell.flag.store(true,Ordering::Release); }
pub fn load(cell:&Shared) -> u32 { if cell.flag.load(Ordering::Acquire) { cell.data.load(Ordering::Relaxed) } else { 0 } }

"#;

fn setup(root: &Path) {
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), SOURCE).unwrap();
    fs::write(
        root.join("boundaries.toml"),
        include_str!("../../contracts-boundaries/tests/fixtures/native-boundaries.toml")
            .replace("src/tls.cc", "src/lib.rs")
            .replace("whole-file", "symbol-scoped"),
    )
    .unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname='specimen'\nversion='0.1.0'\nedition='2021'\n",
    )
    .unwrap();
    fs::write(
        root.join("contracts.toml"),
        r#"
schema_version=1
[project]
name="specimen"
language="rust"
source_roots=["src"]
exclude_prefixes=["target"]
[toolchain]
image="example/verification"
lock_file="toolchain.lock.json"
antt_kernel="both"
allow_axioms=false
allow_holes=false
[boundaries]
registry="boundaries.toml"
[profiles.checked]
cargo_profile="dev"
[features]
packages=["specimen"]
target_kinds=["lib"]
"#,
    )
    .unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
}

fn command(root: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_contracts"));
    command.current_dir(root).args([
        "--root",
        root.to_str().unwrap(),
        "--container",
        "never",
        "--format",
        "json",
    ]);
    command
}

fn verify(root: &Path, cache: &str) -> std::process::Output {
    command(root)
        .args([
            "verify",
            "--all-targets",
            "--manifest-path",
            "Cargo.toml",
            "--profile",
            "checked",
            "--require-memory",
            "--check-error-sources",
            "--target-dir",
            "target",
            "--json",
            "--cache-dir",
            cache,
        ])
        .output()
        .unwrap()
}

fn evidence(r: &VerificationReceipt) -> &Report {
    r.rust_builds[0].memory.as_ref().unwrap()
}

fn paired(root: &Path, label: &str, src: &str) -> VerificationReceipt {
    fs::write(root.join("src/lib.rs"), src).unwrap();
    let run = |cache: &str| {
        let out = verify(root, cache);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{label} {stderr}");
        let receipt: VerificationReceipt = serde_json::from_slice(&out.stdout).unwrap();
        receipt.verify_integrity().unwrap();
        let build = &receipt.rust_builds[0];
        let report = evidence(&receipt);
        assert_eq!(report.obligations.len(), build.target_ids.len());
        assert!(build
            .target_ids
            .iter()
            .all(|k| report.obligations.contains_key(k)));
        let proof = report.proof.as_ref().unwrap();
        proof.verify_integrity().unwrap();
        assert!(
            proof.dual_kernel.terminal_passed
                && !proof.allow_axioms_used
                && !proof.allow_holes_used
        );
        let proved = report
            .obligations
            .values()
            .filter_map(|o| o.theorem.clone())
            .collect::<Vec<_>>();
        assert_eq!(proof.dual_kernel.shown_theorems, proved);
        assert_eq!(proof.dual_kernel.axioms_none_count, proved.len());
        eprintln!(
            "{label} {cache} {} {} {stderr}",
            build.compiler_sha256, receipt.receipt_sha256
        );
        if let Some(dir) = std::env::var_os("CONTRACTS_MEMORY_EVIDENCE") {
            fs::write(
                Path::new(&dir).join(format!("{label}-{cache}.json")),
                &out.stdout,
            )
            .unwrap();
        }
        receipt
    };
    let warm = run("incremental");
    let clean = run(&format!("clean-{label}"));
    assert_eq!(clean.receipt_sha256, warm.receipt_sha256);
    warm
}

fn replay(root: &Path, mut receipt: VerificationReceipt, expected: Option<&str>) {
    receipt.receipt_sha256 = receipt.compute_sha256().unwrap();
    fs::write(
        root.join("submitted.json"),
        serde_json::to_vec(&receipt).unwrap(),
    )
    .unwrap();
    let out = command(root)
        .args([
            "scorecard",
            "--verify",
            "submitted.json",
            "--require-rust-memory",
            "--rust-target-dir",
            "target",
        ])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    eprintln!("replay {} {stderr}", out.status);
    if let Some(reason) = expected {
        assert!(!out.status.success() && stderr.contains(reason), "{stderr}");
    } else {
        assert!(out.status.success(), "{stderr}");
        let score: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let builds = score["rust_profiles"]["checked"]["builds"]
            .as_object()
            .unwrap();
        let summary = &builds.values().next().unwrap()["memory"];
        assert_eq!(summary["unresolved"], 0);
        // Independent memory success leaves every unproved source visible.
        assert!(receipt.unproved_count > 0);
        let profile = &score["rust_profiles"]["checked"];
        assert_eq!(
            profile["counts"]["safety"]["outstanding"],
            receipt.unproved_count
        );
        for row in &receipt.verdicts {
            assert!(profile["targets"].get(&row.target_id).is_some());
        }
    }
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn typed_memory_and_cleanup_require_live_unmodified_paths() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    setup(root);
    let initial = paired(root, "protocol", SOURCE);
    let report = evidence(&initial);
    assert!(!report.complete());
    assert_eq!(report.obligations.len(), 10);
    let emitted = initial.rust_builds[0].instance_ids.as_ref().unwrap();
    assert!(!report.unbound_instances.is_empty());
    for (symbol, hash) in emitted {
        assert_eq!(
            report
                .bound_instances
                .get(symbol)
                .or_else(|| report.unbound_instances.get(symbol)),
            Some(hash)
        );
    }
    assert_eq!(
        report
            .obligations
            .values()
            .filter(|o| o.trace["pinned"] == true
                && o.trace["moves"].as_array().is_some_and(|m| m.len() == 1))
            .count(),
        1
    );
    assert_eq!(
        report
            .obligations
            .values()
            .filter(|o| o.trace["kind"] == "guard")
            .count(),
        2
    );
    for (id, row) in &report.obligations {
        let expected = match row.trace["kind"].as_str() {
            Some("call") => {
                assert_eq!(row.trace["loans"].as_array().unwrap().len(), 2);
                let lifetime = row.trace["storage"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|e| e["local"] == row.trace["argument"])
                    .map(|e| (e["block"].as_u64().unwrap(), e["live"].as_bool().unwrap()))
                    .collect::<Vec<_>>();
                assert_eq!(lifetime, [(0, true), (1, false)]);
                assert!(row.related_definition.is_some());
                ProofStatus::Proved
            }
            Some("raw" | "store" | "destructor") => ProofStatus::Proved,
            Some("guard" | "heap") => {
                assert_ne!(row.trace["normal"]["block"], row.trace["unwind"]["block"]);
                assert_eq!(row.trace["normal"]["owner"], row.trace["unwind"]["owner"]);
                assert!(row.related_definition.is_some());
                ProofStatus::Conditional
            }
            Some("publish" | "consume") => {
                assert!(row.related_definition.is_some());
                ProofStatus::Conditional
            }
            _ => panic!("unrecognized {id} {row:?}"),
        };
        assert_eq!(row.status, expected, "{id} {row:?}");
        assert!(row.theorem.is_some());
    }
    replay(root, initial.clone(), Some("open memory obligation"));
    let mut forged = initial.clone();
    let row = forged.rust_builds[0]
        .memory
        .as_mut()
        .unwrap()
        .obligations
        .values_mut()
        .find(|row| row.status == ProofStatus::Conditional)
        .unwrap();
    row.status = ProofStatus::Proved;
    row.diagnostic = None;
    forged.receipt_sha256 = forged.compute_sha256().unwrap();
    assert!(forged.verify_integrity().is_err());
    let mut edited = initial.clone();
    edited.rust_builds[0]
        .memory
        .as_mut()
        .unwrap()
        .obligations
        .pop_first();
    replay(root, edited, Some("memory evidence"));
    for (label, order) in [("weak-send", "Release"), ("weak-read", "Acquire")] {
        let weak = paired(root, label, &SOURCE.replace(order, "Relaxed"));
        assert_ne!(
            weak.rust_builds[0].compiler_sha256,
            initial.rust_builds[0].compiler_sha256
        );
        let violations = evidence(&weak)
            .obligations
            .values()
            .filter(|o| o.status == ProofStatus::Violated)
            .collect::<Vec<_>>();
        assert_eq!(violations.len(), 2);
        assert!(violations.iter().all(|row| row.theorem.is_some()
            && row
                .diagnostic
                .as_ref()
                .unwrap()
                .contains("no release/acquire")));
    }
    replay(root, initial, Some("memory evidence"));
    let unrelated = paired(
        root,
        "another-object",
        &SOURCE.replace(
            "pub fn load(cell:&Shared)",
            "pub struct Other { data: AtomicU32, flag: AtomicBool }\npub fn load(cell:&Other)",
        ),
    );
    assert_eq!(
        evidence(&unrelated)
            .obligations
            .values()
            .filter(
                |o| matches!(o.trace["kind"].as_str(), Some("publish" | "consume"))
                    && o.status == ProofStatus::Unsupported
                    && o.theorem.is_none()
            )
            .count(),
        2
    );
    let extra = paired(
        root,
        "unsupported",
        &format!(
            "{}\npub fn open<T>(x:T)->T{{x}}",
            SOURCE.replace("*p = 42; *p", "*p = 42; *p = 43; *p")
        ),
    );
    assert_eq!(evidence(&extra).external_definitions.len(), 1);
    assert_eq!(
        evidence(&extra)
            .obligations
            .values()
            .filter(|o| o.status == ProofStatus::Unsupported && o.theorem.is_none())
            .count(),
        2
    );
    let forgotten = paired(
        root,
        "forgotten",
        &SOURCE.replace("let _other=owner; f();", "std::mem::forget(owner); f();"),
    );
    assert!(evidence(&forgotten)
        .obligations
        .values()
        .any(|o| o.status == ProofStatus::Unsupported && o.theorem.is_none()));
    for (label, before, after, code) in [
        (
            "expired loan",
            "let child=&mut *slot;",
            "let child; { let mut v=0; child=&mut v; }",
            "E0597",
        ),
        (
            "alias",
            "store(child); *slot",
            "let other=&mut *slot; store(child); *other",
            "E0499",
        ),
        (
            "duplicate drop",
            "let _other=owner; f();",
            "drop(owner); drop(owner); f();",
            "E0382",
        ),
    ] {
        fs::write(root.join("src/lib.rs"), SOURCE.replace(before, after)).unwrap();
        let out = verify(root, "incremental");
        let stderr = String::from_utf8_lossy(&out.stderr);
        eprintln!("{label} {stderr}");
        assert!(
            !out.status.success() && stderr.contains(code),
            "{label} {stderr}"
        );
        assert!(serde_json::from_slice::<VerificationReceipt>(&out.stdout).is_err());
    }
    let scalar = paired(
        root,
        "scalar",
        &SOURCE[SOURCE.find("#[inline").unwrap()..SOURCE.find("pub fn guard").unwrap()],
    );
    assert!(
        evidence(&scalar).complete(),
        "{}",
        evidence(&scalar).first_open()
    );
    let mut stripped = scalar.clone();
    stripped.rust_builds[0].memory = None;
    replay(root, stripped, Some("memory evidence"));
    replay(root, scalar, None);

    // The very same evidence cannot replace a comparison baseline.
    let baseline = root.join("baseline.json");
    fs::write(&baseline, "previous baseline").unwrap();
    let blocked = command(root)
        .args([
            "scorecard",
            "--verify",
            "submitted.json",
            "--require-rust-memory",
            "--rust-target-dir",
            "target",
            "--compact-rust-baseline",
            "--output",
            "baseline.json",
        ])
        .output()
        .unwrap();
    let diagnostic = String::from_utf8_lossy(&blocked.stderr);
    assert_eq!(blocked.status.code(), Some(1), "{diagnostic}");
    assert!(
        diagnostic.contains("source proof is unproved"),
        "{diagnostic}"
    );
    assert!(blocked.stdout.is_empty());
    assert_eq!(fs::read_to_string(baseline).unwrap(), "previous baseline");
}

// Keep the functional postcondition true while adding an unsupported
// memory operation. Only the new gate should change the command status.
#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn memory_gate_is_independent_of_functional_success() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    setup(root);
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    let manifest = root.join("Cargo.toml");
    let package = fs::read_to_string(&manifest).unwrap();
    fs::write(
        &manifest,
        format!("{package}[dependencies]\ncpp-contracts-macros={{path={macros:?}}}\n"),
    )
    .unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    for (body, pass) in [("*x=7;", true), ("*x=6; *x=7;", false)] {
        fs::write(root.join("src/lib.rs"), format!("use cpp_contracts_macros::contract;\n#[contract(modifies(x), ensures(x == 7))]\npub fn store(x:&mut u32) {{ {body} }}")).unwrap();
        let out = verify(root, "proofs");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(i32::from(!pass)), "{stderr}");
        let receipt: VerificationReceipt = serde_json::from_slice(&out.stdout).unwrap();
        receipt.verify_integrity().unwrap();
        assert_eq!(receipt.overall_status, ProofStatus::Proved);
        assert_eq!(evidence(&receipt).complete(), pass);
        assert_eq!(evidence(&receipt).proof.is_some(), pass);
        if !pass {
            assert!(stderr.contains("open memory obligation"));
        }
    }
}
