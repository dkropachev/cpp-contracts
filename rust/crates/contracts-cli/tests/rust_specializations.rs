//! Exercise a real compiler invocation for every edit and replay. No stored
//! report is a proof input, even when the caller recalculates its outer seal.
use contracts_schema::ProofStatus;
use contracts_verify::{rust_mir::specialization::Report, VerificationReceipt};
use std::{collections::BTreeSet, fs, path::Path, process::Command};

const SOURCE: &str = r#"
use cpp_contracts_macros::contract;
trait Choice {
    #[contract(ensures(result == x))]
    fn test(&self, x: bool) -> bool { x }
}
struct A;
struct B;
impl Choice for A {}
impl Choice for B { fn test(&self, x: bool) -> bool { x } }
#[inline(never)]
#[contract(ensures(result == x))]
fn identity<T: Copy>(x: T) -> T { x }
#[contract(ensures(result == x))]
pub fn small(x: u8) -> u8 { identity(x) }
#[contract(ensures(result == x))]
pub fn big(x: u32) -> u32 { identity(x) }
#[contract(ensures(result == x))]
pub fn select(a: bool, x: bool) -> bool {
    let t: &dyn Choice = if a { &A } else { &B };
    t.test(x)
}
macro_rules! generate {
    ($name:ident) => {
        pub struct $name;
        impl $name {
            #[contract(ensures(result == x))]
            pub fn read(x: bool) -> bool { x }
        }
    };
}
generate!(Left);
generate!(Right);
"#;

fn setup(root: &Path) {
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), SOURCE).unwrap();
    fs::write(
        root.join("boundaries.toml"),
        include_str!("../../contracts-boundaries/tests/fixtures/native-boundaries.toml")
            .replace("src/tls.cc", "src/lib.rs")
            .replace("whole-file", "symbol-scoped"),
    )
    .unwrap();
    fs::write(root.join("Cargo.toml"), format!(
        "[package]\nname='specimen'\nversion='0.1.0'\nedition='2021'\n[dependencies]\ncpp-contracts-macros={{path={macros:?}}}\n"
    )).unwrap();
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

fn run(root: &Path, label: &str, clean: bool, pass: bool) -> VerificationReceipt {
    let mut cmd = command(root);
    cmd.args([
        "verify",
        "--all-targets",
        "--manifest-path",
        "Cargo.toml",
        "--profile",
        "checked",
        "--require-specializations",
        "--check-error-sources",
        "--target-dir",
        "target",
        "--json",
    ]);
    // Every clean comparison starts with a separate empty proof cache.
    // Keep the target root fixed so compiler-generated identities agree.
    let cache = if clean {
        format!("empty-{label}")
    } else {
        "proofs".into()
    };
    if clean {
        assert!(!root.join(&cache).exists());
    }
    cmd.args(["--cache-dir", &cache]);
    let out = cmd.output().unwrap();
    let text = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(i32::from(!pass)), "{label} {text}");
    let receipt: VerificationReceipt = serde_json::from_slice(&out.stdout).unwrap();
    receipt.verify_integrity().unwrap();
    let mode = if clean { "clean" } else { "incremental" };
    eprintln!("{label}-{mode} {}", receipt.receipt_sha256);
    if let Some(dir) = std::env::var_os("CONTRACTS_SPECIALIZATION_EVIDENCE") {
        fs::write(
            Path::new(&dir).join(format!("{label}-{mode}.json")),
            &out.stdout,
        )
        .unwrap();
    }
    receipt
}

fn replay(root: &Path, mut report: VerificationReceipt, failure: Option<&str>) {
    report.receipt_sha256 = report.compute_sha256().unwrap();
    report.verify_integrity().unwrap();
    fs::write(
        root.join("submitted.json"),
        serde_json::to_vec(&report).unwrap(),
    )
    .unwrap();
    let out = command(root)
        .args([
            "scorecard",
            "--verify",
            "submitted.json",
            "--require-rust-specializations",
            "--rust-target-dir",
            "target",
        ])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stderr);
    eprintln!("replay {} {text}", out.status);
    if let Some(reason) = failure {
        assert!(!out.status.success() && text.contains(reason), "{text}");
    } else {
        assert!(out.status.success(), "{text}");
        let score: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let builds = score["rust_profiles"]["checked"]["builds"]
            .as_object()
            .unwrap();
        let summary = &builds.values().next().unwrap()["specializations"];
        assert_eq!(summary["obligations"], 9);
        assert_eq!(summary["unresolved"], 0);
    }
}

fn evidence(r: &VerificationReceipt) -> &Report {
    r.rust_builds[0].specializations.as_ref().unwrap()
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn specialization_proofs_require_complete_live_bindings() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    setup(root);
    let paired = |label, pass| {
        let live = run(root, label, false, pass);
        let clean = run(root, label, true, pass);
        assert_eq!(live.receipt_sha256, clean.receipt_sha256);
        live
    };
    // Source-level caller verification is separate. The specialized proofs
    // must not promote the unsupported source-level result or its progress.
    let initial = paired("complete", false);
    assert_eq!(initial.overall_status, ProofStatus::Unsupported);
    let result = evidence(&initial);
    assert!(result.complete(), "{}", result.first_open());
    let rows = &result.compiler.instances;
    assert_eq!(rows.len(), 9);
    assert_eq!(result.obligations.len(), 9);
    assert_eq!(
        initial.rust_builds[0].instance_ids.as_ref().unwrap().len(),
        9
    );
    let mut fingerprints = BTreeSet::new();
    for proof in result.obligations.values().flat_map(|o| o.proofs.values()) {
        proof.verify_integrity().unwrap();
        assert_eq!(proof.proof_status, ProofStatus::Proved);
        assert_eq!(proof.progress.outcome, ProofStatus::Unproved);
        let receipt = proof.antt_receipt.as_ref().unwrap();
        receipt.verify_integrity().unwrap();
        assert!(
            receipt.dual_kernel.terminal_passed
                && !receipt.allow_axioms_used
                && !receipt.allow_holes_used
        );
        assert_eq!(
            receipt.dual_kernel.axioms_none_count,
            receipt.dual_kernel.shown_theorems.len()
        );
        assert!(fingerprints.insert(&proof.unit_fingerprint));
    }
    assert_eq!(fingerprints.len(), 10);
    let instances: Vec<_> = rows
        .iter()
        .filter(|(_, r)| r["name"] == "specimen::identity")
        .collect();
    let [(a, left), (b, right)] = instances.as_slice() else {
        panic!("missing substitutions")
    };
    assert_eq!(left["definition"], right["definition"]);
    assert_ne!(left["binding"]["map"], right["binding"]["map"]);
    let (caller, row) = rows
        .iter()
        .find(|(_, r)| r["name"] == "specimen::select")
        .unwrap();
    let call = &row["calls"][0];
    assert_eq!(call["kind"], "vtable");
    let methods = call["targets"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["selection"].as_str().unwrap())
        .collect::<BTreeSet<_>>();
    assert_eq!(methods, BTreeSet::from(["default", "override"]));
    assert_eq!(result.obligations[caller].proofs.len(), 2);
    let sites = result
        .compiler
        .definitions
        .values()
        .filter_map(|d| d["expansion"][0]["site"].as_str())
        .collect::<BTreeSet<_>>();
    assert_eq!(sites.len(), 2);
    replay(root, initial.clone(), None);
    let mut missing = initial.clone();
    let check = missing.rust_builds[0].specializations.as_mut().unwrap();
    check.compiler.instances.get_mut(caller).unwrap()["calls"][0]["targets"]
        .as_array_mut()
        .unwrap()
        .pop();
    replay(
        root,
        missing,
        Some(&format!("changed dispatch set for {caller}")),
    );
    let mut swapped = initial.clone();
    let check = swapped.rust_builds[0].specializations.as_mut().unwrap();
    check.compiler.instances.get_mut(*a).unwrap()["binding"]["map"] =
        right["binding"]["map"].clone();
    check.compiler.instances.get_mut(*b).unwrap()["binding"]["map"] =
        left["binding"]["map"].clone();
    replay(root, swapped, Some("changed substitution or signature"));
    let mut swapped_proof = initial.clone();
    let check = swapped_proof.rust_builds[0]
        .specializations
        .as_mut()
        .unwrap();
    let other = check.obligations[*b].proofs[*b].clone();
    check
        .obligations
        .get_mut(*a)
        .unwrap()
        .proofs
        .insert((*a).clone(), other);
    replay(root, swapped_proof, Some("changed specialization proof"));
    let mut dropped = initial.clone();
    dropped.rust_builds[0].specializations = None;
    replay(root, dropped, Some("missing or unexpected specialization"));
    let source = root.join("src/lib.rs");
    fs::write(
        &source,
        SOURCE.replace(
            "pub fn read(x: bool) -> bool { x }",
            "pub fn read(x: bool) -> bool { !x }",
        ),
    )
    .unwrap();
    replay(root, initial.clone(), Some("macro expansion"));
    let changed = paired("macro-edit", false);
    assert!(!evidence(&changed).complete());
    fs::write(
        &source,
        SOURCE.replace(
            "impl Choice for B { fn test(&self, x: bool) -> bool { x }",
            "impl Choice for B { fn test(&self, x: bool) -> bool { !x }",
        ),
    )
    .unwrap();
    let broken = paired("override", false);
    let rejected = &evidence(&broken).obligations[caller];
    assert_eq!(
        rejected.diagnostic.as_deref(),
        Some("unproved or mismatched dispatch target")
    );
    assert!(rejected.proofs.is_empty());
    // Exercise the strict specialization gate with source-level exit
    // contracts that leave the dynamic caller explicitly conditional.
    let exits = SOURCE.replace(
        "#[contract(ensures(result == x))]\npub fn",
        "#[contract(ensures(true))]\npub fn",
    );
    fs::write(&source, &exits).unwrap();
    let ok = paired("exits", true);
    assert!(evidence(&ok).complete());
    assert_eq!(ok.overall_status, ProofStatus::Conditional);
    let public = format!(
        "{}\npub trait Provider {{ fn call(&self); }}",
        exits.replace("fn identity<T", "pub fn identity<T")
    );
    fs::write(&source, public).unwrap();
    let external = paired("external", false);
    assert_eq!(evidence(&external).compiler.external.len(), 2);
    replay(root, external, Some("unknown external instantiations"));
    fs::write(
        &source,
        exits
            .replace("a: bool, x", "a: bool, t: &dyn Choice, x")
            .replace("if a { &A }", "if a { t }"),
    )
    .unwrap();
    let open = paired("open", false);
    assert!(!evidence(&open).complete());
    assert!(evidence(&open)
        .obligations
        .values()
        .any(|o| o.diagnostic.as_deref() == Some("open dispatch")));
    fs::write(&source, SOURCE).unwrap();
    assert_eq!(
        paired("restored", false).receipt_sha256,
        initial.receipt_sha256
    );
}

#[test]
#[ignore = "requires CPP_CONTRACTS_DRIVER_BIN and both AnTT kernels"]
fn generated_scalar_results_require_matching_mir() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    setup(root);
    let source = r#"
use cpp_contracts_macros::contract;
macro_rules! method {
    ($limit:expr) => {
        #[contract(ensures(result == false))]
        pub fn fixed<T>(_input: &T) -> bool { $limit == 0 }
    };
}
method!(9 - 1 - 1);
#[contract(ensures(result == false))]
pub fn dependent<T, const N: usize>(_input: &T) -> bool { N == 0 }
pub struct Window<'a, T> { used: usize, borrowed: &'a T }
#[contract(ensures(result == if w.used < 9 { 9 - w.used } else { 0 }))]
pub fn difference<T>(w: Window<'_, T>) -> usize { 9usize.saturating_sub(w.used) }
pub struct Pair { first: u16, second: u16 }
#[contract(ensures(result == p.second))]
fn read(p: &Pair) -> u16 { p.second }
#[contract(ensures(result == (p.second == 0)))]
pub fn check(p: &Pair) -> bool { read(p) == 0 }
#[contract(ensures(result == 0))]
pub fn signed(x: i16) -> i16 { 0i16.saturating_sub(x) }
trait Custom {
    fn saturating_sub(self, x: usize) -> usize;
}
impl Custom for usize {
    fn saturating_sub(self, _: usize) -> usize { self }
}
#[contract(ensures(result == 0))]
pub fn impostor(x: usize) -> usize { Custom::saturating_sub(x, x) }
"#;
    let input = root.join("src/lib.rs");
    fs::write(&input, source).unwrap();
    let good = run(root, "scalar", false, false);
    assert_eq!(
        good.receipt_sha256,
        run(root, "scalar", true, false).receipt_sha256
    );
    let lookup = |report: &VerificationReceipt, name: &str| {
        report
            .verdicts
            .iter()
            .find(|v| v.qualified_name == format!("specimen::{name}"))
            .unwrap()
            .clone()
    };
    for name in ["fixed", "difference", "read", "check"] {
        let result = lookup(&good, name);
        assert_eq!(
            result.proof_status,
            ProofStatus::Proved,
            "{name} {:?}",
            result.diagnostic
        );
        assert!(result.active_boundaries.is_empty());
        let proof = result.antt_receipt.as_ref().unwrap();
        proof.verify_integrity().unwrap();
        assert!(
            proof.dual_kernel.terminal_passed
                && !proof.allow_axioms_used
                && !proof.allow_holes_used
        );
    }
    for name in ["dependent", "signed", "impostor"] {
        assert_eq!(
            lookup(&good, name).proof_status,
            ProofStatus::Unsupported,
            "{name}"
        );
    }
    fs::write(
        &input,
        source
            .replace("method!(9 - 1 - 1)", "method!(2 - 1 - 1)")
            .replace("9usize", "8usize")
            .replace("u16 { p.second }", "u16 { p.first }"),
    )
    .unwrap();
    let bad = run(root, "changed-scalars", false, false);
    for name in ["fixed", "difference", "read", "check"] {
        let result = lookup(&bad, name);
        assert_eq!(
            result.proof_status,
            ProofStatus::Violated,
            "{name} {:?}",
            result.diagnostic
        );
    }
    assert_eq!(
        bad.receipt_sha256,
        run(root, "changed-scalars", true, false).receipt_sha256
    );
}
