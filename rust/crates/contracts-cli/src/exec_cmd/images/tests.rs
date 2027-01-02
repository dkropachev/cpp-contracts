use super::*;
use crate::exec_cmd::{
    check_rust_matrix, replay_rust_m2_antt_certificate, run_rust_m2_pipeline,
    validate_rust_m2_receipt,
};
use contracts_antt::AnTTToolchain;
use std::{fs, process::Command};

const CONFIG: &str = r#"
schema_version=1
[project]
name="words"
language="rust"
source_roots=["src"]
[toolchain]
image="example/verification"
lock_file="environment/toolchain.lock.json"
antt_kernel="both"
allow_axioms=false
allow_holes=false
[boundaries]
registry="contracts/boundaries.toml"
[profiles.rust-dev]
cargo_profile="dev"
[profiles.rust-release]
cargo_profile="release"
[rust_artifacts.words]
linked_bins=["words/words"]
"#;

#[test]
fn linked_binary_selection_is_a_set_of_cargo_targets() {
    for invalid in [
        r#""words/words","words/words""#,
        r#""../words""#,
        r#""--release""#,
    ] {
        assert!(contracts_schema::parse_config_str(
            &CONFIG.replace(r#"["words/words"]"#, &format!("[{invalid}]"))
        )
        .is_err())
    }
}

#[test]
#[ignore = "requires the pinned compiler driver, rust-lld, glibc and both AnTT kernels"]
fn changes_to_optimized_mir_link_inputs_and_providers_are_rejected() {
    let work = tempfile::tempdir().unwrap();
    let root = work.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname='words'\nversion='0.1.0'\nedition='2021'\n[profile.dev]\ndebug=0\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
#[inline(never)]
pub fn combine(x:u64,y:u64)->u64{x^y}
#[inline(never)]
pub fn unused(x:u64,y:u64)->u64{x|y}
#[inline(never)]
pub fn shrink(n: i64) -> i64 { n >> 5 }
#[inline(always)]
pub fn mask(x:u64,y:u64)->u64{x&y}
"#,
    )
    .unwrap();
    let program = r#"
fn main() {
    let x=std::hint::black_box(5);
    let y=words::mask(x,x);
    let result = words::combine(x,y);
    std::hint::black_box(words::shrink(result as i64));
}
"#;
    fs::write(root.join("src/main.rs"), program).unwrap();
    assert!(Command::new("cargo")
        .args(["generate-lockfile", "--offline"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
    let cfg = contracts_schema::parse_config_str(CONFIG).unwrap();
    let tc = AnTTToolchain::discover().unwrap();
    let build = || {
        run_rust_m2_pipeline(
            Some(&cfg),
            root,
            Path::new("Cargo.toml"),
            "words",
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
    let cert = receipt.antt_receipt.as_ref().unwrap();
    assert!(cert.dual_kernel.saw_kernel_new && cert.dual_kernel.saw_kernel_proved);
    assert!(cert
        .oantt_digests
        .values()
        .all(|o| o.holes_count == 0 && o.axioms_count == 0));
    let mut calls = 0;
    let mut removed = 0;
    let mut reachable = 0;
    for p in &receipt.profiles {
        let image = &p.linked_images["words/words"];
        eprintln!(
            "{} {} with {} bindings, {} inline origins",
            p.profile,
            image.executable_sha256,
            image.load.bindings.len(),
            image.entry.inlined.len()
        );
        assert_eq!(image.executable, ProofStatus::Unproved);
        assert_eq!(image.instances.len(), p.llvm_instances.len());
        assert_eq!(image.load.bindings["__libc_start_main"].soname, "libc.so.6");
        assert!(image.load.libraries["libc.so.6"].direct);
        if p.profile == "rust-release" {
            assert!(image
                .entry
                .inlined
                .iter()
                .any(|id| p.mir_to_llvm.contains_key(id)));
        }
        for i in &image.instances {
            match &i.outcome {
                Outcome::Discarded { .. } => removed += 1,
                Outcome::Conditional { placement, .. } => {
                    calls += placement.calls.len();
                    reachable += placement
                        .calls
                        .iter()
                        .filter(|c| c.from_entry.is_some())
                        .count();
                }
                Outcome::Open => {}
            }
        }
    }
    assert!(
        calls > 0 && removed > 0 && reachable > 0,
        "missing linked edge or GC record: {calls}, {removed}"
    );
    for stage in ["linked_", "source_image_"] {
        assert!(cert
            .dual_kernel
            .shown_theorems
            .iter()
            .any(|n| n.starts_with(&format!("rust_m2_cert.{stage}"))))
    }
    eprintln!(
        "{} calls, {reachable} from entry, {} GC, {} theorems",
        calls,
        removed,
        cert.dual_kernel.shown_theorems.len()
    );
    let matrix = serde_json::to_value(&receipt).unwrap();
    assert!(check_rust_matrix(root, &cfg, Some(&matrix))
        .unwrap()
        .is_empty());
    eprintln!(
        "fresh binary and kernel replay matched {}",
        receipt.receipt_sha256
    );

    let mut changed = receipt.clone();
    let image = changed.profiles[0]
        .linked_images
        .get_mut("words/words")
        .unwrap();
    let call = image
        .instances
        .iter_mut()
        .find_map(|i| match &mut i.outcome {
            Outcome::Conditional { placement, .. } => placement.calls.first_mut(),
            _ => None,
        })
        .unwrap();
    // Change the actual patch and its decoded displacement. Even a consistent
    // transcription must fail the theorem for the original target.
    call.displacement += 8;
    let at = (call.place - image.entry_address) as usize;
    image.entry_code[at..at + 4].copy_from_slice(&call.displacement.to_le_bytes());
    assert!(append(&mut String::new(), &changed.profiles).is_ok());
    assert!(replay_rust_m2_antt_certificate(&tc, &changed.profiles).is_err());

    let mut stale = receipt.clone();
    let image = stale.profiles[0]
        .linked_images
        .get_mut("words/words")
        .unwrap();
    // Substitute another real ELF file at a fixed path in a private copy.
    // The checked provider's content digest must survive path equality.
    let mut copy = image.load.clone();
    let staged = root.join("staged-libc.so.6");
    fs::copy(&image.load.libraries["libc.so.6"].path, &staged).unwrap();
    copy.libraries.get_mut("libc.so.6").unwrap().path = staged.clone();
    copy.recheck().unwrap();
    fs::copy(&image.load.interpreter.path, &staged).unwrap();
    assert!(copy.recheck().unwrap_err().contains("provider changed"));

    image.load.libraries.get_mut("libc.so.6").unwrap().sha256 =
        image.load.interpreter.sha256.clone();
    assert!(image
        .load
        .recheck()
        .unwrap_err()
        .contains("provider changed"));
    // Resealing with perfectly valid kernels cannot replace fresh replay.
    stale.antt_receipt = Some(replay_rust_m2_antt_certificate(&tc, &stale.profiles).unwrap());
    stale.receipt_sha256.clear();
    stale.receipt_sha256 = canonical_json_sha256(&stale).unwrap();
    validate_rust_m2_receipt(&stale).unwrap();
    assert!(
        check_rust_matrix(root, &cfg, Some(&serde_json::to_value(stale).unwrap()))
            .unwrap_err()
            .contains("changed runtime provider")
    );

    let mut missing = receipt.clone();
    let entry = missing.profiles[0]
        .linked_images
        .get_mut("words/words")
        .unwrap();
    entry
        .binary_items
        .retain(|(_, _, definition)| *definition != entry.entry.definition);
    assert!(append(&mut String::new(), &missing.profiles)
        .unwrap_err()
        .contains("incomplete entry"));
    missing.profiles[0].linked_images.clear();
    missing.antt_receipt = Some(replay_rust_m2_antt_certificate(&tc, &missing.profiles).unwrap());
    missing.receipt_sha256.clear();
    missing.receipt_sha256 = canonical_json_sha256(&missing).unwrap();
    assert!(
        check_rust_matrix(root, &cfg, Some(&serde_json::to_value(missing).unwrap()))
            .unwrap_err()
            .contains("wrong linked entry set")
    );

    fs::write(
        root.join("src/main.rs"),
        program.replace("black_box(5)", "black_box(8)"),
    )
    .unwrap();
    assert!(check_rust_matrix(root, &cfg, Some(&matrix))
        .unwrap_err()
        .contains("changed linked image"));
}
