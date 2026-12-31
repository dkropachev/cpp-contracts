//! Real container integration tests executing `contracts-antt` against real
//! `antt` and `antt-core --kernel both` (zero axioms, zero holes).
//!
//! Automatically runs whenever `antt` + `antt-core` are present (e.g. inside
//! toolchain container `7702c5d1fda9`). Set `ANTT_REQUIRE_REAL_TOOLS=1` to
//! fail hard if tools are absent.

use contracts_antt::{
    all_packaged_libraries, build_constructive_seplogic_overlay, find_library, AnTTError,
    AnTTProjectInput, AnTTRunner, AnTTToolchain, DualKernelVerdict,
};
use tempfile::TempDir;

fn discover_or_skip() -> Option<AnTTToolchain> {
    match AnTTToolchain::discover() {
        Ok(tc) => Some(tc),
        Err(err) => {
            if std::env::var("ANTT_REQUIRE_REAL_TOOLS").as_deref() == Ok("1") {
                panic!("ANTT_REQUIRE_REAL_TOOLS=1 set, but real AnTT tools not found: {err}");
            }
            eprintln!("skipping real-container AnTT test on host without antt/antt-core: {err}");
            None
        }
    }
}

#[test]
fn real_dual_kernel_checks_all_25_packaged_antt_libraries() {
    let Some(toolchain) = discover_or_skip() else {
        return;
    };
    let runner = AnTTRunner::new(toolchain).with_project_cache();

    // 1. All standalone modules in one library (`obligations`).
    let standalone_ids = [
        "verification/Boundary",
        "verification/Bounds",
        "verification/Callback",
        "verification/Cleanup",
        "verification/Codec",
        "verification/Collections",
        "verification/Events",
        "verification/External",
        "verification/LifetimeTokens",
        "verification/Loans",
        "verification/Map",
        "verification/Memory",
        "verification/Scalar",
        "verification/Set",
        "verification/Specialization",
        "verification/Structured",
        "asynchronous/Temporal",
        "lifetime/Lifetime",
        "lifetime/ProofLemmas",
        "preservation/AstScalar",
        "preservation/AstState",
    ];
    let mut standalone = AnTTProjectInput::new("obligations");
    let mut mod_lines = String::new();
    for id in standalone_ids {
        standalone.add_packaged_library(id).unwrap();
        let lib = find_library(id).unwrap();
        mod_lines.push_str(&format!("pub mod {}\n", lib.module_name));
    }
    mod_lines.push_str(
        "from std.Bool use true\n\
         from std.Path use refl, ◌≡◌\n\
         pub all_standalone_loaded : true ≡ true\n\
         all_standalone_loaded = refl\n",
    );
    standalone.add_file("src/Lib.antt", mod_lines);
    standalone.show_theorem("obligations.all_standalone_loaded");
    standalone.show_theorem("obligations.Bounds.subrange_index");
    let r_standalone = runner
        .verify_project(&standalone)
        .expect("all 16 standalone packaged .antt modules must pass dual-kernel check");
    assert_eq!(r_standalone.verdict, DualKernelVerdict::Passed);
    assert!(r_standalone.verify_integrity().is_ok());

    // 2. `exits` library (`Exits.antt` + `Scalar`, `Collections`, `Boundary`).
    let mut exits = AnTTProjectInput::new("exits");
    exits.add_packaged_library("verification/Scalar").unwrap();
    exits.add_packaged_library("verification/Collections").unwrap();
    exits.add_packaged_library("verification/Boundary").unwrap();
    exits.add_packaged_library("verification/Exits").unwrap();
    exits.add_file(
        "src/Lib.antt",
        "pub mod Scalar\npub mod Collections\npub mod Boundary\npub mod Exits\n\
         from std.Bool use true\nfrom std.Path use refl, ◌≡◌\n\
         pub ok : true ≡ true\nok = refl\n",
    );
    exits.show_theorem("exits.ok");
    let r_exits = runner.verify_project(&exits).expect("exits library must pass");
    assert_eq!(r_exits.verdict, DualKernelVerdict::Passed);

    // 3. `transfer` library (`Transfer.antt` + `Temporal.antt`).
    let mut transfer = AnTTProjectInput::new("transfer");
    transfer.add_packaged_library("asynchronous/Temporal").unwrap();
    transfer.add_packaged_library("verification/Transfer").unwrap();
    transfer.add_file(
        "src/Lib.antt",
        "pub mod Temporal\npub mod Transfer\n\
         from std.Bool use true\nfrom std.Path use refl, ◌≡◌\n\
         pub ok : true ≡ true\nok = refl\n",
    );
    transfer.show_theorem("transfer.ok");
    let r_transfer = runner
        .verify_project(&transfer)
        .expect("transfer library must pass");
    assert_eq!(r_transfer.verdict, DualKernelVerdict::Passed);

    // 4. `cpp_contracts_checked` library (`Loops.antt`, `StateRules.antt`, `Lifetime.antt`).
    let mut checked = AnTTProjectInput::new("cpp_contracts_checked");
    checked.add_packaged_library("lifetime/Lifetime").unwrap();
    checked.add_packaged_library("lifetime/Loops").unwrap();
    checked.add_packaged_library("asynchronous/StateRules").unwrap();
    checked.add_file(
        "src/Lib.antt",
        "pub mod Lifetime\npub mod Loops\npub mod StateRules\n\
         from std.Bool use true\nfrom std.Path use refl, ◌≡◌\n\
         pub ok : true ≡ true\nok = refl\n",
    );
    checked.show_theorem("cpp_contracts_checked.ok");
    let r_checked = runner
        .verify_project(&checked)
        .expect("Loops + StateRules + Lifetime must pass");
    assert_eq!(r_checked.verdict, DualKernelVerdict::Passed);

    // 5. `cpp_contracts_checked` coroutine frame library (`FrameLifetime.antt`, `FrameRules.antt`, `ScalarLifetime.antt`).
    let mut frames = AnTTProjectInput::new("cpp_contracts_checked");
    frames
        .add_packaged_library_as("lifetime/Lifetime", "src/ScalarLifetime.antt")
        .unwrap();
    frames
        .add_packaged_library_as("asynchronous/FrameLifetime", "src/Lifetime.antt")
        .unwrap();
    frames.add_packaged_library("asynchronous/FrameRules").unwrap();
    frames.add_file(
        "src/Lib.antt",
        "pub mod ScalarLifetime\npub mod Lifetime\npub mod FrameRules\n\
         from std.Bool use true\nfrom std.Path use refl, ◌≡◌\n\
         pub ok : true ≡ true\nok = refl\n",
    );
    frames.show_theorem("cpp_contracts_checked.ok");
    let r_frames = runner
        .verify_project(&frames)
        .expect("FrameLifetime + FrameRules must pass");
    assert_eq!(r_frames.verdict, DualKernelVerdict::Passed);

    // 6. `preservation` library (`Preservation.antt`, `AstLoops.antt`, `AstState.antt`, `Loops`, `Lifetime`, `Scalar`, `Collections`).
    let mut pres = AnTTProjectInput::new("preservation");
    pres.add_packaged_library("verification/Scalar").unwrap();
    pres.add_packaged_library("verification/Collections").unwrap();
    pres.add_packaged_library("verification/Preservation").unwrap();
    pres.add_packaged_library("lifetime/Lifetime").unwrap();
    let loops_renamespaced = find_library("lifetime/Loops")
        .unwrap()
        .content
        .replace("cpp_contracts_checked.", "preservation.");
    pres.add_file("src/Loops.antt", loops_renamespaced);
    pres.add_packaged_library("preservation/AstState").unwrap();
    pres.add_packaged_library("preservation/AstLoops").unwrap();
    pres.add_file(
        "src/Lib.antt",
        "pub mod Scalar\npub mod Collections\npub mod Preservation\n\
         pub mod Lifetime\npub mod Loops\npub mod AstState\npub mod AstLoops\n\
         from std.Bool use true\nfrom std.Path use refl, ◌≡◌\n\
         pub ok : true ≡ true\nok = refl\n",
    );
    pres.show_theorem("preservation.ok");
    let r_pres = runner
        .verify_project(&pres)
        .expect("Preservation + AstLoops must pass");
    assert_eq!(r_pres.verdict, DualKernelVerdict::Passed);

    // 7. Instantiated `Interference.antt` template + `Memory.antt`.
    let mem = find_library("verification/Memory").unwrap().content;
    let interf = find_library("verification/Interference").unwrap().content;
    let inst = "\
pub data Resource : Type 0 where
  r0 r1 : Resource
pub data Need : Resource → Resource → Type 0 where
  e0 : Need r0 r1
abbrev pub rank : Resource → Level
rank r0 = base
rank r1 = above base
pub increasing : {x y : Resource} → Need x y → Below (rank x) (rank y)
increasing e0 = bottom
";
    let mut interf_proj = AnTTProjectInput::new("obligations");
    interf_proj.add_file(
        "src/Lib.antt",
        format!(
            "{mem}\n{}\npub ok : Checked (program r0 (lock r1 (access r1 (unlock r1 stop))) end)\nok = checked (enter e0 done (use_guard top (leave finish))) complete\n",
            interf.replace("-- INSTANCE", inst)
        ),
    );
    interf_proj.show_theorem("obligations.ok");
    let r_interf = runner
        .verify_project(&interf_proj)
        .expect("Interference + Memory must pass");
    assert_eq!(r_interf.verdict, DualKernelVerdict::Passed);
    r_interf.verify_integrity().unwrap();
    assert_eq!(
        r_interf.tools.antt_sha256,
        contracts_schema::sha256_file(&runner.toolchain().antt_bin).unwrap()
    );
    assert_eq!(
        r_interf.tools.antt_core_sha256,
        contracts_schema::sha256_file(&runner.toolchain().antt_core_bin).unwrap()
    );

    // Confirm we covered all 30 packaged libraries!
    assert_eq!(all_packaged_libraries().len(), 30);
}

#[test]
fn real_dual_kernel_rejects_false_theorem_and_builds_constructive_seplogic_overlay() {
    let Some(toolchain) = discover_or_skip() else {
        return;
    };
    let runner = AnTTRunner::new(toolchain.clone());

    // Negative control: false theorem (`true ≡ false`) MUST fail real `antt check`.
    let mut bad = AnTTProjectInput::new("obligations");
    bad.add_file(
        "src/Lib.antt",
        "from std.Bool use true, false\nfrom std.Path use refl, ◌≡◌\npub false_thm : true ≡ false\nfalse_thm = refl\n",
    );
    bad.show_theorem("obligations.false_thm");
    assert!(matches!(
        runner.verify_project(&bad),
        Err(AnTTError::ElaborationFailed { .. })
    ));

    // Real constructive `seplogic` overlay build against pinned `/opt/rattle/antt/port/seplogic`
    // with ZERO `--allow-axioms` and ZERO `--allow-holes`!
    let tmp = TempDir::new().unwrap();
    let overlay_dir = tmp.path().join("seplogic-overlay");
    let receipt = build_constructive_seplogic_overlay(&toolchain, &overlay_dir)
        .expect("constructive seplogic overlay must pass dual-kernel check with zero axioms");
    assert!(!receipt.allow_axioms_used);
    assert!(!receipt.allow_holes_used);
    assert_eq!(receipt.modules.len(), 3);
    assert!(receipt.overlay_items_checked > 0);
    assert!(receipt.verify_integrity().is_ok());
}
