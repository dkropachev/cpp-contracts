use contracts_antt::{
    all_packaged_libraries, audit_antt_source, build_constructive_seplogic_overlay,
    derive_constructive_iprod, derive_constructive_opt, derive_constructive_pos_share,
    enable_child_subreaper, has_upstream_axiom_modules, inspect_clean_oantt_file,
    inspect_oantt_cache_dir, materialize_constructive_closure, parse_antt_check_output,
    parse_antt_core_output, parse_oantt_bytes, prepare_constructive_caches_with_overlay,
    rattle_module_file, run_command_isolated, stage_packaged_library, validate_no_forbidden_flags,
    validate_verdict_action_graph, verify_constructive_isolation, verify_embedded_manifest,
    AnTTError, AnTTProjectInput, AnTTReceipt, AnTTRunner, AnTTToolchain, AuditViolationKind,
    BackendConfig, BackendPreset, BuildResources, ConstructiveModuleRecord,
    ConstructiveOverlayReceipt, DualKernelVerdict, IsolationVerifyOptions, OverlayCommandCheck,
    PinnedBinaryIdentity,
};
use contracts_schema::{sha256_bytes, sha256_file};
use std::collections::BTreeMap;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use tempfile::TempDir;

fn valid_oantt_bytes(module: &str, axioms: &str, holes: &str, refused: Option<&str>) -> Vec<u8> {
    let body = b"ATB2\x00\x00\x00\x00PAYLOAD";
    let mut header = format!(
        "--@ antt-checked 98\n\
         --@ seal 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n\
         --@ kernel antt-checked-98/0.0.0/test\n\
         --@ module {module}\n\
         --@ library obligations\n\
         --@ declarations 1\n\
         --@ holes {holes}\n\
         --@ axioms {axioms}\n"
    );
    if let Some(r) = refused {
        header.push_str(&format!("--@ refused {r}\n"));
    }
    header.push_str(&format!(
        "--@ digest xxh64:0123456789abcdef\n\
         --@ body {}\n",
        body.len()
    ));
    let mut bytes = header.into_bytes();
    bytes.extend_from_slice(body);
    bytes
}

#[test]
fn packaged_libraries_match_embedded_manifest_and_stage_cleanly() {
    let digests = verify_embedded_manifest().expect("embedded manifest must verify cleanly");
    assert_eq!(digests.len(), 30, "expected all 30 packaged .antt libraries");

    for lib in all_packaged_libraries() {
        assert!(!lib.content.is_empty(), "empty embedded library `{}`", lib.id);
        assert_eq!(
            digests[lib.id],
            sha256_bytes(lib.content.as_bytes()),
            "manifest SHA-256 mismatch for `{}`",
            lib.id
        );
    }

    // Staging verbatim to temp directory preserves exact SHA-256.
    let tmp = TempDir::new().unwrap();
    let dest = tmp.path().join("Scalar.antt");
    let staged_sha = stage_packaged_library("verification/Scalar", &dest).unwrap();
    assert_eq!(staged_sha, digests["verification/Scalar"]);
}

#[test]
fn constructive_auditor_accepts_clean_code_and_rejects_escapes_with_line_column() {
    let clean = "\
-- Comment mentioning postulate axiom hole trust ? Prim.Axiom
{- Nested {- comment with postulate and ? -} still comment -}
from Prim.Native.Nat use ℕ
from std.Path use refl, ◌≡◌
pub ok : (x : ℕ) → x ≡ x
ok x = refl
";
    assert!(audit_antt_source(clean).is_ok());

    let bad = "\
from Prim.Axiom use lem
postulate p : Type 0
axiom a : Type 0
pub h : Type 0
h = ?
pub h2 : Type 0
h2 = {! missing !}
pub t : Type 0
t = trust
pub k : Type 0
k = hole
";
    let diags = audit_antt_source(bad).expect_err("must reject all non-constructive escapes");
    let kinds: Vec<AuditViolationKind> = diags.iter().map(|d| d.kind).collect();
    assert!(kinds.contains(&AuditViolationKind::ClassicalImport));
    assert!(kinds.contains(&AuditViolationKind::Postulate));
    assert!(kinds.contains(&AuditViolationKind::Axiom));
    assert!(kinds.contains(&AuditViolationKind::Hole));
    assert!(kinds.contains(&AuditViolationKind::Trust));

    // Verify exact 1-indexed line & column on first diagnostic (`Prim.Axiom` at line 1, col 6).
    assert_eq!(diags[0].line, 1);
    assert_eq!(diags[0].column, 6);
    assert_eq!(diags[0].token, "Prim.Axiom");

    // `postulate` at line 2, col 1.
    assert_eq!(diags[1].line, 2);
    assert_eq!(diags[1].column, 1);
    assert_eq!(diags[1].token, "postulate");
}

#[test]
fn constructive_seplogic_derivers_strip_classical_blocks_and_fail_on_drift() {
    let iprod = "\
from Prim.Axiom use ac
from seplogic.Ra.Category use UraHom
pub inst_ura : IsUra (IProd A) op (one ε)
inst_ura = refl
mod _ (Iset : IsSet I) where
  pub le_iff : ac
";
    let derived = derive_constructive_iprod(iprod).unwrap();
    assert!(!derived.contains("Prim.Axiom"));
    assert!(!derived.contains("le_iff"));
    assert!(derived.contains("inst_ura"));
    assert!(audit_antt_source(&derived).is_ok());
    assert!(derive_constructive_iprod("pub unrelated : Type 0\n").is_err());

    let opt = "\
from Prim.Axiom use lem
pub keep_me : Type 0
  mod _ (𝓡 : IsRa A ◌·ᴬ◌) where
    bad = lem HasIdem HasIdem-prop
-- (the port's) Lemma 14 as the paper proves it, with no axiom:
pub lemma14 : Type 0
";
    let derived_opt = derive_constructive_opt(opt).unwrap();
    assert!(!derived_opt.contains("Prim.Axiom"));
    assert!(!derived_opt.contains("HasIdem-prop"));
    assert!(derived_opt.contains("lemma14"));
    assert!(audit_antt_source(&derived_opt).is_ok());

    let pos = "\
from Prim.Axiom use lem
pub keep_pos : Type 0
pub le_iff_le : {s t : PosShare} → le op s t ↔ (s.0 ≤ t.0)
le_iff_le = lem (s.0 ≡ t.0)
mod _ {ℓ} {S : Type ℓ} where
  pub clean : Type 0
";
    let derived_pos = derive_constructive_pos_share(pos).unwrap();
    assert!(!derived_pos.contains("Prim.Axiom"));
    assert!(!derived_pos.contains("le_iff_le"));
    assert!(derived_pos.contains("clean"));
    assert!(audit_antt_source(&derived_pos).is_ok());
}

#[test]
fn oantt_inspector_validates_format_magic_length_axioms_holes_and_refused() {
    let good = valid_oantt_bytes("obligations.Scalar", "[]", "[]", None);
    let info = parse_oantt_bytes(&good, Path::new("good.oantt")).unwrap();
    assert_eq!(info.format_version, 98);
    assert_eq!(info.module, "obligations.Scalar");
    assert_eq!(info.axioms.len(), 0);
    assert_eq!(info.holes.len(), 0);
    assert!(info.require_clean(Path::new("good.oantt")).is_ok());

    // Truncated body -> fail closed
    let truncated = &good[..good.len() - 2];
    assert!(matches!(
        parse_oantt_bytes(truncated, Path::new("trunc.oantt")),
        Err(AnTTError::InvalidOantt { .. })
    ));

    // Bad magic -> fail closed
    let mut bad_magic = good.clone();
    let offset = info.body_offset;
    bad_magic[offset..offset + 4].copy_from_slice(b"NOPE");
    assert!(matches!(
        parse_oantt_bytes(&bad_magic, Path::new("bad_magic.oantt")),
        Err(AnTTError::InvalidOantt { .. })
    ));

    // Source-only -> fail closed
    let source_only = b"--@ antt-source-only\n--@ module foo\n";
    assert!(matches!(
        parse_oantt_bytes(source_only, Path::new("src.oantt")),
        Err(AnTTError::InvalidOantt { .. })
    ));

    // Non-zero axioms -> fail closed
    let with_axiom = valid_oantt_bytes("bad.Mod", "[\"Prim.Axiom.lem\"]", "[]", None);
    let info_ax = parse_oantt_bytes(&with_axiom, Path::new("ax.oantt")).unwrap();
    assert!(matches!(
        info_ax.require_clean(Path::new("ax.oantt")),
        Err(AnTTError::OanttHasAxioms { count: 1, .. })
    ));

    // Non-zero holes -> fail closed
    let with_hole = valid_oantt_bytes("bad.Mod", "[]", "[\"hole0\"]", None);
    let info_hole = parse_oantt_bytes(&with_hole, Path::new("hole.oantt")).unwrap();
    assert!(matches!(
        info_hole.require_clean(Path::new("hole.oantt")),
        Err(AnTTError::OanttHasHoles { count: 1, .. })
    ));

    // Refused declaration -> fail closed
    let with_refused = valid_oantt_bytes("bad.Mod", "[]", "[]", Some("[\"bad_thm\"]"));
    let info_ref = parse_oantt_bytes(&with_refused, Path::new("ref.oantt")).unwrap();
    assert!(matches!(
        info_ref.require_clean(Path::new("ref.oantt")),
        Err(AnTTError::OanttHasRefused { count: 1, .. })
    ));

    // Symlink in cache directory -> fail closed
    #[cfg(unix)]
    {
        let tmp = TempDir::new().unwrap();
        let outside = tmp.path().join("outside.oantt");
        fs::write(&outside, &good).unwrap();
        let cache = tmp.path().join("cache");
        fs::create_dir(&cache).unwrap();
        symlink(&outside, cache.join("evil.oantt")).unwrap();
        assert!(inspect_oantt_cache_dir(&cache).is_err());
        assert!(inspect_clean_oantt_file(&cache.join("evil.oantt")).is_err());
    }
}

#[test]
fn parser_rejects_forbidden_flags_and_forged_outputs() {
    for bad_flag in [
        "--allow-axioms",
        "--allow-axioms=Prim.Axiom.lem",
        "--allow-holes",
        "--unproved",
        "--force",
        "--interfaces",
        "--trust",
        "--kernel=new",
    ] {
        assert!(
            matches!(
                validate_no_forbidden_flags(&[bad_flag]),
                Err(AnTTError::ForbiddenFlag { .. })
            ),
            "expected `{bad_flag}` to be rejected"
        );
    }

    // Valid antt check output
    let ok_check = "src/Scalar.antt: 10 declaration(s) admitted, 0 rejected, 0 with holes\nsrc/Lib.antt: 1 declaration(s) admitted, 0 rejected, 0 with holes\n";
    let check_summary = parse_antt_check_output(Some(0), ok_check, "").unwrap();
    assert_eq!(check_summary.modules_checked, 2);
    assert_eq!(check_summary.declarations_admitted, 11);
    assert_eq!(check_summary.declarations_rejected, 0);
    assert_eq!(check_summary.declarations_with_holes, 0);

    // Reject non-zero holes / rejected
    let holes_check = "src/Lib.antt: 1 declaration(s) admitted, 0 rejected, 1 with holes\n";
    assert!(parse_antt_check_output(Some(0), holes_check, "").is_err());
    let rej_check = "src/Lib.antt: 1 declaration(s) admitted, 1 rejected, 0 with holes\n";
    assert!(parse_antt_check_output(Some(0), rej_check, "").is_err());

    // Valid antt-core output
    let ok_core = "\
kernel: new
\"/tmp/cache\": 12 modules checked
kernel: proved
\"/tmp/cache\": 12 modules checked
checked: 1370 items
\"obligations.source_contract\" : ...
-- it rests on 12 other items; axioms: none
passed
";
    let thms = vec!["obligations.source_contract".to_string()];
    let core_summary = parse_antt_core_output(Some(0), ok_core, "", &thms, true).unwrap();
    assert!(core_summary.saw_kernel_new);
    assert!(core_summary.saw_kernel_proved);
    assert!(core_summary.terminal_passed);
    assert_eq!(core_summary.axioms_none_count, 1);

    // Forged outputs MUST fail closed
    let missing_proved = ok_core.replace("kernel: proved\n", "");
    assert!(parse_antt_core_output(Some(0), &missing_proved, "", &thms, true).is_err());

    let missing_new = ok_core.replace("kernel: new\n", "");
    assert!(parse_antt_core_output(Some(0), &missing_new, "", &thms, true).is_err());

    let reversed_order = "\
kernel: proved
kernel: new
checked: 10 items
\"obligations.source_contract\"
-- it rests on 1 other items; axioms: none
passed
";
    assert!(parse_antt_core_output(Some(0), reversed_order, "", &thms, true).is_err());

    let missing_passed = ok_core.replace("passed\n", "");
    assert!(parse_antt_core_output(Some(0), &missing_passed, "", &thms, true).is_err());

    let non_empty_axioms = ok_core.replace("axioms: none", "axioms: Prim.Axiom.lem");
    assert!(parse_antt_core_output(Some(0), &non_empty_axioms, "", &thms, true).is_err());

    let missing_axioms = ok_core.replace("-- it rests on 12 other items; axioms: none\n", "");
    assert!(parse_antt_core_output(Some(0), &missing_axioms, "", &thms, true).is_err());
}

#[cfg(unix)]
fn test_project(tmp: &TempDir) -> (AnTTRunner, AnTTProjectInput) {
    let mock_antt = tmp.path().join("mock-antt");
    let mock_core = tmp.path().join("mock-antt-core");
    let mock_root = tmp.path().join("antt-root");
    fs::create_dir_all(mock_root.join("lib/native")).unwrap();

    // Valid mock `antt` emitting a real-format `.oantt` with ATB2 magic and 0 axioms/holes.
    let antt_script = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo version >> "$0.versions"
  echo "antt 0.0.0 (mock-test)"
  exit 0
fi
echo check >> "$0.calls"
printf -- '--@ antt-checked 98\n--@ module obligations\n--@ axioms []\n--@ holes []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA' > "$ANTT_CACHE_DIR/obligations.oantt"
echo "src/Lib.antt: 1 declaration(s) admitted, 0 rejected, 0 with holes"
exit 0
"#;
    let core_script = r#"#!/bin/sh
echo "kernel: new"
echo "kernel: proved"
echo "checked: 42 items"
echo '"obligations.source_contract" : Type 0'
echo "-- it rests on 1 other items; axioms: none"
echo "passed"
exit 0
"#;
    fs::write(&mock_antt, antt_script).unwrap();
    fs::write(&mock_core, core_script).unwrap();
    fs::set_permissions(&mock_antt, fs::Permissions::from_mode(0o755)).unwrap();
    fs::set_permissions(&mock_core, fs::Permissions::from_mode(0o755)).unwrap();

    let runner = AnTTRunner::new(AnTTToolchain::explicit(mock_antt, mock_core, mock_root));

    let mut input = AnTTProjectInput::new("obligations");
    input.add_file(
        "src/Lib.antt",
        "from std.Path use refl, ◌≡◌\npub source_contract : 0 ≡ 0\nsource_contract = refl\n",
    );
    input.show_theorem("obligations.source_contract");
    (runner, input)
}

#[cfg(unix)]
#[test]
fn project_cache_shares_only_identical_successes_within_one_run() {
    let tmp = TempDir::new().unwrap();
    let (runner, input) = test_project(&tmp);
    let checks = || {
        fs::read_to_string(tmp.path().join("mock-antt.calls"))
            .unwrap()
            .lines()
            .count()
    };
    let shared = runner.clone().with_project_cache();
    std::thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                shared
                    .verify_project(&input)
                    .unwrap()
                    .verify_integrity()
                    .unwrap()
            });
        }
    });
    assert_eq!(checks(), 1);

    let mut changed = input.clone();
    changed.files.get_mut("src/Lib.antt").unwrap().push('\n');
    shared.verify_project(&changed).unwrap();
    assert_eq!(checks(), 2);

    let mut missing = input.clone();
    missing.show_theorem("obligations.missing");
    for _ in 0..2 {
        assert!(shared.verify_project(&missing).is_err());
    }
    assert_eq!(checks(), 4);

    let mut mounted = input.clone();
    mounted
        .extra_mounts
        .insert("extra".into(), tmp.path().into());
    for _ in 0..2 {
        shared.verify_project(&mounted).unwrap();
    }
    assert_eq!(checks(), 6);

    runner
        .clone()
        .with_project_cache()
        .verify_project(&input)
        .unwrap();
    runner.verify_project(&input).unwrap();
    runner.verify_project(&input).unwrap();
    assert_eq!(checks(), 9);
    // Every actual check, including failures, runs its own version probe.
    let versions = fs::read_to_string(tmp.path().join("mock-antt.versions")).unwrap();
    assert_eq!(versions.lines().count(), checks());
}

#[cfg(unix)]
#[test]
fn cached_binary_probes_retry_errors_and_reject_tool_replacement() {
    let tmp = TempDir::new().unwrap();
    let (runner, mut input) = test_project(&tmp);
    let shared = runner.clone().with_project_cache();
    let core = &runner.toolchain().antt_core_bin;
    let saved = tmp.path().join("saved-core");
    fs::rename(core, &saved).unwrap();
    assert!(matches!(
        shared.verify_project(&input),
        Err(AnTTError::Schema(_))
    ));
    fs::rename(&saved, core).unwrap();
    let original = shared.verify_project(&input).unwrap();

    input.files.get_mut("src/Lib.antt").unwrap().push('\n');
    fs::rename(core, &saved).unwrap();
    symlink(&saved, core).unwrap();
    assert!(matches!(
        shared.verify_project(&input),
        Err(AnTTError::Schema(_))
    ));
    fs::remove_file(core).unwrap();
    fs::copy(&saved, core).unwrap();
    fs::write(core, fs::read_to_string(core).unwrap().replace("42", "43")).unwrap();
    assert!(matches!(
        shared.verify_project(&input),
        Err(AnTTError::Toolchain(reason)) if reason.contains("executable changed")
    ));

    let expected = sha256_file(core).unwrap();
    assert_ne!(expected, original.tools.antt_core_sha256);
    let digest = |runner: &AnTTRunner, input: &AnTTProjectInput| {
        runner.verify_project(input).unwrap().tools.antt_core_sha256
    };
    assert_eq!(
        digest(&shared.clone().with_project_cache(), &input),
        expected
    );
    assert_eq!(digest(&runner, &input), expected);
    input.extra_mounts.insert("extra".into(), tmp.path().into());
    assert_eq!(digest(&shared, &input), expected);
}

#[cfg(unix)]
#[test]
fn cached_check_rejects_edits_during_verification() {
    let tmp = TempDir::new().unwrap();
    let (runner, input) = test_project(&tmp);
    let core = &runner.toolchain().antt_core_bin;
    let script = fs::read_to_string(core).unwrap();
    fs::write(
        core,
        script.replace("exit 0", "echo '# changed' >> \"$0\"\nexit 0"),
    )
    .unwrap();
    let shared = runner.with_project_cache();
    for _ in 0..2 {
        assert!(matches!(
            shared.verify_project(&input),
            Err(AnTTError::Toolchain(reason)) if reason.contains("executable changed")
        ));
    }
}

#[cfg(unix)]
#[test]
fn runner_end_to_end_with_mock_tools_and_adversarial_rejection() {
    let tmp = TempDir::new().unwrap();
    let (runner, input) = test_project(&tmp);

    let receipt = runner.verify_project(&input).unwrap();
    assert_eq!(receipt.verdict, DualKernelVerdict::Passed);
    assert!(!receipt.allow_axioms_used);
    assert!(!receipt.allow_holes_used);
    assert!(receipt.verify_integrity().is_ok());

    // Tampering with receipt fails integrity verification.
    let mut tampered = receipt.clone();
    tampered.allow_axioms_used = true;
    assert!(tampered.verify_integrity().is_err());

    let mut stale = receipt.clone();
    stale.tools.antt_version.push_str(" changed");
    assert!(matches!(
        stale.verify_integrity(),
        Err(AnTTError::ReceiptIntegrity(reason)) if reason.contains("receipt_sha256 mismatch")
    ));

    // Axiom-injected source is blocked BEFORE running mock binaries!
    let mut bad_input = AnTTProjectInput::new("obligations");
    bad_input.add_file("src/Lib.antt", "postulate cheat : Type 0\n");
    bad_input.show_theorem("obligations.cheat");
    assert!(matches!(
        runner.verify_project(&bad_input),
        Err(AnTTError::ConstructiveAuditFailed { .. })
    ));

    // Mock `antt-core` missing `kernel: proved` -> fail closed!
    let forged_core = tmp.path().join("forged-core");
    fs::write(
        &forged_core,
        "#!/bin/sh\necho 'kernel: new'\necho 'checked: 1 items'\necho '\"obligations.source_contract\"'\necho '-- axioms: none'\necho 'passed'\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&forged_core, fs::Permissions::from_mode(0o755)).unwrap();
    let mut toolchain = runner.toolchain().clone();
    toolchain.antt_core_bin = forged_core;
    let bad_runner = AnTTRunner::new(toolchain);
    assert!(matches!(
        bad_runner.verify_project(&input),
        Err(AnTTError::DualKernelFailed { .. })
    ));
}

#[test]
fn review1_adversarial_oantt_duplicate_headers_whitespace_digits_and_module_traversal() {
    // 1. Duplicate `--@ axioms` trying to overwrite a real axiom list with `[]`.
    let dup_axioms = b"--@ antt-checked 98\n--@ module obligations.Mod\n--@ axioms [\"Prim.Axiom.lem\"]\n--@ axioms []\n--@ holes []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA";
    assert!(matches!(
        parse_oantt_bytes(dup_axioms, Path::new("dup_ax.oantt")),
        Err(AnTTError::InvalidOantt { .. })
    ));

    // 2. Duplicate `--@ holes`, `--@ module`, `--@ refused`, `--@ antt-checked`, `--@ digest`.
    let dup_holes = b"--@ antt-checked 98\n--@ module obligations.Mod\n--@ axioms []\n--@ holes [\"?0\"]\n--@ holes []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA";
    assert!(parse_oantt_bytes(dup_holes, Path::new("dup_h.oantt")).is_err());

    let dup_mod = b"--@ antt-checked 98\n--@ module a\n--@ module b\n--@ axioms []\n--@ holes []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA";
    assert!(parse_oantt_bytes(dup_mod, Path::new("dup_m.oantt")).is_err());

    let dup_refused = b"--@ antt-checked 98\n--@ module a\n--@ axioms []\n--@ holes []\n--@ refused [\"x\"]\n--@ refused []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA";
    assert!(parse_oantt_bytes(dup_refused, Path::new("dup_r.oantt")).is_err());

    // 3. Leading space/tab in header key smuggled into wildcard branch.
    let tab_key = b"--@ antt-checked 98\n--@ \taxioms [\"Prim.Axiom.lem\"]\n--@ axioms []\n--@ holes []\n--@ module a\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA";
    assert!(parse_oantt_bytes(tab_key, Path::new("tab.oantt")).is_err());

    // 4. Leading `+` on integer header fields rejected.
    let plus_ver = b"--@ antt-checked +98\n--@ module a\n--@ axioms []\n--@ holes []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA";
    assert!(parse_oantt_bytes(plus_ver, Path::new("plus_v.oantt")).is_err());
    let plus_body = b"--@ antt-checked 98\n--@ module a\n--@ axioms []\n--@ holes []\n--@ digest xxh64:abcd\n--@ body +8\nATB2DATA";
    assert!(parse_oantt_bytes(plus_body, Path::new("plus_b.oantt")).is_err());

    // 5. Path traversal in `--@ module` rejected.
    for bad_mod in ["../evil", "a/b", "a\\b", "a..b", "a b"] {
        let raw = format!(
            "--@ antt-checked 98\n--@ module {bad_mod}\n--@ axioms []\n--@ holes []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA"
        );
        assert!(
            parse_oantt_bytes(raw.as_bytes(), Path::new("trav.oantt")).is_err(),
            "expected unsafe module `{bad_mod}` to fail closed"
        );
    }

    // 6. `materialize_constructive_closure` rejects invalid/incomplete overlay receipt.
    let tmp = TempDir::new().unwrap();
    let bad_sha = sha256_bytes(b"bad");
    let bad_check = OverlayCommandCheck {
        status: "checked".to_string(),
        exit_code: 0,
        command: vec!["antt".to_string(), "check".to_string(), "src".to_string()],
        log_path: tmp.path().join("bad.log"),
        log_sha256: bad_sha.clone(),
    };
    let bad_overlay = ConstructiveOverlayReceipt {
        schema_version: 1,
        kind: "constructive-seplogic-overlay".to_string(),
        allow_axioms_used: false,
        allow_holes_used: false,
        antt_root: tmp.path().to_path_buf(),
        upstream_project_file: tmp.path().join("antt-project.json"),
        upstream_project_sha256: bad_sha.clone(),
        derived_project_file: tmp.path().join("derived-antt-project.json"),
        derived_project_sha256: bad_sha.clone(),
        overlay_cache_dir: tmp.path().to_path_buf(),
        modules: BTreeMap::new(),
        elaboration_check: bad_check.clone(),
        overlay_kernel_check: bad_check,
        overlay_items_checked: 0,
        fingerprint: bad_sha,
    };
    assert!(bad_overlay.verify_integrity().is_err());
    assert!(materialize_constructive_closure(
        tmp.path(),
        &bad_overlay,
        &["a".to_string()],
        &tmp.path().join("out"),
    )
    .is_err());
}

#[test]
fn review1_adversarial_parser_two_token_kernel_trailing_text_and_theorem_binding() {
    // 1. Two-token `--kernel` bypasses rejected; only single `--kernel both` allowed.
    assert!(validate_no_forbidden_flags(&["--kernel", "both"]).is_ok());
    assert!(validate_no_forbidden_flags(&["--kernel", "new"]).is_err());
    assert!(validate_no_forbidden_flags(&["--kernel", "proved"]).is_err());
    assert!(validate_no_forbidden_flags(&["--kernel"]).is_err());
    assert!(validate_no_forbidden_flags(&["--kernel", "both", "--kernel", "both"]).is_err());
    assert!(validate_no_forbidden_flags(&["--kernel=both"]).is_err());

    // 2. Unexpected trailing text on `antt check` summary line rejected.
    let trailing = "src/Lib.antt: 1 declaration(s) admitted, 0 rejected, 0 with holes; unexpected\n";
    assert!(parse_antt_check_output(Some(0), trailing, "").is_err());

    // 3. `parse_antt_core_output` rejects `not checked: 1 files`, duplicate phases, and unbound theorem witness.
    let thms = vec!["obligations.a".to_string(), "obligations.b".to_string()];

    let unchecked_files = "\
kernel: new
\"/tmp/c\": 1 modules checked; not checked: 1 files with statements alone, 0 second files with the same items
kernel: proved
\"/tmp/c\": 1 modules checked; not checked: 0 files with statements alone, 0 second files with the same items
checked: 10 items
\"obligations.a\" : Type 0
-- it rests on 1 other items; axioms: none
\"obligations.b\" : Type 0
-- it rests on 1 other items; axioms: none
passed
";
    assert!(parse_antt_core_output(Some(0), unchecked_files, "", &thms, true).is_err());

    // Duplicate `kernel: new` rejected.
    let dup_new = "\
kernel: new
kernel: new
kernel: proved
checked: 10 items
\"obligations.a\" : Type 0
-- it rests on 1 other items; axioms: none
passed
";
    assert!(parse_antt_core_output(Some(0), dup_new, "", &["obligations.a".into()], true).is_err());

    // `obligations.a` has NO paired `axioms: none` inside its own block (only `obligations.b` does!).
    let stolen_witness = "\
kernel: new
kernel: proved
checked: 10 items
\"obligations.a\" : Type 0
\"obligations.b\" : Type 0
-- it rests on 1 other items; axioms: none
-- it rests on 2 other items; axioms: none
passed
";
    assert!(parse_antt_core_output(Some(0), stolen_witness, "", &thms, true).is_err());

    // Theorem printed BEFORE `checked:` rejected.
    let pre_checked_thm = "\
kernel: new
\"obligations.a\" : Type 0
-- it rests on 1 other items; axioms: none
kernel: proved
checked: 10 items
passed
";
    assert!(parse_antt_core_output(Some(0), pre_checked_thm, "", &["obligations.a".into()], true).is_err());
}

#[test]
fn review1_adversarial_auditor_unterminated_tokens_qualified_keywords_and_receipt_wire_deser() {
    // 1. Unterminated string before newline and at EOF.
    assert!(audit_antt_source("pub s : String\ns = \"unterminated\npub x : Nat\n").is_err());
    assert!(audit_antt_source("pub s = \"eof").is_err());
    // Escaped newline inside string.
    assert!(audit_antt_source("pub s = \"line1\\\nline2\"\n").is_err());
    // Unterminated block comment at EOF.
    assert!(audit_antt_source("{- never closed\npostulate hidden\n").is_err());
    // Qualified forbidden keywords across dotted segments.
    for bad in [
        "Foo.postulate",
        "Bar.axiom",
        "Baz.hole",
        "Qux.trust",
        "Wrap.Prim.Axiom.lem",
        "Pkg.reals-classical.X",
    ] {
        assert!(
            audit_antt_source(bad).is_err(),
            "expected qualified escape `{bad}` to be rejected"
        );
    }

    // 2. Wire deserialization of `AnTTReceipt` rejects `allow_axioms_used: true` or `allow_holes_used: true`.
    let sha = sha256_bytes(b"x");
    let raw_json = serde_json::json!({
        "schema_version": 1,
        "kind": "antt-dual-kernel-receipt",
        "project_name": "obligations",
        "allow_axioms_used": true,
        "allow_holes_used": false,
        "native_extensions": ["nat"],
        "input_digests": {},
        "library_digests": {},
        "oantt_digests": {},
        "tools": {
            "antt_version": "0.0.0",
            "antt_sha256": sha,
            "antt_core_sha256": sha
        },
        "elaboration": {
            "exit_code": 0,
            "modules_checked": 1,
            "declarations_admitted": 1,
            "declarations_rejected": 0,
            "declarations_with_holes": 0,
            "modules": [{"path": "src/Lib.antt", "admitted": 1, "rejected": 0, "with_holes": 0}]
        },
        "dual_kernel": {
            "exit_code": 0,
            "saw_kernel_new": true,
            "saw_kernel_proved": true,
            "items_checked": 1,
            "shown_theorems": [],
            "axioms_none_count": 0,
            "terminal_passed": true
        },
        "verdict": "passed",
        "receipt_sha256": sha
    });
    assert!(serde_json::from_value::<AnTTReceipt>(raw_json.clone()).is_err());
    let mut holes_json = raw_json.clone();
    holes_json["allow_axioms_used"] = serde_json::json!(false);
    holes_json["allow_holes_used"] = serde_json::json!(true);
    assert!(serde_json::from_value::<AnTTReceipt>(holes_json).is_err());

    // 3. `AnTTReceipt::verify_integrity()` rejects `items_checked: 0` or empty `modules` even with valid SHA.
    let mut zero_items = raw_json;
    zero_items["allow_axioms_used"] = serde_json::json!(false);
    zero_items["dual_kernel"]["items_checked"] = serde_json::json!(0);
    let mut parsed: AnTTReceipt = serde_json::from_value(zero_items).unwrap();
    parsed.receipt_sha256 = parsed.compute_sha256().unwrap();
    assert!(parsed.verify_integrity().is_err());

    // 4. `ConstructiveOverlayReceipt::verify_integrity()` rejects missing modules even with recomputed fingerprint.
    let dummy_check = OverlayCommandCheck {
        status: "checked".to_string(),
        exit_code: 0,
        command: vec!["antt".to_string(), "check".to_string(), "src".to_string()],
        log_path: PathBuf::from("/tmp/x/log"),
        log_sha256: sha.clone(),
    };
    let mut partial = ConstructiveOverlayReceipt {
        schema_version: 1,
        kind: "constructive-seplogic-overlay".to_string(),
        allow_axioms_used: false,
        allow_holes_used: false,
        antt_root: PathBuf::from("/tmp/antt"),
        upstream_project_file: PathBuf::from("/tmp/antt/port/seplogic/antt-project.json"),
        upstream_project_sha256: sha.clone(),
        derived_project_file: PathBuf::from("/tmp/x/seplogic-src/antt-project.json"),
        derived_project_sha256: sha.clone(),
        overlay_cache_dir: PathBuf::from("/tmp/x"),
        modules: BTreeMap::from([(
            "seplogic.Ra.IProd".to_string(),
            ConstructiveModuleRecord {
                module_name: "seplogic.Ra.IProd".to_string(),
                relative_path: "src/Ra/IProd.antt".to_string(),
                upstream_file: PathBuf::from("/tmp/antt/port/seplogic/src/Ra/IProd.antt"),
                upstream_sha256: sha.clone(),
                derived_file: PathBuf::from("/tmp/x/seplogic-src/src/Ra/IProd.antt"),
                derived_sha256: sha.clone(),
                oantt_path: PathBuf::from("/tmp/x/seplogic.Ra.IProd.oantt"),
                oantt_sha256: sha.clone(),
                oantt_digest: "xxh64:0".to_string(),
                axiom: "Prim.Axiom.ac".to_string(),
                omitted_items: vec!["seplogic.Ra.IProd.le_iff".to_string()],
            },
        )]),
        elaboration_check: dummy_check.clone(),
        overlay_kernel_check: dummy_check,
        overlay_items_checked: 10,
        fingerprint: String::new(),
    };
    partial.fingerprint = partial.compute_fingerprint().unwrap();
    assert!(partial.verify_integrity().is_err());
}

#[cfg(unix)]
#[test]
fn review1_runner_rejects_reserved_mounts_bad_theorems_unknown_libs_and_strips_antt_env() {
    let tmp = TempDir::new().unwrap();
    let mock_antt = tmp.path().join("mock-antt");
    let mock_core = tmp.path().join("mock-antt-core");
    let mock_root = tmp.path().join("antt-root");
    fs::create_dir_all(mock_root.join("lib/native")).unwrap();

    // Mock `antt` fails if `ANTT_POISON` leaked into child environment!
    let antt_script = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "antt 0.0.0 (env-test)"
  exit 0
fi
if [ -n "${ANTT_POISON:-}" ]; then
  echo "ANTT_POISON leaked!" >&2
  exit 99
fi
printf -- '--@ antt-checked 98\n--@ module obligations\n--@ axioms []\n--@ holes []\n--@ digest xxh64:abcd\n--@ body 8\nATB2DATA' > "$ANTT_CACHE_DIR/obligations.oantt"
echo "src/Lib.antt: 1 declaration(s) admitted, 0 rejected, 0 with holes"
exit 0
"#;
    let core_script = r#"#!/bin/sh
echo "kernel: new"
echo "kernel: proved"
echo "checked: 5 items"
echo '"obligations.ok" : Type 0'
echo "-- it rests on 1 other items; axioms: none"
echo "passed"
exit 0
"#;
    fs::write(&mock_antt, antt_script).unwrap();
    fs::write(&mock_core, core_script).unwrap();
    fs::set_permissions(&mock_antt, fs::Permissions::from_mode(0o755)).unwrap();
    fs::set_permissions(&mock_core, fs::Permissions::from_mode(0o755)).unwrap();

    let runner = AnTTRunner::new(AnTTToolchain::explicit(
        mock_antt,
        mock_core,
        mock_root.clone(),
    ));

    // Reserved extra mount (`std`) rejected.
    let mut reserved_std = AnTTProjectInput::new("obligations");
    reserved_std.add_file("src/Lib.antt", "pub ok : Type 0\n");
    reserved_std
        .extra_mounts
        .insert("std".to_string(), mock_root.clone());
    assert!(runner.verify_project(&reserved_std).is_err());

    // Symlinked extra mount rejected.
    let sym_mount = tmp.path().join("sym-mount");
    symlink(&mock_root, &sym_mount).unwrap();
    let mut bad_mount = AnTTProjectInput::new("obligations");
    bad_mount.add_file("src/Lib.antt", "pub ok : Type 0\n");
    bad_mount
        .extra_mounts
        .insert("custom".to_string(), sym_mount);
    assert!(runner.verify_project(&bad_mount).is_err());

    // Option-injected `shown_theorems` rejected.
    let mut bad_thm = AnTTProjectInput::new("obligations");
    bad_thm.add_file("src/Lib.antt", "pub ok : Type 0\n");
    bad_thm.show_theorem("--allow-axioms");
    assert!(runner.verify_project(&bad_thm).is_err());

    // Unknown `packaged_libraries` entry fails closed.
    let mut bad_lib = AnTTProjectInput::new("obligations");
    bad_lib.add_file("src/Lib.antt", "pub ok : Type 0\n");
    bad_lib
        .packaged_libraries
        .push("nonexistent/Lib".to_string());
    assert!(matches!(
        runner.verify_project(&bad_lib),
        Err(AnTTError::LibraryError(_))
    ));

    // Inherited `ANTT_*` env vars are stripped before spawning `antt` / `antt-core`.
    std::env::set_var("ANTT_POISON", "should-be-stripped");
    let mut clean_input = AnTTProjectInput::new("obligations");
    clean_input.add_file("src/Lib.antt", "pub ok : Type 0\n");
    clean_input.show_theorem("obligations.ok");
    let stripped_res = runner.verify_project(&clean_input);
    std::env::remove_var("ANTT_POISON");
    assert!(
        stripped_res.is_ok(),
        "expected inherited ANTT_POISON to be stripped, got: {stripped_res:?}"
    );
}

fn oantt_with_deps(module: &str, imports: &[&str], saw: &[&str], is_part: bool) -> Vec<u8> {
    let body = b"ATB2\x00\x00\x00\x00PAYLOAD";
    let mut header = format!(
        "--@ antt-checked 98\n\
         --@ seal 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n\
         --@ kernel antt-checked-98/0.0.0/test\n\
         --@ module {module}\n"
    );
    if is_part {
        header.push_str("--@ part 1\n");
    }
    for imp in imports {
        header.push_str(&format!("--@ import {imp} xxh64:1111111111111111\n"));
    }
    for s in saw {
        header.push_str(&format!("--@ saw {s} xxh64:2222222222222222\n"));
    }
    header.push_str(&format!(
        "--@ library obligations\n\
         --@ declarations 1\n\
         --@ holes []\n\
         --@ axioms []\n\
         --@ digest xxh64:0123456789abcdef\n\
         --@ body {}\n",
        body.len()
    ));
    let mut bytes = header.into_bytes();
    bytes.extend_from_slice(body);
    bytes
}

#[test]
fn issue321_build_resources_and_backend_config_validation() {
    let def = BuildResources::default();
    assert_eq!(def.jobs, 2);
    assert_eq!(def.memory_mb, 12_000);
    assert_eq!(
        def.bazel_args().unwrap(),
        vec!["--jobs=2", "--local_resources=memory=12000"]
    );
    assert!(BuildResources::new(0, 12_000).is_err());
    assert!(BuildResources::new(257, 12_000).is_err());
    assert!(BuildResources::new(2, 127).is_err());
    assert!(BuildResources::new(2, 1_048_577).is_err());
    assert!(BuildResources::new(1, 128).is_ok());
    assert!(BuildResources::new(256, 1_048_576).is_ok());

    // BackendConfig rejects whole_program under Dev.
    assert!(BackendConfig::new(BackendPreset::Dev, true, false).is_err());
    let dev = BackendConfig::new(BackendPreset::Dev, false, false).unwrap();
    let dev_id = dev.identity().unwrap();
    assert_eq!(dev_id.passes, "pinned-rattle-dev-preset");
    assert_eq!(dev_id.fingerprint.len(), 64);
    assert!(dev
        .rattle_build_file()
        .unwrap()
        .contains("o3 = False, whole_program = False, fallback = False"));

    let o3 = BackendConfig::new(BackendPreset::O3, true, true).unwrap();
    let o3_id = o3.identity().unwrap();
    assert_ne!(dev_id.fingerprint, o3_id.fingerprint);
    assert!(o3
        .rattle_build_file()
        .unwrap()
        .contains("o3 = True, whole_program = True, fallback = True"));

    let tmp = TempDir::new().unwrap();
    let rattle_dir = tmp.path().join("rattle");
    fs::create_dir(&rattle_dir).unwrap();
    let module_text = rattle_module_file(&rattle_dir).unwrap();
    assert!(module_text.contains("bazel_dep(name = \"rattle\")"));
    assert!(module_text.contains("local_path_override(module_name = \"rattle\""));

    #[cfg(unix)]
    {
        let sym = tmp.path().join("rattle-sym");
        symlink(&rattle_dir, &sym).unwrap();
        assert!(rattle_module_file(&sym).is_err());
    }
}

#[test]
fn issue321_validate_verdict_action_graph_positive_and_adversarial() {
    let tmp = TempDir::new().unwrap();
    let pkg = sha256_bytes(b"binding-1");
    let cfg = BackendConfig::new(BackendPreset::O3, true, false).unwrap();

    let make_graph = |args: Vec<&str>, no_cache: bool, extra_verdict: bool| -> PathBuf {
        let exec_info = if no_cache {
            serde_json::json!([{"key": "no-cache", "value": ""}])
        } else {
            serde_json::json!([])
        };
        let mut actions = vec![
            serde_json::json!({
                "targetId": 1,
                "mnemonic": "RattleCompile",
                "executionInfo": exec_info,
                "arguments": ["rattle", "compile"]
            }),
            serde_json::json!({
                "targetId": 1,
                "mnemonic": "RattleVerdict",
                "executionInfo": exec_info,
                "arguments": args,
                "configurationId": 7,
                "actionKey": "ak-1"
            }),
        ];
        if extra_verdict {
            actions.push(actions[1].clone());
        }
        let g = serde_json::json!({
            "targets": [{"id": 1, "label": format!("//{pkg}:checked")}],
            "actions": actions
        });
        let p = tmp.path().join("aquery.json");
        fs::write(&p, serde_json::to_string_pretty(&g).unwrap()).unwrap();
        p
    };

    let out_arg = format!("bazel-out/k8-fastbuild/bin/{pkg}/checked.verdict");
    let good = make_graph(
        vec![
            "rattle",
            "verdict",
            "-O3",
            "--whole-program",
            "--no-fallback",
            "--output",
            &out_arg,
        ],
        true,
        false,
    );
    let summary = validate_verdict_action_graph(&good, &cfg, &pkg, true).unwrap();
    assert_eq!(summary.target, format!("//{pkg}:checked"));
    assert_eq!(summary.output, out_arg);

    // Reject invalid package hash.
    assert!(validate_verdict_action_graph(&good, &cfg, "not-a-hex-digest", true).is_err());

    // Reject missing `no-cache` when required.
    let cached = make_graph(
        vec![
            "rattle",
            "verdict",
            "-O3",
            "--whole-program",
            "--no-fallback",
            "--output",
            &out_arg,
        ],
        false,
        false,
    );
    assert!(validate_verdict_action_graph(&cached, &cfg, &pkg, true).is_err());
    assert!(validate_verdict_action_graph(&cached, &cfg, &pkg, false).is_ok());

    // Reject duplicate RattleVerdict actions.
    let dup = make_graph(
        vec![
            "rattle",
            "verdict",
            "-O3",
            "--whole-program",
            "--no-fallback",
            "--output",
            &out_arg,
        ],
        true,
        true,
    );
    assert!(validate_verdict_action_graph(&dup, &cfg, &pkg, true).is_err());

    // Reject forbidden weakening flags.
    for bad_flag in [
        "--unproved",
        "--axiom",
        "--axiom=lem",
        "--baseline=x86",
        "--mir",
    ] {
        let g = make_graph(
            vec![
                "rattle",
                "verdict",
                "-O3",
                "--whole-program",
                "--no-fallback",
                bad_flag,
                "--output",
                &out_arg,
            ],
            true,
            false,
        );
        assert!(
            validate_verdict_action_graph(&g, &cfg, &pkg, true).is_err(),
            "expected `{bad_flag}` to be rejected"
        );
    }

    // Reject option mismatch (e.g. missing --no-fallback when fallback == false).
    let mismatch = make_graph(
        vec!["rattle", "verdict", "-O3", "--whole-program", "--output", &out_arg],
        true,
        false,
    );
    assert!(validate_verdict_action_graph(&mismatch, &cfg, &pkg, true).is_err());

    // Reject wrong output path.
    let wrong_out = make_graph(
        vec![
            "rattle",
            "verdict",
            "-O3",
            "--whole-program",
            "--no-fallback",
            "--output",
            "/tmp/checked.verdict",
        ],
        true,
        false,
    );
    assert!(validate_verdict_action_graph(&wrong_out, &cfg, &pkg, true).is_err());
}

#[cfg(unix)]
#[test]
fn issue321_isolated_process_group_kills_grandchild_on_timeout() {
    enable_child_subreaper().expect("subreaper setup must succeed on Linux");
    let tmp = TempDir::new().unwrap();
    let pid_file = tmp.path().join("grandchild.pid");
    let script = tmp.path().join("spawn_grandchild.sh");
    fs::write(
        &script,
        format!(
            "#!/bin/sh\nsleep 30 &\necho $! > {}\nwait\n",
            pid_file.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();

    let out = run_command_isolated(
        &script,
        &[],
        tmp.path(),
        &[],
        true,
        std::time::Duration::from_millis(250),
    )
    .unwrap();
    assert!(out.timed_out, "expected isolated command to time out");

    // Verify the spawned grandchild in the same process group was also killed.
    // Because `enable_child_subreaper()` reparents killed descendants to this
    // process, reap `gc_pid` specifically (never `-1` under parallel tests)
    // before checking liveness.
    if let Ok(pid_text) = fs::read_to_string(&pid_file) {
        if let Ok(gc_pid) = pid_text.trim().parse::<libc::pid_t>() {
            let mut killed = false;
            for _ in 0..20 {
                let mut status: libc::c_int = 0;
                let waited = unsafe { libc::waitpid(gc_pid, &mut status, libc::WNOHANG) };
                if waited == gc_pid || unsafe { libc::kill(gc_pid, 0) } != 0 {
                    killed = true;
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
            assert!(
                killed,
                "grandchild pid {gc_pid} survived process-group SIGKILL"
            );
        }
    }
}

#[test]
fn issue321_has_upstream_axiom_modules_and_symlink_rejection() {
    let tmp = TempDir::new().unwrap();
    let c1 = tmp.path().join("c1");
    fs::create_dir_all(c1.join("records")).unwrap();
    fs::write(
        c1.join("std.Bool.oantt"),
        oantt_with_deps("std.Bool", &[], &[], false),
    )
    .unwrap();
    // Module inside `records/` is ignored.
    fs::write(
        c1.join("records").join("seplogic.Ra.IProd.oantt"),
        oantt_with_deps("seplogic.Ra.IProd", &[], &[], false),
    )
    .unwrap();
    assert!(!has_upstream_axiom_modules(tmp.path(), &[PathBuf::from("c1")]).unwrap());
    assert!(!has_upstream_axiom_modules(tmp.path(), &[PathBuf::from("nonexistent")]).unwrap());

    // Detecting by renamed filename via `seplogic.*` header inspection.
    fs::write(
        c1.join("seplogic.alias.oantt"),
        oantt_with_deps("seplogic.Ra.Constructions.Opt", &[], &[], false),
    )
    .unwrap();
    assert!(has_upstream_axiom_modules(tmp.path(), &[PathBuf::from("c1")]).unwrap());

    #[cfg(unix)]
    {
        let sym_cache = tmp.path().join("sym-cache");
        symlink(&c1, &sym_cache).unwrap();
        assert!(has_upstream_axiom_modules(tmp.path(), &[PathBuf::from("sym-cache")]).is_err());

        let c2 = tmp.path().join("c2");
        fs::create_dir_all(&c2).unwrap();
        symlink(tmp.path(), c2.join("records")).unwrap();
        assert!(has_upstream_axiom_modules(tmp.path(), &[PathBuf::from("c2")]).is_err());
    }
}

#[cfg(unix)]
#[test]
fn issue321_multi_cache_isolation_and_full_on_disk_verification_and_tamper_controls() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path().join("workspace");
    let antt_root = tmp.path().join("antt-root");
    fs::create_dir_all(antt_root.join("lib")).unwrap();
    fs::create_dir_all(antt_root.join("port/collections")).unwrap();
    fs::create_dir_all(antt_root.join("port/seplogic/src/Ra/Constructions")).unwrap();
    fs::create_dir_all(antt_root.join("port/seplogic/src/Ra/Share/Defs")).unwrap();

    // Populate pinned `antt_root/lib` & upstream `port/seplogic` with exact derivation markers.
    let lib_bool = antt_root.join("lib/Bool.antt");
    fs::write(&lib_bool, "pub Bool : Type 0\n").unwrap();
    let expected_lib = BTreeMap::from([(
        "lib/Bool.antt".to_string(),
        sha256_file(&lib_bool).unwrap(),
    )]);

    fs::write(
        antt_root.join("port/seplogic/antt-project.json"),
        r#"{"name": "seplogic", "axioms": ["Prim.Axiom.ac", "Prim.Axiom.lem"]}"#,
    )
    .unwrap();
    let iprod_src = "\
from Prim.Axiom use ac
from std.Path use refl
pub inst_ura : IsUra (IProd A) op (one ε)
inst_ura = refl
mod _ (Iset : IsSet I) where
  pub le_iff = ac
";
    let opt_src = "\
from Prim.Axiom use lem
pub opt_ok : Type 0
  mod _ (𝓡 : IsRa A ◌·ᴬ◌) where
    pub bad = lem HasIdem HasIdem-prop
-- (the port's) Lemma 14 as the paper proves it, with no axiom:
pub opt_lemma14 : Type 0
";
    let pos_share_src = "\
from Prim.Axiom use lem
pub pos_ok : Type 0
pub le_iff_le : {s t : PosShare} → le op s t ↔ (s.0 ≤ t.0)
le_iff_le = lem (s.0 ≡ t.0)
mod _ {ℓ} {S : Type ℓ}
  pub after_ok : Type 0
";
    let iprod_up = antt_root.join("port/seplogic/src/Ra/IProd.antt");
    let opt_up = antt_root.join("port/seplogic/src/Ra/Constructions/Opt.antt");
    let pos_up = antt_root.join("port/seplogic/src/Ra/Share/Defs/PosShare.antt");
    fs::write(&iprod_up, iprod_src).unwrap();
    fs::write(&opt_up, opt_src).unwrap();
    fs::write(&pos_up, pos_share_src).unwrap();

    // Mock `antt` and `antt-core` binaries producing clean overlay `.oantt` files.
    let mock_antt = tmp.path().join("mock-antt");
    let mock_core = tmp.path().join("mock-antt-core");
    let iprod_oantt_b = oantt_with_deps("seplogic.Ra.IProd", &["nested.Helper"], &[], false);
    let opt_oantt_b = oantt_with_deps("seplogic.Ra.Constructions.Opt", &[], &[], false);
    let pos_oantt_b = oantt_with_deps("seplogic.Ra.Share.Defs.PosShare", &[], &[], false);
    let fixtures_dir = tmp.path().join("mock-oantt");
    fs::create_dir_all(&fixtures_dir).unwrap();
    fs::write(fixtures_dir.join("seplogic.Ra.IProd.oantt"), &iprod_oantt_b).unwrap();
    fs::write(
        fixtures_dir.join("seplogic.Ra.Constructions.Opt.oantt"),
        &opt_oantt_b,
    )
    .unwrap();
    fs::write(
        fixtures_dir.join("seplogic.Ra.Share.Defs.PosShare.oantt"),
        &pos_oantt_b,
    )
    .unwrap();

    fs::write(
        &mock_antt,
        format!(
            "#!/bin/sh\ncp {}/*.oantt \"$ANTT_CACHE_DIR/\"\necho 'src/Lib.antt: 1 declaration(s) admitted, 0 rejected, 0 with holes'\nexit 0\n",
            fixtures_dir.display()
        ),
    )
    .unwrap();
    fs::write(
        &mock_core,
        "#!/bin/sh\necho 'kernel: new'\necho 'kernel: proved'\necho 'checked: 42 items'\necho 'passed'\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&mock_antt, fs::Permissions::from_mode(0o755)).unwrap();
    fs::set_permissions(&mock_core, fs::Permissions::from_mode(0o755)).unwrap();

    let toolchain = AnTTToolchain::explicit(mock_antt.clone(), mock_core.clone(), antt_root.clone());
    let overlay_dir = tmp.path().join("overlay");
    let overlay = build_constructive_seplogic_overlay(&toolchain, &overlay_dir)
        .expect("mock constructive overlay must build cleanly");
    assert!(overlay.verify_integrity().is_ok());

    // Build original logic cache (caches[0]) and downstream cache (caches[1]).
    let logic_dir = root.join("caches/logic");
    let downstream_dir = root.join("caches/downstream");
    fs::create_dir_all(logic_dir.join("nested")).unwrap();
    fs::create_dir_all(&downstream_dir).unwrap();
    // Original classical `seplogic.Ra.IProd` (has axiom in header — replaced by overlay!)
    fs::write(
        logic_dir.join("seplogic.Ra.IProd.oantt"),
        valid_oantt_bytes("seplogic.Ra.IProd", r#"["Prim.Axiom.ac"]"#, "[]", None),
    )
    .unwrap();
    // Unreachable classical module (pruned!)
    fs::write(
        logic_dir.join("seplogic.Ra.Share.Defs.PosShare.oantt"),
        valid_oantt_bytes(
            "seplogic.Ra.Share.Defs.PosShare",
            r#"["Prim.Axiom.lem"]"#,
            "[]",
            None,
        ),
    )
    .unwrap();
    // Reachable helper inside a nested relative subdirectory (must preserve subpath!)
    fs::write(
        logic_dir.join("nested/Helper.oantt"),
        oantt_with_deps("nested.Helper", &[], &[], false),
    )
    .unwrap();
    // Unreachable extra module (pruned!)
    fs::write(
        logic_dir.join("Unused.oantt"),
        oantt_with_deps("Unused", &[], &[], false),
    )
    .unwrap();
    // Downstream module importing `seplogic.Ra.IProd`.
    fs::write(
        downstream_dir.join("App.oantt"),
        oantt_with_deps("App", &["seplogic.Ra.IProd"], &[], false),
    )
    .unwrap();

    let orig_caches = vec![
        PathBuf::from("caches/logic"),
        PathBuf::from("caches/downstream"),
    ];
    let iso_out = tmp.path().join("iso-out");
    let (effective, record) = prepare_constructive_caches_with_overlay(
        &root,
        &orig_caches,
        overlay.clone(),
        &iso_out,
        &[],
    )
    .expect("multi-cache isolation must succeed");

    assert_eq!(effective.len(), 2);
    assert_eq!(effective[1], "caches/downstream");
    assert_eq!(
        record.replaced_modules_in_closure,
        vec!["seplogic.Ra.IProd".to_string()]
    );
    assert_eq!(
        record.pruned_axiom_modules,
        vec!["seplogic.Ra.Share.Defs.PosShare".to_string()]
    );
    assert!(record.materialized_files.contains_key("nested/Helper.oantt"));
    assert!(record
        .materialized_files
        .contains_key("seplogic.Ra.IProd.oantt"));
    assert!(!record.materialized_files.contains_key("Unused.oantt"));

    let pinned_antt = PinnedBinaryIdentity::pinned(mock_antt.clone(), sha256_file(&mock_antt).unwrap());
    let pinned_core = PinnedBinaryIdentity::pinned(mock_core.clone(), sha256_file(&mock_core).unwrap());
    let verify_opts = IsolationVerifyOptions {
        root: &root,
        original_caches: &orig_caches,
        antt_root: &antt_root,
        pinned_antt_core: Some(&pinned_core),
        pinned_antt: Some(&pinned_antt),
        expected_antt_library: Some(&expected_lib),
    };
    verify_constructive_isolation(&record, &verify_opts)
        .expect("freshly built constructive isolation must pass full on-disk verification");

    // --- Adversarial negative controls on `prepare_constructive_caches_with_overlay` ---
    // 1. Downstream cache containing an upstream axiom module fails closed.
    let bad_ds = root.join("caches/bad_downstream");
    fs::create_dir_all(&bad_ds).unwrap();
    fs::write(
        bad_ds.join("seplogic.Ra.IProd.oantt"),
        oantt_with_deps("seplogic.Ra.IProd", &[], &[], false),
    )
    .unwrap();
    assert!(prepare_constructive_caches_with_overlay(
        &root,
        &[PathBuf::from("caches/logic"), PathBuf::from("caches/bad_downstream")],
        overlay.clone(),
        &tmp.path().join("iso-bad-ds"),
        &[],
    )
    .is_err());

    // 2. Replaced module having a `.part` file in logic cache fails closed.
    let bad_part_logic = root.join("caches/logic_part");
    fs::create_dir_all(&bad_part_logic).unwrap();
    fs::write(
        bad_part_logic.join("seplogic.Ra.IProd.part.oantt"),
        oantt_with_deps("seplogic.Ra.IProd", &[], &[], true),
    )
    .unwrap();
    assert!(prepare_constructive_caches_with_overlay(
        &root,
        &[PathBuf::from("caches/logic_part"), PathBuf::from("caches/downstream")],
        overlay.clone(),
        &tmp.path().join("iso-bad-part"),
        &[],
    )
    .is_err());

    // --- Adversarial negative controls on `verify_constructive_isolation` ---
    // 3. Tampered `allow_axioms_flags_used` rejected.
    let mut bad_ax = record.clone();
    bad_ax.allow_axioms_flags_used = true;
    bad_ax.isolation_fingerprint = bad_ax.compute_fingerprint().unwrap();
    assert!(verify_constructive_isolation(&bad_ax, &verify_opts).is_err());

    // 4. Wrong pinned binary SHA rejected.
    let bad_core_id = PinnedBinaryIdentity::pinned(mock_core.clone(), sha256_bytes(b"wrong"));
    let mut bad_opts = verify_opts.clone();
    bad_opts.pinned_antt_core = Some(&bad_core_id);
    assert!(verify_constructive_isolation(&record, &bad_opts).is_err());

    // 5. Wrong `expected_antt_library` rejected.
    let wrong_lib = BTreeMap::from([("lib/Bool.antt".to_string(), sha256_bytes(b"wrong"))]);
    let mut bad_lib_opts = verify_opts.clone();
    bad_lib_opts.expected_antt_library = Some(&wrong_lib);
    assert!(verify_constructive_isolation(&record, &bad_lib_opts).is_err());

    // 6. Extra stray file injected into `constructive-logic/` rejected.
    let stray = record.constructive_logic_cache.join("stray.oantt");
    fs::write(&stray, oantt_with_deps("Stray", &[], &[], false)).unwrap();
    assert!(verify_constructive_isolation(&record, &verify_opts).is_err());
    fs::remove_file(&stray).unwrap();

    // 7. `records/` directory injected into `constructive-logic/` rejected.
    let rec_dir = record.constructive_logic_cache.join("records");
    fs::create_dir(&rec_dir).unwrap();
    assert!(verify_constructive_isolation(&record, &verify_opts).is_err());
    fs::remove_dir(&rec_dir).unwrap();

    // 8. Symlink injected into `constructive-logic/` rejected.
    let sym_entry = record.constructive_logic_cache.join("link.oantt");
    symlink(&lib_bool, &sym_entry).unwrap();
    assert!(verify_constructive_isolation(&record, &verify_opts).is_err());
    fs::remove_file(&sym_entry).unwrap();

    // 9. Modifying an unreplaced module in `original_logic_cache` rejected.
    let orig_helper = logic_dir.join("nested/Helper.oantt");
    let saved_helper = fs::read(&orig_helper).unwrap();
    fs::write(
        &orig_helper,
        oantt_with_deps("nested.Helper", &["Other"], &[], false),
    )
    .unwrap();
    assert!(verify_constructive_isolation(&record, &verify_opts).is_err());
    fs::write(&orig_helper, &saved_helper).unwrap();

    // 10. Modifying the upstream `seplogic` source file rejected.
    fs::write(&iprod_up, format!("{iprod_src}-- tampered\n")).unwrap();
    assert!(verify_constructive_isolation(&record, &verify_opts).is_err());
    fs::write(&iprod_up, iprod_src).unwrap();

    // Clean state verifies again!
    verify_constructive_isolation(&record, &verify_opts).unwrap();
}
