use contracts_antt::{
    all_packaged_libraries, audit_antt_source, derive_constructive_iprod, derive_constructive_opt,
    derive_constructive_pos_share, inspect_clean_oantt_file, inspect_oantt_cache_dir,
    parse_antt_check_output, parse_antt_core_output, parse_oantt_bytes, stage_packaged_library,
    validate_no_forbidden_flags, verify_embedded_manifest, AnTTError, AnTTProjectInput,
    AnTTRunner, AnTTToolchain, AuditViolationKind, DualKernelVerdict,
};
use contracts_schema::sha256_bytes;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use tempfile::TempDir;

fn repo_root() -> PathBuf {
    // rust/crates/contracts-antt -> ../../../
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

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
fn packaged_libraries_match_manifest_and_cpp_contracts_byte_for_byte() {
    let digests = verify_embedded_manifest().expect("embedded manifest must verify cleanly");
    assert_eq!(digests.len(), 25, "expected all 25 packaged .antt libraries");

    let root = repo_root();
    let cpp_dir = root.join("cpp_contracts");
    for lib in all_packaged_libraries() {
        let source_path = cpp_dir.join(lib.relative_path);
        let disk_bytes = fs::read(&source_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", source_path.display()));
        assert_eq!(
            lib.content.as_bytes(),
            disk_bytes.as_slice(),
            "packaged library `{}` must be byte-for-byte identical to `{}`",
            lib.id,
            source_path.display()
        );
        assert_eq!(
            digests[lib.id],
            sha256_bytes(&disk_bytes),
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
#[test]
fn runner_end_to_end_with_mock_tools_and_adversarial_rejection() {
    let tmp = TempDir::new().unwrap();
    let mock_antt = tmp.path().join("mock-antt");
    let mock_core = tmp.path().join("mock-antt-core");
    let mock_root = tmp.path().join("antt-root");
    fs::create_dir_all(mock_root.join("lib/native")).unwrap();

    // Valid mock `antt` emitting a real-format `.oantt` with ATB2 magic and 0 axioms/holes.
    let antt_script = r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo "antt 0.0.0 (mock-test)"
  exit 0
fi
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

    let runner = AnTTRunner::new(AnTTToolchain::explicit(
        mock_antt.clone(),
        mock_core.clone(),
        mock_root.clone(),
    ));

    let mut input = AnTTProjectInput::new("obligations");
    input.add_file(
        "src/Lib.antt",
        "from std.Path use refl, ◌≡◌\npub source_contract : 0 ≡ 0\nsource_contract = refl\n",
    );
    input.show_theorem("obligations.source_contract");

    let receipt = runner.verify_project(&input).unwrap();
    assert_eq!(receipt.verdict, DualKernelVerdict::Passed);
    assert!(!receipt.allow_axioms_used);
    assert!(!receipt.allow_holes_used);
    assert!(receipt.verify_integrity().is_ok());

    // Tampering with receipt fails integrity verification.
    let mut tampered = receipt.clone();
    tampered.allow_axioms_used = true;
    assert!(tampered.verify_integrity().is_err());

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
    let bad_runner = AnTTRunner::new(AnTTToolchain::explicit(mock_antt, forged_core, mock_root));
    assert!(matches!(
        bad_runner.verify_project(&input),
        Err(AnTTError::DualKernelFailed { .. })
    ));
}
