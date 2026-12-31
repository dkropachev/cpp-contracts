//! End-to-end generic proc-macro verification tests (WS-4).
//!
//! Creates a self-contained workspace with zero external dependencies containing:
//! - A deliberately buggy proc-macro crate exhibiting the real proc-macro defect
//!   classes (unhygienic `assert!`, raw-ident `r#` panic, unused `mut` lint on
//!   empty structs), and
//! - A clean proc-macro crate that handles hygiene, raw identifiers, strict lints,
//!   borrowed `Cow<'a, str>` lifetimes, and generic collisions cleanly.
//!
//! Verifies that `contracts verify-macros` refutes every buggy derive via its
//! exact adversarial probe and passes the clean derive 100%.

use contracts_cli::run_with_io;
use contracts_cli::verify_macros_cmd::MacroProbeReport;
use contracts_schema::ExitCode;
use std::fs;
use std::path::Path;

fn write_test_proc_macro_crate(root: &Path) {
    let pm_dir = root.join("demo_macros");
    fs::create_dir_all(pm_dir.join("src")).unwrap();
    fs::write(
        pm_dir.join("Cargo.toml"),
        r#"[package]
name = "demo-macros"
version = "0.1.0"
edition = "2021"

[lib]
proc-macro = true
"#,
    )
    .unwrap();

    fs::write(
        pm_dir.join("src/lib.rs"),
        r#"extern crate proc_macro;
use proc_macro::{Delimiter, TokenStream, TokenTree};

/// Extract struct name and generic tokens minimally using std proc_macro only (zero external deps).
fn parse_struct_header(input: TokenStream) -> (String, String, Vec<String>) {
    let trees: Vec<TokenTree> = input.into_iter().collect();
    let mut name = String::new();
    let mut generics = String::new();
    let mut fields = Vec::new();
    let mut i = 0;
    while i < trees.len() {
        if let TokenTree::Ident(id) = &trees[i] {
            if id.to_string() == "struct" {
                if let Some(TokenTree::Ident(sname)) = trees.get(i + 1) {
                    name = sname.to_string();
                }
                i += 2;
                // Capture optional `<...>`
                if matches!(trees.get(i), Some(TokenTree::Punct(p)) if p.as_char() == '<') {
                    let mut depth = 0i32;
                    while i < trees.len() {
                        let s = trees[i].to_string();
                        if s == "<" { depth += 1; }
                        if s == ">" { depth -= 1; }
                        generics.push_str(&s);
                        i += 1;
                        if depth == 0 { break; }
                    }
                }
                // Capture fields inside `{ ... }`
                while i < trees.len() {
                    if let TokenTree::Group(g) = &trees[i] {
                        if g.delimiter() == Delimiter::Brace {
                            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                            let mut j = 0;
                            while j < inner.len() {
                                if matches!(inner.get(j + 1), Some(TokenTree::Punct(p)) if p.as_char() == ':') {
                                    if let TokenTree::Ident(fid) = &inner[j] {
                                        fields.push(fid.to_string());
                                    }
                                }
                                j += 1;
                            }
                            break;
                        }
                    }
                    i += 1;
                }
                break;
            }
        }
        i += 1;
    }
    (name, generics, fields)
}

/// Buggy derive 1: emits unqualified `assert!` and `stringify!` (violates hygiene_shadow).
#[proc_macro_derive(BuggyUnhygienic)]
pub fn buggy_unhygienic(input: TokenStream) -> TokenStream {
    let (name, generics, _) = parse_struct_header(input);
    format!(
        "impl{generics} {name}{generics} {{ pub fn __probe_check(&self) {{ assert!(true, \"{{}}\", stringify!(ok)); }} }}"
    )
    .parse()
    .unwrap()
}

/// Buggy derive 2: panics on raw identifiers (`r#...`) just like unguarded `format_ident!`.
#[proc_macro_derive(BuggyRawIdent)]
pub fn buggy_raw_ident(input: TokenStream) -> TokenStream {
    let (name, generics, fields) = parse_struct_header(input);
    if name.starts_with("r#") || fields.iter().any(|f| f.starts_with("r#")) {
        panic!("invalid identifier containing r# prefix");
    }
    format!("impl{generics} {name}{generics} {{ pub fn __probe_raw(&self) {{}} }}")
        .parse()
        .unwrap()
}

fn respan(ts: TokenStream, sp: proc_macro::Span) -> TokenStream {
    ts.into_iter()
        .map(|mut tt| {
            tt.set_span(sp);
            if let TokenTree::Group(g) = tt {
                let mut ng = proc_macro::Group::new(g.delimiter(), respan(g.stream(), sp));
                ng.set_span(sp);
                TokenTree::Group(ng)
            } else {
                tt
            }
        })
        .collect()
}

/// Buggy derive 3: emits unused `mut row` on empty structs with call-site span
/// (matching `quote!`/`syn` span propagation; violates `strict_lints`).
#[proc_macro_derive(BuggyUnusedMut)]
pub fn buggy_unused_mut(input: TokenStream) -> TokenStream {
    let sp = input
        .clone()
        .into_iter()
        .next()
        .map(|t| t.span())
        .unwrap_or_else(proc_macro::Span::call_site);
    let (name, generics, fields) = parse_struct_header(input);
    let body = if fields.is_empty() {
        "let mut row = 0usize; let _ = row;"
    } else {
        "let mut row = 0usize; row += 1; let _ = row;"
    };
    let ts: TokenStream =
        format!("impl{generics} {name}{generics} {{ pub fn __probe_lint(&self) {{ {body} }} }}")
            .parse()
            .unwrap();
    respan(ts, sp)
}

/// Clean derive: hygienic, raw-ident safe, lint-clean, handles generics & lifetimes.
#[proc_macro_derive(CleanDerive)]
pub fn clean_derive(input: TokenStream) -> TokenStream {
    let (name, generics, fields) = parse_struct_header(input);
    let count = fields.len();
    format!(
        "impl{generics} {name}{generics} {{ pub fn __probe_clean(&self) -> usize {{ ::core::assert!(true, \"{{}}\", ::core::stringify!(ok)); {count} }} }}"
    )
    .parse()
    .unwrap()
}

#[proc_macro_derive(ContractedDerive)]
pub fn contracted_derive(input: TokenStream) -> TokenStream {
    let (name, generics, _) = parse_struct_header(input);
    format!("impl{generics} {name}{generics} {{
        #[cpp_contracts_macros::contract(ensures(result == x))]
        pub fn identity(x: u32) -> u32 {{ x }}
    }}").parse().unwrap()
}
"#,
    )
    .unwrap();
}

#[test]
fn verify_macros_refutes_buggy_derives_and_passes_clean_derive() {
    let tmp = tempfile::tempdir().unwrap();
    write_test_proc_macro_crate(tmp.path());

    let target_dir = tmp.path().join("shared-target");
    let lock = "version = 4\n\n[[package]]\nname = \"demo-macros\"\nversion = \"0.1.0\"\n";
    fs::write(tmp.path().join("Cargo.lock"), lock).unwrap();

    // 1. Clean derive passes all adversarial probes (hygiene, strict_lints, raw_idents, lifetimes_and_cow, self_and_generics)
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--root",
            tmp.path().to_str().unwrap(),
            "verify-macros",
            "--dep",
            "demo_macros=demo_macros",
            "--derive",
            "demo_macros::CleanDerive",
            "--target-dir",
            target_dir.to_str().unwrap(),
            "--json",
        ],
        &mut out,
        &mut err,
    );
    let stdout = String::from_utf8_lossy(&out);
    let stderr = String::from_utf8_lossy(&err);
    assert_eq!(
        code,
        ExitCode::Pass,
        "CleanDerive should pass all probes!\nstdout: {stdout}\nstderr: {stderr}"
    );
    let rep: MacroProbeReport = serde_json::from_str(&stdout).unwrap();
    assert!(rep.overall_passed);
    assert!(!rep.expanded_mir_requested);
    assert!(rep.outcomes.iter().all(|o| o.expanded_mir.is_none()));
    assert_eq!(rep.failed_probes, 0);
    assert!(rep.total_probes >= 5);
    assert!(target_dir.is_dir());
    assert_eq!(fs::read_to_string(tmp.path().join("Cargo.lock")).unwrap(), lock);

    // 2. Buggy derives are each caught by their exact expected probe
    let buggy_cases = [
        ("demo_macros::BuggyUnhygienic", "hygiene_shadow"),
        ("demo_macros::BuggyRawIdent", "raw_idents"),
        ("demo_macros::BuggyUnusedMut", "strict_lints"),
    ];
    for (derive_path, expected_failed_probe) in buggy_cases {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let code = run_with_io(
            [
                "contracts",
                "--root",
                tmp.path().to_str().unwrap(),
                "verify-macros",
                "--dep",
                "demo_macros=demo_macros",
                "--derive",
                derive_path,
                "--json",
            ],
            &mut out,
            &mut err,
        );
        let stdout = String::from_utf8_lossy(&out);
        assert_eq!(
            code,
            ExitCode::GateFailed,
            "Buggy derive `{derive_path}` MUST fail verification!\nstdout: {stdout}"
        );
        let rep: MacroProbeReport = serde_json::from_str(&stdout).unwrap();
        assert!(!rep.overall_passed);
        assert!(
            rep.outcomes
                .iter()
                .any(|o| o.probe == expected_failed_probe && !o.passed),
            "Expected probe `{expected_failed_probe}` to fail for `{derive_path}`, got: {:?}",
            rep.outcomes
        );
    }
}

fn check_expanded_derive(driver: &str, derive: &str) -> (ExitCode, Vec<u8>, String) {
    let tmp = tempfile::tempdir().unwrap();
    write_test_proc_macro_crate(tmp.path());
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_with_io(
        [
            "contracts",
            "--container",
            "never",
            "--root",
            tmp.path().to_str().unwrap(),
            "verify-macros",
            "--dep",
            "demo_macros=demo_macros",
            "--derive",
            derive,
            "--dep",
            concat!(
                "cpp_contracts_macros=",
                env!("CARGO_MANIFEST_DIR"),
                "/../../contracts-macros"
            ),
            "--verify-expanded-mir",
            "--driver-bin",
            driver,
            "--json",
        ],
        &mut out,
        &mut err,
    );
    (code, out, String::from_utf8(err).unwrap())
}

#[test]
fn expanded_mir_cannot_pass_without_a_driver() {
    let (code, out, err) = check_expanded_derive(
        "/nonexistent/missing-rustc-driver",
        "demo_macros::CleanDerive",
    );
    assert_eq!(code, ExitCode::ToolOrIntegrityError, "{err}");
    assert!(err.contains("cli_derive_0_"), "{err}");
    assert!(out.is_empty());
}

#[test]
#[ignore = "requires pinned CPP_CONTRACTS_DRIVER_BIN and AnTT toolchain"]
fn compiling_generated_methods_without_contracts_remain_unproved() {
    let driver = std::env::var("CPP_CONTRACTS_DRIVER_BIN").unwrap();
    let (code, out, err) = check_expanded_derive(&driver, "demo_macros::CleanDerive");
    assert_eq!(code, ExitCode::GateFailed, "{err}");
    let report: MacroProbeReport = serde_json::from_slice(&out).unwrap();
    assert!(report.expanded_mir_requested);
    assert!(!report.overall_passed);
    assert!(report.total_probes >= 5);
    for outcome in report.outcomes {
        assert!(!outcome.passed);
        let receipt = outcome.expanded_mir.expect("missing verifier receipt");
        receipt.verify_integrity().unwrap();
        assert!(receipt.unproved_count > 0);
        assert!(receipt
            .verdicts
            .iter()
            .any(|v| v.qualified_name.contains("__probe_clean")));
    }
}

#[test]
#[ignore = "requires pinned CPP_CONTRACTS_DRIVER_BIN and AnTT toolchain"]
fn contracted_generated_methods_have_checked_receipts() {
    let driver = std::env::var("CPP_CONTRACTS_DRIVER_BIN").unwrap();
    let (code, out, err) = check_expanded_derive(&driver, "demo_macros::ContractedDerive");
    let report: MacroProbeReport =
        serde_json::from_slice(&out).unwrap_or_else(|e| panic!("{e}: {err}"));
    for outcome in report.outcomes {
        assert!(outcome.passed, "{:?}", outcome.diagnostic);
        let receipt = outcome.expanded_mir.unwrap();
        receipt.verify_integrity().unwrap();
        assert!(receipt.passed());
        assert!(receipt
            .verdicts
            .iter()
            .any(|v| v.qualified_name.contains("identity")));
    }
    assert_eq!(code, ExitCode::Pass, "{err}");
    assert!(report.overall_passed);
}
