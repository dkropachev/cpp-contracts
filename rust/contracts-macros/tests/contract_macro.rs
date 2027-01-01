use cpp_contracts_macros::contract;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

#[contract(
    requires(true),
    ensures(result <= a && result <= b && (result == a || result == b))
)]
pub fn min_u32(a: u32, b: u32) -> u32 {
    if a <= b {
        a
    } else {
        b
    }
}

#[contract(
    requires(true),
    ensures(result == a.wrapping_add(b))
)]
pub fn wrap_add_u32(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

#[contract(
    requires(x < 4294967295),
    ensures(result == old(x) + 1)
)]
pub fn inc_u32(x: u32) -> u32 {
    x.wrapping_add(1)
}

#[contract(ensures(result == if c { a } else { b }))]
pub fn select_u32(c: bool, a: u32, b: u32) -> u32 {
    if c {
        a
    } else {
        b
    }
}

#[contract(requires(a <= 100 && b <= 100), ensures(result == math(a) * math(b)))]
pub fn mul_bounded(a: u32, b: u32) -> u32 {
    a.wrapping_mul(b)
}

#[contract(ensures(result == x.cast_unsigned().wrapping_add(1u64)))]
pub fn next_pattern(x: i64) -> u64 {
    (x as u64).wrapping_add(1)
}

#[contract(
    requires(!xs.is_empty()),
    ensures(result == xs.len())
)]
pub fn slice_len(xs: &[u8]) -> usize {
    xs.len()
}

#[contract(ensures(result.contains_key(k) && result.get(k) == v))]
pub fn map_insert_spec(k: u64, v: u64) -> (u64, u64) {
    (k, v)
}

#[contract(ensures(result.contains(x)))]
pub fn set_insert_spec(x: u64) -> u64 {
    x
}

#[contract(ensures(deserialize(serialize(x)) == ok(x)))]
pub fn codec_roundtrip_spec(x: u8) -> u8 {
    x
}

#[contract(ensures(result.is_some() && result == some(x)))]
pub fn option_some_spec(x: u32) -> Option<u32> {
    Some(x)
}

#[contract(ensures(result.is_none() && result == none()))]
pub fn option_none_spec() -> Option<u32> {
    None
}

#[test]
fn valid_contract_functions_compile_and_execute_without_runtime_overhead() {
    assert_eq!(next_pattern(-1), 0);
    assert_eq!(min_u32(3, 9), 3);
    assert_eq!(min_u32(9, 3), 3);
    assert_eq!(wrap_add_u32(u32::MAX, 1), 0);
    assert_eq!(inc_u32(41), 42);
    assert_eq!(select_u32(true, 10, 20), 10);
    assert_eq!(mul_bounded(6, 7), 42);
    // Note: no runtime check fires even if a caller violates `requires` at runtime
    // (the macro emits inert metadata only, zero runtime assertions).
    assert_eq!(inc_u32(u32::MAX), 0);
}

fn find_macro_lib() -> PathBuf {
    fn collect(dir: &std::path::Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.filter_map(|e| e.ok()) {
            let path = entry.path();
            if path.is_dir() {
                collect(&path, out);
            } else if let Some(fname) = path.file_name().and_then(|s| s.to_str()) {
                if fname.starts_with("libcpp_contracts_macros")
                    && (fname.ends_with(".so") || fname.ends_with(".dylib"))
                {
                    out.push(path);
                }
            }
        }
    }

    let mut search_roots = Vec::new();
    if let Ok(exe) = std::env::current_exe() {
        if let Some(deps_dir) = exe.parent() {
            search_roots.push(deps_dir.to_path_buf());
            if let Some(profile_dir) = deps_dir.parent() {
                search_roots.push(profile_dir.to_path_buf());
            }
        }
    }
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR") {
        search_roots.push(PathBuf::from(target_dir).join("debug"));
    }
    if let Some(workspace_root) = manifest_dir.parent() {
        search_roots.push(workspace_root.join("target/debug"));
    }
    search_roots.push(manifest_dir.join("target/debug"));

    let mut candidates = Vec::new();
    for root in &search_roots {
        collect(root, &mut candidates);
        if !candidates.is_empty() {
            break;
        }
    }
    if candidates.len() > 1 {
        let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        if let Ok(out) = Command::new(&rustc).arg("--version").output() {
            let ver = String::from_utf8_lossy(&out.stdout).trim().to_string();
            let needle = ver.as_bytes();
            if !needle.is_empty() {
                let matching: Vec<PathBuf> = candidates
                    .iter()
                    .filter(|p| {
                        fs::read(p)
                            .map(|b| b.windows(needle.len()).any(|w| w == needle))
                            .unwrap_or(false)
                    })
                    .cloned()
                    .collect();
                if !matching.is_empty() {
                    candidates = matching;
                }
            }
        }
    }
    candidates.sort_by_key(|p| fs::metadata(p).and_then(|m| m.modified()).ok());
    candidates.pop().unwrap_or_else(|| {
        panic!(
            "proc-macro shared library not found under any of: {:?}",
            search_roots
        )
    })
}

fn run_rustc_snippet(name: &str, code: &str) -> std::process::Output {
    let macro_lib = find_macro_lib();

    let tmp_dir = std::env::temp_dir().join(format!(
        "cpp-contracts-macro-test-{}-{name}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let src = tmp_dir.join("snippet.rs");
    fs::write(&src, code).unwrap();
    let out = tmp_dir.join("libsnippet.rlib");

    let output = Command::new(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into()))
        .arg("--edition=2021")
        .arg("--crate-type=lib")
        .arg(&src)
        .arg("-o")
        .arg(&out)
        .arg("--extern")
        .arg(format!("cpp_contracts_macros={}", macro_lib.display()))
        .output()
        .expect("failed to invoke rustc");
    let _ = fs::remove_dir_all(&tmp_dir);
    output
}

#[test]
fn rejects_malformed_clauses_duplicate_annotations_and_unsupported_positions() {
    let cases = [
        (
            "empty_attr",
            "use cpp_contracts_macros::contract;\n#[contract()]\npub fn f(x: u32) -> u32 { x }\n",
            "empty #[contract(...)]",
        ),
        (
            "invalid_order",
            "use cpp_contracts_macros::contract;\n#[contract(ordering(Weak), ensures(result == x))]\npub fn f(x: u32) -> u32 { x }\n",
            "unknown atomic ordering",
        ),
        (
            "duplicate_order",
            "use cpp_contracts_macros::contract;\n#[contract(ordering(Acquire), ordering(Relaxed), ensures(result == x))]\npub fn f(x: u32) -> u32 { x }\n",
            "duplicate ordering clause",
        ),
        (
            "unknown_clause",
            "use cpp_contracts_macros::contract;\n#[contract(unknown(x))]\npub fn f(x: u32) -> u32 { x }\n",
            "unknown contract clause",
        ),
        (
            "duplicate_requires_clause",
            "use cpp_contracts_macros::contract;\n#[contract(requires(x > 0), requires(x < 10))]\npub fn f(x: u32) -> u32 { x }\n",
            "duplicate `requires(...)`",
        ),
        (
            "duplicate_ensures_clause",
            "use cpp_contracts_macros::contract;\n#[contract(ensures(result >= 0), ensures(result == x))]\npub fn f(x: u32) -> u32 { x }\n",
            "duplicate `ensures(...)`",
        ),
        (
            "duplicate_contract_attr",
            "use cpp_contracts_macros::contract;\n#[contract(ensures(result == x))]\n#[contract(requires(true))]\npub fn f(x: u32) -> u32 { x }\n",
            "duplicate #[contract] attribute",
        ),
        (
            "result_in_requires",
            "use cpp_contracts_macros::contract;\n#[contract(requires(result == x))]\npub fn f(x: u32) -> u32 { x }\n",
            "`result` may only be referenced in `ensures(...)`",
        ),
        (
            "old_in_requires",
            "use cpp_contracts_macros::contract;\n#[contract(requires(old(x) > 0))]\npub fn f(x: u32) -> u32 { x }\n",
            "`old(...)` is only allowed once inside `ensures(...)`",
        ),
        (
            "nested_old",
            "use cpp_contracts_macros::contract;\n#[contract(ensures(result == old(old(x))))]\npub fn f(x: u32) -> u32 { x }\n",
            "`old(...)` is only allowed once inside `ensures(...)`",
        ),
        (
            "on_struct",
            "use cpp_contracts_macros::contract;\n#[contract(requires(true))]\npub struct S { pub x: u32 }\n",
            "can only be applied to function definitions",
        ),
        (
            "missing_update_index",
            "#[cpp_contracts_macros::contract(ensures(replaced(items, x)))] pub fn f(items: &mut [u8], x: u8) {}",
            "expected replaced(collection[index], input)",
        ),
        (
            "wrong_borrow_source",
            "#[cpp_contracts_macros::contract(ensures(same_ref(result.field, arg1)))] pub fn f(x: &u32) -> u32 { *x }",
            "expected same_ref(result.field, arg0)",
        ),
        (
            "wrong_borrow_target",
            "#[cpp_contracts_macros::contract(ensures(same_ref(x.field, arg0)))] pub fn f(x: &u32) -> u32 { *x }",
            "expected same_ref(result.field, arg0)",
        ),
        (
            "wrong_copy_source",
            "#[cpp_contracts_macros::contract(ensures(result == copy_of(arg1)))] pub fn f(x: &u32) -> u32 { *x }",
            "expected copy_of(arg0)",
        ),
        (
            "copy_precondition",
            "#[cpp_contracts_macros::contract(requires(copy_of(arg0) == 1))] pub fn f(x: &u32) -> u32 { *x }",
            "expected copy_of(arg0)",
        ),
        (
            "duplicate_from_variant",
            "#[cpp_contracts_macros::contract_derive_from(A, A)] pub enum E { A(u32) }",
            "duplicate From variant",
        ),
        (
            "wrong_payload_position",
            "#[cpp_contracts_macros::contract(ensures(result == variant(A, arg1)))] pub fn f(x: u32) -> u32 { x }",
            "expected variant(Name, arg0)",
        ),
        (
            "unsupported_derive_method",
            "#[cpp_contracts_macros::contract_derive_method(Debug, ensures(true))] pub struct S;",
            "expected Clone, PartialEq, or Default",
        ),
        (
            "exclude_missing_reason",
            "use cpp_contracts_macros::contract_derives;\n#[derive(Clone)]\n#[contract_derives(ensures(true), exclude(Clone, fix = \"#496\"))]\npub struct S;\n",
            "requires `reason =",
        ),
        (
            "exclude_missing_fix",
            "use cpp_contracts_macros::contract_derives;\n#[derive(Clone)]\n#[contract_derives(ensures(true), exclude(Clone, reason = \"temporary\"))]\npub struct S;\n",
            "requires `fix =",
        ),
        (
            "unsafe_boundary_missing_safety",
            "use cpp_contracts_macros::contract;\n#[contract(ensures(true), unsafe_boundary(id = \"ffi-1\"))]\npub fn f() {}\n",
            "requires `safety =",
        ),
        (
            "malformed_empty_clause",
            "use cpp_contracts_macros::contract;\n#[contract(requires())]\npub fn f(x: u32) -> u32 { x }\n",
            "empty `requires` clause",
        ),
    ];

    for (name, code, expected_diag) in cases {
        let output = run_rustc_snippet(name, code);
        assert!(
            !output.status.success(),
            "case `{name}` unexpectedly compiled!\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains(expected_diag),
            "case `{name}` stderr did not contain `{expected_diag}`:\n{stderr}"
        );
    }

    // Positive tests for A-1 trait contracts, temporary derive exclusion, and U3 unsafe_boundary
    let positive_cases: &[(&str, &str)] = &[
        (
            "trait_method_contract",
            "use cpp_contracts_macros::contract;\npub trait T { #[contract(requires(true), ensures(result == x))] fn f(x: u32) -> u32; }\n",
        ),
        (
            "external_trait_contract_macro",
            "cpp_contracts_macros::trait_contract! {\n    trait core::fmt::Debug {\n        #[contract(ensures(true))]\n        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result;\n    }\n}\n",
        ),
        (
            "from_variant_list",
            "#[cpp_contracts_macros::contract_derive_from(A, B,)] pub enum E { A(u32), B(u64) }",
        ),
        (
            "method_specific_derive_attributes",
            "#[derive(Clone, PartialEq, Default)]\n#[cpp_contracts_macros::contract_derive_method(Clone, ensures(result == self.tag))]\n#[cpp_contracts_macros::contract_derive_method(PartialEq, ensures(result == (self.tag == other.tag)))]\n#[cpp_contracts_macros::contract_derive_method(Default, ensures(result == 0))]\npub enum Flag { #[default] Off, On }",
        ),
        (
            "contract_derives_documented_exclude",
            "use cpp_contracts_macros::contract_derives;\n#[derive(Clone, Debug)]\n#[contract_derives(ensures(true), exclude(Debug, reason = \"temporary pending trait spec\", fix = \"#496\"))]\npub struct S;\n",
        ),
        (
            "unsafe_boundary_valid",
            "use cpp_contracts_macros::contract;\n#[contract(ensures(true), unsafe_boundary(id = \"ffi-1\", safety = \"pointer valid for handle lifetime\"))]\npub fn f() {}\n",
        ),
        (
            "contract_invariant_valid",
            "use cpp_contracts_macros::contract_invariant;\n#[contract_invariant(self.count > 0 && self.len <= self.cap)]\npub struct Ring { pub count: u16, pub len: usize, pub cap: usize }\n",
        ),
        (
            "extern_contract_valid",
            "cpp_contracts_macros::extern_contract! {\n    #[boundary(id = \"ffi/tls-provider\", safety = \"external C TLS library\")]\n    extern crate openssl;\n    #[boundary(id = \"runtime/executor\", safety = \"async runtime spawn\", may_panic = [\"tokio::task::spawn\", \"tokio::time::interval\"])]\n    extern crate tokio;\n    #[boundary(id = \"runtime/executor\", safety = \"async runtime spawn\")]\n    fn tokio::spawn;\n}\n",
        ),
    ];
    for (name, code) in positive_cases {
        let output = run_rustc_snippet(name, code);
        assert!(
            output.status.success(),
            "positive case `{name}` failed to compile!\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let bad_may_panic = run_rustc_snippet(
        "extern_contract_bad_may_panic",
        "cpp_contracts_macros::extern_contract! {\n    #[boundary(id = \"runtime/executor\", safety = \"tokio\", may_panic = \"not_a_list\")]\n    extern crate tokio;\n}\n",
    );
    assert!(
        !bad_may_panic.status.success(),
        "expected malformed may_panic to fail compilation"
    );
    assert!(
        String::from_utf8_lossy(&bad_may_panic.stderr).contains("expected `[...]` string list"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&bad_may_panic.stderr)
    );
}

#[test]
fn metadata_survives_expansion_attached_to_function() {
    let macro_lib = find_macro_lib();

    let tmp_dir = std::env::temp_dir().join(format!("cpp-contracts-expand-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();
    let src = tmp_dir.join("expand.rs");
    fs::write(
        &src,
        "use cpp_contracts_macros::contract;\n#[contract(requires(true), ensures(result <= a && result <= b))]\npub fn min_u32(a: u32, b: u32) -> u32 { if a <= b { a } else { b } }\n",
    )
    .unwrap();

    // Use `rustdoc` (available on stable!) or `rustc --emit=metadata` + rustdoc HTML/JSON check:
    // Actually `rustdoc` renders the attached `#[doc = "cpp-contracts:v1:..."]` directly on `fn min_u32`!
    let doc_out = tmp_dir.join("doc");
    let output = Command::new("rustdoc")
        .arg("--edition=2021")
        .arg("--crate-name=expand")
        .arg(&src)
        .arg("-o")
        .arg(&doc_out)
        .arg("--extern")
        .arg(format!("cpp_contracts_macros={}", macro_lib.display()))
        .output()
        .expect("failed to invoke rustdoc");
    assert!(
        output.status.success(),
        "rustdoc failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let fn_doc = fs::read_to_string(doc_out.join("expand/fn.min_u32.html")).unwrap();
    assert!(
        fn_doc.contains("cpp-contracts:v1:"),
        "expected namespaced metadata attached to fn.min_u32"
    );
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn duration_float_and_stateful_delta_contracts_compile() {
    #[cpp_contracts_macros::contract_invariant(
        self.interval.as_nanos() > 0 && self.timeout.as_secs() >= 1 && self.factor.is_finite() && self.factor > 0.0
    )]
    struct Policy {
        interval: std::time::Duration,
        timeout: std::time::Duration,
        factor: f64,
    }

    #[cpp_contracts_macros::contract(
        requires(timeout.as_nanos() > 0 && factor.is_finite() && factor > 0.0 && !factor.is_nan()),
        ensures(result.is_err() ==> out.len() == old(out.len()))
    )]
    fn checked_encode(
        timeout: std::time::Duration,
        factor: f64,
        out: &mut Vec<u8>,
    ) -> Result<(), ()> {
        let _ = (timeout, factor, out);
        Ok(())
    }

    let p = Policy {
        interval: std::time::Duration::from_millis(10),
        timeout: std::time::Duration::from_secs(1),
        factor: 1.5,
    };
    let mut buf = Vec::new();
    assert!(checked_encode(p.interval, p.factor, &mut buf).is_ok());
    assert_eq!(p.timeout.as_secs(), 1);
}
