//! C99/C11 pure C extraction polish tests (`#596`).
//!
//! Verifies that `.c` translation units, `-x c`, and `-std=c99`/`-std=c11`/`-std=gnu11`
//! compile databases extract cleanly via `contracts-frontend-cpp` without injecting
//! C++-only flags (`-x c++`, `-std=c++23`, `-fno-rtti`, `-stdlib=*`), and that C++
//! `extern "C"` declarations produce clean unprefixed names with ABI-compatible signatures.

use contracts_frontend_cpp::{
    compute_unobserved_source_files, is_c_dialect, is_cpp_only_flag, load_compile_commands,
    LibClang, ProfileSpec, ScopeFilter,
};
use contracts_schema::abi_signatures_compatible;
use std::collections::BTreeSet;
use std::fs;
use tempfile::TempDir;

#[test]
fn c_dialect_and_cpp_only_flag_classifiers() {
    for c_std in [
        "c89",
        "c90",
        "c99",
        "c11",
        "c17",
        "c18",
        "c23",
        "gnu99",
        "gnu11",
        "gnu17",
        "iso9899:2011",
    ] {
        assert!(is_c_dialect(c_std), "expected C dialect for `{c_std}`");
    }
    for cpp_std in ["c++17", "c++20", "c++23", "c++26", "gnu++20", "gnu++23"] {
        assert!(!is_c_dialect(cpp_std), "must not classify `{cpp_std}` as C");
    }

    for flag in [
        "-std=c++23",
        "-std=gnu++20",
        "-stdlib=libc++",
        "-fno-rtti",
        "-fno-exceptions",
        "-fcoroutines",
        "-Wc++20-compat",
    ] {
        assert!(is_cpp_only_flag(flag), "expected C++-only flag `{flag}`");
    }
    for flag in ["-O2", "-Wall", "-Iinclude", "-DNDEBUG", "-std=c11", "-g"] {
        assert!(!is_cpp_only_flag(flag), "flag `{flag}` is valid in C");
    }
}

#[test]
fn compile_commands_c99_c11_preserves_c_mode_and_strips_cpp_flags() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("include")).unwrap();
    fs::write(root.join("include/codec.h"), "int codec_init(void);\n").unwrap();
    fs::write(
        root.join("src/codec.c"),
        "#include \"codec.h\"\nint codec_init(void) { return 0; }\n",
    )
    .unwrap();
    fs::write(root.join("src/unobserved.c"), "int unused_c(void) { return 1; }\n").unwrap();

    let db_json = serde_json::json!([
        {
            "directory": root.to_string_lossy(),
            "file": root.join("src/codec.c").to_string_lossy(),
            "arguments": [
                "clang",
                "-std=c11",
                "-Iinclude",
                "-O2",
                "-c",
                "src/codec.c",
                "-o",
                "codec.o"
            ]
        },
        {
            "directory": root.to_string_lossy(),
            "file": root.join("include/codec.h").to_string_lossy(),
            "arguments": [
                "clang",
                "-x",
                "c-header",
                "-std=c99",
                "-Iinclude",
                "-c",
                "include/codec.h"
            ]
        }
    ]);
    let db_path = root.join("compile_commands.json");
    fs::write(&db_path, serde_json::to_string_pretty(&db_json).unwrap()).unwrap();

    let scope = ScopeFilter::new(root, vec!["include".into(), "src".into()], vec![]).unwrap();
    let db = load_compile_commands(&db_path, &scope).unwrap();
    assert_eq!(db.entries.len(), 2);

    // Even when a C++ profile is passed, `.c` and `-x c-header` entries MUST stay in C mode!
    let cpp_profile = ProfileSpec::new(
        "c++23-dev",
        "c++23",
        "dev",
        vec![
            "-O2".into(),
            "-fno-rtti".into(),
            "-stdlib=libc++".into(),
            "-fcoroutines".into(),
        ],
    );
    let c_entry = &db.entries[0];
    assert!(c_entry.is_c_source);
    assert_eq!(c_entry.source_std.as_deref(), Some("c11"));
    let c_args = c_entry.arguments_for_profile(&cpp_profile, None);
    assert!(c_args.windows(2).any(|w| w == ["-x", "c"]), "args={c_args:?}");
    assert!(c_args.contains(&"-std=c11".to_string()), "args={c_args:?}");
    assert!(!c_args.contains(&"c++".to_string()), "args={c_args:?}");
    assert!(!c_args.contains(&"-std=c++23".to_string()), "args={c_args:?}");
    assert!(!c_args.contains(&"-fno-rtti".to_string()), "args={c_args:?}");
    assert!(!c_args.contains(&"-stdlib=libc++".to_string()), "args={c_args:?}");
    assert!(!c_args.contains(&"-fcoroutines".to_string()), "args={c_args:?}");
    assert!(c_args.contains(&"-O2".to_string()), "args={c_args:?}");

    let hdr_entry = &db.entries[1];
    assert!(hdr_entry.is_c_source);
    assert!(hdr_entry.is_header_probe);
    let hdr_args = hdr_entry.arguments_for_profile(&cpp_profile, None);
    assert!(
        hdr_args.windows(2).any(|w| w == ["-x", "c-header"]),
        "hdr_args={hdr_args:?}"
    );
    assert!(hdr_args.contains(&"-std=c99".to_string()), "hdr_args={hdr_args:?}");

    // Unobserved `.c` files are tracked cleanly by `compute_unobserved_source_files`.
    let observed = BTreeSet::from(["src/codec.c".to_string(), "include/codec.h".to_string()]);
    let unobserved = compute_unobserved_source_files(&scope, &observed).unwrap();
    assert_eq!(unobserved, vec!["src/unobserved.c".to_string()]);
}

#[test]
fn libclang_extracts_pure_c11_source_and_matches_cpp_extern_c_caller() {
    let lib = match LibClang::load(None) {
        Ok(l) => l,
        Err(e) => {
            if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
                panic!("libclang required but unavailable: {e}");
            }
            eprintln!("skipping live libclang C11 test (libclang unavailable on host: {e})");
            return;
        }
    };

    let tmp = TempDir::new().unwrap();
    let root = tmp.path();
    fs::create_dir_all(root.join("include")).unwrap();
    fs::create_dir_all(root.join("src")).unwrap();

    // Pure C11 code that intentionally uses constructs illegal in C++:
    // - C++ keywords as identifiers (`class`, `new`, `template`)
    // - C99 `restrict` pointer qualifiers
    // - C99 designated initializers
    // - Implicit `void*` -> `unsigned char*` conversion
    fs::write(
        root.join("include/c11_codec.h"),
        r#"#ifndef C11_CODEC_H
#define C11_CODEC_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

int c11_encode(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap);
int c11_version(void);

#ifdef __cplusplus
}
#endif
#endif
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/c11_codec.c"),
        r#"#include "c11_codec.h"

struct codec_opts {
    size_t max_len;
    int flags;
};

int c11_encode(const uint8_t *restrict src, size_t src_len, uint8_t *restrict dst, size_t dst_cap) {
    int class = 0;
    size_t new = src_len;
    int template = 1;
    void *raw_dst = dst;
    uint8_t *typed_dst = raw_dst;
    struct codec_opts opts = { .max_len = dst_cap, .flags = template };
    if (!src || !typed_dst || new > opts.max_len) {
        return -1;
    }
    for (size_t i = 0; i < new; ++i) {
        typed_dst[i] = src[i];
    }
    return (int)new + class;
}

int c11_version(void) {
    return 11;
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/cpp_caller.cc"),
        r#"#include "c11_codec.h"

int call_codec(const uint8_t* in, size_t n, uint8_t* out, size_t cap) {
    return c11_encode(in, n, out, cap) + c11_version();
}
"#,
    )
    .unwrap();

    let db_json = serde_json::json!([
        {
            "directory": root.to_string_lossy(),
            "file": root.join("src/c11_codec.c").to_string_lossy(),
            "arguments": ["clang", "-std=c11", "-Iinclude", "-c", "src/c11_codec.c"]
        },
        {
            "directory": root.to_string_lossy(),
            "file": root.join("src/cpp_caller.cc").to_string_lossy(),
            "arguments": ["clang++", "-std=c++23", "-Iinclude", "-c", "src/cpp_caller.cc"]
        }
    ]);
    let db_path = root.join("compile_commands.json");
    fs::write(&db_path, serde_json::to_string_pretty(&db_json).unwrap()).unwrap();

    let scope = ScopeFilter::new(root, vec!["include".into(), "src".into()], vec![]).unwrap();
    let db = load_compile_commands(&db_path, &scope).unwrap();

    // Extract the pure C11 TU using a C++ profile (verifies auto-C detection without C++ flag injection).
    let cpp_profile = ProfileSpec::new(
        "c++23-dev",
        "c++23",
        "dev",
        vec!["-O2".into(), "-fno-rtti".into()],
    );
    let c_tu = lib
        .extract_translation_unit(&db.entries[0], &cpp_profile, &scope)
        .unwrap();
    assert_eq!(c_tu.status, "parsed", "C11 diagnostics: {:?}", c_tu.diagnostics);
    assert!(c_tu.diagnostics.iter().all(|d| d.severity < 3));

    let c_encode = c_tu
        .functions
        .iter()
        .find(|f| f.qualified_name == "c11_encode")
        .expect("c11_encode extracted from pure C11 TU");
    let c_ver = c_tu
        .functions
        .iter()
        .find(|f| f.qualified_name == "c11_version")
        .expect("c11_version extracted from pure C11 TU");

    // Extract the C++ caller TU with `extern "C"` declarations from `include/c11_codec.h`.
    let cpp_tu = lib
        .extract_translation_unit(&db.entries[1], &cpp_profile, &scope)
        .unwrap();
    assert_eq!(
        cpp_tu.status, "parsed",
        "C++ diagnostics: {:?}",
        cpp_tu.diagnostics
    );

    let cpp_extern_encode = cpp_tu
        .functions
        .iter()
        .find(|f| f.qualified_name == "c11_encode")
        .expect("extern \"C\" c11_encode must extract with clean name `c11_encode` (not `(anonymous)::c11_encode`)");
    let cpp_extern_ver = cpp_tu
        .functions
        .iter()
        .find(|f| f.qualified_name == "c11_version")
        .expect("extern \"C\" c11_version extracted cleanly");

    // Verify canonical ABI signatures from C11 library and C++ `extern "C"` caller match identically!
    assert!(
        abi_signatures_compatible(
            &cpp_extern_encode.canonical_signature,
            &c_encode.canonical_signature
        )
        .unwrap(),
        "C11 `{}` vs C++ extern \"C\" `{}`",
        c_encode.canonical_signature,
        cpp_extern_encode.canonical_signature
    );
    assert!(
        abi_signatures_compatible(
            &cpp_extern_ver.canonical_signature,
            &c_ver.canonical_signature
        )
        .unwrap(),
        "C11 `{}` vs C++ extern \"C\" `{}`",
        c_ver.canonical_signature,
        cpp_extern_ver.canonical_signature
    );
}
