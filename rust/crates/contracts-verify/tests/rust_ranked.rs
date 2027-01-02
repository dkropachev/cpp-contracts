//! Compile actual programs. Changing an edge must invalidate the whole
//! affected derivation, even when a recursive caller's own MIR is unchanged.
use contracts_antt::{AnTTRunner, AnTTToolchain};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig, DriverMode,
    PinnedDriver, RustTargetKind, PINNED_NIGHTLY,
};
use contracts_schema::ProofStatus;
use contracts_verify::{
    rust_mir::{
        cache::RustMirProofCache, progress::CFG_RETURNS,
        source::verify_rust_extraction_report_with_cache,
    },
    VerificationEngine,
};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
use cpp_contracts_macros::contract;
#[contract(ensures(true))]
pub fn walk(mut s:&[u8]) -> &[u8] { while let [_,tail @ ..] = s {s=tail;} s }
#[contract(ensures(true), decreases(outer))]
pub fn nested(mut outer: u32, width: u32) -> u32 {
    while outer > 0 {
        let mut inner = width;
        while inner > 0 {inner -= 1;}
        outer -= 1;
    }
    outer
}
#[contract(ensures(true))]
pub fn even(n:u32)->bool { if n == 0 {true} else { odd(n-1) } }
#[contract(ensures(true))]
pub fn odd(n:u32)->bool { if n == 0 {false} else { even(n-1) } }
#[contract(requires(x > 0), ensures(true))]
pub fn positive(x: u32) -> u32 { x }
#[contract(ensures(true))]
pub fn bad_call() -> u32 { positive(0) }
#[contract(ensures(true))]
pub fn continual() -> ! { loop {} }
#[contract(exits(unwind), decreases(n))]
pub fn changing(mut n:u8) -> u8 { while n > 0 { n -= 1; } n }
#[contract(exits(unwind))]
pub async fn scheduled() -> u8 { std::future::ready(7).await }
#[contract(ensures(true), decreases(n),
    progress(assumes(runnable_eventually_polled,wake_eventually_delivered),eventually(Polled)))]
pub async fn two_goals(n: u8, f: impl std::future::Future<Output=u8>) -> u8 { if n == 0 { return n; } f.await }
"#;

#[test]
#[ignore = "requires RUSTC_RECEIPT_DRIVER and both AnTT kernels"]
fn rank_must_decrease_on_each_live_edge() {
    let bin = std::env::var("RUSTC_RECEIPT_DRIVER").unwrap();
    let pinned = PinnedDriver::locate_and_pin(Path::new(&bin), None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let macros = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../contracts-macros")
        .canonicalize()
        .unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"
[package]
name = "descent"
version = "0.1.0"
edition = "2021"
[dependencies]
cpp-contracts-macros = {{ path = {macros:?} }}
"#
        ),
    )
    .unwrap();
    let file = root.join("src/lib.rs");
    fs::write(&file, SOURCE).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let engine = VerificationEngine::new(AnTTRunner::new(AnTTToolchain::discover().unwrap()));
    let cache = RustMirProofCache::open(
        root.join("cache"),
        contracts_schema::sha256_file(Path::new(&bin)).unwrap(),
        &engine,
    )
    .unwrap();
    let mut initial = None;
    let mut walk_key = None;
    for (i, (from, to, blocked)) in [
        ("s=tail;", "s=tail;", &[][..]),
        ("ready(7)", "ready(8)", &[]),
        ("decreases(outer)", "decreases(width)", &["nested"]),
        ("s=tail;", "let _ = tail; continue;", &["walk"]),
        ("inner -= 1;", "inner = inner.wrapping_add(1);", &["nested"]),
        (
            "outer -= 1;",
            "if width == 0 { continue; } outer -= 1;",
            &["nested"],
        ),
        ("even(n-1)", "even(n)", &["even", "odd"]),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(&file, SOURCE.replace(from, to)).unwrap();
        let cfg = DriverConfig {
            manifest_path: root.join("Cargo.toml"),
            packages: vec!["descent".into()],
            profile: "dev".into(),
            features: vec![],
            no_default_features: false,
            toolchain: Some(PINNED_NIGHTLY.into()),
            target_dir: root.join(format!("target{i}")),
            mode: DriverMode::Build,
            target_kind: RustTargetKind::Lib,
            extra_cfgs: vec![],
            rustflags: vec![],
        };
        let plan = build_driver_plan(
            &cfg,
            pinned.clone(),
            root.join(format!("result{i}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, "dev").unwrap();
        let run = |cache| {
            verify_rust_extraction_report_with_cache(&report, &engine, "rust-dev", None, cache)
                .unwrap()
        };
        if i <= 1 {
            let walk = report
                .units
                .iter()
                .find(|u| {
                    report.extraction.functions[u.function_index].qualified_name == "descent::walk"
                })
                .unwrap();
            let key = cache.compute_key(walk, &report).unwrap();
            if i == 0 {
                walk_key = Some(key);
            } else {
                // The loop body is unchanged, but the provider named in its
                // ranked induction project changed with the sibling's source.
                assert_ne!(walk_key.as_ref(), Some(&key));
                assert!(cache.lookup(&key).unwrap().is_none());
            }
        }
        let actual = run(Some(&cache));
        assert_eq!(actual.target_count, 10);
        for v in &actual.verdicts {
            let name = v.qualified_name.strip_prefix("descent::").unwrap();
            if name == "bad_call" {
                assert_eq!(v.proof_status, ProofStatus::Violated, "{v:?}");
                assert_eq!(v.progress.outcome, ProofStatus::Unproved);
                assert!(v.conjunct_receipts.is_empty());
                let filtered = verify_rust_extraction_report_with_cache(
                    &report,
                    &engine,
                    "rust-dev",
                    Some(&v.target_id),
                    Some(&cache),
                )
                .unwrap();
                assert_eq!(filtered.verdicts.len(), 1);
                assert_eq!(filtered.verdicts[0].progress.outcome, ProofStatus::Unproved);
                assert_eq!(filtered.verdicts[0].proof_status, ProofStatus::Violated);
                continue;
            }
            if matches!(name, "changing" | "scheduled" | "two_goals") {
                assert!(v.proof_status.is_discharged(), "{v:?}");
                assert_eq!(v.progress.outcome, ProofStatus::Unproved, "{v:?}");
                continue;
            }
            if name == "continual" {
                assert_eq!(v.progress.outcome, ProofStatus::Unproved);
                assert!(
                    v.diagnostic
                        .as_deref()
                        .unwrap()
                        .contains("declared non-returning loop"),
                    "{v:?}"
                );
                continue;
            }
            let proved = !blocked.contains(&name);
            if !proved {
                let reason = v.diagnostic.as_deref().unwrap_or_default();
                assert!(
                    reason.contains("backedges")
                        || reason.contains("local call")
                        || reason.contains("natural predecessor"),
                    "{reason}"
                );
            }
            assert_eq!(
                v.progress.outcome == ProofStatus::Proved,
                proved,
                "case {i} {name} {:?} {:?} {:?}",
                v.proof_status,
                v.diagnostic,
                report
                    .extraction
                    .functions
                    .iter()
                    .map(|f| (
                        &f.qualified_name,
                        &f.mir_safety["loop_progress"],
                        &f.mir_safety["asserts"]
                    ))
                    .collect::<Vec<_>>()
            );
            assert_eq!(
                v.conjunct_receipts
                    .iter()
                    .any(|r| r.dual_kernel.shown_theorems == [CFG_RETURNS]
                        && r.dual_kernel.terminal_passed
                        && !r.allow_axioms_used
                        && !r.allow_holes_used),
                proved
            );
        }
        assert_eq!(run(None).receipt_sha256, actual.receipt_sha256);
        assert_eq!(run(Some(&cache)).receipt_sha256, actual.receipt_sha256);
        let unit = report
            .units
            .iter()
            .find(|u| {
                report.extraction.functions[u.function_index].qualified_name == "descent::even"
            })
            .unwrap();
        let key = cache.compute_key(unit, &report).unwrap();
        let original = cache.lookup(&key).unwrap().unwrap();
        if i == 0 {
            initial = Some(original.clone());
            let mut omitted = original.clone();
            omitted
                .conjunct_receipts
                .retain(|r| r.dual_kernel.shown_theorems != [CFG_RETURNS]);
            omitted.theorem_names.retain(|n| n != CFG_RETURNS);
            cache.store(&key, &omitted).unwrap();
        } else if blocked.contains(&"even") {
            // A real, sealed proof of the original caller no longer covers
            // the changed recursive callee, even under a fresh cache key.
            let mut substituted = initial.clone().unwrap();
            substituted.target_id = unit.id.clone();
            cache.store(&key, &substituted).unwrap();
        } else {
            continue;
        }
        let error = verify_rust_extraction_report_with_cache(
            &report,
            &engine,
            "rust-dev",
            Some(&unit.id),
            Some(&cache),
        )
        .unwrap_err();
        assert!(error.to_string().contains("progress"), "{error}");
        cache.store(&key, &original).unwrap();
    }
    finite_calls_need_all_branches_and_exact_callee_bodies(root, &pinned, &engine, &cache);
}

const CHECKED_OPERATIONS: &str = r#"
#[contract(ensures(true))]
pub fn rotate(x:u16) -> u16 { (x << 3) | (x >> 13) }
#[contract(ensures(true))]
pub fn bits(x:u64) -> i64 { -((x & 49) as i64) }
#[contract(ensures(true))]
pub fn combined(x:u8) -> i8 { -(((x >> 2) & 31) as i8) }
#[contract(ensures(true))]
pub fn forwarded_bits(x:u64) -> i64 { bits(x) }
#[contract(ensures(true))]
pub fn signed_mask(x:u8) -> i8 { -((x & 128) as i8) }
#[contract(ensures(true))]
pub fn variable(x:u16, n:u32) -> u16 { x << n }
#[contract(ensures(true))]
pub fn unchecked_tail(x:u8) -> u8 { let y = x >> 1; if y == 0 { loop {} } y }
#[contract(ensures(true))]
pub fn replaced(x:u16) -> i16 {
    let mut n = (x & 31) as i16;
    if x == 32 { n = i16::MIN; }
    -n
}
"#;

fn finite_calls_need_all_branches_and_exact_callee_bodies(
    root: &Path,
    pinned: &PinnedDriver,
    engine: &VerificationEngine<AnTTRunner>,
    cache: &RustMirProofCache,
) {
    // External items have optimized MIR without local HIR block markers.
    // Exercise both a noninitial union field and a fully inlinable unsafe
    // callee that leaves no raw pointer operation in its caller.
    let package = root.join("support");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::write(
        package.join("Cargo.toml"),
        r#"
[package]
name = "support"
version = "0.1.0"
edition = "2021"
"#,
    )
    .unwrap();
    fs::write(
        package.join("src/lib.rs"),
        r#"
pub union Cell { pub first: u32, pub second: u32 }
pub struct Outer(pub Cell);
#[inline(always)]
pub fn read(value:&Outer) -> u32 { unsafe { value.0.second } }
#[inline(always)]
unsafe fn hidden(value: u32) -> u32 { value }
#[inline(always)]
pub fn wrapped(value: u32) -> u32 { unsafe { hidden(value) } }
#[inline(always)]
pub fn keep<T: Copy>(value:T) -> T { value }
"#,
    )
    .unwrap();
    let manifest = root.join("Cargo.toml");
    let mut contents = fs::read_to_string(&manifest).unwrap();
    contents.push_str("support = { path = \"support\" }\n");
    fs::write(manifest, contents).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args(["generate-lockfile", "--offline"])
        .status()
        .unwrap()
        .success());
    let source = r#"
use cpp_contracts_macros::contract;
#[contract(ensures(true))]
pub fn relay<T: Copy>(n:T, stop:bool) -> T { if stop { n } else { n } }
#[contract(ensures(true))]
pub fn route(input:Option<u16>, stop:bool)->u16 {
    match input { Some(n) => relay(n, stop), None => 7 }
}
#[contract(ensures(true))]
pub fn contains(input:&Option<u16>)->bool { input.is_some() }
#[contract(ensures(true))]
pub fn unknown(callback:fn()->u8)->u8 { callback() }
#[contract(ensures(true))]
pub fn local(n:u16) -> u16 { n }
#[contract(ensures(true))]
pub fn forwarded(n:u16) -> u16 { local(n) }
#[contract(ensures(true), decreases(n))]
pub fn named_rank(n:u16) -> u16 { local(n) }
#[contract(exits(unwind))]
pub fn allowed(input:&Option<u16>)->bool { input.is_some() }
#[contract(ensures(true))]
pub fn union_read(x:&support::Outer) -> u32 { support::read(x) }
#[contract(ensures(true))]
pub fn unsafe_chain(x:u32) -> u32 { support::wrapped(x) }
#[contract(ensures(true))]
pub fn dependency(x:u32) -> u32 { support::keep(x) }
#[contract(ensures(true))]
pub fn remaining(x:usize, used:usize) -> usize { x.saturating_sub(used) }
#[contract(ensures(true))]
pub fn double(x:u8, y:u8) -> u8 { x.saturating_sub(y).saturating_sub(1) }
#[contract(ensures(true))]
pub fn diverges(x:u16, y:u16) -> u16 {
    let n = x.saturating_sub(y);
    if n == 0 { loop {} } else { n }
}
"#;
    let file = root.join("src/lib.rs");
    for profile in ["dev", "release"] {
        let name = format!("rust-{profile}");
        let mut first = None;
        for (i, expr) in ["n", "loop {}", "panic!()", "relay(n, stop)"]
            .into_iter()
            .enumerate()
        {
            let mut program = source.replace("stop { n }", &format!("stop {{ {expr} }}"));
            // Check the arithmetic examples once per profile. The remaining
            // builds mutate the unrelated generic callee.
            if i == 0 {
                program.push_str(CHECKED_OPERATIONS);
            }
            fs::write(&file, program).unwrap();
            let cfg = DriverConfig {
                manifest_path: root.join("Cargo.toml"),
                packages: vec!["descent".into()],
                profile: profile.into(),
                features: vec![],
                no_default_features: false,
                toolchain: Some(PINNED_NIGHTLY.into()),
                target_dir: root.join(format!("target-{profile}-{i}")),
                mode: DriverMode::Build,
                target_kind: RustTargetKind::Lib,
                extra_cfgs: vec![],
                rustflags: vec![],
            };
            let plan = build_driver_plan(
                &cfg,
                pinned.clone(),
                root.join(format!("result-{profile}-{i}.json")),
                generate_random_nonce().unwrap(),
            )
            .unwrap();
            let report = execute_driver_plan(&plan, profile).unwrap();
            for (name, available) in [
                ("dependency", true),
                ("union_read", false),
                ("unsafe_chain", false),
            ] {
                let raw = report
                    .extraction
                    .functions
                    .iter()
                    .find(|f| f.qualified_name == format!("descent::{name}"))
                    .unwrap();
                let graph = &raw.mir_safety["finite_returns"];
                assert_eq!(graph.is_array(), available, "{profile} {name} {graph}");
                if available {
                    assert_eq!(graph[0]["stage"], "optimized_mir");
                }
            }
            let run = |cache| {
                verify_rust_extraction_report_with_cache(&report, engine, &name, None, cache)
                    .unwrap()
            };
            let actual = run(Some(cache));
            assert_eq!(actual.receipt_sha256, run(None).receipt_sha256);
            assert_eq!(actual.receipt_sha256, run(Some(cache)).receipt_sha256);
            let route = report
                .units
                .iter()
                .find(|u| {
                    report.extraction.functions[u.function_index].qualified_name == "descent::route"
                })
                .unwrap();
            for (suffix, proved) in [
                ("route", i == 0),
                ("remaining", true),
                ("double", true),
                ("diverges", false),
                ("contains", true),
                ("forwarded", true),
                ("named_rank", false),
                ("unknown", false),
                ("allowed", false),
                ("union_read", false),
                ("unsafe_chain", false),
            ]
            .into_iter()
            .chain(
                [
                    ("rotate", true),
                    ("bits", true),
                    ("combined", true),
                    ("forwarded_bits", true),
                    ("signed_mask", profile == "release"),
                    ("variable", profile == "release"),
                    ("replaced", profile == "release"),
                    ("unchecked_tail", false),
                ]
                .into_iter()
                .filter(|_| i == 0),
            ) {
                let v = actual
                    .verdicts
                    .iter()
                    .find(|v| v.qualified_name == format!("descent::{suffix}"))
                    .unwrap();
                assert_eq!(
                    v.progress.outcome == ProofStatus::Proved,
                    proved,
                    "{name} {suffix} {expr} {:?} {:?}",
                    v.proof_status,
                    v.diagnostic
                );
                assert!(!v.progress.discharged_by_safety);
                assert_eq!(
                    v.conjunct_receipts
                        .iter()
                        .any(|r| r.dual_kernel.shown_theorems == [CFG_RETURNS]
                            && r.dual_kernel.terminal_passed
                            && !r.allow_axioms_used
                            && !r.allow_holes_used),
                    proved
                );
            }
            let key = cache.compute_key(route, &report).unwrap();
            let valid = cache.lookup(&key).unwrap().unwrap();
            if i == 0 {
                if profile == "dev" {
                    check_guard_mutations(&report, engine, &name);
                }
                let remaining = report
                    .units
                    .iter()
                    .find(|u| {
                        report.extraction.functions[u.function_index].qualified_name
                            == "descent::remaining"
                    })
                    .unwrap();
                for key in ["mir", "provider", "definition", "width", "target"] {
                    let mut damaged = report.clone();
                    let raw = &mut damaged.extraction.functions[remaining.function_index];
                    let op =
                        &mut raw.mir_safety["finite_returns"][0]["blocks"][0][1]["SaturatingSub"];
                    assert!(op[key].is_string() || op[key].is_number(), "{op}");
                    op[key] = match key {
                        "width" => 17.into(),
                        "target" => 0.into(),
                        _ => "".into(),
                    };
                    let bad = verify_rust_extraction_report_with_cache(
                        &damaged,
                        engine,
                        &name,
                        Some(&remaining.id),
                        None,
                    )
                    .unwrap();
                    assert_eq!(
                        bad.verdicts[0].progress.outcome,
                        ProofStatus::Unproved,
                        "corrupt saturating subtraction {key}"
                    );
                }
                // Damage the real extraction independently of the source
                // mutations below. No stale receipt can repair a lost edge.
                for damage in [
                    "tag",
                    "duplicate",
                    "site",
                    "callee",
                    "substitution",
                    "cycle",
                    "continuation",
                ] {
                    let mut damaged = report.clone();
                    let graphs = &mut damaged.extraction.functions[route.function_index].mir_safety
                        ["finite_returns"];
                    let [helper, caller] = graphs.as_array_mut().unwrap().as_mut_slice() else {
                        panic!("unexpected graph {graphs}")
                    };
                    let rows = &mut caller["blocks"];
                    match damage {
                        "tag" => rows[0][1]["Switch"]["exhaustive"]["tags"][1] = "2".into(),
                        "duplicate" => rows[0][1]["Switch"]["arms"][1][0] = "0".into(),
                        "site" => {
                            let call = rows
                                .as_array_mut()
                                .unwrap()
                                .iter_mut()
                                .find_map(|row| row[1].get_mut("Call"))
                                .unwrap();
                            call["provider"] = "wrong provider".into();
                        }
                        "callee" => helper["provider"] = "wrong provider".into(),
                        "substitution" => helper["substitution"] = "wrong substitution".into(),
                        "cycle" => helper["blocks"][0][1]["Switch"]["otherwise"] = 0.into(),
                        _ => {
                            rows.as_array_mut().unwrap().pop();
                        }
                    }
                    let bad = verify_rust_extraction_report_with_cache(
                        &damaged,
                        engine,
                        &name,
                        Some(&route.id),
                        None,
                    )
                    .unwrap();
                    assert_eq!(
                        bad.verdicts[0].progress.outcome,
                        ProofStatus::Unproved,
                        "{damage}"
                    );
                }
                first = Some((key, valid));
                continue;
            }
            // The source of the caller is unchanged. Replay must still
            // check the changed helper even under the correct new key.
            let (original_key, original) = first.as_ref().unwrap();
            assert_ne!(original_key, &key);
            let mut stale = original.clone();
            stale.target_id = route.id.clone();
            cache.store(&key, &stale).unwrap();
            let error = verify_rust_extraction_report_with_cache(
                &report,
                engine,
                &name,
                Some(&route.id),
                Some(cache),
            )
            .unwrap_err();
            assert!(error.to_string().contains("progress"), "{error}");
            cache.store(&key, &valid).unwrap();
        }
    }
}

fn check_guard_mutations(
    report: &contracts_frontend_rust::RustExtractionReport,
    engine: &VerificationEngine<AnTTRunner>,
    profile: &str,
) {
    for (function, cases) in [
        (
            "descent::forwarded_bits",
            &["omitted", "substituted", "inventory"][..],
        ),
        (
            "descent::combined",
            &["shift", "width", "negate", "edge", "omission", "count"][..],
        ),
    ] {
        let target = report
            .units
            .iter()
            .find(|u| report.extraction.functions[u.function_index].qualified_name == function)
            .unwrap();
        for &damage in cases {
            let mut changed = report.clone();
            let mir = &mut changed.extraction.functions[target.function_index].mir_safety;
            let graph = &mut mir["finite_returns"][0];
            let blocks = &mut graph["blocks"];
            if function == "descent::forwarded_bits" {
                // Here the first graph is the callee. The caller has no guards of its own.
                assert_eq!(blocks[0][1]["MaskedNegation"]["mask"], 49);
                match damage {
                    "omitted" => blocks[0][1] = serde_json::json!({"Jump":1}),
                    "substituted" => blocks[0][1]["MaskedNegation"]["mask"] = 48.into(),
                    _ => graph["checked_asserts"] = serde_json::json!([]),
                }
            } else {
                assert_eq!(blocks[0][1]["ConstantShift"]["amount"], 2);
                assert_eq!(blocks[1][1]["MaskedNegation"]["mask"], 31);
                match damage {
                    "shift" => blocks[0][1]["ConstantShift"]["amount"] = 8.into(),
                    "width" => blocks[1][1]["MaskedNegation"]["width"] = 7.into(),
                    "negate" => blocks[1][1]["MaskedNegation"]["mask"] = 128.into(),
                    "edge" => blocks[1][1]["MaskedNegation"]["target"] = 0.into(),
                    "omission" => blocks[1][1] = serde_json::json!({"Jump":2}),
                    _ => mir["discharged_asserts"] = 0.into(),
                }
            }
            let bad = verify_rust_extraction_report_with_cache(
                &changed,
                engine,
                profile,
                Some(&target.id),
                None,
            )
            .unwrap();
            assert_eq!(
                bad.verdicts[0].progress.outcome,
                ProofStatus::Unproved,
                "{function} {damage}"
            );
        }
    }
}
