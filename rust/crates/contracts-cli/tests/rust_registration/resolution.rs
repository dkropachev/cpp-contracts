use super::*;

// Keep the poll and both producers in one compiled crate. Use a second
// field for the optional registration and a smaller tag for publication.
pub(super) fn source() -> String {
    let mut src=SOURCE
        .replace("enum Phase { Empty, Queued(Option<Waker>), Complete }",
        "#[derive(Default)] pub enum Phase { #[default] Empty, Complete(String), Queued(u32,Option<Waker>) }")
        .replace("Phase::Queued(slot)","Phase::Queued(_,slot)");
    src.push_str(
        r#"
#[contract(ensures(true))]
pub fn deliver(lock:&Mutex<Phase>, message:String)->bool {
    let mut holder=enter(lock);
    match std::mem::take(&mut *holder) {
        Phase::Queued(_,signal)=>{
            *holder=Phase::Complete(message);
            drop(holder);
            if let Some(target)=signal {target.wake();}
            true
        }
        other=>{*holder=other;false}
    }
}
#[contract(ensures(true))]
pub fn sweep(locks:&[Mutex<Phase>], message:&String) {
    for lock in locks {
        let mut owner=enter(lock);
        if let Phase::Queued(_,field)=&mut *owner {
            let prior=field.take();
            *owner=Phase::Complete(message.clone());
            drop(owner);
            if let Some(callback)=prior {callback.wake();}
        }
    }
}
"#,
    );
    src
}

pub(super) fn check(
    root: &Path,
    pinned: &PinnedDriver,
    engine: &VerificationEngine<AnTTRunner>,
    cache: &RustMirProofCache,
) {
    use contracts_verify::rust_mir::progress::registration::resolution::Resolution;
    let original = source();
    fs::write(root.join("src/lib.rs"), format!("{original}\n{OBSERVE}")).unwrap();
    assert!(Command::new("cargo")
        .current_dir(root)
        .args([
            "test",
            "--locked",
            "--offline",
            "--lib",
            "--target-dir",
            "runtime"
        ])
        .status()
        .unwrap()
        .success());
    let mut previous = std::collections::BTreeMap::new();
    let file = root.join("src/lib.rs");
    for (i, (from, to)) in [
        ("", ""),
        ("", ""),
        ("target.wake();", "drop(target);"),
        ("callback.wake();", "drop(callback);"),
        (
            "target.wake();",
            "Waker::noop().wake_by_ref(); drop(target);",
        ),
        (
            "callback.wake();",
            "callback.wake_by_ref(); callback.wake();",
        ),
        (
            "drop(owner);\n            if let Some(callback)=prior {callback.wake();}",
            "if let Some(callback)=prior {callback.wake();} drop(owner);",
        ),
        (
            "*holder=Phase::Complete(message);",
            "*holder=Phase::Queued(1,None); drop(message);",
        ),
        (
            "let prior=field.take();",
            "let prior=Some(Waker::noop().clone());",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        assert!(original.contains(from));
        fs::write(&file, original.replace(from, to)).unwrap();
        let cargo = if i == 1 { "release" } else { "dev" };
        let profile = format!("rust-{cargo}");
        let cfg = DriverConfig {
            manifest_path: root.join("Cargo.toml"),
            packages: vec!["mailbox".into()],
            profile: cargo.into(),
            features: vec![],
            no_default_features: false,
            toolchain: Some(PINNED_NIGHTLY.into()),
            target_dir: root.join(format!("resolver{i}")),
            mode: DriverMode::Build,
            target_kind: RustTargetKind::Lib,
            extra_cfgs: vec![],
            rustflags: vec![],
        };
        let plan = build_driver_plan(
            &cfg,
            pinned.clone(),
            root.join(format!("resolution{i}.json")),
            generate_random_nonce().unwrap(),
        )
        .unwrap();
        let report = execute_driver_plan(&plan, cargo).unwrap();
        for raw in &report.extraction.functions {
            if !raw.qualified_name.ends_with("::deliver")
                && !raw.qualified_name.ends_with("::sweep")
            {
                continue;
            }
            let expect =
                i < 2 || (raw.qualified_name.ends_with("::deliver") != matches!(i, 2 | 4 | 7));
            if i == 0 {
                damaged_transfers(raw);
            }
            assert_eq!(
                Resolution::extract(raw, &raw.def_hash).is_some(),
                expect,
                "{} {i}",
                raw.qualified_name
            );
        }
        let verify = |c| {
            verify_rust_extraction_report_with_cache(&report, engine, &profile, None, c).unwrap()
        };
        let receipt = verify(Some(cache));
        assert_eq!(verify(Some(cache)), receipt);
        assert_eq!(verify(None), receipt);
        let mut count = 0;
        for v in &receipt.verdicts {
            let Some(unit) = report.units.iter().find(|u| u.id == v.target_id) else {
                panic!("missing unit")
            };
            let raw = &report.extraction.functions[unit.function_index];
            if !raw.qualified_name.ends_with("::deliver")
                && !raw.qualified_name.ends_with("::sweep")
            {
                continue;
            }
            let key = cache.compute_key(unit, &report).unwrap();
            let fresh = cache.lookup(&key).unwrap().unwrap();
            if i == 0 {
                previous.insert(raw.qualified_name.clone(), fresh.clone());
            }
            if let Some(r) = Resolution::extract(raw, &unit.id) {
                let proof = v
                    .conjunct_receipts
                    .iter()
                    .find(|p| r.matches(&unit.id, p))
                    .expect("missing resolution");
                assert!(proof.dual_kernel.terminal_passed);
                assert!(proof
                    .oantt_digests
                    .values()
                    .all(|x| x.axioms_count == 0 && x.holes_count == 0));
                assert!(!v.progress.discharged_by_safety);
                count += 1;
            } else {
                // A real proof for the previous implementation must not be
                // accepted even under the changed function's current key.
                let mut stale = previous[&raw.qualified_name].clone();
                stale.target_id = unit.id.clone();
                cache.store(&key, &stale).unwrap();
                let failure = verify_rust_extraction_report_with_cache(
                    &report,
                    engine,
                    &profile,
                    Some(&unit.id),
                    Some(cache),
                )
                .unwrap_err();
                assert!(failure.to_string().contains(&unit.id), "{failure}");
                cache.store(&key, &fresh).unwrap();
            }
        }
        assert_eq!(count, if i < 2 { 2 } else { 1 });
        eprintln!(
            "resolution case {i} matched uncached and cached reports {}",
            receipt.receipt_sha256
        );
    }
}

fn damaged_transfers(raw: &contracts_frontend_rust::RawRustFunction) {
    use contracts_verify::rust_mir::progress::registration::resolution::Resolution;
    for damage in [
        "missing",
        "field",
        "wake-input",
        "publish",
        "provider",
        "drop",
        "branches",
    ] {
        let mut changed = raw.clone();
        let facts = &mut changed.mir_safety["waker_resolution"];
        let blocks = facts["blocks"].as_array_mut().unwrap();
        match damage {
            "missing" => {
                blocks.pop().unwrap();
            }
            "field" => {
                let slot = &mut blocks.iter_mut().find(|b| !b["slot"].is_null()).unwrap()["slot"];
                assert_eq!(slot["field"], 1);
                slot["field"] = 0.into();
            }
            "wake-input" | "provider" => {
                let call = &mut blocks
                    .iter_mut()
                    .find(|b| b["call"]["role"] == "wake")
                    .unwrap()["call"];
                if damage == "wake-input" {
                    call["args"][0] = 0.into();
                } else {
                    call["resolved_provider"] = "different".into();
                }
            }
            "drop" => {
                let b = blocks.iter_mut().find(|b| !b["dispose"].is_null()).unwrap();
                b["dispose"] = 0.into();
            }
            "publish" => {
                let op = blocks
                    .iter_mut()
                    .flat_map(|b| b["ops"].as_array_mut().unwrap())
                    .find(|op| op[0] == "publish")
                    .unwrap();
                op[1] = 0.into();
            }
            _ => {
                let some = facts["some"].take();
                facts["some"] = facts["none"].take();
                facts["none"] = some;
            }
        }
        assert!(
            Resolution::extract(&changed, &raw.def_hash).is_none(),
            "{damage}"
        );
    }
}

const OBSERVE: &str = r#"
#[test]
fn callbacks_see_final_state_after_unlock() {
    use std::sync::{Arc,atomic::{AtomicUsize,Ordering::SeqCst}};
    struct Observer(Arc<Mutex<Phase>>,AtomicUsize);
    impl std::task::Wake for Observer {
        fn wake(self:Arc<Self>) {
            let locked=self.0.try_lock().expect("wake under guard");
            assert!(matches!(&*locked,Phase::Complete(text) if text=="reply"));
            self.1.fetch_add(1,SeqCst);
        }
    }
    for batch in [false,true] {
        for polls in 0..=2 {
            let slot=Arc::new(Mutex::new(Phase::Queued(8,None)));
            let observers=[0,1].map(|_|Arc::new(Observer(slot.clone(),AtomicUsize::new(0))));
            for observer in observers.iter().take(polls) {
                let waker=Waker::from(observer.clone());
                assert!(Cell {phase:&slot}.step(&mut Context::from_waker(&waker)).is_pending());
            }
            if batch { sweep(std::slice::from_ref(slot.as_ref()),&"reply".to_owned()); }
            else { assert!(deliver(&slot,"reply".to_owned())); }
            assert!(matches!(*slot.lock().unwrap(),Phase::Complete(_)));
            for (index,o) in observers.iter().enumerate() {
                assert_eq!(o.1.load(SeqCst),usize::from(index+1==polls));
            }
        }
    }
}
"#;
