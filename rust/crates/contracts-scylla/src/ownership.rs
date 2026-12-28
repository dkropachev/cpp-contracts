//! Background task registration, projected from the compiler's MIR operands and exits.
//! The projection starts when spawn returns a join handle. It assumes wrapping
//! cannot unwind and dropping the guard requests abort. It says nothing about
//! executor service or termination.

mod mir;

use crate::{canonical_digest, Result};
use mir::{index, items, Path};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

const TRACK: &str = "utils::background_tasks::BackgroundTasks::spawn";
const LOCK_REGISTRY: &str = "utils::background_tasks::BackgroundTasks::lock_registry";
const PUSH: &str = "utils::background_tasks::Registry::push";
const STOP: &str = "utils::background_tasks::BackgroundTasks::stop_all_no_wait";
const LOCK: &str = "std::sync::MutexGuard<'_, utils::background_tasks::Registry>";
const GUARD: &str = "tokio_util::task::AbortOnDropHandle<()>";
const DEREF: &str = "std::ops::Deref::deref";
const DEREF_MUT: &str = "std::ops::DerefMut::deref_mut";
const STEPS: [&str; 5] = ["joined", "wrap", "access", "borrow", "insert"];

/// Check both stopped and live registration, including the paths through
/// registry compaction and shutdown. Bind the result to all four definitions.
pub fn registration(profile: &Value) -> Result<Value> {
    let definitions = profile["definitions"]
        .as_object()
        .ok_or("missing compiler definitions")?;
    let mut methods = BTreeMap::new();
    let mut compiler = BTreeMap::new();
    for name in [TRACK, LOCK_REGISTRY, PUSH, STOP] {
        let full = format!("scylla::{name}");
        let mut matches = definitions.iter().filter(|(_, row)| row["name"] == full);
        let (key, row) = matches.next().ok_or_else(|| format!("missing {full}"))?;
        if key.is_empty() || matches.next().is_some() {
            return Err(format!("ambiguous definition of {full}"));
        }
        methods.insert(name, (key.as_str(), row));
        compiler.insert(key, canonical_digest(row)?);
    }
    let start = |name: &str, arguments| {
        let row = methods[name].1;
        mir::validate(row, name, &methods)?;
        Path::new(&row["cleanup_effects"], arguments)
    };
    lock_registry(start(LOCK_REGISTRY, 1)?)?;
    registry_push(start(PUSH, 2)?, &methods[PUSH].1["cleanup_effects"])?;
    stop_all(start(STOP, 1)?)?;
    let (id, row) = methods[TRACK];
    let (path, handoff) = spawn(start(TRACK, 2)?)?;
    let cleanup = guarded_drops(row, &path, handoff)?;
    Ok(json!({"id":id, "compiler":compiler, "path":path, "cleanup":cleanup, "handoff":handoff}))
}

fn lock_registry(mut p: Path<'_>) -> Result<()> {
    p.call(
        "core",
        DEREF,
        json!([{"ref":["self","*",".registry"]}]),
        "registry",
    )?;
    p.call(
        "std",
        "std::sync::Mutex::<T>::lock",
        json!([{"ref":["registry","*"]}]),
        "result",
    )?;
    p.call(
        "core",
        "std::result::Result::<T, E>::unwrap_or_else",
        json!(["result", {"function":"std::sync::PoisonError::<T>::into_inner"}]),
        "lock",
    )?;
    p.finish(json!("lock"))
}

fn registry_push(mut p: Path<'_>, graph: &Value) -> Result<()> {
    let predicate = format!("{PUSH}::{{closure#0}}");
    let [closure] = items(&graph["closures"])? else {
        return Err("missing unique compaction predicate".into());
    };
    if closure["def_path"] != predicate {
        return Err("wrong compaction predicate".into());
    }
    let mut check = Path::new(&closure["effects"], 2)?;
    check.call(
        "tokio",
        "tokio::task::AbortHandle::is_finished",
        json!([{"ref":["input","*"]}]),
        "finished",
    )?;
    check.finish(json!({"operation":"Not", "args":["finished"]}))?;

    let handles = json!({"ref":["self","*",".handles"]});
    let write = json!({"mut":["self","*",".handles"]});
    let len = "std::vec::Vec::<T, A>::len";
    p.call("alloc", len, json!([handles]), "length")?;
    p.call(
        "alloc",
        "std::vec::Vec::<T, A>::capacity",
        json!([handles]),
        "capacity",
    )?;
    let (mut spare, mut full) = p.test(json!({"operation":"Eq","args":["length","capacity"]}))?;
    full.call(
        "alloc",
        "std::vec::Vec::<T, A>::retain",
        json!([write, {"closure":predicate,"captures":[]}]),
        "retained",
    )?;
    full.call("alloc", len, json!([handles]), "live")?;
    full.call(
        "alloc",
        "std::vec::Vec::<T, A>::reserve",
        json!([write, "live"]),
        "reserved",
    )?;
    spare.jump()?;
    full.jump()?;
    for mut route in [spare, full] {
        route.call(
            "alloc",
            "std::vec::Vec::<T, A>::push",
            json!([write, "input"]),
            "inserted",
        )?;
        route.finish(json!("unit"))?;
    }
    Ok(())
}

fn stop_all(mut p: Path<'_>) -> Result<()> {
    p.call(
        "scylla",
        LOCK_REGISTRY,
        json!([{"ref":["self","*"]}]),
        "lock",
    )?;
    p.call("core", DEREF_MUT, json!([{"mut":["lock"]}]), "current")?;
    p.expect_write(json!(["current", "*", ".stopped"]), json!(true));
    p.call("core", DEREF_MUT, json!([{"mut":["lock"]}]), "registry")?;
    p.call(
        "core",
        "std::mem::take",
        json!([{"mut":["registry","*",".handles"]}]),
        "handles",
    )?;
    p.release("lock", LOCK)?;
    p.call(
        "core",
        "std::iter::IntoIterator::into_iter",
        json!(["handles"]),
        "iterator",
    )?;
    p.jump()?;
    let header = p.clone();
    p.call(
        "core",
        "std::iter::Iterator::next",
        json!([{"mut":["iterator"]}]),
        "next",
    )?;
    let (mut empty, mut some) = p.option("next")?;
    some.call(
        "tokio",
        "tokio::task::AbortHandle::abort",
        json!([{"ref":[["next","Some",0]]}]),
        "aborted",
    )?;
    some.release(json!(["next", "Some", 0]), "tokio::task::AbortHandle")?;
    some.jump()?;
    some.restart(&header, &["iterator", "self"])?;
    empty.release("iterator", "std::vec::IntoIter<tokio::task::AbortHandle>")?;
    empty.call(
        "tokio_util",
        "tokio_util::task::TaskTracker::close",
        json!([{"ref":["self","*",".tracker"]}]),
        "closed",
    )?;
    empty.finish(json!("unit"))
}

fn task(variant: &str, fields: Value) -> Value {
    json!({"type":"utils::background_tasks::TaskHandle", "variant":"TaskHandle",
        "fields":[{"type":"std::option::Option","variant":variant,"fields":fields}]})
}

fn spawn(mut p: Path<'_>) -> Result<(BTreeMap<&'static str, usize>, usize)> {
    let lock = p.call(
        "scylla",
        LOCK_REGISTRY,
        json!([{"ref":["self","*"]}]),
        "lock",
    )?;
    p.call("core", DEREF, json!([{"ref":["lock"]}]), "registry")?;
    let (mut live, mut stopped) = p.test(json!(["registry", "*", ".stopped"]))?;
    stopped.release("lock", LOCK)?;
    stopped.release("input", "F")?;
    stopped.finish(task("None", json!([])))?;

    let joined = live.call(
        "tokio_util",
        "tokio_util::task::TaskTracker::spawn",
        json!([{"ref":["self","*",".tracker"]},"input"]),
        "join",
    )?;
    let wrap = live.call(
        "tokio_util",
        "tokio_util::task::AbortOnDropHandle::<T>::new",
        json!(["join"]),
        "guard",
    )?;
    let held = [(lock, "lock"), (wrap, "guard")];
    let access = live.call("core", DEREF_MUT, json!([{"mut":["lock"]}]), "owner")?;
    live.holds(&held)?;
    let borrow = live.call(
        "tokio_util",
        "tokio_util::task::AbortOnDropHandle::<T>::abort_handle",
        json!([{"ref":["guard"]}]),
        "abort",
    )?;
    live.holds(&held)?;
    let insert = live.call(
        "scylla",
        PUSH,
        json!([{"mut":["owner","*"]},"abort"]),
        "inserted",
    )?;
    live.holds(&held)?;
    let handoff = live.release("lock", LOCK)?;
    live.jump()?;
    live.finish(task("Some", json!(["guard"])))?;
    let path = STEPS
        .into_iter()
        .zip([joined, wrap, access, borrow, insert])
        .collect();
    Ok((path, handoff))
}

fn guarded_drops(
    row: &Value,
    path: &BTreeMap<&str, usize>,
    handoff: usize,
) -> Result<BTreeMap<&'static str, [usize; 2]>> {
    let blocks = items(&row["cleanup_effects"]["blocks"])?;
    let flow = items(&row["boundaries"]["exit_flow"][0])?;
    let lock = index(&blocks[0]["dest"])?;
    let guard = index(&blocks[path["wrap"]]["dest"])?;
    if blocks[path["wrap"]]["args"] != json!([{"move":[blocks[path["joined"]]["dest"]]}]) {
        return Err("guard did not consume the join handle".into());
    }
    // Ownership must already have reached the return slot when the normal
    // unlock starts. Checking only the eventual return would miss a late move.
    let success = &blocks[handoff];
    let moves: Vec<_> = items(&success["statements"])?
        .iter()
        .filter(|s| s.get("dest").is_some())
        .collect();
    if success["local"] != lock
        || moves.len() != 3
        || moves[0]["value"] != json!({"move":[guard]})
        || moves[2]["dest"] != json!([0])
        || moves
            .windows(2)
            .any(|pair| pair[1]["value"]["fields"] != json!([{"move":pair[0]["dest"]}]))
    {
        return Err("guard was not moved to caller before unlock".into());
    }
    let mut cleanup = BTreeMap::new();
    for &name in &STEPS[2..] {
        let pc = path[name];
        let drop_guard =
            index(&flow[pc]["unwind"]).map_err(|_| format!("missing guarded unwind at {name}"))?;
        let drop_lock = mir::cleanup_drop(blocks, flow, drop_guard, guard, GUARD)?;
        mir::cleanup_drop(blocks, flow, drop_lock, lock, LOCK)?;
        cleanup.insert(name, [drop_guard, drop_lock]);
    }
    let guards: BTreeSet<_> = cleanup.values().map(|pair| pair[0]).collect();
    let locks: BTreeSet<_> = cleanup.values().map(|pair| pair[1]).collect();
    for (pc, block) in blocks.iter().enumerate() {
        if block["kind"] != "drop" {
            continue;
        }
        if (block["drop_type"] == GUARD || block["local"] == guard) && !guards.contains(&pc) {
            return Err("unexpected guard destruction".into());
        }
        if block["cleanup"] == true
            && (block["drop_type"] == LOCK || block["local"] == lock)
            && !locks.contains(&pc)
        {
            return Err("unexpected registration unlock".into());
        }
    }
    Ok(cleanup)
}

/// Project a checked registration record in execution order. JSON object order
/// is irrelevant. A failing call contributes only the drops, never its effect.
pub fn materialize(record: &Value, template: &str) -> Result<String> {
    const MARKER: &str = "-- MIR TRANSACTIONS";
    if template.matches(MARKER).count() != 1 {
        return Err("missing unique registration projection".into());
    }
    let path = record["path"]
        .as_object()
        .ok_or("missing registration path")?;
    let cleanup = record["cleanup"]
        .as_object()
        .ok_or("missing registration cleanup")?;
    let mut normal = BTreeSet::from([index(&record["handoff"])?]);
    for name in STEPS {
        if !normal.insert(index(&record["path"][name])?) {
            return Err("ambiguous registration steps".into());
        }
    }
    if path.len() != STEPS.len() || cleanup.len() != STEPS.len() - 2 {
        return Err("unexpected registration steps".into());
    }
    let mut traces = Vec::new();
    let mut prefix = "joined task".to_string();
    let mut drops = BTreeMap::new();
    let mut unlocks = BTreeSet::new();
    for &name in &STEPS[1..] {
        if name != "wrap" {
            let [guard, lock] = items(&record["cleanup"][name])? else {
                return Err(format!("missing cleanup for {name}"));
            };
            let (guard, lock) = (index(guard)?, index(lock)?);
            if normal.contains(&guard)
                || normal.contains(&lock)
                || drops.insert(guard, lock).is_some_and(|other| other != lock)
            {
                return Err(format!("inconsistent cleanup for {name}"));
            }
            unlocks.insert(lock);
            traces.push(format!("abbrev {name}Failure : ℕ → Trace\n{name}Failure task = unlock (destroy ({prefix}))"));
        }
        prefix = format!("{name} ({prefix})");
    }
    if drops.keys().any(|guard| unlocks.contains(guard)) {
        return Err("overlapping guard and mutex drops".into());
    }
    traces.push(format!(
        "abbrev success : ℕ → Trace\nsuccess task = unlock (transfer ({prefix}))"
    ));
    Ok(template.replace(MARKER, &traces.join("\n\n")))
}
