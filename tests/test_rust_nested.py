"""Composition over compiler-derived waits, including fair and unfair executions."""

from copy import deepcopy
from graphlib import CycleError
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend.extract import extract_rust_shared_input
from cpp_contracts.rust_frontend.interference import async_constructor
from cpp_contracts.rust_frontend.nested import (
    AwaitContract, channel, from_state, immediate, nested, sequence, service, select_drop, spawn_join, wait_ranks,
)
from cpp_contracts.rust_frontend.refinement import rust_source
from cpp_contracts.rust_frontend.waker import check_waker
from cpp_contracts.verification.nested import diagnose, verify_nested
from tests.test_rust_integers import make_workspace
from tests.test_rust_source_proofs import ROOT, TOOLS
from tests.test_rust_waker import SOURCE

LOCK = ROOT / "environment/toolchain.lock.json"
OUTER = """
pub async fn outer(wait: Wait<'_>) -> Result<String, String> {
    run(wait).await
}
"""
EXTERNAL = "Local calls return normally and all finite sections get CPU time."
RUN = AwaitContract("run", "frame", "poll", {"ready": "ready", "cancelled": "cancelled"})
WAITS = {"caller": ("wait",), "wait": ("resolver",), "resolver": ()}


class CompositionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.manifest = make_workspace(self.root)
        self.source = self.root / "src/lib.rs"
        self.source.write_text(SOURCE + OUTER)

    def extract(self):
        bundle = extract_rust_shared_input(self.manifest, package="machine_widths",
                                            include_uncontracted=True, target_dir=self.root / "target")
        units = {u["source_receipt"]["def_path"].split("::")[-1]: u
                 for u in bundle["profiles"][0]["units"]}
        frame = async_constructor(units["run"]["source_receipt"])
        result = check_waker(bundle, unit=units["run"], frame=frame, poll=units["poll"],
                             register=units["check"], resolve=units["resolve"], shutdown=units["shutdown"],
                             default=units["default"], tools={})
        self.assertIn(result["status"], ("conditional", "violated"), result.get("reason"))
        return bundle, units["outer"], result["inputs"]

    def derive(self):
        bundle, unit, child = self.extract()
        child = service(child, "peer", {"poll", "waiting", "suspending", "replacing"},
                        "A live waiter resolves by completion or shutdown.")
        outer = nested(bundle, unit, {3: (RUN, child)}, synchronous=EXTERNAL)
        source = rust_source(bundle, unit)
        race = select_drop(source, outer, "Poll the owned child fairly or select the stopper at suspension. "
                           "Drop the losing future once. Dropping finishes normally.")
        providers = {k: ("wait", "resolver") for k in race["concrete"]["fairness"]}
        return race, WAITS, providers, None

    def task(self):
        bundle, unit, _ = self.extract()
        source = rust_source(bundle, unit)
        send = channel(source, "send", "FIFO service for a full channel or receiver closure.")
        receive = channel(source, "receive", "A sent value reaches this receiver or the sender closes.")
        worker = sequence({"tx": send, "rx": receive}, "tx", {("tx", "send"): "rx"}, source)
        job = spawn_join(source, worker)
        dependencies = {"parent": ("worker", "executor"), "worker": ("executor", "peer"),
                        "executor": (), "peer": ()}
        providers = {k: ("worker" if k.startswith("child/") else "parent",
                         "peer" if k.endswith("service") else "executor")
                     for k in job["concrete"]["fairness"]}
        return job, dependencies, providers, None

    def test_nested(self):
        for build in (self.derive, self.task):
            inputs, *_ = build()
            report = diagnose(inputs)
            self.assertEqual(report["status"], "checked", report)
            self.assertEqual(report["omitted"].keys(), inputs["concrete"]["fairness"].keys())
            for omitted in report["omitted"].values():
                self.assertEqual(omitted["status"], "violated")
                self.assertTrue(omitted["cycle"])

    @unittest.skipUnless(TOOLS.antt.is_file(), "requires pinned image")
    def test_replay(self):
        for build in (self.derive, self.task):
            result = verify_nested(build, LOCK, self.root / build.__name__, TOOLS)
            self.assertTrue(result["passed"], result.get("reason", result.get("status")))
            self.assertEqual(set(result["transfer"]["kernels"]), {"new", "proved"})

    def test_published_wake_and_suspended_selection(self):
        inputs, *_ = self.derive()
        steps = inputs["concrete"]["transitions"].values()
        events = {e["event"] for e in steps}
        self.assertTrue({"wake", "replace", "drop-child", "drop-stopper", "cancel"} <= events)
        self.assertTrue(any(e["event"] == "deliver" and e["to"].endswith("runnable.suspending")
                            for e in steps))
        self.assertTrue(any(e["event"] == "resolve" and e["to"].endswith("direct") for e in steps))
        broken = deepcopy(inputs)
        step = next(e for e in broken["concrete"]["transitions"].values() if e["event"] == "drop-child")
        step["event"] = "leak"
        self.assertEqual(diagnose(broken)["stage"], "simulation")

    def test_removed_wake_and_stale_waker(self):
        for i, (old, new) in enumerate((("w.wake();", "drop(w);"), ("old.clone_from(cx.waker())", "()"))):
            self.source.write_text((SOURCE + OUTER).replace(old, new, 1))
            output = self.root / f"mutation{i}"
            result = verify_nested(self.derive, LOCK, output, TOOLS)
            self.assertEqual(result["status"], "violated", result.get("reason"))
            trace = json.loads((output / "report.json").read_text())["diagnostics"]["progress"]
            self.assertTrue(trace["cycle"])
            self.assertTrue(trace["cycle"][0][0].endswith("/lost"))
            self.assertFalse(result["passed"])

    def test_ready_loop(self):
        self.source.write_text(SOURCE + "pub async fn outer() {loop {std::future::ready(()).await;}}")
        bundle, unit, _ = self.extract()
        ready = immediate(rust_source(bundle, unit))
        plan = nested(bundle, unit, {3: ("std::future::Ready<()>", ready)}, synchronous=EXTERNAL)
        result = diagnose(plan)
        self.assertEqual(result["status"], "violated")
        self.assertTrue(result["progress"]["cycle"])
        events = [plan["concrete"]["transitions"][k]["event"] for _, k, _ in result["progress"]["cycle"]]
        self.assertIn("ready", events)
        self.assertIn("poll3", events)

    def test_unsupported_and_changed_producer(self):
        bundle, unit, child = self.extract()
        for bad in ({}, {3: ("other", child)}, {3: (RUN, immediate(rust_source(bundle, unit)))}):
            with self.assertRaises(ValueError):
                nested(bundle, unit, bad, synchronous=EXTERNAL)
        self.source.write_text(SOURCE + "pub fn outer() {drop(async {std::future::ready(()).await});}")
        result = verify_nested(self.derive, LOCK, self.root / "wrapper", TOOLS)
        self.assertEqual(result["status"], "unsupported")

    def test_silent_loop_even_when_unfair(self):
        plan, *_ = self.derive()
        system = plan["concrete"]
        state = system["initial"]
        system["transitions"]["infinite"] = {"from": state, "event": None, "to": state, "operation": "handoff"}
        result = diagnose(plan)
        self.assertEqual(result["progress"]["status"], "checked")
        self.assertEqual(result["status"], "unproved")
        self.assertEqual(result["silent_cycle"], [state, state])

    def test_nonvacuity(self):
        plan, *_ = self.derive()
        plan["claims"]["outer"]["trigger"] = ["absent"]
        self.assertIn("unreachable", diagnose(plan)["progress"]["reason"])
        plan, *_ = self.task()
        terminal = plan["concrete"]["terminal"]
        for state in terminal:
            plan["concrete"]["transitions"]["stuck." + state] = {
                "from": state, "event": "stuck", "to": state, "operation": "handoff",
            }
        terminal.clear()
        self.assertIn("continuations", diagnose(plan)["progress"]["reason"])

    def test_circular_dependencies(self):
        with self.assertRaises(CycleError):
            wait_ranks({"parent": ("worker",), "worker": ("service",), "service": ("parent",)})
        with self.assertRaises(ValueError):
            wait_ranks({"parent": ("unknown",)})
        with self.assertRaises(CycleError):
            wait_ranks(WAITS, {"status": "derived", "graph": {"edges": [{"source": "resolver", "target": "caller"}]}})

    def test_missing_and_circular_provider(self):
        for label in ("missing", "cycle"):
            def derive():
                plan, dependencies, providers, checks = self.derive()
                if label == "missing":
                    providers.popitem()
                else:
                    dependencies = {**dependencies, "resolver": ("caller",)}
                return plan, dependencies, providers, checks

            result = verify_nested(derive, LOCK, self.root / label, TOOLS)
            self.assertEqual(result["status"], "unsupported")
            self.assertIn("justice" if label == "missing" else "circular", result["reason"])

    def test_tool_error(self):
        self.source.write_text("fn broken(")
        output = self.root / "failed-build"
        result = verify_nested(self.derive, LOCK, output, TOOLS)
        self.assertEqual(result["status"], "tool-error", result)
        self.assertFalse(json.loads((output / "report.json").read_text())["passed"])

    def test_weakened_goal_does_not_certify_entry(self):
        def weaker():
            inputs, *rest = self.derive()
            claim = inputs["claims"]["outer"]
            claim["outcome"] = claim["trigger"]
            return inputs, *rest

        result = verify_nested(weaker, LOCK, self.root / "weaker", TOOLS)
        self.assertEqual(result["status"], "unsupported")
        self.assertIn("terminal", result["reason"])

    def test_partial_child_with_same_producer(self):
        bundle, unit, child = self.extract()
        producer, = [u for u in bundle["profiles"][0]["units"] if u["source_receipt"]["def_path"] == "run"]
        for bad in (immediate(rust_source(bundle, producer)), immediate(child["sources"]["frame"]),
                    channel(child["sources"]["frame"], "send", "A slot opens."), from_state(child, "direct")):
            with self.assertRaisesRegex(ValueError, "producer frame|entry or terminal"):
                nested(bundle, unit, {3: (RUN, bad)}, synchronous=EXTERNAL)

    def test_reject_disconnected_success_before_slicing(self):
        _, _, child = self.extract()
        for side in ("concrete", "abstract"):
            broken = deepcopy(child)
            for step in broken[side]["transitions"].values():
                if step["to"] == "ready":
                    step["to"] = "cancelled"
            with self.assertRaisesRegex(ValueError, "unreachable handoff"):
                from_state(broken, "ready")

    def test_return_stage_cannot_shadow_nested_loop(self):
        bundle, unit, _ = self.extract()
        source = rust_source(bundle, unit)
        start = immediate(source)
        loop = immediate(source)
        for side in ("concrete", "abstract"):
            start[side]["states"] = ["poll", "0"]
            start[side]["transitions"]["0"]["to"] = "0"
            start[side]["terminal"] = {"0": "ready"}
            steps = loop[side]["transitions"]
            steps["1"] = steps["0"]
            steps["0"] = dict(steps["1"], to="poll", event="repeat")
        start["abstraction"] = {"poll": "poll", "0": "0"}
        tail = sequence({"x": loop}, "x", {}, source)
        for parts in ({"x": start, "return": tail}, {"return": tail, "x": start}):
            joined = sequence(parts, "x", {("x", "ready"): "return"}, source)
            self.assertEqual(len(joined["concrete"]["transitions"]), 4)
            report = diagnose(joined)
            self.assertEqual(report["status"], "violated")
            self.assertEqual(report["progress"]["cycle"][0][1], "return/x/0")
