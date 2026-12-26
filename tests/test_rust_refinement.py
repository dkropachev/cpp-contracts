"""A complete obligation plan for a boxed Rust future still has no source proof."""

from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.rust_frontend.inventory import inventory_from_bundle
from cpp_contracts.rust_frontend.refinement import check_obligations, make_obligations, rust_source
from tests.test_rust_integers import make_workspace


def fixture(source):
    """Plan normal polling, wakeup, repoll and cancellation. No unwind proof supplied."""
    operations = {
        "pin": {"owner": "driver", "binding": "run"},
        "poll": {"owner": "library", "binding": "future"},
        "notify": {"owner": "environment", "binding": "wake"},
        "resume": {"owner": "driver", "binding": "run"},
        "drop": {"owner": "driver", "binding": "run"},
    }
    transitions = {
        "enter": {"from": "start", "to": "pinned", "operation": "pin", "event": None},
        "sleep": {"from": "pinned", "to": "pending", "operation": "poll", "event": "pending"},
        "finish": {"from": "pinned", "to": "done", "operation": "poll", "event": "ready"},
        "signal": {"from": "pending", "to": "runnable", "operation": "notify", "event": "wake"},
        "repoll": {"from": "runnable", "to": "pinned", "operation": "resume", "event": "poll"},
        "cancel": {"from": "pending", "to": "dropped", "operation": "drop", "event": "cancel"},
    }
    abstraction = {"start": "live", "pinned": "live", "pending": "waiting", "runnable": "awake",
                   "done": "ready", "dropped": "cancelled"}
    valid = sorted(set(abstraction.values()))
    terminal = {"done": "return", "dropped": "cancel"}
    concrete = dict(states=list(abstraction), initial="start", terminal=terminal, transitions=transitions,
                    fairness={"resolution": ["finish"], "delivery": ["signal"], "scheduling": ["repoll"]})
    abstract = dict(
        states=valid + ["double-drop"], initial="live",
        terminal={"ready": "return", "cancelled": "cancel", "double-drop": "error"},
        transitions={name: {"from": abstraction[e["from"]], "to": abstraction[e["to"]], "event": e["event"]}
                     for name, e in transitions.items() if e["event"]},
        fairness={"completion": ["finish"]},
    )
    premises = {
        "future": {"owner": "library", "statement": "The inner future registers on Pending and drops safely."},
        "wake": {"owner": "environment", "statement": "A delivered wake addresses the live task."},
        "resolution": {"owner": "environment", "statement": "Continued polling eventually sees Ready."},
        "delivery": {"owner": "environment", "statement": "The runtime delivers a queued wake."},
        "scheduling": {"owner": "environment", "statement": "The executor polls a runnable live task."},
    }
    claims = {
        "cleanup": dict(kind="lemma", trigger=["cancelled", "double-drop"], outcome=["cancelled"],
                        allowed_premises=["future", "wake"]),
        "ownership": dict(kind="safety", trigger=abstract["states"], outcome=valid,
                          allowed_premises=["future", "wake"], lemmas=["cleanup"]),
        "completion": dict(kind="progress", trigger=["live"], outcome=["ready", "cancelled"],
                           allowed_premises=list(premises), lemmas=["cleanup"]),
    }
    return dict(sources={"run": source}, operations=operations, claims=claims, concrete=concrete,
                abstract=abstract, abstraction=abstraction, premises=premises,
                tools={"rustc-driver": source["compiler"]["driver_sha256"]})


def extract(extra=""):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        manifest = make_workspace(root)
        (root / "src/lib.rs").write_text("""
type Job = std::pin::Pin<Box<dyn std::future::Future<Output=u64>>>;
pub async fn run(job: Job) -> u64 { job.await EXTRA }
""".replace("EXTRA", extra))
        bundle = extract_rust_shared_input(manifest, package="machine_widths", include_uncontracted=True,
                                           target_dir=root / "target")
        unit, = bundle["profiles"][0]["units"]
        frame, = unit["source_receipt"]["coroutines"]
        return bundle, unit, frame


def check(plan, inputs):
    return check_obligations(plan, **{k: inputs[k] for k in ("sources", "operations", "claims", "premises")})


class RustRefinementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundle, cls.unit, cls.frame = extract()
        cls.inputs = fixture(rust_source(cls.bundle, cls.unit, cls.frame))

    def setUp(self):
        self.plan = json.loads(json.dumps(make_obligations(**self.inputs)))

    def test_complete_graph_is_not_a_proof(self):
        result = check(self.plan, self.inputs)
        self.assertEqual(result["status"], "complete", result)
        self.assertFalse(result["passed"])
        self.assertEqual(result["source_correspondence"], "unproved")
        self.assertEqual(result["claims"]["completion"]["model_status"], "unproved")
        self.assertNotEqual(result["claims"]["completion"]["fingerprint"],
                            result["claims"]["ownership"]["fingerprint"])
        nodes = self.plan["obligations"]
        self.assertEqual({n["owner"] for n in nodes.values()}, {"driver", "library", "environment", "tool"})
        self.assertIn("claim:cleanup", nodes["claim:ownership"]["requires"])
        self.assertNotIn("fairness-projection", nodes["claim:ownership"]["requires"])
        self.assertIn("fairness-projection", nodes["claim:completion"]["requires"])
        for name in ("initial", "step:cancel", "step:enter", "terminal:done", "safety", "internal-progress",
                     "fair-continuation", "fairness-projection", "source:run", "model:completion"):
            self.assertIn(name, result["open_obligations"])

    def test_graph_cannot_assume_or_omit_driver_actions(self):
        for edit in (
            lambda nodes: nodes.pop("step:repoll"),
            lambda nodes: nodes["step:repoll"].update(owner="environment"),
            lambda nodes: nodes["step:repoll"].update(status="proved"),
            lambda nodes: nodes["safety"]["requires"].remove("step:cancel"),
            lambda nodes: nodes["initial"]["requires"].append("claim:completion"),
        ):
            plan = deepcopy(self.plan)
            edit(plan["obligations"])
            self.assertEqual(check(plan, self.inputs)["status"], "unproved")
        changed = deepcopy(self.inputs)
        changed["operations"]["resume"] = dict(owner="environment", binding="scheduling")
        self.assertEqual(check(make_obligations(**changed), self.inputs)["status"], "unsupported")

    def test_claim_policy_is_transitive_and_acyclic(self):
        changed = deepcopy(self.inputs)
        changed["claims"]["cleanup"]["lemmas"] = ["cleanup"]
        self.assertIn("cycle", check(make_obligations(**changed), changed)["reason"])
        changed = deepcopy(self.inputs)
        changed["claims"]["completion"]["allowed_premises"].remove("scheduling")
        self.assertIn("unapproved premise", check(make_obligations(**changed), changed)["reason"])
        changed = deepcopy(self.inputs)
        changed["claims"]["cleanup"]["allowed_premises"].append("delivery")
        self.assertIn("unapproved premise", check(make_obligations(**changed), changed)["reason"])

    def test_malformed_inputs_are_unsupported(self):
        for edit in (
            lambda p: p.update(schema_version=True),
            lambda p: p.update(proved=True),
            lambda p: p["concrete"]["transitions"]["enter"].update(operation="unknown"),
            lambda p: p["concrete"]["transitions"]["enter"].update(to="nowhere"),
            lambda p: p["abstract"]["transitions"]["sleep"].update(event=None),
            lambda p: p["concrete"]["terminal"].update(pinned="complete"),
            lambda p: p["concrete"]["fairness"].update(scheduling=["absent"]),
            lambda p: p["concrete"]["fairness"].update(resume=["repoll"]),
            lambda p: p["abstraction"].pop("pending"),
            lambda p: p["sources"]["run"].update(body_sha256=""),
            lambda p: p["tools"].clear(),
            lambda p: p["claims"].pop("ownership"),
            lambda p: p["premises"]["delivery"].update(statement="Driver always notifies."),
        ):
            plan = deepcopy(self.plan)
            edit(plan)
            self.assertEqual(check(plan, self.inputs)["status"], "unsupported")

    def test_compiler_selection(self):
        source = self.plan["sources"]["run"]
        self.assertEqual(source["def_hash"], self.frame["def_hash"])
        self.assertEqual(source["profile"]["profile_name"], "dev")
        self.assertEqual(source["compiler"], self.bundle["frontend"]["compiler_identity"])
        with self.assertRaises(ValueError):
            rust_source(self.bundle, self.unit, dict(self.frame, def_hash="wrong"))
        with self.assertRaises(ValueError):
            rust_source(self.bundle, dict(self.unit, body="other"))

    def test_inventory_and_bundle_bind_the_same_body(self):
        inventory = inventory_from_bundle(deepcopy(self.bundle))
        unit, = inventory["profiles"][0]["definitions"]
        self.assertEqual(rust_source(inventory, unit, self.frame), self.inputs["sources"]["run"])
        unit["source_receipt"]["coroutines"][0]["def_hash"] = "other"
        with self.assertRaises(ValueError):
            rust_source(inventory, unit)

    def test_policy_cannot_change_external_meaning_or_substitute_a_boolean(self):
        changed = deepcopy(self.inputs)
        changed["premises"]["delivery"]["statement"] = "Driver always notifies."
        self.assertIn("premises differ", check(make_obligations(**changed), self.inputs)["reason"])
        profile = self.plan["sources"]["run"]["profile"]
        profile["overflow_checks"] = int(profile["overflow_checks"])
        self.assertEqual(check(self.plan, self.inputs)["status"], "unsupported")
        self.assertEqual(check(self.plan, self.plan)["status"], "unsupported")

    def test_evidence_identity(self):
        baseline = check(self.plan, self.inputs)
        revised = rust_source(*extract(".wrapping_add(1)"))
        source = self.inputs["sources"]["run"]
        self.assertNotEqual(source["source_sha256"], revised["source_sha256"])
        self.assertNotEqual(source["body_sha256"], revised["body_sha256"])
        for edit in (
            lambda p: p["sources"].update(run=revised),
            lambda p: p["sources"]["run"].update(source_revision="9" * 40, source_dirty=False),
            lambda p: p["sources"]["run"].update(dependencies_sha256="e" * 64),
            lambda p: p["sources"]["run"]["profile"].update(features=["changed"]),
            lambda p: p["abstraction"].update(pinned="waiting"),
            lambda p: p["concrete"]["transitions"]["finish"].update(event="other"),
            lambda p: p["abstract"]["fairness"].update(completion=["cancel"]),
            lambda p: p["claims"]["completion"].update(outcome=["cancelled"]),
            lambda p: p["tools"].update(checker="a" * 64),
            *(lambda p, name=name: p["premises"][name].update(statement="Changed contract")
              for name in self.inputs["premises"]),
        ):
            changed = deepcopy(self.inputs)
            edit(changed)
            result = check(make_obligations(**changed), changed)
            self.assertEqual(result["status"], "complete", result)
            self.assertNotEqual(baseline["fingerprint"], result["fingerprint"])
            self.assertNotEqual(baseline["claims"]["completion"]["fingerprint"],
                                result["claims"]["completion"]["fingerprint"])
