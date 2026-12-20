"""Real async source-IR components; full source/MIR results stay unproved."""

import copy
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.asynchronous.proofs import AsyncProofStrategy
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime.algebra import Reify, Unsupported
from cpp_contracts.lifetime.components import generate_component
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import assess_source_contracts, ProofTools
from cpp_contracts.verification.check import source_inputs
from test_asynchronous import ENVIRONMENT, prepare, run

ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
PROFILE = "c++23-debug"
CASES = {"distinct_handles": ("result == input", "false", None),
         "cancelled_future": ("false", "unsigned int : exception == 64", 64),
         "abandoned_promise": ("false", "unsigned int : exception == 63", 63),
         "observe_continuation_before": ("result == 2", "true", None),
         "observe_continuation_after": ("result == 2", "true", None),
         "transferred_resource": ("result == 73", "true", None),
         "cancellation": ("result == 231", "true", None),
         "never_dispatched": ("result == 0", "true", None),
         "broken_transfer": ("false", "true", 49),
         "wrong_shard": ("false", "true", 41)}
NORMAL_VALUES = {"observe_continuation_before": 2, "observe_continuation_after": 2,
                 "transferred_resource": 73, "cancellation": 231, "never_dispatched": 0}
RESOURCE_CASES = {"observe_continuation_before", "observe_continuation_after", "transferred_resource"}


def prepare_contracts(root, *, cases=None):
    cases = CASES if cases is None else cases
    prepare(root)
    inputs = (root, root / "compile_commands.json", ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
    options = {"selected_profiles": [PROFILE], "include_prefixes": ["src/protocol.cc"]}
    original = inventory(*inputs, **options)
    scaffold(original)
    profile = next(item for item in original["profiles"] if item["id"] == PROFILE)
    for function in profile["functions"]:
        name = function["qualified_name"].removeprefix("async_fixture::")
        if name not in cases:
            continue
        post, throws, _ = cases[name]
        path = root / (function["owner"]["file"] + ".contracts.hpp")
        declaration = stub(function)[0]
        path.write_text(path.read_text().replace("//@ status pending\n" + declaration,
            "//@ status ready\n//@ requires true\n//@ ensures " + post + "\n//@ throws " + throws +
            "\n//@ modifies nothing\n" + declaration))
    run("git", "-C", str(root), "add", ".")
    run("git", "-C", str(root), "-c", "commit.gpgsign=false", "-c", "user.name=Async component fixture",
        "-c", "user.email=async@example.invalid", "commit", "-qm", "Bind actual async source outcome contracts")
    return inputs, options


def expected_cases(ir, contracts, joined, function, payload):
    """Use exact source slots; no model execution supplies expected results."""
    model = Reify(ir, PROFILE, function["id"], contracts)
    choices = [data for data in model.inputs if data["kind"] != "source-parameter"]
    name = function["qualified_name"].removeprefix("async_fixture::")
    profile = next(item for item in ir["profiles"] if item["id"] == PROFILE)
    by_id = {item["id"]: item["qualified_name"] for item in profile["functions"]}
    allocation = [index for index, data in enumerate(choices) if data["kind"] == "allocation-failure"]
    if len(allocation) > 1:
        raise AssertionError("fixture expects one exact scalar-new occurrence")
    relevant = None
    exception_type = None
    if payload is not None:
        throws = {node["id"]: node for item in profile["functions"] for node in walk_nodes(item["body"]) if node["op"] == "throw"}
        matching = [index for index, data in enumerate(choices)
                    if data["kind"] == "exception-storage-failure" and throws[data["node"]]["value"]["op"] == "literal"
                    and throws[data["node"]]["value"]["value"] == payload
                    and (name != "wrong_shard" or [by_id[value] for value in data["call_context"]["functions"]]
                         == ["async_fixture::wrong_shard", "async_fixture::promise_set_value", "async_fixture::require_owner"])]
        if len(matching) != 1:
            raise AssertionError("fixture needs exactly one source-linked expected throw site")
        relevant = matching[0]
        exception_type = throws[choices[relevant]["node"]]["exception_type"]
    cases = []
    for bits in itertools.product((0, 1), repeat=len(choices)):
        case = {"choices": list(bits)}
        if allocation and bits[allocation[0]]:
            types = [json.loads(value) for value in model.exception_types
                     if json.loads(value).get("kind") == "external-exception"]
            if len(types) != 1 or types[0].get("cpp") != "std::bad_alloc":
                raise AssertionError("expected the source model's exact scalar-new failure type")
            case.update(kind="exception", value=0, exception_type=types[0])
        elif payload is None:
            case.update(kind="normal", value=NORMAL_VALUES.get(name, {"entry": "input"}))
        elif bits[relevant]:
            case.update(kind="terminate")
        else:
            case.update(kind="exception", value=payload, exception_type=exception_type)
        cases.append(case)
    return model, cases


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "actual AnTT and both kernels are required")
class AsyncComponentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.artifacts = Path(retained).resolve()
            cls.artifacts.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.artifacts = Path(cls.temporary.name)
        cls.inputs, cls.options = prepare_contracts(cls.artifacts / "source")
        cls.tools = ProofTools(RATTLE, ANTT, CORE, Path(os.environ.get("BAZEL", "/usr/local/bin/bazel")), timeout=120)
        cls.ir, cls.contracts, cls.joined = source_inputs(*cls.inputs, extension=LifetimeStrategy.extension, **cls.options)
        profile = next(item for item in cls.ir["profiles"] if item["id"] == PROFILE)
        cls.functions = {item["qualified_name"].removeprefix("async_fixture::"): item for item in profile["functions"]}
        cls.models, cls.outcomes = {}, {}
        for name, (_, _, payload) in CASES.items():
            model, cases = expected_cases(cls.ir, cls.contracts, cls.joined, cls.functions[name], payload)
            cls.models[name], cls.outcomes[cls.functions[name]["id"]] = model, cases
        (cls.artifacts / "expected-outcomes.json").write_text(json.dumps(cls.outcomes, indent=2) + "\n")

    @classmethod
    def assessment(cls):
        if not hasattr(cls, "report"):
            cls.report = assess_source_contracts(*cls.inputs, cls.artifacts / "assessment", cls.tools,
                strategy=AsyncProofStrategy(expected_outcomes=cls.outcomes,
                    factor_targets=[cls.functions[name]["id"] for name in RESOURCE_CASES]), **cls.options)
        return cls.report

    def test_actual_source_outcomes_guards_cancellation_and_pending_message(self):
        report = self.assessment()
        self.assertEqual(report["status"], "unproved")
        self.assertEqual(report["proof_scope"], "source-contracts")
        selected = next(item for item in report["profiles"] if item["id"] == PROFILE)
        for name in CASES.keys() - RESOURCE_CASES:
            item = next(item for item in selected["functions"] if item["target_id"] == self.functions[name]["id"])
            with self.subTest(name=name):
                self.assertEqual(item["outcome"], "unproved")
                for check in ("source_contract", "source_contract_kernel", "kernel:obligations.safety",
                              "kernel:obligations.ownership_cleanup", "kernel:obligations.expected_outcomes"):
                    self.assertIn(check, item["checks"], (name, item["checks"]))
                    self.assertEqual(item["checks"][check]["status"], "checked", (name, item["checks"]))
                self.assertEqual(item["checks"]["ir_to_rattle_mir"]["status"], "unproved")

    def test_checked_continuation_and_transfer_obligations(self):
        report = self.assessment()
        selected = next(item for item in report["profiles"] if item["id"] == PROFILE)
        for name in RESOURCE_CASES:
            item = next(item for item in selected["functions"] if item["target_id"] == self.functions[name]["id"])
            with self.subTest(name=name):
                self.assertEqual(item["outcome"], "unproved")
                for key in ("source_contract", "source_contract_kernel", "kernel:obligations.safety",
                            "kernel:obligations.ownership_cleanup", "kernel:obligations.expected_outcomes"):
                    self.assertEqual(item["checks"][key]["status"], "checked", item["checks"])
                self.assertEqual(item["checks"]["ir_to_rattle_mir"]["status"], "unproved")

    def test_missing_environmental_choice_cannot_certify_completion(self):
        function = self.functions["distinct_handles"]
        with self.assertRaisesRegex(Unsupported, "cover every environmental choice"):
            generate_component(self.ir, PROFILE, function["id"], self.joined[PROFILE, function["id"]], self.contracts,
                self.artifacts / "missing-choice", self.tools.antt_root, outcome_cases=self.outcomes[function["id"]][1:])

    def test_state_factoring_preserves_propositions_and_checks_both_kernels(self):
        function = self.functions["distinct_handles"]
        project = self.artifacts / "state-factored-proof"
        strategy = AsyncProofStrategy(expected_outcomes=self.outcomes, factor_targets=[function["id"]])
        manifest = strategy.generate_source_contracts(self.ir, PROFILE, function["id"],
            self.joined[PROFILE, function["id"]], self.contracts, project, RATTLE, self.tools.antt_root)
        original = (project / "specification/inputs/original-obligations.antt").read_text()
        decomposed = (project / "antt/src/Lib.antt").read_text()
        receipt = json.loads((project / "specification/inputs/proof-factoring.json").read_text())
        self.assertEqual(receipt["strategy"], strategy.identity())
        self.assertEqual([entry["vector"] for entry in receipt["coverage"]],
                         [case["choices"] for case in self.outcomes[function["id"]]])
        model_bytes = (project / "specification/src/Lib.antt").read_bytes()
        import hashlib
        offset, count = receipt["original_model_offset"], receipt["original_model_bytes"]
        self.assertEqual(hashlib.sha256(model_bytes[offset:offset + count]).hexdigest(),
                         receipt["original_model_sha256"])
        for name in manifest.source_contracts:
            if not name.startswith("obligations."):
                continue
            prefix = name.removeprefix("obligations.") + " : "
            self.assertEqual([line for line in original.splitlines() if line.startswith(prefix)],
                             [line for line in decomposed.splitlines() if line.startswith(prefix)])
        cache = project / "proof-cache"
        process = subprocess.run([ANTT, "check", "src"], cwd=project / "antt", text=True, capture_output=True,
            timeout=120, env={**os.environ, "ANTT_CACHE_DIR": str(cache)})
        (project / "antt.log").write_text(process.stdout + process.stderr)
        self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
        for index, name in enumerate(manifest.source_contracts):
            kernel = subprocess.run([CORE, "--kernel", "both", "--allow-native-ext", "nat", "--show", name, str(cache)],
                cwd=project / "antt", text=True, capture_output=True, timeout=120)
            (project / f"antt-core-{index}.log").write_text(kernel.stdout + kernel.stderr)
            self.assertEqual(kernel.returncode, 0, kernel.stderr)
            self.assertIn("axioms: none", kernel.stdout)

    def test_real_checker_refuses_always_terminate_and_wrong_cancel_payload(self):
        for name in ("distinct_handles", "cancelled_future", "broken_transfer", "wrong_shard"):
            function = self.functions[name]
            cases = copy.deepcopy(self.outcomes[function["id"]])
            if name == "distinct_handles":
                for case in cases:
                    vector = case["choices"]
                    case.clear()
                    case.update(choices=vector, kind="terminate")
            elif name == "cancelled_future":
                for case in cases:
                    if case["kind"] == "exception":
                        case["value"] = 63
            else:
                for case in cases:
                    if case["kind"] == "exception" and case["value"] in {41, 49}:
                        vector = case["choices"]
                        case.clear()
                        case.update(choices=vector, kind="normal", value=0)
            project = self.artifacts / ("wrong-outcome-" + name)
            generate_component(self.ir, PROFILE, function["id"], self.joined[PROFILE, function["id"]], self.contracts,
                project, self.tools.antt_root, outcome_cases=cases)
            process = subprocess.run([ANTT, "check", "src"], cwd=project / "antt", text=True, capture_output=True,
                timeout=120, env={**os.environ, "ANTT_CACHE_DIR": str(project / "failed-proof-cache")})
            output = process.stdout + process.stderr
            (project / "refused-outcome.log").write_text(output)
            self.assertEqual(process.returncode, 1, output)
            self.assertIn("expected_outcomes", output)
            self.check_concrete_witness(project, name)

    def check_concrete_witness(self, project, name):
        """A counterexample in the generated IR model; full C++ remains unproved."""
        model = self.models[name]
        values = [1 if data["kind"] == "source-parameter" else 0 for data in model.inputs]
        application = "source " + " ".join(map(str, values))
        tag, value = (1, 1) if name == "distinct_handles" else (2, {"cancelled_future": 64, "broken_transfer": 49, "wrong_shard": 41}[name])
        claim = f"eqb (({application}) 0) {tag} && eqb (({application}) 1) {value}"
        root = project / "witness"
        (root / "src").mkdir(parents=True)
        mounts = json.loads((project / "antt/antt-project.json").read_text())["mounts"]
        mounts["cpp_contracts_checked"] = "../specification"
        (root / "antt-project.json").write_text(json.dumps({"name": "async_counterexample", "mounts": mounts, "native-extensions": ["nat"]}))
        (root / "src/Lib.antt").write_text("from Prim.Native.Nat use ℕ\nfrom native.Bool use eqb\nfrom std.Bool use ◌&&◌, true\nfrom std.Path use ◌≡◌, refl\nfrom cpp_contracts_checked use source\n\nchecked_outcome : (" + claim + ") ≡ true\nchecked_outcome = refl\n")
        cache = root / "proof-cache"
        checked = subprocess.run([ANTT, "check", "src"], cwd=root, text=True, capture_output=True, timeout=120,
            env={**os.environ, "ANTT_CACHE_DIR": str(cache)})
        (root / "antt.log").write_text(checked.stdout + checked.stderr)
        self.assertEqual(checked.returncode, 0, checked.stderr)
        kernel = subprocess.run([CORE, "--kernel", "both", "--allow-native-ext", "nat", "--show",
            "async_counterexample.checked_outcome", str(cache)], cwd=root, text=True, capture_output=True, timeout=120)
        (root / "antt-core.log").write_text(kernel.stdout + kernel.stderr)
        self.assertEqual(kernel.returncode, 0, kernel.stderr)
        self.assertIn("axioms: none", kernel.stdout)


if __name__ == "__main__":
    unittest.main()
