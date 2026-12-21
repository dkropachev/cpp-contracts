"""Actual high-level all-Nat source proofs for the three required async roots."""
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.asynchronous.proofs import AsyncProofStrategy
from cpp_contracts.lifetime.verification import LifetimeStrategy
from cpp_contracts.verification import assess_source_contracts, ProofTools
from cpp_contracts.verification.check import source_inputs
from test_async_components import (ANTT, CORE, RATTLE, PROFILE, CASES, RESOURCE_CASES,
                                   expected_cases, prepare_contracts)


@unittest.skipUnless(ANTT.is_file() and CORE.is_file(), "accepted image AnTT and both kernels required")
class AsyncFactoringTests(unittest.TestCase):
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
        cls.inputs, cls.options = prepare_contracts(cls.artifacts / "source",
            cases={name: CASES[name] for name in RESOURCE_CASES})
        cls.ir, cls.contracts, cls.joined = source_inputs(*cls.inputs,
            extension=LifetimeStrategy.extension, **cls.options)
        profile = next(item for item in cls.ir["profiles"] if item["id"] == PROFILE)
        cls.functions = {item["qualified_name"].removeprefix("async_fixture::"): item
                         for item in profile["functions"]}
        outcomes = {}
        for name in sorted(RESOURCE_CASES):
            fn = cls.functions[name]
            _, outcomes[fn["id"]] = expected_cases(cls.ir, cls.contracts, cls.joined, fn, None)
        cls.outcomes = outcomes
        cls.strategy = AsyncProofStrategy(expected_outcomes=outcomes,
            factor_targets=[cls.functions[name]["id"] for name in sorted(RESOURCE_CASES)])
        cls.tools = ProofTools(RATTLE, ANTT, CORE, Path("/usr/local/bin/bazel"), timeout=120)

    def test_all_three_original_source_claims_are_checked(self):
        report = assess_source_contracts(*self.inputs, self.artifacts / "assessment", self.tools,
            strategy=self.strategy, **self.options)
        self.assertEqual(report["status"], "unproved")
        self.assertEqual(report["proof_scope"], "source-contracts")
        self.assertIn("no bounded-safety", report["progress"])
        profile = next(item for item in report["profiles"] if item["id"] == PROFILE)
        for name in sorted(RESOURCE_CASES):
            with self.subTest(name=name):
                fn = self.functions[name]
                target = next(item for item in profile["functions"] if item["target_id"] == fn["id"])
                self.assertEqual(target["outcome"], "unproved")
                self.assertEqual(target["checks"]["ir_to_rattle_mir"]["status"], "unproved")
                for key in ("source_contract", "source_contract_kernel", "kernel:obligations.safety",
                            "kernel:obligations.ownership_cleanup", "kernel:obligations.expected_outcomes"):
                    self.assertEqual(target["checks"][key]["status"], "checked", target["checks"])
                project = Path(target["checks"]["source_contract"]["cwd"]).parent
                self.check_unchanged(project, fn, target)

    def check_unchanged(self, project, fn, target):
        receipt = json.loads((project / "specification/inputs/proof-factoring.json").read_text())
        encoding = json.loads((project / "specification/inputs/encoding.json").read_text())
        original = (project / "specification/inputs/original-obligations.antt").read_text()
        rewritten = (project / "antt/src/Lib.antt").read_text()
        self.assertEqual(receipt["strategy"], self.strategy.identity())
        n = sum(item["kind"] != "source-parameter" for item in encoding["inputs"])
        self.assertEqual([row["vector"] for row in receipt["coverage"]],
                         list(map(list, itertools.product((0, 1), repeat=n))))
        for theorem in ("source_contract", "safety", "ownership_cleanup", "expected_outcomes"):
            signature = next(line for line in original.splitlines() if line.startswith(theorem + " : "))
            self.assertEqual(rewritten.splitlines().count(signature), 1)
            # The existing unsigned bound remains; every environment is Nat.
            self.assertIn("p0 < 4294967296", signature)
            for i, item in enumerate(encoding["inputs"]):
                if item["kind"] != "source-parameter":
                    self.assertNotIn("p" + str(i) + " < ", signature)
        model = (project / "specification/src/Lib.antt").read_bytes()
        offset, count = receipt["original_model_offset"], receipt["original_model_bytes"]
        self.assertEqual(hashlib.sha256(model[offset:offset + count]).hexdigest(), receipt["original_model_sha256"])
        self.assertEqual(receipt["statement_required_cells"]["ownership_cleanup"],
                         [0, *[address + 3 for address in encoding["allocations"]]])
        for case in receipt["cases"]:
            check = target["checks"]["kernel:cpp_contracts_checked." + case["name"]]
            self.assertEqual(check["status"], "checked")
            self.assertIn("axioms: none", Path(check["log"]).read_text())

    def test_wrong_intermediate_store_is_refused(self):
        fn = self.functions["transferred_resource"]
        project = self.artifacts / "wrong-intermediate-store"
        self.strategy.generate_source_contracts(self.ir, PROFILE, fn["id"], self.joined[PROFILE, fn["id"]],
            self.contracts, project, RATTLE, self.tools.antt_root)
        receipt = json.loads((project / "specification/inputs/proof-factoring.json").read_text())
        case = next(item for item in receipt["cases"] if item["final_cells"].get("1") == "73")
        alias = case["root_memory"].split()[0].lstrip("(")
        path = project / "specification/src/Lib.antt"
        lines = path.read_text().splitlines()
        matched = [i for i, line in enumerate(lines) if line.startswith(alias + " ") and " = " in line]
        self.assertEqual(len(matched), 1)
        index = matched[0]
        self.assertIn("cond (eqb index 1) 73 ", lines[index])
        lines[index] = lines[index].replace("cond (eqb index 1) 73 ", "cond (eqb index 1) 74 ", 1)
        path.write_text("\n".join(lines) + "\n")
        process = subprocess.run([ANTT, "check", "src"], cwd=project / "antt", text=True,
            capture_output=True, timeout=120, env={**os.environ, "ANTT_CACHE_DIR": str(project / "rejected-cache")})
        (project / "rejected.log").write_text(process.stdout + process.stderr)
        self.assertEqual(process.returncode, 1)
        self.assertIn("not admitted", process.stdout + process.stderr)


if __name__ == "__main__":
    unittest.main()
