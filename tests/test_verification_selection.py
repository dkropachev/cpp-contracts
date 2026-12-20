"""Actual selected source bodies remain separate from contract inventory scope."""

import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.ir import current_implementation, extract_ir, IRError
from cpp_contracts.verification import ProofTools, VerificationError, verify
from cpp_contracts.verification import check
from cpp_contracts.verification.check import source_inputs


class VerificationSelectionTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        (self.root / "src").mkdir()
        self.header = self.root / "support.hh"
        self.header.write_text("inline unsigned plus(unsigned n) { return n + 2u; }\n")
        (self.root / "src/entry.cc").write_text('#include "../support.hh"\nunsigned entry(unsigned n) { return plus(n); }\n')
        database = self.root / "compile_commands.json"
        database.write_text(json.dumps([{"directory": str(self.root), "file": "src/entry.cc",
                                         "arguments": ["clang++", "-c", "src/entry.cc"]}]))
        environment = Path(__file__).resolve().parents[1] / "environment"
        self.inputs = self.root, database, environment / "profiles.json", environment / "toolchain.lock.json"
        self.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["src"]}
        original = inventory(*self.inputs, **self.options)
        self.assertEqual(original["profiles"][0]["status"], "inventoried", original)
        self.entry, = original["profiles"][0]["functions"]
        # Consume shared native reference identities, without local AST discovery.
        references = {reference["id"] for reference in self.entry["references"]}
        self.selected = tuple(references)
        self.assertEqual(len(self.selected), 1)
        scaffold(original)
        path = self.root / "src/entry.cc.contracts.hpp"
        declaration = stub(self.entry)[0]
        path.write_text(path.read_text().replace("//@ status pending\n" + declaration,
            "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing\n" + declaration))

    def test_actual_selection_changes_only_extraction_and_binds_supporting_source(self):
        baseline, contracts, _ = source_inputs(*self.inputs, **self.options)
        empty, empty_contracts, _ = source_inputs(*self.inputs, selected_definitions=(), **self.options)
        self.assertEqual(baseline, empty)
        self.assertEqual(contracts, empty_contracts)
        selected, selected_contracts, joined = source_inputs(*self.inputs, selected_definitions=self.selected, **self.options)
        profile = selected["profiles"][0]
        self.assertEqual(profile["status"], "extracted", profile)
        self.assertEqual([f["id"] for f in profile["functions"]], [self.entry["id"]])
        support, = profile["supporting_definitions"]
        self.assertEqual(support["id"], self.selected[0])
        self.assertEqual(support["closure_status"], "extracted", support)
        self.assertEqual(profile["functions"][0]["closure_status"], "extracted")
        self.assertEqual(selected_contracts, contracts)
        self.assertEqual(set(joined), {("c++23-dev", self.entry["id"])})
        self.assertEqual(selected["selected_definitions"], list(self.selected))
        self.assertEqual(selected["implementation"], current_implementation(selected_definitions=self.selected))
        self.assertNotEqual(selected["implementation"], baseline["implementation"])
        before = support["source_fingerprint"], support["dependency_fingerprint"]
        self.header.write_text(self.header.read_text().replace("+ 2u", "+ 3u"))
        with self.assertRaisesRegex(VerificationError, "contract lint failed.*stale"):
            source_inputs(*self.inputs, selected_definitions=self.selected, **self.options)
        # Raw extraction exposes changed bytes; the old contract remains stale.
        fresh = extract_ir(*self.inputs, selected_definitions=self.selected, **self.options)
        changed, = fresh["profiles"][0]["supporting_definitions"]
        self.assertNotEqual(before[0], changed["source_fingerprint"])
        self.assertNotEqual(before[1], changed["dependency_fingerprint"])
        for invalid in ([*self.selected], self.selected * 2, ("unrelated",)):
            with self.subTest(invalid=invalid), self.assertRaises(IRError):
                source_inputs(*self.inputs, selected_definitions=invalid, **self.options)

    @unittest.skipUnless(Path("/opt/rattle/rattle").is_dir(), "requires pinned tool identity")
    def test_verify_retains_selection_on_final_actual_source_replay_without_proving_calls(self):
        tools = ProofTools(Path("/opt/rattle/rattle"), Path(os.environ["ANTT"]),
                           Path(os.environ["ANTT_CORE"]), Path(os.environ["BAZEL"]))
        # Observe both real extractions; the scalar strategy rejects the call
        # before any proof executable runs. This is an API/provenance check.
        with patch.object(check, "source_inputs", wraps=source_inputs) as captures:
            report = verify(*self.inputs, self.root / "verification", tools,
                            selected_definitions=self.selected, **self.options)
        self.assertEqual(captures.call_count, 2)
        self.assertTrue(all(call.kwargs["selected_definitions"] == self.selected for call in captures.call_args_list))
        self.assertEqual(report["selected_definitions"], list(self.selected))
        target, = report["profiles"][0]["functions"]
        self.assertEqual(target["outcome"], "unsupported")
        self.assertEqual(target["checks"], {})
        self.assertEqual(target["binding"]["extractor"], current_implementation(selected_definitions=self.selected))
        ir = json.loads((self.root / "verification/input-ir.json").read_text())
        contracts = json.loads((self.root / "verification/input-contracts.json").read_text())
        self.assertEqual(len(ir["profiles"][0]["supporting_definitions"]), 1)
        self.assertEqual([entry["target_id"] for entry in contracts["contracts"]], [self.entry["id"]])


if __name__ == "__main__":
    unittest.main()
