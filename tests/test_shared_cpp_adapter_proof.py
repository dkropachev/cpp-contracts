"""Proof-tool tests for the C++ shared scalar adapter (AnTT and Rattle)."""

import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.shared.cpp_adapter import extract_cpp_shared_input
from cpp_contracts.shared.verify import assess_shared_source
from cpp_contracts.verification import BuildResources, ProofTools

from test_shared_cpp_adapter import ANTT, ANTT_CORE, BAZEL, ENVIRONMENT, RATTLE, prepare_cpp_fixture


class SharedCppAdapterProofTests(unittest.TestCase):
    @unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file() and (RATTLE / "build/rattle").is_file(),
                         "requires pinned AnTT and Rattle proof tools")
    def test_shared_source_contracts_check_positive_and_reject_broken_cpp(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, db = prepare_cpp_fixture(tmp)
            extract = lambda: extract_cpp_shared_input(
                source, db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                selected_profiles=["c++23-dev"], include_prefixes=["src"],
            )
            bundle = extract()
            profile = next(p for p in bundle["profiles"] if p["id"] == "c++23-dev")
            by_name = {u["qualified_name"].split("::")[-1]: u for u in profile["units"]}
            tools = ProofTools(RATTLE, ANTT, ANTT_CORE, BAZEL, timeout=300,
                               build_resources=BuildResources(jobs=2, memory_mb=8000))
            report = assess_shared_source(
                extract,
                ENVIRONMENT / "toolchain.lock.json",
                Path(tmp) / "shared-assess",
                tools,
                checked_targets=[
                    ("c++23-dev", by_name["wrap"]["target_id"]),
                    ("c++23-dev", by_name["broken"]["target_id"]),
                ],
                counterexamples={by_name["broken"]["target_id"]: [1]},
            )
            self.assertEqual(report["language"], "cpp")
            self.assertEqual(report["guarantee_level"], "source-level-only")
            fn_by_id = {f["target_id"]: f for f in next(p for p in report["profiles"] if p["id"] == "c++23-dev")["functions"]}
            wrap_res = fn_by_id[by_name["wrap"]["target_id"]]
            broken_res = fn_by_id[by_name["broken"]["target_id"]]
            self.assertEqual(wrap_res["evidence_stages"]["source_contract"]["status"], "checked")
            self.assertEqual(broken_res["outcome"], "violated")
            self.assertEqual(broken_res["counterevidence"]["status"], "checked")


if __name__ == "__main__":
    unittest.main()
