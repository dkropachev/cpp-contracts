"""Cold and incremental source-component checks against actual Clang and AnTT."""

from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.contracts import scaffold
from cpp_contracts.incremental import (
    compare_clean_and_incremental, load_replay_bundle, verify_incremental, verify_replay_bundle,
)
from cpp_contracts.inventory import inventory
from cpp_contracts.shared.cpp_adapter import extract_cpp_shared_input
from cpp_contracts.shared.schema import canonical_digest
from cpp_contracts.verification import ProofTools


ENV = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))
TOOLS = ProofTools(Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle")),
                   Path("/usr/local/bin/antt"), Path("/usr/local/bin/antt-core"), Path("/usr/local/bin/bazel"))


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class HeaderReplay(unittest.TestCase):
    def test_single_header_edit_invalidates_checked_result(self):
        artifacts = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if artifacts:
            Path(artifacts).mkdir(parents=True, exist_ok=True)
        root = Path(tempfile.mkdtemp(dir=artifacts))
        if not artifacts:
            self.addCleanup(shutil.rmtree, root)
        source = root / "library"
        source.mkdir()
        header = source / "identity.hh"
        sidecar = source / "identity.hh.contracts.hpp"
        (source / "probe.cc").write_text('#include "identity.hh"\n')
        db = root / "compile_commands.json"
        db.write_text(json.dumps([dict(directory=str(source), file="probe.cc",
                                       arguments=["clang++", "-std=c++23", "-c", "probe.cc"])]))
        lock = ENV / "toolchain.lock.json"
        args = source, db, ENV / "profiles.json", lock
        options = dict(selected_profiles=["c++23-dev"])

        def git(*args):
            subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                            "-c", "commit.gpgsign=false", *args], cwd=source, check=True)

        def write(expression):
            header.write_text("inline unsigned identity(unsigned x) { return " + expression + "; }\n")
            sidecar.unlink(missing_ok=True)
            current = inventory(*args, **options)
            scaffold(current)
            sidecar.write_text(sidecar.read_text().replace(
                "//@ status pending", "//@ status ready\n//@ requires true\n//@ ensures result == x\n"
                "//@ throws false\n//@ modifies nothing"))
            git("add", ".")
            git("commit", "-qm", "Check expression " + expression)
            function, = current["profiles"][0]["functions"]
            return function["id"]

        def extract():
            return extract_cpp_shared_input(*args, **options)

        def run(name, previous=None):
            report, _ = verify_incremental(
                extract, lock, root / name, TOOLS, evidence_store=root / ("fresh-store" if name == "fresh" else "store"),
                previous_index=root / previous / "index.json" if previous else None,
                max_workers=1, proof_scope="source-contracts", counterexamples={target: [1]},
            )
            row, = report["profiles"][0]["functions"]
            self.assertNotIn(report["status"], ("proved", "conditional", "tool-error"))
            return row, load_replay_bundle(root / name)

        git("init", "-q")
        target = write("x")
        cold, before = run("cold")
        self.assertEqual(cold["checks"]["source_contract_kernel"]["status"], "checked")
        header.touch()
        warm, unchanged = run("warm", "cold")
        self.assertTrue(warm["reused"])
        replay = verify_replay_bundle(unchanged, fresh_extract_fn=extract, evidence_store=root / "store")
        self.assertEqual(replay["model_proof_validity"]["store_verified"], 1)
        self.assertEqual(replay["status"], "incomplete")
        comparison = compare_clean_and_incremental(before, unchanged)
        self.assertTrue(comparison["equivalent"], comparison["discrepancies"])
        self.assertEqual(write("0u"), target)
        broken, after = run("edit", "warm")
        self.assertFalse(broken["reused"])
        self.assertEqual(broken["outcome"], "violated")
        self.assertEqual(broken["counterevidence"]["arguments"], [1])
        self.assertEqual(broken["counterevidence"]["checks"]["kernels"]["status"], "checked")
        fresh, reference = run("fresh")
        self.assertEqual(fresh["outcome"], "violated")
        checked = verify_replay_bundle(after, fresh_extract_fn=extract)
        self.assertEqual(checked["model_proof_validity"]["errors"], [])
        key, = after["verdicts"]
        for field, value in (("arguments", [0]), ("kernels_log_sha256", None)):
            corrupt = deepcopy(after)
            corrupt["kernel_logs"][key]["counterevidence"][field] = value
            del corrupt["bundle_sha256"]
            corrupt["bundle_sha256"] = canonical_digest(corrupt)
            self.assertEqual(verify_replay_bundle(corrupt)["model_proof_validity"]["status"], "failed")
        comparison = compare_clean_and_incremental(reference, after)
        self.assertTrue(comparison["equivalent"], comparison["discrepancies"])
        self.assertFalse(compare_clean_and_incremental(before, after)["equivalent"])
        stale = verify_replay_bundle(before, fresh_extract_fn=extract)
        self.assertEqual(stale["source_correspondence"]["status"], "failed")
