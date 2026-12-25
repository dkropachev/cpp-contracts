"""Rust nightly and AnTT end-to-end tests for incremental verification (#49)."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.incremental import verify_incremental
from cpp_contracts.verification import BuildResources, ProofTools

from tests.test_incremental_verification import (
    ANTT,
    ANTT_CORE,
    BAZEL,
    DOWNSTREAM_RUST,
    ENVIRONMENT,
    HAVE_ANTT,
    RATTLE,
    ROOT,
    _make_stub_tools,
    _stub_check_result,
)


def _have_rust_nightly():
    try:
        from cpp_contracts.rust_frontend import PINNED_NIGHTLY
        from cpp_contracts.rust_frontend.extract import _toolchain_info
        _toolchain_info(PINNED_NIGHTLY)
        return True
    except Exception:
        return False


HAVE_RUST_NIGHTLY = _have_rust_nightly()


def _prepare_downstream_rust_copy(tmp_dir):
    dest = Path(tmp_dir) / "downstream_rust"
    shutil.copytree(DOWNSTREAM_RUST, dest)
    cargo_toml = dest / "Cargo.toml"
    macro_path = (ROOT / "rust/contracts-macros").resolve()
    cargo_toml.write_text(
        cargo_toml.read_text().replace("../../rust/contracts-macros", str(macro_path))
    )
    subprocess.run(["git", "init", "-q"], cwd=dest, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=dest, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=dest, check=True)
    subprocess.run(["git", "add", "."], cwd=dest, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "initial"], cwd=dest, check=True)
    return dest


class IncrementalRustEndToEndTests(unittest.TestCase):
    def setUp(self):
        self.tool_id = {"repository_revision": "r1", "binaries": {"antt": "h1", "rattle": "h2"}}

    @unittest.skipUnless(HAVE_RUST_NIGHTLY, "requires pinned Rust nightly-2026-08-20 with rustc-dev")
    def test_end_to_end_real_rust_downstream_fixture_reuse_and_invalidation(self):
        from cpp_contracts.rust_frontend import PINNED_NIGHTLY, ensure_driver_built, extract_rust_shared_input

        driver_bin, _ = ensure_driver_built(toolchain=PINNED_NIGHTLY)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            rust_repo = _prepare_downstream_rust_copy(tmp_path)
            target_dir = tmp_path / "rust-target"
            store = tmp_path / "evidence-store"
            tools = _make_stub_tools(tmp_path)
            lock = ENVIRONMENT / "toolchain.lock.json"

            def extract(profile="dev", features=()):
                return extract_rust_shared_input(
                    rust_repo / "Cargo.toml",
                    package="downstream_rust_example",
                    profile=profile,
                    features=features,
                    driver_binary=driver_bin,
                    target_dir=target_dir,
                    force_rebuild=True,
                )

            proved_names = []

            def check_and_record(project, *, proof_scope="full"):
                binding = json.loads((Path(project) / "binding.json").read_text())
                proved_names.append(binding["qualified_name"])
                return _stub_check_result(proof_scope=proof_scope, passing=True)

            # 1. Cold run: extracts real Rust MIR & generates real Rattle/AnTT files for all 3 functions
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=check_and_record):
                cold_rep, cold_idx = verify_incremental(
                    extract, lock, tmp_path / "run-1-cold", tools,
                    evidence_store=store, max_workers=2, proof_scope="full",
                )
            self.assertEqual(cold_rep["status"], "proved")
            self.assertEqual(cold_rep["incremental"]["cache"]["hits"], 0)
            self.assertEqual(cold_rep["incremental"]["cache"]["misses"], 3)
            self.assertEqual(cold_rep["incremental"]["cache"]["stored"], 3)
            self.assertEqual(
                set(proved_names),
                {
                    "downstream_rust_example::min_u32",
                    "downstream_rust_example::wrap_add_u32",
                    "downstream_rust_example::checked_inc_u32",
                },
            )

            # 2. Unrelated change: edit ONLY checked_inc_u32 -> min_u32 and wrap_add_u32 get cache hits!
            lib_rs = rust_repo / "src/lib.rs"
            lib_rs.write_text(
                lib_rs.read_text()
                .replace("requires(x < 4294967295)", "requires(x < 4294967294)")
                .replace("ensures(result == x + 1)", "ensures(result == x + 2)")
                .replace("x.wrapping_add(1)", "x.wrapping_add(2)")
            )
            proved_names.clear()
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=check_and_record):
                warm_rep, warm_idx = verify_incremental(
                    extract, lock, tmp_path / "run-2-warm", tools,
                    evidence_store=store, previous_index=cold_idx, max_workers=2, proof_scope="full",
                )
            self.assertEqual(warm_rep["status"], "proved")
            self.assertEqual(warm_rep["incremental"]["cache"]["hits"], 2)
            self.assertEqual(warm_rep["incremental"]["cache"]["misses"], 1)
            self.assertEqual(proved_names, ["downstream_rust_example::checked_inc_u32"])

            # 3. Add a second module with a new function -> all 3 existing functions hit cache!
            (rust_repo / "src/extra.rs").write_text(
                "use cpp_contracts_macros::contract;\n\n"
                "#[contract(requires(true), ensures(result == a.wrapping_sub(b)))]\n"
                "pub fn wrap_sub_u32(a: u32, b: u32) -> u32 {\n"
                "    a.wrapping_sub(b)\n"
                "}\n"
            )
            lib_rs.write_text(lib_rs.read_text() + "\npub mod extra;\n")
            proved_names.clear()
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=check_and_record):
                mod2_rep, mod2_idx = verify_incremental(
                    extract, lock, tmp_path / "run-3-mod2", tools,
                    evidence_store=store, previous_index=warm_idx, max_workers=2, proof_scope="full",
                )
            self.assertEqual(mod2_rep["status"], "proved")
            self.assertEqual(mod2_rep["incremental"]["cache"]["hits"], 3)
            self.assertEqual(mod2_rep["incremental"]["cache"]["misses"], 1)
            self.assertEqual(proved_names, ["downstream_rust_example::extra::wrap_sub_u32"])

            # 4. Change profile (dev -> release) -> broadens to full, 0 cache hits!
            proved_names.clear()
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=check_and_record):
                rel_rep, _ = verify_incremental(
                    lambda: extract(profile="release"), lock, tmp_path / "run-4-release", tools,
                    evidence_store=store, previous_index=mod2_idx, max_workers=2, proof_scope="full",
                )
            self.assertEqual(rel_rep["incremental"]["cache"]["hits"], 0)
            self.assertEqual(rel_rep["incremental"]["cache"]["misses"], 4)
            self.assertTrue(rel_rep["incremental"]["selection"]["rust-release"]["broadened_to_full"])

            # 5. Tamper with stored evidence for min_u32 AND make checker refuse -> CANNOT produce proved verdict!
            min_fn = next(
                f for f in mod2_rep["profiles"][0]["functions"]
                if f["qualified_name"] == "downstream_rust_example::min_u32"
            )
            ev_path = Path(min_fn["reused_evidence_path"])
            ev_data = json.loads(ev_path.read_text())
            ev_data["qualified_name"] = "tampered::name"
            ev_path.write_text(json.dumps(ev_data))
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope, passing=False)):
                tamper_rep, _ = verify_incremental(
                    extract, lock, tmp_path / "run-5-tamper", tools,
                    evidence_store=store, previous_index=mod2_idx, max_workers=2, proof_scope="full",
                )
            self.assertNotEqual(tamper_rep["status"], "proved")
            tamper_min = next(
                f for f in tamper_rep["profiles"][0]["functions"]
                if f["qualified_name"] == "downstream_rust_example::min_u32"
            )
            self.assertFalse(tamper_min["reused"])
            self.assertEqual(tamper_min["outcome"], "unproved")

    @unittest.skipUnless(HAVE_ANTT and HAVE_RUST_NIGHTLY, "requires pinned AnTT and Rust nightly-2026-08-20")
    def test_end_to_end_real_rust_downstream_fixture_with_real_antt_source_contracts(self):
        from cpp_contracts.rust_frontend import PINNED_NIGHTLY, ensure_driver_built, extract_rust_shared_input

        driver_bin, _ = ensure_driver_built(toolchain=PINNED_NIGHTLY)
        tools = ProofTools(
            RATTLE, ANTT, ANTT_CORE, BAZEL,
            timeout=300,
            build_resources=BuildResources(jobs=2, memory_mb=4096),
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            rust_repo = _prepare_downstream_rust_copy(tmp_path)
            target_dir = tmp_path / "rust-target"
            store = tmp_path / "evidence-store"
            lock = ENVIRONMENT / "toolchain.lock.json"

            def extract():
                return extract_rust_shared_input(
                    rust_repo / "Cargo.toml",
                    package="downstream_rust_example",
                    profile="dev",
                    driver_binary=driver_bin,
                    target_dir=target_dir,
                    force_rebuild=True,
                )

            # 1. Cold run with REAL AnTT + antt-core --kernel both (lightweight source-contracts scope)
            cold_rep, cold_idx = verify_incremental(
                extract, lock, tmp_path / "antt-cold", tools,
                evidence_store=store, max_workers=2, proof_scope="source-contracts",
            )
            self.assertEqual(cold_rep["status"], "unproved")
            self.assertEqual(cold_rep["incremental"]["cache"]["hits"], 0)
            self.assertEqual(cold_rep["incremental"]["cache"]["misses"], 3)
            self.assertEqual(cold_rep["incremental"]["cache"]["stored"], 3)
            for fn in cold_rep["profiles"][0]["functions"]:
                self.assertEqual(fn["evidence_stages"]["source_contract"]["status"], "checked")
                self.assertEqual(fn["outcome"], "unproved")

            # 2. Unrelated change to checked_inc_u32 -> min_u32 & wrap_add_u32 hit immutable store!
            lib_rs = rust_repo / "src/lib.rs"
            lib_rs.write_text(
                lib_rs.read_text()
                .replace("requires(x < 4294967295)", "requires(x < 4294967294)")
                .replace("ensures(result == x + 1)", "ensures(result == x + 2)")
                .replace("x.wrapping_add(1)", "x.wrapping_add(2)")
            )
            warm_rep, warm_idx = verify_incremental(
                extract, lock, tmp_path / "antt-warm", tools,
                evidence_store=store, previous_index=cold_idx, max_workers=2, proof_scope="source-contracts",
            )
            self.assertEqual(warm_rep["status"], "unproved")
            self.assertEqual(warm_rep["incremental"]["cache"]["hits"], 2)
            self.assertEqual(warm_rep["incremental"]["cache"]["misses"], 1)
            self.assertEqual(warm_rep["incremental"]["cache"]["stored"], 1)
            by_name = {f["qualified_name"]: f for f in warm_rep["profiles"][0]["functions"]}
            self.assertTrue(by_name["downstream_rust_example::min_u32"]["reused"])
            self.assertTrue(by_name["downstream_rust_example::wrap_add_u32"]["reused"])
            self.assertFalse(by_name["downstream_rust_example::checked_inc_u32"]["reused"])
            self.assertEqual(by_name["downstream_rust_example::checked_inc_u32"]["evidence_stages"]["source_contract"]["status"], "checked")

            # 3. Compare warm selection & keys against a fresh run (no previous index, empty store)
            fresh_rep, _ = verify_incremental(
                extract, lock, tmp_path / "antt-fresh", tools,
                evidence_store=tmp_path / "empty-store", max_workers=2, proof_scope="source-contracts",
            )
            fresh_by_name = {f["qualified_name"]: f for f in fresh_rep["profiles"][0]["functions"]}
            for qname, warm_fn in by_name.items():
                self.assertEqual(warm_fn["proof_input_key"], fresh_by_name[qname]["proof_input_key"])
                self.assertEqual(
                    warm_fn["evidence_stages"]["source_contract"]["status"],
                    fresh_by_name[qname]["evidence_stages"]["source_contract"]["status"],
                )


if __name__ == "__main__":
    unittest.main()
