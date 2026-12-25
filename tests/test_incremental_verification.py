"""Tests for conservative affected-contract selection and immutable evidence reuse (#49)."""

import contextlib
import copy
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

from cpp_contracts import cli
from cpp_contracts.incremental import (
    EvidenceStoreError,
    build_dependency_graph,
    can_reuse_caller_across_callee_body_change,
    compute_proof_input_key,
    lookup_checked_evidence,
    select_affected_contracts,
    store_checked_evidence,
    verify_incremental,
)
from cpp_contracts.reports import render_text, summarize
from cpp_contracts.runs import Run, load_run
from cpp_contracts.shared.schema import canonical_digest, unit_fingerprint
from cpp_contracts.shared.verify import SharedVerificationError
from cpp_contracts.verification import BuildResources, ProofTools
from tests.test_shared_interface import hex64, make_add_unit, make_bundle, make_min_unit

ROOT = Path(__file__).resolve().parents[1]
ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", ROOT / "environment"))
DOWNSTREAM_RUST = ROOT / "examples/downstream-rust"
RATTLE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
ANTT_CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))
BAZEL = Path(os.environ.get("BAZEL", "/usr/local/bin/bazel"))
HAVE_ANTT = ANTT.is_file() and ANTT_CORE.is_file() and (RATTLE.parent / "antt/lib").is_dir()


def _have_rust_nightly():
    try:
        from cpp_contracts.rust_frontend import PINNED_NIGHTLY
        from cpp_contracts.rust_frontend.extract import _toolchain_info
        _toolchain_info(PINNED_NIGHTLY)
        return True
    except Exception:
        return False


def _have_libclang():
    try:
        from cpp_contracts.inventory.clang import Clang
        Clang()
        return True
    except Exception:
        return False


HAVE_RUST_NIGHTLY = _have_rust_nightly()
HAVE_LIBCLANG = _have_libclang()


def _make_multi_unit_bundle(language="rust"):
    u_min = make_min_unit(language)
    u_add = make_add_unit(language, wrapping=True)
    u_add["target_id"] = f"{'clang' if language == 'cpp' else 'rustc'}:{hex64(f'{language}:add')}"
    u_add["unit_fingerprint"] = unit_fingerprint(u_add)

    # Caller that depends on u_min (callee)
    u_caller = make_min_unit(language)
    u_caller["target_id"] = f"{'clang' if language == 'cpp' else 'rustc'}:{hex64(f'{language}:caller')}"
    u_caller["qualified_name"] = "caller_fn" if language == "cpp" else "sample::caller_fn"
    u_caller["dependencies"] = [{
        "target_id": u_min["target_id"],
        "qualified_name": u_min["qualified_name"],
        "kind": "internal",
        "status": "extracted",
        "used_as_axiom": False,
    }]
    u_caller["unit_fingerprint"] = unit_fingerprint(u_caller)

    # Transitive caller depending on u_caller
    u_top = make_min_unit(language)
    u_top["target_id"] = f"{'clang' if language == 'cpp' else 'rustc'}:{hex64(f'{language}:top')}"
    u_top["qualified_name"] = "top_fn" if language == "cpp" else "sample::top_fn"
    u_top["dependencies"] = [{
        "target_id": u_caller["target_id"],
        "qualified_name": u_caller["qualified_name"],
        "kind": "internal",
        "status": "extracted",
        "used_as_axiom": False,
    }]
    u_top["unit_fingerprint"] = unit_fingerprint(u_top)

    bundle = make_bundle(u_min)
    bundle["profiles"][0]["units"] = [u_min, u_add, u_caller, u_top]
    return bundle, u_min, u_add, u_caller, u_top


def _make_index(bundle, selection):
    pid = bundle["profiles"][0]["id"]
    p_sel = selection["profiles"][pid]
    units_map = {}
    for u in bundle["profiles"][0]["units"]:
        tid = u["target_id"]
        units_map[tid] = {
            "target_id": tid,
            "qualified_name": u["qualified_name"],
            "proof_input_key": p_sel["proof_input_keys"][tid]["key"],
            "base_key": p_sel["proof_input_keys"][tid]["base_key"],
            "theorem_digest": p_sel["proof_input_keys"][tid]["theorem_digest"],
            "source_fingerprint": u["freshness"]["source_fingerprint"],
            "contract_fingerprint": u["freshness"]["contract_fingerprint"],
            "ir_fingerprint": u["freshness"]["ir_fingerprint"],
            "assumptions": u["assumptions"],
            "outcome": "proved",
        }
    return {
        "schema_version": 1,
        "kind": "incremental-verification-index",
        "language": bundle["language"],
        "global_env_fingerprint": selection["global_env_fingerprint"],
        "dependency_graph": selection["dependency_graph"],
        "profiles": {
            pid: {
                "status": "extracted",
                "configuration_fingerprint": canonical_digest(bundle["profiles"][0]["configuration"]),
                "units": units_map,
            }
        },
    }


def _make_stub_tools(tmp_path):
    rattle_root = Path(tmp_path) / "fake-rattle/rattle"
    antt_root = rattle_root.parent / "antt"
    (rattle_root / "bazel").mkdir(parents=True, exist_ok=True)
    (antt_root / "lib").mkdir(parents=True, exist_ok=True)
    return ProofTools(
        rattle_root=rattle_root,
        antt=Path(tmp_path) / "fake-antt",
        antt_core=Path(tmp_path) / "fake-antt-core",
        bazel=Path(tmp_path) / "fake-bazel",
        timeout=120,
        build_resources=BuildResources(jobs=2, memory_mb=4096),
    )


def _stub_check_result(proof_scope="full", *, passing=True):
    sc_status = "checked" if passing else "unproved"
    if proof_scope == "full":
        mir_status = "checked" if passing else "unproved"
        outcome = "proved" if passing else "unproved"
    else:
        mir_status = "unproved"
        outcome = "unproved"
    return {
        "outcome": outcome,
        "checks": {
            "source_contract": {"status": sc_status},
            "source_contract_kernel": {"status": sc_status},
            "ir_to_rattle_mir": {"status": mir_status},
        },
        "generated_inputs": {},
    }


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


def _prepare_cpp_multi_tu_fixture(tmp_dir):
    from cpp_contracts.contracts import scaffold
    from cpp_contracts.inventory import inventory

    source = Path(tmp_dir) / "cpp_multi_tu"
    (source / "src").mkdir(parents=True)
    (source / "src/math_ops.cc").write_text(
        "namespace demo {\n"
        "unsigned min_u32(unsigned a, unsigned b) noexcept {\n"
        "    if (a <= b) { return a; } else { return b; }\n"
        "}\n"
        "unsigned wrap_add_u32(unsigned a, unsigned b) noexcept {\n"
        "    return a + b;\n"
        "}\n"
        "}\n"
    )
    (source / "src/extra_ops.cc").write_text(
        "namespace demo {\n"
        "unsigned inc_u32(unsigned x) noexcept {\n"
        "    return x + 1u;\n"
        "}\n"
        "}\n"
    )
    subprocess.run(["git", "init", "-q"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=source, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=source, check=True)
    subprocess.run(["git", "add", "."], cwd=source, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "initial"], cwd=source, check=True)

    db = source / "build/compile_commands.json"
    db.parent.mkdir(parents=True, exist_ok=True)
    db.write_text(json.dumps([
        {
            "directory": str(source),
            "file": str(source / "src/math_ops.cc"),
            "arguments": ["clang++", "-std=c++23", "-c", "src/math_ops.cc", "-o", "build/math_ops.o"],
        },
        {
            "directory": str(source),
            "file": str(source / "src/extra_ops.cc"),
            "arguments": ["clang++", "-std=c++23", "-c", "src/extra_ops.cc", "-o", "build/extra_ops.o"],
        },
    ]))

    inv = inventory(
        source, db, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
        selected_profiles=["c++23-dev"], include_prefixes=["src"],
    )
    scaffold(inv)

    specs = {
        "min_u32": ("true", "result <= a && result <= b && (result == a || result == b)"),
        "wrap_add_u32": ("true", "result == machine(a + b)"),
        "inc_u32": ("x < 4294967295", "result == x + 1"),
    }
    for sidecar in (source / "src/math_ops.cc.contracts.hpp", source / "src/extra_ops.cc.contracts.hpp"):
        updated = []
        for block in sidecar.read_text().split("\n\n"):
            for name, (req, ens) in specs.items():
                if f"//@ target demo::{name}(" in block:
                    block = block.replace(
                        "//@ status pending",
                        f"//@ status ready\n//@ requires {req}\n//@ ensures {ens}\n//@ throws false\n//@ modifies nothing",
                    )
            updated.append(block)
        sidecar.write_text("\n\n".join(updated))

    subprocess.run(["git", "add", "src"], cwd=source, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "add contracts"], cwd=source, check=True)
    return source, db


class IncrementalSelectionAndReuseTests(unittest.TestCase):
    def setUp(self):
        self.tool_id = {"repository_revision": "r1", "binaries": {"antt": "h1", "rattle": "h2"}}
        self.verifier_id = {"fingerprint": hex64("verifier-v1")}

    def test_callee_body_change_conservatively_selects_transitive_callers_and_skips_unrelated(self):
        bundle, u_min, u_add, u_caller, u_top = _make_multi_unit_bundle("rust")
        pid = bundle["profiles"][0]["id"]

        # Cold selection broadens to full scope
        cold = select_affected_contracts(
            bundle, None, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        self.assertTrue(cold["profiles"][pid]["broadened_to_full"])
        self.assertEqual(len(cold["profiles"][pid]["selected_targets"]), 4)
        index = _make_index(bundle, cold)

        # Mutate ONLY u_min body (contract unchanged) -> selects u_min AND transitive callers (u_caller, u_top),
        # while unrelated u_add remains reusable!
        mutated = copy.deepcopy(bundle)
        mut_min = mutated["profiles"][0]["units"][0]
        mut_min["freshness"]["ir_fingerprint"] = hex64("new-min-body")
        mut_min["unit_fingerprint"] = unit_fingerprint(mut_min)

        inc = select_affected_contracts(
            mutated, index, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        ps = inc["profiles"][pid]
        self.assertFalse(ps["broadened_to_full"])
        self.assertEqual(ps["directly_changed"], [u_min["target_id"]])
        self.assertEqual(set(ps["affected_callers"]), {u_caller["target_id"], u_top["target_id"]})
        self.assertEqual(ps["reusable_candidates"], [u_add["target_id"]])

        # Transitive proof_input_keys for BOTH u_caller and u_top MUST change when u_min changes,
        # while unrelated u_add retains its exact proof_input_key.
        cold_keys = cold["profiles"][pid]["proof_input_keys"]
        inc_keys = ps["proof_input_keys"]
        self.assertNotEqual(cold_keys[u_min["target_id"]]["key"], inc_keys[u_min["target_id"]]["key"])
        self.assertNotEqual(cold_keys[u_caller["target_id"]]["key"], inc_keys[u_caller["target_id"]]["key"])
        self.assertNotEqual(cold_keys[u_top["target_id"]]["key"], inc_keys[u_top["target_id"]]["key"])
        self.assertEqual(cold_keys[u_add["target_id"]]["key"], inc_keys[u_add["target_id"]]["key"])

    def test_modular_summary_reuse_requires_checked_call_composition(self):
        bundle, u_min, u_add, u_caller, u_top = _make_multi_unit_bundle("cpp")
        pid = bundle["profiles"][0]["id"]
        compositions = {
            (u_caller["target_id"], u_min["target_id"]): {
                "checked_call_composition": True,
                "caller_target_id": u_caller["target_id"],
                "callee_target_id": u_min["target_id"],
                "composition_theorem_sha256": hex64("checked-comp-thm"),
                "new_callee_outcome": "proved",
            }
        }
        cold = select_affected_contracts(
            bundle,
            None,
            tool_identity=self.tool_id,
            verifier_identity=self.verifier_id,
            allow_modular_summary_reuse=True,
            checked_compositions=compositions,
        )
        index = _make_index(bundle, cold)

        mutated = copy.deepcopy(bundle)
        mut_min = mutated["profiles"][0]["units"][0]
        mut_min["freshness"]["ir_fingerprint"] = hex64("new-body-same-summary")
        mut_min["unit_fingerprint"] = unit_fingerprint(mut_min)

        # Without checked_call_composition=True, or with non-proved callee, or changed assumptions, caller is NOT reused!
        self.assertFalse(
            can_reuse_caller_across_callee_body_change(
                u_caller,
                {"contract_fingerprint": u_min["freshness"]["contract_fingerprint"], "assumptions": []},
                {"target_id": u_min["target_id"], "contract_fingerprint": u_min["freshness"]["contract_fingerprint"],
                 "assumptions": [], "new_outcome": "proved"},
                checked_call_composition={"checked_call_composition": False},
                allow_modular_summary_reuse=True,
            )
        )
        self.assertFalse(
            can_reuse_caller_across_callee_body_change(
                u_caller,
                {"contract_fingerprint": u_min["freshness"]["contract_fingerprint"], "assumptions": []},
                {"target_id": u_min["target_id"], "contract_fingerprint": u_min["freshness"]["contract_fingerprint"],
                 "assumptions": [], "new_outcome": "unproved"},
                checked_call_composition=compositions[(u_caller["target_id"], u_min["target_id"])],
                allow_modular_summary_reuse=True,
            )
        )
        self.assertFalse(
            can_reuse_caller_across_callee_body_change(
                u_caller,
                {"contract_fingerprint": u_min["freshness"]["contract_fingerprint"], "assumptions": []},
                {"target_id": u_min["target_id"], "contract_fingerprint": u_min["freshness"]["contract_fingerprint"],
                 "assumptions": ["extra-assumption"], "new_outcome": "proved"},
                checked_call_composition=compositions[(u_caller["target_id"], u_min["target_id"])],
                allow_modular_summary_reuse=True,
            )
        )

        # With explicit checked call composition receipt AND same summary AND proved callee -> caller & top may be reused
        inc = select_affected_contracts(
            mutated,
            index,
            tool_identity=self.tool_id,
            verifier_identity=self.verifier_id,
            allow_modular_summary_reuse=True,
            checked_compositions=compositions,
        )
        ps = inc["profiles"][pid]
        self.assertEqual(ps["selected_targets"], [u_min["target_id"]])
        self.assertIn(u_caller["target_id"], ps["reusable_candidates"])
        self.assertIn(u_top["target_id"], ps["reusable_candidates"])
        self.assertEqual(
            cold["profiles"][pid]["proof_input_keys"][u_caller["target_id"]]["key"],
            ps["proof_input_keys"][u_caller["target_id"]]["key"],
        )
        self.assertEqual(
            cold["profiles"][pid]["proof_input_keys"][u_top["target_id"]]["key"],
            ps["proof_input_keys"][u_top["target_id"]]["key"],
        )

    def test_changed_contract_profile_compiler_checker_or_model_invalidates_keys_and_selection(self):
        bundle, u_min, u_add, _, _ = _make_multi_unit_bundle("rust")
        pid = bundle["profiles"][0]["id"]
        cold = select_affected_contracts(
            bundle, None, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        index = _make_index(bundle, cold)

        # 1. Changed contract on u_add -> selects u_add only
        b_contract = copy.deepcopy(bundle)
        c_fp = hex64("changed-contract")
        b_contract["profiles"][0]["units"][1]["contract"]["contract_fingerprint"] = c_fp
        b_contract["profiles"][0]["units"][1]["freshness"]["contract_fingerprint"] = c_fp
        b_contract["profiles"][0]["units"][1]["unit_fingerprint"] = unit_fingerprint(
            b_contract["profiles"][0]["units"][1]
        )
        sel_c = select_affected_contracts(
            b_contract, index, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        self.assertEqual(sel_c["profiles"][pid]["selected_targets"], [u_add["target_id"]])

        # 2. Changed feature / profile configuration -> broadens full profile
        b_prof = copy.deepcopy(bundle)
        b_prof["profiles"][0]["configuration"]["features"] = ["extra"]
        sel_p = select_affected_contracts(
            b_prof, index, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        self.assertTrue(sel_p["profiles"][pid]["broadened_to_full"])

        # 3. Changed compiler identity -> broadens full profile
        b_comp = copy.deepcopy(bundle)
        b_comp["frontend"]["compiler_identity"]["version"] = "newer-rustc"
        sel_comp = select_affected_contracts(
            b_comp, index, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        self.assertTrue(sel_comp["profiles"][pid]["broadened_to_full"])

        # 4. Changed checker / tool identity -> broadens full profile
        sel_tool = select_affected_contracts(
            bundle,
            index,
            tool_identity={**self.tool_id, "binaries": {"antt": "h_new", "rattle": "h2"}},
            verifier_identity=self.verifier_id,
        )
        self.assertTrue(sel_tool["profiles"][pid]["broadened_to_full"])

        # 5. Changed semantic model / verifier identity -> broadens full profile
        sel_model = select_affected_contracts(
            bundle,
            index,
            tool_identity=self.tool_id,
            verifier_identity={"fingerprint": hex64("verifier-v2")},
        )
        self.assertTrue(sel_model["profiles"][pid]["broadened_to_full"])

        # 6. Incomplete dependency graph (unresolved dep) -> broadens conservatively
        b_inc = copy.deepcopy(bundle)
        b_inc["profiles"][0]["units"][1]["dependencies"].append({
            "target_id": "rustc:" + hex64("unknown"),
            "qualified_name": "unknown::fn",
            "kind": "unresolved",
            "status": "incomplete",
            "used_as_axiom": False,
        })
        b_inc["profiles"][0]["units"][1]["unit_fingerprint"] = unit_fingerprint(b_inc["profiles"][0]["units"][1])
        sel_inc = select_affected_contracts(
            b_inc, index, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        self.assertTrue(sel_inc["profiles"][pid]["broadened_to_full"])
        self.assertFalse(sel_inc["profiles"][pid]["graph_complete"])

    def test_immutable_evidence_store_rejects_missing_stale_tampered_symlinked_wrong_scope_and_nonpassing(self):
        bundle, u_min, _, _, _ = _make_multi_unit_bundle("rust")
        profile = bundle["profiles"][0]
        key_full = compute_proof_input_key(
            bundle, profile, u_min, tool_identity=self.tool_id, verifier_identity=self.verifier_id, proof_scope="full"
        )
        key_sc = compute_proof_input_key(
            bundle, profile, u_min, tool_identity=self.tool_id, verifier_identity=self.verifier_id, proof_scope="source-contracts"
        )

        with tempfile.TemporaryDirectory() as tmp:
            store = Path(tmp) / "evidence-store"
            # Missing entry -> cache miss
            hit, reason = lookup_checked_evidence(store, key_full, required_proof_scope="full")
            self.assertIsNone(hit)
            self.assertIn("no evidence", reason)

            # Non-passing outcome cannot be stored
            bad_res = {
                "target_id": u_min["target_id"],
                "qualified_name": u_min["qualified_name"],
                "language": "rust",
                "annotation_status": "ready",
                "outcome": "unproved",
                "binding": {"fingerprint": hex64("b")},
                "evidence_stages": {"source_contract": {"status": "unproved"}, "ir_to_rattle_mir": {"status": "unproved"}},
            }
            with self.assertRaises(EvidenceStoreError):
                store_checked_evidence(store, key_full, bad_res, proof_scope="full")
            with self.assertRaises(EvidenceStoreError):
                store_checked_evidence(store, key_sc, bad_res, proof_scope="source-contracts")

            # Valid full proof stores and hits cleanly
            good_res = {
                "target_id": u_min["target_id"],
                "qualified_name": u_min["qualified_name"],
                "language": "rust",
                "annotation_status": "ready",
                "outcome": "proved",
                "checks": {"source_contract": {"status": "checked"}, "ir_to_rattle_mir": {"status": "checked"}},
                "evidence_stages": {
                    "source_to_model": {"status": "checked"},
                    "source_contract": {"status": "checked"},
                    "ir_to_rattle_mir": {"status": "checked"},
                },
                "obligations": {"source_contract": "a", "ir_to_rattle_mir": "b"},
                "binding": {"fingerprint": hex64("b")},
            }
            saved = store_checked_evidence(store, key_full, good_res, proof_scope="full")
            hit, reason = lookup_checked_evidence(store, key_full, required_proof_scope="full")
            self.assertIsNotNone(hit)
            self.assertIsNone(reason)
            self.assertEqual(hit["outcome"], "proved")

            # Valid source-contracts evidence stores ONLY for source-contracts and can NEVER satisfy full scope
            sc_res = {
                "target_id": u_min["target_id"],
                "qualified_name": u_min["qualified_name"],
                "language": "rust",
                "annotation_status": "ready",
                "outcome": "unproved",
                "checks": {"source_contract": {"status": "checked"}, "ir_to_rattle_mir": {"status": "unproved"}},
                "evidence_stages": {
                    "source_to_model": {"status": "checked"},
                    "source_contract": {"status": "checked"},
                    "ir_to_rattle_mir": {"status": "unproved"},
                },
                "obligations": {"source_contract": "a", "ir_to_rattle_mir": None},
                "binding": {"fingerprint": hex64("sc")},
            }
            store_checked_evidence(store, key_sc, sc_res, proof_scope="source-contracts")
            hit_sc, reason_sc = lookup_checked_evidence(store, key_sc, required_proof_scope="source-contracts")
            self.assertIsNotNone(hit_sc)
            self.assertIsNone(reason_sc)
            self.assertEqual(hit_sc["outcome"], "unproved")
            hit_sc_as_full, reason_wrong = lookup_checked_evidence(store, key_sc, required_proof_scope="full")
            self.assertIsNone(hit_sc_as_full)
            self.assertIn("proof_scope mismatch", reason_wrong)

            # Wrong proof_scope rejected on full entry
            hit_wrong_scope, reason = lookup_checked_evidence(store, key_full, required_proof_scope="source-contracts")
            self.assertIsNone(hit_wrong_scope)
            self.assertIn("proof_scope mismatch", reason)

            # Wrong theorem digest rejected
            wrong_thm = {**key_full, "theorem_digest": hex64("other-theorem")}
            hit_thm, reason = lookup_checked_evidence(store, wrong_thm, required_proof_scope="full")
            self.assertIsNone(hit_thm)
            self.assertIn("theorem digest mismatch", reason)

            # Tampering with stored evidence invalidates integrity digest -> fails closed!
            data = json.loads(saved.read_text())
            data["outcome"] = "conditional"
            saved.write_text(json.dumps(data))
            hit_tampered, reason = lookup_checked_evidence(store, key_full, required_proof_scope="full")
            self.assertIsNone(hit_tampered)
            self.assertIn("tampered", reason)

            # Corrupt JSON -> fails closed!
            saved.write_text("{not valid json")
            hit_corrupt, reason = lookup_checked_evidence(store, key_full, required_proof_scope="full")
            self.assertIsNone(hit_corrupt)
            self.assertIn("corrupt JSON", reason)

            # Symlinked evidence entry (pointing to real file AND dangling) -> rejected!
            real_copy = Path(tmp) / "real.json"
            real_copy.write_text(json.dumps(data))
            saved.unlink()
            os.symlink(real_copy, saved)
            hit_sym, reason = lookup_checked_evidence(store, key_full, required_proof_scope="full")
            self.assertIsNone(hit_sym)
            self.assertIn("symlink", reason)
            with self.assertRaises(EvidenceStoreError):
                store_checked_evidence(store, key_full, good_res, proof_scope="full")

            real_copy.unlink()
            hit_dangling, reason = lookup_checked_evidence(store, key_full, required_proof_scope="full")
            self.assertIsNone(hit_dangling)
            self.assertIn("symlink", reason)

            # Symlinked evidence store root -> rejected!
            sym_store = Path(tmp) / "sym-store"
            os.symlink(store, sym_store)
            hit_root_sym, reason = lookup_checked_evidence(sym_store, key_sc, required_proof_scope="source-contracts")
            self.assertIsNone(hit_root_sym)
            self.assertIn("symlink", reason)

    def test_verify_incremental_concurrency_bounds_metrics_freshness_and_callee_invalidation(self):
        bundle, u_min, u_add, u_caller, u_top = _make_multi_unit_bundle("rust")
        pid = bundle["profiles"][0]["id"]
        # Use 4 supported units without calls for concurrency test
        indep_bundle = copy.deepcopy(bundle)
        for u in indep_bundle["profiles"][0]["units"]:
            u["dependencies"] = []
            u["unit_fingerprint"] = unit_fingerprint(u)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            lock = ENVIRONMENT / "toolchain.lock.json"
            store = tmp_path / "evidence-store"

            # Invalid max_workers rejected
            for bad_workers in (0, -1, 17, 99, True, "2"):
                with self.subTest(max_workers=bad_workers), self.assertRaisesRegex(SharedVerificationError, "max_workers"):
                    verify_incremental(
                        lambda: indep_bundle, lock, tmp_path / f"bad-w-{bad_workers}", tools,
                        evidence_store=store, max_workers=bad_workers,
                    )

            # Evidence store inside output_directory rejected
            with self.assertRaisesRegex(SharedVerificationError, "separate from output_directory"):
                verify_incremental(
                    lambda: indep_bundle, lock, tmp_path / "nested-out", tools,
                    evidence_store=tmp_path / "nested-out/store", max_workers=2,
                )

            # Bounded concurrency verification (max_workers=2 across 4 units)
            lock_obj = threading.Lock()
            active = [0]
            peak = [0]
            calls = [0]

            def timed_check(project, *, proof_scope="full"):
                with lock_obj:
                    active[0] += 1
                    peak[0] = max(peak[0], active[0])
                    calls[0] += 1
                time.sleep(0.03)
                with lock_obj:
                    active[0] -= 1
                return _stub_check_result(proof_scope=proof_scope, passing=True)

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=timed_check):
                report, index = verify_incremental(
                    lambda: indep_bundle, lock, tmp_path / "run-cold", tools,
                    evidence_store=store, max_workers=2, proof_scope="full",
                )

            self.assertEqual(report["status"], "proved")
            self.assertEqual(calls[0], 4)
            self.assertGreaterEqual(peak[0], 2)
            self.assertLessEqual(peak[0], 2)

            inc = report["incremental"]
            self.assertEqual(inc["max_workers"], 2)
            self.assertEqual(inc["cache"]["hits"], 0)
            self.assertEqual(inc["cache"]["misses"], 4)
            self.assertEqual(inc["cache"]["stored"], 4)
            self.assertEqual(inc["selection_coverage"]["total_units"], 4)
            self.assertEqual(inc["selection_coverage"]["selected_count"], 4)
            self.assertEqual(inc["selection_coverage"]["reused_count"], 0)
            self.assertEqual(inc["selection_coverage"]["reproved_count"], 4)
            self.assertGreaterEqual(inc["metrics"]["extraction_wall_seconds"], 0.0)
            self.assertGreaterEqual(inc["metrics"]["proof_wall_seconds"], 0.0)
            self.assertGreaterEqual(inc["metrics"]["total_wall_seconds"], 0.0)
            self.assertGreater(inc["metrics"]["peak_rss_kib"], 0)

            # Corrupt previous_index falls back conservatively (broadens to full)
            corrupt_idx = tmp_path / "corrupt-index.json"
            corrupt_idx.write_text("{corrupt")
            calls[0] = 0
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=timed_check):
                rep_corrupt, _ = verify_incremental(
                    lambda: indep_bundle, lock, tmp_path / "run-corrupt-idx", tools,
                    evidence_store=store, previous_index=corrupt_idx, max_workers=2, proof_scope="full",
                )
            self.assertTrue(rep_corrupt["incremental"]["selection"][pid]["broadened_to_full"])
            self.assertEqual(rep_corrupt["incremental"]["cache"]["hits"], 0)
            self.assertEqual(calls[0], 4)

            # Freshness check: source changing mid-run raises and persists NOTHING to a fresh store
            fresh_store = tmp_path / "fresh-store"
            extract_calls = [0]

            def mutating_extract():
                extract_calls[0] += 1
                b = copy.deepcopy(indep_bundle)
                if extract_calls[0] >= 2:
                    b["profiles"][0]["units"][0]["freshness"]["source_fingerprint"] = hex64("mutated-mid-run")
                    b["profiles"][0]["units"][0]["unit_fingerprint"] = unit_fingerprint(b["profiles"][0]["units"][0])
                return b

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=timed_check), \
                    self.assertRaisesRegex(SharedVerificationError, "changed during incremental verification"):
                verify_incremental(
                    mutating_extract, lock, tmp_path / "run-mid-mutation", tools,
                    evidence_store=fresh_store, max_workers=2, proof_scope="full",
                )
            self.assertFalse(fresh_store.exists())

            def fake_generate(unit, project, rattle_root, antt_root):
                proj = Path(project)
                (proj / "antt/src").mkdir(parents=True, exist_ok=True)
                (proj / "src").mkdir(parents=True, exist_ok=True)
                (proj / "antt/src/Lib.antt").write_text("-- stub\n")
                (proj / "src/main.rt").write_text("// stub\n")

            # Callee body change end-to-end: reproves affected callers conservatively (no stale reuse)
            call_store = tmp_path / "call-store"
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                    patch("cpp_contracts.incremental.runner.generate_from_unit", side_effect=fake_generate):
                cold_rep, cold_idx = verify_incremental(
                    lambda: bundle, lock, tmp_path / "call-cold", tools,
                    evidence_store=call_store, max_workers=2, proof_scope="full",
                )
            self.assertEqual(cold_rep["incremental"]["cache"]["stored"], 4)

            mut_bundle = copy.deepcopy(bundle)
            mut_bundle["profiles"][0]["units"][0]["freshness"]["ir_fingerprint"] = hex64("callee-body-v2")
            mut_bundle["profiles"][0]["units"][0]["unit_fingerprint"] = unit_fingerprint(
                mut_bundle["profiles"][0]["units"][0]
            )
            reproved_ids = []

            def track_check(project, *, proof_scope="full"):
                binding = json.loads((Path(project) / "binding.json").read_text())
                reproved_ids.append(binding["target_id"])
                return _stub_check_result(proof_scope)

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=track_check), \
                    patch("cpp_contracts.incremental.runner.generate_from_unit", side_effect=fake_generate):
                warm_rep, _ = verify_incremental(
                    lambda: mut_bundle, lock, tmp_path / "call-warm", tools,
                    evidence_store=call_store, previous_index=cold_idx, max_workers=2, proof_scope="full",
                )
            self.assertEqual(warm_rep["status"], "proved")
            self.assertEqual(warm_rep["incremental"]["cache"]["hits"], 1)
            self.assertEqual(warm_rep["incremental"]["cache"]["misses"], 3)
            self.assertEqual(set(reproved_ids), {u_min["target_id"], u_caller["target_id"], u_top["target_id"]})

            # Now test modular summary reuse end-to-end with checked call composition receipt
            mod_store = tmp_path / "mod-store"
            compositions = {
                (u_caller["target_id"], u_min["target_id"]): {
                    "checked_call_composition": True,
                    "caller_target_id": u_caller["target_id"],
                    "callee_target_id": u_min["target_id"],
                    "composition_theorem_sha256": hex64("comp-thm-1"),
                    "new_callee_outcome": "proved",
                }
            }
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                    patch("cpp_contracts.incremental.runner.generate_from_unit", side_effect=fake_generate):
                _, mod_idx = verify_incremental(
                    lambda: bundle, lock, tmp_path / "mod-cold", tools,
                    evidence_store=mod_store, max_workers=2, proof_scope="full",
                    allow_modular_summary_reuse=True, checked_compositions=compositions,
                )
            reproved_ids.clear()
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=track_check), \
                    patch("cpp_contracts.incremental.runner.generate_from_unit", side_effect=fake_generate):
                mod_warm, _ = verify_incremental(
                    lambda: mut_bundle, lock, tmp_path / "mod-warm", tools,
                    evidence_store=mod_store, previous_index=mod_idx, max_workers=2, proof_scope="full",
                    allow_modular_summary_reuse=True, checked_compositions=compositions,
                )
            self.assertEqual(mod_warm["status"], "proved")
            self.assertEqual(mod_warm["incremental"]["cache"]["hits"], 3)
            self.assertEqual(mod_warm["incremental"]["cache"]["misses"], 1)
            self.assertEqual(reproved_ids, [u_min["target_id"]])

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

    def test_cli_verify_cpp_and_rust_incremental_options_dispatch_and_report(self):
        bundle_cpp, u_min_cpp, u_add_cpp, _, _ = _make_multi_unit_bundle("cpp")
        bundle_cpp["profiles"][0]["units"] = [u_min_cpp, u_add_cpp]
        bundle_rust, u_min_rs, u_add_rs, _, _ = _make_multi_unit_bundle("rust")
        bundle_rust["profiles"][0]["units"] = [u_min_rs, u_add_rs]

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            (root / "build").mkdir(parents=True)
            (root / "Cargo.toml").write_text('[package]\nname = "demo"\nversion = "0.1.0"\n')
            store = Path(tmp) / "evidence-store"
            lock = ENVIRONMENT / "toolchain.lock.json"
            target = "clang:" + "a" * 64

            cpp_base = [
                "verify",
                "--source-root", str(root),
                "--compilation-database", str(root / "db.json"),
                "--profiles", str(ENVIRONMENT / "profiles.json"),
                "--toolchain-lock", str(lock),
                "--profile", "c++23-dev",
                "--rattle-root", str(root / "rattle"),
                "--antt", str(root / "antt"),
                "--antt-core", str(root / "core"),
                "--bazel", str(root / "bazel"),
            ]
            rust_base = [
                "verify-rust",
                "--manifest-path", str(root / "Cargo.toml"),
                "--package", "demo",
                "--toolchain-lock", str(lock),
                "--rattle-root", str(root / "rattle"),
                "--antt", str(root / "antt"),
                "--antt-core", str(root / "core"),
                "--bazel", str(root / "bazel"),
            ]

            # Invalid incremental CLI flag combinations fail before extraction
            invalid_cases = [
                (*cpp_base, "--output-directory", str(root / "build/bad1"), "--previous-index", str(root / "idx.json")),
                (*cpp_base, "--output-directory", str(root / "build/bad2"), "--evidence-store", str(store), "--max-workers", "0"),
                (*cpp_base, "--output-directory", str(root / "build/bad3"), "--evidence-store", str(store), "--max-workers", "99"),
                (*cpp_base, "--output-directory", str(root / "build/bad4"), "--evidence-store", str(store), "--strategy", "lifetime"),
                (*cpp_base, "--output-directory", str(root / "build/bad5"), "--evidence-store", str(store), "--checked-target", f"c++23-dev={target}"),
                (*cpp_base, "--output-directory", str(root / "build/bad6"), "--evidence-store", str(root / "build/bad6/store")),
                (*rust_base, "--output-directory", str(root / "build/rbad1"), "--previous-index", str(root / "idx.json")),
                (*rust_base, "--output-directory", str(root / "build/rbad2"), "--evidence-store", str(store), "--max-workers", "0"),
                (*rust_base, "--output-directory", str(root / "build/rbad3"), "--evidence-store", str(store), "--max-workers", "99"),
                (*rust_base, "--output-directory", str(root / "build/rbad4"), "--evidence-store", str(store), "--target-dir", str(store)),
            ]
            for idx_n, argv in enumerate(invalid_cases):
                with self.subTest(case=idx_n), contextlib.redirect_stderr(io.StringIO()):
                    self.assertEqual(cli.main(list(argv)), 2)

            # C++ CLI verify dispatch with --evidence-store, --previous-index, --max-workers
            fake_inv = {
                "kind": "source-inventory",
                "schema_version": 1,
                "profiles": [{"id": "c++23-dev", "status": "inventoried", "functions": []}],
            }
            cpp_run1 = root / "build/cpp-inc-1"
            cpp_run2 = root / "build/cpp-inc-2"
            with patch("cpp_contracts.inventory.inventory", return_value=fake_inv), \
                    patch("cpp_contracts.contracts.lint", return_value={"kind": "contract-lint", "schema_version": 1, "status": "passed", "profiles": [{"id": "c++23-dev", "status": "inventoried"}], "contracts": []}), \
                    patch("cpp_contracts.shared.cpp_adapter.extract_cpp_shared_input", return_value=bundle_cpp), \
                    patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                    contextlib.redirect_stdout(io.StringIO()):
                code1 = cli.main([*cpp_base, "--output-directory", str(cpp_run1), "--evidence-store", str(store), "--max-workers", "2"])
                self.assertEqual(code1, 0)
                code2 = cli.main([
                    *cpp_base, "--output-directory", str(cpp_run2),
                    "--evidence-store", str(store),
                    "--previous-index", str(cpp_run1 / "index.json"),
                    "--max-workers", "2",
                ])
                self.assertEqual(code2, 0)

            manifest2, artifacts2 = load_run(cpp_run2)
            self.assertIn("immutable checked-evidence reuse", manifest2["verification_request"]["cache_policy"])
            self.assertEqual(artifacts2["verification.json"]["incremental"]["cache"]["hits"], 2)
            self.assertEqual(artifacts2["verification.json"]["incremental"]["cache"]["misses"], 0)
            self.assertEqual(artifacts2["index.json"]["kind"], "incremental-verification-index")
            # Report renderer handles incremental runs cleanly
            summary = summarize(cpp_run2)
            text = render_text(summary)
            self.assertIn("cache hits=2, misses=0", text)

            # Rust CLI verify-rust dispatch with --evidence-store, --previous-index, --max-workers
            rust_run1 = root / "build/rust-inc-1"
            rust_run2 = root / "build/rust-inc-2"
            with patch("cpp_contracts.rust_frontend.extract_rust_shared_input", return_value=bundle_rust), \
                    patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                    contextlib.redirect_stdout(io.StringIO()):
                rcode1 = cli.main([*rust_base, "--output-directory", str(rust_run1), "--evidence-store", str(store), "--max-workers", "2"])
                self.assertEqual(rcode1, 0)
                rcode2 = cli.main([
                    *rust_base, "--output-directory", str(rust_run2),
                    "--evidence-store", str(store),
                    "--previous-index", str(rust_run1 / "index.json"),
                    "--max-workers", "2",
                ])
                self.assertEqual(rcode2, 0)

            rman2, rart2 = load_run(rust_run2)
            self.assertIn("immutable checked-evidence reuse", rman2["verification_request"]["cache_policy"])
            self.assertEqual(rart2["verification.json"]["incremental"]["cache"]["hits"], 2)
            self.assertEqual(rart2["verification.json"]["incremental"]["cache"]["misses"], 0)
            self.assertIn("cache hits=2, misses=0", render_text(summarize(rust_run2)))

    @unittest.skipUnless(HAVE_LIBCLANG, "requires pinned libclang for real C++ extraction")
    def test_real_cpp_multi_tu_cli_incremental_reuse_on_unrelated_edit(self):
        from cpp_contracts.contracts import scaffold
        from cpp_contracts.inventory import inventory

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            source, db = _prepare_cpp_multi_tu_fixture(tmp_path)
            store = tmp_path / "cpp-evidence-store"
            run1 = source / "build/cpp-real-1"
            run2 = source / "build/cpp-real-2"
            lock = ENVIRONMENT / "toolchain.lock.json"

            common_args = [
                "verify",
                "--source-root", str(source),
                "--compilation-database", str(db),
                "--profiles", str(ENVIRONMENT / "profiles.json"),
                "--toolchain-lock", str(lock),
                "--profile", "c++23-dev",
                "--include-prefix", "src",
                "--rattle-root", str(RATTLE if HAVE_ANTT else tmp_path / "rattle"),
                "--antt", str(ANTT if HAVE_ANTT else tmp_path / "antt"),
                "--antt-core", str(ANTT_CORE if HAVE_ANTT else tmp_path / "core"),
                "--bazel", str(BAZEL if HAVE_ANTT else tmp_path / "bazel"),
                "--evidence-store", str(store),
                "--max-workers", "2",
            ]

            if HAVE_ANTT:
                with contextlib.redirect_stdout(io.StringIO()):
                    code1 = cli.main([*common_args, "--source-components", "--output-directory", str(run1)])
                self.assertEqual(code1, 1)  # source-components always returns 1 (never proved)
            else:
                with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                        patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                        contextlib.redirect_stdout(io.StringIO()):
                    code1 = cli.main([*common_args, "--output-directory", str(run1)])
                self.assertEqual(code1, 0)

            _, art1 = load_run(run1)
            self.assertEqual(art1["verification.json"]["incremental"]["cache"]["hits"], 0)
            self.assertEqual(art1["verification.json"]["incremental"]["cache"]["misses"], 3)
            self.assertEqual(art1["verification.json"]["incremental"]["cache"]["stored"], 3)

            # Edit ONLY src/extra_ops.cc (unrelated to src/math_ops.cc) and refresh bindings
            extra_cc = source / "src/extra_ops.cc"
            extra_cc.write_text(
                "namespace demo {\n"
                "unsigned inc_u32(unsigned x) noexcept {\n"
                "    return x + 2u;\n"
                "}\n"
                "}\n"
            )
            (source / "src/extra_ops.cc.contracts.hpp").unlink()
            inv2 = inventory(
                source, db, ENVIRONMENT / "profiles.json", lock,
                selected_profiles=["c++23-dev"], include_prefixes=["src"],
            )
            scaffold(inv2)
            extra_sidecar = source / "src/extra_ops.cc.contracts.hpp"
            extra_sidecar.write_text(
                extra_sidecar.read_text().replace(
                    "//@ status pending",
                    "//@ status ready\n//@ requires x < 4294967294\n//@ ensures result == x + 2\n//@ throws false\n//@ modifies nothing",
                )
            )
            from contract_fixture import refresh_bindings
            refresh_bindings(source / "src", inv2)
            subprocess.run(["git", "add", "src"], cwd=source, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "edit extra_ops only"], cwd=source, check=True)

            if HAVE_ANTT:
                with contextlib.redirect_stdout(io.StringIO()):
                    code2 = cli.main([
                        *common_args, "--source-components",
                        "--previous-index", str(run1 / "index.json"),
                        "--output-directory", str(run2),
                    ])
                self.assertEqual(code2, 1)
            else:
                with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                        patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                        contextlib.redirect_stdout(io.StringIO()):
                    code2 = cli.main([
                        *common_args,
                        "--previous-index", str(run1 / "index.json"),
                        "--output-directory", str(run2),
                    ])
                self.assertEqual(code2, 0)

            _, art2 = load_run(run2)
            self.assertEqual(art2["verification.json"]["incremental"]["cache"]["hits"], 2)
            self.assertEqual(art2["verification.json"]["incremental"]["cache"]["misses"], 1)
            by_name = {
                f["qualified_name"].split("::")[-1]: f
                for f in next(p for p in art2["verification.json"]["profiles"] if p["id"] == "c++23-dev")["functions"]
            }
            self.assertTrue(by_name["min_u32"]["reused"])
            self.assertTrue(by_name["wrap_add_u32"]["reused"])
            self.assertFalse(by_name["inc_u32"]["reused"])
            self.assertEqual(by_name["inc_u32"]["evidence_stages"]["source_contract"]["status"], "checked")
            self.assertIn("cache hits=2, misses=1", render_text(summarize(run2)))


if __name__ == "__main__":
    unittest.main()
