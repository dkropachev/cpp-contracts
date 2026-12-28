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
    REPLAY_BUNDLE_KIND,
    ReplayError,
    build_dependency_graph,
    build_replay_bundle,
    can_reuse_caller_across_callee_body_change,
    compare_clean_and_incremental,
    compute_proof_input_key,
    load_replay_bundle,
    lookup_checked_evidence,
    normalize_strategy_inputs,
    select_affected_contracts,
    store_checked_evidence,
    verify_incremental,
    verify_replay_bundle,
    verify_strategy_incremental,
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


def _have_libclang():
    try:
        from cpp_contracts.inventory.clang import Clang
        Clang()
        return True
    except Exception:
        return False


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
            "source_contract_kernel": {"status": sc_status, "log_sha256": "a" * 64},
            "ir_to_rattle_mir": {"status": mir_status, "retained_artifacts": {
                "checked-artifacts/checked" + ext: "b" * 64 for ext in ("", ".verdict", ".theorem")
            }},
            "backend_action_graph": {"status": mir_status, "selected_verdict": {"target": "//:checked"}},
        },
        "generated_inputs": {},
    }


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

    def test_selection_hashes_each_leaf_once_and_preserves_key_order(self):
        bundle, leaf, unrelated, caller, top = _make_multi_unit_bundle("cpp")
        profile = bundle["profiles"][0]
        profile["units"] = [top, unrelated, caller, leaf]
        options = {
            "tool_identity": self.tool_id,
            "verifier_identity": self.verifier_id,
            "proof_scope": "source-contracts",
            "progress_premises": {leaf["target_id"]: ["eventually ready"]},
        }
        with patch("cpp_contracts.incremental.keys.canonical_digest", wraps=canonical_digest) as digest:
            selection = select_affected_contracts(bundle, None, **options)
        keys = selection["profiles"][profile["id"]]["proof_input_keys"]
        self.assertEqual(list(keys), [u["target_id"] for u in (leaf, caller, top, unrelated)])
        hashed_targets = [
            call.args[0]["target_id"] for call in digest.call_args_list
            if "dependency_evidence" in call.args[0]
        ]
        for unit in (leaf, unrelated):
            tid = unit["target_id"]
            self.assertEqual(hashed_targets.count(tid), 1)
            expected = compute_proof_input_key(bundle, profile, unit, dependency_evidence=[], **options)
            self.assertEqual(keys[tid], {**expected, "base_key": expected["key"]})

    def test_selection_binds_duplicate_cycle_edges_to_the_callers_base_key(self):
        bundle, leaf, _, caller, _ = _make_multi_unit_bundle("rust")
        profile = bundle["profiles"][0]
        profile["units"] = [caller, leaf]
        edge = {
            "target_id": caller["target_id"], "qualified_name": caller["qualified_name"],
            "kind": "internal", "status": "extracted",
        }
        caller["dependencies"] = [edge, edge.copy()]
        options = {"tool_identity": self.tool_id, "verifier_identity": self.verifier_id}
        selection = select_affected_contracts(bundle, None, **options)
        keys = selection["profiles"][profile["id"]]["proof_input_keys"]
        base = compute_proof_input_key(bundle, profile, caller, **options)
        evidence = {**edge, "mode": "full-dependency", "dependency_key": base["key"], "cycle_back_edge": True}
        full = compute_proof_input_key(bundle, profile, caller, dependency_evidence=[evidence, evidence], **options)
        self.assertEqual(keys[caller["target_id"]], {**full, "base_key": base["key"]})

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
                "obligations": {"source_contract": "a", "ir_to_rattle_mir": "b"},
                "binding": {"fingerprint": hex64("b")},
            }
            from cpp_contracts.shared.verify import _stage_summary
            good_res["checks"] = _stub_check_result()["checks"]
            good_res["evidence_stages"] = _stage_summary(u_min, good_res["checks"], "full")
            saved = store_checked_evidence(store, key_full, good_res, proof_scope="full")
            original = saved.read_text()
            for stage, key in (("ir_to_rattle_mir", "selected_verdict"), ("ir_to_rattle_mir", "retained_artifacts"),
                               ("source_contract", "kernel_log_sha256"), ("source_to_model", "receipt")):
                incomplete = json.loads(original)
                del incomplete["evidence_stages"][stage][key]
                del incomplete["record_sha256"]
                incomplete["record_sha256"] = canonical_digest(incomplete)
                saved.write_text(json.dumps(incomplete))
                self.assertIsNone(lookup_checked_evidence(store, key_full, required_proof_scope="full")[0])
            saved.write_text(original)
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
                "obligations": {"source_contract": "a", "ir_to_rattle_mir": None},
                "binding": {"fingerprint": hex64("sc")},
            }
            sc_res["checks"] = _stub_check_result("source-contracts")["checks"]
            sc_res["evidence_stages"] = _stage_summary(u_min, sc_res["checks"], "source-contracts")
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

            def fake_generate(unit, project, rattle_root, antt_root, *, callee_proofs=None):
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
                (*cpp_base, "--output-directory", str(root / "build/bad4"), "--evidence-store", str(store), "--strategy", "lifetime", "--selected-definition", target),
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


def _make_stub_strategy(strategy_name, *, obligations=("obligations.source_contract",), extra_config=None):
    """Build a protocol-valid strategy stub for testing multi-strategy incremental & replay paths."""
    from cpp_contracts.verification.backend import DEFAULT_BACKEND, rattle_build_file, rattle_module_file
    from cpp_contracts.verification.strategy import GeneratedProject, verification_input_fingerprint

    assumptions_map = {
        "scalar": (),
        "lifetime": ("standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1"),
        "async": ("standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1"),
        "state-preservation": (
            "standard-scalar-allocation-v1",
            "cxx-scalar-exception-unwinding-v1",
            "restricted-cpp-ast-state-model-v5",
        ),
    }

    class _StrategyStub:
        protocol_version = 1
        semantics = (
            "cpp-contracts.scalar-cpp23.v1"
            if strategy_name == "scalar"
            else "cpp-contracts.record-lifetime-cpp23.v2"
        )
        schema_version = 1 if strategy_name == "scalar" else 2
        extension = None
        external_assumptions = assumptions_map[strategy_name]

        def __init__(self):
            self.config = dict(extra_config or {})

        def identity(self):
            data = {
                "strategy_name": strategy_name,
                "semantics": self.semantics,
                "obligations": list(obligations),
                "config": self.config,
            }
            return {**data, "fingerprint": canonical_digest(data)}

        def generate(self, ir, profile_id, function_id, contract, contracts, directory, rattle_root, antt_root):
            proj = Path(directory)
            for rel in (
                "antt/antt-project.json",
                "antt/src/Lib.antt",
                "src/main.rt",
                "specs/Lib.antt",
                "proofs/Lib.antt",
            ):
                p = proj / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(f"-- {strategy_name} {function_id} {rel}\n")
            (proj / "BUILD.bazel").write_text(rattle_build_file(DEFAULT_BACKEND))
            (proj / "MODULE.bazel").write_text(rattle_module_file(rattle_root))
            files = (
                "BUILD.bazel",
                "MODULE.bazel",
                "antt/antt-project.json",
                "antt/src/Lib.antt",
                "proofs/Lib.antt",
                "specs/Lib.antt",
                "src/main.rt",
            )
            return GeneratedProject(
                1,
                self.semantics,
                verification_input_fingerprint(ir, profile_id, function_id, contract, contracts),
                files,
                tuple(obligations),
            )

        def generate_source_contracts(self, ir, profile_id, function_id, contract, contracts, directory, rattle_root, antt_root):
            proj = Path(directory)
            for rel in ("antt/antt-project.json", "antt/src/Lib.antt"):
                p = proj / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(f"-- {strategy_name} {function_id} {rel}\n")
            return GeneratedProject(
                1,
                self.semantics,
                verification_input_fingerprint(ir, profile_id, function_id, contract, contracts),
                ("antt/antt-project.json", "antt/src/Lib.antt"),
                tuple(obligations),
            )

    return _StrategyStub()


def _make_cpp_strategy_ir(strategy_name, *, profile_id="c++23-dev", profile_config=None):
    semantics = (
        "cpp-contracts.scalar-cpp23.v1"
        if strategy_name == "scalar"
        else "cpp-contracts.record-lifetime-cpp23.v2"
    )
    schema_version = 1 if strategy_name == "scalar" else 2
    tid_helper = "clang:" + hex64(f"{strategy_name}:helper")
    tid_caller = "clang:" + hex64(f"{strategy_name}:caller")
    tid_indep = "clang:" + hex64(f"{strategy_name}:indep")

    def _fn(tid, name, deps=None, *, line=10):
        return {
            "id": tid,
            "qualified_name": f"demo::{name}",
            "canonical_signature": f"unsigned demo::{name}(unsigned)",
            "owner": {"file": f"src/{name}.cc", "line": line, "column": 1, "offset": line * 10},
            "extraction_status": "extracted",
            "closure_status": "extracted",
            "parameters": [{"id": "p0", "name": "x", "type": {"kind": "integer", "bits": 32, "signed": False}}],
            "result_type": {"kind": "integer", "bits": 32, "signed": False},
            "dependencies": deps if deps is not None else [],
            "assumptions": [],
            "source_fingerprint": hex64(f"{strategy_name}:{name}:src"),
            "dependency_fingerprint": hex64(f"{strategy_name}:{name}:dep"),
            "ir_fingerprint": hex64(f"{strategy_name}:{name}:ir"),
            "observing_contexts": [f"{profile_id}:default"],
            "macro_expansions": {"DEMO_FLAG": "1"},
            "template_expansions": {"T": "uint32_t"},
        }

    fn_helper = _fn(tid_helper, "helper", line=10)
    fn_caller = _fn(
        tid_caller,
        "caller",
        deps=[{
            "target_id": tid_helper,
            "qualified_name": "demo::helper",
            "kind": "internal",
            "status": "extracted",
            "used_as_axiom": False,
        }],
        line=20,
    )
    fn_indep = _fn(tid_indep, "indep", line=30)

    ir = {
        "schema_version": schema_version,
        "kind": "verification-ir",
        "semantics": semantics,
        "source_root": "/work/demo",
        "source_revision": "a" * 40,
        "source_dirty": False,
        "toolchain": {"clang": "22.1.8"},
        "profile_definitions": {profile_id: {"std": "c++23"}},
        "implementation": {"component": "cpp_contracts.ir", "fingerprint": hex64(f"ir-impl:{strategy_name}")},
        "trusted_components": ["pinned Clang AST extraction"],
        "profiles": [{
            "id": profile_id,
            "status": "extracted",
            "reason": None,
            "input_fingerprint": hex64(f"prof-in:{profile_id}"),
            "configuration": dict(profile_config or {"std": "c++23", "opt": "-O0", "macros": {"DEMO_FLAG": "1"}}),
            "functions": [fn_helper, fn_caller, fn_indep],
        }],
    }
    contracts_list = []
    joined = {}
    for fn in (fn_helper, fn_caller, fn_indep):
        ctr = {
            "profile_id": profile_id,
            "target_id": fn["id"],
            "status": "ready",
            "source_fingerprint": fn["source_fingerprint"],
            "dependency_fingerprint": fn["dependency_fingerprint"],
            "contract_fingerprint": hex64(f"{strategy_name}:{fn['qualified_name']}:contract"),
            "models": {"version": 1},
            "predicates": {"requires": [], "ensures": [], "throws": [], "modifies": []},
        }
        contracts_list.append(ctr)
        joined[(profile_id, fn["id"])] = ctr
    contracts = {
        "schema_version": 1,
        "kind": "contract-lint",
        "status": "passed",
        "types": {},
        "profiles": [{"id": profile_id, "status": "inventoried"}],
        "contracts": contracts_list,
    }
    return ir, contracts, joined, (tid_helper, tid_caller, tid_indep)


def _stub_strategy_check_result(manifest=None, proof_scope="full", *, passing=True, fail_kernel=None):
    base = _stub_check_result(proof_scope=proof_scope, passing=passing)
    obligations = manifest.source_contracts if manifest is not None else ("obligations.source_contract",)
    for idx, obl in enumerate(obligations):
        if idx == 0:
            if fail_kernel == obl or fail_kernel == "source_contract_kernel":
                base["checks"]["source_contract_kernel"] = {"status": "unproved", "log_sha256": "c" * 64}
                base["outcome"] = "unproved"
        else:
            cname = "kernel:" + obl
            ok = passing and fail_kernel not in {obl, cname}
            base["checks"][cname] = {"status": "checked" if ok else "unproved", "log_sha256": "d" * 64}
            if not ok:
                base["outcome"] = "unproved"
    if fail_kernel == "tool-error":
        base["checks"]["source_contract_kernel"] = {"status": "tool-error", "log_sha256": "e" * 64}
        base["outcome"] = "tool-error"
    return base


class MultiStrategyReplayAndEquivalenceTests(unittest.TestCase):
    """Positive and negative controls for #186 across all strategies, widening, replay, and telemetry."""

    def setUp(self):
        self.tool_id = {"repository_revision": "r1", "binaries": {"antt": "h1", "rattle": "h2"}}
        self.verifier_id = {"fingerprint": hex64("verifier-v1")}
        self.lock = ENVIRONMENT / "toolchain.lock.json"

    def test_clean_vs_incremental_equivalence_across_all_five_strategies(self):
        """Clean vs incremental runs agree across scalar, shared, lifetime, async, and state-preservation
        after no-op edit, isolated single-target edit, and shared helper edit."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)

            # 1. Shared strategy (shared-verification-input path)
            bundle, u_min, u_add, u_caller, u_top = _make_multi_unit_bundle("cpp")
            shared_store = tmp_path / "store-shared"

            def fake_gen(unit, project, rattle_root, antt_root, *, callee_proofs=None):
                proj = Path(project)
                (proj / "antt/src").mkdir(parents=True, exist_ok=True)
                (proj / "src").mkdir(parents=True, exist_ok=True)
                (proj / "antt/src/Lib.antt").write_text("-- stub\n")
                (proj / "src/main.rt").write_text("// stub\n")

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                    patch("cpp_contracts.incremental.runner.generate_from_unit", side_effect=fake_gen):
                # Cold run
                cold_rep, cold_idx = verify_incremental(
                    lambda: bundle, self.lock, tmp_path / "shared-cold", tools,
                    evidence_store=shared_store, max_workers=2, proof_scope="full", strategy="shared",
                )
                self.assertEqual(cold_rep["incremental"]["run_mode"], "cold")
                self.assertEqual(cold_rep["incremental"]["strategy"], "shared")
                self.assertEqual(cold_rep["incremental"]["metrics"]["selected_obligations"], 8)
                self.assertEqual(cold_rep["incremental"]["metrics"]["evidence_hits"], 0)
                self.assertEqual(cold_rep["incremental"]["metrics"]["evidence_misses"], 4)

                # No-op warm run
                warm_rep, warm_idx = verify_incremental(
                    lambda: bundle, self.lock, tmp_path / "shared-warm", tools,
                    evidence_store=shared_store, previous_index=cold_idx, max_workers=2, proof_scope="full", strategy="shared",
                )
                self.assertEqual(warm_rep["incremental"]["run_mode"], "warm")
                self.assertEqual(warm_rep["incremental"]["cache"]["hits"], 4)
                self.assertEqual(warm_rep["incremental"]["cache"]["misses"], 0)
                eq_noop = compare_clean_and_incremental(tmp_path / "shared-cold", tmp_path / "shared-warm")
                self.assertTrue(eq_noop["equivalent"], eq_noop)

                # Isolated single-target edit (u_add)
                b_iso = copy.deepcopy(bundle)
                b_iso["profiles"][0]["units"][1]["freshness"]["ir_fingerprint"] = hex64("iso-add-v2")
                b_iso["profiles"][0]["units"][1]["unit_fingerprint"] = unit_fingerprint(b_iso["profiles"][0]["units"][1])
                iso_clean, _ = verify_incremental(
                    lambda: b_iso, self.lock, tmp_path / "shared-iso-clean", tools,
                    evidence_store=tmp_path / "store-shared-iso-clean", max_workers=2, proof_scope="full", strategy="shared",
                )
                iso_inc, _ = verify_incremental(
                    lambda: b_iso, self.lock, tmp_path / "shared-iso-inc", tools,
                    evidence_store=shared_store, previous_index=warm_idx, max_workers=2, proof_scope="full", strategy="shared",
                )
                self.assertEqual(iso_inc["incremental"]["run_mode"], "incremental")
                self.assertEqual(iso_inc["incremental"]["cache"]["hits"], 3)
                self.assertEqual(iso_inc["incremental"]["cache"]["misses"], 1)
                self.assertTrue(compare_clean_and_incremental(tmp_path / "shared-iso-clean", tmp_path / "shared-iso-inc")["equivalent"])

                # Shared helper edit (u_min -> invalidates u_min, u_caller, u_top; u_add hits)
                b_helper = copy.deepcopy(bundle)
                b_helper["profiles"][0]["units"][0]["freshness"]["ir_fingerprint"] = hex64("helper-min-v2")
                b_helper["profiles"][0]["units"][0]["unit_fingerprint"] = unit_fingerprint(b_helper["profiles"][0]["units"][0])
                hlp_clean, _ = verify_incremental(
                    lambda: b_helper, self.lock, tmp_path / "shared-hlp-clean", tools,
                    evidence_store=tmp_path / "store-shared-hlp-clean", max_workers=2, proof_scope="full", strategy="shared",
                )
                hlp_inc, _ = verify_incremental(
                    lambda: b_helper, self.lock, tmp_path / "shared-hlp-inc", tools,
                    evidence_store=shared_store, previous_index=warm_idx, max_workers=2, proof_scope="full", strategy="shared",
                )
                self.assertEqual(hlp_inc["incremental"]["cache"]["hits"], 1)
                self.assertEqual(hlp_inc["incremental"]["cache"]["misses"], 3)
                self.assertTrue(compare_clean_and_incremental(tmp_path / "shared-hlp-clean", tmp_path / "shared-hlp-inc")["equivalent"])

            # 2. All C++ IR strategies: scalar, lifetime, async, state-preservation
            strategy_specs = [
                ("scalar", ("obligations.source_contract",), None),
                ("lifetime", ("obligations.source_contract", "obligations.cleanup_sound"), None),
                ("async", ("obligations.source_contract", "obligations.async_frame_safe"), ["fair-scheduler", "eventual-wakeup"]),
                ("state-preservation", ("obligations.source_contract", "obligations.ast_correspondence"), None),
            ]
            for sname, obls, premises in strategy_specs:
                with self.subTest(strategy=sname):
                    strat = _make_stub_strategy(sname, obligations=obls)
                    ir, contracts, joined, (tid_h, tid_c, tid_i) = _make_cpp_strategy_ir(sname)
                    store = tmp_path / f"store-{sname}"

                    def _check_fn(project, *, manifest=None, proof_scope="full"):
                        return _stub_strategy_check_result(manifest=manifest, proof_scope=proof_scope, passing=True)

                    with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                            patch.object(ProofTools, "check", side_effect=_check_fn):
                        # Cold run
                        cold_dir = tmp_path / f"{sname}-cold"
                        cold_rep, cold_idx = verify_strategy_incremental(
                            tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                            cold_dir, tools,
                            strategy_name=sname, strategy=strat, evidence_store=store,
                            max_workers=2, proof_scope="full", progress_premises=premises,
                            extract_fn=lambda: (ir, contracts, joined),
                        )
                        self.assertEqual(cold_rep["incremental"]["strategy"], sname)
                        self.assertEqual(cold_rep["incremental"]["run_mode"], "cold")
                        self.assertEqual(cold_rep["incremental"]["cache"]["hits"], 0)
                        self.assertEqual(cold_rep["incremental"]["cache"]["misses"], 3)
                        self.assertEqual(cold_rep["incremental"]["cache"]["stored"], 3)
                        self.assertIs(cold_rep["progress"]["discharged_by_safety"], False)
                        expected_status = "proved" if sname == "scalar" else "conditional"
                        self.assertEqual(cold_rep["status"], expected_status)

                        # No-op warm run
                        warm_dir = tmp_path / f"{sname}-warm"
                        warm_rep, warm_idx = verify_strategy_incremental(
                            tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                            warm_dir, tools,
                            strategy_name=sname, strategy=strat, evidence_store=store,
                            previous_index=cold_idx, max_workers=2, proof_scope="full",
                            progress_premises=premises,
                            extract_fn=lambda: (ir, contracts, joined),
                        )
                        self.assertEqual(warm_rep["incremental"]["run_mode"], "warm")
                        self.assertEqual(warm_rep["incremental"]["cache"]["hits"], 3)
                        self.assertEqual(warm_rep["incremental"]["cache"]["misses"], 0)
                        self.assertTrue(compare_clean_and_incremental(cold_dir, warm_dir)["equivalent"])

                        # Independent replay verifies source correspondence AND model/proof validity
                        replay_res = verify_replay_bundle(
                            load_replay_bundle(warm_dir),
                            fresh_inputs={"ir": ir, "contracts": contracts},
                            evidence_store=store,
                            expected_strategy=sname,
                            expected_proof_scope="full",
                            expected_progress_premises=premises,
                        )
                        self.assertEqual(replay_res["status"], "passed", replay_res)
                        self.assertEqual(replay_res["source_correspondence"]["status"], "checked")
                        self.assertEqual(replay_res["model_proof_validity"]["status"], "checked")
                        self.assertEqual(replay_res["model_proof_validity"]["store_verified"], 3)
                        self.assertIs(replay_res["progress"]["discharged_by_safety"], False)

                        # Isolated single-target edit (indep only -> helper & caller hit cache!)
                        ir_iso = copy.deepcopy(ir)
                        ir_iso["profiles"][0]["functions"][2]["ir_fingerprint"] = hex64(f"{sname}:indep:v2")
                        iso_clean_dir = tmp_path / f"{sname}-iso-clean"
                        iso_inc_dir = tmp_path / f"{sname}-iso-inc"
                        verify_strategy_incremental(
                            tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                            iso_clean_dir, tools,
                            strategy_name=sname, strategy=strat, evidence_store=tmp_path / f"store-{sname}-iso-clean",
                            max_workers=2, proof_scope="full", progress_premises=premises,
                            extract_fn=lambda: (ir_iso, contracts, joined),
                        )
                        iso_inc_rep, _ = verify_strategy_incremental(
                            tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                            iso_inc_dir, tools,
                            strategy_name=sname, strategy=strat, evidence_store=store,
                            previous_index=warm_idx, max_workers=2, proof_scope="full",
                            progress_premises=premises,
                            extract_fn=lambda: (ir_iso, contracts, joined),
                        )
                        self.assertEqual(iso_inc_rep["incremental"]["run_mode"], "incremental")
                        self.assertEqual(iso_inc_rep["incremental"]["cache"]["hits"], 2)
                        self.assertEqual(iso_inc_rep["incremental"]["cache"]["misses"], 1)
                        self.assertEqual(iso_inc_rep["incremental"]["cache"]["reproved_targets"], [["c++23-dev", tid_i]])
                        self.assertTrue(compare_clean_and_incremental(iso_clean_dir, iso_inc_dir)["equivalent"])

                        # Shared helper edit (helper -> helper & caller re-verified; indep hits cache!)
                        ir_hlp = copy.deepcopy(ir)
                        ir_hlp["profiles"][0]["functions"][0]["ir_fingerprint"] = hex64(f"{sname}:helper:v2")
                        hlp_clean_dir = tmp_path / f"{sname}-hlp-clean"
                        hlp_inc_dir = tmp_path / f"{sname}-hlp-inc"
                        verify_strategy_incremental(
                            tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                            hlp_clean_dir, tools,
                            strategy_name=sname, strategy=strat, evidence_store=tmp_path / f"store-{sname}-hlp-clean",
                            max_workers=2, proof_scope="full", progress_premises=premises,
                            extract_fn=lambda: (ir_hlp, contracts, joined),
                        )
                        hlp_inc_rep, _ = verify_strategy_incremental(
                            tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                            hlp_inc_dir, tools,
                            strategy_name=sname, strategy=strat, evidence_store=store,
                            previous_index=warm_idx, max_workers=2, proof_scope="full",
                            progress_premises=premises,
                            extract_fn=lambda: (ir_hlp, contracts, joined),
                        )
                        self.assertEqual(hlp_inc_rep["incremental"]["cache"]["hits"], 1)
                        self.assertEqual(hlp_inc_rep["incremental"]["cache"]["misses"], 2)
                        self.assertEqual(
                            set(t[1] for t in hlp_inc_rep["incremental"]["cache"]["reproved_targets"]),
                            {tid_h, tid_c},
                        )
                        self.assertTrue(compare_clean_and_incremental(hlp_clean_dir, hlp_inc_dir)["equivalent"])

    def test_negative_control_altered_fairness_progress_premise_on_async_obligation(self):
        """Altering a fairness/progress premise on an async obligation invalidates target and callers,
        misses store, fails replay premise verification, and fails clean-vs-incremental equivalence."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("async", obligations=("obligations.source_contract", "obligations.async_safe"))
            ir, contracts, joined, (tid_h, tid_c, tid_i) = _make_cpp_strategy_ir("async")
            store = tmp_path / "store-async"

            premises_v1 = {"__global__": ["fair-scheduler"], tid_h: ["wakeup-delivered"]}
            premises_v2 = {"__global__": ["fair-scheduler"], tid_h: ["wakeup-delivered-bounded"]}

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                run1 = tmp_path / "async-v1"
                rep1, idx1 = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run1, tools, strategy_name="async", strategy=strat, evidence_store=store,
                    proof_scope="full", progress_premises=premises_v1,
                    extract_fn=lambda: (ir, contracts, joined),
                )
                self.assertIs(rep1["progress"]["discharged_by_safety"], False)

                # Alter per-target fairness premise on helper -> invalidates helper AND caller; indep hits cache!
                run2 = tmp_path / "async-v2"
                rep2, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run2, tools, strategy_name="async", strategy=strat, evidence_store=store,
                    previous_index=idx1, proof_scope="full", progress_premises=premises_v2,
                    extract_fn=lambda: (ir, contracts, joined),
                )
                self.assertEqual(rep2["incremental"]["cache"]["hits"], 1)
                self.assertEqual(rep2["incremental"]["cache"]["misses"], 2)
                self.assertEqual(
                    set(t[1] for t in rep2["incremental"]["cache"]["reproved_targets"]),
                    {tid_h, tid_c},
                )

                # Alter global fairness premise -> broadens full profile with explicit widened reason!
                run3 = tmp_path / "async-v3"
                rep3, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run3, tools, strategy_name="async", strategy=strat, evidence_store=store,
                    previous_index=idx1, proof_scope="full",
                    progress_premises={"__global__": ["strict-fifo-scheduler"], tid_h: ["wakeup-delivered"]},
                    extract_fn=lambda: (ir, contracts, joined),
                )
                self.assertEqual(rep3["incremental"]["cache"]["hits"], 0)
                self.assertEqual(rep3["incremental"]["cache"]["misses"], 3)
                self.assertIn(
                    "fairness-or-progress-premise-changed",
                    rep3["incremental"]["selection_coverage"]["all_widened_reasons"],
                )

            # Replay check rejects bundle when expected progress premises differ
            rb1 = load_replay_bundle(run1)
            replay_wrong = verify_replay_bundle(rb1, expected_progress_premises=premises_v2)
            self.assertEqual(replay_wrong["status"], "failed")
            self.assertEqual(replay_wrong["source_correspondence"]["status"], "failed")

            # Clean-vs-incremental equivalence rejects mismatched premises
            eq = compare_clean_and_incremental(run1, run2)
            self.assertFalse(eq["equivalent"])
            self.assertFalse(eq["premises_match"])

            # Illegally claiming discharged_by_safety=True is rejected by replay verifier
            forged = copy.deepcopy(rb1)
            forged["progress"]["discharged_by_safety"] = True
            del forged["bundle_sha256"]
            forged["bundle_sha256"] = canonical_digest(forged)
            res_forged = verify_replay_bundle(forged)
            self.assertEqual(res_forged["status"], "failed")
            self.assertEqual(res_forged["source_correspondence"]["status"], "failed")

    def test_negative_control_cross_profile_cross_config_and_cross_strategy_receipt_swaps(self):
        """Swapping receipts across profiles, configurations, or strategies fails closed."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            store = tmp_path / "store"
            strat_life = _make_stub_strategy("lifetime")
            ir_dev, c_dev, j_dev, (tid_h, _, _) = _make_cpp_strategy_ir(
                "lifetime", profile_id="c++23-dev", profile_config={"std": "c++23", "opt": "-O0"}
            )
            ir_rel, c_rel, j_rel, _ = _make_cpp_strategy_ir(
                "lifetime", profile_id="c++23-release", profile_config={"std": "c++23", "opt": "-O3"}
            )

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                run_dev = tmp_path / "run-dev"
                rep_dev, idx_dev = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run_dev, tools, strategy_name="lifetime", strategy=strat_life, evidence_store=store,
                    proof_scope="full", extract_fn=lambda: (ir_dev, c_dev, j_dev),
                )

            dev_key = idx_dev["profiles"]["c++23-dev"]["units"][tid_h]
            key_info = {"key": dev_key["proof_input_key"], "theorem_digest": dev_key["theorem_digest"]}

            # 1. Cross-profile lookup fails closed
            hit, reason = lookup_checked_evidence(
                store, key_info, required_proof_scope="full", required_strategy="lifetime",
                required_profile_id="c++23-release",
            )
            self.assertIsNone(hit)
            self.assertIn("cross-profile", reason)

            # 2. Cross-configuration lookup fails closed
            hit, reason = lookup_checked_evidence(
                store, key_info, required_proof_scope="full", required_strategy="lifetime",
                required_profile_id="c++23-dev", required_profile_config_fp=hex64("different-config"),
            )
            self.assertIsNone(hit)
            self.assertIn("cross-configuration", reason)

            # 3. Cross-strategy lookup fails closed (lifetime receipt cannot satisfy async or scalar)
            for other_strat in ("scalar", "shared", "async", "state-preservation"):
                hit, reason = lookup_checked_evidence(
                    store, key_info, required_proof_scope="full", required_strategy=other_strat,
                )
                self.assertIsNone(hit)
                self.assertIn("cross-strategy", reason)

            # 4. Replay checker rejects cross-configuration / cross-strategy bundle
            rb_dev = load_replay_bundle(run_dev)
            bad_cfg = verify_replay_bundle(rb_dev, expected_profile_configs={"c++23-dev": {"std": "c++26", "opt": "-O3"}})
            self.assertEqual(bad_cfg["status"], "failed")
            self.assertEqual(bad_cfg["source_correspondence"]["status"], "failed")

            bad_strat = verify_replay_bundle(rb_dev, expected_strategy="async")
            self.assertEqual(bad_strat["status"], "failed")
            self.assertEqual(bad_strat["source_correspondence"]["status"], "failed")

            # 5. Running release profile against dev index widens cleanly (0 hits)
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                rep_rel, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "run-rel", tools, strategy_name="lifetime", strategy=strat_life,
                    evidence_store=store, previous_index=idx_dev, proof_scope="full",
                    extract_fn=lambda: (ir_rel, c_rel, j_rel),
                )
            self.assertEqual(rep_rel["incremental"]["cache"]["hits"], 0)
            self.assertEqual(rep_rel["incremental"]["cache"]["misses"], 3)

    def test_negative_control_incomplete_dependency_closure_triggers_conservative_widening(self):
        """Unknown callees, dangling internal callees, missing dependency edges, and corrupt previous
        dependency graphs MUST trigger conservative widening (never silent cache hits)."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime")
            ir, contracts, joined, _ = _make_cpp_strategy_ir("lifetime")
            store = tmp_path / "store-widen"

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                _, warm_idx = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "cold", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )

                # Case A: Dangling internal callee (not in known_targets)
                ir_dangling = copy.deepcopy(ir)
                ir_dangling["profiles"][0]["functions"][1]["dependencies"].append({
                    "target_id": "clang:" + hex64("missing-callee"),
                    "qualified_name": "demo::unknown_internal",
                    "kind": "internal",
                    "status": "extracted",
                    "used_as_axiom": False,
                })
                rep_a, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "widen-dangling", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=warm_idx, proof_scope="full",
                    extract_fn=lambda: (ir_dangling, contracts, joined),
                )
                self.assertEqual(rep_a["incremental"]["cache"]["hits"], 0)
                self.assertTrue(rep_a["incremental"]["selection"]["c++23-dev"]["broadened_to_full"])
                self.assertIn("unknown-callee", rep_a["incremental"]["selection_coverage"]["all_widened_reasons"])

                # Case B: Missing dependency edge (dependency_closure_complete=False on one function)
                ir_missing = copy.deepcopy(ir)
                ir_missing["profiles"][0]["functions"][1]["dependency_closure_complete"] = False
                rep_b, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "widen-missing-edge", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=warm_idx, proof_scope="full",
                    extract_fn=lambda: (ir_missing, contracts, joined),
                )
                self.assertEqual(rep_b["incremental"]["cache"]["hits"], 0)
                self.assertTrue(rep_b["incremental"]["selection"]["c++23-dev"]["broadened_to_full"])
                self.assertIn("incomplete-dependency-closure", rep_b["incremental"]["selection_coverage"]["all_widened_reasons"])

                # Case C: Omitted reverse edge in previous_index -> widens conservatively (0 hits!)
                corrupt_idx = copy.deepcopy(warm_idx)
                corrupt_idx["dependency_graph"]["profiles"]["c++23-dev"]["reverse"] = {}
                rep_c, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "widen-corrupt-prev", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=corrupt_idx, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )
                self.assertEqual(rep_c["incremental"]["cache"]["hits"], 0)
                self.assertTrue(rep_c["incremental"]["selection"]["c++23-dev"]["broadened_to_full"])
                self.assertIn("missing-dependency-edges", rep_c["incremental"]["selection_coverage"]["all_widened_reasons"])

            # Replay checker marks incomplete dependency closure as non-passing!
            rb_a = load_replay_bundle(tmp_path / "widen-dangling")
            res_a = verify_replay_bundle(rb_a)
            self.assertNotEqual(res_a["status"], "passed")
            self.assertIn("c++23-dev", res_a["source_correspondence"]["incomplete_closures"])

    def test_negative_control_macro_template_expansion_and_model_changes_invalidate(self):
        """Modified macro/template expansion or model input invalidates affected targets and callers."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat_v1 = _make_stub_strategy("state-preservation", extra_config={"loop_bound": 2})
            strat_v2 = _make_stub_strategy("state-preservation", extra_config={"loop_bound": 4})
            ir, contracts, joined, (tid_h, tid_c, tid_i) = _make_cpp_strategy_ir("state-preservation")
            store = tmp_path / "store-macro"

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                _, idx1 = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "base", tools, strategy_name="state-preservation", strategy=strat_v1,
                    evidence_store=store, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )

                # 1. Unit-level macro/template expansion change on helper -> invalidates helper AND caller!
                ir_macro = copy.deepcopy(ir)
                ir_macro["profiles"][0]["functions"][0]["macro_expansions"] = {"DEMO_FLAG": "2"}
                rep_m, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "macro-change", tools, strategy_name="state-preservation", strategy=strat_v1,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir_macro, contracts, joined),
                )
                self.assertEqual(rep_m["incremental"]["cache"]["hits"], 1)
                self.assertEqual(rep_m["incremental"]["cache"]["misses"], 2)
                self.assertEqual(
                    set(t[1] for t in rep_m["incremental"]["cache"]["reproved_targets"]),
                    {tid_h, tid_c},
                )

                # 2. Unit-level template expansion change on indep -> invalidates indep only
                ir_tmpl = copy.deepcopy(ir)
                ir_tmpl["profiles"][0]["functions"][2]["template_expansions"] = {"T": "uint64_t"}
                rep_t, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "tmpl-change", tools, strategy_name="state-preservation", strategy=strat_v1,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir_tmpl, contracts, joined),
                )
                self.assertEqual(rep_t["incremental"]["cache"]["hits"], 2)
                self.assertEqual(rep_t["incremental"]["cache"]["misses"], 1)
                self.assertEqual(rep_t["incremental"]["cache"]["reproved_targets"], [["c++23-dev", tid_i]])

                # 3. Contract model input change on helper -> invalidates helper AND caller
                c_mod = copy.deepcopy(contracts)
                j_mod = copy.deepcopy(joined)
                c_mod["contracts"][0]["models"] = {"version": 2}
                j_mod[("c++23-dev", tid_h)]["models"] = {"version": 2}
                rep_cm, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "contract-model-change", tools, strategy_name="state-preservation", strategy=strat_v1,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir, c_mod, j_mod),
                )
                self.assertEqual(rep_cm["incremental"]["cache"]["hits"], 1)
                self.assertEqual(rep_cm["incremental"]["cache"]["misses"], 2)

                # 4. Strategy model/config change (loop_bound 2 -> 4) -> broadens full profile (0 hits)
                rep_sm, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "strategy-model-change", tools, strategy_name="state-preservation", strategy=strat_v2,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )
                self.assertEqual(rep_sm["incremental"]["cache"]["hits"], 0)
                self.assertEqual(rep_sm["incremental"]["cache"]["misses"], 3)
                self.assertTrue(rep_sm["incremental"]["selection"]["c++23-dev"]["broadened_to_full"])

    def test_negative_control_simulated_kernel_failure_cannot_reuse_prior_cached_success(self):
        """A simulated kernel failure (primary or extra obligation) cannot reuse prior cached success
        and is never stored as passing evidence."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime", obligations=("obligations.source_contract", "obligations.cleanup_sound"))
            ir, contracts, joined, (tid_h, tid_c, tid_i) = _make_cpp_strategy_ir("lifetime")
            store = tmp_path / "store-kfail"

            # Cold passing run populates store
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                rep1, idx1 = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "pass-1", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )
                self.assertEqual(rep1["status"], "conditional")
                self.assertEqual(rep1["incremental"]["cache"]["stored"], 3)

            # Mutate helper -> simulate failure on the SECOND kernel obligation (cleanup_sound)!
            ir_mut = copy.deepcopy(ir)
            ir_mut["profiles"][0]["functions"][0]["ir_fingerprint"] = hex64("helper-broken")
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(
                            manifest, proof_scope, fail_kernel="obligations.cleanup_sound"
                        ),
                    ):
                rep_fail, idx_fail = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "fail-2", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir_mut, contracts, joined),
                )

            self.assertEqual(rep_fail["status"], "incomplete")
            self.assertEqual(rep_fail["incremental"]["cache"]["stored"], 0)
            by_tid = {f["target_id"]: f for f in rep_fail["profiles"][0]["functions"]}
            self.assertEqual(by_tid[tid_h]["outcome"], "unproved")
            self.assertFalse(by_tid[tid_h]["reused"])
            self.assertEqual(by_tid[tid_c]["outcome"], "unproved")
            self.assertFalse(by_tid[tid_c]["reused"])
            # Unrelated target still reuses its valid evidence
            self.assertEqual(by_tid[tid_i]["outcome"], "conditional")
            self.assertTrue(by_tid[tid_i]["reused"])

            # Next run with same broken input MUST NOT treat previously failed targets as reusable!
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(
                            manifest, proof_scope, fail_kernel="tool-error"
                        ),
                    ):
                rep_fail2, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "fail-3", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=idx_fail, proof_scope="full",
                    extract_fn=lambda: (ir_mut, contracts, joined),
                )
            self.assertEqual(rep_fail2["status"], "tool-error")
            self.assertEqual(rep_fail2["incremental"]["cache"]["hits"], 1)  # only tid_i
            self.assertEqual(rep_fail2["incremental"]["cache"]["misses"], 2)

    def test_independent_replay_separates_source_correspondence_from_model_validity_and_cli_replay(self):
        """Source correspondence and model/proof validity fail independently; tampered/missing store
        and CLI replay subcommand enforce exact exit codes."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            bundle, _, _, _, _ = _make_multi_unit_bundle("cpp")
            store = tmp_path / "store"

            def fake_gen(unit, project, rattle_root, antt_root, *, callee_proofs=None):
                proj = Path(project)
                (proj / "antt/src").mkdir(parents=True, exist_ok=True)
                (proj / "src").mkdir(parents=True, exist_ok=True)
                (proj / "antt/src/Lib.antt").write_text("-- stub\n")
                (proj / "src/main.rt").write_text("// stub\n")

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=lambda p, proof_scope="full": _stub_check_result(proof_scope)), \
                    patch("cpp_contracts.incremental.runner.generate_from_unit", side_effect=fake_gen):
                cold_dir = tmp_path / "cold"
                warm_dir = tmp_path / "warm"
                _, idx = verify_incremental(
                    lambda: bundle, self.lock, cold_dir, tools,
                    evidence_store=store, proof_scope="full", strategy="shared",
                )
                verify_incremental(
                    lambda: bundle, self.lock, warm_dir, tools,
                    evidence_store=store, previous_index=idx, proof_scope="full", strategy="shared",
                )

            rb_warm = load_replay_bundle(warm_dir)

            # 1. Source drift -> source_correspondence FAILS while model_proof_validity stays CHECKED!
            drifted = copy.deepcopy(bundle)
            drifted["profiles"][0]["units"][0]["freshness"]["source_fingerprint"] = hex64("drifted-source")
            drifted["profiles"][0]["units"][0]["unit_fingerprint"] = unit_fingerprint(drifted["profiles"][0]["units"][0])
            res_drift = verify_replay_bundle(rb_warm, fresh_inputs=drifted, evidence_store=store)
            self.assertEqual(res_drift["status"], "failed")
            self.assertEqual(res_drift["source_correspondence"]["status"], "failed")
            self.assertEqual(res_drift["model_proof_validity"]["status"], "checked")

            # 2. Tampered store record -> source_correspondence stays CHECKED while model_proof_validity FAILS!
            store_files = sorted((store / "v1").glob("*.json"))
            self.assertEqual(len(store_files), 4)
            original_bytes = store_files[0].read_text()
            tampered_rec = json.loads(original_bytes)
            tampered_rec["outcome"] = "conditional"
            store_files[0].write_text(json.dumps(tampered_rec))
            res_tamper_store = verify_replay_bundle(rb_warm, fresh_inputs=bundle, evidence_store=store)
            self.assertEqual(res_tamper_store["status"], "failed")
            self.assertEqual(res_tamper_store["source_correspondence"]["status"], "checked")
            self.assertEqual(res_tamper_store["model_proof_validity"]["status"], "failed")

            # 3. Missing store entry -> model_proof_validity FAILS closed!
            store_files[0].unlink()
            res_missing_store = verify_replay_bundle(rb_warm, fresh_inputs=bundle, evidence_store=store)
            self.assertEqual(res_missing_store["status"], "failed")
            self.assertEqual(res_missing_store["model_proof_validity"]["status"], "failed")
            store_files[0].write_text(original_bytes)

            # 4. CLI `replay` subcommand: passing full proved run with equivalence -> exit 0!
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                code = cli.main([
                    "replay",
                    "--bundle", str(warm_dir),
                    "--compare-bundle", str(cold_dir),
                    "--evidence-store", str(store),
                    "--fresh-input", str(cold_dir / "shared-input.json"),
                    "--expected-strategy", "shared",
                    "--expected-proof-scope", "full",
                    "--format", "json",
                ])
            self.assertEqual(code, 0)
            payload = json.loads(out.getvalue())
            self.assertEqual(payload["status"], "passed")
            self.assertTrue(payload["equivalence"]["equivalent"])

            # 5. CLI `replay` subcommand: tampered replay-bundle.json -> exit 2!
            bad_bundle_path = tmp_path / "tampered-bundle.json"
            bad_rb = copy.deepcopy(rb_warm)
            bad_rb["report_status"] = "incomplete"  # without updating bundle_sha256
            bad_bundle_path.write_text(json.dumps(bad_rb))
            with contextlib.redirect_stdout(io.StringIO()):
                code_tamper = cli.main(["replay", "--bundle", str(bad_bundle_path), "--format", "text"])
            self.assertEqual(code_tamper, 2)

            # 6. Incomplete coverage claiming report_status="proved" -> model_proof_validity FAILS!
            overclaimed = copy.deepcopy(rb_warm)
            overclaimed["coverage"]["unexamined_profiles"] = ["c++26-release"]
            overclaimed["report_status"] = "proved"
            del overclaimed["bundle_sha256"]
            overclaimed["bundle_sha256"] = canonical_digest(overclaimed)
            res_over = verify_replay_bundle(overclaimed)
            self.assertEqual(res_over["status"], "failed")
            self.assertEqual(res_over["model_proof_validity"]["status"], "failed")

    def test_cli_verify_dispatches_lifetime_async_and_state_preservation_with_evidence_store(self):
        """CLI `verify --evidence-store` dispatches lifetime, async, and state-preservation strategies
        and retains index.json, replay-bundle.json, verification.json, and structured telemetry."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            (root / "build").mkdir(parents=True)
            fake_inv = {
                "kind": "source-inventory",
                "schema_version": 1,
                "profiles": [{"id": "c++23-dev", "status": "inventoried", "functions": []}],
            }
            fake_lint = {
                "kind": "contract-lint",
                "schema_version": 1,
                "status": "passed",
                "profiles": [{"id": "c++23-dev", "status": "inventoried"}],
                "contracts": [],
            }
            for sname in ("lifetime", "async", "state-preservation"):
                with self.subTest(strategy=sname):
                    strat = _make_stub_strategy(sname)
                    ir, contracts, joined, _ = _make_cpp_strategy_ir(sname)
                    store = Path(tmp) / f"cli-store-{sname}"
                    run1 = root / f"build/{sname}-1"
                    run2 = root / f"build/{sname}-2"
                    base = [
                        "verify",
                        "--source-root", str(root),
                        "--compilation-database", str(root / "db.json"),
                        "--profiles", str(ENVIRONMENT / "profiles.json"),
                        "--toolchain-lock", str(self.lock),
                        "--profile", "c++23-dev",
                        "--rattle-root", str(root / "rattle"),
                        "--antt", str(root / "antt"),
                        "--antt-core", str(root / "core"),
                        "--bazel", str(root / "bazel"),
                        "--strategy", sname,
                        "--evidence-store", str(store),
                        "--max-workers", "2",
                    ]
                    if sname == "async":
                        base.extend(["--progress-premise", "fair-scheduler"])
                    with patch("cpp_contracts.inventory.inventory", return_value=fake_inv), \
                            patch("cpp_contracts.contracts.lint", return_value=fake_lint), \
                            patch("cpp_contracts.cli.verification_strategy", return_value=strat), \
                            patch("cpp_contracts.verification.check.source_inputs", return_value=(ir, contracts, joined)), \
                            patch("cpp_contracts.ir.current_implementation", return_value=ir["implementation"]), \
                            patch.object(ProofTools, "identity", return_value=self.tool_id), \
                            patch.object(
                                ProofTools, "check",
                                side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                            ), \
                            contextlib.redirect_stdout(io.StringIO()):
                        # Conditional strategy exits 1 (not unconditional proved) without tool-error
                        code1 = cli.main([*base, "--output-directory", str(run1)])
                        self.assertEqual(code1, 1)
                        code2 = cli.main([*base, "--previous-index", str(run1 / "index.json"), "--output-directory", str(run2)])
                        self.assertEqual(code2, 1)

                    _, art2 = load_run(run2)
                    self.assertEqual(art2["verification.json"]["incremental"]["strategy"], sname)
                    self.assertEqual(art2["verification.json"]["incremental"]["run_mode"], "warm")
                    self.assertEqual(art2["verification.json"]["incremental"]["cache"]["hits"], 3)
                    self.assertEqual(art2["verification.json"]["incremental"]["cache"]["misses"], 0)
                    self.assertEqual(art2["replay-bundle.json"]["kind"], REPLAY_BUNDLE_KIND)
                    self.assertEqual(art2["replay-bundle.json"]["strategy"], sname)
                    self.assertTrue(compare_clean_and_incremental(run1, run2)["equivalent"])
                    text = render_text(summarize(run2))
                    self.assertIn(f"strategy={sname}", text)
                    self.assertIn("cache hits=3, misses=0", text)

    def test_real_cpp_ir_without_configuration_dict_binds_input_fingerprint(self):
        """Real C++ IR (no profile['configuration'] dict) binds profile['input_fingerprint'] into keys
        and broadens conservatively when input_fingerprint changes."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime")
            ir, contracts, joined, (tid_h, tid_c, tid_i) = _make_cpp_strategy_ir("lifetime")
            # Match exact cpp_contracts/ir/extract.py:595 shape: NO 'configuration' key on profile!
            del ir["profiles"][0]["configuration"]
            store = tmp_path / "store-real-ir"

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                _, idx1 = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "cold", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )
                rep_warm, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "warm", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )
                self.assertEqual(rep_warm["incremental"]["cache"]["hits"], 3)

                # Mutate ONLY profile['input_fingerprint'] -> MUST invalidate all keys & broaden!
                ir_mut = copy.deepcopy(ir)
                ir_mut["profiles"][0]["input_fingerprint"] = hex64("new-compile-flags-input-fp")
                rep_mut, idx_mut = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "mut-fp", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir_mut, contracts, joined),
                )

            self.assertEqual(rep_mut["incremental"]["cache"]["hits"], 0)
            self.assertEqual(rep_mut["incremental"]["cache"]["misses"], 3)
            self.assertTrue(rep_mut["incremental"]["selection"]["c++23-dev"]["broadened_to_full"])
            self.assertIn(
                "profile-input-fingerprint-changed",
                rep_mut["incremental"]["selection_coverage"]["all_widened_reasons"],
            )
            for tid in (tid_h, tid_c, tid_i):
                self.assertNotEqual(
                    idx1["profiles"]["c++23-dev"]["units"][tid]["proof_input_key"],
                    idx_mut["profiles"]["c++23-dev"]["units"][tid]["proof_input_key"],
                )

    def test_negative_control_cross_target_receipt_and_log_substitution(self):
        """Substituting target B's receipt, theorem digest, or kernel logs into target A fails closed."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime", obligations=("obligations.source_contract", "obligations.cleanup_sound"))
            ir, contracts, joined, (tid_h, _, tid_i) = _make_cpp_strategy_ir("lifetime")
            store = tmp_path / "store-xtarget"

            # Give each target distinct kernel log hashes so cross-target log swaps are distinguishable
            def distinct_check(project, *, manifest=None, proof_scope="full"):
                binding = json.loads((Path(project) / "binding.json").read_text())
                res = _stub_strategy_check_result(manifest=manifest, proof_scope=proof_scope, passing=True)
                tag = "1" if binding["target_id"] == tid_h else "2"
                res["checks"]["source_contract_kernel"]["log_sha256"] = tag * 64
                res["checks"]["kernel:obligations.cleanup_sound"]["log_sha256"] = ("3" if tag == "1" else "4") * 64
                return res

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(ProofTools, "check", side_effect=distinct_check):
                run_dir = tmp_path / "run-1"
                _, idx = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run_dir, tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )

            key_i = idx["profiles"]["c++23-dev"]["units"][tid_i]
            # 1. Direct store lookup rejects target B's receipt when target A is required
            hit, reason = lookup_checked_evidence(
                store,
                {"key": key_i["proof_input_key"], "theorem_digest": key_i["theorem_digest"]},
                required_proof_scope="full",
                required_strategy="lifetime",
                required_target_id=tid_h,
            )
            self.assertIsNone(hit)
            self.assertIn("cross-target", reason)

            rb = load_replay_bundle(run_dir)
            pt_h = f"c++23-dev={tid_h}"
            pt_i = f"c++23-dev={tid_i}"

            # 2. Substitute target B's proof_input_key, theorem_digest, and kernel_logs into target A
            swapped = copy.deepcopy(rb)
            swapped["proof_inputs"]["targets"][pt_h]["proof_input_key"] = rb["proof_inputs"]["targets"][pt_i]["proof_input_key"]
            swapped["proof_inputs"]["targets"][pt_h]["theorem_digest"] = rb["proof_inputs"]["targets"][pt_i]["theorem_digest"]
            swapped["verdicts"][pt_h]["proof_input_key"] = rb["verdicts"][pt_i]["proof_input_key"]
            swapped["verdicts"][pt_h]["theorem_digest"] = rb["verdicts"][pt_i]["theorem_digest"]
            swapped["kernel_logs"][pt_h] = copy.deepcopy(rb["kernel_logs"][pt_i])
            del swapped["bundle_sha256"]
            swapped["bundle_sha256"] = canonical_digest(swapped)

            # Caught by store check (required_target_id)
            res_store = verify_replay_bundle(swapped, evidence_store=store)
            self.assertEqual(res_store["status"], "failed")
            self.assertEqual(res_store["model_proof_validity"]["status"], "failed")
            # Caught by fresh_inputs theorem_digest recomputation even WITHOUT store
            res_fresh = verify_replay_bundle(swapped, fresh_inputs={"ir": ir, "contracts": contracts})
            self.assertEqual(res_fresh["status"], "failed")
            self.assertEqual(res_fresh["model_proof_validity"]["status"], "failed")

            # 3. Keep target A's key/digest, substitute ONLY target B's kernel_logs -> caught by store checks match!
            log_swap = copy.deepcopy(rb)
            log_swap["kernel_logs"][pt_h] = copy.deepcopy(rb["kernel_logs"][pt_i])
            del log_swap["bundle_sha256"]
            log_swap["bundle_sha256"] = canonical_digest(log_swap)
            res_log = verify_replay_bundle(log_swap, evidence_store=store)
            self.assertEqual(res_log["status"], "failed")
            self.assertEqual(res_log["model_proof_validity"]["status"], "failed")

            # 4. Mismatched proof_inputs vs verdicts key fails closed
            mismatch = copy.deepcopy(rb)
            mismatch["verdicts"][pt_h]["proof_input_key"] = rb["verdicts"][pt_i]["proof_input_key"]
            del mismatch["bundle_sha256"]
            mismatch["bundle_sha256"] = canonical_digest(mismatch)
            res_mm = verify_replay_bundle(mismatch)
            self.assertEqual(res_mm["status"], "failed")
            self.assertEqual(res_mm["model_proof_validity"]["status"], "failed")

    def test_real_cpp_ir_dependency_schema_target_key_and_missing_status(self):
        """Exact cpp_contracts/ir/extract.py dependency schema ('target' + 'unproved'/'missing')
        propagates caller invalidation and widens conservatively on missing targets."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime")
            ir, contracts, joined, (tid_h, tid_c, tid_i) = _make_cpp_strategy_ir("lifetime")
            # Exact cpp_contracts/ir/extract.py:388 dependency schema: 'target' key, no 'qualified_name', status='unproved'
            ir["profiles"][0]["functions"][1]["dependencies"] = [{
                "target": tid_h,
                "kind": "internal",
                "status": "unproved",
                "used_as_axiom": False,
            }]
            store = tmp_path / "store-real-deps"

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                _, idx1 = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "cold", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )
                # Confirm reverse edge tid_h -> tid_c and resolved qualified_name
                p_graph = idx1["dependency_graph"]["profiles"]["c++23-dev"]
                self.assertTrue(p_graph["graph_complete"])
                self.assertEqual(p_graph["reverse"].get(tid_h), [tid_c])
                self.assertEqual(p_graph["forward"][tid_c][0]["qualified_name"], "demo::helper")

                # Edit helper -> invalidates helper AND caller; indep hits cache!
                ir_edit = copy.deepcopy(ir)
                ir_edit["profiles"][0]["functions"][0]["ir_fingerprint"] = hex64("real-dep-helper-v2")
                rep_edit, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "edit-helper", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir_edit, contracts, joined),
                )
                self.assertEqual(rep_edit["incremental"]["cache"]["hits"], 1)
                self.assertEqual(
                    set(t[1] for t in rep_edit["incremental"]["cache"]["reproved_targets"]),
                    {tid_h, tid_c},
                )

                # Dependency with status='missing' (exact ir/extract.py schema) triggers conservative widening!
                ir_miss = copy.deepcopy(ir)
                ir_miss["profiles"][0]["functions"][1]["dependencies"].append({
                    "target": "clang:" + hex64("missing-fn"),
                    "kind": "internal",
                    "status": "missing",
                    "used_as_axiom": False,
                })
                rep_miss, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "missing-dep", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, previous_index=idx1, proof_scope="full",
                    extract_fn=lambda: (ir_miss, contracts, joined),
                )
                self.assertEqual(rep_miss["incremental"]["cache"]["hits"], 0)
                self.assertTrue(rep_miss["incremental"]["selection"]["c++23-dev"]["broadened_to_full"])
                self.assertIn("unknown-callee", rep_miss["incremental"]["selection_coverage"]["all_widened_reasons"])

    def test_global_and_per_target_progress_premises_stay_strictly_separated_on_replay(self):
        """Per-target progress premises never leak into global premises or unrelated targets, and
        round-trip cleanly through verify_replay_bundle with fresh_inputs and evidence_store."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("async", obligations=("obligations.source_contract", "obligations.async_safe"))
            ir, contracts, joined, (tid_h, tid_c, tid_i) = _make_cpp_strategy_ir("async")
            store = tmp_path / "store-premises-sep"
            mixed_premises = {"__global__": ["fair-scheduler"], tid_h: ["wakeup-delivered"]}

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                run1 = tmp_path / "async-mixed"
                rep1, _ = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run1, tools, strategy_name="async", strategy=strat, evidence_store=store,
                    proof_scope="full", progress_premises=mixed_premises,
                    extract_fn=lambda: (ir, contracts, joined),
                )

            self.assertEqual(rep1["progress"]["premises"], ["fair-scheduler"])
            self.assertEqual(rep1["progress"]["per_target_premises"], {tid_h: ["wakeup-delivered"]})
            rb = load_replay_bundle(run1)
            self.assertEqual(rb["progress"]["premises"], ["fair-scheduler"])
            self.assertEqual(rb["progress"]["per_target_premises"][f"c++23-dev={tid_h}"], ["fair-scheduler", "wakeup-delivered"])
            self.assertEqual(rb["progress"]["per_target_premises"][f"c++23-dev={tid_c}"], ["fair-scheduler"])
            self.assertEqual(rb["progress"]["per_target_premises"][f"c++23-dev={tid_i}"], ["fair-scheduler"])

            res = verify_replay_bundle(
                rb,
                fresh_inputs={"ir": ir, "contracts": contracts},
                evidence_store=store,
                expected_strategy="async",
                expected_proof_scope="full",
                expected_progress_premises=mixed_premises,
            )
            self.assertEqual(res["status"], "passed", res)
            self.assertEqual(res["source_correspondence"]["status"], "checked")
            self.assertEqual(res["model_proof_validity"]["status"], "checked")
            self.assertEqual(res["model_proof_validity"]["store_verified"], 3)

    def test_negative_controls_replay_bundle_fail_closed_gaps(self):
        """All 5 replay/equivalence fail-closed checks: manifest extra_kernels, coverage reconciliation,
        incomplete conditional block, toolchain/frontend drift, and compare_clean_and_incremental integrity."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime", obligations=("obligations.source_contract", "obligations.cleanup_sound"))
            ir, contracts, joined, (tid_h, _, _) = _make_cpp_strategy_ir("lifetime")
            store = tmp_path / "store-gaps"

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                run1 = tmp_path / "run-1"
                verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run1, tools, strategy_name="lifetime", strategy=strat, evidence_store=store,
                    proof_scope="full", extract_fn=lambda: (ir, contracts, joined),
                )

            rb = load_replay_bundle(run1)
            pt_h = f"c++23-dev={tid_h}"

            # 5a: Deleting extra_kernels for a manifest obligation fails model_proof_validity
            b_5a = copy.deepcopy(rb)
            b_5a["kernel_logs"][pt_h]["extra_kernels"] = {}
            del b_5a["bundle_sha256"]
            b_5a["bundle_sha256"] = canonical_digest(b_5a)
            res_5a = verify_replay_bundle(b_5a)
            self.assertEqual(res_5a["status"], "failed")
            self.assertEqual(res_5a["model_proof_validity"]["status"], "failed")

            # 5b(i): Dropping a verdict from verdicts fails reconciliation even WITHOUT fresh_inputs
            b_5b1 = copy.deepcopy(rb)
            del b_5b1["verdicts"][pt_h]
            b_5b1["coverage"]["total_targets"] = 2
            b_5b1["coverage"]["ready_targets"] = 2
            del b_5b1["bundle_sha256"]
            b_5b1["bundle_sha256"] = canonical_digest(b_5b1)
            res_5b1 = verify_replay_bundle(b_5b1)
            self.assertEqual(res_5b1["status"], "failed")
            self.assertEqual(res_5b1["source_correspondence"]["status"], "failed")
            self.assertEqual(res_5b1["model_proof_validity"]["status"], "failed")

            # 5b(ii): Unexamined profile in source_mappings hidden behind coverage.unexamined_profiles=[] fails
            b_5b2 = copy.deepcopy(rb)
            b_5b2["source_mappings"]["profiles"]["c++26-release"] = {
                "id": "c++26-release", "status": "unexamined", "input_fingerprint": None,
                "configuration": {}, "configuration_fingerprint": canonical_digest({}), "targets": {},
            }
            del b_5b2["bundle_sha256"]
            b_5b2["bundle_sha256"] = canonical_digest(b_5b2)
            res_5b2 = verify_replay_bundle(b_5b2)
            self.assertEqual(res_5b2["status"], "failed")
            self.assertEqual(res_5b2["source_correspondence"]["status"], "failed")

            # 5c: Incomplete coverage claiming report_status='conditional' fails model_proof_validity
            b_5c = copy.deepcopy(rb)
            b_5c["coverage"]["unexamined_profiles"] = ["c++26-release"]
            b_5c["coverage"]["declared_profiles"] = ["c++23-dev", "c++26-release"]
            b_5c["source_mappings"]["profiles"]["c++26-release"] = {
                "id": "c++26-release", "status": "unexamined", "input_fingerprint": None,
                "configuration": {}, "configuration_fingerprint": canonical_digest({}), "targets": {},
            }
            b_5c["report_status"] = "conditional"
            del b_5c["bundle_sha256"]
            b_5c["bundle_sha256"] = canonical_digest(b_5c)
            res_5c = verify_replay_bundle(b_5c)
            self.assertEqual(res_5c["status"], "failed")
            self.assertEqual(res_5c["model_proof_validity"]["status"], "failed")

            # 5d: Toolchain or frontend drift in fresh_inputs fails source_correspondence independently
            ir_tc = copy.deepcopy(ir)
            ir_tc["toolchain"] = {"clang": "99.0.0"}
            res_5d_tc = verify_replay_bundle(rb, fresh_inputs={"ir": ir_tc, "contracts": contracts})
            self.assertEqual(res_5d_tc["status"], "failed")
            self.assertEqual(res_5d_tc["source_correspondence"]["status"], "failed")
            self.assertEqual(res_5d_tc["model_proof_validity"]["status"], "checked")

            ir_fe = copy.deepcopy(ir)
            ir_fe["implementation"]["fingerprint"] = hex64("new-ir-extractor")
            res_5d_fe = verify_replay_bundle(rb, fresh_inputs={"ir": ir_fe, "contracts": contracts})
            self.assertEqual(res_5d_fe["status"], "failed")
            self.assertEqual(res_5d_fe["source_correspondence"]["status"], "failed")
            self.assertEqual(res_5d_fe["model_proof_validity"]["status"], "checked")

            # 5e(i): compare_clean_and_incremental rejects tampered --compare-bundle with ReplayError
            tampered_clean = copy.deepcopy(rb)
            tampered_clean["report_status"] = "proved"  # digest not updated!
            with self.assertRaisesRegex(ReplayError, "integrity digest mismatch"):
                compare_clean_and_incremental(tampered_clean, rb)

            # 5e(ii): One-sided missing digest (theorem_digest / proof_input_key / inputs_fingerprint) is a mismatch
            for field in ("theorem_digest", "proof_input_key"):
                b_miss = copy.deepcopy(rb)
                b_miss["verdicts"][pt_h][field] = None
                del b_miss["bundle_sha256"]
                b_miss["bundle_sha256"] = canonical_digest(b_miss)
                eq = compare_clean_and_incremental(rb, b_miss)
                self.assertFalse(eq["equivalent"])
                self.assertFalse(eq["verdicts_match"])
            b_miss_in = copy.deepcopy(rb)
            b_miss_in["inputs_fingerprint"] = None
            del b_miss_in["bundle_sha256"]
            b_miss_in["bundle_sha256"] = canonical_digest(b_miss_in)
            eq_in = compare_clean_and_incremental(rb, b_miss_in)
            self.assertFalse(eq_in["equivalent"])
            self.assertFalse(eq_in["coverage_match"])

    def test_negative_control_verification_implementation_identity_change_invalidates(self):
        """Changing verification implementation_identity() (e.g., contracts/ or verification/generate.py)
        invalidates C++ strategy cached evidence and broadens conservatively."""
        from cpp_contracts.verification.check import implementation_identity

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime")
            ir, contracts, joined, (tid_h, _, _) = _make_cpp_strategy_ir("lifetime")
            store = tmp_path / "store-impl-id"
            orig_impl = implementation_identity()
            mut_impl = {**orig_impl, "fingerprint": hex64("mutated-verification-impl")}

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                _, idx1 = verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    tmp_path / "run-1", tools, strategy_name="lifetime", strategy=strat,
                    evidence_store=store, proof_scope="full",
                    extract_fn=lambda: (ir, contracts, joined),
                )
                with patch("cpp_contracts.verification.check.implementation_identity", return_value=mut_impl):
                    rep2, idx2 = verify_strategy_incremental(
                        tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                        tmp_path / "run-2", tools, strategy_name="lifetime", strategy=strat,
                        evidence_store=store, previous_index=idx1, proof_scope="full",
                        extract_fn=lambda: (ir, contracts, joined),
                    )

            self.assertEqual(rep2["incremental"]["cache"]["hits"], 0)
            self.assertEqual(rep2["incremental"]["cache"]["misses"], 3)
            self.assertTrue(rep2["incremental"]["selection"]["c++23-dev"]["broadened_to_full"])
            self.assertNotEqual(
                idx1["profiles"]["c++23-dev"]["units"][tid_h]["proof_input_key"],
                idx2["profiles"]["c++23-dev"]["units"][tid_h]["proof_input_key"],
            )

    def test_defensive_source_evidence_path_independence_checked_summary_premises_and_store_assumption_grade(self):
        """(7a) source_evidence reuses warm cache across distinct output directories;
        (7b) checked-summary mode binds callee progress premises;
        (7c) store_checked_evidence directly rejects outcome='proved' with non-empty assumptions."""
        from cpp_contracts.incremental.runner import _canonical_source_evidence
        from cpp_contracts.shared.verify import _stage_summary

        # 7a: Path-independent source_evidence reuse across two distinct output directories
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("lifetime")
            ir, contracts, joined, _ = _make_cpp_strategy_ir("lifetime")
            store = tmp_path / "store-src-ev"

            def fake_stage_ref(directory, *, snap_hash="a" * 64):
                return {
                    "stage": "initial",
                    "identity": {"fingerprint": hex64("collector-v1")},
                    "ir_fingerprint": hex64("ir-fp"),
                    "receipt": {"file": str(Path(directory) / "receipt.json"), "sha256": hex64(f"rcpt:{directory}")},
                    "snapshot": {"file": str(Path(directory) / "snapshot.json"), "sha256": snap_hash},
                    "extractor_evidence": {
                        "native-lifecycle": {"file": str(Path(directory) / "extractor.json"), "sha256": "b" * 64}
                    },
                }

            ref1 = fake_stage_ref(tmp_path / "out-dir-1")
            ref2 = fake_stage_ref(tmp_path / "out-dir-2")
            ref3_changed = fake_stage_ref(tmp_path / "out-dir-3", snap_hash="f" * 64)
            self.assertEqual(_canonical_source_evidence(ref1), _canonical_source_evidence(ref2))
            self.assertNotEqual(_canonical_source_evidence(ref1), _canonical_source_evidence(ref3_changed))

            # Verify warm hit across two distinct output_directory paths when source_evidence is active
            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ), \
                    patch("cpp_contracts.verification.check.source_inputs", return_value=(ir, contracts, joined)), \
                    patch("cpp_contracts.ir.current_implementation", return_value=ir["implementation"]), \
                    patch("cpp_contracts.verification.evidence.validate_history", return_value=None), \
                    patch("cpp_contracts.verification.evidence.retain_run_index", return_value=None):
                with patch("cpp_contracts.verification.evidence.stage_reference", side_effect=[ref1, ref1]):
                    _, idx1 = verify_strategy_incremental(
                        tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                        tmp_path / "ev-run-1", tools, strategy_name="lifetime", strategy=strat,
                        evidence_store=store, proof_scope="full", source_evidence=object(),
                    )
                with patch("cpp_contracts.verification.evidence.stage_reference", side_effect=[ref2, ref2]):
                    rep2, _ = verify_strategy_incremental(
                        tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                        tmp_path / "ev-run-2", tools, strategy_name="lifetime", strategy=strat,
                        evidence_store=store, previous_index=idx1, proof_scope="full", source_evidence=object(),
                    )
                self.assertEqual(rep2["incremental"]["cache"]["hits"], 3)
                with patch("cpp_contracts.verification.evidence.stage_reference", side_effect=[ref3_changed, ref3_changed]):
                    rep3, _ = verify_strategy_incremental(
                        tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                        tmp_path / "ev-run-3", tools, strategy_name="lifetime", strategy=strat,
                        evidence_store=store, previous_index=idx1, proof_scope="full", source_evidence=object(),
                    )
                self.assertEqual(rep3["incremental"]["cache"]["hits"], 0)

        # 7b: checked-summary dependency evidence forwards callee progress premises
        bundle, u_min, _, u_caller, _ = _make_multi_unit_bundle("cpp")
        pid = bundle["profiles"][0]["id"]
        compositions = {
            (u_caller["target_id"], u_min["target_id"]): {
                "checked_call_composition": True,
                "caller_target_id": u_caller["target_id"],
                "callee_target_id": u_min["target_id"],
                "composition_theorem_sha256": hex64("comp-thm"),
                "new_callee_outcome": "proved",
            }
        }
        sel_p1 = select_affected_contracts(
            bundle, None, tool_identity=self.tool_id, verifier_identity=self.verifier_id,
            progress_premises={"__global__": ["fair"], u_min["target_id"]: ["wake-v1"]},
            allow_modular_summary_reuse=True, checked_compositions=compositions,
        )
        sel_p2 = select_affected_contracts(
            bundle, None, tool_identity=self.tool_id, verifier_identity=self.verifier_id,
            progress_premises={"__global__": ["fair"], u_min["target_id"]: ["wake-v2"]},
            allow_modular_summary_reuse=True, checked_compositions=compositions,
        )
        self.assertNotEqual(
            sel_p1["profiles"][pid]["proof_input_keys"][u_caller["target_id"]]["key"],
            sel_p2["profiles"][pid]["proof_input_keys"][u_caller["target_id"]]["key"],
        )

        # 7c: store_checked_evidence directly rejects outcome='proved' when assumptions are non-empty
        with tempfile.TemporaryDirectory() as tmp:
            store = Path(tmp) / "store-grade"
            u_with_a = copy.deepcopy(u_min)
            u_with_a["assumptions"] = ["external-allocator-v1"]
            u_with_a["unit_fingerprint"] = unit_fingerprint(u_with_a)
            b_a = make_bundle(u_with_a)
            key_a = compute_proof_input_key(
                b_a, b_a["profiles"][0], u_with_a,
                tool_identity=self.tool_id, verifier_identity=self.verifier_id, proof_scope="full",
            )
            checks = _stub_check_result("full")["checks"]
            bad_proved = {
                "target_id": u_with_a["target_id"],
                "qualified_name": u_with_a["qualified_name"],
                "language": "cpp",
                "annotation_status": "ready",
                "outcome": "proved",  # ILLEGAL with non-empty assumptions!
                "checks": checks,
                "evidence_stages": _stage_summary(u_with_a, checks, "full"),
                "obligations": {"source_contract": "a", "ir_to_rattle_mir": "b"},
                "binding": {"fingerprint": hex64("b"), "external_assumptions": ["external-allocator-v1"]},
            }
            with self.assertRaisesRegex(EvidenceStoreError, "unconditional 'proved'"):
                store_checked_evidence(
                    store, key_a, bad_proved, proof_scope="full", assumptions=["external-allocator-v1"]
                )

    def test_negative_controls_cycle2_replay_reconciliation_and_grade_guards(self):
        """Cycle 2 negative controls:
        (1) full cross-target slot substitution without fresh_inputs;
        (2) whole-driver report_status='proved' with conditional target or external assumptions;
        (3) unconditional progress/assumptions vs verdicts reconciliation;
        (4) None compiler/frontend fingerprint bypass and coverage.complete equivalence check."""
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            tools = _make_stub_tools(tmp_path)
            strat = _make_stub_strategy("async", obligations=("obligations.source_contract", "obligations.async_safe"))
            ir, contracts, joined, (tid_h, _, tid_i) = _make_cpp_strategy_ir("async")
            store = tmp_path / "store-c2"
            premises = {"__global__": ["fair-scheduler"], tid_h: ["wakeup-delivered"]}

            with patch.object(ProofTools, "identity", return_value=self.tool_id), \
                    patch.object(
                        ProofTools, "check",
                        side_effect=lambda p, manifest=None, proof_scope="full": _stub_strategy_check_result(manifest, proof_scope),
                    ):
                run_dir = tmp_path / "run-c2"
                verify_strategy_incremental(
                    tmp_path, tmp_path / "db.json", tmp_path / "profiles.json", self.lock,
                    run_dir, tools, strategy_name="async", strategy=strat, evidence_store=store,
                    proof_scope="full", progress_premises=premises,
                    extract_fn=lambda: (ir, contracts, joined),
                )

            rb = load_replay_bundle(run_dir)
            pt_h = f"c++23-dev={tid_h}"
            pt_i = f"c++23-dev={tid_i}"

            def _resign(doc):
                doc.pop("bundle_sha256", None)
                doc["bundle_sha256"] = canonical_digest(doc)
                return doc

            # (1a) Full cross-target slot substitution (copying H's verdict + proof_inputs + kernel_logs into I's slot)
            #      WITHOUT fresh_inputs, WITH evidence_store -> MUST fail both phases!
            sub_slot = copy.deepcopy(rb)
            sub_slot["verdicts"][pt_i] = copy.deepcopy(rb["verdicts"][pt_h])
            sub_slot["proof_inputs"]["targets"][pt_i] = copy.deepcopy(rb["proof_inputs"]["targets"][pt_h])
            sub_slot["kernel_logs"][pt_i] = copy.deepcopy(rb["kernel_logs"][pt_h])
            _resign(sub_slot)
            res_sub = verify_replay_bundle(sub_slot, evidence_store=store)
            self.assertEqual(res_sub["status"], "failed")
            self.assertEqual(res_sub["source_correspondence"]["status"], "failed")
            self.assertEqual(res_sub["model_proof_validity"]["status"], "failed")

            # (1b) Mutating source_mappings[tid_h].ir_fingerprint WITHOUT fresh_inputs -> caught by store replay_bundle cross-check!
            sm_tamper = copy.deepcopy(rb)
            sm_tamper["source_mappings"]["profiles"]["c++23-dev"]["targets"][tid_h]["ir_fingerprint"] = hex64("forged-ir-fp")
            _resign(sm_tamper)
            res_sm = verify_replay_bundle(sm_tamper, evidence_store=store)
            self.assertEqual(res_sm["status"], "failed")
            self.assertEqual(res_sm["model_proof_validity"]["status"], "failed")

            # (2) Whole-driver report_status='proved' when targets are conditional / have external assumptions -> FAILS!
            promoted = copy.deepcopy(rb)
            promoted["report_status"] = "proved"
            _resign(promoted)
            res_prom = verify_replay_bundle(promoted)
            self.assertEqual(res_prom["status"], "failed")
            self.assertEqual(res_prom["model_proof_validity"]["status"], "failed")

            # (3a) Unconditional progress reconciliation (WITHOUT passing expected_progress_premises):
            #      mutating progress.premises / per_target_premises while verdicts stay unchanged -> FAILS!
            prog_mismatch = copy.deepcopy(rb)
            prog_mismatch["progress"]["premises"] = ["unverified-strong-fairness"]
            _resign(prog_mismatch)
            res_pm = verify_replay_bundle(prog_mismatch)
            self.assertEqual(res_pm["status"], "failed")
            self.assertEqual(res_pm["source_correspondence"]["status"], "failed")

            prog_pt_mismatch = copy.deepcopy(rb)
            prog_pt_mismatch["progress"]["per_target_premises"][pt_i] = ["fair-scheduler", "leaked-premise"]
            _resign(prog_pt_mismatch)
            res_ppt = verify_replay_bundle(prog_pt_mismatch)
            self.assertEqual(res_ppt["status"], "failed")
            self.assertEqual(res_ppt["source_correspondence"]["status"], "failed")

            # (3b) Unconditional assumptions reconciliation:
            #      mutating assumptions.per_target or external_assumptions while leaving verdicts empty/stale -> FAILS!
            assump_mismatch = copy.deepcopy(rb)
            assump_mismatch["assumptions"]["per_target"][pt_h] = []
            _resign(assump_mismatch)
            res_am = verify_replay_bundle(assump_mismatch)
            self.assertEqual(res_am["status"], "failed")
            self.assertEqual(res_am["source_correspondence"]["status"], "failed")
            self.assertEqual(res_am["model_proof_validity"]["status"], "failed")

            ext_mismatch = copy.deepcopy(rb)
            ext_mismatch["assumptions"]["external_assumptions"] = []
            _resign(ext_mismatch)
            res_em = verify_replay_bundle(ext_mismatch)
            self.assertEqual(res_em["status"], "failed")
            self.assertEqual(res_em["source_correspondence"]["status"], "failed")

            # (4a) Setting compiler_fingerprint=None or frontend_fingerprint=None cannot bypass fresh_inputs drift check
            for field in ("compiler_fingerprint", "frontend_fingerprint"):
                null_fp = copy.deepcopy(rb)
                null_fp["source_mappings"]["profiles"]["c++23-dev"]["targets"][tid_h][field] = None
                _resign(null_fp)
                res_null = verify_replay_bundle(null_fp, fresh_inputs={"ir": ir, "contracts": contracts})
                self.assertEqual(res_null["status"], "failed")
                self.assertEqual(res_null["source_correspondence"]["status"], "failed")

            # (4b) compare_clean_and_incremental checks coverage['complete']
            diff_comp = copy.deepcopy(rb)
            diff_comp["coverage"]["complete"] = False
            _resign(diff_comp)
            eq_comp = compare_clean_and_incremental(rb, diff_comp)
            self.assertFalse(eq_comp["equivalent"])
            self.assertFalse(eq_comp["coverage_match"])


if __name__ == "__main__":
    unittest.main()
