"""Tests for conservative affected-contract selection and immutable evidence reuse (#49)."""

import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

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
from cpp_contracts.shared.schema import canonical_digest, unit_fingerprint
from tests.test_shared_interface import hex64, make_add_unit, make_bundle, make_min_unit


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

    def test_modular_summary_reuse_requires_checked_call_composition(self):
        bundle, u_min, u_add, u_caller, u_top = _make_multi_unit_bundle("cpp")
        pid = bundle["profiles"][0]["id"]
        cold = select_affected_contracts(
            bundle, None, tool_identity=self.tool_id, verifier_identity=self.verifier_id
        )
        index = _make_index(bundle, cold)

        mutated = copy.deepcopy(bundle)
        mut_min = mutated["profiles"][0]["units"][0]
        mut_min["freshness"]["ir_fingerprint"] = hex64("new-body-same-summary")
        mut_min["unit_fingerprint"] = unit_fingerprint(mut_min)

        # Without checked_call_composition=True, even with allow_modular_summary_reuse=True, caller is NOT reused!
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

        # With explicit checked call composition receipt AND same summary AND proved callee -> caller may be reused
        compositions = {
            (u_caller["target_id"], u_min["target_id"]): {
                "checked_call_composition": True,
                "caller_target_id": u_caller["target_id"],
                "callee_target_id": u_min["target_id"],
                "composition_theorem_sha256": hex64("checked-comp-thm"),
                "new_callee_outcome": "proved",
            }
        }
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

    def test_immutable_evidence_store_rejects_missing_stale_tampered_wrong_scope_and_nonpassing(self):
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

            # Wrong proof_scope rejected (source-contracts key cannot match full record, and full key rejected if scope differs)
            hit_wrong_scope, reason = lookup_checked_evidence(store, key_full, required_proof_scope="source-contracts")
            self.assertIsNone(hit_wrong_scope)
            self.assertIn("proof_scope mismatch", reason)
            hit_other_key, _ = lookup_checked_evidence(store, key_sc, required_proof_scope="source-contracts")
            self.assertIsNone(hit_other_key)

            # Tampering with stored evidence invalidates integrity digest -> fails closed!
            data = json.loads(saved.read_text())
            data["outcome"] = "conditional"
            saved.write_text(json.dumps(data))
            hit_tampered, reason = lookup_checked_evidence(store, key_full, required_proof_scope="full")
            self.assertIsNone(hit_tampered)
            self.assertIn("tampered", reason)


if __name__ == "__main__":
    unittest.main()
