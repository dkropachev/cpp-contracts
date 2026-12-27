"""Unit tests for the shared C++ and Rust scalar verification interface (#43)."""

import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.shared import (
    INPUT_KIND,
    REPORT_KIND,
    SCHEMA_VERSION,
    SEMANTICS,
    SharedSchemaError,
    SharedUnsupported,
    check_record_compatibility,
    check_unit_supported,
    generate_from_unit,
    unit_fingerprint,
    validate_shared_input,
    validate_shared_report,
    validate_unit,
)
from cpp_contracts.shared.schema import canonical_digest


U32 = {"kind": "integer", "bits": 32, "signed": False}
BOOL = {"kind": "bool", "bits": 1, "signed": False}
MATH = {"kind": "mathematical-integer"}


def span(file="src/lib.rs", line=1):
    loc = {"file": file, "line": line, "column": 1, "offset": 0}
    return {"begin": loc, "end": {**loc, "column": 10, "offset": 9}}


def hex64(seed):
    return canonical_digest(seed)


def make_min_unit(language="cpp"):
    file = "src/cases.cc" if language == "cpp" else "src/lib.rs"
    target_id = f"{'clang' if language == 'cpp' else 'rustc'}:{hex64(f'{language}:min')}"
    u32_lang = {**U32, "source_type": "unsigned int" if language == "cpp" else "u32"}
    body = {
        "id": "n0",
        "op": "scope",
        "source": span(file, 1),
        "type": u32_lang,
        "cleanup": {"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"},
        "statements": [
            {
                "id": "n1",
                "op": "if",
                "source": span(file, 2),
                "type": u32_lang,
                "condition": {
                    "id": "n2",
                    "op": "binary",
                    "source": span(file, 2),
                    "type": BOOL,
                    "operator": "<=",
                    "left": {"id": "n3", "op": "parameter", "source": span(file, 2), "type": u32_lang,
                             "parameter": "p0", "requires": ["object-alive", "initialized"]},
                    "right": {"id": "n4", "op": "parameter", "source": span(file, 2), "type": u32_lang,
                              "parameter": "p1", "requires": ["object-alive", "initialized"]},
                    "domain": {"arithmetic": "non-arithmetic", "type": BOOL, "overflow": "not-applicable"},
                    "requires": [],
                    "outcomes": ["normal"],
                },
                "then": {
                    "id": "n5",
                    "op": "return",
                    "source": span(file, 3),
                    "type": u32_lang,
                    "value": {"id": "n6", "op": "parameter", "source": span(file, 3), "type": u32_lang,
                              "parameter": "p0", "requires": ["object-alive", "initialized"]},
                },
                "else": {
                    "id": "n7",
                    "op": "return",
                    "source": span(file, 5),
                    "type": u32_lang,
                    "value": {"id": "n8", "op": "parameter", "source": span(file, 5), "type": u32_lang,
                              "parameter": "p1", "requires": ["object-alive", "initialized"]},
                },
            }
        ],
    }
    contract_fp = hex64(f"{language}:contract:min")
    contract = {
        "status": "ready",
        "requires": [{"op": "literal", "type": BOOL, "value": True}],
        "ensures": [
            {
                "op": "&&",
                "type": BOOL,
                "left": {
                    "op": "<=",
                    "type": BOOL,
                    "left": {"op": "to-math", "type": MATH, "value": {"op": "symbol", "type": u32_lang, "name": "result"}},
                    "right": {"op": "to-math", "type": MATH, "value": {"op": "old", "type": u32_lang, "value": {"op": "symbol", "type": u32_lang, "name": "a"}}},
                },
                "right": {
                    "op": "<=",
                    "type": BOOL,
                    "left": {"op": "to-math", "type": MATH, "value": {"op": "symbol", "type": u32_lang, "name": "result"}},
                    "right": {"op": "to-math", "type": MATH, "value": {"op": "symbol", "type": u32_lang, "name": "b"}},
                },
            }
        ],
        "outcomes": {"throws": [{"op": "literal", "type": BOOL, "value": False}], "panics": "forbidden"},
        "modifies": [{"op": "empty-footprint"}],
        "models": {},
        "proof": None,
        "annotation_source": {"file": file + (".contracts.hpp" if language == "cpp" else ""), "line": 1, "column": 1},
        "contract_fingerprint": contract_fp,
    }
    if language == "cpp":
        receipt = {
            "language": "cpp",
            "canonical_signature": "unsigned int min_u32(unsigned int, unsigned int) noexcept",
            "sidecar_file": "src/cases.cc.contracts.hpp",
            "usr": "c:@F@min_u32#i#i#",
        }
    else:
        receipt = {
            "language": "rust",
            "crate_name": "sample",
            "def_path": "sample::min_u32",
            "mir_stage": "mir_drops_elaborated_and_const_checked",
            "target_triple": "x86_64-unknown-linux-gnu",
            "profile_name": "dev",
            "macro_version": "0.1.0",
        }
    unit = {
        "target_id": target_id,
        "qualified_name": "min_u32" if language == "cpp" else "sample::min_u32",
        "language": language,
        "profile_id": "c++23-dev" if language == "cpp" else "rust-dev",
        "source": span(file, 1),
        "extraction_status": "extracted",
        "closure_status": "extracted",
        "unsupported_reason": None,
        "parameters": [
            {"id": "p0", "name": "a", "type": u32_lang, "source": span(file, 1)},
            {"id": "p1", "name": "b", "type": u32_lang, "source": span(file, 1)},
        ],
        "result_type": u32_lang,
        "body": body,
        "dependencies": [],
        "assumptions": [],
        "contract": contract,
        "freshness": {
            "source_fingerprint": hex64(f"{language}:src"),
            "dependency_fingerprint": hex64(f"{language}:dep"),
            "ir_fingerprint": hex64(f"{language}:ir"),
            "contract_fingerprint": contract_fp,
            "profile_input_fingerprint": hex64(f"{language}:prof"),
            "compiler_fingerprint": hex64(f"{language}:compiler"),
            "frontend_fingerprint": hex64(f"{language}:frontend"),
        },
        "source_receipt": receipt,
    }
    unit["unit_fingerprint"] = unit_fingerprint(unit)
    return unit


def make_add_unit(language="rust", *, wrapping=True):
    unit = make_min_unit(language)
    file = unit["source"]["begin"]["file"]
    u32_lang = unit["result_type"]
    overflow = "modulo-2^bits" if wrapping else "panic-on-overflow"
    requires = [] if wrapping else ["no-unsigned-overflow"]
    outcomes = ["normal"] if wrapping else ["normal", "panic"]
    unit["qualified_name"] = "add_u32" if language == "cpp" else "sample::add_u32"
    unit["body"] = {
        "id": "a0",
        "op": "scope",
        "source": span(file, 1),
        "type": u32_lang,
        "cleanup": {"order": "reverse-completed-declarations", "transition": "end-scalar-lifetime"},
        "statements": [
            {
                "id": "a1",
                "op": "return",
                "source": span(file, 2),
                "type": u32_lang,
                "value": {
                    "id": "a2",
                    "op": "binary",
                    "source": span(file, 2),
                    "type": u32_lang,
                    "operator": "+",
                    "left": {"id": "a3", "op": "parameter", "source": span(file, 2), "type": u32_lang,
                             "parameter": "p0", "requires": ["object-alive", "initialized"]},
                    "right": {"id": "a4", "op": "parameter", "source": span(file, 2), "type": u32_lang,
                              "parameter": "p1", "requires": ["object-alive", "initialized"]},
                    "domain": {"arithmetic": "machine", "type": u32_lang, "overflow": overflow},
                    "requires": requires,
                    "outcomes": outcomes,
                },
            }
        ],
    }
    unit["contract"]["ensures"] = [
        {
            "op": "==",
            "type": BOOL,
            "left": {"op": "to-math", "type": MATH, "value": {"op": "symbol", "type": u32_lang, "name": "result"}},
            "right": {
                "op": "to-math",
                "type": MATH,
                "value": {
                    "op": "+",
                    "type": u32_lang,
                    "domain": "machine",
                    "overflow": "modulo-2^bits",
                    "left": {"op": "symbol", "type": u32_lang, "name": "a"},
                    "right": {"op": "symbol", "type": u32_lang, "name": "b"},
                },
            },
        }
    ]
    unit["unit_fingerprint"] = unit_fingerprint(unit)
    return unit


def make_bundle(unit):
    lang = unit["language"]
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": INPUT_KIND,
        "semantics": SEMANTICS,
        "language": lang,
        "frontend": {
            "name": "cpp-clang" if lang == "cpp" else "rust-rustc-mir",
            "version": "1.0.0",
            "stage": "clang-ast" if lang == "cpp" else "mir_drops_elaborated_and_const_checked",
            "implementation_fingerprint": hex64(f"impl:{lang}"),
            "compiler_identity": {"compiler": "clang" if lang == "cpp" else "rustc", "version": "pinned"},
        },
        "source_root": "/tmp/fixture",
        "source_revision": "a" * 40,
        "source_dirty": False,
        "toolchain": {"lock_fingerprint": hex64(f"toolchain:{lang}")},
        "trusted_components": [f"pinned {lang} frontend extraction"],
        "profiles": [
            {
                "id": unit["profile_id"],
                "status": "extracted",
                "reason": None,
                "input_fingerprint": unit["freshness"]["profile_input_fingerprint"],
                "configuration": {"language": lang, "profile": unit["profile_id"]},
                "units": [unit],
            }
        ],
    }


class SharedSelectionTests(unittest.TestCase):
    def test_resolver_is_exclusive_and_cannot_mutate_or_clear_the_selection(self):
        from cpp_contracts.shared import SharedVerificationError, verify_shared_source
        from cpp_contracts.verification import ProofTools

        unit = make_min_unit("rust")
        bundle = make_bundle(unit)
        tools = ProofTools(*(Path("/bin/false") for _ in range(4)))

        def resolve(profiles):
            with self.assertRaises(TypeError):
                profiles["rust-dev"][unit["qualified_name"]] = "changed"
            return ()

        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "proofs"
            with self.assertRaisesRegex(SharedVerificationError, "cannot combine"):
                verify_shared_source(lambda: self.fail("unexpected extraction"), None, output, tools,
                                     checked_targets=[("rust-dev", unit["target_id"])], resolve_checked_targets=resolve)
            with self.assertRaisesRegex(SharedVerificationError, "nonempty distinct"):
                verify_shared_source(lambda: bundle, None, output, tools, resolve_checked_targets=resolve)
            self.assertFalse(output.exists())


class SharedProofCacheTests(unittest.TestCase):
    def test_only_sibling_builds_share_dependencies_and_each_failure_is_visible(self):
        from cpp_contracts.shared import verify_shared_source
        from cpp_contracts.verification import ProofTools

        bundle = make_bundle(make_min_unit("rust"))
        add = make_add_unit("rust")
        add["target_id"] = "rustc:" + hex64("rust:add")
        add["unit_fingerprint"] = unit_fingerprint(add)
        bundle["profiles"][0]["units"].append(add)
        # Exercise real command construction without accepting any proof.
        refuse = Path("/bin/false")
        tools = ProofTools(Path("/opt/rattle/rattle"), refuse, refuse, refuse)
        with tempfile.TemporaryDirectory() as tmp, patch.object(ProofTools, "identity", return_value={}):
            root = Path(tmp).resolve()
            lock = root / "lock.json"
            lock.write_text("{}")

            def extract():
                self.assertEqual(list(root.glob("bazel-deps-*")), [])
                return bundle

            caches = []
            for run in ("first", "second"):
                report = verify_shared_source(extract, lock, root / run, tools)
                self.assertEqual(report["status"], "incomplete")
                first, second = report["profiles"][0]["functions"]
                commands = []
                for item in (first, second):
                    self.assertEqual(item["outcome"], "unproved")
                    command = item["checks"]["ir_to_rattle_mir"]["command"]
                    project = root / run / item["binding"]["fingerprint"]
                    self.assertIn("--output_user_root=" + str(project / "bazel-output"), command)
                    self.assertIn('tags = ["no-cache"]', (project / "BUILD.bazel").read_text())
                    commands.append(command)
                self.assertNotEqual(first["binding"]["fingerprint"], second["binding"]["fingerprint"])
                cache, = [arg for arg in commands[0] if arg.startswith("--disk_cache=")]
                self.assertIn(cache, commands[1])
                self.assertFalse(Path(cache.split("=", 1)[1]).exists())
                caches.append(cache)
            self.assertNotEqual(*caches)

            selected = [("rust-dev", add["target_id"])]
            report = verify_shared_source(extract, lock, root / "single", tools, checked_targets=selected)
            command = report["profiles"][0]["functions"][1]["checks"]["ir_to_rattle_mir"]["command"]
            self.assertFalse(any(arg.startswith("--disk_cache=") for arg in command))

    def test_cached_build_requires_no_cache_on_each_checked_rattle_action(self):
        from cpp_contracts.verification.backend import BackendConfig, validate_verdict_action_graph

        graph = {
            "targets": [{"id": 1, "label": "//:checked"}, {"id": 2, "label": "@rattle//library/std"}],
            "actions": [
                {"targetId": 2, "mnemonic": "RattleTheorem"},
                {"targetId": 1, "mnemonic": "RattleTheorem", "executionInfo": [{"key": "no-cache"}]},
                {"targetId": 1, "mnemonic": "RattleVerdict", "executionInfo": [{"key": "no-cache"}],
                 "arguments": ["rattle", "verdict", "--no-fallback", "--output", "bazel-out/dev/bin/checked.verdict"]},
            ],
        }
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "actions.json"
            path.write_text(json.dumps(graph))
            validate_verdict_action_graph(path, BackendConfig(), require_no_cache=True)
            del graph["actions"][1]["executionInfo"]
            path.write_text(json.dumps(graph))
            with self.assertRaisesRegex(ValueError, "no-cache: RattleTheorem"):
                validate_verdict_action_graph(path, BackendConfig(), require_no_cache=True)


class SharedInterfaceSchemaTests(unittest.TestCase):
    def test_equivalent_cpp_and_rust_units_produce_identical_proof_models_with_distinct_receipts(self):
        cpp_unit = make_min_unit("cpp")
        rust_unit = make_min_unit("rust")
        validate_shared_input(make_bundle(cpp_unit))
        validate_shared_input(make_bundle(rust_unit))
        self.assertNotEqual(cpp_unit["source_receipt"], rust_unit["source_receipt"])
        self.assertEqual(cpp_unit["source_receipt"]["language"], "cpp")
        self.assertEqual(rust_unit["source_receipt"]["language"], "rust")

        with tempfile.TemporaryDirectory() as tmp:
            cpp_dir = Path(tmp) / "cpp"
            rust_dir = Path(tmp) / "rust"
            generate_from_unit(cpp_unit, cpp_dir, Path("/opt/rattle/rattle"), Path("/opt/rattle/antt"))
            generate_from_unit(rust_unit, rust_dir, Path("/opt/rattle/rattle"), Path("/opt/rattle/antt"))
            for rel in ("specs/Lib.antt", "antt/src/Lib.antt", "src/main.rt"):
                self.assertEqual((cpp_dir / rel).read_text(), (rust_dir / rel).read_text())

    def test_wrapping_vs_overflow_checked_addition_distinction(self):
        wrapping = make_add_unit("rust", wrapping=True)
        checked = make_add_unit("rust", wrapping=False)
        validate_unit(wrapping)
        validate_unit(checked)

        # Explicit wrapping addition lowers cleanly to Rattle wrapping_add and Scalar.antt add.
        check_unit_supported(wrapping)
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "wrap"
            generate_from_unit(wrapping, out, Path("/opt/rattle/rattle"), Path("/opt/rattle/antt"))
            self.assertIn("wrapping_add", (out / "src/main.rt").read_text())
            self.assertIn("(add 4294967296", (out / "specs/Lib.antt").read_text())

        # Overflow-checked addition is valid in frontend schema but explicitly refused by wrapping backend.
        with self.assertRaisesRegex(SharedUnsupported, "overflow-checked"):
            with tempfile.TemporaryDirectory() as tmp:
                generate_from_unit(checked, Path(tmp) / "checked", Path("/opt/rattle/rattle"), Path("/opt/rattle/antt"))

    def test_rejects_ambiguous_arithmetic(self):
        # Missing overflow mode (not-applicable on +)
        bad = make_add_unit("rust", wrapping=True)
        bad["body"]["statements"][0]["value"]["domain"]["overflow"] = "not-applicable"
        bad["unit_fingerprint"] = unit_fingerprint(bad)
        with self.assertRaisesRegex(SharedSchemaError, "cannot omit overflow"):
            validate_unit(bad)

        # Non-wrapping arithmetic without abnormal outcome or guard
        silent = make_add_unit("rust", wrapping=False)
        silent["body"]["statements"][0]["value"]["outcomes"] = ["normal"]
        silent["body"]["statements"][0]["value"]["requires"] = []
        silent["unit_fingerprint"] = unit_fingerprint(silent)
        with self.assertRaisesRegex(SharedSchemaError, "abnormal outcome or guard"):
            validate_unit(silent)

        # Contract arithmetic without explicit domain
        ambiguous_contract = make_add_unit("cpp", wrapping=True)
        del ambiguous_contract["contract"]["ensures"][0]["right"]["value"]["domain"]
        ambiguous_contract["unit_fingerprint"] = unit_fingerprint(ambiguous_contract)
        with self.assertRaisesRegex(SharedSchemaError, "explicitly specify domain"):
            validate_unit(ambiguous_contract)

        # Mathematical integer illegally placed in source machine IR
        math_in_ir = make_min_unit("cpp")
        math_in_ir["result_type"] = MATH
        math_in_ir["unit_fingerprint"] = unit_fingerprint(math_in_ir)
        with self.assertRaisesRegex(SharedSchemaError, "mathematical-integer"):
            validate_unit(math_in_ir)

    def test_rejects_missing_provenance_axioms_and_bad_control(self):
        # Missing Rust source receipt fields
        no_receipt = make_min_unit("rust")
        del no_receipt["source_receipt"]["mir_stage"]
        no_receipt["unit_fingerprint"] = unit_fingerprint(no_receipt)
        with self.assertRaisesRegex(SharedSchemaError, "mir_stage"):
            validate_unit(no_receipt)

        # Internal dependency marked as axiom
        axiom_dep = make_min_unit("cpp")
        axiom_dep["dependencies"] = [{
            "target_id": "clang:" + hex64("helper"),
            "qualified_name": "helper",
            "kind": "internal",
            "status": "unproved",
            "used_as_axiom": True,
        }]
        axiom_dep["unit_fingerprint"] = unit_fingerprint(axiom_dep)
        with self.assertRaisesRegex(SharedSchemaError, "unchecked axiom"):
            validate_unit(axiom_dep)

        # If statement missing else branch
        no_else = make_min_unit("cpp")
        no_else["body"]["statements"][0]["else"] = None
        no_else["unit_fingerprint"] = unit_fingerprint(no_else)
        with self.assertRaisesRegex(SharedSchemaError, "explicit else"):
            validate_unit(no_else)

        # Tampered unit fingerprint
        tampered = make_min_unit("rust")
        tampered["qualified_name"] = "sample::other"
        with self.assertRaisesRegex(SharedSchemaError, "unit_fingerprint"):
            validate_unit(tampered)

        # Missing profile provenance
        bundle = make_bundle(make_min_unit("cpp"))
        bundle["profiles"][0]["input_fingerprint"] = None
        with self.assertRaisesRegex(SharedSchemaError, "input_fingerprint"):
            validate_shared_input(bundle)

    def test_shared_report_and_legacy_version_compatibility(self):
        report = {
            "schema_version": SCHEMA_VERSION,
            "kind": REPORT_KIND,
            "semantics": SEMANTICS,
            "language": "rust",
            "status": "proved",
            "proof_scope": "full",
            "guarantee_level": "source-level-only",
            "source_to_model": {
                "language": "rust",
                "frontend": {"name": "rust-rustc-mir", "version": "1.0.0"},
                "status": "extracted",
                "trusted_extraction_assumptions": ["pinned rustc MIR extraction"],
            },
            "trusted_components": ["pinned rustc MIR extraction"],
            "external_assumptions": [],
            "progress": "no progress claim",
            "inputs_fingerprint": hex64("inputs"),
            "backend": {"preset": "dev"},
            "profiles": [
                {
                    "id": "rust-dev",
                    "status": "checked",
                    "reason": None,
                    "functions": [
                        {
                            "target_id": "rustc:" + hex64("f"),
                            "qualified_name": "sample::min_u32",
                            "annotation_status": "ready",
                            "outcome": "proved",
                            "evidence_stages": {
                                "source_to_model": {"status": "checked"},
                                "source_contract": {"status": "checked"},
                                "ir_to_rattle_mir": {"status": "checked"},
                            },
                        }
                    ],
                }
            ],
        }
        validate_shared_report(report)
        self.assertEqual(check_record_compatibility(report)["compatible"], True)

        # Existing versioned C++ records remain recognized
        self.assertTrue(check_record_compatibility({"kind": "verification-ir", "schema_version": 1})["compatible"])
        self.assertTrue(check_record_compatibility({"kind": "verification-ir", "schema_version": 6})["compatible"])
        self.assertTrue(check_record_compatibility({"kind": "checked-verification", "schema_version": 1})["compatible"])

        # Unknown version yields clear diagnostic
        with self.assertRaisesRegex(SharedSchemaError, "unsupported schema_version 99"):
            check_record_compatibility({"kind": "verification-ir", "schema_version": 99})
        with self.assertRaisesRegex(SharedSchemaError, "unsupported record kind"):
            check_record_compatibility({"kind": "unknown-format", "schema_version": 1})

        # Report missing independent evidence_stages is rejected
        bad_report = copy.deepcopy(report)
        del bad_report["profiles"][0]["functions"][0]["evidence_stages"]["source_to_model"]
        with self.assertRaisesRegex(SharedSchemaError, "evidence"):
            validate_shared_report(bad_report)


if __name__ == "__main__":
    unittest.main()
