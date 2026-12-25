"""Focused soundness, invalidation and boundary-propagation guard tests for #17.

These host tests verify refusal, invalidation and boundary preservation without
running heavy Rattle/Bazel builds or fabricating mathematical proof witnesses.
"""

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.executable.composition import (
    CompositionError, LinkInput, SelectedAbi, capture_composition, revalidate,
)
from cpp_contracts.executable.composition import checked_interfaces as checked
from cpp_contracts.executable.composition.application import _merge_views, application_inputs
from cpp_contracts.executable.composition.baseline import inspect_baseline
from cpp_contracts.executable.composition.calls import materialize_closed_calls
from cpp_contracts.executable.composition.capture import RATTLE_REVISION, ROUTE, _implementation
from cpp_contracts.executable.composition.evidence import (
    MODEL_THEOREMS, _COMPOSED_CONDITIONAL_EDGES, _COMPOSED_SCOPE, _GLOBAL_GUARD,
    _backend_conditions, _inventory_current, _kernel_invocation, _kernel_run,
    _parse_kernel_log, revalidate_composed,
)
from cpp_contracts.executable.composition.interfaces import (
    object_boundary_matrix, revalidate_interface_composition,
)
from cpp_contracts.executable.composition.layout import Layout
from cpp_contracts.executable.composition.literal import (
    LINK_OBLIGATIONS, _LITERAL_SCOPE, revalidate_literal_composition,
)
from cpp_contracts.executable.composition.rto import Refusal, reify_object
from cpp_contracts.executable.composition.selected import (
    prepare_selected_composition, revalidate_selected, selected_signatures,
)
from cpp_contracts.executable.composition.trace import check_baseline_trace
from tests.test_composition import elf_image
from tests.test_composition_interfaces import objects_fixture, small_object_bytes
from tests.test_composition_selected import load_stimulus


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _elf_with_dynamic_tag(tag, value=0x100):
    data = bytearray(512)
    data[:16] = b"\x7fELF\x02\x01\x01" + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 3, 62, 1, 256, 64, 0, 0, 64, 56, 2, 0, 0, 0)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, 0, 0, 512, 512, 4096)
    struct.pack_into("<qQ", data, 360, tag, value)
    struct.pack_into("<qQ", data, 376, 0, 0)
    struct.pack_into("<IIQQQQQQ", data, 120, 2, 4, 360, 360, 0, 32, 32, 8)
    return bytes(data)


class CaptureGuardTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.rattle = self.root / "rattle-checkout"
        self.rattle.mkdir()
        self.model = self.rattle / "rattle/compiler/backend/link/specs/Link.antt"
        self.model.parent.mkdir(parents=True)
        self.model.write_text("-- model stimulus\n")
        for argv in (["init", "-q"], ["add", "."],
                     ["-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                      "-c", "commit.gpgsign=false", "commit", "-qm", "init"]):
            subprocess.run(["git", "-C", str(self.rattle), *argv], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10)
        self.revision = subprocess.check_output(
            ["git", "-C", str(self.rattle), "rev-parse", "HEAD"], text=True).strip()
        self.backend = self.root / "backend.json"
        self.backend.write_text(json.dumps({"outcome": "unproved"}))
        self.obj = self.root / "prog.rto"
        self.rt = self.root / "rt.rto"
        self.obj.write_bytes(b"obj")
        self.rt.write_bytes(b"rt")
        self.exe = self.root / "prog.elf"
        self.exe.write_bytes(load_stimulus())
        self.arguments = dict(
            backend_assessment=self.backend,
            rattle_root=self.rattle,
            ordered_link_inputs=[LinkInput(self.obj, "rattle-object"), LinkInput(self.rt, "rattle-runtime")],
            abi_configuration={"route": ROUTE, "target": "x86_64-linux", "calling_convention": "rattle-internal",
                               "word_bits": 64, "endianness": "little", "processor": "x86-64-v3"},
            external_models={},
            executable=self.exe,
            requested_boundaries=["allocation", "system-calls"],
        )

    def test_implementation_fingerprint_binds_owned_antt_models(self):
        impl = _implementation()
        self.assertIn("model/Lib.antt", impl)
        self.assertIn("model/Baseline.antt", impl)

    def test_revalidate_preserves_unsupported_and_refuses_tampered_reports(self):
        with patch("cpp_contracts.executable.composition.capture.RATTLE_REVISION", self.revision):
            closed = capture_composition(**self.arguments, directory=self.root / "closed")
            self.assertEqual(closed["outcome"], "unproved")
            self.assertEqual(closed["unsupported"], [])
            current = revalidate(closed, **self.arguments)
            self.assertTrue(current["current"])
            self.assertEqual(current["outcome"], "unproved")
            self.assertEqual(current["unsupported"], [])

            args_unsupported = dict(self.arguments, requested_boundaries=["cpp-unwinding"])
            unsup = capture_composition(**args_unsupported, directory=self.root / "unsup")
            self.assertEqual(unsup["outcome"], "unsupported")
            rechecked = revalidate(unsup, **args_unsupported)
            self.assertTrue(rechecked["current"])
            self.assertEqual(rechecked["outcome"], "unsupported")
            self.assertEqual(rechecked["unsupported"], unsup["unsupported"])

            for mutate in (
                lambda r: r.update(outcome="proved"),
                lambda r: r.update(outcome="unproved"),
                lambda r: r.update(unsupported=[]),
                lambda r: r.update(checked_composition_theorems=["CanLink"]),
                lambda r: r["obligation_gaps"].pop(),
                lambda r: r["assumptions"].update(foreign_boundary="supported"),
                lambda r: r.update(route="other"),
                lambda r: r.update(progress="terminates"),
            ):
                tampered = deepcopy(unsup)
                mutate(tampered)
                result = revalidate(tampered, **args_unsupported)
                self.assertFalse(result["current"])
                self.assertEqual(result["outcome"], "unsupported")
                self.assertEqual(result["checked_composition_theorems"], [])

    def test_empty_link_inputs_float_abi_and_dynamic_hooks_are_unsupported(self):
        with patch("cpp_contracts.executable.composition.capture.RATTLE_REVISION", self.revision):
            empty = capture_composition(**dict(self.arguments, ordered_link_inputs=[]),
                                        directory=self.root / "empty")
            self.assertEqual(empty["outcome"], "unsupported")
            self.assertTrue(any("empty" in msg for msg in empty["unsupported"]))

            float_abi = deepcopy(self.arguments["abi_configuration"])
            float_abi["word_bits"] = 64.0
            abi_report = capture_composition(**dict(self.arguments, abi_configuration=float_abi),
                                             directory=self.root / "float-abi")
            self.assertEqual(abi_report["outcome"], "unsupported")
            self.assertTrue(any("ABI configuration" in msg for msg in abi_report["unsupported"]))

            for tag in (12, 13, 15, 25, 26, 29, 32, 0x7FFFFFFD, 0x7FFFFFFF):
                self.exe.write_bytes(_elf_with_dynamic_tag(tag))
                report = capture_composition(**self.arguments, directory=self.root / f"tag-{tag}")
                self.assertEqual(report["outcome"], "unsupported")
                self.assertTrue(any("dynamic loader" in msg for msg in report["unsupported"]))

    def test_deleted_input_or_rattle_symlink_swap_invalidates_cleanly(self):
        with patch("cpp_contracts.executable.composition.capture.RATTLE_REVISION", self.revision):
            report = capture_composition(**self.arguments, directory=self.root / "capture")
            self.obj.unlink()
            res = revalidate(report, **self.arguments)
            self.assertFalse(res["current"])
            self.assertEqual(res["outcome"], "unproved")

            self.obj.write_bytes(b"obj")
            self.assertTrue(revalidate(report, **self.arguments)["current"])
            self.model.unlink()
            self.assertFalse(revalidate(report, **self.arguments)["current"])

            # Switching rattle_root through a symlink must invalidate capture.
            self.model.write_text("-- model stimulus\n")
            sym_rattle = self.root / "rattle-link"
            sym_rattle.symlink_to(self.rattle)
            self.assertFalse(revalidate(report, **dict(self.arguments, rattle_root=sym_rattle))["current"])

        with self.assertRaises(CompositionError):
            revalidate("not-a-dict", **self.arguments)


class SelectedEvidenceLiteralGuardTests(unittest.TestCase):
    def test_selected_abi_rejects_float_bool_and_non_str(self):
        for kw in ({"word_bits": 64.0}, {"word_bits": True}, {"stack_pointer_mod_16": 8.0},
                   {"stack_pointer_mod_16": False}, {"target": 64}):
            with self.subTest(kw=kw), self.assertRaises(CompositionError):
                SelectedAbi(**kw)

    def test_selected_signatures_reject_hidden_unit_generic_or_asm(self):
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp)
            for rel, body in (("leaf/src/lib.rt", "pub fn verified(p0: u32) -> u32 { p0 }\n"),
                              ("bridge/src/lib.rt", "pub fn forward(p0: u32) -> u32 { leaf::verified(p0) }\n"),
                              ("src/main.rt", "fn main() -> u8 { 0u8 }\n")):
                p = project / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body)
            self.assertEqual(set(selected_signatures(project)), {"leaf", "bridge", "main"})
            for bad in (
                "pub fn verified(p0: u32) -> u32 { p0 }\nfn hidden() {}\n",
                "pub fn verified(p0: u32) -> u32 { p0 }\nfn hidden<T>(x: T) -> u32 { 0 }\n",
                "pub fn verified(p0: u32) -> u32 { asm!(\"nop\"); p0 }\n",
                "#[no_mangle]\npub fn verified(p0: u32) -> u32 { p0 }\n",
                "#[export_name = \"x\"]\npub fn verified(p0: u32) -> u32 { p0 }\n",
            ):
                (project / "leaf/src/lib.rt").write_text(bad)
                with self.subTest(bad=bad), self.assertRaises(CompositionError):
                    selected_signatures(project)

    def test_kernel_log_and_invocation_hardening(self):
        base = ("kernel: new\n1 module checked; ok\n"
                "kernel: proved\n1 module checked; ok\nchecked: done\n"
                '"selected.term" : T\n'
                "-- it rests on 1 other items; items that took an answer from native code: 0; axioms: none\n"
                "passed\n")
        self.assertEqual(_parse_kernel_log(base, ("selected.term",), exit_code=0, cache_count=1)["whole_exit_code"], 0)
        for bad_kwargs in (dict(exit_code=False, cache_count=1), dict(exit_code=True, cache_count=1),
                           dict(exit_code=0, cache_count=0)):
            with self.assertRaises(CompositionError):
                _parse_kernel_log(base, ("selected.term",), **bad_kwargs)
        for bad_log in (
            base.replace("1 module checked; ok", "1 module checked; 1 proof limited", 1),
            base.replace("1 module checked; ok", "1 module checked; ok, but for the proofs named below", 1),
            base.replace("checked: done", "  not checked: deferred\nchecked: done"),
        ):
            with self.assertRaises(CompositionError):
                _parse_kernel_log(bad_log, ("selected.term",), exit_code=0, cache_count=1)

        valid = ["/usr/local/bin/antt-core", "--kernel", "both", "--allow-native-ext", "nat",
                 "--show", "selected.term", "/cache"]
        self.assertTrue(_kernel_invocation(valid, ("selected.term",), "nat"))
        for bad in (
            valid + ["--show"],
            ["/usr/local/bin/antt-core", "--kernel", "both", "--show", "selected.term", "--allow-native-ext"],
            valid + ["--allow-native-ext=nat,list"],
            valid + ["--show=extra"],
            valid + ["--logic-axiom=foo"],
            valid + ["--trust"],
        ):
            self.assertFalse(_kernel_invocation(bad, ("selected.term",), "nat"))

    def test_inventory_current_rejects_missing_dir_and_broken_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            missing = root / "gone"
            inv = root / "inv.json"
            inv.write_text(json.dumps({str(missing): {}}))
            with self.assertRaises(CompositionError):
                _inventory_current(inv)

            cache = root / "cache"
            cache.mkdir()
            (cache / "broken.oantt").symlink_to(root / "does-not-exist")
            inv.write_text(json.dumps({str(cache): {}}))
            with self.assertRaises(CompositionError):
                _inventory_current(inv)

    def test_kernel_run_rejects_truthy_nonbool_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            cache = run / "cache"
            cache.mkdir()
            (cache / "a.oantt").write_text("data")
            entry = {"a.oantt": {"sha256": _digest(b"data"), "bytes": 4}}
            (run / "inv-before.json").write_text(json.dumps({str(cache): entry}))
            (run / "inv-after.json").write_text(json.dumps({str(cache): entry}))
            log = run / "k.log"
            log.write_text(
                "kernel: new\n1 module checked; ok\nkernel: proved\n1 module checked; ok\nchecked: ok\n"
                '"r" : T\n-- it rests on 0 other items; items that took an answer from native code: 0; axioms: none\n'
                + _GLOBAL_GUARD + "\n"
            )
            state = {
                "unchanged": "false",
                "kernel_check": {
                    "command": ["/usr/local/bin/antt-core", "--kernel", "both",
                                "--allow-native-ext", "nat,list,char,string", "--show", "r", str(cache)],
                    "log": str(log),
                    "log_sha256": _digest(log.read_bytes()),
                    "exit_code": 1,
                },
            }
            (run / "status.json").write_text(json.dumps(state))
            with self.assertRaises(CompositionError):
                _kernel_run(run, ("r",), "inv")

    def test_revalidate_selected_composed_and_literal_refuse_tampering(self):
        for fn in (revalidate_selected, revalidate_literal_composition, revalidate_interface_composition):
            with self.assertRaises(CompositionError):
                fn("not-a-dict") if fn is revalidate_interface_composition else fn(
                    "not-a-dict", positive_run=".", kernel_audit=".", rattle_root=".",
                    **({"expected_result": 42} if fn is revalidate_literal_composition else {}))
        with self.assertRaises(CompositionError):
            checked.revalidate_checked_interface_composition("not-a-dict", bridge_plan=".", bridge_run=".")
        with self.assertRaises(CompositionError):
            revalidate_composed("not-a-dict", call_kernel_run=".", model_kernel_run=".",
                                source_operand_report=".", source_tools=None)

        lit = {
            "kind": "selected-literal-composition-goals", "schema_version": 1,
            "outcome": "proved", "checked_roots": [], "proof_jobs_run": False,
            "scope": _LITERAL_SCOPE, "obligation_gaps": dict(LINK_OBLIGATIONS),
        }
        with patch("cpp_contracts.executable.composition.literal._snapshot") as snap:
            res = revalidate_literal_composition(lit, positive_run=".", kernel_audit=".",
                                                 rattle_root=".", expected_result=42)
            self.assertFalse(res["current"])
            self.assertEqual(snap.call_count, 0)

        composed = {
            "kind": "selected-conditional-ABI-composition", "schema_version": 1,
            "outcome": "unproved", "applicability": "conditional",
            "checked_model_theorems": list(MODEL_THEOREMS),
            "scoped_composition": _COMPOSED_SCOPE,
            "conditional_edges": list(_COMPOSED_CONDITIONAL_EDGES),
            "components": {},
            "inputs": {"artifacts": {"calls.mir": {}, "calls": {}}},
            "backend_conditions": {"CanLink": "proved"},
        }
        with patch("cpp_contracts.executable.composition.evidence.revalidate_selected",
                   return_value={"current": True}), \
             patch("cpp_contracts.executable.composition.evidence._components") as comp:
            res = revalidate_composed(composed, call_kernel_run=".", model_kernel_run=".",
                                      source_operand_report=".", source_tools=None)
            self.assertFalse(res["current"])
            self.assertEqual(comp.call_count, 0)

        # Also verify non-composed report is rejected without calling _components
        uncomposed = deepcopy(composed)
        del uncomposed["components"]
        with patch("cpp_contracts.executable.composition.evidence._components") as comp:
            res = revalidate_composed(uncomposed, call_kernel_run=".", model_kernel_run=".",
                                      source_operand_report=".", source_tools=None)
            self.assertFalse(res["current"])
            self.assertEqual(comp.call_count, 0)

    def test_selected_verdict_equals_flags_overlap_and_boundary_tampering(self):
        from tests.test_composition_selected import SelectedCompositionTests
        fixture = SelectedCompositionTests()
        fixture.setUp()
        try:
            report = fixture.prepare()
            # Overlap with rattle_root must be refused before creating files inside it.
            with self.assertRaisesRegex(CompositionError, "overlaps"):
                prepare_selected_composition(**fixture.arguments, directory=fixture.models / "overlap")
            # Tampering with boundaries, outcome, or conditional_edges must fail revalidation.
            for mutate in (
                lambda r: r.update(outcome="proved"),
                lambda r: r.update(applicability="unconditional"),
                lambda r: r["boundaries"].update({"cpp-unwinding": "supported"}),
                lambda r: r["conditional_edges"].pop(),
                lambda r: r.update(checked_model_theorems=["fabricated"]),
            ):
                tampered = deepcopy(report)
                mutate(tampered)
                res = revalidate_selected(tampered, **fixture.arguments)
                self.assertFalse(res["current"])
                self.assertEqual(res["outcome"], "unproved")
            # Flag with `=` syntax in verdict arguments must be refused.
            actions_path = fixture.run / "actions.json"
            status_path = fixture.run / "status.json"
            for flag in ("--unproved-module=leaf", "--axiom=foo", "--allow-axioms=ac", "--fallback"):
                actions = json.loads(actions_path.read_text())
                status = json.loads(status_path.read_text())
                original_args = list(actions["actions"][0]["arguments"])
                actions["actions"][0]["arguments"] = original_args + [flag]
                status["selected_verdict_action"]["arguments"] = original_args + [flag]
                actions_path.write_text(json.dumps(actions))
                status_path.write_text(json.dumps(status))
                with self.subTest(flag=flag), self.assertRaisesRegex(CompositionError, "unchecked internal boundary"):
                    prepare_selected_composition(**fixture.arguments, directory=fixture.root / f"bad-{flag}")
                actions["actions"][0]["arguments"] = original_args
                status["selected_verdict_action"]["arguments"] = original_args
                actions_path.write_text(json.dumps(actions))
                status_path.write_text(json.dumps(status))
        finally:
            fixture.doCleanups()


class RtoLayoutBoundaryAndCallsGuardTests(unittest.TestCase):
    def test_rto_rejects_directory_and_non_ascii_compiler_hash(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaises(Refusal):
                reify_object(root)
            bad = root / "bad.rto"
            data = small_object_bytes().replace(b"rattle synthetic object\n", b"rattle \xff\xfe object\n", 1)
            bad.write_bytes(data)
            with self.assertRaises(Refusal):
                reify_object(bad)

    def test_layout_rejects_negative_bool_overlapping_pointers_and_bad_relocs(self):
        for contents in (
            {"kind": "Variable", "bytes": bytes(16), "align": True, "pointers": []},
            {"kind": "Variable", "bytes": bytes(16), "align": 8, "pointers": [{"offset": -1, "addend": 0}]},
            {"kind": "Variable", "bytes": bytes(16), "align": 8, "pointers": [{"offset": 0, "addend": -1}]},
            {"kind": "Variable", "bytes": bytes(16), "align": 8,
             "pointers": [{"offset": 0, "addend": 0}, {"offset": 4, "addend": 0}]},
            {"kind": "Zeroed", "size": -1, "align": 8},
        ):
            with self.subTest(contents=contents), self.assertRaises(Refusal):
                Layout().add(("Static", 9), b"s", contents)

        for reloc in (
            {"offset": -1, "field": ["Near"]},
            {"offset": 3, "field": ["Near"]},
            {"offset": 0, "field": ["Address"]},
        ):
            with self.subTest(reloc=reloc), self.assertRaises(Refusal):
                Layout().add(("Function", 5), b"f", {"kind": "Code", "bytes": bytes(6), "relocations": [reloc]})

    def test_object_boundary_matrix_rejects_undeclared_targets_and_conflicting_unresolved_imports(self):
        # Undeclared Function target (even though leaf defines Function 3 globally, calls didn't import it)
        models = objects_fixture()
        models["calls"]["object"]["definitions"][0]["contents"]["bytes"] = [0xe8, 0, 0, 0, 0]
        models["calls"]["object"]["definitions"][0]["contents"]["relocations"] = [
            {"offset": 1, "field": ["Near"], "target": ["Function", 3]}]
        with self.assertRaisesRegex(CompositionError, "undeclared target"):
            object_boundary_matrix(models)

        # Duplicate import within same object
        models = objects_fixture()
        models["leaf"]["object"]["imports"].append(deepcopy(models["leaf"]["object"]["imports"][0]))
        with self.assertRaisesRegex(CompositionError, "duplicate import"):
            object_boundary_matrix(models)

        # Conflicting declarations for the same unresolved external symbol across two objects
        models = objects_fixture()
        conflict = deepcopy(models["leaf"]["object"]["imports"][0])
        conflict["interface"] = [99]
        models["bridge"]["object"]["imports"].append(conflict)
        with self.assertRaisesRegex(CompositionError, "conflicting declarations"):
            object_boundary_matrix(models)

    def test_materialize_closed_calls_rejects_symlink_and_overlap(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "source"
            (src / "src").mkdir(parents=True)
            (src / "specs").mkdir()
            (src / "proofs").mkdir()
            outside = root / "outside.rt"
            main_rt = (
                '#![' + 'targets("x86_64-linux")]\n\n#[total]\n'
                'pub fn verified(p0: u32) -> u32\n    ensures { result ≡ specs.source p0 }\n'
                '{ p0.wrapping_add(1u32) }\n\n#[total]\nfn main() -> u8\n'
                '    ensures { result ≡ specs.entry_status }\n{ verified(41u32) as u8 }\n'
            )
            outside.write_text(main_rt)
            (src / "src/main.rt").symlink_to(outside)
            files = {
                "specs/Lib.antt": b"from Rattle.checked.specs use source\nentry_status = (source 41) % 256\n",
                "specs/Scalar.antt": b"-- scalar\n",
                "proofs/Lib.antt": b"-- proofs\n",
                "MODULE.bazel": b'module(name = "m")\n',
            }
            for rel, data in files.items():
                (src / rel).write_bytes(data)
            hashes = {rel: _digest(data) for rel, data in files.items()}
            hashes["src/main.rt"] = _digest(main_rt.encode())
            (src / "result.json").write_text(json.dumps({"generated_inputs": hashes}))
            (src / "manifest.json").write_text(json.dumps({"semantics": "cpp-contracts.scalar-cpp23.v1"}))

            with self.assertRaisesRegex(CompositionError, "indirect"):
                materialize_closed_calls(src, root / "out")

            with self.assertRaisesRegex(CompositionError, "outside"):
                materialize_closed_calls(src, src / "inside")

    def test_baseline_trace_rejects_symlink_binary_and_overlap(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proj = root / "proj"
            objs = root / "objs"
            rattle = root / "ws/rattle"
            x86 = root / "ws/x86-model"
            for d in (proj, objs, rattle, x86):
                d.mkdir(parents=True)
            real_bin = root / "real.elf"
            real_bin.write_bytes(b"elf")
            sym_bin = root / "sym.elf"
            sym_bin.symlink_to(real_bin)

            class _Tools:
                rattle_root = rattle
                antt_root = root

            with self.assertRaisesRegex(Refusal, "non-symlink"):
                check_baseline_trace(proj, objs, sym_bin, _Tools(), root / "out")
            with self.assertRaisesRegex(Refusal, "overlaps"):
                check_baseline_trace(proj, objs, real_bin, _Tools(), proj / "sub")


class CheckedInterfacesAndApplicationGuardTests(unittest.TestCase):
    def test_source_views_reject_traversal_and_deleted_host_logical_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = root / "source-identities.json"
            manifest.write_text("{}")
            plan = {"source_identities": {"file": str(manifest)}}

            def make_views(logical, resolved):
                item = {"resolved_path": resolved, "sha256": "a" * 64, "bytes": 1}
                expected = {logical: item}
                for i in range(9985):
                    p = f"/opt/rattle/_synthetic_guard/{i}"
                    expected[p] = {"resolved_path": p, "sha256": "b" * 64, "bytes": 1}
                views = {p: {"logical": it, "canonical": it,
                             "logical_matches": True, "canonical_matches": True}
                         for p, it in expected.items()}
                return expected, views

            for logical, resolved in (
                ("/opt/rattle/../tmp/escaped.rt", "/opt/rattle/../tmp/escaped.rt"),
                (str(root / "deleted-host-link.rt"), "/opt/rattle/_synthetic_guard/target.rt"),
            ):
                expected, views = make_views(logical, resolved)

                def reader(path, exp=expected, vw=views):
                    return {"files": exp} if Path(path).name == "source-identities.json" else vw

                with self.subTest(logical=logical), \
                     patch.object(checked, "_read", side_effect=reader), \
                     self.assertRaises(CompositionError):
                    checked._source_views_current(plan, root)

    def test_merge_views_rejects_empty_module_audit(self):
        empty = dict(all_views_retained=True, conflicts=[], missing_imports=[], part_views=[],
                     whole_modules={}, reader_files=0)
        with self.assertRaises(CompositionError):
            _merge_views(empty, {}, {}, {})

    def test_application_inputs_rejects_relaxed_kernel_command(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            corefile = root / "Program.core.antt"
            corefile.write_text("-- core\n")
            inv_file = root / "inv.json"
            inv_file.write_text("{}")
            audit_file = root / "audit.json"
            audit_file.write_text("{}")
            roots = [f"Own17Program.r{i}" for i in range(13)]
            bad_cmd = ["/usr/local/bin/antt-core", "--kernel", "both", "--allow-axioms=Prim.Axiom.ac",
                       "--allow-native-ext", "nat,char,string"]
            for r in roots:
                bad_cmd += ["--show", r]
            bad_cmd += [f"/cache/{i}" for i in range(41)] + [str(corefile)]
            plan = {
                "core_sha256": "6db1113308bc074a14faa4c76b09117190e138f28c86223f8a1f6a72a5c7c891",
                "resources": {"image": "sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d"},
                "original_context": {"crates": 16},
                "requested_roots": roots,
                "candidate_corefile": {"file": str(corefile), "sha256": _digest(corefile.read_bytes()),
                                       "bytes": corefile.stat().st_size},
                "kernel_cache_inventory": {"file": str(inv_file), "sha256": _digest(inv_file.read_bytes()),
                                           "bytes": inv_file.stat().st_size},
                "item_import_audit": {"file": str(audit_file), "sha256": _digest(audit_file.read_bytes()),
                                      "bytes": audit_file.stat().st_size},
                "kernel": {
                    "inputs_existing_exact_producer_order": [f"/cache/{i}" for i in range(41)],
                    "command": bad_cmd,
                },
            }
            plan_path = root / "plan.json"
            plan_path.write_text(json.dumps(plan))
            pin = _digest(plan_path.read_bytes())
            with self.assertRaisesRegex(CompositionError, "kernel invocation"):
                application_inputs((plan_path, pin), (plan_path, pin), (plan_path, pin))


if __name__ == "__main__":
    unittest.main()
