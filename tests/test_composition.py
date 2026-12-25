"""Input/freshness policy tests; these do not establish ABI composition."""

import copy
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

from cpp_contracts.executable.composition import CompositionError, LinkInput, capture_composition, revalidate
from cpp_contracts.executable.composition.capture import ROUTE
from cpp_contracts.executable.composition.elf import ELFError, inspect_elf


def elf_image(*, interpreter=None, needed=False, dynamic=False):
    """Minimal format stimulus, never a checked or executable program."""
    count = 1 + (interpreter is not None) + (dynamic or needed)
    data = bytearray(512)
    data[:16] = b"\x7fELF\x02\x01\x01" + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 3, 62, 1, 256, 64, 0, 0, 64, 56, count, 0, 0, 0)
    struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 0, 0, 0, 512, 512, 4096)
    slot = 120
    if interpreter is not None:
        value = interpreter.encode() + b"\0"
        data[300:300 + len(value)] = value
        struct.pack_into("<IIQQQQQQ", data, slot, 3, 4, 300, 300, 0, len(value), len(value), 1)
        slot += 56
    if dynamic or needed:
        entries = [(1, 99), (0, 0)] if needed else [(0x6FFFFFFB, 0x8000000), (0, 0)]
        for index, entry in enumerate(entries):
            struct.pack_into("<qQ", data, 360 + index * 16, *entry)
        struct.pack_into("<IIQQQQQQ", data, slot, 2, 4, 360, 360, 0, 32, 32, 8)
    return bytes(data)


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.rattle = self.root / "rattle-checkout"
        self.rattle.mkdir()
        self.model = self.rattle / "rattle/compiler/backend/link/specs/Link.antt"
        self.model.parent.mkdir(parents=True)
        self.model.write_text("-- test source-index stimulus, not a link theorem\n")
        for arguments in (["init", "-q"], ["add", "."],
                          ["-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                           "-c", "commit.gpgsign=false", "commit", "-qm", "test input"]):
            subprocess.run(["git", "-C", str(self.rattle), *arguments], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10)
        self.backend = self.root / "backend.json"
        self.backend.write_text(json.dumps({"kind": "synthetic-test-stimulus", "outcome": "proved"}))
        self.first = self.root / "first.object"
        self.second = self.root / "second.object"
        self.first.write_bytes(b"first input bytes")
        self.second.write_bytes(b"second input bytes")
        self.external = self.root / "external-model.antt"
        self.external.write_text("-- test model identity\n")
        self.exe = self.root / "program"
        self.exe.write_bytes(elf_image(dynamic=True))
        self.arguments = dict(backend_assessment=self.backend, rattle_root=self.rattle,
            ordered_link_inputs=[LinkInput(self.first, "rattle-object"), LinkInput(self.second, "rattle-runtime")],
            abi_configuration={"route": ROUTE, "target": "x86_64-linux", "calling_convention": "rattle-internal",
                               "word_bits": 64, "endianness": "little", "processor": "x86-64-v3"},
            external_models={"explicit-test-model": self.external}, executable=self.exe,
            requested_boundaries=["allocation", "system-calls"])

    def capture(self):
        return capture_composition(**self.arguments, directory=self.root / "assessment")

    def assert_stale(self, report):
        current = revalidate(report, **self.arguments)
        self.assertFalse(current["current"])
        self.assertIn(current["outcome"], ("unproved", "unsupported"))
        self.assertEqual(current["checked_composition_theorems"], [])

    def test_caller_proved_status_and_static_pie_do_not_certify_composition(self):
        report = self.capture()
        self.assertNotEqual(report["outcome"], "proved")
        self.assertEqual(report["checked_composition_theorems"], [])
        self.assertIn("CanLink", " ".join(report["obligation_gaps"]))
        self.assertTrue(report["elf_observations"]["entry_in_executable_segment"])
        self.assertFalse(any("dynamic loader" in s for s in report["unsupported"]))
        revalidated = revalidate(report, **self.arguments)
        self.assertTrue(revalidated["current"])
        self.assertEqual(revalidated["outcome"], report["outcome"])
        self.assertEqual(revalidated["unsupported"], report["unsupported"])
        report["outcome"] = "proved"
        forged = revalidate(report, **self.arguments)
        self.assertFalse(forged["current"])
        self.assertNotEqual(forged["outcome"], "proved")

    def test_order_and_repeated_link_inputs_are_bound(self):
        report = self.capture()
        self.arguments["ordered_link_inputs"].reverse()
        self.assert_stale(report)
        self.arguments["ordered_link_inputs"].reverse()
        self.arguments["ordered_link_inputs"].append(self.arguments["ordered_link_inputs"][0])
        self.assert_stale(report)

    def test_runtime_bytes_and_symlink_target_are_bound(self):
        link = self.root / "runtime.object"
        link.symlink_to(self.second)
        self.arguments["ordered_link_inputs"][1] = LinkInput(link, "rattle-runtime")
        report = self.capture()
        link.unlink()
        link.symlink_to(self.first)
        self.assert_stale(report)

    def test_runtime_model_and_new_source_are_bound(self):
        report = self.capture()
        self.model.write_text("-- changed selected runtime/model source\n")
        self.assert_stale(report)
        self.model.write_text("-- test source-index stimulus, not a link theorem\n")
        new = self.model.with_name("New.antt")
        new.write_text("-- newly introduced model source\n")
        self.assert_stale(report)

    def test_already_dirty_loader_and_limits_changes_invalidate_captures(self):
        for i, name in enumerate(("x86-model/x86-user/antt/X86User/Abi/Elf.antt",
                                  "rattle/compiler/base/specs/Item.antt",
                                  "rattle/compiler/limits/src/lib.rt")):
            with self.subTest(name=name):
                path = self.rattle / name
                path.parent.mkdir(parents=True)
                path.write_text("first observation")
                report = capture_composition(**self.arguments, directory=self.root / str(i))
                path.write_text("second observation")
                self.assert_stale(report)

    def test_backend_external_model_abi_and_binary_mutations_are_stale(self):
        for kind in ["backend", "external", "abi", "binary"]:
            with self.subTest(kind=kind):
                report = capture_composition(**self.arguments, directory=self.root / kind)
                if kind == "backend":
                    self.backend.write_text('{"outcome":"different"}')
                elif kind == "external":
                    self.external.write_text("-- different model\n")
                elif kind == "abi":
                    self.arguments["abi_configuration"]["processor"] = "different"
                else:
                    self.exe.write_bytes(self.exe.read_bytes() + b"changed")
                self.assert_stale(report)

    def test_foreign_and_unclassified_inputs_are_explicitly_unsupported(self):
        for index, role in enumerate(["foreign-object", "unclassified"]):
            self.arguments["ordered_link_inputs"] = [LinkInput(self.first, role)]
            report = capture_composition(**self.arguments, directory=self.root / str(index))
            self.assertEqual(report["outcome"], "unsupported")
            self.assertTrue(any("link input" in value for value in report["unsupported"]))

    def test_foreign_unwind_and_assembly_requests_cannot_be_assumptions(self):
        self.arguments["requested_boundaries"] = ["cpp-unwinding", "assembly", "foreign-code"]
        report = self.capture()
        self.assertEqual(report["outcome"], "unsupported")
        self.assertEqual(report["checked_composition_theorems"], [])
        self.assertTrue(any("no checked adapter" in value for value in report["unsupported"]))

    def test_interpreter_or_needed_library_exposes_external_boundary(self):
        for index, data in enumerate([elf_image(interpreter="/unexamined/loader"), elf_image(needed=True)]):
            self.exe.write_bytes(data)
            report = capture_composition(**self.arguments, directory=self.root / str(index))
            self.assertTrue(any("dynamic loader" in value for value in report["unsupported"]))

    def test_actual_python_elf_is_inspected_without_executing_it(self):
        self.arguments["executable"] = Path(sys.executable)
        report = self.capture()
        self.assertEqual(report["elf_observations"]["machine"], "x86-64")
        self.assertEqual(report["elf_observations"]["machine_code_or_loader_correspondence"], "unproved")

    def test_existing_output_unknown_boundary_and_missing_input_fail(self):
        self.capture()
        with self.assertRaises(FileExistsError):
            self.capture()
        self.arguments["requested_boundaries"] = ["unknown-interface"]
        with self.assertRaises(CompositionError):
            capture_composition(**self.arguments, directory=self.root / "unknown")
        self.arguments["requested_boundaries"] = []
        self.first.unlink()
        with self.assertRaises(FileNotFoundError):
            capture_composition(**self.arguments, directory=self.root / "missing")

    def test_report_does_not_alias_mutable_caller_configuration(self):
        original = copy.deepcopy(self.arguments["abi_configuration"])
        report = self.capture()
        self.arguments["abi_configuration"]["word_bits"] = 32
        self.assertEqual(report["inputs"]["abi_configuration"], original)
        self.assert_stale(report)

    def test_bad_elf_table_ranges_and_unsupported_encoding_are_rejected(self):
        for data in [b"short", bytes(64), elf_image()[:100]]:
            with self.assertRaises(ELFError):
                inspect_elf(data)
        value = bytearray(elf_image())
        value[5] = 2
        with self.assertRaises(ELFError):
            inspect_elf(value)
        value = bytearray(elf_image())
        struct.pack_into("<Q", value, 64 + 32, 4096)
        with self.assertRaises(ELFError):
            inspect_elf(value)


if __name__ == "__main__":
    unittest.main()
