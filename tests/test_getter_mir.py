"""Independent translation and proof input checks on real getter definitions."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.inventory import SourceContext
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.getter_mir import capture_read, generate
from cpp_contracts.lifetime.member import capture_members


def capture(root, declaration="unsigned long read() const noexcept { return n; }"):
    path = root / "sample.cc"
    path.write_text("struct Counter { virtual ~Counter() {} unsigned long first; unsigned long n; "
                    + declaration + " };")
    clang = IRClang()
    context = SourceContext(root, (".",))
    with clang.parse(path, ["-std=gnu++23"]) as tu:
        if tu.diagnostics():
            raise AssertionError(tu.diagnostics())
        owner = clang.children(clang.getTranslationUnitCursor(tu.handle))[-1]
        method = clang.children(owner)[-1]
        read = capture_read(clang, tu, context, method)
        group = capture_members(clang, tu, context, owner, [read["usr"]])
    return group, read


class GetterMirTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.out = self.root / "project"

    def generate(self, group, read):
        return generate(group, read, reviewed_digest=digest(group), directory=self.out,
                        rattle_root=self.root / "rattle", antt_root=self.root / "antt")

    def test_full_frame_and_distinct_field(self):
        group, read = capture(self.root)
        manifest = self.generate(group, read)
        self.assertEqual(manifest.source_contracts, ("obligations.source_contract", "obligations.source_frame"))
        self.assertEqual(read["address"], 24)
        self.assertIn("index == 24u64", (self.out / "src/main.rt").read_text())
        self.assertIn("else { framed }", (self.out / "src/main.rt").read_text())
        self.assertIn("source value (m i) i", (self.out / "antt/src/Lib.antt").read_text())
        self.assertIn("(cell (literal 24))", (self.out / "specs/Lib.antt").read_text())
        data = json.loads((self.out / "specification/inputs/getter.json").read_text())
        self.assertEqual(digest(data), manifest.input_fingerprint)
        with self.assertRaises(FileExistsError):
            self.generate(group, read)

    def test_refuse_different_source_and_layout(self):
        group, read = capture(self.root)
        for key, value in (("id", "unknown"), ("owner", "other"), ("address", 16), ("source", {})):
            with self.subTest(key=key), self.assertRaises(IRError):
                self.generate(group, {**read, key: value})
        changed = deepcopy(read)
        changed["field"]["offset_bits"] = 64
        changed["address"] = 16
        with self.assertRaises(IRError):
            self.generate(group, changed)
        self.assertFalse(self.out.exists())

    def test_refuse_other_operations(self):
        for method in ("unsigned long read() const noexcept { return n + 1; }",
                       "unsigned long read() const noexcept { return first ? n : first; }",
                       "unsigned long read() noexcept { return n; }",
                       "virtual unsigned long read() const noexcept { return n; }",
                       "unsigned int read() const noexcept { return n; }"):
            with self.subTest(method=method), self.assertRaises(IRError):
                capture(self.root, method)
