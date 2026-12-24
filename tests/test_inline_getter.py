"""Inline a const scalar load through a reviewed subobject getter."""
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.inventory import SourceContext
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.algebra import cell, code, expr, lit
from cpp_contracts.lifetime.borrowed_capture import BorrowedCapture
from cpp_contracts.lifetime.member import InlineGetter, capture_members, lower_member


class InlineGetterTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        path = Path(directory.name) / "sample.cc"
        path.write_text("""
struct State {
    unsigned long other;
    bool active;
    explicit operator bool() const noexcept { return active; }
};
struct Owner {
    virtual ~Owner() {}
    State stored;
    bool probe() const noexcept { return bool(stored); }
};
""")
        c = IRClang()
        context = SourceContext(directory.name, (".",))
        with c.parse(path, ["-std=gnu++23"]) as tu:
            self.assertEqual(tu.diagnostics(), [])
            cap = BorrowedCapture(c, tu, context)
            state, owner = c.children(c.getTranslationUnitCursor(tu.handle))[-2:]
            method = c.children(owner)[-1]
            convert = c.children(state)[-1]
            self.usr = cap.usr(method)
            self.callee = cap.usr(convert)
            self.group = capture_members(c, tu, context, owner, [self.usr])
            cap.method(method)
            subobject = cap.method(convert)
            body = list(cap.bodies.values())[-1]
            field = body[1]["nodes"][-1]
            options = dict(receiver=subobject, path=[("field", field["referenced"]["usr"])],
                           bodies=[body], reviewed_digest=digest(cap.records),
                           reviewed_body_digests=[digest(body)], call_occurrences=[],
                           field_occurrences=[field["occurrence_id"]], scalar="bool")
            self.getter = InlineGetter(cap.records, cap.buffers, options)

    def lower(self):
        return lower_member(self.group, self.usr, reviewed_digest=digest(self.group),
                            getters={self.callee: self.getter})

    def test_composes_offsets_and_retains_definition(self):
        result = self.lower()
        read, = result["inline_reads"]
        self.assertEqual(read["offsets"], [8, 8])
        self.assertEqual(read["bodies"], self.getter.selection["reviewed_body_digests"])
        address = expr("add", 2**64, expr("add", 2**64, lit(8), lit(8)), lit(8))
        self.assertEqual(result["program"], code("finish", 1, cell(address), lit(0)))
        self.assertFalse(result["source_acceptance"])
        self.assertEqual(result["assumptions"], [])

    def test_different_enclosing_source(self):
        method = self.group["methods"][self.usr]
        method["source"]["source_slice"]["buffer_sha256"] = "unrelated"
        with self.assertRaisesRegex(IRError, "enclosing definition"):
            self.lower()

    def test_changed_body_layout_and_missing_definition(self):
        with self.assertRaisesRegex(IRError, "unmodeled"):
            lower_member(self.group, self.usr, reviewed_digest=digest(self.group))
        field = next(iter(self.group["layout"]["fields"].values()))
        field["offset"] = 0
        with self.assertRaisesRegex(IRError, "subobject"):
            self.lower()
        field["offset"] = 8
        self.getter.selection["bodies"][0][1]["nodes"][-1]["kind"] = "CallExpr"
        with self.assertRaisesRegex(IRError, "unreviewed"):
            self.lower()
