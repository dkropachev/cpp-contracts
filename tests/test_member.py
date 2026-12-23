"""Real Clang regression tests for the borrowed member component."""
import copy
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.inventory import SourceContext
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.algebra import cell, code, expr, lit, seq, write
from cpp_contracts.lifetime.member import Summary, capture_members, lower_member


class MemberTests(unittest.TestCase):
    def capture(self, method, fields="unsigned long n; bool closed;", base=""):
        c = IRClang()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "sample.cc"
            path.write_text("struct Base {}; struct Object " + base + " { virtual ~Object() {} "
                            + fields + " " + method + " };")
            with c.parse(path, ["-std=gnu++23"]) as tu:
                self.assertEqual(tu.diagnostics(), [])
                owner = c.children(c.getTranslationUnitCursor(tu.handle))[-1]
                target, = [m for m in c.children(owner) if c.string(c.getCursorSpelling(m)) == 'probe']
                usr = c.string(c.getCursorUSR(target))
                return capture_members(c, tu, SourceContext(directory, (".",)), owner, [usr]), usr

    def test_getter_preserves_polymorphic_layout(self):
        group, usr = self.capture("unsigned long probe() const noexcept { return n; }")
        self.assertTrue(group["layout"]["virtual_destructor"])
        self.assertEqual(group["layout"]["size_bytes"], 24)
        result = lower_member(group, usr, reviewed_digest=digest(group))
        self.assertEqual(result["program"], code("finish", 1, cell(16), lit(0)))
        self.assertEqual(result["assumptions"], [])
        self.assertFalse(result["source_acceptance"])
        changed = copy.deepcopy(group)
        next(iter(changed["layout"]["fields"].values()))["offset"] = 0
        with self.assertRaisesRegex(IRError, "unreviewed"):
            lower_member(changed, usr, reviewed_digest=digest(group))

    def test_guarded_update_preserves_local_and_order(self):
        group, usr = self.capture("bool probe() noexcept { bool ok = !closed; if (ok) { ++n; } return ok; }")
        result = lower_member(group, usr, reviewed_digest=digest(group))
        self.assertEqual(result["program"], seq(
            write(4, expr("negate", cell(24))),
            code("branch", cell(4), write(16, expr("add", 2**64, cell(16), lit(1))), code("skip")),
            code("finish", 1, cell(4), lit(0))))

    def test_consumed_update_and_unknown_expression_are_rejected(self):
        for value in ("++n", "n + 1", "this->n"):
            with self.subTest(value=value), self.assertRaises(IRError):
                group, usr = self.capture("unsigned long probe() noexcept { return " + value + "; }")
                lower_member(group, usr, reviewed_digest=digest(group))

    def test_conditional_call_requires_explicit_matching_premise(self):
        group, usr = self.capture("void notify() noexcept; void probe() noexcept { --n; if (!n && closed) { notify(); } }")
        body = group["methods"][usr]["body"]
        call = body["children"][1]["children"][1]["children"][0]
        pin = digest(group)
        for summaries in ({}, {digest(call): Summary("observer", lit(1), "expression")}):
            with self.assertRaisesRegex(IRError, "unmodeled"):
                lower_member(group, usr, reviewed_digest=pin, summaries=summaries)
        rules = {digest(call): Summary("notify writes an abstract event", write(40, lit(1)), "statement")}
        result = lower_member(group, usr, reviewed_digest=pin, summaries=rules)
        self.assertEqual(result["program"][1], write(16, expr("subtract", 2**64, cell(16), lit(1))))
        self.assertEqual(result["program"][2][1][1][0], "select")
        self.assertEqual(result["assumptions"][0]["subtree_sha256"], digest(call))
        self.assertEqual(result["status"], "unproved")

    def test_unsupported_member_forms(self):
        for method in ("virtual void probe() noexcept {}", "static void probe() noexcept {}",
                       "void probe() {}", "void probe(int) noexcept {}",
                       "bool probe() noexcept { static bool f = false; return f; }",
                       "virtual void other(); void probe() noexcept { other(); }"):
            with self.subTest(method=method), self.assertRaises(IRError):
                self.capture(method)
        for fields in ("volatile unsigned long n;", "mutable unsigned long n;", "unsigned long n:3;"):
            with self.subTest(fields=fields), self.assertRaises(IRError):
                group, usr = self.capture("unsigned long probe() const noexcept { return n; }", fields)
                lower_member(group, usr, reviewed_digest=digest(group))
        with self.assertRaises(IRError):
            self.capture("void probe() noexcept {}", base=": Base")
