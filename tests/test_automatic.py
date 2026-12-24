"""Source-bound automatic receiver and cleanup regressions with real Clang."""
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.inventory import SourceContext
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.algebra import cell, code, expr, lit, seq, write
from cpp_contracts.lifetime.automatic import capture_automatic_getter, lower_automatic_getter
from cpp_contracts.lifetime.automatic_trace import capture_automatic_trace, capture_thread_slot
from cpp_contracts.lifetime.member import Summary


class AutomaticTests(unittest.TestCase):
    def capture(self, body="T t; return t.get();", field="unsigned long n = 7;",
                ctor="T() noexcept {}", cleanup="", getter="return n;", *, helper="", guarded=False):
        c = IRClang()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "probe.cc"
            path.write_text(f"""void fail();
struct Extra {{}};
struct T {{
    {field}
    {ctor}
    {helper}
    virtual ~T() {{ {cleanup} }}
    unsigned long get() const noexcept {{ {getter} }}
}};
unsigned long caller() noexcept {{ {body} }}""")
            with c.parse(path, ["-std=gnu++23"]) as tu:
                self.assertEqual(tu.diagnostics(), [])
                caller = c.children(c.getTranslationUnitCursor(tu.handle))[-1]
                return capture_automatic_getter(c, tu, SourceContext(directory, (".",)), caller,
                                                guarded_cleanup=guarded)

    guard = 'do { if (!(!n && "outstanding")) {{ fail(); }} } while (0); check();'
    helper = "void check() const noexcept {}"

    def test_complete_object_zero_guard(self):
        scope = self.capture(field="unsigned long n = 0;", cleanup=self.guard, helper=self.helper, guarded=True)
        pin = digest(scope)
        result = lower_automatic_getter(scope, reviewed_digest=pin)
        self.assertEqual(result["assumptions"], [])
        self.assertFalse(result["source_acceptance"])
        self.assertTrue(scope["guarded_cleanup"]["destructor_id"].startswith("clang:"))
        self.assertEqual(result["destroy"], seq(write(4, lit(3)), code("require", expr("negate", cell(16))),
                                               write(5, lit(0)), write(4, lit(4)), write(7, lit(0))))
        key = digest(dict(declaration=scope["destructor"], role="destructor-body"))
        with self.assertRaisesRegex(IRError, "ambiguous"):
            lower_automatic_getter(scope, reviewed_digest=pin,
                                   summaries={key: Summary("skip", code("skip"), "destructor-body")})
        scope["guarded_cleanup"]["definition"]["body"]["children"].append({"kind": "NullStmt"})
        with self.assertRaisesRegex(IRError, "unreviewed"):
            lower_automatic_getter(scope, reviewed_digest=pin)
        with self.assertRaisesRegex(IRError, "empty cleanup helper"):
            lower_automatic_getter(scope, reviewed_digest=digest(scope))

    def test_reject_uncovered_destructor_effects(self):
        variants = [
            (self.guard.replace("!n", "n"), self.helper),
            (self.guard.replace("!n", "!++n"), self.helper),
            (self.guard.replace("&&", "||"), self.helper),
            (self.guard.replace('"outstanding"', "n == 1"), self.helper),
            (self.guard.replace("while (0)", "while (1)"), self.helper),
            (self.guard.replace("} } while", "} else ++n; } while"), self.helper),
            (self.guard + " ++n;", self.helper),
            (self.guard, "virtual " + self.helper),
            (self.guard, "void check() const noexcept { fail(); }"),
            (self.guard, "void check() const noexcept;"),
        ]
        for cleanup, helper in variants:
            with self.subTest(cleanup=cleanup, helper=helper), self.assertRaises(IRError):
                scope = self.capture(cleanup=cleanup, helper=helper, guarded=True)
                lower_automatic_getter(scope, reviewed_digest=digest(scope))

    def test_return_saved_before_cleanup(self):
        scope = self.capture()
        result = lower_automatic_getter(scope, reviewed_digest=digest(scope))
        construct = seq(write(7, lit(1)), write(4, lit(1)), write(5, lit(0)), write(6, expr("input", 0)),
                        write(16, lit(7)), write(5, lit(1)), write(4, lit(2)))
        getter = code("finish", 1, cell(16), lit(0))
        destroy = seq(write(4, lit(3)), write(5, lit(0)), write(4, lit(4)), write(7, lit(0)))
        self.assertEqual(result["program"], seq(construct, code("cleanup", getter, destroy)))
        self.assertFalse(result["source_acceptance"])
        self.assertEqual(result["assumptions"], [])
        with self.assertRaisesRegex(IRError, "unreviewed"):
            lower_automatic_getter(scope, reviewed_digest=digest(scope["receiver"]))

    def test_reject_nonlocal_or_intervening_effects(self):
        for body in ("static T t; return t.get();", "thread_local T t; return t.get();",
                     "T t; T& r = t; return r.get();", "T t; t.n++; return t.get();",
                     "T t; return T().get();", "T t; return t.get() + 1;"):
            with self.subTest(body=body), self.assertRaises(IRError):
                self.capture(body=body)

    def test_reject_unproved_initializers_and_getter_effects(self):
        for options in (dict(field="unsigned long n;"), dict(field="unsigned long n = 7; bool b;"),
                        dict(ctor="T() noexcept : n(3) {}"), dict(ctor="T() noexcept { ++n; }"),
                        dict(getter="return n + 1;"), dict(field="volatile unsigned long n = 7;")):
            with self.subTest(options=options), self.assertRaises(IRError):
                scope = self.capture(**options)
                lower_automatic_getter(scope, reviewed_digest=digest(scope))

    def test_record_effect_order_and_missing_cleanup(self):
        scope = self.capture(field="unsigned long n = 7; Extra a; Extra b;", cleanup="n = 0;")
        _, a, b = scope["fields"]
        rules = {}
        for index, (item, role) in enumerate(((a, "construct-field"), (b, "construct-field"),
                                              (scope["destructor"], "destructor-body"),
                                              (b, "destroy-field"), (a, "destroy-field"))):
            with self.assertRaisesRegex(IRError, "unmodeled " + role):
                lower_automatic_getter(scope, reviewed_digest=digest(scope), summaries=rules)
            key = digest(dict(declaration=item, role=role))
            rules[key] = Summary(str(index), code("skip"), role)
        result = lower_automatic_getter(scope, reviewed_digest=digest(scope), summaries=rules)
        self.assertEqual([i["description"] for i in result["assumptions"]], list("01234"))
        self.assertEqual(result["status"], "unproved")


class TraceTests(unittest.TestCase):
    def capture(self, body="T t; auto a = t.get(); t.tick(); const auto b = t.get(); return a + b;",
                method="void tick() noexcept { ++n; }", *, slot="static thread_local unsigned id;",
                address="&id", read="*ptr()", tls=False):
        c = IRClang()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "probe.cc"
            path.write_text(f"""unsigned other;
inline unsigned* ptr() noexcept {{ {slot} return {address}; }}
inline unsigned reader() noexcept {{ return {read}; }}
struct T {{
    unsigned n = 0;
    T() noexcept {{}}
    virtual ~T() {{}}
    unsigned get() const noexcept {{ return n; }}
    {method}
}};
unsigned caller() noexcept {{ {body} }}""")
            with c.parse(path, ["-std=gnu++23"]) as tu:
                self.assertEqual(tu.diagnostics(), [])
                ctx = SourceContext(directory, (".",))
                *_, reader, _, caller = c.children(c.getTranslationUnitCursor(tu.handle))
                if tls:
                    return capture_thread_slot(c, tu, ctx, reader)
                block, = c.children(caller)
                local, = c.children(c.children(block)[0])
                return capture_automatic_trace(c, tu, ctx, caller, local)

    def test_repeated_calls_preserve_sites_and_symbols(self):
        scope = self.capture()
        first, update, last = scope["calls"]
        self.assertEqual(first["usr"], last["usr"])
        self.assertEqual(first["symbol"], last["symbol"])
        self.assertNotEqual(first["result"]["usr"], last["result"]["usr"])
        self.assertIsNone(update["result"])
        self.assertEqual(set(scope["receiver"]["methods"]), {first["usr"], update["usr"]})
        self.assertEqual(scope["destructor"]["parent_usr"], scope["constructor"]["parent_usr"])
        self.assertFalse(scope["source_acceptance"])

    def test_reject_noncontiguous_or_indirect_uses(self):
        for body in ("static T t; t.tick();", "thread_local T t; t.tick();",
                     "T t; T& r = t; r.tick();", "T t; t.tick(); auto p = &t;",
                     "T t; if (reader()) t.tick();", "T t; t.tick(); reader(); t.tick();",
                     "T t; t.tick(); t.n = 1;", "T t; auto a = t.get() + 1;",
                     "T t; T u; u.tick();", "T t; auto f = [&t] { t.tick(); }; f();",
                     "T t; t.tick(); auto f = [&t] {};"):
            with self.subTest(body=body), self.assertRaises(IRError):
                self.capture(body + " return 0;")

    def test_reject_other_dispatch_or_hidden_arguments(self):
        for method in ("virtual void tick() noexcept {}", "static void tick() noexcept {}",
                       "void tick(unsigned i = 1) noexcept {}", "void tick() {}"):
            with self.subTest(method=method), self.assertRaises(IRError):
                self.capture(method=method)

    def test_static_thread_local_reader(self):
        tls = self.capture(tls=True)
        self.assertEqual(tls["slot"]["parent_usr"], tls["helper"]["usr"])
        self.assertFalse(tls["source_acceptance"])
        for variant in (dict(slot="static unsigned id;"), dict(address="&other"),
                        dict(slot="static thread_local unsigned id = 1;"), dict(read="other"),
                        dict(read="*ptr() + 1"), dict(read="ptr()[0]")):
            with self.subTest(variant=variant), self.assertRaises(IRError):
                self.capture(**variant, tls=True)
