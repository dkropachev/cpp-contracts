"""Real Clang 22.1.8 AST extraction tests for issue #191 lifetime & IR extensions.

Runs against genuine C++23 Seastar-style templates, unions, placement new/dtor,
optional storage, intrusive hooks, virtual interfaces, type-erased callbacks,
and exception/noexcept boundaries in fixtures/lifetime-cpp191.
"""

import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from cpp_contracts.inventory import SourceContext
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import IRError, walk_nodes
from cpp_contracts.lifetime import (
    capture_dispatch_sites,
    capture_exception_boundaries,
    capture_intrusive_ownership,
    capture_subobject_layout,
    capture_template_specializations,
    check_unwinding_obligations,
    execute as execute_source,
    extract_lifetime,
    extract_unwinding_graph,
    validate_specialization_receipt,
)
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.target import execute as execute_rattle, parse_program


def _find_records(clang, tu):
    from cpp_contracts.lifetime.traits import fields as instantiated_fields
    found = {}
    seen_usrs = set()

    def add_decl(decl):
        defn = clang.getCursorDefinition(decl)
        if clang.kind(defn) not in {"InvalidFile", "NoDeclFound"}:
            decl = defn
        if clang.kind(decl) not in {"StructDecl", "ClassDecl"} or not clang.isCursorDefinition(decl):
            return
        usr = clang.string(clang.getCursorUSR(decl))
        if usr in seen_usrs:
            return
        seen_usrs.add(usr)
        name = clang.string(clang.getCursorSpelling(decl))
        if name:
            found.setdefault(name, []).append(decl)
        for field in instantiated_fields(clang, clang.getCursorType(decl)):
            add_type(clang.getCursorType(field))

    def add_type(t):
        c = clang.getCanonicalType(t)
        if c.kind in {101, 103, 104}:
            add_type(clang.getPointeeType(c))
        elif c.kind == 105:
            add_decl(clang.getTypeDeclaration(c))

    def visit(cursor):
        kind = clang.kind(cursor)
        if kind in {"StructDecl", "ClassDecl"}:
            add_decl(cursor)
        elif kind in {"VarDecl", "ParmDecl", "FieldDecl", "CallExpr"}:
            add_type(clang.getCursorType(cursor))
        for ch in clang.children(cursor):
            visit(ch)

    visit(clang.getTranslationUnitCursor(tu.handle))
    return found


class ClangCpp191ExtractionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name) / "source"
        shutil.copytree(Path(__file__).parent / "fixtures/lifetime-cpp191", cls.root)
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{
            "directory": str(cls.root),
            "file": "src/cases.cc",
            "arguments": ["clang++", "-std=c++23", "-Iinclude", "-c", "src/cases.cc"],
        }]))
        cls.environment = Path(__file__).resolve().parents[1] / "environment"
        cls.clang = IRClang()
        cls.source = SourceContext(cls.root, include_prefixes=("src", "include"), working_directory=cls.root)
        cls.args = ["-std=c++23", "-Iinclude", f"-working-directory={cls.root}"]
        cls.tu_ctx = cls.clang.parse(cls.root / "src/cases.cc", cls.args)
        cls.tu = cls.tu_ctx.__enter__()
        cls.addClassCleanup(cls.tu_ctx.__exit__, None, None, None)
        diags = [d for d in cls.tu.diagnostics() if d["severity"] >= 3]
        if diags:
            raise AssertionError(f"fixture failed to parse cleanly: {diags}")

    def test_clang_template_specializations_and_receipt_invalidation(self):
        receipts = capture_template_specializations(self.clang, self.tu, self.source)
        by_name = {}
        for rcpt in receipts:
            validate_specialization_receipt(rcpt)
            by_name.setdefault(rcpt["qualified_name"], []).append(rcpt)

        # Verify all five Seastar-style class templates + function templates were captured with concrete args.
        for required_name in (
            "seastar_like::basic_semaphore",
            "seastar_like::future",
            "seastar_like::future_state",
            "seastar_like::promise",
            "seastar_like::sharded",
            "seastar_like::deferred_action",
            "seastar_like::optimized_optional",
            "seastar_like::defer",
            "seastar_like::transform_count",
        ):
            self.assertIn(required_name, by_name, f"missing specialization receipt for {required_name}")

        sem = [r for r in by_name["seastar_like::basic_semaphore"]
               if r["specialization_kind"] == "class-template-specialization"][0]
        self.assertEqual([a["canonical_type"] for a in sem["arguments"]],
                         ["seastar_like::default_exception_factory", "seastar_like::steady_clock"])

        # Negative control: mutating an extracted specialization argument or source fingerprint invalidates the receipt!
        tampered = copy.deepcopy(sem)
        tampered["arguments"][1]["canonical_type"] = "seastar_like::other_clock"
        with self.assertRaises(IRError):
            validate_specialization_receipt(tampered)
        tampered_fp = copy.deepcopy(sem)
        tampered_fp["source_fingerprint"] = "0" * 64
        with self.assertRaises(IRError):
            validate_specialization_receipt(tampered_fp)

    def test_end_to_end_selected_function_template_extraction_algebra_and_rattle(self):
        # First find canonical ID of concrete seastar_like::transform_count<unsigned long>
        receipts = capture_template_specializations(self.clang, self.tu, self.source)
        tc = [r for r in receipts if r["qualified_name"] == "seastar_like::transform_count"
              and r["specialization_kind"] == "function-template-specialization"][0]
        target_id = tc["canonical_id"]

        report = extract_lifetime(
            self.root, self.database, self.environment / "profiles.json",
            self.environment / "toolchain.lock.json",
            include_prefixes=["src"], selected_profiles=["c++23-dev"],
            selected_definitions=(target_id,),
        )
        profile = report["profiles"][0]
        self.assertEqual(profile["status"], "extracted")
        supporting = {f["id"]: f for f in profile["supporting_definitions"]}
        self.assertIn(target_id, supporting)
        fn = supporting[target_id]
        self.assertEqual(fn["closure_status"], "extracted", fn["unsupported"])
        # Verify canonical template-specialization-boundary receipt is embedded & validated in IR!
        self.assertEqual(fn["body"]["op"], "template-specialization-boundary")
        validate_specialization_receipt(fn["body"]["receipt"], expected_canonical_id=target_id)
        self.assertEqual(fn["body"]["receipt"]["arguments"][0]["canonical_type"], "unsigned long")

        # Verify caller in first-party src/ calls the selected specialization and lowers cleanly through Reify + Emit!
        funcs = {f["qualified_name"]: f for f in profile["functions"]}
        caller = funcs["call_selected_template"]
        self.assertEqual(caller["closure_status"], "extracted", caller["unsupported"])
        contracts = {"types": [], "contracts": []}
        model = Reify(report, "c++23-dev", caller["id"], contracts)
        target = Emit(report, "c++23-dev", caller["id"], contracts)
        self.assertEqual(model.origins, target.origins)
        self.assertEqual(model.inputs, target.inputs)
        _, _, program, _, _ = parse_program(target.render(), ())
        for x in (0, 7, 2**64 - 1):
            expected = (x + 1) % 2**64
            trace = execute_source(report, "c++23-dev", caller["id"], [x])
            self.assertEqual(trace["outcome"], {"kind": "normal", "value": expected})
            state = {"p0": ("num", x), "cell_index": ("num", 1)}
            self.assertEqual(execute_rattle(program, state, {})["$result"], ("num", expected))

    def test_clang_subobject_layout_union_optional_placement_and_default_initializers(self):
        records = _find_records(self.clang, self.tu)
        # Inspect instantiated future_state<unsigned long> and optimized_optional<unsigned long>
        fs_cursors = records["future_state"]
        fs_layouts = [capture_subobject_layout(self.clang, self.tu, self.source, cur) for cur in fs_cursors]
        self.assertTrue(any(len(l["unions"]) >= 1 for l in fs_layouts))
        self.assertTrue(any(any(d["field_name"] == "tag" for d in l["default_member_initializers"]) for l in fs_layouts))
        self.assertTrue(any(any(op["kind"] == "placement-new" for op in l["placement_operations"]) for l in fs_layouts))

        opt_layouts = [capture_subobject_layout(self.clang, self.tu, self.source, cur)
                       for cur in records["optimized_optional"]]
        self.assertTrue(any(len(l["unions"]) >= 1 for l in opt_layouts))
        self.assertTrue(any(any(d["field_name"] == "engaged" for d in l["default_member_initializers"]) for l in opt_layouts))
        self.assertTrue(any(any(op["kind"] == "placement-new" for op in l["placement_operations"]) for l in opt_layouts))

    def test_clang_intrusive_ownership_distinguishes_safe_unlink_from_dangling_dtor(self):
        records = _find_records(self.clang, self.tu)
        safe = capture_intrusive_ownership(self.clang, self.tu, self.source, records["waiter_safe"][0])
        dangling = capture_intrusive_ownership(self.clang, self.tu, self.source, records["waiter_dangling"][0])
        self.assertTrue(safe["hook_bases"])
        self.assertTrue(safe["has_explicit_unlink_on_destroy"])
        self.assertFalse(safe["requires_unlink_before_destroy"])
        self.assertTrue(safe["move_operations"])

        # Negative control: waiter_dangling inherits hook base but does NOT unlink in destructor!
        self.assertTrue(dangling["hook_bases"])
        self.assertFalse(dangling["has_explicit_unlink_on_destroy"])
        self.assertTrue(dangling["requires_unlink_before_destroy"])

        # Instantiated class template basic_semaphore<...> owns _waiters hook member (empty CIndex children -> traits.fields)!
        sem_info = capture_intrusive_ownership(self.clang, self.tu, self.source, records["basic_semaphore"][0])
        self.assertTrue(any(m["name"] == "_waiters" for m in sem_info["hook_members"]))

    def test_clang_virtual_dispatch_and_callback_sites_captured(self):
        captured = capture_dispatch_sites(self.clang, self.tu, self.source)
        v_names = {v["name"] for v in captured["virtual_interfaces"]}
        self.assertIn("run_and_dispose", v_names)
        self.assertIn("complete_with", v_names)
        vcall_names = {c["method_name"] for c in captured["virtual_calls"]}
        self.assertIn("run_and_dispose", vcall_names)
        self.assertIn("complete_with", vcall_names)
        cb_kinds = {c["kind"] for c in captured["callback_calls"]}
        self.assertIn("functor-or-type-erased-callback", cb_kinds)
        self.assertIn("indirect-function-pointer", cb_kinds)

    def test_clang_exception_boundaries_unwinding_and_unsupported_propagation(self):
        exc = capture_exception_boundaries(self.clang, self.tu, self.source)
        by_name = {f["name"]: f for f in exc["functions"]}
        self.assertFalse(by_name["throwing_with_guard"]["noexcept"])
        self.assertEqual(len(by_name["throwing_with_guard"]["throw_sites"]), 1)
        self.assertTrue(by_name["noexcept_with_throw"]["noexcept"])
        self.assertEqual(len(by_name["noexcept_with_throw"]["throw_sites"]), 1)
        self.assertTrue(by_name["caught_throw"]["noexcept"])
        self.assertEqual(len(by_name["caught_throw"]["try_blocks"]), 1)

        # Extract full lifetime IR for throwing_with_guard, noexcept_with_throw, caught_throw, and unsupported caller!
        report = extract_lifetime(
            self.root, self.database, self.environment / "profiles.json",
            self.environment / "toolchain.lock.json",
            include_prefixes=["src"], selected_profiles=["c++23-dev"],
        )
        funcs = {f["qualified_name"]: f for f in report["profiles"][0]["functions"]}
        by_id = {f["id"]: f for f in report["profiles"][0]["functions"]}

        # 1. throwing_with_guard: real Clang IR extracts both guards & throwing edge with reverse-order cleanup!
        twg = funcs["throwing_with_guard"]
        self.assertEqual(twg["closure_status"], "extracted", twg["unsupported"])
        g_twg = extract_unwinding_graph(twg, functions_by_id=by_id)
        cleanup_edges = [e for e in g_twg["edges"] if e["kind"] == "cleanup-unwind"]
        self.assertEqual(len(cleanup_edges), 2)
        self.assertEqual(check_unwinding_obligations(twg, functions_by_id=by_id, graph=g_twg)["status"], "checked")

        # Negative control: dropping one guard cleanup on the real Clang-extracted unwinding graph fails closed!
        mutated = copy.deepcopy(g_twg)
        dropped_id = cleanup_edges[-1]["to"]
        mutated["edges"] = [e for e in mutated["edges"] if e["to"] != dropped_id]
        mutated["fingerprint"] = digest({k: v for k, v in mutated.items() if k != "fingerprint"})
        res = check_unwinding_obligations(twg, functions_by_id=by_id, graph=mutated)
        self.assertEqual(res["status"], "violated")
        self.assertEqual(res["violations"][0]["kind"], "dropped-cleanup-on-unwind")

        # 2. noexcept_with_throw: has explicit noexcept-terminate boundary edge and fails no_terminate contract!
        nwt = funcs["noexcept_with_throw"]
        self.assertEqual(nwt["closure_status"], "extracted", nwt["unsupported"])
        g_nwt = extract_unwinding_graph(nwt, functions_by_id=by_id)
        self.assertTrue(any(e["kind"] == "noexcept-terminate" for e in g_nwt["edges"]))
        res_nwt = check_unwinding_obligations(nwt, functions_by_id=by_id, graph=g_nwt, contract={"no_terminate": True})
        self.assertEqual(res_nwt["status"], "violated")
        self.assertEqual(res_nwt["violations"][0]["kind"], "noexcept-terminate-contract-violation")

        # 2b. computed_noexcept_true_throw (noexcept(true)): ir/extract marks noexcept=True, omits "exception", and terminates (status 3)!
        cnt = funcs["computed_noexcept_true_throw"]
        self.assertEqual(cnt["closure_status"], "extracted", cnt["unsupported"])
        self.assertTrue(cnt["noexcept"])
        self.assertNotIn("exception", cnt["observable_outcomes"])
        g_cnt = extract_unwinding_graph(cnt, functions_by_id=by_id)
        self.assertTrue(any(e["kind"] == "noexcept-terminate" for e in g_cnt["edges"]))
        self.assertEqual(execute_source(report, "c++23-dev", cnt["id"], [0])["outcome"]["kind"], "terminate")
        self.assertEqual(execute_source(report, "c++23-dev", cnt["id"], [5])["outcome"], {"kind": "normal", "value": 5})
        contracts = {"types": [], "contracts": []}
        m_cnt = Reify(report, "c++23-dev", cnt["id"], contracts)
        t_cnt = Emit(report, "c++23-dev", cnt["id"], contracts)
        self.assertEqual(m_cnt.origins, t_cnt.origins)
        self.assertEqual(m_cnt.inputs, t_cnt.inputs)
        _, _, p_cnt, _, _ = parse_program(t_cnt.render(), ())
        # x == 0 throws inside noexcept(true) -> status 3 (terminate) in Rattle for both storage choices!
        for exc_fail in (0, 1):
            st = {"p0": ("num", 0), "p1": ("num", exc_fail), "cell_index": ("num", 0)}
            self.assertEqual(execute_rattle(p_cnt, st, {})["$result"], ("num", 3))

        # 3. caught_throw: try/catch intercepts throw -> zero noexcept-terminate edges!
        ct = funcs["caught_throw"]
        self.assertEqual(ct["closure_status"], "extracted", ct["unsupported"])
        g_ct = extract_unwinding_graph(ct, functions_by_id=by_id)
        self.assertTrue(any(e["kind"] == "catch-handle" for e in g_ct["edges"]))
        self.assertFalse(any(e["kind"] == "noexcept-terminate" for e in g_ct["edges"]))
        self.assertEqual(check_unwinding_obligations(ct, functions_by_id=by_id, graph=g_ct, contract={"no_terminate": True})["status"], "checked")

        # 4. Unsupported C++ construct (volatile) still fails closed as unsupported and propagates to caller!
        leaf = funcs["unsupported_volatile_leaf"]
        caller = funcs["caller_of_unsupported"]
        self.assertEqual(leaf["extraction_status"], "unsupported")
        self.assertEqual(leaf["closure_status"], "unsupported")
        self.assertEqual(caller["closure_status"], "unsupported")
        self.assertEqual(caller["proof_status"], "unsupported")

    def test_nrvo_function_template_retains_specialization_receipt_inside_nrvo_body(self):
        receipts = capture_template_specializations(self.clang, self.tu, self.source)
        nrvo_fn = [r for r in receipts if r["qualified_name"] == "seastar_like::make_nrvo_box"
                   and r["specialization_kind"] == "function-template-specialization"][0]
        records = _find_records(self.clang, self.tu)
        # Also include trivial_box::trivial_box(unsigned long) from header as selected supporting definition
        from cpp_contracts.inventory import canonical_identity
        box_ctors = [canonical_identity(self.clang, ch, self.source)[0]
                     for ch in self.clang.children(records["trivial_box"][0])
                     if self.clang.kind(ch) == "CXXConstructor" and self.clang.isCursorDefinition(ch)
                     and not self.clang.CXXMethod_isDefaulted(ch)]
        selected = (nrvo_fn["canonical_id"], *box_ctors)
        report = extract_lifetime(
            self.root, self.database, self.environment / "profiles.json",
            self.environment / "toolchain.lock.json",
            include_prefixes=["src"], selected_profiles=["c++23-dev"],
            selected_definitions=selected,
        )
        profile = report["profiles"][0]
        self.assertEqual(profile["status"], "extracted")
        supporting = {f["id"]: f for f in profile["supporting_definitions"]}
        fn = supporting[nrvo_fn["canonical_id"]]
        self.assertEqual(fn["closure_status"], "extracted", fn["unsupported"])
        self.assertEqual(fn["body"]["op"], "nrvo-body")
        self.assertEqual(fn["body"]["body"]["op"], "template-specialization-boundary")
        validate_specialization_receipt(fn["body"]["body"]["receipt"], expected_canonical_id=nrvo_fn["canonical_id"])

        funcs = {f["qualified_name"]: f for f in profile["functions"]}
        caller = funcs["call_nrvo_template"]
        self.assertEqual(caller["closure_status"], "extracted", caller["unsupported"])
        contracts = {"types": [], "contracts": []}
        model = Reify(report, "c++23-dev", caller["id"], contracts)
        target = Emit(report, "c++23-dev", caller["id"], contracts)
        self.assertEqual(model.origins, target.origins)
        self.assertEqual(model.inputs, target.inputs)
        for policy in ("copy", "elide"):
            trace = execute_source(report, "c++23-dev", caller["id"], [41], nrvo=policy)
            self.assertEqual(trace["outcome"], {"kind": "normal", "value": 42})


if __name__ == "__main__":
    unittest.main()
