"""Pure host regressions for issue #191 C++ lifetime & IR extensions.

Covers templates & specialization receipts, record subobject lifetimes
(optional, placement new/destroy, union payload tags), intrusive list
ownership, virtual dispatch & type-erased callbacks (#217), and
exception-unwinding / noexcept boundary edges — with strict negative
controls and cell-for-cell Algebra vs Independent Rattle correspondence.
"""

import copy
import hashlib
import unittest

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime import current_implementation, execute as execute_source
from cpp_contracts.lifetime.algebra import Reify, Unsupported
from cpp_contracts.lifetime.entry import machine_input
from cpp_contracts.lifetime.dispatch import (
    assess_dispatch_obligations,
    build_callback_contract,
    build_virtual_contract,
    required_assumptions_for_dispatch,
    validate_dispatch_contract,
)
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import NodeRule, SCHEMA_VERSION, SEMANTICS, validate
from cpp_contracts.lifetime.target import execute as execute_rattle, parse_program
from cpp_contracts.lifetime.templates import (
    build_specialization_receipt,
    validate_specialization_receipt,
)
from cpp_contracts.lifetime.unwinding import (
    check_unwinding_obligations,
    extract_unwinding_graph,
    validate_unwinding_graph,
)


SOURCE = {
    "begin": {"file": "src/unit.cc", "line": 1, "column": 1, "offset": 0},
    "end": {"file": "src/unit.cc", "line": 1, "column": 20, "offset": 19},
}
LOC = SOURCE["begin"]
VOID = {"kind": "void"}
BOOL = {"kind": "bool", "bits": 1, "signed": False}
U32 = {"kind": "integer", "bits": 32, "signed": False, "cpp": "unsigned int"}
U64 = {"kind": "integer", "bits": 64, "signed": False, "cpp": "unsigned long"}
CLEANUP = {
    "order": "reverse-completed-declarations",
    "on": ["fallthrough", "return", "break", "continue", "exception"],
    "transition": "invoke-destructor-then-end-lifetime",
    "partial": "completed-records-only",
}
BUF_HASH = hashlib.sha256(b"unit-source-buffer").hexdigest()


class _Builder:
    def __init__(self, prefix="unit/f"):
        self.prefix = prefix
        self.n = 0

    def node(self, op, *, type_=VOID, **fields):
        self.n += 1
        return {"id": f"{self.prefix}/n{self.n}", "op": op, "source": SOURCE, "type": type_, **fields}

    def scope(self, *stmts):
        return self.node("scope", statements=list(stmts), cleanup=CLEANUP)

    def lit(self, value, type_=U64):
        return self.node("literal", type_=type_, value=value)

    def ret(self, value=None):
        return self.node("return", value=value)


def _make_report(functions, *, profile_id="c++23-dev"):
    for fn in functions:
        fn.setdefault("usr", "c:@F@" + fn["id"])
        fn.setdefault("qualified_name", fn["id"])
        fn.setdefault("canonical_signature", "unsigned long ()")
        fn.setdefault("owner", LOC)
        fn.setdefault("source_fingerprint", digest(fn["id"]))
        fn.setdefault("dependency_fingerprint", digest("deps"))
        fn.setdefault("source_references", [])
        fn.setdefault("observing_contexts", ["src/unit.cc#0000000000000000"])
        fn.setdefault("observable_outcomes", ["normal", "exception", "terminate", "undefined", "incomplete"])
        fn.setdefault("noexcept", False)
        fn.setdefault("extraction_status", "extracted")
        fn.setdefault("closure_status", "extracted")
        fn.setdefault("proof_status", "unproved")
        fn.setdefault("unsupported", [])
        fn.setdefault("dependencies", [])
        fn.setdefault("obligations", [])
        fn.setdefault("assumptions", [])
        fn.setdefault("ir_fingerprint", digest({"id": fn["id"], "body": fn["body"]}))
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": "verification-ir",
        "semantics": SEMANTICS,
        "source_root": "/unit",
        "implementation": current_implementation(),
        "source_revision": "unit-only",
        "source_dirty": False,
        "toolchain": {"libclang": "unit"},
        "profile_definitions": [],
        "scope": {"include_prefixes": ["src"], "exclude_prefixes": []},
        "trusted_components": [],
        "external_assumptions": [],
        "profiles": [{"id": profile_id, "status": "extracted", "reason": None,
                      "input_fingerprint": digest("profile"), "functions": functions}],
    }


# ---- Exact Python reference evaluator for Lifetime.antt (for Algebra vs Rattle differential checks) ----

def _eval_expr(e, inputs, mem):
    op = e[0]
    if op == "literal":
        return e[1]
    if op == "input":
        return inputs[e[1]]
    if op == "cell":
        return mem.get(_eval_expr(e[1], inputs, mem), 0)
    if op == "add":
        return (_eval_expr(e[2], inputs, mem) + _eval_expr(e[3], inputs, mem)) % e[1]
    if op == "subtract":
        return (_eval_expr(e[2], inputs, mem) + e[1] - _eval_expr(e[3], inputs, mem)) % e[1]
    if op == "multiply":
        return (_eval_expr(e[2], inputs, mem) * _eval_expr(e[3], inputs, mem)) % e[1]
    if op == "equal":
        return 1 if _eval_expr(e[1], inputs, mem) == _eval_expr(e[2], inputs, mem) else 0
    if op == "less":
        return 1 if _eval_expr(e[1], inputs, mem) < _eval_expr(e[2], inputs, mem) else 0
    if op == "less_equal":
        return 1 if _eval_expr(e[1], inputs, mem) <= _eval_expr(e[2], inputs, mem) else 0
    if op == "both":
        return 1 if (_eval_expr(e[1], inputs, mem) != 0 and _eval_expr(e[2], inputs, mem) != 0) else 0
    if op == "either":
        return 1 if (_eval_expr(e[1], inputs, mem) != 0 or _eval_expr(e[2], inputs, mem) != 0) else 0
    if op == "negate":
        return 1 if _eval_expr(e[1], inputs, mem) == 0 else 0
    if op == "nonzero":
        return 1 if _eval_expr(e[1], inputs, mem) != 0 else 0
    if op == "convert":
        return _eval_expr(e[2], inputs, mem) % e[1]
    if op == "select":
        return _eval_expr(e[2], inputs, mem) if _eval_expr(e[1], inputs, mem) != 0 else _eval_expr(e[3], inputs, mem)
    raise AssertionError("unhandled algebra expr: " + repr(e))


def _run_code(c, inputs, mem):
    op = c[0]
    if op == "skip":
        return mem
    if op == "sequence":
        nxt = _run_code(c[1], inputs, mem)
        return _run_code(c[2], inputs, nxt) if nxt.get(0, 0) == 0 else nxt
    if op == "write":
        nxt = dict(mem)
        nxt[_eval_expr(c[1], inputs, mem)] = _eval_expr(c[2], inputs, mem)
        return nxt
    if op == "require":
        if _eval_expr(c[1], inputs, mem) != 0:
            return mem
        nxt = dict(mem); nxt[0] = 4; return nxt
    if op == "assertion":
        if _eval_expr(c[1], inputs, mem) != 0:
            return mem
        nxt = dict(mem); nxt[0] = 5; return nxt
    if op == "pointer_guard":
        if _eval_expr(c[1], inputs, mem) != 0:
            return mem
        nxt = dict(mem); nxt[0] = 6; return nxt
    if op == "branch":
        return _run_code(c[2], inputs, mem) if _eval_expr(c[1], inputs, mem) != 0 else _run_code(c[3], inputs, mem)
    if op == "finish":
        nxt = dict(mem)
        nxt[0] = c[1]
        nxt[1] = _eval_expr(c[2], inputs, mem)
        nxt[3] = _eval_expr(c[3], inputs, mem)
        return nxt
    if op == "cleanup":
        saved = _run_code(c[1], inputs, mem)
        if saved.get(0, 0) <= 2:
            reset = dict(saved); reset[0] = 0
            cleaned = _run_code(c[2], inputs, reset)
            if cleaned.get(0, 0) == 0:
                out = dict(cleaned)
                for k in (0, 1, 2, 3):
                    out[k] = saved.get(k, 0)
                return out
            if saved.get(0, 0) == 2 and cleaned.get(0, 0) == 2:
                out = dict(cleaned); out[0] = 3; return out
            return cleaned
        return saved
    if op == "invoke":
        nxt = _run_code(c[1], inputs, mem)
        if nxt.get(0, 0) == 1:
            out = dict(nxt); out[0] = 0; out[c[2]] = nxt.get(1, 0); return out
        if nxt.get(0, 0) == 0:
            out = dict(nxt); out[c[2]] = 0; return out
        return nxt
    if op == "recover":
        nxt = _run_code(c[1], inputs, mem)
        if nxt.get(0, 0) == 2:
            reset = dict(nxt); reset[0] = 0
            return _run_code(c[2], inputs, reset)
        return nxt
    if op == "nonthrowing":
        nxt = _run_code(c[1], inputs, mem)
        if nxt.get(0, 0) == 2:
            out = dict(nxt); out[0] = 3; return out
        return nxt
    raise AssertionError("unhandled algebra code: " + repr(c))


def _check_correspondence(testcase, report, fn_id, input_values=()):
    """Assert exact Algebra (Reify) vs Independent Rattle (Emit) cell-for-cell correspondence."""
    validate(report)
    contracts = {"types": [], "contracts": []}
    model = Reify(report, "c++23-dev", fn_id, contracts)
    target = Emit(report, "c++23-dev", fn_id, contracts)
    testcase.assertEqual(model.origins, target.origins)
    testcase.assertEqual(model.inputs, target.inputs)
    _, _, program, _, _ = parse_program(target.render(), ())
    alg_mem = _run_code(model.program, list(input_values), {})
    state = {}
    for i, (desc, val) in enumerate(zip(target.inputs, input_values)):
        state[f"p{i}"] = ("bool", bool(val)) if (desc["type"]["kind"] == "bool" and machine_input(desc)) else ("num", int(val))
    for addr in range(model.next_address):
        state["cell_index"] = ("num", addr)
        rattle_val = execute_rattle(program, state, {})["$result"]
        testcase.assertEqual(rattle_val, ("num", alg_mem.get(addr, 0)),
                             f"cell {addr} mismatch: rattle={rattle_val} vs algebra={alg_mem.get(addr, 0)}")
    return model, target, alg_mem


class LifetimeRoleTests(unittest.TestCase):
    def test_extension_roles_are_local_to_each_validation(self):
        b = _Builder()
        inner = b.node("observe", type_=U64, operand=b.lit(1))
        outer = b.node("observe", type_=U64, operand=inner)
        report = _make_report([{"id": "f", "parameters": [], "result_type": U64,
                                "body": b.scope(b.ret(outer))}])
        report["semantics"] = "test-observation"
        visits = []

        def observe(node, *, function, role):
            visits.append((node["id"], role))

        def check(role):
            rule = NodeRule("observe", frozenset({"operand"}), {"operand": "expression"},
                            frozenset({role}), observe)
            return validate(report, semantics=report["semantics"], node_rules=(rule,))

        self.assertIs(check("expression"), report)
        with self.assertRaisesRegex(IRError, "^invalid operation for lifetime expression$"):
            check("statement")
        self.assertIs(check("expression"), report)
        self.assertEqual(visits, [(inner["id"], "expression"), (outer["id"], "expression")] * 2)

    def test_builtin_role_error_precedes_duplicate_identity(self):
        b = _Builder()
        wrapper = b.node("full-expression", body=b.node("nop"))
        report = _make_report([{"id": "f", "parameters": [], "result_type": VOID,
                                "body": b.scope(wrapper)}])
        self.assertIs(validate(report), report)
        wrapper["body"] = {**b.lit(1), "id": wrapper["id"]}
        with self.assertRaisesRegex(IRError, "^invalid operation for lifetime statement$"):
            validate(report)
        wrapper["body"] = {**b.node("nop"), "id": wrapper["id"]}
        with self.assertRaisesRegex(IRError, "^duplicate lifetime node identity$"):
            validate(report)


class TemplateSpecializationTests(unittest.TestCase):
    def _sample_receipt(self, *, kind="class-template-specialization", canonical_id="rec:sem",
                        spec_usr="c:@S@basic_semaphore>#$@S@DefaultFactory#$@S@SteadyClock",
                        qname="seastar::basic_semaphore", args=None, owner_spec=None):
        if args is None:
            args = [
                {"index": 0, "kind": "type", "canonical_type": "seastar::semaphore_default_exception_factory",
                 "type_kind": 105, "declaration_usr": "c:@S@DefaultFactory", "size_bytes": 1, "align_bytes": 1},
                {"index": 1, "kind": "type", "canonical_type": "std::chrono::steady_clock",
                 "type_kind": 105, "declaration_usr": "c:@S@SteadyClock", "size_bytes": 1, "align_bytes": 1},
            ]
        return build_specialization_receipt(
            specialization_kind=kind,
            canonical_id=canonical_id,
            specialization_usr=spec_usr,
            qualified_name=qname,
            primary_template={
                "id": "template:primary", "usr": "c:@ST>2#T#T@basic_semaphore",
                "qualified_name": "seastar::basic_semaphore", "kind": "ClassTemplate",
                "location": LOC, "extent": SOURCE,
            },
            owner_specialization=owner_spec,
            arguments=args,
            location=LOC,
            extent=SOURCE,
            buffer={"path": "src/unit.cc", "sha256": BUF_HASH},
        )

    def test_valid_class_and_function_template_receipts_and_ir_lowering(self):
        sem_receipt = self._sample_receipt()
        validate_specialization_receipt(sem_receipt, expected_canonical_id="rec:sem",
                                        expected_template_usr="c:@ST>2#T#T@basic_semaphore")

        fn_args = [{"index": 0, "kind": "type", "canonical_type": "unsigned long",
                    "type_kind": 10, "declaration_usr": None, "size_bytes": 8, "align_bytes": 8}]
        fn_receipt = build_specialization_receipt(
            specialization_kind="function-template-specialization",
            canonical_id="clang:defer_u64",
            specialization_usr="c:@F@defer<#k>#",
            qualified_name="seastar::defer",
            primary_template={
                "id": "clang:defer_tmpl", "usr": "c:@FT>@1#Tdefer#t0.0#",
                "qualified_name": "seastar::defer", "kind": "FunctionTemplate",
                "location": LOC, "extent": SOURCE,
            },
            arguments=fn_args,
            location=LOC,
            extent=SOURCE,
            buffer={"path": "src/unit.cc", "sha256": BUF_HASH},
        )
        b = _Builder("defer_u64")
        body = b.node("template-specialization-boundary",
                      body=b.scope(b.ret(b.lit(99, U64))), receipt=fn_receipt)
        report = _make_report([{"id": "clang:defer_u64", "usr": "c:@F@defer<#k>#",
                                "parameters": [], "result_type": U64, "body": body}])
        _, _, mem = _check_correspondence(self, report, "clang:defer_u64")
        self.assertEqual((mem[0], mem[1]), (1, 99))
        trace = execute_source(report, "c++23-dev", "clang:defer_u64", [])
        self.assertEqual(trace["outcome"], {"kind": "normal", "value": 99})

    def test_mutating_argument_or_fingerprint_invalidates_receipt(self):
        base = self._sample_receipt()
        for mutation in ("arg-type", "arg-order", "template-usr", "buffer-sha", "source-fp", "receipt-fp", "location"):
            tampered = copy.deepcopy(base)
            if mutation == "arg-type":
                tampered["arguments"][0]["canonical_type"] = "seastar::other_factory"
            elif mutation == "arg-order":
                tampered["arguments"] = list(reversed(tampered["arguments"]))
            elif mutation == "template-usr":
                tampered["primary_template"]["usr"] = "c:@ST>2#T#T@other"
            elif mutation == "buffer-sha":
                tampered["buffer"]["sha256"] = "0" * 64
            elif mutation == "source-fp":
                tampered["source_fingerprint"] = "f" * 64
            elif mutation == "receipt-fp":
                tampered["receipt_fingerprint"] = "a" * 64
            elif mutation == "location":
                tampered["location"]["line"] = 999
            with self.subTest(mutation=mutation), self.assertRaises(IRError):
                validate_specialization_receipt(tampered)

        # Even if re-sealed after argument mutation, checking against expected arguments/fingerprint fails closed.
        mutated_args = copy.deepcopy(base["arguments"])
        mutated_args[0]["canonical_type"] = "seastar::other_factory"
        resealed = self._sample_receipt(args=mutated_args)
        with self.assertRaises(IRError):
            validate_specialization_receipt(resealed, expected_arguments=base["arguments"])
        with self.assertRaises(IRError):
            validate_specialization_receipt(resealed, expected_source_fingerprint=base["source_fingerprint"])

    def test_mismatched_function_identity_rejected_by_schema(self):
        fn_receipt = build_specialization_receipt(
            specialization_kind="function-template-specialization",
            canonical_id="clang:other_fn",
            specialization_usr="c:@F@other#",
            qualified_name="other",
            primary_template={"id": "clang:t", "usr": "c:@FT@t", "qualified_name": "t",
                              "kind": "FunctionTemplate", "location": LOC, "extent": SOURCE},
            arguments=[{"index": 0, "kind": "integral", "canonical_type": "unsigned int", "signed": False, "value": 4}],
            location=LOC, extent=SOURCE, buffer={"path": "src/unit.cc", "sha256": BUF_HASH},
        )
        b = _Builder("mismatch")
        body = b.node("template-specialization-boundary", body=b.scope(b.ret(b.lit(1))), receipt=fn_receipt)
        report = _make_report([{"id": "clang:actual_fn", "usr": "c:@F@actual#",
                                "parameters": [], "result_type": U64, "body": body}])
        with self.assertRaises(IRError):
            validate(report)

    def test_unsupported_template_argument_kinds_fail_closed(self):
        for bad_kind in ("pack", "declaration", "template", "expression", "invalid"):
            with self.subTest(bad_kind=bad_kind), self.assertRaises(IRError):
                build_specialization_receipt(
                    specialization_kind="class-template-specialization",
                    canonical_id="rec:bad",
                    specialization_usr="c:@S@bad",
                    qualified_name="bad",
                    primary_template={"id": "template:bad", "usr": "c:@ST@bad", "qualified_name": "bad",
                                      "kind": "ClassTemplate", "location": LOC, "extent": SOURCE},
                    arguments=[{"index": 0, "kind": bad_kind, "canonical_type": "int"}],
                    location=LOC, extent=SOURCE, buffer={"path": "src/unit.cc", "sha256": BUF_HASH},
                )
        # Member function template specialization with empty arguments must fail closed.
        with self.assertRaises(IRError):
            build_specialization_receipt(
                specialization_kind="class-template-member-specialization",
                canonical_id="clang:sharded_invoke",
                specialization_usr="c:@S@sharded>#$@S@Svc@F@invoke_on#",
                qualified_name="seastar::sharded::invoke_on",
                primary_template={"id": "clang:ft", "usr": "c:@FT@invoke_on", "qualified_name": "invoke_on",
                                  "kind": "FunctionTemplate", "location": LOC, "extent": SOURCE},
                owner_specialization={
                    "id": "rec:sharded", "usr": "c:@S@sharded>#$@S@Svc", "cpp": "sharded<Svc>",
                    "primary_template_usr": "c:@ST@sharded",
                    "arguments": [{"index": 0, "kind": "type", "canonical_type": "Svc",
                                   "type_kind": 105, "declaration_usr": "c:@S@Svc", "size_bytes": 8, "align_bytes": 8}],
                    "location": LOC, "extent": SOURCE,
                },
                arguments=[],
                location=LOC, extent=SOURCE, buffer={"path": "src/unit.cc", "sha256": BUF_HASH},
            )


class SubobjectLifetimeTests(unittest.TestCase):
    def test_optional_positive_lifecycle_correspondence(self):
        b = _Builder("opt_ok")
        body = b.scope(
            b.node("optional-init", slot="opt0", storage_kind="optimized_optional", value_type=U64, initializer=None),
            b.node("optional-emplace", slot="opt0", initializer=b.lit(41)),
            b.node("optional-emplace", slot="opt0", initializer=b.lit(77)),
            b.ret(b.node("optional-access", type_=U64, slot="opt0",
                         requires=["optional-engaged", "payload-alive", "payload-initialized"])),
        )
        report = _make_report([{"id": "opt_ok", "parameters": [], "result_type": U64, "body": body}])
        _, _, mem = _check_correspondence(self, report, "opt_ok")
        self.assertEqual((mem[0], mem[1]), (1, 77))
        self.assertEqual(execute_source(report, "c++23-dev", "opt_ok", [])["outcome"], {"kind": "normal", "value": 77})

    def test_unengaged_optional_access_fails_closed(self):
        for case in ("never-engaged", "after-reset"):
            b = _Builder(f"opt_bad_{case}")
            stmts = [b.node("optional-init", slot="opt0", storage_kind="std::optional", value_type=U64, initializer=None)]
            if case == "after-reset":
                stmts.append(b.node("optional-emplace", slot="opt0", initializer=b.lit(5)))
                stmts.append(b.node("optional-reset", slot="opt0"))
            stmts.append(b.ret(b.node("optional-access", type_=U64, slot="opt0",
                                      requires=["optional-engaged", "payload-alive", "payload-initialized"])))
            report = _make_report([{"id": f"opt_bad_{case}", "parameters": [], "result_type": U64, "body": b.scope(*stmts)}])
            with self.subTest(case=case):
                _, _, mem = _check_correspondence(self, report, f"opt_bad_{case}")
                self.assertEqual(mem[0], 4)  # status 4 = undefined behavior
                self.assertEqual(execute_source(report, "c++23-dev", f"opt_bad_{case}", [])["outcome"]["kind"], "undefined")

    def test_placement_construct_destroy_positive_and_negative_controls(self):
        # Positive: construct -> destroy -> re-construct -> destroy
        b = _Builder("place_ok")
        body = b.scope(
            b.node("placement-construct", slot="p0", construct_kind="construct_at", value_type=U64,
                   initializer=b.lit(10), requires=["storage-valid", "object-not-alive"]),
            b.node("placement-destroy", slot="p0", destroy_kind="destroy_at",
                   requires=["storage-valid", "object-alive"]),
            b.node("placement-construct", slot="p0", construct_kind="placement-new", value_type=U64,
                   initializer=b.lit(20), requires=["storage-valid", "object-not-alive"]),
            b.node("placement-destroy", slot="p0", destroy_kind="explicit-destructor",
                   requires=["storage-valid", "object-alive"]),
            b.ret(b.lit(1)),
        )
        report = _make_report([{"id": "place_ok", "parameters": [], "result_type": U64, "body": body}])
        _, _, mem = _check_correspondence(self, report, "place_ok")
        self.assertEqual((mem[0], mem[1]), (1, 1))
        self.assertEqual(execute_source(report, "c++23-dev", "place_ok", [])["outcome"], {"kind": "normal", "value": 1})

        # Negative 1: double placement-construct without destroy -> status 4
        b2 = _Builder("place_double_ctor")
        body2 = b2.scope(
            b2.node("placement-construct", slot="p0", construct_kind="placement-new", value_type=U64,
                    initializer=b2.lit(1), requires=["storage-valid", "object-not-alive"]),
            b2.node("placement-construct", slot="p0", construct_kind="placement-new", value_type=U64,
                    initializer=b2.lit(2), requires=["storage-valid", "object-not-alive"]),
            b2.ret(b2.lit(0)),
        )
        r2 = _make_report([{"id": "place_double_ctor", "parameters": [], "result_type": U64, "body": body2}])
        _, _, mem2 = _check_correspondence(self, r2, "place_double_ctor")
        self.assertEqual(mem2[0], 4)
        self.assertEqual(execute_source(r2, "c++23-dev", "place_double_ctor", [])["outcome"]["kind"], "undefined")

        # Negative 2: double placement-destroy -> status 4
        b3 = _Builder("place_double_dtor")
        body3 = b3.scope(
            b3.node("placement-construct", slot="p0", construct_kind="construct_at", value_type=U64,
                    initializer=b3.lit(1), requires=["storage-valid", "object-not-alive"]),
            b3.node("placement-destroy", slot="p0", destroy_kind="explicit-destructor",
                    requires=["storage-valid", "object-alive"]),
            b3.node("placement-destroy", slot="p0", destroy_kind="explicit-destructor",
                    requires=["storage-valid", "object-alive"]),
            b3.ret(b3.lit(0)),
        )
        r3 = _make_report([{"id": "place_double_dtor", "parameters": [], "result_type": U64, "body": body3}])
        _, _, mem3 = _check_correspondence(self, r3, "place_double_dtor")
        self.assertEqual(mem3[0], 4)
        self.assertEqual(execute_source(r3, "c++23-dev", "place_double_dtor", [])["outcome"]["kind"], "undefined")

    def test_union_payload_tags_future_state_positive_and_negative_controls(self):
        tag_map = {"invalid": 0, "future": 1, "result": 2, "exception": 3}
        variants = {
            "val": {"tag": "result", "type": U64, "usr": "c:@U@future_state@FI@val"},
            "ex": {"tag": "exception", "type": U64, "usr": "c:@U@future_state@FI@ex"},
        }
        # Positive: activate result -> read result -> deactivate -> activate exception -> read exception
        b = _Builder("union_ok")
        body = b.scope(
            b.node("union-init", slot="fs", tag_map=tag_map, inactive_tag=0, variants=variants),
            b.node("union-activate", slot="fs", variant="val", target_tag=2, initializer=b.lit(42),
                   requires=["union-storage-valid", "union-inactive"]),
            b.node("evaluate", expression=b.node("union-read", type_=U64, slot="fs", variant="val", expected_tag=2,
                                                 requires=["union-storage-valid", "union-tag-active", "variant-alive", "variant-initialized"])),
            b.node("union-deactivate", slot="fs", variant="val", expected_tag=2,
                   requires=["union-storage-valid", "union-tag-active", "variant-alive"]),
            b.node("union-activate", slot="fs", variant="ex", target_tag=3, initializer=b.lit(9),
                   requires=["union-storage-valid", "union-inactive"]),
            b.ret(b.node("union-read", type_=U64, slot="fs", variant="ex", expected_tag=3,
                         requires=["union-storage-valid", "union-tag-active", "variant-alive", "variant-initialized"])),
        )
        report = _make_report([{"id": "union_ok", "parameters": [], "result_type": U64, "body": body}])
        _, _, mem = _check_correspondence(self, report, "union_ok")
        self.assertEqual((mem[0], mem[1]), (1, 9))
        self.assertEqual(execute_source(report, "c++23-dev", "union_ok", [])["outcome"], {"kind": "normal", "value": 9})

        # Negative 1: read inactive union payload tag (active=result, reading=exception) -> status 4
        b2 = _Builder("union_wrong_tag")
        body2 = b2.scope(
            b2.node("union-init", slot="fs", tag_map=tag_map, inactive_tag=0, variants=variants),
            b2.node("union-activate", slot="fs", variant="val", target_tag=2, initializer=b2.lit(42),
                    requires=["union-storage-valid", "union-inactive"]),
            b2.ret(b2.node("union-read", type_=U64, slot="fs", variant="ex", expected_tag=3,
                           requires=["union-storage-valid", "union-tag-active", "variant-alive", "variant-initialized"])),
        )
        r2 = _make_report([{"id": "union_wrong_tag", "parameters": [], "result_type": U64, "body": body2}])
        _, _, mem2 = _check_correspondence(self, r2, "union_wrong_tag")
        self.assertEqual(mem2[0], 4)
        self.assertEqual(execute_source(r2, "c++23-dev", "union_wrong_tag", [])["outcome"]["kind"], "undefined")

        # Negative 2: activate second variant without deactivating active variant -> status 4
        b3 = _Builder("union_overwrite_live")
        body3 = b3.scope(
            b3.node("union-init", slot="fs", tag_map=tag_map, inactive_tag=0, variants=variants),
            b3.node("union-activate", slot="fs", variant="val", target_tag=2, initializer=b3.lit(1),
                    requires=["union-storage-valid", "union-inactive"]),
            b3.node("union-activate", slot="fs", variant="ex", target_tag=3, initializer=b3.lit(2),
                    requires=["union-storage-valid", "union-inactive"]),
            b3.ret(b3.lit(0)),
        )
        r3 = _make_report([{"id": "union_overwrite_live", "parameters": [], "result_type": U64, "body": body3}])
        _, _, mem3 = _check_correspondence(self, r3, "union_overwrite_live")
        self.assertEqual(mem3[0], 4)
        self.assertEqual(execute_source(r3, "c++23-dev", "union_overwrite_live", [])["outcome"]["kind"], "undefined")

    def test_branched_placement_construct_and_helper_call_frame_isolation(self):
        # Positive: branched placement-construct reserves storage at function entry so BOTH branches work!
        b = _Builder("place_branch")
        cond_param = {"id": "place_branch/v0", "name": "cond", "type": BOOL, "source": SOURCE}
        cond_var = b.node("load", type_=BOOL, place=b.node("variable", type_=BOOL, variable=cond_param["id"]),
                          requires=["object-alive", "initialized"])
        body = b.scope(
            b.node("if", condition=cond_var,
                   then=b.scope(b.node("placement-construct", slot="p0", construct_kind="placement-new",
                                       value_type=U64, initializer=b.lit(10),
                                       requires=["storage-valid", "object-not-alive"])),
                   **{"else": b.scope(b.node("placement-construct", slot="p0", construct_kind="construct_at",
                                             value_type=U64, initializer=b.lit(20),
                                             requires=["storage-valid", "object-not-alive"]))}),
            b.node("placement-destroy", slot="p0", destroy_kind="explicit-destructor",
                   requires=["storage-valid", "object-alive"]),
            b.ret(b.lit(1)),
        )
        r = _make_report([{"id": "place_branch", "parameters": [cond_param], "result_type": U64, "body": body}])
        for cond in (0, 1):
            _, _, mem = _check_correspondence(self, r, "place_branch", input_values=[cond])
            self.assertEqual((mem[0], mem[1]), (1, 1))
            self.assertEqual(execute_source(r, "c++23-dev", "place_branch", [cond])["outcome"], {"kind": "normal", "value": 1})

        # Negative: double placement-construct on else branch still fails closed with status 4!
        b_neg = _Builder("place_branch_neg")
        cond_p2 = {"id": "place_branch_neg/v0", "name": "cond", "type": BOOL, "source": SOURCE}
        cond_v2 = b_neg.node("load", type_=BOOL, place=b_neg.node("variable", type_=BOOL, variable=cond_p2["id"]),
                             requires=["object-alive", "initialized"])
        body_neg = b_neg.scope(
            b_neg.node("if", condition=cond_v2,
                       then=b_neg.scope(b_neg.node("placement-construct", slot="p0", construct_kind="placement-new",
                                                   value_type=U64, initializer=b_neg.lit(1),
                                                   requires=["storage-valid", "object-not-alive"])),
                       **{"else": b_neg.scope(
                           b_neg.node("placement-construct", slot="p0", construct_kind="placement-new",
                                      value_type=U64, initializer=b_neg.lit(2),
                                      requires=["storage-valid", "object-not-alive"]),
                           b_neg.node("placement-construct", slot="p0", construct_kind="placement-new",
                                      value_type=U64, initializer=b_neg.lit(3),
                                      requires=["storage-valid", "object-not-alive"]),
                       )}),
            b_neg.ret(b_neg.lit(0)),
        )
        r_neg = _make_report([{"id": "place_branch_neg", "parameters": [cond_p2], "result_type": U64, "body": body_neg}])
        _, _, mem_neg = _check_correspondence(self, r_neg, "place_branch_neg", input_values=[0])
        self.assertEqual(mem_neg[0], 4)
        self.assertEqual(execute_source(r_neg, "c++23-dev", "place_branch_neg", [0])["outcome"]["kind"], "undefined")

        # Helper-call frame isolation: caller and helper both use slot "opt0" and list "q" + hook "w" without clobbering!
        bh = _Builder("helper_iso")
        helper_fn = {
            "id": "helper_iso", "parameters": [], "result_type": U64,
            "body": bh.scope(
                bh.node("optional-init", slot="opt0", storage_kind="std::optional", value_type=U64, initializer=bh.lit(99)),
                bh.node("intrusive-list-init", list="q"),
                bh.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
                bh.node("intrusive-link", list="q", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
                bh.node("intrusive-unlink", list="q", hook="w", requires=["list-alive", "hook-alive", "hook-linked-to-list"]),
                bh.node("intrusive-hook-destroy", hook="w", link_mode="safe-link", requires=["hook-alive", "hook-unlinked"]),
                bh.node("intrusive-list-destroy", list="q", requires=["list-alive", "list-empty"]),
                bh.ret(bh.node("optional-access", type_=U64, slot="opt0",
                               requires=["optional-engaged", "payload-alive", "payload-initialized"])),
            ),
        }
        bc = _Builder("caller_iso")
        caller_fn = {
            "id": "caller_iso", "parameters": [], "result_type": U64,
            "body": bc.scope(
                bc.node("optional-init", slot="opt0", storage_kind="std::optional", value_type=U64, initializer=bc.lit(41)),
                bc.node("intrusive-list-init", list="q"),
                bc.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
                bc.node("intrusive-link", list="q", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
                bc.node("evaluate", expression=bc.node("call", type_=U64, target="helper_iso", arguments=[],
                                                       outcomes=["normal"], evaluation="pure-arguments")),
                bc.node("intrusive-unlink", list="q", hook="w", requires=["list-alive", "hook-alive", "hook-linked-to-list"]),
                bc.node("intrusive-hook-destroy", hook="w", link_mode="safe-link", requires=["hook-alive", "hook-unlinked"]),
                bc.node("intrusive-list-destroy", list="q", requires=["list-alive", "list-empty"]),
                bc.ret(bc.node("optional-access", type_=U64, slot="opt0",
                               requires=["optional-engaged", "payload-alive", "payload-initialized"])),
            ),
        }
        r_iso = _make_report([caller_fn, helper_fn])
        _, _, mem_iso = _check_correspondence(self, r_iso, "caller_iso")
        self.assertEqual((mem_iso[0], mem_iso[1]), (1, 41))
        self.assertEqual(execute_source(r_iso, "c++23-dev", "caller_iso", [])["outcome"], {"kind": "normal", "value": 41})

    def test_subobject_payload_initializer_and_result_type_mismatches_fail_closed(self):
        tag_map = {"invalid": 0, "result": 1}
        variants = {"val": {"tag": "result", "type": U64, "usr": "c:@U@u@FI@val"}}

        # 1. optional-init initializer type mismatch (U32 vs U64)
        b1 = _Builder("t1")
        r1 = _make_report([{"id": "t1", "parameters": [], "result_type": U64, "body": b1.scope(
            b1.node("optional-init", slot="o", storage_kind="std::optional", value_type=U64, initializer=b1.lit(1, U32)),
            b1.ret(b1.lit(0)),
        )}])
        with self.assertRaises(IRError):
            validate(r1)

        # 2. optional-emplace initializer type mismatch
        b2 = _Builder("t2")
        r2 = _make_report([{"id": "t2", "parameters": [], "result_type": U64, "body": b2.scope(
            b2.node("optional-init", slot="o", storage_kind="std::optional", value_type=U64, initializer=None),
            b2.node("optional-emplace", slot="o", initializer=b2.lit(1, U32)),
            b2.ret(b2.lit(0)),
        )}])
        with self.assertRaises(IRError):
            validate(r2)

        # 3. optional-access result type mismatch
        b3 = _Builder("t3")
        r3 = _make_report([{"id": "t3", "parameters": [], "result_type": U32, "body": b3.scope(
            b3.node("optional-init", slot="o", storage_kind="std::optional", value_type=U64, initializer=b3.lit(1, U64)),
            b3.ret(b3.node("optional-access", type_=U32, slot="o",
                           requires=["optional-engaged", "payload-alive", "payload-initialized"])),
        )}])
        with self.assertRaises(IRError):
            validate(r3)

        # 4. repeated placement-construct on same slot with conflicting value_type
        b4 = _Builder("t4")
        r4 = _make_report([{"id": "t4", "parameters": [], "result_type": U64, "body": b4.scope(
            b4.node("placement-construct", slot="p", construct_kind="placement-new", value_type=U64,
                    initializer=b4.lit(1, U64), requires=["storage-valid", "object-not-alive"]),
            b4.node("placement-destroy", slot="p", destroy_kind="explicit-destructor",
                    requires=["storage-valid", "object-alive"]),
            b4.node("placement-construct", slot="p", construct_kind="placement-new", value_type=U32,
                    initializer=b4.lit(2, U32), requires=["storage-valid", "object-not-alive"]),
            b4.ret(b4.lit(0)),
        )}])
        with self.assertRaises(IRError):
            validate(r4)

        # 5. union-activate initializer type mismatch
        b5 = _Builder("t5")
        r5 = _make_report([{"id": "t5", "parameters": [], "result_type": U64, "body": b5.scope(
            b5.node("union-init", slot="u", tag_map=tag_map, inactive_tag=0, variants=variants),
            b5.node("union-activate", slot="u", variant="val", target_tag=1, initializer=b5.lit(1, U32),
                    requires=["union-storage-valid", "union-inactive"]),
            b5.ret(b5.lit(0)),
        )}])
        with self.assertRaises(IRError):
            validate(r5)

        # 6. union-read result type mismatch
        b6 = _Builder("t6")
        r6 = _make_report([{"id": "t6", "parameters": [], "result_type": U32, "body": b6.scope(
            b6.node("union-init", slot="u", tag_map=tag_map, inactive_tag=0, variants=variants),
            b6.node("union-activate", slot="u", variant="val", target_tag=1, initializer=b6.lit(1, U64),
                    requires=["union-storage-valid", "union-inactive"]),
            b6.ret(b6.node("union-read", type_=U32, slot="u", variant="val", expected_tag=1,
                           requires=["union-storage-valid", "union-tag-active", "variant-alive", "variant-initialized"])),
        )}])
        with self.assertRaises(IRError):
            validate(r6)


class IntrusiveOwnershipTests(unittest.TestCase):
    def test_safe_link_move_unlink_and_auto_unlink_positive(self):
        # Safe-link with hook move: link h1 -> move h1 to h2 -> destroy h1 -> unlink h2 -> destroy h2 & list
        b = _Builder("intrusive_ok")
        body = b.scope(
            b.node("intrusive-list-init", list="waiters"),
            b.node("intrusive-hook-init", hook="h1", link_mode="safe-link"),
            b.node("intrusive-hook-init", hook="h2", link_mode="safe-link"),
            b.node("intrusive-link", list="waiters", hook="h1", requires=["list-alive", "hook-alive", "hook-unlinked"]),
            b.node("intrusive-hook-move", dst="h2", src="h1", requires=["src-alive", "dst-alive", "dst-unlinked"]),
            b.node("intrusive-hook-destroy", hook="h1", link_mode="safe-link", requires=["hook-alive", "hook-unlinked"]),
            b.node("intrusive-unlink", list="waiters", hook="h2", requires=["list-alive", "hook-alive", "hook-linked-to-list"]),
            b.node("intrusive-hook-destroy", hook="h2", link_mode="safe-link", requires=["hook-alive", "hook-unlinked"]),
            b.node("intrusive-list-destroy", list="waiters", requires=["list-alive", "list-empty"]),
            b.ret(b.lit(1)),
        )
        report = _make_report([{"id": "intrusive_ok", "parameters": [], "result_type": U64, "body": body}])
        _, _, mem = _check_correspondence(self, report, "intrusive_ok")
        self.assertEqual((mem[0], mem[1]), (1, 1))
        self.assertEqual(execute_source(report, "c++23-dev", "intrusive_ok", [])["outcome"], {"kind": "normal", "value": 1})

        # Auto-unlink: destroying linked hook while list is alive unlinks cleanly so list destroy succeeds
        b2 = _Builder("intrusive_auto_ok")
        body2 = b2.scope(
            b2.node("intrusive-list-init", list="subs"),
            b2.node("intrusive-hook-init", hook="s1", link_mode="auto-unlink"),
            b2.node("intrusive-link", list="subs", hook="s1", requires=["list-alive", "hook-alive", "hook-unlinked"]),
            b2.node("intrusive-hook-destroy", hook="s1", link_mode="auto-unlink",
                    requires=["hook-alive", "owner-list-alive-if-linked"]),
            b2.node("intrusive-list-destroy", list="subs", requires=["list-alive", "list-empty"]),
            b2.ret(b2.lit(1)),
        )
        r2 = _make_report([{"id": "intrusive_auto_ok", "parameters": [], "result_type": U64, "body": body2}])
        _, _, mem2 = _check_correspondence(self, r2, "intrusive_auto_ok")
        self.assertEqual((mem2[0], mem2[1]), (1, 1))
        self.assertEqual(execute_source(r2, "c++23-dev", "intrusive_auto_ok", [])["outcome"], {"kind": "normal", "value": 1})

    def test_missing_unlink_on_destroy_double_link_and_nonempty_list_fail_closed(self):
        # Negative 1: safe-link hook destroyed while still linked -> status 5
        b1 = _Builder("intrusive_dangling_hook")
        body1 = b1.scope(
            b1.node("intrusive-list-init", list="q"),
            b1.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
            b1.node("intrusive-link", list="q", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
            b1.node("intrusive-hook-destroy", hook="w", link_mode="safe-link", requires=["hook-alive", "hook-unlinked"]),
            b1.ret(b1.lit(0)),
        )
        r1 = _make_report([{"id": "intrusive_dangling_hook", "parameters": [], "result_type": U64, "body": body1}])
        _, _, mem1 = _check_correspondence(self, r1, "intrusive_dangling_hook")
        self.assertEqual(mem1[0], 5)
        self.assertEqual(execute_source(r1, "c++23-dev", "intrusive_dangling_hook", [])["outcome"]["kind"], "invariant-failure")

        # Negative 2: single-list membership violation (linking already-linked hook to second list) -> status 5
        b2 = _Builder("intrusive_double_link")
        body2 = b2.scope(
            b2.node("intrusive-list-init", list="q1"),
            b2.node("intrusive-list-init", list="q2"),
            b2.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
            b2.node("intrusive-link", list="q1", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
            b2.node("intrusive-link", list="q2", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
            b2.ret(b2.lit(0)),
        )
        r2 = _make_report([{"id": "intrusive_double_link", "parameters": [], "result_type": U64, "body": body2}])
        _, _, mem2 = _check_correspondence(self, r2, "intrusive_double_link")
        self.assertEqual(mem2[0], 5)
        self.assertEqual(execute_source(r2, "c++23-dev", "intrusive_double_link", [])["outcome"]["kind"], "invariant-failure")

        # Negative 3: destroying nonempty list while waiter still linked -> status 5
        b3 = _Builder("intrusive_nonempty_list")
        body3 = b3.scope(
            b3.node("intrusive-list-init", list="q"),
            b3.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
            b3.node("intrusive-link", list="q", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
            b3.node("intrusive-list-destroy", list="q", requires=["list-alive", "list-empty"]),
            b3.ret(b3.lit(0)),
        )
        r3 = _make_report([{"id": "intrusive_nonempty_list", "parameters": [], "result_type": U64, "body": body3}])
        _, _, mem3 = _check_correspondence(self, r3, "intrusive_nonempty_list")
        self.assertEqual(mem3[0], 5)
        self.assertEqual(execute_source(r3, "c++23-dev", "intrusive_nonempty_list", [])["outcome"]["kind"], "invariant-failure")

        # Negative 4: unlinking from wrong list -> status 5
        b4 = _Builder("intrusive_wrong_unlink")
        body4 = b4.scope(
            b4.node("intrusive-list-init", list="q1"),
            b4.node("intrusive-list-init", list="q2"),
            b4.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
            b4.node("intrusive-link", list="q1", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
            b4.node("intrusive-unlink", list="q2", hook="w", requires=["list-alive", "hook-alive", "hook-linked-to-list"]),
            b4.ret(b4.lit(0)),
        )
        r4 = _make_report([{"id": "intrusive_wrong_unlink", "parameters": [], "result_type": U64, "body": body4}])
        _, _, mem4 = _check_correspondence(self, r4, "intrusive_wrong_unlink")
        self.assertEqual(mem4[0], 5)
        self.assertEqual(execute_source(r4, "c++23-dev", "intrusive_wrong_unlink", [])["outcome"]["kind"], "invariant-failure")

        # Negative 5: destroying a safe-link hook via mismatched auto-unlink mode fails closed across Reify, Emit, and Executor!
        b5 = _Builder("intrusive_mode_mismatch")
        body5 = b5.scope(
            b5.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
            b5.node("intrusive-hook-destroy", hook="w", link_mode="auto-unlink",
                    requires=["hook-alive", "owner-list-alive-if-linked"]),
            b5.ret(b5.lit(0)),
        )
        r5 = _make_report([{"id": "intrusive_mode_mismatch", "parameters": [], "result_type": U64, "body": body5}])
        with self.assertRaises(Unsupported):
            Reify(r5, "c++23-dev", "intrusive_mode_mismatch", {"types": [], "contracts": []})
        with self.assertRaises(Unsupported):
            Emit(r5, "c++23-dev", "intrusive_mode_mismatch", {"types": [], "contracts": []})
        self.assertEqual(execute_source(r5, "c++23-dev", "intrusive_mode_mismatch", [])["outcome"]["kind"], "undefined")


class VirtualAndCallbackDispatchTests(unittest.TestCase):
    def test_virtual_dispatch_with_explicit_contract_records_unresolved_override_assumptions(self):
        vcontract = build_virtual_contract(
            target_id="clang:task_run_and_dispose",
            target_usr="c:@S@task@F@run_and_dispose#",
            source=SOURCE,
            preconditions=["this != nullptr"],
            postconditions=["task_disposed"],
            modifies=[],
            noexcept=True,
            reentrancy="non-reentrant",
            frame_aliasing="disjoint-from-caller-frame",
            termination="caller-assumed-terminating",
            override_set_closed=False,
        )
        b = _Builder("vcall_ok")
        call = b.node(
            "virtual-dispatch-call",
            type_=VOID,
            target_id="clang:task_run_and_dispose",
            target_usr="c:@S@task@F@run_and_dispose#",
            receiver=b.lit(1, U64),
            arguments=[],
            contract=vcontract,
            caller_frame_guard="frame-released",
            unresolved_assumptions=[],
            outcomes=["normal", "terminate", "undefined"],
        )
        call["unresolved_assumptions"] = required_assumptions_for_dispatch(call)
        fn = {"id": "vcall_ok", "parameters": [], "result_type": U64,
              "body": b.scope(b.node("evaluate", expression=call), b.ret(b.lit(1)))}
        report = _make_report([fn])
        model, target, mem = _check_correspondence(self, report, "vcall_ok")
        self.assertEqual((mem[0], mem[1]), (1, 1))
        self.assertTrue(model.dispatch_assumptions)
        self.assertEqual(model.dispatch_assumptions, target.dispatch_assumptions)

        audit = assess_dispatch_obligations(fn)
        self.assertEqual(audit["status"], "conditional")
        self.assertEqual(audit["proof_ceiling"], "conditional")
        self.assertFalse(audit["unconditional_proof_allowed"])
        self.assertFalse(audit["used_as_axiom"])
        self.assertFalse(audit["discharged_by_safety"])
        self.assertFalse(audit["termination_proved"])
        self.assertEqual({a["kind"] for a in audit["unresolved_assumptions"]},
                         {"virtual-override-contract-assumption", "callback-termination-assumption"})

    def test_self_asserted_closed_override_set_remains_conditional_with_explicit_assumptions(self):
        vcontract = build_virtual_contract(
            target_id="clang:io_complete",
            target_usr="c:@S@io_completion@F@complete_with#l#",
            source=SOURCE,
            noexcept=True,
            termination="checked-implementation",
            override_set_closed=True,
            verified_overrides=[{
                "target_id": "clang:file_io_complete",
                "usr": "c:@S@file_io@F@complete_with#l#",
                "ir_fingerprint": "b" * 64,
                "proof_status": "proved",
            }],
        )
        b = _Builder("vcall_closed")
        call = b.node(
            "virtual-dispatch-call", type_=VOID,
            target_id="clang:io_complete", target_usr="c:@S@io_completion@F@complete_with#l#",
            receiver=b.lit(1, U64), arguments=[], contract=vcontract,
            caller_frame_guard="frame-released", unresolved_assumptions=[], outcomes=["normal"],
        )
        fn = {"id": "vcall_closed", "parameters": [], "result_type": U64,
              "body": b.scope(b.node("evaluate", expression=call), b.ret(b.lit(1)))}
        # Negative: omitting the closed-world/precondition assumption fails schema validation!
        with self.assertRaises(IRError):
            validate(_make_report([fn]))

        # Even with self-asserted override_set_closed=True + proof_status="proved", contract-abstracted dispatch
        # MUST remain conditional (unconditional_proof_allowed=False, termination_proved=False)!
        call["unresolved_assumptions"] = required_assumptions_for_dispatch(call)
        report = _make_report([fn])
        validate(report)
        audit = assess_dispatch_obligations(fn)
        self.assertEqual(audit["status"], "conditional")
        self.assertEqual(audit["proof_ceiling"], "conditional")
        self.assertFalse(audit["unconditional_proof_allowed"])
        self.assertFalse(audit["termination_proved"])
        self.assertFalse(audit["used_as_axiom"])
        self.assertEqual({a["kind"] for a in audit["unresolved_assumptions"]},
                         {"virtual-closed-world-and-precondition-assumption"})

    def test_nonempty_modifies_bounded_reentrancy_and_bool_returning_dispatch(self):
        # 1. Nonempty modifies footprint fails closed in Reify, Emit, execute, and audit!
        mod_cb = build_callback_contract(
            target_id="cb:mut", target_usr="c:@S@fn@F@op#", source=SOURCE,
            modifies=["state.count"], noexcept=True, reentrancy="non-reentrant",
            frame_aliasing="disjoint-from-caller-frame",
        )
        b_mod = _Builder("cb_modifies")
        c_mod = b_mod.node(
            "callback-dispatch-call", type_=VOID, callback_slot="cb", target_usr="c:@S@fn@F@op#",
            target_callable=b_mod.lit(1, U64), arguments=[], contract=mod_cb,
            caller_frame_guard="frame-released", nullable=False,
            unresolved_assumptions=[], outcomes=["normal"],
        )
        c_mod["unresolved_assumptions"] = required_assumptions_for_dispatch(c_mod)
        fn_mod = {"id": "cb_modifies", "parameters": [], "result_type": U64,
                  "body": b_mod.scope(b_mod.node("evaluate", expression=c_mod), b_mod.ret(b_mod.lit(1)))}
        r_mod = _make_report([fn_mod])
        validate(r_mod)
        audit_mod = assess_dispatch_obligations(fn_mod)
        self.assertEqual(audit_mod["status"], "rejected")
        self.assertEqual(audit_mod["violations"][0]["kind"], "unsupported-dispatch-modifies-footprint")
        with self.assertRaises(Unsupported):
            Reify(r_mod, "c++23-dev", "cb_modifies", {"types": [], "contracts": []})
        with self.assertRaises(Unsupported):
            Emit(r_mod, "c++23-dev", "cb_modifies", {"types": [], "contracts": []})
        self.assertEqual(execute_source(r_mod, "c++23-dev", "cb_modifies", [])["outcome"]["kind"], "incomplete")

        # 2. bounded-reentrant rejected on frame-borrowed!
        br_cb = build_callback_contract(
            target_id="cb:br", target_usr="c:@S@fn@F@op#", source=SOURCE,
            noexcept=True, reentrancy="bounded-reentrant", frame_aliasing="disjoint-from-caller-frame",
        )
        b_br = _Builder("cb_bounded_reentrant")
        c_br = b_br.node(
            "callback-dispatch-call", type_=VOID, callback_slot="cb", target_usr="c:@S@fn@F@op#",
            target_callable=b_br.lit(1, U64), arguments=[], contract=br_cb,
            caller_frame_guard="frame-borrowed", nullable=False,
            unresolved_assumptions=[], outcomes=["normal"],
        )
        c_br["unresolved_assumptions"] = required_assumptions_for_dispatch(c_br)
        fn_br = {"id": "cb_bounded_reentrant", "parameters": [], "result_type": U64,
                 "body": b_br.scope(b_br.node("evaluate", expression=c_br), b_br.ret(b_br.lit(1)))}
        r_br = _make_report([fn_br])
        _, _, mem_br = _check_correspondence(self, r_br, "cb_bounded_reentrant")
        self.assertEqual(mem_br[0], 5)
        self.assertEqual(execute_source(r_br, "c++23-dev", "cb_bounded_reentrant", [])["outcome"]["kind"], "invariant-failure")
        self.assertEqual(assess_dispatch_obligations(fn_br)["status"], "rejected")

        # 3. bool-returning dispatch has exact Algebra vs Rattle cell-for-cell correspondence!
        bool_cb = build_callback_contract(
            target_id="cb:bool", target_usr="c:@S@pred@F@op#", source=SOURCE,
            noexcept=True, reentrancy="non-reentrant", frame_aliasing="disjoint-from-caller-frame",
        )
        b_bool = _Builder("cb_bool")
        c_bool = b_bool.node(
            "callback-dispatch-call", type_=BOOL, callback_slot="pred", target_usr="c:@S@pred@F@op#",
            target_callable=b_bool.lit(1, U64), arguments=[], contract=bool_cb,
            caller_frame_guard="frame-released", nullable=False,
            unresolved_assumptions=[], outcomes=["normal"],
        )
        c_bool["unresolved_assumptions"] = required_assumptions_for_dispatch(c_bool)
        r_bool = _make_report([{"id": "cb_bool", "parameters": [], "result_type": BOOL,
                                "body": b_bool.scope(b_bool.ret(c_bool))}])
        for raw, expected in ((0, 0), (1, 1), (7, 1)):
            _, _, mem_b = _check_correspondence(self, r_bool, "cb_bool", input_values=[raw])
            self.assertEqual((mem_b[0], mem_b[1]), (1, expected))

    def test_missing_or_withdrawn_contract_fails_closed_and_never_becomes_silent_axiom(self):
        b = _Builder("cb_missing")
        call = b.node(
            "callback-dispatch-call", type_=U64,
            callback_slot="fn0", target_usr="c:@S@noncopyable_function@F@operator()#",
            target_callable=b.lit(1, U64), arguments=[], contract=None,
            caller_frame_guard="frame-released", nullable=True,
            unresolved_assumptions=[], outcomes=["normal", "exception", "incomplete"],
        )
        # Negative A: omitting mandatory missing-callback-contract assumption fails schema validation.
        fn = {"id": "cb_missing", "parameters": [], "result_type": U64, "body": b.scope(b.ret(call))}
        with self.assertRaises(IRError):
            validate(_make_report([fn]))

        # Negative B: even with explicit assumption recorded, missing contract MUST fail closed in audit/Reify/Emit/execute!
        call["unresolved_assumptions"] = required_assumptions_for_dispatch(call)
        report = _make_report([fn])
        validate(report)
        audit = assess_dispatch_obligations(fn)
        self.assertEqual(audit["status"], "rejected")
        self.assertFalse(audit["unconditional_proof_allowed"])
        self.assertFalse(audit["used_as_axiom"])
        self.assertEqual(audit["violations"][0]["kind"], "missing-dispatch-contract")
        with self.assertRaises(Unsupported):
            Reify(report, "c++23-dev", "cb_missing", {"types": [], "contracts": []})
        with self.assertRaises(Unsupported):
            Emit(report, "c++23-dev", "cb_missing", {"types": [], "contracts": []})
        self.assertEqual(execute_source(report, "c++23-dev", "cb_missing", [])["outcome"]["kind"], "incomplete")

    def test_reentrancy_frame_aliasing_unbounded_and_null_callback_negative_controls(self):
        # Negative 1: arbitrary reentrancy / frame aliasing while caller frame is borrowed -> status 5 & rejected audit
        unsafe_cb = build_callback_contract(
            target_id="cb:user", target_usr="c:@S@noncopyable_function@F@operator()#",
            source=SOURCE, noexcept=False, reentrancy="arbitrary",
            frame_aliasing="may-alias-caller-frame", termination="unbounded",
        )
        b = _Builder("cb_reentrant")
        call = b.node(
            "callback-dispatch-call", type_=U64,
            callback_slot="cb", target_usr="c:@S@noncopyable_function@F@operator()#",
            target_callable=b.lit(1, U64), arguments=[], contract=unsafe_cb,
            caller_frame_guard="frame-borrowed", nullable=True,
            unresolved_assumptions=[], outcomes=["normal", "exception"],
        )
        call["unresolved_assumptions"] = required_assumptions_for_dispatch(call)
        fn = {"id": "cb_reentrant", "parameters": [], "result_type": U64, "body": b.scope(b.ret(call))}
        report = _make_report([fn])
        _, _, mem = _check_correspondence(self, report, "cb_reentrant", input_values=[0, 13])
        self.assertEqual(mem[0], 5)  # invariant/ownership violation
        self.assertEqual(execute_source(report, "c++23-dev", "cb_reentrant", [])["outcome"]["kind"], "invariant-failure")
        audit = assess_dispatch_obligations(fn)
        self.assertEqual(audit["status"], "rejected")
        self.assertFalse(audit["termination_proved"])
        self.assertEqual(audit["violations"][0]["kind"], "reentrancy-frame-aliasing-violation")
        self.assertIn("callback-nontermination-boundary", {a["kind"] for a in audit["unresolved_assumptions"]})

        # Negative 2: null callable target with valid safe contract -> status 4 (UB)
        safe_cb = build_callback_contract(
            target_id="cb:safe", target_usr="c:@S@noncopyable_function@F@operator()#",
            source=SOURCE, noexcept=False, reentrancy="non-reentrant",
            frame_aliasing="disjoint-from-caller-frame", termination="caller-assumed-terminating",
        )
        b2 = _Builder("cb_null")
        call2 = b2.node(
            "callback-dispatch-call", type_=U64,
            callback_slot="cb", target_usr="c:@S@noncopyable_function@F@operator()#",
            target_callable=b2.lit(0, U64), arguments=[], contract=safe_cb,
            caller_frame_guard="frame-borrowed", nullable=True,
            unresolved_assumptions=[], outcomes=["normal", "exception"],
        )
        call2["unresolved_assumptions"] = required_assumptions_for_dispatch(call2)
        r2 = _make_report([{"id": "cb_null", "parameters": [], "result_type": U64, "body": b2.scope(b2.ret(call2))}])
        _, _, mem2 = _check_correspondence(self, r2, "cb_null", input_values=[0, 5])
        self.assertEqual(mem2[0], 4)
        self.assertEqual(execute_source(r2, "c++23-dev", "cb_null", [])["outcome"]["kind"], "undefined")

        # Positive throwing branch on non-noexcept callback -> status 2 (exception) in BOTH Algebra and Rattle!
        b3 = _Builder("cb_throw_branch")
        call3 = b3.node(
            "callback-dispatch-call", type_=U64,
            callback_slot="cb", target_usr="c:@S@noncopyable_function@F@operator()#",
            target_callable=b3.lit(1, U64), arguments=[], contract=safe_cb,
            caller_frame_guard="frame-borrowed", nullable=True,
            unresolved_assumptions=[], outcomes=["normal", "exception"],
        )
        call3["unresolved_assumptions"] = required_assumptions_for_dispatch(call3)
        r3 = _make_report([{"id": "cb_throw_branch", "parameters": [], "result_type": U64, "body": b3.scope(b3.ret(call3))}])
        _, _, mem_normal = _check_correspondence(self, r3, "cb_throw_branch", input_values=[0, 55])
        self.assertEqual((mem_normal[0], mem_normal[1]), (1, 55))
        _, _, mem_throw = _check_correspondence(self, r3, "cb_throw_branch", input_values=[1, 55])
        self.assertEqual(mem_throw[0], 2)

        # Negative 3: tampered contract fingerprint or unproved checked-implementation claim rejected
        tampered = copy.deepcopy(safe_cb)
        tampered["noexcept"] = True
        with self.assertRaises(IRError):
            validate_dispatch_contract(tampered)
        with self.assertRaises(IRError):
            build_callback_contract(
                target_id="cb:fake", target_usr="c:@S@f@F@op#", source=SOURCE,
                termination="checked-implementation", verified_implementation=None,
            )


class UnwindingBoundaryTests(unittest.TestCase):
    def _record_type(self, name="Guard", dtor="clang:Guard_dtor"):
        usr = f"c:@S@{name}"
        return {
            "kind": "record",
            "id": hashlib.sha256((usr + "|" + name).encode()).hexdigest(),
            "usr": usr,
            "cpp": name,
            "fields": [],
            "destructor": dtor,
        }

    def _throwing_fn_with_two_guards(self, *, noexcept=False, dtor_noexcept=True):
        rec = self._record_type()
        b = _Builder("unwind_fn")
        g1_var = {"id": "unwind_fn/g1", "name": "g1", "type": rec, "source": SOURCE}
        g2_var = {"id": "unwind_fn/g2", "name": "g2", "type": rec, "source": SOURCE}

        def make_construct(var):
            ref_ctor = b.node("record-reference", type_=rec, variable=var["id"])
            ref_dtor_recv = b.node("record-reference", type_=rec, variable=var["id"])
            ref_dtor_arg = b.node("record-reference", type_=rec, variable=var["id"])
            inv = b.node("call", type_=VOID, target="clang:Guard_ctor", arguments=[ref_ctor],
                         outcomes=["normal"], evaluation="pure-arguments")
            dtor_call = b.node("call", type_=VOID, target="clang:Guard_dtor", arguments=[ref_dtor_arg],
                               outcomes=["normal", "exception"], evaluation="pure-arguments")
            cleanup = b.node("destroy", type_=VOID, receiver=ref_dtor_recv, invocation=dtor_call,
                             requires=["record-alive", "destructor-not-already-started"])
            return b.node("construct", variable=var, invocation=inv, cleanup=cleanup,
                          partial_construction="recursive-completed-subobjects")

        c1 = make_construct(g1_var)
        c2 = make_construct(g2_var)
        thr = b.node("evaluate", expression=b.node(
            "throw", value=b.lit(7, U32), exception_type=U32,
            outcomes=["exception", "terminate-on-exception-storage-failure"],
            lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"},
        ))
        fn = {"id": "unwind_fn", "parameters": [], "result_type": U64, "noexcept": noexcept,
              "body": b.scope(c1, c2, thr, b.ret(b.lit(0)))}
        ctor = {"id": "clang:Guard_ctor", "noexcept": True, "body": None}
        dtor = {"id": "clang:Guard_dtor", "noexcept": dtor_noexcept, "body": None}
        return fn, {"clang:Guard_ctor": ctor, "clang:Guard_dtor": dtor}, c1["cleanup"]["id"], c2["cleanup"]["id"]

    def test_throwing_path_cleanups_noexcept_and_double_exception_edges(self):
        fn, fns, d1, d2 = self._throwing_fn_with_two_guards(noexcept=False, dtor_noexcept=True)
        graph = extract_unwinding_graph(fn, functions_by_id=fns)
        validate_unwinding_graph(graph, function=fn)
        cleanup_edges = [e for e in graph["edges"] if e["kind"] == "cleanup-unwind"]
        # Reverse order: g2 destroyed BEFORE g1!
        self.assertEqual([e["to"] for e in cleanup_edges], [d2, d1])
        self.assertTrue(any(e["kind"] == "unwind" and e["to"] == "exit:exception" for e in graph["edges"]))
        res = check_unwinding_obligations(fn, functions_by_id=fns, graph=graph)
        self.assertEqual(res["status"], "checked")
        self.assertEqual(res["violations"], [])

        # noexcept(true) function routes uncaught throw to noexcept-terminate, never exit:exception!
        fn_ne, fns_ne, _, _ = self._throwing_fn_with_two_guards(noexcept=True, dtor_noexcept=True)
        g_ne = extract_unwinding_graph(fn_ne, functions_by_id=fns_ne)
        validate_unwinding_graph(g_ne, function=fn_ne)
        self.assertTrue(any(e["kind"] == "noexcept-terminate" and e["to"] == "exit:terminate" for e in g_ne["edges"]))
        self.assertFalse(any(e["kind"] == "unwind" and e["to"] == "exit:exception" for e in g_ne["edges"]))

        # Throwing destructor during unwinding produces double-exception-terminate edges!
        fn_dbl, fns_dbl, _, _ = self._throwing_fn_with_two_guards(noexcept=False, dtor_noexcept=False)
        g_dbl = extract_unwinding_graph(fn_dbl, functions_by_id=fns_dbl)
        self.assertTrue(any(e["kind"] == "double-exception-terminate" for e in g_dbl["edges"]))

    def test_dropped_destructor_cleanup_on_throwing_edge_fails_closed(self):
        fn, fns, d1, d2 = self._throwing_fn_with_two_guards(noexcept=False, dtor_noexcept=True)
        graph = extract_unwinding_graph(fn, functions_by_id=fns)
        # Drop cleanup edge for d1 (g1) on the throwing path and re-seal graph.
        mutated = copy.deepcopy(graph)
        mutated["edges"] = [e for e in mutated["edges"] if e["to"] != d1]
        for e in mutated["edges"]:
            if e["from"] == d1:
                e["from"] = d2
        mutated["fingerprint"] = digest({k: v for k, v in mutated.items() if k != "fingerprint"})
        res = check_unwinding_obligations(fn, functions_by_id=fns, graph=mutated)
        self.assertEqual(res["status"], "violated")
        self.assertEqual(res["violations"][0]["kind"], "dropped-cleanup-on-unwind")
        self.assertEqual(res["violations"][0]["missing_cleanups"], [d1])

    def test_noexcept_escape_and_no_terminate_contract_violation_fail_closed(self):
        fn_ne, fns_ne, _, _ = self._throwing_fn_with_two_guards(noexcept=True, dtor_noexcept=True)
        g_ne = extract_unwinding_graph(fn_ne, functions_by_id=fns_ne)
        # Negative 1: contract requires no_terminate=True on noexcept fn that can throw -> violated!
        res = check_unwinding_obligations(fn_ne, functions_by_id=fns_ne, graph=g_ne, contract={"no_terminate": True})
        self.assertEqual(res["status"], "violated")
        self.assertEqual(res["violations"][0]["kind"], "noexcept-terminate-contract-violation")

        # Negative 2: illegal escaping unwind edge across noexcept boundary fails validation!
        bad = copy.deepcopy(g_ne)
        for e in bad["edges"]:
            if e["kind"] == "noexcept-terminate":
                e["kind"] = "unwind"
                e["to"] = "exit:exception"
        bad["fingerprint"] = digest({k: v for k, v in bad.items() if k != "fingerprint"})
        with self.assertRaises(IRError):
            validate_unwinding_graph(bad, function=fn_ne)

    def test_dangling_intrusive_hook_on_throwing_path_fails_closed(self):
        b = _Builder("unwind_hook")
        thr = b.node("evaluate", expression=b.node(
            "throw", value=b.lit(1, U32), exception_type=U32,
            outcomes=["exception", "terminate-on-exception-storage-failure"],
            lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"},
        ))
        fn = {"id": "unwind_hook", "parameters": [], "result_type": U64, "noexcept": False,
              "body": b.scope(
                  b.node("intrusive-list-init", list="q"),
                  b.node("intrusive-hook-init", hook="w", link_mode="safe-link"),
                  b.node("intrusive-link", list="q", hook="w", requires=["list-alive", "hook-alive", "hook-unlinked"]),
                  thr,
                  b.ret(b.lit(0)),
              )}
        res = check_unwinding_obligations(fn)
        self.assertEqual(res["status"], "violated")
        self.assertEqual(res["violations"][0]["kind"], "dangling-intrusive-hook-on-unwind")
        self.assertEqual(res["violations"][0]["hooks"], ["w"])

    def test_unwinding_handler_type_matching_branch_union_hook_move_and_dropped_edges(self):
        # 1. Mismatched catch type inside noexcept: try { throw 3u; } catch (unsigned long) {} -> MUST reach noexcept-terminate!
        b1 = _Builder("catch_mismatch")
        thr1 = b1.node("evaluate", expression=b1.node(
            "throw", value=b1.lit(3, U32), exception_type=U32,
            outcomes=["exception", "terminate-on-exception-storage-failure"],
            lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"},
        ))
        h_u64 = b1.node("catch", variable={"id": "catch_mismatch/e", "name": "e", "type": U64, "source": SOURCE},
                        exception_type=U64, body=b1.scope(b1.ret(b1.lit(9))))
        fn1 = {"id": "catch_mismatch", "parameters": [], "result_type": U64, "noexcept": True,
               "body": b1.scope(b1.node("try", body=b1.scope(thr1), handlers=[h_u64]), b1.ret(b1.lit(0)))}
        g1 = extract_unwinding_graph(fn1)
        self.assertFalse(any(e["kind"] == "catch-handle" for e in g1["edges"]))
        self.assertTrue(any(e["kind"] == "noexcept-terminate" for e in g1["edges"]))
        self.assertEqual(check_unwinding_obligations(fn1, graph=g1, contract={"no_terminate": True})["status"], "violated")

        # 2. Sequential handlers: first mismatches (U64), second matches (U32) -> definitely caught, NO noexcept-terminate!
        b2 = _Builder("catch_second")
        thr2 = b2.node("evaluate", expression=b2.node(
            "throw", value=b2.lit(3, U32), exception_type=U32,
            outcomes=["exception", "terminate-on-exception-storage-failure"],
            lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"},
        ))
        h1 = b2.node("catch", variable={"id": "catch_second/e1", "name": "e1", "type": U64, "source": SOURCE},
                     exception_type=U64, body=b2.scope(b2.ret(b2.lit(1))))
        h2 = b2.node("catch", variable={"id": "catch_second/e2", "name": "e2", "type": U32, "source": SOURCE},
                     exception_type=U32, body=b2.scope(b2.ret(b2.lit(2))))
        fn2 = {"id": "catch_second", "parameters": [], "result_type": U64, "noexcept": True,
               "body": b2.scope(b2.node("try", body=b2.scope(thr2), handlers=[h1, h2]), b2.ret(b2.lit(0)))}
        g2 = extract_unwinding_graph(fn2)
        self.assertEqual([e["to"] for e in g2["edges"] if e["kind"] == "catch-handle"], [h2["id"]])
        self.assertFalse(any(e["kind"] == "noexcept-terminate" for e in g2["edges"]))

        # 3. Unknown-exception call inside non-catch-all try block inside noexcept -> MUST STILL reach noexcept-terminate!
        b3 = _Builder("catch_non_all")
        call_throw = b3.node("evaluate", expression=b3.node(
            "call", type_=VOID, target="clang:ext_throw", arguments=[],
            outcomes=["normal", "exception"], evaluation="pure-arguments",
        ))
        h3 = b3.node("catch", variable={"id": "catch_non_all/e", "name": "e", "type": U32, "source": SOURCE},
                     exception_type=U32, body=b3.scope(b3.ret(b3.lit(1))))
        fn3 = {"id": "catch_non_all", "parameters": [], "result_type": U64, "noexcept": True,
               "body": b3.scope(b3.node("try", body=b3.scope(call_throw), handlers=[h3]), b3.ret(b3.lit(0)))}
        g3 = extract_unwinding_graph(fn3)
        self.assertTrue(any(e["kind"] == "catch-handle" for e in g3["edges"]))
        self.assertTrue(any(e["kind"] == "noexcept-terminate" for e in g3["edges"]))

        # 4. Branch union & intrusive-hook-move on throwing path -> flags dangling safe-link hook!
        b4 = _Builder("hook_branch_move")
        thr4 = b4.node("evaluate", expression=b4.node(
            "throw", value=b4.lit(1, U32), exception_type=U32,
            outcomes=["exception", "terminate-on-exception-storage-failure"],
            lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"},
        ))
        fn4 = {"id": "hook_branch_move", "parameters": [], "result_type": U64, "noexcept": False,
               "body": b4.scope(
                   b4.node("intrusive-list-init", list="q"),
                   b4.node("intrusive-hook-init", hook="h1", link_mode="safe-link"),
                   b4.node("intrusive-hook-init", hook="h2", link_mode="safe-link"),
                   b4.node("if", condition=b4.lit(1, BOOL),
                           then=b4.scope(
                               b4.node("intrusive-link", list="q", hook="h1", requires=["list-alive", "hook-alive", "hook-unlinked"]),
                               b4.node("intrusive-hook-move", dst="h2", src="h1", requires=["src-alive", "dst-alive", "dst-unlinked"]),
                           ),
                           **{"else": None}),
                   thr4,
                   b4.ret(b4.lit(0)),
               )}
        res4 = check_unwinding_obligations(fn4)
        self.assertEqual(res4["status"], "violated")
        self.assertEqual(res4["violations"][0]["kind"], "dangling-intrusive-hook-on-unwind")
        self.assertEqual(res4["violations"][0]["hooks"], ["h2"])

        # 5. Dropping double-exception-terminate or escaping unwind edge fails closed!
        fn_dbl, fns_dbl, _, _ = self._throwing_fn_with_two_guards(noexcept=False, dtor_noexcept=False)
        g_dbl = extract_unwinding_graph(fn_dbl, functions_by_id=fns_dbl)
        dropped_dbl = copy.deepcopy(g_dbl)
        dropped_dbl["edges"] = [e for e in dropped_dbl["edges"] if e["kind"] != "double-exception-terminate"]
        dropped_dbl["fingerprint"] = digest({k: v for k, v in dropped_dbl.items() if k != "fingerprint"})
        res_dbl = check_unwinding_obligations(fn_dbl, functions_by_id=fns_dbl, graph=dropped_dbl)
        self.assertEqual(res_dbl["status"], "violated")
        self.assertIn("dropped-double-exception-terminate-edge", {v["kind"] for v in res_dbl["violations"]})

        dropped_esc = copy.deepcopy(g_dbl)
        dropped_esc["edges"] = [e for e in dropped_esc["edges"] if e["kind"] != "unwind"]
        dropped_esc["fingerprint"] = digest({k: v for k, v in dropped_esc.items() if k != "fingerprint"})
        res_esc = check_unwinding_obligations(fn_dbl, functions_by_id=fns_dbl, graph=dropped_esc)
        self.assertEqual(res_esc["status"], "violated")
        self.assertIn("dropped-escaping-unwind-edge", {v["kind"] for v in res_esc["violations"]})

    def test_noexcept_boundary_matches_algebra_and_rattle_terminate_status(self):
        b = _Builder("ne_term")
        thr = b.node("evaluate", expression=b.node(
            "throw", value=b.lit(3, U32), exception_type=U32,
            outcomes=["exception", "terminate-on-exception-storage-failure"],
            lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"},
        ))
        fn = {"id": "ne_term", "parameters": [], "result_type": U64, "noexcept": True,
              "body": b.scope(thr, b.ret(b.lit(0)))}
        graph = extract_unwinding_graph(fn)
        fn["body"] = b.node("unwinding-boundary", body=fn["body"], graph=graph)
        report = _make_report([fn])
        # Both exception-storage-failure=0 (caught by noexcept -> status 3) and =1 (storage failure -> status 3)
        for choice in (0, 1):
            _, _, mem = _check_correspondence(self, report, "ne_term", input_values=[choice])
            self.assertEqual(mem[0], 3)
        self.assertEqual(execute_source(report, "c++23-dev", "ne_term", [])["outcome"]["kind"], "terminate")

    def test_mixed_caught_and_uncaught_throws_with_inner_and_outer_guards(self):
        rec = self._record_type()
        b = _Builder("mixed_try")

        def make_construct(var_name):
            var = {"id": f"mixed_try/{var_name}", "name": var_name, "type": rec, "source": SOURCE}
            ref_ctor = b.node("record-reference", type_=rec, variable=var["id"])
            ref_dtor_recv = b.node("record-reference", type_=rec, variable=var["id"])
            ref_dtor_arg = b.node("record-reference", type_=rec, variable=var["id"])
            inv = b.node("call", type_=VOID, target="clang:Guard_ctor", arguments=[ref_ctor],
                         outcomes=["normal"], evaluation="pure-arguments")
            dtor_call = b.node("call", type_=VOID, target="clang:Guard_dtor", arguments=[ref_dtor_arg],
                               outcomes=["normal"], evaluation="pure-arguments")
            cleanup = b.node("destroy", type_=VOID, receiver=ref_dtor_recv, invocation=dtor_call,
                             requires=["record-alive", "destructor-not-already-started"])
            return b.node("construct", variable=var, invocation=inv, cleanup=cleanup,
                          partial_construction="recursive-completed-subobjects")

        c_outer = make_construct("g_outer")
        c_inner = make_construct("g_inner")
        thr_caught = b.node("throw", value=b.lit(1, U32), exception_type=U32,
                            outcomes=["exception", "terminate-on-exception-storage-failure"],
                            lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"})
        thr_uncaught = b.node("throw", value=b.lit(2, U64), exception_type=U64,
                              outcomes=["exception", "terminate-on-exception-storage-failure"],
                              lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"})
        h_u32 = b.node("catch", variable={"id": "mixed_try/e", "name": "e", "type": U32, "source": SOURCE},
                       exception_type=U32, body=b.scope(b.ret(b.lit(10))))
        fn = {
            "id": "mixed_try", "parameters": [], "result_type": U64, "noexcept": False,
            "body": b.scope(
                c_outer,
                b.node("try",
                       body=b.scope(
                           c_inner,
                           b.node("if", condition=b.lit(1, BOOL),
                                  then=b.scope(b.node("evaluate", expression=thr_caught)),
                                  **{"else": b.scope(b.node("evaluate", expression=thr_uncaught))}),
                       ),
                       handlers=[h_u32]),
                b.ret(b.lit(0)),
            ),
        }
        fns = {"clang:Guard_ctor": {"id": "clang:Guard_ctor", "noexcept": True, "body": None},
               "clang:Guard_dtor": {"id": "clang:Guard_dtor", "noexcept": True, "body": None}}
        graph = extract_unwinding_graph(fn, functions_by_id=fns)
        # Caught throw only requires inner cleanup; uncaught throw requires inner then outer cleanup.
        self.assertEqual([c["cleanup_node"] for c in graph["required_cleanups_by_site"][thr_caught["id"]]],
                         [c_inner["cleanup"]["id"]])
        self.assertEqual([c["cleanup_node"] for c in graph["required_cleanups_by_site"][thr_uncaught["id"]]],
                         [c_inner["cleanup"]["id"], c_outer["cleanup"]["id"]])
        res = check_unwinding_obligations(fn, functions_by_id=fns, graph=graph)
        self.assertEqual(res["status"], "checked")
        self.assertEqual(res["violations"], [])

        # Negative control: injecting a spurious cleanup-unwind edge fails closed!
        spurious = copy.deepcopy(graph)
        spurious["edges"].append({
            "id": "mixed_try/edge/spurious", "kind": "cleanup-unwind",
            "from": thr_caught["id"], "to": c_outer["cleanup"]["id"],
            "source": SOURCE, "reason": "spurious", "cleanup": None,
        })
        spurious["fingerprint"] = digest({k: v for k, v in spurious.items() if k != "fingerprint"})
        res_spurious = check_unwinding_obligations(fn, functions_by_id=fns, graph=spurious)
        self.assertEqual(res_spurious["status"], "violated")
        self.assertIn("unexpected-cleanup-on-unwind", {v["kind"] for v in res_spurious["violations"]})

    def test_try_thrown_hooks_and_while_loop_three_hook_move_chain(self):
        # 1. Hook linked before a throw and unlinked later on the normal path of a try body MUST be flagged
        #    on throws inside catch AND after try/catch!
        b = _Builder("try_hook_leak")
        call_may_throw = b.node("evaluate", expression=b.node(
            "call", type_=VOID, target="clang:may_throw", arguments=[],
            outcomes=["normal", "exception"], evaluation="pure-arguments",
        ))
        thr_in_catch = b.node("throw", value=b.lit(1, U32), exception_type=U32,
                              outcomes=["exception", "terminate-on-exception-storage-failure"],
                              lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"})
        thr_after = b.node("throw", value=b.lit(2, U32), exception_type=U32,
                           outcomes=["exception", "terminate-on-exception-storage-failure"],
                           lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"})
        catch_all = b.node("catch", variable=None, exception_type=None,
                           body=b.scope(
                               b.node("if", condition=b.lit(1, BOOL),
                                      then=b.scope(b.node("evaluate", expression=thr_in_catch)),
                                      **{"else": None}),
                           ))
        fn = {
            "id": "try_hook_leak", "parameters": [], "result_type": U64, "noexcept": False,
            "body": b.scope(
                b.node("intrusive-list-init", list="q"),
                b.node("intrusive-hook-init", hook="h1", link_mode="safe-link"),
                b.node("try",
                       body=b.scope(
                           b.node("intrusive-link", list="q", hook="h1", requires=["list-alive", "hook-alive", "hook-unlinked"]),
                           call_may_throw,
                           b.node("intrusive-unlink", list="q", hook="h1", requires=["list-alive", "hook-alive", "hook-linked-to-list"]),
                       ),
                       handlers=[catch_all]),
                b.node("evaluate", expression=thr_after),
                b.ret(b.lit(0)),
            ),
        }
        res = check_unwinding_obligations(fn)
        self.assertEqual(res["status"], "violated")
        flagged_by_site = {v["throwing_node"]: v["hooks"] for v in res["violations"]
                           if v["kind"] == "dangling-intrusive-hook-on-unwind"}
        self.assertIn(thr_in_catch["id"], flagged_by_site)
        self.assertEqual(flagged_by_site[thr_in_catch["id"]], ["h1"])
        self.assertIn(thr_after["id"], flagged_by_site)
        self.assertEqual(flagged_by_site[thr_after["id"]], ["h1"])

        # 2. 3-hook while-loop move chain (h3 <- h2; h2 <- h1; link h1) requires >2 iterations to converge!
        b2 = _Builder("while_3hook")
        thr_post = b2.node("throw", value=b2.lit(5, U32), exception_type=U32,
                           outcomes=["exception", "terminate-on-exception-storage-failure"],
                           lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"})
        fn2 = {
            "id": "while_3hook", "parameters": [], "result_type": U64, "noexcept": False,
            "body": b2.scope(
                b2.node("intrusive-list-init", list="q"),
                b2.node("intrusive-hook-init", hook="h1", link_mode="safe-link"),
                b2.node("intrusive-hook-init", hook="h2", link_mode="safe-link"),
                b2.node("intrusive-hook-init", hook="h3", link_mode="safe-link"),
                b2.node("while", condition=b2.lit(1, BOOL),
                        body=b2.scope(
                            b2.node("intrusive-hook-move", dst="h3", src="h2", requires=["src-alive", "dst-alive", "dst-unlinked"]),
                            b2.node("intrusive-hook-move", dst="h2", src="h1", requires=["src-alive", "dst-alive", "dst-unlinked"]),
                            b2.node("intrusive-link", list="q", hook="h1", requires=["list-alive", "hook-alive", "hook-unlinked"]),
                        )),
                b2.node("evaluate", expression=thr_post),
                b2.ret(b2.lit(0)),
            ),
        }
        res2 = check_unwinding_obligations(fn2)
        self.assertEqual(res2["status"], "violated")
        post_v = [v for v in res2["violations"]
                  if v["kind"] == "dangling-intrusive-hook-on-unwind" and v["throwing_node"] == thr_post["id"]]
        self.assertEqual(len(post_v), 1)
        self.assertEqual(post_v[0]["hooks"], ["h1", "h2", "h3"])


if __name__ == "__main__":
    unittest.main()
