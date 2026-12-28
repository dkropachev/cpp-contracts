"""HOST-only soundness, freshness, receipt and propagation guards for #15."""
import copy
import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory.extract import digest
from cpp_contracts.preservation import builtin, check, operand
from cpp_contracts.preservation.generate import AstModel, Unsupported
from cpp_contracts.preservation.state import AstState
from cpp_contracts.verification.check import VerificationError, file_hash, provenance


U32 = {"clang_kind": 9, "spelling": "unsigned int", "bytes": 4, "volatile": False}
U64 = {"clang_kind": 10, "spelling": "unsigned long", "bytes": 8, "volatile": False}
BOOL = {"clang_kind": 3, "spelling": "bool", "bytes": 1, "volatile": False}
S32 = {"clang_kind": 17, "spelling": "int", "bytes": 4, "volatile": False}
VOL_U32 = {**U32, "volatile": True}
NULL_T = {"clang_kind": 24, "spelling": "std::nullptr_t", "bytes": 8, "volatile": False}
LOC = {"file": "unit.cc", "line": 1, "column": 1, "offset": 0}
SRC = {"begin": LOC, "end": LOC}


def lit(value, type_=U32):
    return {"kind": "IntegerLiteral", "source": SRC, "type": type_, "tokens": [str(value)],
            "children": [], "literal": value}


def parm(name, offset, type_=U32):
    loc = {**LOC, "offset": offset}
    return {"kind": "ParmDecl", "source": {"begin": loc, "end": loc}, "type": type_,
            "tokens": [type_["spelling"], name], "children": [], "declaration": loc,
            "declaration_kind": "ParmDecl", "declaration_usr": "c:@parm@" + name,
            "declaration_name": name}


def ref(decl, kind="ParmDecl"):
    return {"kind": "DeclRefExpr", "source": decl["source"], "type": decl["type"],
            "tokens": [decl["declaration_name"]], "children": [], "declaration": decl["declaration"],
            "declaration_kind": kind, "declaration_usr": decl["declaration_usr"],
            "declaration_name": decl["declaration_name"]}


def function_observation(statements, *, parameters=None, result_type=U32, noexcept=False):
    parameters = [] if parameters is None else parameters
    body = {"kind": "CompoundStmt", "source": SRC, "type": {"clang_kind": 0, "spelling": "", "bytes": None, "volatile": False},
            "tokens": [], "children": statements}
    tree = {"kind": "FunctionDecl", "source": SRC, "type": result_type, "tokens": [],
            "children": [*parameters, body]}
    return {"target_id": "clang:" + "1" * 64, "context": "ctx0", "arguments": [],
            "parsed_buffers": [], "is_lambda": False, "result_type": result_type,
            "noexcept": noexcept, "record_owner": None, "tree": tree}


class SoundnessGuardTests(unittest.TestCase):
    def test_scalar_conditional_applies_branch_conversion_and_rejects_bad_branch_type(self):
        p = parm("x", 10, U32)
        cond_node = {"kind": "ConditionalOperator", "source": SRC, "type": U64, "tokens": [],
                     "children": [ref(p), lit(1, U32), lit(2, U64)]}
        ret = {"kind": "ReturnStmt", "source": SRC, "type": U64, "tokens": [], "children": [cond_node]}
        model = AstModel(function_observation([ret], parameters=[p], result_type=U64))
        self.assertEqual(
            model.statement(model.body),
            "(compound (return_value (choice (argument 0) (unsigned_cast 18446744073709551616 (constant 1)) (constant 2))))",
        )
        bad_cond = {"kind": "ConditionalOperator", "source": SRC, "type": U32, "tokens": [],
                    "children": [ref(p), lit(1, VOL_U32), lit(2, U32)]}
        bad_ret = {"kind": "ReturnStmt", "source": SRC, "type": U32, "tokens": [], "children": [bad_cond]}
        bad_model = AstModel(function_observation([bad_ret], parameters=[p], result_type=U32))
        with self.assertRaises(Unsupported):
            bad_model.statement(bad_model.body)

    def test_state_rejects_non_automatic_scalar_locals(self):
        for storage_class, tls_kind in ((2, 0), (3, 0), (7, 0), (0, 1), (1, 2)):
            loc = {**LOC, "offset": 40}
            var = {"kind": "VarDecl", "source": {"begin": loc, "end": loc}, "type": U32,
                   "tokens": ["unsigned", "local"], "children": [lit(1)],
                   "storage_class": storage_class, "tls_kind": tls_kind,
                   "declaration": loc, "declaration_kind": "VarDecl",
                   "declaration_usr": "c:@var@local", "declaration_name": "local"}
            decl_stmt = {"kind": "DeclStmt", "source": var["source"], "type": U32, "tokens": [], "children": [var]}
            ret = {"kind": "ReturnStmt", "source": SRC, "type": U32, "tokens": [], "children": [ref(var, "VarDecl")]}
            with self.subTest(storage_class=storage_class, tls_kind=tls_kind):
                with self.assertRaisesRegex(Unsupported, "automatic"):
                    AstState(function_observation([decl_stmt, ret]))
        # Automatic storage (0 or 1 with tls_kind 0) remains admitted.
        for storage_class in (0, 1):
            loc = {**LOC, "offset": 40}
            var = {"kind": "VarDecl", "source": {"begin": loc, "end": loc}, "type": U32,
                   "tokens": ["unsigned", "local"], "children": [lit(1)],
                   "storage_class": storage_class, "tls_kind": 0,
                   "declaration": loc, "declaration_kind": "VarDecl",
                   "declaration_usr": "c:@var@local", "declaration_name": "local"}
            decl_stmt = {"kind": "DeclStmt", "source": var["source"], "type": U32, "tokens": [], "children": [var]}
            ret = {"kind": "ReturnStmt", "source": SRC, "type": U32, "tokens": [], "children": [ref(var, "VarDecl")]}
            self.assertTrue(AstState(function_observation([decl_stmt, ret])).program)

    def test_state_assignment_validates_target_type_and_converts_rhs(self):
        p = parm("x", 10, U32)
        assign = {"kind": "BinaryOperator", "operator": "=", "source": SRC, "type": U32,
                  "tokens": [], "children": [ref(p), lit(5, S32)]}
        ret = {"kind": "ReturnStmt", "source": SRC, "type": U32, "tokens": [], "children": [ref(p)]}
        model = AstState(function_observation([assign, ret], parameters=[p]))
        self.assertIn("unsigned_value", str(model.program))

        # Volatile or null assignment targets must be rejected.
        for bad_type in (VOL_U32, NULL_T):
            bad_lhs = {**ref(p), "type": bad_type}
            bad_assign = {"kind": "BinaryOperator", "operator": "=", "source": SRC, "type": bad_type,
                          "tokens": [], "children": [bad_lhs, lit(1, U32)]}
            with self.subTest(bad_type=bad_type["spelling"]), self.assertRaises(Unsupported):
                AstState(function_observation([bad_assign, ret], parameters=[p]))

    def test_state_rejects_unsequenced_effectful_binary_operands(self):
        p = parm("x", 10, U32)
        assign_lhs = {"kind": "BinaryOperator", "operator": "=", "source": SRC, "type": U32,
                      "tokens": [], "children": [ref(p), lit(1, U32)]}
        for op, result_type in (("+", U32), ("-", U32), ("*", U32), ("==", BOOL), ("<", BOOL)):
            binary = {"kind": "BinaryOperator", "operator": op, "source": SRC, "type": result_type,
                      "tokens": [], "children": [assign_lhs, ref(p)]}
            ret = {"kind": "ReturnStmt", "source": SRC, "type": U32, "tokens": [],
                   "children": [binary if result_type == U32 else lit(0, U32)]}
            statements = [ret] if result_type == U32 else [binary, ret]
            with self.subTest(op=op), self.assertRaisesRegex(Unsupported, "evaluation orders"):
                AstState(function_observation(statements, parameters=[p]))
        # Sequenced short-circuit && and || remain allowed with effectful operands.
        for op in ("&&", "||"):
            logical = {"kind": "BinaryOperator", "operator": op, "source": SRC, "type": BOOL,
                       "tokens": [], "children": [assign_lhs, ref(p)]}
            ret = {"kind": "ReturnStmt", "source": SRC, "type": U32, "tokens": [], "children": [ref(p)]}
            self.assertTrue(AstState(function_observation([logical, ret], parameters=[p])).program)

    def test_expected_assumptions_propagate_state_builtin_and_loop_boundaries(self):
        from cpp_contracts.lifetime.builtin import ASSUMPTION
        from cpp_contracts.preservation.loop_generate import SEMANTICS as LOOP_SEMANTICS
        from cpp_contracts.preservation.state import SEMANTICS as STATE_SEMANTICS
        self.assertEqual(check._expected_assumptions(check.SEMANTICS), [])
        self.assertEqual(
            check._expected_assumptions(STATE_SEMANTICS),
            ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1", "restricted-cpp-ast-state-model-v5"],
        )
        self.assertEqual(
            check._expected_assumptions(STATE_SEMANTICS, builtin_targets=("clang:" + "3" * 64,)),
            ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1",
             "restricted-cpp-ast-state-model-v5", ASSUMPTION],
        )
        self.assertEqual(
            check._expected_assumptions(LOOP_SEMANTICS),
            ["standard-scalar-allocation-v1", "cxx-scalar-exception-unwinding-v1",
             "restricted-cpp-ast-state-model-v5", "restricted-cpp-ast-loop-model-v1"],
        )

    def test_volatile_signed_literal_and_conversion_rejected_in_scalar_and_state(self):
        vol_s32 = {**S32, "volatile": True}
        bad_lit = lit(1, vol_s32)
        cast = {"kind": "CStyleCastExpr", "source": SRC, "type": U32, "tokens": [], "children": [bad_lit]}
        ret = {"kind": "ReturnStmt", "source": SRC, "type": U32, "tokens": [], "children": [cast]}
        obs = function_observation([ret])
        with self.assertRaises(Unsupported):
            AstModel(obs).statement(AstModel(obs).body)
        with self.assertRaises(Unsupported):
            AstState(obs)
        with self.assertRaises(Unsupported):
            AstModel.convert("(constant 1)", vol_s32, U32)
        with self.assertRaises(Unsupported):
            AstState.convert(("number", 1), vol_s32, U32)


class FreshnessAndReceiptGuardTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def make_project(self, name="proj"):
        project = self.root / name
        (project / "src").mkdir(parents=True)
        (project / "antt-project.json").write_text("{}\n")
        (project / "inputs.json").write_text(json.dumps({"ast_observation": {"context": "ctx0"}}))
        (project / "src/Lib.antt").write_text("-- synthetic transport only\n")
        log = project / "antt.log"
        log.write_text("checked\n")
        return project, log

    def test_snapshot_rejects_symlinks_and_detects_extra_src_files(self):
        project, _ = self.make_project()
        before = check.snapshot(project)
        extra = project / "src/unexpected.txt"
        extra.write_text("tampered\n")
        self.assertNotEqual(check.snapshot(project), before)
        extra.unlink()
        outside = self.root / "outside.antt"
        outside.write_text("-- outside\n")
        link = project / "src/link.antt"
        link.symlink_to(outside)
        with self.assertRaisesRegex(VerificationError, "indirect"):
            check.snapshot(project)

    def test_require_current_inputs_rejects_tampered_outcome_assumptions_bindings_and_dropped_contexts(self):
        project, log = self.make_project()
        model = project / "src/Scalar.antt"
        model.write_bytes((Path(check.__file__).parents[1] / "verification/Scalar.antt").read_bytes())
        lock_file = self.root / "lock.json"
        lock_file.write_text("{}\n")
        fid = "clang:" + "a" * 64
        function = {"id": fid, "qualified_name": "ns::f", "closure_status": "extracted",
                    "source_fingerprint": "s", "dependency_fingerprint": "d", "ir_fingerprint": "i",
                    "observing_contexts": ["ctx0"], "assumptions": []}
        profile = {"id": "p0", "status": "extracted", "input_fingerprint": "pf", "functions": [function]}
        ir = {"source_revision": "rev", "source_dirty": False, "profile_definitions": {},
              "toolchain": {}, "implementation": {"v": 1}, "profiles": [profile]}
        contract = {"profile_id": "p0", "target_id": fid, "contract_fingerprint": "cf"}
        contracts = {"types": [], "contracts": [contract]}
        joined = {("p0", fid): contract}
        observation = {"target_id": fid, "context": "ctx0", "parsed_buffers": []}
        ast = {"profiles": [{"id": "p0", "status": "inventoried", "observations": [observation]}],
               "inventory": {"profiles": [{"id": "p0", "input_fingerprint": "pf", "functions": [function]}]}}
        tool_identity = {"revision": "rev"}
        impl = check.implementation_identity(semantics=check.SEMANTICS)
        ver_impl = check.verification_identity()
        fingerprint, projected = check._fingerprint_inputs(ir, contracts, ast)
        obs_digest = digest({"format": check.AST_FINGERPRINT_FORMAT, "observations": [projected[id(observation)]]})
        ver_binding = provenance(ir, profile, function, contract, contracts, tool_identity)
        report = {
            "schema_version": 1, "kind": "preservation-development-assessment", "outcome": "unproved",
            "semantics": check.SEMANTICS, "implementation": impl, "tools": tool_identity,
            "verification_implementation": ver_impl,
            "ast_fingerprint_format": check.AST_FINGERPRINT_FORMAT,
            "inputs_fingerprint": fingerprint, "external_assumptions": [], "configuration": None,
            "profiles": [{"id": "p0", "status": "extracted", "functions": [{
                "target_id": fid, "qualified_name": "ns::f", "outcome": "unproved",
                "binding": {"verification": ver_binding, "preservation": impl, "ast_observations": obs_digest},
                "relations": [{"context": "ctx0", "project": str(project),
                               "generated_inputs": check.snapshot(project),
                               "checks": {"elaboration": {"log": str(log), "log_sha256": file_hash(log)}}}],
            }]}],
        }
        class FakeTools:
            def identity(self, lock):
                return tool_identity
        args = (self.root, self.root / "db.json", self.root / "profiles.json", lock_file, FakeTools())
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            self.assertIs(check.require_current_inputs(report, *args), True)

            mutations = [
                ("proved-outcome", lambda r: r.__setitem__("outcome", "proved")),
                ("wrong-kind", lambda r: r.__setitem__("kind", "proved-report")),
                ("scalar-config", lambda r: r.__setitem__("configuration", {"unexpected": True})),
                ("mutated-assumptions", lambda r: r.__setitem__("external_assumptions", ["extra"])),
                ("unexpected-builtin-evidence", lambda r: r.__setitem__("native_builtin_evidence", {"file": "x"})),
                ("dropped-profile", lambda r: r["profiles"].clear()),
                ("dropped-function", lambda r: r["profiles"][0]["functions"].clear()),
                ("tampered-binding", lambda r: r["profiles"][0]["functions"][0]["binding"].__setitem__("ast_observations", "0" * 64)),
                ("proved-function", lambda r: r["profiles"][0]["functions"][0].__setitem__("outcome", "proved")),
                ("dropped-context", lambda r: r["profiles"][0]["functions"][0]["relations"].clear()),
                ("unsupported-without-reason", lambda r: r["profiles"][0]["functions"][0].update(outcome="unsupported", reason="", relations=[])),
                ("hidden-tool-error", lambda r: r["profiles"][0]["functions"][0].__setitem__("outcome", "tool-error")),
                ("empty-relation-checks", lambda r: r["profiles"][0]["functions"][0]["relations"][0]["checks"].clear()),
                ("invalid-relation-status", lambda r: r["profiles"][0]["functions"][0]["relations"][0].__setitem__("status", "proved")),
                ("hidden-relation-tool-error", lambda r: r["profiles"][0]["functions"][0]["relations"][0].__setitem__("status", "tool-error")),
            ]
            for label, mutate in mutations:
                tampered = copy.deepcopy(report)
                mutate(tampered)
                with self.subTest(mutation=label), self.assertRaises(VerificationError):
                    check.require_current_inputs(tampered, *args)

            # A matching project snapshot alone cannot establish which verifier model was checked.
            original = model.read_bytes()
            model.write_bytes(original + b"\n-- different model\n")
            tampered = copy.deepcopy(report)
            tampered["profiles"][0]["functions"][0]["relations"][0]["generated_inputs"] = check.snapshot(project)
            with self.assertRaisesRegex(VerificationError, "Scalar[.]antt"):
                check.require_current_inputs(tampered, *args)
            model.write_bytes(original)

            # Symlinked checker log is rejected even if bytes match.
            outside_log = self.root / "outside.log"
            outside_log.write_bytes(log.read_bytes())
            log.unlink()
            log.symlink_to(outside_log)
            with self.assertRaisesRegex(VerificationError, "log"):
                check.require_current_inputs(report, *args)

    def test_validate_receipts_requires_bidirectional_coverage_and_direct_file(self):
        fact_a = {"id": "desc-a", "fingerprint": "fa"}
        fact_b = {"id": "desc-b", "fingerprint": "fb"}
        ast = {"profiles": [{"observations": [{"native_builtin_calls": [fact_a, fact_b]}]}]}
        receipt_a = {"calls": [fact_a]}
        receipt_b = {"calls": [fact_b]}

        def write_gz(name, payload):
            path = self.root / name
            with gzip.open(path, "wt") as stream:
                json.dump(payload, stream)
            return {"file": str(path), "sha256": file_hash(path)}

        with patch.object(builtin, "validate_builtin_capture_receipt") as validator:
            full = write_gz("full.json.gz", [[receipt_a, receipt_b]])
            builtin.validate_receipts(full, ast)
            self.assertEqual(validator.call_count, 2)

            # Empty archive, empty groups, empty calls, and partial coverage must all fail.
            for name, payload in (
                ("empty.json.gz", []),
                ("empty-group.json.gz", [[]]),
                ("empty-calls.json.gz", [[{"calls": []}]]),
                ("partial.json.gz", [[receipt_a]]),
                ("unbound.json.gz", [[receipt_a, receipt_b, {"calls": [{"id": "desc-c", "fingerprint": "fc"}]}]]),
            ):
                entry = write_gz(name, payload)
                with self.subTest(case=name), self.assertRaises(VerificationError):
                    builtin.validate_receipts(entry, ast)

            # Symlinked archive file is rejected.
            link = self.root / "link.json.gz"
            link.symlink_to(self.root / "full.json.gz")
            with self.assertRaisesRegex(VerificationError, "stale"):
                builtin.validate_receipts({"file": str(link), "sha256": full["sha256"]}, ast)

    def test_scalar_operand_join_and_freshness_reject_metadata_and_context_tampering(self):
        op_dir = self.root / "operand"
        op_dir.mkdir()
        (op_dir / "Lib.antt").write_text("-- lib\n")
        (op_dir / "Scalar.antt").write_text("-- scalar\n")
        fid = "clang:" + "2" * 64
        function = {"id": fid, "closure_status": "extracted", "source_fingerprint": "s",
                    "dependency_fingerprint": "d", "ir_fingerprint": "i", "observing_contexts": ["ctx0"]}
        profile = {"id": "p0", "status": "extracted", "input_fingerprint": "pf", "functions": [function]}
        ir = {"source_revision": "rev", "source_dirty": False, "toolchain": {"clang": "22"},
              "profile_definitions": {"p0": {}}, "implementation": {"v": 1}, "profiles": [profile]}
        contract = {"profile_id": "p0", "target_id": fid, "contract_fingerprint": "cf"}
        contracts = {"types": [{"name": "T"}], "contracts": [contract]}
        binding = {
            "target_id": fid, "profile_id": "p0", "contract": contract, "contract_fingerprint": "cf",
            "type_contracts": contracts["types"], "source_revision": "rev", "source_dirty": False,
            "toolchain": ir["toolchain"], "profile_definitions": ir["profile_definitions"],
            "extractor": ir["implementation"], "profile_input_fingerprint": "pf",
            "source_fingerprint": "s", "dependency_fingerprint": "d", "ir_fingerprint": "i",
        }
        orig_ir = self.root / "orig-ir.json"
        orig_binding = self.root / "orig-binding.json"
        orig_ir.write_text(json.dumps(ir))
        orig_binding.write_text(json.dumps(binding))
        cfg = operand._configuration(op_dir, "Rattle.checked.specs", orig_ir, orig_binding, "p0", fid)
        self.assertEqual(operand._join(ir, contracts, cfg)[0], function)

        for label, mutate in (
            ("type-contracts", lambda i, c, b: c["types"].append({"name": "Extra"})),
            ("profile-defs", lambda i, c, b: i["profile_definitions"].__setitem__("p0", {"flag": "-O3"})),
            ("extractor", lambda i, c, b: i["implementation"].__setitem__("v", 2)),
            ("contract-fp", lambda i, c, b: b.__setitem__("contract_fingerprint", "other")),
            ("closure-status", lambda i, c, b: i["profiles"][0]["functions"][0].__setitem__("closure_status", "incomplete")),
        ):
            ir_copy, c_copy, b_copy = copy.deepcopy(ir), copy.deepcopy(contracts), copy.deepcopy(binding)
            mutate(ir_copy, c_copy, b_copy)
            orig_binding.write_text(json.dumps(b_copy))
            with self.subTest(mutation=label), self.assertRaises(VerificationError):
                operand._join(ir_copy, c_copy, cfg)
        orig_binding.write_text(json.dumps(binding))

        # Test require_current_scalar_operand_inputs rejects proved outcome, altered binding, or missing contexts.
        project, log = self.make_project("operand-proj")
        pkg = self.root / "imported-pkg"
        pkg.mkdir()
        (pkg / "Lib.antt").write_text("-- imported\n")
        request = tuple(self.root / n for n in ("src", "db", "prof", "lock"))
        report = {
            "schema_version": 1, "semantics": operand.SEMANTICS, "outcome": "unproved",
            "implementation": check.implementation_identity(semantics=operand.SEMANTICS),
            "configuration": cfg, "source_request": [str(p.resolve()) for p in request],
            "source_options": {}, "literal_inputs": operand._literal_inputs(cfg),
            "source_binding": binding,
            "source_assessment": {"profiles": [{"id": "p0", "functions": [{"target_id": fid, "relations": [{"context": "ctx0"}]}]}]},
            "relations": [{"project": str(project), "generated_inputs": check.snapshot(project),
                           "imported_package": str(pkg), "imported_inputs": operand._files(pkg),
                           "checks": {"elaboration": {"log": str(log), "log_sha256": file_hash(log)}}}],
        }
        with patch.object(operand, "require_current_inputs", return_value=True):
            self.assertTrue(operand.require_current_scalar_operand_inputs(report, *request, object()))
            for label, mutate in (
                ("proved", lambda r: r.__setitem__("outcome", "proved")),
                ("tampered-binding", lambda r: r["source_binding"].__setitem__("source_revision", "other")),
                ("dropped-relations", lambda r: r["relations"].clear()),
                ("wrong-context", lambda r: r["source_assessment"]["profiles"][0]["functions"][0]["relations"].append({"context": "ctx1"})),
            ):
                tampered = copy.deepcopy(report)
                mutate(tampered)
                with self.subTest(mutation=label), self.assertRaises(VerificationError):
                    operand.require_current_scalar_operand_inputs(tampered, *request, object())


if __name__ == "__main__":
    unittest.main()
