"""Real pinned frontend replay from original TU buffers, including failed joins."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.ir import capture_native_ast, validate, current_implementation
from cpp_contracts.ir.extract import Lowerer
from cpp_contracts.ir.native import _run

from test_ir import FIXTURES, prepare, extract


def native_nodes(value):
    if isinstance(value, dict):
        if "kind" in value and "id" in value:
            yield value
        for child in value.values():
            yield from native_nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from native_nodes(child)


def capture(root, target="capture_target", before=None, **bounds):
    observations = []

    class CaptureLowerer(Lowerer):
        def lower(self, cursor):
            if self.entry["qualified_name"] == target:
                if before:
                    before(self)
                observations.append(capture_native_ast(self.clang, self.tu, self.source, self.source_context, **bounds))
            return super().lower(cursor)

    class Extension:
        Lowerer = CaptureLowerer
        semantics = "cpp-contracts.test-native-capture.v1"
        schema_version = 1

        @staticmethod
        def implementation_identity():
            return {"fingerprint": "test-native-capture-extension"}

        @staticmethod
        def validate(report):
            return validate(report, semantics=Extension.semantics)

    report = extract(root, selected_profiles=["c++23-dev"], extension=Extension)
    return report["profiles"][0], observations


class NativeCaptureTests(unittest.TestCase):
    def fixture(self, source):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        prepare(root)
        (root / "src/cases.cc").write_text(source)
        return root

    def test_native_roles_and_driver_only_probe_receipts_remain_bound_during_capture(self):
        root = self.fixture('''
#if __has_include("available.hh")
int capture_target() { return 1; }
#else
int capture_target() { return 0; }
#endif
template<class T> requires(sizeof(T)>0) T constrained(T value) { return value; }
''')
        header = root / "src/available.hh"
        header.write_text("// availability only\n")
        profile, evidence = capture(root)
        self.assertEqual(profile["status"], "extracted", profile.get("reason"))
        self.assertEqual({item["path"] for item in evidence[0]["driver_only_dependencies"]}, {"src/available.hh"})
        self.assertFalse(evidence[0]["vfs"]["fallthrough"])
        for mutate in (lambda lowerer: lowerer.source_context.pop("native_roles"),
                       lambda lowerer: lowerer.source_context["native_roles"].update(facts_fingerprint="0" * 64),
                       lambda lowerer: header.write_text("// changed after role replay\n")):
            header.write_text("// availability only\n")
            rejected, observations = capture(root, before=mutate)
            self.assertEqual(rejected["status"], "tool-error")
            self.assertFalse(observations)

    def test_real_coroutine_expansion_and_unique_source_callable_joins(self):
        root = self.fixture((FIXTURES / "native/coroutine.cc").read_text())
        profile, evidence = capture(root, "capture_coroutine")
        self.assertEqual(profile["status"], "extracted", profile)
        self.assertEqual(len(evidence), 1)
        result = evidence[0]
        kinds = {node["kind"] for node in native_nodes(result["ast"])}
        self.assertTrue({"CoroutineBodyStmt", "CoawaitExpr", "CoreturnStmt", "CXXConstructExpr"} <= kinds)
        self.assertEqual(result["proof_status"], "unproved")
        self.assertEqual(result["implementation"], current_implementation())
        self.assertFalse(result["vfs"]["fallthrough"])
        self.assertFalse(result["vfs"]["use_external_names"])
        self.assertEqual(json.loads(json.dumps(result)), result)
        canonical = {function["id"] for function in profile["functions"]}
        joined = [join for join in result["declaration_joins"] if join["status"] == "joined"]
        self.assertTrue(joined)
        self.assertTrue({item["target_id"] for item in joined} <= canonical)
        for name in ("capture_coroutine", "overloaded", "macro_first", "macro_second"):
            ids = {item["id"] for item in result["declarations"] if item["name"] == name}
            expected = {function["id"] for function in profile["functions"]
                        if function["qualified_name"] == name}
            self.assertEqual(len(expected), 2 if name == "overloaded" else 1)
            self.assertEqual(ids, expected)
            self.assertEqual(ids, {join["target_id"] for join in joined if join["target_id"] in ids})
        overloads = [item for item in result["declarations"] if item["name"] == "overloaded"]
        self.assertEqual(len({item["id"] for item in overloads}), 2)
        self.assertEqual(len({item["canonical_signature"] for item in overloads}), 2)
        self.assertTrue(any(join["status"] == "unresolved" for join in result["declaration_joins"]))
        function = next(function for function in profile["functions"] if function["qualified_name"] == "capture_coroutine")
        self.assertEqual(function["extraction_status"], "unsupported")
        self.assertEqual(function["proof_status"], "unsupported")

    def test_header_disk_edit_cannot_replace_the_original_parsed_buffer(self):
        root = self.fixture('#include "value.hh"\nint capture_target() { return captured_value(); }\n')
        header = root / "src/value.hh"
        header.write_text("inline int captured_value() { return 17; }\n")

        def changed(lowerer):
            header.write_text("inline int captured_value() { return 99; }\n")

        profile, evidence = capture(root, before=changed)
        self.assertEqual(profile["status"], "extracted", profile)
        integers = {node["value"] for node in native_nodes(evidence[0]["ast"]) if node["kind"] == "IntegerLiteral"}
        self.assertIn("17", integers)
        self.assertNotIn("99", integers)
        self.assertIn("99", header.read_text())

    def test_new_missing_header_is_hidden_from_frozen_probe(self):
        root = self.fixture('#if __has_include("optional.hh")\nint capture_target() { return 91; }\n'
                            '#else\nint capture_target() { return 23; }\n#endif\n')

        def appeared(lowerer):
            (root / "src/optional.hh").write_text("// appeared after original parse\n")

        profile, evidence = capture(root, before=appeared)
        self.assertEqual(profile["status"], "extracted", profile)
        integers = {node["value"] for node in native_nodes(evidence[0]["ast"]) if node["kind"] == "IntegerLiteral"}
        self.assertIn("23", integers)
        self.assertNotIn("91", integers)

    def test_positive_probe_without_sensitive_declarations_has_frozen_evidence(self):
        root = self.fixture('#if __has_include("optional.hh")\nint capture_target() { return 91; }\n'
                            '#else\nint capture_target() { return 23; }\n#endif\n')
        header = root / "src/optional.hh"
        header.write_text("// queried but never parsed\n")
        profile, evidence = capture(root)
        self.assertEqual(profile["status"], "extracted", profile)
        self.assertEqual({item["path"] for item in evidence[0]["driver_only_dependencies"]}, {"src/optional.hh"})
        integers = {node["value"] for node in native_nodes(evidence[0]["ast"]) if node["kind"] == "IntegerLiteral"}
        self.assertIn("91", integers)
        self.assertNotIn("23", integers)
        profile, evidence = capture(root, before=lambda lowerer: header.unlink())
        self.assertEqual(profile["status"], "tool-error", profile)
        self.assertEqual(evidence, [])
        self.assertEqual(profile["functions"], [])

    def test_volatile_preprocessing_and_changed_context_are_refused(self):
        for source in ('int capture_target() { return __TIME__[0]; }\n',
                       'int capture_target() { return __DATE__[0]; }\n',
                       'int capture_target() { return __TIMESTAMP__[0]; }\n'):
            root = self.fixture(source)
            profile, evidence = capture(root)
            self.assertEqual(profile["status"], "unsupported", profile)
            self.assertIn("volatile preprocessing", profile["reason"])
            self.assertEqual(evidence, [])
        root = self.fixture("int capture_target() { return 1; }\n")

        def tampered(lowerer):
            lowerer.source_context["arguments"].append("-DOTHER_CONTEXT=1")

        profile, evidence = capture(root, before=tampered)
        self.assertEqual(profile["status"], "tool-error", profile)
        self.assertIn("original parse", profile["reason"])
        self.assertEqual(evidence, [])

    def test_original_buffer_and_output_bounds_fail_without_partial_evidence(self):
        root = self.fixture("int capture_target() { return 1; }\n")
        for options, diagnostic in (({"max_buffer_bytes": 1}, "parsed-buffer bound"),
                                    ({"max_output_bytes": 1}, "output bound"),
                                    ({"timeout": 1e-9}, "execution bound"),
                                    ({"timeout": 0}, "capture bounds")):
            with self.subTest(options=options):
                profile, evidence = capture(root, **options)
                self.assertEqual(profile["status"], "tool-error", profile)
                self.assertIn(diagnostic, profile["reason"])
                self.assertEqual(evidence, [])

    def test_dumped_source_type_disagreement_is_rejected(self):
        root = self.fixture("int capture_target() { return 1; }\n")

        def changed(arguments, **options):
            output, diagnostic = _run(arguments, **options)
            if "-ast-dump=json" in arguments:
                ast = json.loads(output)
                declaration = next(node for node in native_nodes(ast) if node.get("name") == "capture_target")
                declaration["type"]["qualType"] = "float ()"
                output = json.dumps(ast).encode()
            return output, diagnostic

        with patch("cpp_contracts.ir.native._run", side_effect=changed):
            profile, evidence = capture(root)
        self.assertEqual(profile["status"], "tool-error", profile)
        self.assertIn("source declarations", profile["reason"])
        self.assertEqual(evidence, [])

    def test_ambiguous_macro_template_declarations_fail_closed(self):
        root = self.fixture('#define ONE(N) template<class T> requires(sizeof(T) > N) int f(T x) { return N; }\n'
                            '#define BOTH ONE(1) ONE(2)\nBOTH\nint capture_target() { return 0; }\n')
        profile, evidence = capture(root)
        self.assertEqual(profile["status"], "tool-error", profile)
        self.assertIn("ambiguous", profile["reason"])
        self.assertEqual(evidence, [])

    def test_explicit_template_source_definitions_require_matching_type_evidence(self):
        root = self.fixture("template<class T> T identity(T x) { return x; }\nint capture_target() { return 1; }\n")
        profile, evidence = capture(root)
        self.assertEqual(profile["status"], "extracted", profile)
        template = next(function for function in profile["functions"] if function["qualified_name"] == "identity")
        self.assertIn(template["id"], {join["target_id"] for join in evidence[0]["declaration_joins"]
                                       if join["status"] == "joined"})

        def changed(arguments, **options):
            output, diagnostic = _run(arguments, **options)
            if "-ast-dump=json" in arguments:
                ast = json.loads(output)
                for node in native_nodes(ast):
                    if node["kind"] == "FunctionDecl" and node.get("name") == "identity":
                        node["type"] = {"qualType": "float ()"}
                output = json.dumps(ast).encode()
            return output, diagnostic

        with patch("cpp_contracts.ir.native._run", side_effect=changed):
            profile, evidence = capture(root)
        self.assertEqual(profile["status"], "tool-error", profile)
        self.assertIn("source declarations", profile["reason"])
        self.assertEqual(evidence, [])

    def test_absent_or_stale_compiler_receipts_cannot_be_upgraded_by_version(self):
        root = self.fixture("int capture_target() { return 1; }\n")

        def missing(lowerer):
            del lowerer.source_context["toolchain"]["driver_executable"]

        def stale(lowerer):
            lowerer.source_context["toolchain"]["libclang_library"]["sha256"] = "0" * 64

        for changed in (missing, stale):
            with self.subTest(receipt=changed.__name__):
                profile, evidence = capture(root, before=changed)
                self.assertEqual(profile["status"], "tool-error", profile)
                self.assertIn("identity differs", profile["reason"])
                self.assertEqual(evidence, [])


if __name__ == "__main__":
    unittest.main()
