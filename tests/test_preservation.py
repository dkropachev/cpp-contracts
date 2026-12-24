"""Actual source-linked AnTT checks; skipped tools never count as acceptance."""

import base64
import copy
from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import scaffold
from cpp_contracts.contracts.sidecars import stub
from cpp_contracts.inventory import inventory
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.preservation import Unsupported, check, generate
from cpp_contracts.preservation.check import AnTTTools, assess, require_current_inputs
from cpp_contracts.verification.check import VerificationError


ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))
RATTLE_SOURCE = Path(os.environ.get("RATTLE_SOURCE", "/opt/rattle/rattle"))
ANTT = Path(os.environ.get("ANTT", "/usr/local/bin/antt"))
ANTT_CORE = Path(os.environ.get("ANTT_CORE", "/usr/local/bin/antt-core"))


class BufferFingerprintTests(unittest.TestCase):
    def test_shared_lists_are_hashed_once_per_capture_and_in_order(self):
        buffers = [{"path": "a.cc", "base64": "YQ=="}, {"path": "b.hh", "base64": "Yg=="}]
        observations = [{"target_id": name, "context": 1, "parsed_buffers": buffers} for name in ("f", "g")]
        other = list(reversed(buffers))
        observations.append({"target_id": "f", "context": 2, "parsed_buffers": other})
        ast = {"profiles": [{"observations": observations}]}
        with patch.object(check, "digest", wraps=digest) as hashed:
            fingerprint, views = check._fingerprint_inputs({}, {}, ast)
        self.assertEqual([call.args[0] for call in hashed.call_args_list if isinstance(call.args[0], list)],
                         [buffers, other])
        self.assertEqual([views[id(o)]["parsed_buffers"] for o in observations],
                         [digest(buffers), digest(buffers), digest(other)])
        self.assertEqual(fingerprint, check._fingerprint_inputs({}, {}, json.loads(json.dumps(ast)))[0])
        buffers[0]["base64"] = "Yw=="
        self.assertNotEqual(fingerprint, check._fingerprint_inputs({}, {}, ast)[0])


@unittest.skipUnless(ANTT.is_file() and ANTT_CORE.is_file(), "requires actual pinned AnTT and both kernels")
class PreservationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.directory = Path(retained).resolve() / "scalar"
            cls.directory.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.directory = Path(cls.temporary.name)
        cls.root = cls.directory / "source"
        shutil.copytree(Path(__file__).parent / "fixtures/preservation", cls.root)
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{"directory": str(cls.root), "file": "src/cases.cc",
                                            "arguments": ["clang++", "-c", "src/cases.cc"]}]))
        cls.profiles = cls.directory / "profiles.json"
        shutil.copyfile(ENVIRONMENT / "profiles.json", cls.profiles)
        cls.inputs = (cls.root, cls.database, cls.profiles, ENVIRONMENT / "toolchain.lock.json")
        cls.options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["src"]}
        inv = inventory(*cls.inputs, **cls.options)
        if inv["profiles"][0]["status"] != "inventoried":
            raise AssertionError(inv)
        scaffold(inv)
        for entry in inv["profiles"][0]["functions"]:
            path = cls.root / (entry["owner"]["file"] + ".contracts.hpp")
            path.write_text(path.read_text().replace("//@ status pending\n" + stub(entry)[0],
                "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing\n" + stub(entry)[0]))
        cls.tools = AnTTTools(RATTLE_SOURCE.parent / "antt", ANTT, ANTT_CORE)
        cls.assessment = cls.directory / "assessment"
        cls.report = assess(*cls.inputs, cls.assessment, cls.tools, **cls.options)
        cls.ir = json.loads((cls.assessment / "input-ir.json").read_text())
        cls.ast = json.loads((cls.assessment / "input-ast.json").read_text())
        cls.contracts = json.loads((cls.assessment / "input-contracts.json").read_text())
        cls.functions = {f["qualified_name"].split("::")[-1]: f for f in cls.ir["profiles"][0]["functions"]}
        cls.results = {f["qualified_name"].split("::")[-1]: f for f in cls.report["profiles"][0]["functions"]}

    def inputs_for(self, name):
        function = copy.deepcopy(self.functions[name])
        observation = copy.deepcopy(next(o for o in self.ast["profiles"][0]["observations"] if o["target_id"] == function["id"]))
        contract = next(c for c in self.contracts["contracts"] if c["target_id"] == function["id"])
        return observation, function, contract

    def test_actual_source_tree_relation_both_kernels_and_explicit_scope(self):
        self.assertEqual(self.report["outcome"], "unproved")
        self.assertIn("IR-to-Rattle-MIR checked relation", self.report["required_pending"])
        for name in ("identity", "wrap", "subtract", "product", "larger", "conditional", "narrow"):
            with self.subTest(name=name):
                result = self.results[name]
                self.assertEqual(result["outcome"], "unproved")
                self.assertTrue(result["relations"])
                for relation in result["relations"]:
                    self.assertEqual(relation["status"], "checked", relation)
                    self.assertEqual(set(relation["checks"]), {"elaboration", "both_kernels"})
                    core = relation["checks"]["both_kernels"]
                    self.assertEqual(core["exit_code"], 0)
                    self.assertIn("axioms: none", Path(core["log"]).read_text())
        self.assertTrue(require_current_inputs(self.report, *self.inputs, self.tools, **self.options))
        observation, _, _ = self.inputs_for("wrap")
        actual = next(b for b in observation["parsed_buffers"] if b["path"] == "src/cases.cc")
        self.assertEqual(base64.b64decode(actual["base64"]), (self.root / "src/cases.cc").read_bytes())
        source = (Path(self.results["wrap"]["relations"][0]["project"]) / "src/Lib.antt").read_text()
        self.assertIn("source_ast = (compound (return_value (sum 4294967296", source)
        self.assertIn("verification_ir = (scope (returns (add 4294967296", source)
        self.assertIn("p0 < 4294967296", source)

    def test_inline_evidence_reproduces_aggregate_and_function_fingerprints(self):
        version = self.report["ast_fingerprint_format"]
        ast = copy.deepcopy(self.ast)
        observations = ast["profiles"][0]["observations"]
        for observation in observations:
            observation["parsed_buffers"] = digest(observation["parsed_buffers"])
        self.assertEqual(self.report["inputs_fingerprint"], digest({
            "format": version, "ir": self.ir, "contracts": self.contracts, "ast": ast}))
        for function in self.results.values():
            matches = [o for o in observations if o["target_id"] == function["target_id"]]
            self.assertEqual(function["binding"]["ast_observations"],
                             digest({"format": version, "observations": matches}))
        legacy = self.report.copy()
        del legacy["ast_fingerprint_format"]
        with self.assertRaisesRegex(VerificationError, "fingerprint format"):
            require_current_inputs(legacy, *self.inputs, self.tools, **self.options)

    def test_wrong_operations_widths_and_branches_fail_real_correspondence(self):
        for mutation in ("operation", "width", "branch"):
            with self.subTest(mutation=mutation):
                observation, function, contract = self.inputs_for("larger" if mutation == "branch" else "wrap")
                if mutation == "branch":
                    branch = next(n for n in walk_nodes(function["body"]) if n["op"] == "if")
                    branch["then"], branch["else"] = branch["else"], branch["then"]
                else:
                    binary = next(n for n in walk_nodes(function["body"]) if n["op"] == "binary")
                    if mutation == "operation":
                        binary["operator"] = "*"
                    else:
                        binary["type"] = {**binary["type"], "bits": 64, "cpp": "unsigned long"}
                        binary["domain"]["type"] = binary["type"]
                project = self.directory / ("wrong-" + mutation)
                generate(observation, function, contract, project, self.tools.antt_root)
                result = self.tools.check(project)
                self.assertEqual(result["status"], "unproved", result)
                self.assertEqual(result["checks"]["elaboration"]["exit_code"], 1)
                self.assertNotIn("both_kernels", result["checks"])
                self.assertIn("TypeMismatch", (project / "antt.log").read_text())

    def test_internal_call_and_local_state_have_explicit_pending_semantics(self):
        for name in ("caller", "local"):
            self.assertEqual(self.results[name]["outcome"], "unsupported")
            with self.assertRaises(Unsupported):
                generate(*self.inputs_for(name), self.directory / ("unsupported-" + name), self.tools.antt_root)

    def test_source_contract_compiler_and_profile_changes_invalidate_assessment(self):
        sidecar = self.root / "src/cases.cc.contracts.hpp"
        for path, transform in (
            (self.root / "src/cases.cc", lambda s: s.replace("x + 1u", "x + 2u")),
            (sidecar, lambda s: s.replace("//@ ensures true", "//@ ensures result == x", 1)),
            (self.database, lambda s: s.replace('"-c"', '"-DPRESERVATION_CONTEXT=1", "-c"')),
            (self.profiles, lambda s: s.replace('"-O2"', '"-O1"')),
        ):
            with self.subTest(path=path):
                original = path.read_text()
                self.addCleanup(path.write_text, original)
                path.write_text(transform(original))
                try:
                    with self.assertRaises(VerificationError):
                        require_current_inputs(self.report, *self.inputs, self.tools, **self.options)
                finally:
                    path.write_text(original)

    def test_semantic_model_and_checker_changes_invalidate_retained_inputs(self):
        project = Path(self.results["wrap"]["relations"][0]["project"])
        model = project / "src/AstScalar.antt"
        original = model.read_text()
        model.write_text(original.replace("+ value right state", "* value right state", 1))
        try:
            with self.assertRaises(VerificationError):
                require_current_inputs(self.report, *self.inputs, self.tools, **self.options)
        finally:
            model.write_text(original)
        changed_binary = self.directory / "changed-antt"
        shutil.copyfile(ANTT, changed_binary)
        with changed_binary.open("ab") as output:
            output.write(b"changed-build-input")
        with self.assertRaises(VerificationError):
            require_current_inputs(self.report, *self.inputs, replace(self.tools, antt=changed_binary), **self.options)

    def test_previous_project_or_output_cannot_supply_a_cached_success(self):
        relation = self.results["wrap"]["relations"][0]
        with self.assertRaises(FileExistsError):
            self.tools.check(relation["project"])
        with self.assertRaises(FileExistsError):
            assess(*self.inputs, self.assessment, self.tools, **self.options)

    def test_installed_verification_model_and_serializer_changes_invalidate(self):
        installed = self.directory / "isolated-installation"
        repository = Path(__file__).parents[1]
        shutil.copytree(repository / "cpp_contracts", installed / "cpp_contracts",
                        ignore=shutil.ignore_patterns("__pycache__", "inventory"))
        # Native role receipts bind the resolved inventory module path. Keep
        # that input fixed while mutating the isolated verification package.
        inventory_link = installed / "cpp_contracts/inventory"
        inventory_link.symlink_to((repository / "cpp_contracts/inventory").resolve(), target_is_directory=True)
        self.addCleanup(inventory_link.unlink)
        shutil.copytree(repository / "docs", installed / "docs")
        script = """import json,pathlib,sys
from cpp_contracts.preservation.check import AnTTTools,require_current_inputs
from cpp_contracts.verification.check import VerificationError
root=pathlib.Path.cwd()
report=json.loads(pathlib.Path(sys.argv[1]).read_text())
inputs=sys.argv[2:6]
tools=AnTTTools(*map(pathlib.Path,sys.argv[6:9]))
options=json.loads(sys.argv[9])
assert require_current_inputs(report,*inputs,tools,**options)
for name in ['Scalar.antt','generate.py']:
 path=root/'cpp_contracts/verification'/name
 original=path.read_bytes()
 try:
  path.write_bytes(original+b'\\n')
  try: require_current_inputs(report,*inputs,tools,**options)
  except VerificationError: pass
  else: raise AssertionError('installed '+name+' change was accepted')
 finally: path.write_bytes(original)
 assert require_current_inputs(report,*inputs,tools,**options)
"""
        process = subprocess.run([sys.executable, "-c", script, str(self.assessment / "report.json"),
            *map(str, self.inputs), str(self.tools.antt_root), str(ANTT), str(ANTT_CORE), json.dumps(self.options)], cwd=installed,
            env={**os.environ, "PYTHONPATH": str(installed)}, capture_output=True, text=True, timeout=120)
        self.assertEqual(process.returncode, 0, process.stdout + process.stderr)
