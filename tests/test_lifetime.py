"""Actual Clang extraction and native RAII traces; none of these are proofs."""

import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.inventory import inventory
from cpp_contracts.ir import validate as validate_scalar, IRError
from cpp_contracts.ir.execute import execute as execute_scalar
from cpp_contracts.ir.schema import walk_nodes
from cpp_contracts.lifetime import extract_lifetime, execute, current_implementation
from cpp_contracts.lifetime.schema import validate

ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))
FIXTURES = Path(__file__).parent / "fixtures/lifetime"


def run(*arguments, **options):
    options.setdefault("timeout", 60)
    return subprocess.run(arguments, text=True, capture_output=True, check=True, **options)


class LifetimeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        retained = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        if retained:
            cls.work = Path(retained + "-native").resolve()
            cls.work.mkdir(parents=True, exist_ok=False)
        else:
            cls.temporary = tempfile.TemporaryDirectory()
            cls.addClassCleanup(cls.temporary.cleanup)
            cls.work = Path(cls.temporary.name)
        cls.root = cls.work / "source"
        shutil.copytree(FIXTURES, cls.root)
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{"directory": str(cls.root), "file": "src/cases.cc",
            "arguments": ["clang++", "-c", "src/cases.cc"]}]))
        run("git", "init", "-q", str(cls.root))
        run("git", "-C", str(cls.root), "add", ".")
        run("git", "-C", str(cls.root), "-c", "user.name=Lifetime fixture", "-c", "user.email=lifetime@example.invalid",
            "-c", "commit.gpgsign=false", "commit", "-qm", "Record actual lifetime fixtures")
        cls.inputs = (cls.root, cls.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        cls.report = extract_lifetime(*cls.inputs, include_prefixes=["src"])
        (cls.work / "extracted-ir.json").write_text(json.dumps(cls.report, indent=2))
        cls.native = {}
        cls.build = cls.work / "native"
        cls.build.mkdir()
        definitions = json.loads((ENVIRONMENT / "profiles.json").read_text())
        for profile in cls.report["profiles"]:
            dialect, mode = profile["id"].rsplit("-", 1)
            binary = cls.build / profile["id"]
            run("clang++", "-std=" + dialect, "--target=" + definitions["target"], "-march=" + definitions["cpu"],
                *definitions["modes"][mode], "-finstrument-functions", "-DLIFETIME_NATIVE_TRACE", "-rdynamic",
                str(cls.root / "src/cases.cc"), str(cls.root / "driver.cc"), "-ldl", "-o", str(binary))
            cls.native[profile["id"]] = binary
        cls.sanitized = cls.build / "sanitized"
        run("clang++", "-std=c++23", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            "-fno-omit-frame-pointer", str(cls.root / "src/cases.cc"), str(cls.root / "driver.cc"), "-o", str(cls.sanitized))

    @classmethod
    def tearDownClass(cls):
        if cls.work.exists():
            binaries = {name: {"file": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()} for name, path in {**cls.native, "sanitized": cls.sanitized}.items()}
            (cls.work / "native-build.json").write_text(json.dumps({"compiler": run("clang++", "--version").stdout, "profiles": json.loads((ENVIRONMENT / "profiles.json").read_text()), "source_sha256": hashlib.sha256((cls.root / "src/cases.cc").read_bytes()).hexdigest(), "binaries": binaries, "trace_flags": ["-finstrument-functions", "-DLIFETIME_NATIVE_TRACE", "-rdynamic", "-ldl"], "sanitizer_flags": ["-std=c++23", "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]}, indent=2))

    def functions(self, profile=None):
        profile = profile or self.report["profiles"][0]
        return {f["qualified_name"].removeprefix("lifetime_fixture::"): f for f in profile["functions"]}

    def trace(self, name, arguments=(), *, profile=None, **options):
        profile = profile or self.report["profiles"][0]
        return execute(self.report, profile["id"], self.functions(profile)[name]["id"], list(arguments), **options)

    def test_actual_shared_inventory_binding_and_dependency_closures(self):
        source = inventory(*self.inputs, include_prefixes=["src"])
        self.assertEqual(self.report["source_revision"], run("git", "-C", str(self.root), "rev-parse", "HEAD").stdout.strip())
        self.assertFalse(self.report["source_dirty"])
        self.assertEqual(self.report["implementation"], current_implementation())
        for profile, inventoried in zip(self.report["profiles"], source["profiles"]):
            self.assertEqual(profile["status"], "extracted")
            self.assertEqual(profile["input_fingerprint"], inventoried["input_fingerprint"])
            self.assertEqual({f["id"] for f in profile["functions"]}, {f["id"] for f in inventoried["functions"]})
            functions = self.functions(profile)
            self.assertEqual(functions["transfer"]["closure_status"], "extracted")
            self.assertGreaterEqual(len(functions["transfer"]["dependencies"]), 3)
            for function in profile["functions"]:
                self.assertNotEqual(function["proof_status"], "proved")
                self.assertFalse(any(d["used_as_axiom"] for d in function["dependencies"]))
                for node in walk_nodes(function["body"]):
                    self.assertEqual(node["source"]["begin"]["file"], "src/cases.cc")
                    self.assertGreater(node["source"]["begin"]["line"], 0)

    def test_compiled_results_and_destructor_traces_six_profiles(self):
        expected_destructors = {"normal": 1, "transfer": 2, "nested": 2, "exceptional": 1, "allocation_catch": 1, "exception_payload": 1}
        for profile in self.report["profiles"]:
            for name in expected_destructors:
                for value in (0, 19, 4294967295):
                    with self.subTest(profile=profile["id"], name=name, value=value):
                        trace = self.trace(name, [value], profile=profile)
                        native = run(str(self.native[profile["id"]]), name, str(value))
                        self.assertEqual(native.stdout.strip(), "normal " + str(trace["outcome"]["value"]))
                        self.assertEqual(trace["outcome"]["kind"], "normal")
                        self.assertEqual(trace["proof_status"], "unproved")
                        self.assertEqual(trace["live_resources"], [])
                        directory = self.work / "traces" / profile["id"]
                        directory.mkdir(parents=True, exist_ok=True)
                        (directory / (name + "-" + str(value) + ".json")).write_text(json.dumps({"arguments": [value], "native_command": [str(self.native[profile["id"]]), name, str(value)], "native_stdout": native.stdout, "native_stderr": native.stderr, "reference": trace}, indent=2))
                        count = expected_destructors[name]
                        self.assertEqual(sum(e["event"] == "destructor-begin" for e in trace["trace"]), count)
                        self.assertEqual(sum(line.startswith("destructor-begin ") for line in native.stderr.splitlines()), count)
                        self.assertEqual(sum(line.startswith("destructor-end ") for line in native.stderr.splitlines()), count)

    def test_destroy_ends_only_live_fields_in_reverse_declaration_order(self):
        for name in ("normal", "exceptional", "nested_destructor_exception"):
            with self.subTest(name=name):
                trace = self.trace(name, [19])
                self.assertEqual(trace["outcome"], {"kind": "normal", "value": 1})
                heap = trace["heap"]
                owner = next(obj for obj in heap.values() if "resource" in obj.get("fields", {}))
                fields = owner["fields"]
                ended = [event["object"] for event in trace["trace"]
                         if event["event"] == "end-lifetime" and heap[event["object"]]["storage"] == "record-field"]
                self.assertEqual(ended, [fields[key]["object"] for key in ("state", "cleanups", "resource")])
                self.assertEqual(owner["record_state"], "dead")
                for field in ended:
                    self.assertFalse(heap[field]["alive"])
                    self.assertFalse(heap[field]["storage_alive"])

    def test_allocation_failure_and_constructor_unwinding(self):
        for name in ("normal", "transfer", "nested", "exceptional"):
            trace = self.trace(name, [19], allocation_failure_at=1)
            self.assertEqual(trace["outcome"]["kind"], "exception")
            self.assertEqual(trace["live_resources"], [])
            self.assertFalse(any(e["event"] == "destructor-begin" for e in trace["trace"]))
        trace = self.trace("nested", [19], allocation_failure_at=2)
        self.assertEqual(trace["outcome"]["kind"], "exception")
        self.assertEqual(trace["live_resources"], [])
        self.assertEqual(sum(e["event"] == "destructor-begin" for e in trace["trace"]), 1)
        caught = self.trace("allocation_catch", [19], allocation_failure_at=1)
        self.assertEqual(caught["outcome"], {"kind": "normal", "value": 0})
        self.assertEqual(caught["live_resources"], [])
        failed = self.trace("constructor_failure")
        self.assertEqual(failed["outcome"], {"kind": "normal", "value": 0})
        self.assertEqual(len(failed["live_resources"]), 1)
        self.assertFalse(any(e["event"] == "destructor-begin" for e in failed["trace"]))

    def test_initializer_failure_and_exceptional_destructors(self):
        for name, expected in (("initializer_failure", 5), ("destructor_exception", 1)):
            trace = self.trace(name)
            self.assertEqual(trace["outcome"], {"kind": "normal", "value": expected})
            self.assertEqual(trace["live_resources"], [])
            native = run(str(self.native["c++23-dev"]), name, "0")
            self.assertEqual(native.stdout.strip(), "normal " + str(expected))
        failed = self.trace("initializer_failure", allocation_failure_at=1)
        self.assertEqual(failed["outcome"]["kind"], "exception")
        self.assertEqual(failed["live_resources"], [])
        terminated = self.trace("double_exception")
        self.assertEqual(terminated["outcome"]["kind"], "terminate")
        native = subprocess.run([str(self.native["c++23-dev"]), "double_exception", "0"], text=True, capture_output=True, timeout=30)
        self.assertNotEqual(native.returncode, 0)
        self.assertIn("terminate", native.stderr)

    def test_negative_model_and_valid_native_sanitizers(self):
        self.assertEqual(self.trace("nonvoid_fallthrough", [False])["outcome"]["kind"], "undefined")
        self.assertEqual(self.trace("nonvoid_fallthrough", [True])["outcome"]["value"], 1)
        for name in ("double_cleanup", "broken_ownership", "use_after_lifetime"):
            with self.subTest(name=name):
                trace = self.trace(name)
                self.assertEqual(trace["outcome"]["kind"], "undefined")
        for name in ("normal", "transfer", "nested", "exceptional", "default_catch"):
            process = run(str(self.sanitized), name, "19")
            (self.work / ("sanitizer-valid-" + name + ".json")).write_text(json.dumps({
                "exit_code": process.returncode, "stdout": process.stdout, "stderr": process.stderr}, indent=2))
        for name in ("missing_cleanup", "constructor_failure"):
            with self.subTest(name=name):
                self.assertTrue(self.trace(name)["live_resources"])
                process = subprocess.run([str(self.sanitized), name, "0"], text=True, capture_output=True, timeout=30,
                    env={**os.environ, "ASAN_OPTIONS": "detect_leaks=1"})
                (self.work / ("sanitizer-" + name + ".json")).write_text(json.dumps({"exit_code": process.returncode, "stdout": process.stdout, "stderr": process.stderr, "reference": self.trace(name)}, indent=2))
                self.assertNotEqual(process.returncode, 0)
                self.assertIn("LeakSanitizer", process.stderr)

    def test_recursive_subobjects_cleanup_partial_construction_and_valid_native(self):
        names = ('nested_subobject','nested_move','nested_initializer_failure','nested_destructor_exception','partial_record')
        for profile in self.report['profiles']:
            functions = self.functions(profile)
            for name in names:
                for value in (0,19,4294967295):
                    with self.subTest(profile=profile['id'],name=name,value=value):
                        arguments = [] if name == 'partial_record' else [value]
                        trace = self.trace(name,arguments,profile=profile)
                        expected = value if name == 'nested_subobject' else 0 if name == 'partial_record' else 1
                        self.assertEqual(trace['outcome'],{'kind':'normal','value':expected})
                        self.assertEqual(trace['live_resources'],[])
                        native = run(str(self.native[profile['id']]),name,str(value))
                        self.assertEqual(native.stdout.strip(),'normal '+str(expected))
                        directory=self.work/'subobject-traces'/profile['id'];directory.mkdir(parents=True,exist_ok=True)
                        (directory/(name+'-'+str(value)+'.json')).write_text(json.dumps({'arguments':arguments,
                            'reference':trace,'native_stdout':native.stdout,'native_stderr':native.stderr},indent=2))
                self.assertEqual(functions[name]['closure_status'],'extracted')
            for name in names:
                run(str(self.sanitized),name,'19')
        for name in ('nested_initializer_failure','partial_record','nested_move','nested_destructor_exception'):
            arguments=[] if name=='partial_record' else [19]
            failed=self.trace(name,arguments,allocation_failure_at=1)
            self.assertEqual(failed['outcome']['kind'],'exception')
            self.assertEqual(failed['live_resources'],[])
            self.assertFalse(any(event['event']=='destructor-begin' for event in failed['trace']))
        for name in ('nested_double_cleanup','nested_broken_ownership'):
            trace=self.trace(name,[19] if name=='nested_double_cleanup' else [])
            self.assertEqual(trace['outcome']['kind'],'undefined')
        self.assertEqual(self.trace('nested_double_exception')['outcome']['kind'],'terminate')
        unsupported=self.functions()['unresolved_child_constructor']
        self.assertEqual(unsupported['closure_status'],'unsupported')
        constructor=self.functions()['ImplicitChild::ImplicitChild']
        self.assertEqual(constructor['closure_status'],'unsupported')
        self.assertTrue(any(dependency['target']==constructor['id'] and dependency['status']=='unsupported'
            and not dependency['used_as_axiom'] for dependency in unsupported['dependencies']))
        diagnostic=next(item for item in constructor['unsupported'] if 'default subobject construction' in item['reason'])
        declaration=next(node for node in walk_nodes(unsupported['body']) if node['op']=='construct')
        field=declaration['variable']['type']['fields'][0]
        self.assertEqual(diagnostic['source'],field['source'])
        self.assertEqual(diagnostic['source']['begin']['file'],'src/cases.cc')

    def test_subobject_cleanup_schema_requires_complete_reverse_canonical_fields(self):
        for mutation in ('missing-cleanup','wrong-field','wrong-call','wrong-order','old-version'):
            changed=copy.deepcopy(self.report)
            name='LaterInitializationFailure::~LaterInitializationFailure' if mutation=='wrong-order' else 'Outer::~Outer'
            function=next(f for f in changed['profiles'][0]['functions'] if f['id']==self.functions()[name]['id'])
            body=function['body']
            if mutation=='missing-cleanup':body['cleanups']=[];body['cleanup_origins']=[]
            elif mutation=='wrong-field':body['cleanups'][0]['receiver']['field_usr']='wrong'
            elif mutation=='wrong-call':body['cleanups'][0]['invocation']['target']=function['id']
            elif mutation=='wrong-order':body['cleanups'].reverse();body['cleanup_origins'].reverse()
            else:changed['schema_version']=1
            with self.subTest(mutation=mutation),self.assertRaises(IRError):validate(changed)

    def test_default_member_initialization_uses_original_fields_and_overrides(self):
        for profile in self.report['profiles']:
            functions=self.functions(profile);by_id={f['id']:f for f in profile['functions']}
            for name,expected in (('default_override',None),('default_defaults',2),('default_observe',1),('default_catch',41)):
                function=functions[name]
                self.assertEqual(function['closure_status'],'extracted',function['unsupported'])
                construct=next(n for n in walk_nodes(function['body']) if n['op']=='construct')
                constructor=by_id[construct['invocation']['target']]
                fields=[n for n in constructor['body']['statements'] if n['op']=='initialize-field']
                self.assertEqual([n['field']['name'] for n in fields],['first','second','cleanups','value'])
                calls=[n for n in walk_nodes(constructor['body']) if n['op']=='call' and n['target']==functions['default_value']['id']]
                self.assertEqual(len(calls),1 if name=='default_catch' else 0)
                for value in (0,19,4294967295):
                    trace=self.trace(name,[value],profile=profile)
                    native=run(str(self.native[profile['id']]),name,str(value))
                    self.assertEqual(trace['outcome'],{'kind':'normal','value':value if expected is None else expected})
                    self.assertEqual(native.stdout.strip(),'normal '+str(value if expected is None else expected))
                    self.assertEqual(trace['live_resources'],[])
                    directory=self.work/'default-traces'/profile['id'];directory.mkdir(parents=True,exist_ok=True)
                    (directory/(name+'-'+str(value)+'.json')).write_text(json.dumps({'arguments':[value],'reference':trace,
                        'native_stdout':native.stdout,'native_stderr':native.stderr},indent=2))
            for value in (0,19,4294967295):
                trace=self.trace('default_twice',[value],profile=profile)
                native=run(str(self.native[profile['id']]),'default_twice',str(value))
                self.assertEqual(trace['outcome'],{'kind':'normal','value':4})
                self.assertEqual(native.stdout.strip(),'normal 4')
                directory=self.work/'default-traces'/profile['id'];directory.mkdir(parents=True,exist_ok=True)
                (directory/('default_twice-'+str(value)+'.json')).write_text(json.dumps({'arguments':[value],
                    'reference':trace,'native_stdout':native.stdout,'native_stderr':native.stderr},indent=2))
        self.assertEqual(self.trace('default_uninitialized')['outcome']['kind'],'undefined')
        self.assertEqual(self.functions()['bitfield_record']['closure_status'],'unsupported')
        self.assertTrue(any('bit-field' in item['reason'] for item in self.functions()['BitFieldRecord::BitFieldRecord']['unsupported']))

    def test_scalar_consumers_reject_extension_and_schema_rejects_mutations(self):
        with self.assertRaises(IRError):
            validate_scalar(self.report)
        with self.assertRaises(IRError):
            execute_scalar(self.report, "c++23-dev", self.functions()["normal"]["id"], [1])
        for mutation in ("missing-op", "duplicate", "bad-type", "wrong-role"):
            changed = copy.deepcopy(self.report)
            function = next(f for f in changed["profiles"][0]["functions"] if f["id"] == self.functions()["normal"]["id"])
            nodes = list(walk_nodes(function["body"]))
            construct = next(n for n in nodes if n["op"] == "construct")
            if mutation == "missing-op":
                del construct["invocation"]["op"]
            elif mutation == "duplicate":
                construct["cleanup"]["id"] = construct["invocation"]["id"]
            elif mutation == "bad-type":
                construct["variable"]["type"]["fields"][0]["type"]["bits"] = 7
            else:
                construct["cleanup"] = construct["variable"]
            with self.subTest(mutation=mutation), self.assertRaises((IRError, KeyError)):
                validate(changed)

    def test_implementation_and_source_mutations_invalidate_evidence(self):
        changed = copy.deepcopy(self.report)
        changed["implementation"]["fingerprint"] = "0" * 64
        with self.assertRaises(IRError):
            execute(changed, "c++23-dev", self.functions()["normal"]["id"], [1])
        path = self.root / "src/cases.cc"
        original = path.read_text()
        try:
            path.write_text(original.replace("return count;", "return count + 1u;", 1))
            fresh = extract_lifetime(*self.inputs, selected_profiles=["c++23-dev"], include_prefixes=["src"])
            newer = next(f for f in fresh["profiles"][0]["functions"] if f["id"] == self.functions()["normal"]["id"])
            self.assertNotEqual(newer["source_fingerprint"], self.functions()["normal"]["source_fingerprint"])
            self.assertNotEqual(newer["ir_fingerprint"], self.functions()["normal"]["ir_fingerprint"])
            self.assertTrue(fresh["source_dirty"])
        finally:
            path.write_text(original)


if __name__ == "__main__":
    unittest.main()
