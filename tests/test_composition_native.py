"""Actual three-crate verdict and separate baseline declaration joins."""

from collections import Counter
from functools import cache
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import scaffold
from cpp_contracts.executable.codegen.actions import (
    action_graph, input_snapshot, mir_arguments, sha256, verdict_action,
)
from cpp_contracts.executable.codegen.closure import kernel_cache_closure
from cpp_contracts.executable.codegen.entry import EntryConfig, ObservableScalarStrategy
from cpp_contracts.executable.codegen.theorem import match_theorem_layers
from cpp_contracts.executable.constructive_logic import (
    prepare_constructive_caches,
    verify_constructive_isolation,
)
from cpp_contracts.executable.composition import baseline
from cpp_contracts.executable.composition.baseline import DEPENDENCIES, inspect_baseline
from cpp_contracts.executable.composition.calls import materialize_closed_calls
from cpp_contracts.executable.composition.evidence import CALL_ROOTS, _parse_kernel_log
from cpp_contracts.executable.composition.elf import rattle_load_layout
from cpp_contracts.executable.composition.rto import Refusal, reify_object
from cpp_contracts.executable.composition.selected import selected_signatures
from cpp_contracts.executable.composition.trace import check_baseline_trace
from cpp_contracts.executable.encoding import checksum
from cpp_contracts.inventory import inventory
from cpp_contracts.verification import BuildResources, ProofTools, assess_source_contracts
from cpp_contracts.verification.check import invoke
from cpp_contracts.verification.resources import build_resource_arguments


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


@unittest.skipUnless(os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS") or
                     os.environ.get("CPP_CONTRACTS_EXECUTION_IMAGE"), "requires installed proof tools")
class ClosedCallTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.out = Path(os.environ["CPP_CONTRACTS_TEST_ARTIFACTS"]).resolve()
        cls.out.mkdir(parents=True)
        cls.tools = ProofTools(Path("/opt/rattle/rattle"), Path("/usr/local/bin/antt"),
                               Path("/usr/local/bin/antt-core"), Path("/usr/local/bin/bazel"), timeout=120)
        cls.project = cls.out / "project"

    def checked(self, name, args, cwd, *, environment=None, timeout=120):
        result = invoke(args, cwd, self.out / (name + ".log"), timeout=timeout,
                        stderr_log=self.out / (name + ".stderr.log"), environment=environment)
        save(self.out / (name + ".json"), result)
        self.assertEqual(result["status"], "checked", result)

    def generate(self):
        source = self.out / "source"
        source.mkdir()
        shutil.copyfile(Path(__file__).parent / "fixtures/codegen/observable.cc", source / "observable.cc")
        database = source / "compile_commands.json"
        save(database, [{"directory": str(source), "file": "observable.cc",
                         "arguments": ["clang++", "-c", "observable.cc"]}])
        env = Path(__file__).resolve().parents[1] / "environment"
        inputs = source, database, env / "profiles.json", env / "toolchain.lock.json"
        options = {"selected_profiles": ["c++23-dev"], "include_prefixes": ["."]}
        scaffold(inventory(*inputs, **options))
        sidecar = source / "observable.cc.contracts.hpp"
        sidecar.write_text(sidecar.read_text().replace("//@ status pending\n",
            "//@ status ready\n//@ requires x < 4294967295\n//@ ensures result == x + 1\n"
            "//@ throws false\n//@ modifies nothing\n"))
        for args in (["init", "-q"], ["add", "."], ["-c", "commit.gpgsign=false", "-c", "user.name=Fixture",
                     "-c", "user.email=fixture@example.invalid", "commit", "-qm", "Record source input"]):
            subprocess.run(["git", "-C", source, *args], check=True, timeout=30)
        directory = self.out / "assessment"
        report = assess_source_contracts(*inputs, directory, self.tools, **options,
            strategy=ObservableScalarStrategy(EntryConfig((41,))))
        function, = [f for p in report["profiles"] for f in p["functions"]]
        self.assertEqual(report["status"], "unproved")
        for key in ("source_contract", "source_contract_kernel", "kernel:obligations.entry_precondition",
                    "kernel:obligations.entry_contract"):
            self.assertEqual(function["checks"][key]["status"], "checked")
        self.assertIs(function["binding"]["source_dirty"], False)
        original = directory / function["binding"]["fingerprint"]
        self.original = original
        self.capture = materialize_closed_calls(original, self.project)
        signatures = selected_signatures(self.project)
        self.assertEqual(signatures["leaf"], signatures["bridge"])

    def check_elf_mutations(self, dest, data, placement):
        bridge = placement["functions"][2]["address"]
        # Only the ELF changes here. Share the decoded declarations across
        # these four cases, but recheck every object hash and placement each time.
        with patch.object(baseline, "_inspect_objects", cache(baseline._inspect_objects)):
            for at, reason in [(4096 + 16, "relative pointer"), (bridge - 10, "recipe bytes"),
                               (bridge + 40, "body of bridge"), (placement["main_call"] + 1, "startup call")]:
                with self.subTest(offset=at), self.assertRaisesRegex(Refusal, reason):
                    mutated = bytearray(data)
                    mutated[at] ^= 1
                    inspect_baseline(dest, linked=mutated)

            # A changed object must invalidate the shared decode, even for
            # the original ELF. The object corruption tests below run uncached.
            leaf = dest / "leaf.rto"
            original = leaf.read_bytes()
            try:
                leaf.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
                with self.assertRaisesRegex(Refusal, "baseline object changed during inspection"):
                    inspect_baseline(dest, linked=data)
            finally:
                leaf.write_bytes(original)

    def baseline(self):
        dest = self.out / "baseline"
        dest.mkdir()
        compiler = self.tools.rattle_root / "build/rattle"
        for name, dependencies in DEPENDENCIES.items():
            library = name not in ("leaf", "bridge", "calls")
            root = (self.tools.rattle_root / "library" / name / "src/lib.rt" if library else
                    self.project / ("src/main.rt" if name == "calls" else name + "/src/lib.rt"))
            for step, extension in (("interface", ".rti"), ("object", ".rto")):
                args = [compiler, step, "--crate-name", name]
                if library:
                    args += ["--library-crates", name]
                args += ["--threads", "1", "--output", dest / (name + extension)]
                if step == "object":
                    args += ["--baseline"]
                for option, suffix in (("--interface", ".rti"), ("--codegen-interface", ".rtc")):
                    for dep in dependencies:
                        args += [option, dest / (dep + suffix)]
                if step == "interface":
                    args += ["--codegen-output", dest / (name + ".rtc")]
                self.checked(name + "-" + step, [*args, root], dest)
                if name == "leaf" and step == "object":
                    leaf_args = args.copy()

        # The baseline linker is separate from the verdict. Never execute its output.
        binary = self.out / "baseline.elf"
        objects = [dest / (crate + ".rto") for crate in DEPENDENCIES]
        link = [compiler, "link", "--unproved", "--crate-name", "calls", "--threads", "1", "--output"]
        self.checked("baseline-link", [*link, binary, *objects], dest)
        data = binary.read_bytes()
        trace = check_baseline_trace(self.original, dest, binary, self.tools, self.out / "trace")
        report = trace["baseline"]
        save(self.out / "trace.json", trace)
        self.assertEqual(trace["outcome"], "unproved")
        for root in ("elaboration", "both_kernels"):
            self.assertEqual(trace["checks"][root]["status"], "checked", trace["checks"])

        placement = report["placement"]
        self.assertEqual(placement["outcome"], "unproved")
        self.assertEqual(placement["layout"]["sha256"], sha256(binary))
        self.assertEqual([row["role"] for row in placement["functions"]],
                         ["arithmetic", "leaf", "bridge", "main"])
        self.check_elf_mutations(dest, data, placement)

        # Rebuild and relink a valid object with the same signature but a
        # different increment. Placement must still match its own ELF.
        wrong = self.out / "wrong"
        materialize_closed_calls(self.original, wrong, wrong_leaf=True)
        altered = wrong / "objects"
        altered.mkdir()
        for obj in objects:
            if obj.name != "leaf.rto":
                shutil.copyfile(obj, altered / obj.name)
        leaf_args[leaf_args.index("--output") + 1] = altered / "leaf.rto"
        self.checked("wrong-leaf", [*leaf_args, wrong / "leaf/src/lib.rt"], altered)
        other = wrong / "baseline.elf"
        self.checked("wrong-link", [*link, other, *(altered / obj.name for obj in objects)], altered)
        negative = check_baseline_trace(self.original, altered, other, self.tools, wrong / "trace")
        self.assertNotEqual(other.read_bytes(), data)
        self.assertEqual(set(negative["checks"]), {"elaboration"})
        self.assertEqual(negative["checks"]["elaboration"]["exit_code"], 1)
        diagnostic = (wrong / "trace/antt.log").read_text()
        for vendor in ("intel", "amd"):
            self.assertIn(f"TypeMismatch: in `{vendor}_path`", diagnostic)

        altered_source = wrong / "assessment"
        shutil.copytree(self.original, altered_source, ignore=shutil.ignore_patterns("proof-cache"))
        model = altered_source / "specification/src/Lib.antt"
        model.write_text(model.read_text() + "\n-- changed after assessment\n")
        with self.assertRaisesRegex(Refusal, "source model differs"):
            check_baseline_trace(altered_source, dest, binary, self.tools, wrong / "stale")

        save(self.out / "baseline.json", report)
        self.assertEqual(report["outcome"], "unproved")
        self.assertFalse(report["runtime_start_defined"])
        self.assertTrue(report["layout_bounds"]["has_near"])
        self.assertGreater(report["layout_bounds"]["name_bytes"], 0)
        self.assertGreater(report["layout_bounds"]["image_bytes"], 8 * 4096)
        self.assertTrue(all(row["target"][0] == "Runtime" or row["target"] == ["Static", 2001]
                            for row in report["unresolved_targets"]))
        self.assertIn(["Static", 2001], [row["target"] for row in report["unresolved_targets"]])
        edges = Counter((row["consumer"], row["provider"]) for row in report["imports"])
        for pair in (("calls", "bridge"), ("bridge", "leaf"), ("leaf", "core")):
            self.assertEqual(edges[pair], 1)
        self.assertEqual(edges["alloc", "calls"], 4)
        for name in ("calls", "bridge", "leaf"):
            model = reify_object(dest / (name + ".rto"))
            self.assertEqual(model["object"]["imports"],
                             [e["declaration"] for e in report["imports"] if e["consumer"] == name])
        path = dest / "heap.rto"
        data = path.read_bytes()
        try:
            path.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
            with self.assertRaises(Refusal):
                inspect_baseline(dest)
        finally:
            path.write_bytes(data)

        # Redirect bridge's only function relocation to leaf's provider in
        # core. It exists globally but bridge never imported that function.
        path = dest / "bridge.rto"
        data = path.read_bytes()
        model = reify_object(path)
        block, = model["blocks"]
        old, = model["object"]["imports"]
        new, = reify_object(dest / "leaf.rto")["object"]["imports"]
        self.assertEqual(old["symbol"][0], "Function")
        self.assertEqual(new["symbol"][0], "Function")
        payload = bytes(block["literal"][:-8])
        target = old["symbol"][1].to_bytes(8, "little")
        self.assertEqual(payload.count(target), 1)
        changed = payload.replace(target, new["symbol"][1].to_bytes(8, "little"))
        index = bytes(model["index_literal"][:-8])
        self.assertEqual(index.count(checksum(payload)), 1)
        updated = index.replace(checksum(payload), checksum(changed))
        try:
            path.write_bytes(data.replace(bytes(block["literal"]), changed + checksum(changed))
                             .replace(bytes(model["index_literal"]), updated + checksum(updated)))
            self.assertEqual(reify_object(path)["object"]["imports"], [old])
            with self.assertRaisesRegex(Refusal, "bridge uses undeclared target"):
                inspect_baseline(dest)
        finally:
            path.write_bytes(data)
        self.assertEqual(inspect_baseline(dest, linked=binary.read_bytes()), report)

    def ordered_proofs(self, argv, inputs):
        # The pinned verdict uses the type-checked files for ordinary
        # libraries and theorem files for the sliced standard library and main.
        suffixes = (".theorem", ".typing")
        names = [word for word in argv if word.endswith(suffixes)]
        expected = [name + (".typing" if name in {"leaf", "bridge"} else ".theorem")
                    for name in DEPENDENCIES]
        self.assertEqual([Path(name).name for name in names], expected)
        self.assertEqual(names, argv[-len(names):])
        self.assertEqual(set(names), {n for n in inputs if n.endswith(suffixes)})
        bodies = [argv[i+1] for i, arg in enumerate(argv) if arg == "--bodies"]
        self.assertEqual(bodies, [str(Path(name).with_suffix(".rtb")) for name in names])
        self.assertEqual(set(bodies), {n for n in inputs if n.endswith(".rtb")})
        return names

    def quoted_code(self, cache, layer):
        library = "Quoted-" + layer["crate"]
        if layer["lower"] is not None:
            library += f'-lower{layer["lower"]}'
        # A large quotation can export code from a numbered piece.
        bindings = []
        for path in cache.glob("Quoted-*.oantt"):
            if not re.fullmatch(re.escape(library) + r"(?:\.piece'[0-9]+)?", path.stem):
                continue
            with path.open("rb") as stream:
                for label, name in (("module", path.stem), ("library", library)):
                    header = next(line for line in stream if line.startswith(f"--@ {label} ".encode()))
                    self.assertEqual(header.decode().strip(), f"--@ {label} {name}")
                interface = json.loads(next(line[14:] for line in stream if line.startswith(b"--@ interface ")))
            for export in interface["exports"]:
                if export["spelling"] == "code" and export["pub"]:
                    item = interface["globals"][export["global"]]
                    self.assertEqual(item["kernel"], {"def": path.stem + ".code"})
                    self.assertFalse(item["axiom"] or item["private"])
                    bindings.append(path.stem)
        binding, = bindings
        return binding

    def check_program(self, graph, root, mir, names):
        layers = match_theorem_layers(mir, [root / n for n in names], main_crate="calls")
        save(self.out / "layers.json", layers)
        caches = kernel_cache_closure(graph, target="//:calls")["kernel_inputs"]
        self.assertEqual(len(caches), 23)
        before = input_snapshot(root, {"inputs": caches})
        effective_caches, isolation = prepare_constructive_caches(
            root, caches, tools=self.tools, output_directory=self.out / "constructive-logic",
            roots=CALL_ROOTS,
        )
        save(self.out / "constructive-isolation.json", isolation)
        self.assertIs(isolation["allow_axioms_flags_used"], False)
        log = self.out / "program.log"
        show = [word for name in CALL_ROOTS for word in ("--show", name)]
        run = invoke([self.tools.antt_core, "--kernel", "both", "-j", "2", "--process-memory", "10GiB",
                      "--step-limit", "200000000", "--allow-native-ext", "nat,list,char,string",
                      *show, *effective_caches],
                     root, log, timeout=1800)
        save(self.out / "program.json", {"run": run, "inputs": before, "constructive_isolation": isolation,
                                         "outcome": "unproved"})
        after = input_snapshot(root, {"inputs": caches})
        save(self.out / "program-after.json", after)
        self.assertEqual(after, before)
        self.assertTrue(verify_constructive_isolation(isolation, root=root, original_caches=caches,
                                                      antt_root=self.tools.antt_root))
        self.assertEqual(run["exit_code"], 0, log.read_text()[-1000:])
        terms = _parse_kernel_log(log.read_text(), CALL_ROOTS, exit_code=run["exit_code"],
                                  cache_count=len(effective_caches))
        self.assertEqual(terms["whole_exit_code"], 0)
        self.assertEqual(terms["whole_diagnostic"], [])
        save(self.out / "statements.json", terms)
        program = terms["terms"][-1]["statement"]
        self.assertIn('"RattleGuarantees.Verified.IsVerified"', program)
        self.assertIn('"RattleLanguage.Target.x86_64"', program)
        self.assertIn(f'(\\nat {layers["main"]}) ("Rattle-calls-contracts.main-guarantee"', program)
        expected = [self.quoted_code(root / caches[-1], row) for row in layers["ordered_layers"]]
        self.assertEqual(re.findall(r'"(Quoted-[^"]+)\.code"', program), expected)

    def test_selected_call_verdict_and_baseline_objects(self):
        self.generate()
        self.baseline()
        project = self.project
        resources = BuildResources(jobs=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_JOBS", "2")),
                                   memory_mb=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_MEMORY_MB", "12000")))
        bazel = [self.tools.bazel, "--batch", "--ignore_all_rc_files",
                 "--output_user_root=" + str(project / "bazel-output")]
        flags = ["--repo_contents_cache=", "--define=checked=off"]
        self.checked("build", [*bazel, "build", *flags, *build_resource_arguments(resources), "//:calls"],
                     project, timeout=3600)
        self.checked("actions", [*bazel, "aquery", *flags, "--output=jsonproto", "--include_artifacts=true",
                                 "--include_commandline=true", "--include_param_files=true", "deps(//:calls)"], project)
        self.checked("execution-root", [*bazel, "info", "--repo_contents_cache=", "execution_root"], project)
        root, = [Path(line.strip()) for line in (self.out / "execution-root.log").read_text().splitlines()
                 if line.strip().startswith("/") and Path(line.strip()).is_dir()]
        graph = action_graph((self.out / "actions.log").read_text())
        action = verdict_action(graph, crate="calls")
        argv = action["arguments"]
        self.assertEqual(argv[argv.index("--crate-name") + 1], "calls")
        self.assertIn("--no-fallback", argv)
        self.assertNotIn("-O3", argv)
        self.assertEqual(sha256(root / argv[0]), sha256(self.tools.rattle_root / "build/rattle"))
        inputs = input_snapshot(root, action)
        mir = self.out / "calls.mir"
        self.checked("mir", mir_arguments(action, mir), root, environment=action["environment"], timeout=600)
        self.assertGreater(mir.stat().st_size, 0)
        self.assertEqual(input_snapshot(root, action), inputs)
        layers = self.out / "theorems"
        layers.mkdir()
        names = self.ordered_proofs(argv, inputs)
        for index, name in enumerate(names):
            copy = layers / f"{index:03d}-{Path(name).name}"
            shutil.copyfile(root / name, copy)
            self.assertEqual(sha256(copy), inputs[name]["files"][""])
        for name in ("calls", "calls.verdict", "calls.theorem"):
            shutil.copyfile(project / "bazel-bin" / name, self.out / name)
        elf = (self.out / "calls").read_bytes()
        self.assertEqual(elf, (self.out / "calls.verdict").read_bytes())
        self.assertEqual(rattle_load_layout(elf)["sha256"], sha256(self.out / "calls"))
        self.assertEqual(self.capture["generated_inputs"],
                         {n: sha256(project / n) for n in self.capture["generated_inputs"]})
        save(self.out / "verdict-inputs.json", {"action": action, "inputs": inputs,
            "compiler": sha256(root / argv[0]), "outcome": "unproved",
            "scope": "MIR verdict and separate baseline objects. No origin or process theorem."})
        self.check_program(graph, root, mir, names)
        self.assertEqual(input_snapshot(root, action), inputs)
