"""Scheduling/argv functional tests; the recording executable proves no theorem."""

from dataclasses import FrozenInstanceError, replace
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tracemalloc
import unittest

from isolated_case import is_child, run_case

from cpp_contracts.verification import BuildResources, ProofTools
from cpp_contracts.verification.backend import rattle_build_file, rattle_module_file
from cpp_contracts.verification.check import file_hash
from cpp_contracts.verification.resources import build_resource_arguments, build_resource_settings


class BuildResourceTests(unittest.TestCase):
    def test_tool_hash_bounds_memory_and_detects_changed_tail(self):
        if not is_child(self.id()):
            run_case(self.id(), timeout=30)
            return
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "tool"
            data = bytes(range(256)) * 32768 + b"end"
            path.write_bytes(data)
            tracemalloc.start()
            try:
                actual = file_hash(path)
                _, peak = tracemalloc.get_traced_memory()
            finally:
                tracemalloc.stop()
            self.assertEqual(actual, hashlib.sha256(data).hexdigest())
            self.assertLess(peak, 2 * 1024 * 1024)
            with path.open("r+b") as stream:
                stream.seek(-1, os.SEEK_END)
                stream.write(b"!")
            self.assertNotEqual(file_hash(str(path)), actual)

    def test_suite_environment_selects_the_same_policy_for_race_tools(self):
        tests = Path(__file__).resolve().parent
        script = ("import sys; sys.path.insert(0, " + repr(str(tests)) + "); "
                  "import test_verification as t; "
                  "assert t.proof_tools(t.RATTLE,t.ANTT,t.ANTT_CORE,t.BAZEL).build_resources "
                  "== t.BuildResources(jobs=1,memory_mb=8192)")
        env = {**os.environ, "CPP_CONTRACTS_TEST_BUILD_JOBS": "1",
               "CPP_CONTRACTS_TEST_BUILD_MEMORY_MB": "8192"}
        subprocess.run([sys.executable, "-c", script], env=env, check=True, capture_output=True, timeout=10)
        refused = subprocess.run([sys.executable, "-c", script],
                                 env={**env, "CPP_CONTRACTS_TEST_BUILD_JOBS": "0"},
                                 capture_output=True, text=True, timeout=10)
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("build resources require integer jobs", refused.stderr)

    def test_only_concrete_bounded_integer_scheduling_is_accepted(self):
        for settings in ({"jobs": True}, {"jobs": "1"}, {"jobs": 1.0}, {"jobs": 0},
                         {"jobs": -1}, {"jobs": 257}, {"memory_mb": False},
                         {"memory_mb": "12000"}, {"memory_mb": 127}, {"memory_mb": 1048577}):
            with self.subTest(settings=settings), self.assertRaises(ValueError):
                BuildResources(**settings)
        config = BuildResources(jobs=1)
        with self.assertRaises(FrozenInstanceError):
            config.jobs = 2
        with self.assertRaises(ValueError):
            build_resource_settings({"jobs": 1, "memory_mb": 12000})
        class UnreviewedResources(BuildResources):
            pass
        with self.assertRaises(ValueError):
            build_resource_settings(UnreviewedResources())
        object.__setattr__(config, "jobs", "1 --unproved")
        with self.assertRaises(ValueError):
            build_resource_arguments(config)

    def test_actual_child_argv_and_result_retain_scheduling_without_proof_flags(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            # Unit-only recording executable deliberately refuses every check.
            # It exercises the real subprocess/argv path, never proof acceptance.
            recorder = root / "refusing-checker"
            recorder.write_text("#!" + sys.executable + "\nimport json,sys\nprint(json.dumps(sys.argv[1:]))\nsys.exit(1)\n")
            recorder.chmod(0o755)
            original = ProofTools(root / "rattle", recorder, recorder, recorder)
            for index, config in enumerate((BuildResources(), BuildResources(1, 8192))):
                tools = replace(original, build_resources=config)
                project = root / str(index)
                (project / "src").mkdir(parents=True)
                (project / "antt/src").mkdir(parents=True)
                (project / "src/main.rt").write_text("fn main() {}\n")
                (project / "antt/antt-project.json").write_text("{}\n")
                (project / "BUILD.bazel").write_text(rattle_build_file(tools.backend))
                (project / "MODULE.bazel").write_text(rattle_module_file(tools.rattle_root))
                result = tools.check(project)
                command = result["checks"]["ir_to_rattle_mir"]["command"]
                argv = json.loads((project / "rattle.log").read_text())
                self.assertEqual(argv, command[1:])
                self.assertEqual(argv[-3:], ["--jobs=" + str(config.jobs),
                                            "--local_resources=memory=" + str(config.memory_mb), "//:checked"])
                self.assertEqual(argv[4:7], ["--repo_contents_cache=", "--define=checked=off", "--jobs=" + str(config.jobs)])
                self.assertEqual(result["outcome"], "unproved")
                self.assertEqual(result["checks"]["ir_to_rattle_mir"]["exit_code"], 1)
                if config == BuildResources():
                    self.assertNotIn("build_resources", result)
                else:
                    self.assertEqual(result["build_resources"], {"jobs": 1, "memory_mb": 8192})

    @unittest.skipUnless(Path("/opt/rattle/rattle").is_dir(), "requires pinned proof repository")
    def test_actual_pinned_tool_identity_preserves_default_and_binds_override(self):
        root = Path(__file__).resolve().parents[1]
        lock = json.loads((root / "environment/toolchain.lock.json").read_text())
        tools = ProofTools(Path("/opt/rattle/rattle"), Path(os.environ["ANTT"]),
                           Path(os.environ["ANTT_CORE"]), Path(os.environ["BAZEL"]))
        default = tools.identity(lock)
        self.assertNotIn("build_resources", default)
        self.assertEqual(default, replace(tools, build_resources=BuildResources()).identity(lock))
        changed = replace(tools, build_resources=BuildResources(jobs=1)).identity(lock)
        self.assertEqual(changed.pop("build_resources"), {"jobs": 1, "memory_mb": 12000})
        self.assertEqual(changed, default)


if __name__ == "__main__":
    unittest.main()
