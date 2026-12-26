"""Shared coverage repository and reviewed binding updates for source-policy tests."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.contracts.sidecars import binding
from cpp_contracts.coverage import bootstrap
from cpp_contracts.inventory import inventory


ENVIRONMENT = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))


class CoverageFixture(unittest.TestCase):
    """Bootstrap once per class and restore a clean Git checkout for each test."""

    commit_baseline = False

    @classmethod
    def prepare_sources(cls):
        shutil.copytree(Path(__file__).parent / "fixtures/coverage", cls.root)

    @classmethod
    def git(cls, *args):
        return subprocess.check_output(["git", "-c", "commit.gpgsign=false", "-c", "user.name=Fixture",
                                        "-c", "user.email=fixture@example.invalid", "-C", str(cls.root), *args],
                                       text=True, stderr=subprocess.STDOUT, timeout=30)

    @classmethod
    def inventory(cls, *, selected_profiles=("c++23-dev",), **options):
        return inventory(cls.root, cls.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json",
                         selected_profiles=list(selected_profiles), **options)

    @classmethod
    def setUpClass(cls):
        directory = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        cls.workspace = directory / "work"
        cls.root = cls.workspace / "repo"
        cls.prepare_sources()
        cls.git("init", "-q")
        cls.git("add", ".")
        cls.git("commit", "-qm", "Initial library source")
        revision = cls.git("rev-parse", "HEAD").strip()
        cls.database = cls.root / "compile_commands.json"
        cls.database.write_text(json.dumps([{"directory": str(cls.root), "file": "api.cc",
                                             "arguments": ["clang++", "-I.", "-c", "api.cc"]}]))
        synchronization = {"baseline": {"repository": "fixture/library", "sha": revision},
                           "upstream": {"sha": revision}, "synchronization": {"method": "fast-forward"}}
        report = cls.inventory()
        baseline, _ = bootstrap(report, synchronization)
        if cls.commit_baseline:
            cls.baseline_path = cls.root / "annotations.json"
            cls.baseline_path.write_text(json.dumps(baseline))
            cls.git("add", ".")
            cls.git("commit", "-qm", "Retain reviewed initial annotation backlog")
            cls.base = cls.git("rev-parse", "HEAD").strip()

        # The inventory and compile commands bind absolute paths. Move the
        # pristine checkout aside and always restore it at the original path.
        cls._initial = json.dumps((report, baseline, synchronization))
        cls._template = cls.workspace.rename(directory / "template")

    def setUp(self):
        self.workspace.mkdir()
        self.addCleanup(shutil.rmtree, self.workspace)
        shutil.copytree(self._template, self.workspace, dirs_exist_ok=True)
        self.report, self.baseline, self.synchronization = json.loads(self._initial)


def refresh_bindings(root, report, *, ready=False):
    # Preserve annotations and the historical baseline. Only the current
    # fixture bindings receive the explicit simulated review update.
    grouped = {}
    for profile in report["profiles"]:
        for entry in profile["functions"]:
            item = grouped.setdefault(entry["id"], (entry, {}))
            item[1][profile["id"]] = {**{key: entry[key] for key in ("source_fingerprint", "dependency_fingerprint")},
                                       "input_fingerprint": profile["input_fingerprint"]}
    for path in root.glob("*.contracts.hpp"):
        lines = path.read_text().splitlines()
        for index, line in enumerate(lines):
            if line.startswith("//@ bind "):
                payload = json.loads(line.removeprefix("//@ bind "))
                entry, profiles = grouped[payload["id"]]
                lines[index] = "//@ bind " + json.dumps({**binding(entry), "profiles": profiles,
                                                        "toolchain": report["toolchain"]["lock_fingerprint"]}, sort_keys=True)
        text = "\n".join(lines) + "\n"
        if ready:
            text = text.replace("//@ status pending", "//@ status ready\n//@ requires true\n//@ ensures true\n//@ throws false\n//@ modifies nothing")
        path.write_text(text)
