"""Small raw-store and mocked dispatch checks; no database/native/proof execution."""

import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch, MagicMock

from cpp_contracts import durable_runs
from cpp_contracts.cli import main
from cpp_contracts.reports import summarize
from cpp_contracts.runs import Run, RunError, fingerprint, load_run


def store(directory, source, *, selected="c++23-dev"):
    """An archival byte-validation fixture, deliberately not an actual SQLite inventory."""
    directory.mkdir()
    for name, data in {"records.sqlite": b"raw database fixture", "inventory.json.gz": b"raw archive fixture",
                       "incomplete.json": b"{}"}.items():
        (directory / name).write_bytes(data)
    report = {"schema_version": 1, "kind": "source-inventory", "source_root": str(source),
              "source_revision": "a" * 40, "source_dirty": False, "scope": {"whole_library_status": "scoped"},
              "profile_definitions": {"dialects": ["c++23", "c++26"]},
              "toolchain": {"lock_fingerprint": "b" * 64}, "profiles": []}
    for name in ("c++23-dev", "c++23-debug", "c++23-release", "c++26-dev", "c++26-debug", "c++26-release"):
        report["profiles"].append({"id": name, "status": "inventoried" if name == selected else "unexamined",
                                   "reason": None if name == selected else "not selected",
                                   "functions": None if name == selected else []})
    manifest = {"schema_version": 1, "kind": "durable-source-inventory", "implementation": {"python": "historical"},
                "inputs": {}, "input_files": {}, "report": report, "collections": {selected + ":functions": 9011},
                "logical_report_sha256": "c" * 64,
                "files": {name: hashlib.sha256((directory / name).read_bytes()).hexdigest()
                          for name in durable_runs.FILES - {"manifest.json"}}}
    seal(directory, manifest)
    return manifest


def seal(directory, manifest):
    manifest["fingerprint"] = fingerprint({k: v for k, v in manifest.items() if k != "fingerprint"})
    (directory / "manifest.json").write_text(json.dumps(manifest))


class DurableRunTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.run = Run(self.root / "build/run", self.root, "inventory")
        self.directory = self.run.directory / "inventory"
        self.manifest = store(self.directory, self.root)

    def reference(self):
        return durable_runs.retain_inventory(self.run, self.directory, owned=True)

    def test_owned_reference_preserves_full_count_and_unexamined_profiles(self):
        reference = self.reference()
        self.run.finish(0)
        with patch("cpp_contracts.inventory.durable.open_inventory", side_effect=AssertionError("historical read must not replay")):
            report = summarize(self.run.directory)
        stage = report["stages"][0]
        self.assertEqual(stage["kind"], "durable-inventory-reference")
        self.assertEqual(stage["profiles"][0]["function_count"], 9011)
        self.assertEqual(sum(p["status"] == "unexamined" for p in stage["profiles"]), 5)
        self.assertEqual(report["current_proof_status"], "unproved")
        self.assertEqual(report["evidence_state"], "recorded-not-revalidated")
        self.assertEqual(reference["location"], {"kind": "owned", "path": "inventory"})
        self.assertEqual(set(reference["files"]), durable_runs.FILES)

    def test_external_reference_is_explicit_not_copied_and_missing_store_refuses(self):
        external = self.root / "external"
        self.directory.rename(external)
        reference = durable_runs.retain_inventory(self.run, external, owned=False)
        self.assertEqual(reference["location"], {"kind": "external", "path": str(external)})
        self.assertFalse(self.directory.exists())
        self.run.finish(0)
        self.assertEqual(load_run(self.run.directory)[0]["exit_code"], 0)
        external.rename(self.root / "gone")
        with self.assertRaises(RunError):
            load_run(self.run.directory)

    def test_corrupt_missing_extra_symlink_and_hardlink_store_files_refuse(self):
        for mutation in ("corrupt", "missing", "extra", "symlink", "hardlink"):
            with self.subTest(mutation=mutation):
                directory = self.root / mutation
                store(directory, self.root)
                if mutation == "corrupt":
                    (directory / "records.sqlite").write_bytes(b"changed")
                elif mutation == "missing":
                    (directory / "incomplete.json").unlink()
                elif mutation == "extra":
                    (directory / "journal").write_text("partial")
                else:
                    target = directory / "records.sqlite"
                    saved = self.root / (mutation + "-database")
                    target.rename(saved)
                    if mutation == "symlink":
                        target.symlink_to(saved)
                    else:
                        os.link(saved, target)
                with self.assertRaises(RunError):
                    durable_runs.retain_inventory(self.run, directory, owned=False)

    def test_symlink_directory_components_and_traversal_refuse(self):
        alias = self.root / "alias"
        alias.symlink_to(self.run.directory, target_is_directory=True)
        for directory in (alias / "inventory", self.run.directory / ".." / "run/inventory"):
            with self.subTest(directory=directory), self.assertRaises(RunError):
                durable_runs.inventory_metadata(directory)

    def test_exact_reference_fields_types_and_locations_refuse(self):
        original = self.reference()
        mutations = [lambda r: r.update(extra=1), lambda r: r.update(schema_version=True),
                     lambda r: r["files"]["records.sqlite"].update(size_bytes=True),
                     lambda r: r["files"]["records.sqlite"].update(size_bytes=-1),
                     lambda r: r["files"]["records.sqlite"].update(extra=1),
                     lambda r: r["files"]["records.sqlite"].update(sha256="G" * 64),
                     lambda r: r["summary"].update(extra=1),
                     lambda r: r["summary"]["profiles"][0].update(function_count=True),
                     lambda r: r["summary"].update(source_dirty=0),
                     lambda r: r["location"].update(path="../inventory"),
                     lambda r: r["location"].update(path=str(self.directory)),
                     lambda r: r.update(location={"kind": "external", "path": "relative/inventory"}),
                     lambda r: r.update(location={"kind": "external", "path": str(self.directory) + "/../inventory"})]
        for mutate in mutations:
            reference = copy.deepcopy(original)
            mutate(reference)
            with self.subTest(mutation=mutate), self.assertRaises(RunError):
                durable_runs.validate_reference(reference, self.run.directory)

    def test_streaming_never_reads_archive_database_as_json_or_whole_bytes(self):
        (self.directory / "records.sqlite").write_bytes(b"x" * (2 * 1024 * 1024 + 3))
        self.manifest["files"]["records.sqlite"] = hashlib.sha256((self.directory / "records.sqlite").read_bytes()).hexdigest()
        seal(self.directory, self.manifest)
        original_read = os.read
        sizes = []
        def read(descriptor, size):
            sizes.append(size)
            return original_read(descriptor, size)
        original_bytes = Path.read_bytes
        def read_bytes(path):
            self.assertNotIn(path.name, durable_runs.FILES)
            return original_bytes(path)
        with patch("cpp_contracts.durable_runs.os.read", side_effect=read), patch.object(Path, "read_bytes", read_bytes):
            reference = self.reference()
            durable_runs.validate_reference(reference, self.run.directory)
        self.assertTrue(sizes)
        self.assertEqual(set(sizes), {1024 * 1024})

    def test_late_file_mutation_and_parent_path_replacement_refuse(self):
        original = durable_runs._file
        def mutate(fd, name, **options):
            result = original(fd, name, **options)
            if name == "records.sqlite":
                (self.directory / "incomplete.json").write_bytes(b"!!")
            return result
        with patch("cpp_contracts.durable_runs._file", side_effect=mutate), self.assertRaises(RunError):
            self.reference()
        (self.directory / "incomplete.json").write_bytes(b"{}")
        def replace(fd, name, **options):
            result = original(fd, name, **options)
            if name == "records.sqlite":
                old = self.root / "old-run"
                self.run.directory.rename(old)
                shutil.copytree(old, self.run.directory)
            return result
        with patch("cpp_contracts.durable_runs._file", side_effect=replace), self.assertRaises(RunError):
            self.reference()

    def test_incomplete_run_and_missing_manifest_never_supply_success(self):
        self.reference()
        self.run.fail("interrupted", interrupted=True)
        report = summarize(self.run.directory)
        self.assertEqual(report["run"]["exit_code"], 130)
        self.assertEqual(report["evidence_state"], "incomplete-run")
        (self.directory / "manifest.json").unlink()
        with self.assertRaises(RunError):
            durable_runs.inventory_metadata(self.directory)

    def test_multi_profile_owned_references_validate_and_reject_tampering(self):
        multi_run = Run(self.root / "build/multi-run", self.root, "inventory")
        dir0 = multi_run.directory / "inventory-profile-0"
        dir1 = multi_run.directory / "inventory-profile-1"
        store(dir0, self.root, selected="c++23-debug")
        store(dir1, self.root, selected="c++23-dev")
        durable_runs.retain_inventory(multi_run, dir0, owned=True, artifact_name="durable-inventory-profile-0.json")
        durable_runs.retain_inventory(multi_run, dir1, owned=True, artifact_name="durable-inventory-profile-1.json")
        multi_run.finish(0)
        report = summarize(multi_run.directory)
        self.assertEqual(report["provenance"]["examined_profiles"], ["c++23-debug", "c++23-dev"])
        self.assertEqual(report["provenance"]["unexamined_profiles"],
                         ["c++23-release", "c++26-dev", "c++26-debug", "c++26-release"])
        self.assertEqual(report["current_proof_status"], "unproved")
        (dir1 / "records.sqlite").write_bytes(b"tampered")
        with self.assertRaises(RunError):
            load_run(multi_run.directory)


class DurableCliTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.output = self.root / "build/cli"

    def arguments(self, command):
        return [command, "--source-root", str(self.root), "--compilation-database", "commands.json",
                "--profiles", "profiles.json", "--toolchain-lock", "lock.json", "--profile", "c++23-dev",
                "--output-directory", str(self.output)]

    def invoke(self, arguments):
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return main(arguments)

    def extract(self, directory, *_arguments, **_options):
        store(directory, self.root)
        return directory / "manifest.json"

    def reader(self, report=None):
        result = MagicMock()
        result.__enter__.return_value.report = report if report is not None else {
            "profiles": [{"id": "c++23-dev", "status": "inventoried"}]}
        return result

    def test_explicit_inventory_dispatches_complete_store_and_records_reference(self):
        with patch("cpp_contracts.inventory.durable.inventory_durable", side_effect=self.extract) as extract, \
                patch("cpp_contracts.inventory.durable.open_inventory", return_value=self.reader()) as opened, \
                patch("cpp_contracts.inventory.inventory", side_effect=AssertionError("not JSON mode")):
            self.assertEqual(self.invoke(self.arguments("inventory") + ["--durable"]), 0)
        self.assertEqual(extract.call_args.kwargs["selected_profiles"], ["c++23-dev"])
        opened.assert_called_once_with(self.output / "inventory")
        _, artifacts = load_run(self.output)
        self.assertEqual(artifacts["durable-inventory.json"]["summary"]["profiles"][0]["function_count"], 9011)

    def test_check_uses_trusted_base_and_installed_policy_once_without_separate_lint(self):
        covered = {"schema_version": 1, "kind": "annotation-coverage", "status": "failed",
                   "diagnostics": [{"code": "completion-required"}], "proof_status": "unproved"}
        baseline = {"immutable": "fixture"}
        reader = self.reader()
        with patch("cpp_contracts.inventory.durable.inventory_durable", side_effect=self.extract), \
                patch("cpp_contracts.inventory.durable.open_inventory", return_value=reader), \
                patch("cpp_contracts.cli.trusted_baseline", return_value=(baseline, {"kind": "ci-baseline"})) as trusted, \
                patch("cpp_contracts.coverage.check", return_value=covered) as checked, \
                patch("cpp_contracts.contracts.lint", side_effect=AssertionError("duplicate recovery")):
            code = self.invoke(self.arguments("check") + ["--durable", "--base-revision", "a" * 40,
                                                        "--baseline-path", "initial-backlog.json"])
        self.assertEqual(code, 1)
        dispatch = reader.__enter__.return_value._dispatch_report
        dispatch.assert_called_once_with()
        checked.assert_called_once_with(dispatch.return_value.__enter__.return_value, baseline, library=None)
        trusted.assert_called_once_with(self.root, "a" * 40, "initial-backlog.json")
        self.assertEqual(load_run(self.output)[1]["coverage.json"], covered)

    def test_scaffold_and_lint_use_the_open_reader_projection(self):
        for command, outcome in (("scaffold", ["created.contracts.hpp"]),
                                 ("lint", {"schema_version": 1, "kind": "contract-lint", "status": "passed", "diagnostics": []})):
            with self.subTest(command=command):
                directory = self.root / command
                store(directory, self.root)
                self.output = self.root / "build" / command
                reader = self.reader()
                target = "cpp_contracts.contracts." + command
                with patch(target, return_value=outcome) as consumer, \
                        patch("cpp_contracts.inventory.durable.open_inventory", return_value=reader):
                    self.assertEqual(self.invoke([command, "--inventory-directory", str(directory),
                                                  "--output-directory", str(self.output)]), 0)
                dispatch = reader.__enter__.return_value._dispatch_report
                dispatch.assert_called_once_with()
                consumer.assert_called_once_with(dispatch.return_value.__enter__.return_value, library=None)
                self.assertFalse((self.output / "inventory").exists())
                self.assertEqual(load_run(self.output)[1]["durable-inventory.json"]["location"]["kind"], "external")

    def test_unsupported_profiles_and_tool_errors_preserve_exit_meanings(self):
        for state, code in (("unsupported", 1), ("tool-error", 2)):
            directory = self.root / state
            manifest = store(directory, self.root)
            manifest["report"]["profiles"][0]["status"] = state
            seal(directory, manifest)
            self.output = self.root / "build" / state
            with patch("cpp_contracts.inventory.durable.open_inventory", return_value=self.reader(manifest["report"])), \
                    patch("cpp_contracts.contracts.lint", side_effect=AssertionError("rejected profile")):
                self.assertEqual(self.invoke(["lint", "--inventory-directory", str(directory),
                                              "--output-directory", str(self.output)]), code)

    def test_source_rejection_or_final_reader_failure_never_finishes_successfully(self):
        for failure in ("source", "final-seal"):
            with self.subTest(failure=failure):
                directory = self.root / failure
                store(directory, self.root)
                self.output = self.root / "build" / failure
                reader = self.reader()
                if failure == "final-seal":
                    reader.__exit__.side_effect = RunError("store changed after consumer")
                with patch("cpp_contracts.inventory.durable.open_inventory", return_value=reader), \
                        patch("cpp_contracts.contracts.lint",
                              side_effect=ValueError("original source changed") if failure == "source" else None,
                              return_value={"status": "passed", "diagnostics": []}):
                    self.assertEqual(self.invoke(["lint", "--inventory-directory", str(directory),
                                                  "--output-directory", str(self.output)]), 2)
                manifest, artifacts = load_run(self.output)
                self.assertEqual(manifest["state"], "tool-error")
                self.assertEqual(manifest["exit_code"], 2)
                self.assertEqual(manifest["durable_inventory_request"]["path"], str(directory))
                self.assertIn("durable-inventory.json", artifacts)

    def test_json_default_stays_ordinary(self):
        report = {"schema_version": 1, "kind": "source-inventory", "source_root": str(self.root),
                  "profiles": [{"id": "c++23-dev", "status": "inventoried", "functions": []}]}
        with patch("cpp_contracts.inventory.inventory", return_value=report) as ordinary, \
                patch("cpp_contracts.inventory.durable.inventory_durable", side_effect=AssertionError("default changed")):
            self.assertEqual(self.invoke(self.arguments("inventory")), 0)
        ordinary.assert_called_once()
        self.assertEqual(load_run(self.output)[1]["inventory.json"], report)

    def test_durable_multi_configuration_inventory_and_check_dispatch_and_retain(self):
        def extract_profile(directory, *_args, **options):
            selected = options["selected_profiles"][0]
            store(directory, self.root, selected=selected)
            return directory / "manifest.json"

        combined_report = {"profiles": [
            {"id": "c++23-dev", "status": "inventoried"},
            {"id": "c++23-debug", "status": "inventoried"},
            {"id": "c++23-release", "status": "unexamined"},
        ]}
        reader = self.reader(combined_report)
        args = ["inventory", "--source-root", str(self.root),
                "--configuration", "c++23-dev=dev.json",
                "--configuration", "c++23-debug=debug.json",
                "--profiles", "profiles.json", "--toolchain-lock", "lock.json",
                "--profile", "c++23-dev", "--profile", "c++23-debug",
                "--durable", "--output-directory", str(self.output)]
        with patch("cpp_contracts.inventory.durable.inventory_durable", side_effect=extract_profile) as extract, \
                patch("cpp_contracts.inventory.durable.open_inventories", return_value=reader) as opened, \
                patch("cpp_contracts.inventory.inventory", side_effect=AssertionError("not JSON mode")):
            self.assertEqual(self.invoke(args), 0)
        self.assertEqual(extract.call_count, 2)
        opened.assert_called_once_with({
            "c++23-debug": self.output / "inventory-profile-0",
            "c++23-dev": self.output / "inventory-profile-1",
        })
        manifest, artifacts = load_run(self.output)
        self.assertEqual(manifest["durable_inventory_request"]["kind"], "owned-multi")
        self.assertIn("durable-inventory-profile-0.json", artifacts)
        self.assertIn("durable-inventory-profile-1.json", artifacts)

        # Multi-configuration check --durable dispatches combined reader to coverage.check once.
        self.output = self.root / "build/cli-check-multi"
        covered = {"schema_version": 1, "kind": "annotation-coverage", "status": "passed",
                   "diagnostics": [], "proof_status": "unproved"}
        baseline = {"immutable": "multi-fixture"}
        check_reader = self.reader(combined_report)
        check_args = ["check", "--source-root", str(self.root),
                      "--configuration", "c++23-dev=dev.json",
                      "--configuration", "c++23-debug=debug.json",
                      "--profiles", "profiles.json", "--toolchain-lock", "lock.json",
                      "--profile", "c++23-dev", "--profile", "c++23-debug",
                      "--durable", "--base-revision", "a" * 40,
                      "--baseline-path", "initial-backlog.json",
                      "--output-directory", str(self.output)]
        with patch("cpp_contracts.inventory.durable.inventory_durable", side_effect=extract_profile), \
                patch("cpp_contracts.inventory.durable.open_inventories", return_value=check_reader), \
                patch("cpp_contracts.cli.trusted_baseline", return_value=(baseline, {"kind": "ci-baseline"})), \
                patch("cpp_contracts.coverage.check", return_value=covered) as checked, \
                patch("cpp_contracts.contracts.lint", side_effect=AssertionError("duplicate recovery")):
            self.assertEqual(self.invoke(check_args), 0)
        dispatch = check_reader.__enter__.return_value._dispatch_report
        dispatch.assert_called_once_with()
        checked.assert_called_once_with(dispatch.return_value.__enter__.return_value, baseline, library=None)
        self.assertEqual(load_run(self.output)[1]["coverage.json"], covered)

    def test_durable_multi_configuration_mismatched_profiles_refuses(self):
        args = ["inventory", "--source-root", str(self.root),
                "--configuration", "c++23-dev=dev.json",
                "--profiles", "profiles.json", "--toolchain-lock", "lock.json",
                "--profile", "c++23-dev", "--profile", "c++23-debug",
                "--durable", "--output-directory", str(self.output)]
        with patch("cpp_contracts.inventory.durable.inventory_durable", side_effect=AssertionError("must fail before extract")):
            self.assertEqual(self.invoke(args), 2)
        manifest, _ = load_run(self.output)
        self.assertEqual(manifest["state"], "tool-error")

    def test_scaffold_and_lint_with_configuration_directories(self):
        dev_dir = self.root / "store-dev"
        debug_dir = self.root / "store-debug"
        store(dev_dir, self.root, selected="c++23-dev")
        store(debug_dir, self.root, selected="c++23-debug")
        combined_report = {"profiles": [
            {"id": "c++23-dev", "status": "inventoried"},
            {"id": "c++23-debug", "status": "inventoried"},
        ]}
        for command, outcome in (("scaffold", ["created.contracts.hpp"]),
                                 ("lint", {"schema_version": 1, "kind": "contract-lint", "status": "passed", "diagnostics": []})):
            with self.subTest(command=command):
                self.output = self.root / "build" / ("multi-" + command)
                reader = self.reader(combined_report)
                with patch("cpp_contracts.contracts." + command, return_value=outcome) as consumer, \
                        patch("cpp_contracts.inventory.durable.open_inventories", return_value=reader) as opened:
                    self.assertEqual(self.invoke([
                        command,
                        "--configuration-directory", f"c++23-dev={dev_dir}",
                        "--configuration-directory", f"c++23-debug={debug_dir}",
                        "--output-directory", str(self.output),
                    ]), 0)
                opened.assert_called_once_with({"c++23-debug": debug_dir, "c++23-dev": dev_dir})
                dispatch = reader.__enter__.return_value._dispatch_report
                dispatch.assert_called_once_with()
                consumer.assert_called_once_with(dispatch.return_value.__enter__.return_value, library=None)
                manifest, artifacts = load_run(self.output)
                self.assertEqual(manifest["durable_inventory_request"]["kind"], "external-multi")
                self.assertEqual(artifacts["durable-inventory-profile-0.json"]["location"]["kind"], "external")
                self.assertEqual(artifacts["durable-inventory-profile-1.json"]["location"]["kind"], "external")

        # Mismatched source_root across configuration directories refuses before creating run.
        other_root = self.root / "other-source"
        other_root.mkdir()
        other_dir = self.root / "store-other"
        store(other_dir, other_root, selected="c++23-release")
        rejected_out = self.root / "build/multi-mismatch"
        self.assertEqual(self.invoke([
            "lint",
            "--configuration-directory", f"c++23-dev={dev_dir}",
            "--configuration-directory", f"c++23-release={other_dir}",
            "--output-directory", str(rejected_out),
        ]), 2)
        self.assertFalse(rejected_out.exists())

    def test_interrupted_durable_extraction_retains_incomplete_state(self):
        def interrupted(directory, *_arguments, **_options):
            directory.mkdir()
            (directory / "incomplete.json").write_text("{}")
            raise KeyboardInterrupt
        with patch("cpp_contracts.inventory.durable.inventory_durable", side_effect=interrupted):
            self.assertEqual(self.invoke(self.arguments("inventory") + ["--durable"]), 130)
        manifest, artifacts = load_run(self.output)
        self.assertEqual(manifest["state"], "interrupted")
        self.assertEqual(artifacts, {})
