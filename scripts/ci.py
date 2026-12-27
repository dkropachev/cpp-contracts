#!/usr/bin/env python3
"""Run bounded regression suites; skipped required tests make the run fail."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import io
import multiprocessing
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cpp_contracts.runs import Run
from proof_resources import inspect_resources


SOURCE_FILES = ("test_inventory_instantiated.py", "test_inventory.py", "test_contracts.py", "test_coverage.py", "test_ir.py",
    "test_codegen.py", "test_codegen_envelope.py", "test_codegen_declarations.py",
    "test_constructive_logic.py",
    "test_runtime_exports.py", "test_codegen_transcript.py", "test_codegen_theorem.py",
    "test_durable_inventory.py", "test_native_macro_owners.py", "test_native_query_session.py",
    "test_composition.py", "test_composition_evidence.py", "test_composition_interfaces.py",
    "test_composition_literal.py", "test_composition_selected.py", "test_checked_interfaces.py",
    "test_provider_evidence.py", "test_application_inputs.py",
    "test_annotation_encoding.py", "test_annotation_session.py", "test_annotation_session_safety.py",
    "test_pilot_scope.py", "test_pilot_definition_map.py", "test_getter_mir.py", "test_inline_getter.py", "test_projected_getter.py", "test_conversion_path.py",
    "test_cli.py", "test_cli_options.py", "test_cli_suites.py", "test_cli_durable.py", "test_suites.py",
    "test_borrowed_paths.py", "test_borrowed_updates.py", "test_member.py", "test_automatic.py", "test_local_memory.py", "test_base_order.py", "test_lifetime_entry.py", "test_lifetime_admissibility.py",
    "test_lifetime_extensions.py", "test_lifetime_cpp191_clang.py",
    "test_shared_interface.py", "test_shared_cpp_adapter.py", "test_incremental_verification.py",
    "test_complete_coverage_gate.py",
    "test_coverage_policy_complete.py", "test_async_end_to_end.py", "test_preservation_complete.py",
    "test_codegen_complete.py", "test_composition_complete.py", "test_cli_reports_ci_complete.py",
    "test_core_suite_complete.py", "test_pilot_complete.py",
    "test_preservation_guards.py", "test_codegen_guards.py", "test_composition_guards.py", "test_pilot_guards.py",
    "test_async_progress.py", "test_async_shards.py", "test_async_dependencies.py", "test_async_traces.py",
    "test_reports.py", "test_proof_resources.py", "test_cli_process.py", "test_ci_runner.py", "test_cli_proof_auxiliary.py")
FULL_PROOF_FILES = ("test_getter_proof.py", "test_composition_native.py", "test_constructive_logic_native.py", "test_pilot.py", "test_verification.py", "test_verification_resources.py", "test_verification_selection.py",
    "test_verification_evidence.py", "test_cli_proof.py", "test_native_capture.py", "test_native_query.py",
    "test_native_roles.py", "test_selected_definitions.py", "test_lifetime.py", "test_lifetime_adapters.py",
    "test_lifetime_components.py", "test_lifetime_loops.py", "test_asynchronous.py", "test_async_components.py",
    "test_async_factoring.py", "test_preservation.py", "test_preservation_state.py", "test_preservation_calls.py",
    "test_preservation_records.py", "test_preservation_loops.py", "test_preservation_capture.py",
    "test_verification_checked_targets.py", "test_native_builtins.py", "test_native_lifecycle.py",
    "test_lifetime_builtin.py", "test_lifetime_correspondence.py", "test_lifetime_discard.py",
    "test_lifetime_evidence.py", "test_lifetime_mask_bridge.py", "test_lifetime_native.py",
    "test_lifetime_receiver.py", "test_lifetime_reference.py", "test_lifetime_results.py",
    "test_lifetime_static.py", "test_lifetime_traits.py", "test_suites.py",
    "test_shared_cpp_adapter_proof.py")
# Six actual fresh MIR traversals including closed calls and observable dev and O3,
# CLI positive, checked wrong contract and
# source mutation while the exact owned Bazel build is held. This does not
# attest to Rattle/kernel child liveness. The full matrix remains manual.
PROOF_SHARDS = {
    "cli-positive": (
        "test_cli_proof.CliProofTests.test_real_cli_positive_and_freshness",
        "test_lifetime_native.NativeLifetimeTests.test_caller_owned_unsigned_update_and_cleanup",
        "test_lifetime_native.NativeLifetimeTests.test_actual_body_closure_cleanup_and_independent_emitter",
        "test_lifetime_native.NativeLifetimeTests.test_four_source_cleanup_paths_have_checked_nonvacuous_outcomes",
        "test_lifetime_native.NativeLifetimeTests.test_native_double_cleanup_has_checked_model_witness_and_wrong_outcome_rejects",
        "test_getter_proof.GetterProofTests.test_getter_and_wrong_field",
    ),
    "closed-calls": (
        "test_composition_native.ClosedCallTests.test_selected_call_verdict_and_baseline_objects",
    ),
    "cli-violation": (
        "test_cli_proof.CliProofTests.test_real_cli_checked_violation",
        "test_pilot.PilotTests.test_real_component_proofs_preserve_unproved_executable_scope",
        "test_pilot.PilotTests.test_relabelled_or_rehashed_component_join_cannot_replace_selected_evidence",
        "test_pilot.PilotTests.test_wrong_source_contract_is_checked_refusal_not_executable_violation",
        "test_pilot.PilotTests.test_changed_source_contract_context_and_retained_theorem_invalidate",
        "test_pilot.PilotTests.test_existing_outputs_and_unexamined_targets_do_not_reuse_success",
    ),
    "source-freshness": (
        "test_verification.VerificationTests.test_actual_during_bazel_build_source_change_invalidates_fresh_report",
        "test_verification.VerificationTests.test_missing_checker_reports_tool_error_without_proof",
        "test_cpp_replay.HeaderReplay.test_single_header_edit_invalidates_checked_result",
    ),
    "codegen": (
        "test_codegen_native.ObservableEntryProofTests.test_observable_entry_both_presets",
    ),
}
BOUNDED_PROOF_TESTS = tuple(test for shard in PROOF_SHARDS.values() for test in shard)
PROOF_SELECTIONS = {"bounded": BOUNDED_PROOF_TESTS, **PROOF_SHARDS,
    "tool-freshness": ("test_verification.VerificationTests.test_actual_during_bazel_build_tool_change_invalidates_fresh_report",),
    "preservation-exceptional": ("test_preservation_full_mir.PreservationFullMirTests.test_original_exceptional_complete_state_to_actual_mir",)}
SUITES = {"source": SOURCE_FILES, "proof": ("test_cli_proof.py", "test_verification.py", "test_pilot.py"), "full": FULL_PROOF_FILES}
SUPPORT = {"source": ("contract_fixture.py", "cli_process.py", "isolated_case.py", "test_cli_proof.py",
               "fixtures/coverage/api.cc", "fixtures/coverage/api.hh", "fixtures/contracts/api.cc", "fixtures/contracts/api.hh",
               "fixtures/verification/driver.cc", "fixtures/verification/src/cases.cc",
               "fixtures/lifetime-borrowed/src/cases.cc", "fixtures/reports/lifetime-v4.json.gz",
               "fixtures/lifetime-cpp191/include/seastar_like.hh", "fixtures/lifetime-cpp191/src/cases.cc",
               "fixtures/asynchronous/e2e/async_scenarios.cc", "fixtures/asynchronous/e2e/async_scenarios.cc.contracts.hpp",
               "fixtures/asynchronous/e2e/async_scenarios.hh", "fixtures/asynchronous/e2e/trace_driver.cc",
               "fixtures/asynchronous/e2e/unsupported_scheduling.cc", "fixtures/asynchronous/e2e/unsupported_scheduling.cc.contracts.hpp",
               "fixtures/core_suite/core_suite_common.hh",
               "fixtures/core_suite/gate.hh", "fixtures/core_suite/gate.cc", "fixtures/core_suite/gate.cc.contracts.hpp",
               "fixtures/core_suite/semaphore.hh", "fixtures/core_suite/semaphore.cc", "fixtures/core_suite/semaphore.cc.contracts.hpp",
               "fixtures/core_suite/cancellation.hh", "fixtures/core_suite/cancellation.cc", "fixtures/core_suite/cancellation.cc.contracts.hpp",
               "fixtures/core_suite/future_completion.hh", "fixtures/core_suite/future_completion.cc", "fixtures/core_suite/future_completion.cc.contracts.hpp",
               "fixtures/core_suite/cleanup.hh", "fixtures/core_suite/cleanup.cc", "fixtures/core_suite/cleanup.cc.contracts.hpp",
               "fixtures/core_suite/coroutine_lifetimes.hh", "fixtures/core_suite/coroutine_lifetimes.cc", "fixtures/core_suite/coroutine_lifetimes.cc.contracts.hpp",
               "fixtures/core_suite/shard_ownership.hh", "fixtures/core_suite/shard_ownership.cc", "fixtures/core_suite/shard_ownership.cc.contracts.hpp",
               "fixtures/core_suite/incomplete_dependency.cc", "fixtures/core_suite/incomplete_dependency.cc.contracts.hpp",
               "fixtures/core_suite/trace_driver.cc"),
           "proof": ("cli_process.py", "test_composition_native.py", "test_codegen_native.py", "fixtures/codegen/observable.cc"), "full": ("cli_process.py", "test_getter_mir.py")}


CLEANUP_INPUTS = ("test_getter_mir.py", "test_getter_proof.py",
                  "test_lifetime_native.py", "test_lifetime_components.py",
                  "fixtures/lifetime-borrowed/src/cases.cc",
                  "fixtures/lifetime-native/src/cases.cc", "fixtures/lifetime-native/support.hh")
PROOF_SELECTION_INPUTS = {
    "bounded": (*CLEANUP_INPUTS, "test_cpp_replay.py"),
    "source-freshness": ("test_cpp_replay.py",),
    "cli-positive": CLEANUP_INPUTS,
    "preservation-exceptional": ("test_preservation_full_mir.py", "test_lifetime_components.py",
        "fixtures/lifetime/driver.cc", "fixtures/lifetime/src/cases.cc",
        "fixtures/preservation/exceptional-scope.json", "fixtures/preservation/exceptional-contracts.nonbinding.hpp"),
}


def registered_inputs(suite, *, proof_selection="bounded"):
    """Fail before test dispatch if any required feature/helper input is absent."""
    files = {}
    for name in (*SUITES[suite], *SUPPORT[suite],
                 *(PROOF_SELECTION_INPUTS.get(proof_selection, ()) if suite == "proof" else ())):
        path = ROOT / "tests" / name
        if not path.is_file() or path.is_symlink():
            raise ValueError("required regression input is absent or not a regular file: " + name)
        files[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return files


def test_cases(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from test_cases(item)
        else:
            yield item


def test_result(suite, stream=None):
    count = suite.countTestCases()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    passed = result.wasSuccessful() and result.testsRun == count and not result.skipped and not result.expectedFailures
    return {
        "status": "passed" if passed else "failed",
        "tests_run": result.testsRun,
        "skipped": [{"test": str(test), "reason": reason} for test, reason in result.skipped],
        "expected_failures": [{"test": str(test), "traceback": trace} for test, trace in result.expectedFailures],
        "failures": [{"test": str(test), "traceback": trace} for test, trace in result.failures],
        "errors": [{"test": str(test), "traceback": trace} for test, trace in result.errors],
        "unexpected_successes": [str(test) for test in result.unexpectedSuccesses],
    }


def source_module_result(suite):
    log = io.StringIO()
    result = test_result(suite, log)
    return result, log.getvalue()


def parallel_source_result(suite, workers):
    # Dispatch whole modules to preserve unittest's module and class fixtures.
    # Spawn a clean interpreter so workers don't inherit loaded native state.
    completed = {}
    with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context("spawn")) as pool:
        modules = [pool.submit(source_module_result, module) for module in suite]
        for module in as_completed(modules):
            completed[module], log = module.result()
            sys.stderr.write(log)
    results = [completed[module] for module in modules]
    return {
        "status": "passed" if all(result["status"] == "passed" for result in results) else "failed",
        "tests_run": sum(result["tests_run"] for result in results),
        **{field: [entry for result in results for entry in result[field]]
           for field in ("skipped", "expected_failures", "failures", "errors", "unexpected_successes")},
    }


class RetainedTestSuite(unittest.TestSuite):
    """Keep each class's fixture lifecycle inside its own fresh artifact path."""

    def __init__(self, suite, directory):
        super().__init__(test_cases(suite))
        self.directory = Path(directory)
        self.class_directories = {}

    def _handleClassSetUp(self, test, result):
        # TestSuite tears down the preceding class before this hook. Leave its
        # environment intact until then, and do not pre-create the next path:
        # some installed fixtures require exclusive directory creation.
        cls = type(test)
        if cls != getattr(result, "_previousTestClass", None):
            if cls not in self.class_directories:
                self.class_directories[cls] = self.directory / f"class-{len(self.class_directories):04d}"
            os.environ["CPP_CONTRACTS_TEST_ARTIFACTS"] = str(self.class_directories[cls])
        super()._handleClassSetUp(test, result)

    def run(self, result, debug=False):
        previous = os.environ.get("CPP_CONTRACTS_TEST_ARTIFACTS")
        try:
            return super().run(result, debug)
        finally:
            if previous is None:
                os.environ.pop("CPP_CONTRACTS_TEST_ARTIFACTS", None)
            else:
                os.environ["CPP_CONTRACTS_TEST_ARTIFACTS"] = previous


def _proof_files(origin):
    def keep(name):
        return name != ".git" and not name.startswith("bazel-")

    if origin.is_symlink():
        return
    for directory, children, files in origin.walk():
        # Prune private trees before descent. Path.walk lists directory
        # symlinks among the files when following links is disabled.
        children[:] = [name for name in children if keep(name)]
        for name in files:
            if keep(name):
                yield directory / name


def _proof_digest(path):
    with path.open("rb", buffering=0) as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def retained_proof_evidence(run):
    """Preserve actual inputs/logs/checked artifacts without copying Bazel caches."""
    evidence = {}
    for path in sorted(_proof_files(run.directory / "proof-evidence")):
        if path.is_symlink() or not path.is_file():
            continue
        relative = path.relative_to(run.directory)
        destination = run.directory / "retained" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
        evidence[destination.relative_to(run.directory).as_posix()] = _proof_digest(destination)
    return evidence


def retain_cleaned_positive(directory, control):
    """Data-only recovery after the accepted runner confirms exact cleanup.

    Never dispatch a test/checker or modify the original run/test/proof result.
    This explicit exceptional-only job step also retains failures when a killed
    container could not finish its ordinary inside-CI artifact retention.
    """
    import json
    import re
    from types import SimpleNamespace
    from run_proof_ci import LABEL
    directory, control = Path(directory).resolve(), Path(control).resolve()
    cleanup = json.loads((control / "cleanup.json").read_text())
    command = json.loads((control / "command.json").read_text())
    nonce = (control / "nonce").read_text().strip()
    if (re.fullmatch("[0-9a-f]{32}", nonce) is None or cleanup.get("status") != "completed"
            or cleanup.get("exact_nonce_absent") is not True
            or command.get("proof_selection") != "preservation-exceptional"
            or LABEL + "=" + nonce not in command["arguments"]
            or "cpp-contracts-proof-" + nonce not in command["arguments"]
            or Path(command["arguments"][-2]).resolve() != directory):
        raise ValueError("positive artifact retention requires exact completed owned cleanup/output/selection")
    cid = (control / "container.id").read_text().strip()
    if re.fullmatch("[0-9a-f]{64}", cid) is None or cleanup.get("container_id") != cid:
        raise ValueError("positive artifact retention CID differs from completed owned cleanup")
    prior = directory / "tests.json"
    if prior.is_file():
        evidence = json.loads(prior.read_text())["proof_evidence"]
        for name, expected in evidence.items():
            path = directory / name
            if (path.is_symlink() or not path.resolve().is_relative_to(directory)
                    or _proof_digest(path) != expected):
                raise ValueError("previously retained positive artifact changed")
        mode = "validated existing inside-CI retention"
    else:
        evidence = retained_proof_evidence(SimpleNamespace(directory=directory))
        mode = "retained after interrupted inside-CI retention"
    value = {"status": "retained", "proof_status": "unproved", "mode": mode,
             "exact_owned_cleanup": cleanup, "files": evidence,
             "limits": ["data retention only; no checker/test rerun or proof acceptance",
                        "original failures/results remain unchanged"]}
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "post-cleanup-retention.json").write_text(json.dumps(value, indent=2) + "\n")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=tuple(SUITES))
    parser.add_argument("--output-directory", required=True, type=Path)
    parser.add_argument("--proof-selection", choices=tuple(PROOF_SELECTIONS), default="bounded",
                        help="named required proof methods; nondefault selection requires suite proof")
    parser.add_argument("--source-workers", type=int, default=1, help="processes for independent source test modules")
    options = parser.parse_args()
    if options.suite != "proof" and options.proof_selection != "bounded":
        parser.error("--proof-selection requires suite proof")
    if options.source_workers < 1 or (options.suite != "source" and options.source_workers != 1):
        parser.error("parallel source workers require a positive count and suite source")
    run = None
    try:
        run = Run(options.output_directory, ROOT, options.suite + "-regressions")
        files = registered_inputs(options.suite, proof_selection=options.proof_selection)
        if options.suite in {"proof", "full"}:
            from cpp_contracts.verification import BuildResources
            build_resources = BuildResources(jobs=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_JOBS", "2")),
                memory_mb=int(os.environ.get("CPP_CONTRACTS_TEST_BUILD_MEMORY_MB", "12000")))
            installed = Path("/opt/cpp-contracts/toolchain.lock.json")
            expected = ROOT / "environment/toolchain.lock.json"
            if not installed.is_file() or installed.read_bytes() != expected.read_bytes():
                raise ValueError("proof CI requires the accepted locked toolchain image; installed lock differs or is missing")
            resources = inspect_resources("container")
            run.add("resources.json", resources)
            if resources["status"] != "passed":
                raise ValueError("proof container resource preflight failed: " + "; ".join(resources["failures"]))
            if build_resources.memory_mb * 1024 ** 2 > resources["effective_memory_limit_bytes"]:
                raise ValueError("requested Bazel scheduling memory exceeds the proof container limit")
        suite = unittest.TestSuite()
        loader = unittest.TestLoader()
        if options.suite == "proof":
            sys.path.insert(0, str(ROOT / "tests"))
            suite.addTests(loader.loadTestsFromNames(PROOF_SELECTIONS[options.proof_selection]))
        else:
            for pattern in SUITES[options.suite]:
                discovered = loader.discover(str(ROOT / "tests"), pattern=pattern)
                if discovered.countTestCases() == 0:
                    raise ValueError("required regression module contains no tests: " + pattern)
                suite.addTest(discovered)
        selected_ids = [test.id() for test in test_cases(suite)]
        if options.suite == "proof" and (loader.errors or selected_ids != list(PROOF_SELECTIONS[options.proof_selection])):
            raise ValueError("required exact proof selection is missing or changed")
        count = suite.countTestCases()
        if count == 0:
            raise ValueError("required regression suite contains no tests")
        if options.suite in {"proof", "full"}:
            suite = RetainedTestSuite(suite, run.directory / "proof-evidence")
        result = (parallel_source_result(suite, options.source_workers) if options.source_workers > 1
                  else test_result(suite))
        if registered_inputs(options.suite, proof_selection=options.proof_selection) != files:
            raise ValueError("required regression inputs changed during execution")
        proof_evidence = retained_proof_evidence(run) if options.suite != "source" else {}
        git = ["git", "--no-optional-locks", "-c", "safe.directory=" + str(ROOT), "-C", str(ROOT)]
        revision = subprocess.run([*git, "rev-parse", "HEAD"], capture_output=True, text=True, check=True, timeout=30).stdout.strip()
        dirty = subprocess.run([*git, "status", "--porcelain"], capture_output=True, text=True, check=True, timeout=30).stdout.strip()
        evidence = {"schema_version": 1, "kind": "ci-test-execution", "suite": options.suite,
                    **result,
                    "source_revision": revision, "source_dirty": bool(dirty),
                    "toolchain_lock_sha256": hashlib.sha256((ROOT / "environment/toolchain.lock.json").read_bytes()).hexdigest(),
                    "execution_image_claim": os.environ.get("CPP_CONTRACTS_EXECUTION_IMAGE"),
                    "test_build_resources": {"jobs": os.environ.get("CPP_CONTRACTS_TEST_BUILD_JOBS", "2"),
                                             "memory_mb": os.environ.get("CPP_CONTRACTS_TEST_BUILD_MEMORY_MB", "12000")},
                    "tests_selected": count, "test_files": files,
                    "selected_test_ids": selected_ids,
                    "proof_selection": options.proof_selection if options.suite == "proof" else None,
                    "deferred_full_test_files": list(FULL_PROOF_FILES) if options.suite == "proof" else [],
                    "proof_evidence": proof_evidence,
                    "class_artifact_directories": {
                        cls.__module__ + "." + cls.__qualname__: path.relative_to(run.directory).as_posix()
                        for cls, path in suite.class_directories.items()
                    } if isinstance(suite, RetainedTestSuite) else {},
                    "limits": ["test execution is not itself a source or executable correspondence theorem",
                               "proof acceptance also requires retained source-linked verification evidence",
                               "retained evidence excludes Git metadata, symlinks and private Bazel output/cache trees",
                               "bounded proof selection does not establish the complete manual suite"]}
        if options.suite == "source":
            evidence["source_workers"] = options.source_workers
        run.add("tests.json", evidence)
        code = 0 if evidence["status"] == "passed" else 1
        run.finish(code)
        print(str(run.directory / "run.json"))
        return code
    except KeyboardInterrupt:
        if run:
            run.fail("regression run interrupted", interrupted=True)
        return 130
    except Exception as error:
        if run:
            run.fail(type(error).__name__ + ": " + str(error))
        print(str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
