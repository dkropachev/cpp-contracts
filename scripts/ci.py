#!/usr/bin/env python3
"""Run bounded regression suites; skipped required tests make the run fail."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from cpp_contracts.runs import Run


SUITES = {"source": ("test_inventory.py", "test_contracts.py", "test_coverage.py", "test_ir.py", "test_cli.py"),
          "proof": ("test_verification.py",)}
SUPPORT = {"source": ("contract_fixture.py",), "proof": ()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=tuple(SUITES))
    parser.add_argument("--output-directory", required=True, type=Path)
    options = parser.parse_args()
    run = None
    try:
        run = Run(options.output_directory, ROOT, options.suite + "-regressions")
        if options.suite == "proof":
            installed = Path("/opt/cpp-contracts/toolchain.lock.json")
            expected = ROOT / "environment/toolchain.lock.json"
            if not installed.is_file() or installed.read_bytes() != expected.read_bytes():
                raise ValueError("proof CI requires the accepted locked toolchain image; installed lock differs or is missing")
            # The verification suite retains its actual source inputs, generated
            # obligations and checker receipts under the uploaded run directory.
            os.environ["CPP_CONTRACTS_TEST_ARTIFACTS"] = str(run.directory / "proof-evidence")
        suite = unittest.TestSuite()
        loader = unittest.TestLoader()
        for pattern in SUITES[options.suite]:
            suite.addTests(loader.discover(str(ROOT / "tests"), pattern=pattern))
        count = suite.countTestCases()
        if count == 0:
            raise ValueError("required regression suite contains no tests")
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        files = {name: hashlib.sha256((ROOT / "tests" / name).read_bytes()).hexdigest()
                 for name in (*SUITES[options.suite], *SUPPORT[options.suite])}
        proof_evidence = {path.relative_to(run.directory).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in sorted((run.directory / "proof-evidence").rglob("*"))
                          if path.is_file() and ".git" not in path.relative_to(run.directory).parts}
        git = ["git", "--no-optional-locks", "-c", "safe.directory=" + str(ROOT), "-C", str(ROOT)]
        revision = subprocess.run([*git, "rev-parse", "HEAD"], capture_output=True, text=True, check=True, timeout=30).stdout.strip()
        dirty = subprocess.run([*git, "status", "--porcelain"], capture_output=True, text=True, check=True, timeout=30).stdout.strip()
        evidence = {"schema_version": 1, "kind": "ci-test-execution", "suite": options.suite,
                    "status": "passed" if result.wasSuccessful() and not result.skipped and not result.expectedFailures else "failed",
                    "source_revision": revision, "source_dirty": bool(dirty),
                    "toolchain_lock_sha256": hashlib.sha256((ROOT / "environment/toolchain.lock.json").read_bytes()).hexdigest(),
                    "execution_image_claim": os.environ.get("CPP_CONTRACTS_EXECUTION_IMAGE"),
                    "tests_selected": count, "tests_run": result.testsRun, "test_files": files,
                    "proof_evidence": proof_evidence,
                    "skipped": [{"test": str(test), "reason": reason} for test, reason in result.skipped],
                    "expected_failures": [{"test": str(test), "traceback": trace} for test, trace in result.expectedFailures],
                    "failures": [{"test": str(test), "traceback": trace} for test, trace in result.failures],
                    "errors": [{"test": str(test), "traceback": trace} for test, trace in result.errors],
                    "limits": ["test execution is not itself a source or executable correspondence theorem",
                               "proof acceptance also requires retained source-linked verification evidence"]}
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
