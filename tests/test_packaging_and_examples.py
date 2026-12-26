"""Tests for packaging metadata, compatibility matrix, downstream examples, and CI lanes (#48)."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib
import unittest

ROOT = Path(__file__).resolve().parents[1]


def _extract_multiline_run_blocks(yaml_text):
    """Extract indented `run: |` shell blocks from a GitHub Actions workflow."""
    blocks = []
    current = None
    indent = None
    for line in yaml_text.splitlines():
        stripped = line.lstrip(" ")
        if stripped == "run: |":
            if current is not None:
                blocks.append("\n".join(current))
            current = []
            indent = len(line) - len(stripped) + 2
            continue
        if current is not None:
            if line.strip() == "":
                current.append("")
            elif len(line) - len(line.lstrip(" ")) >= indent:
                current.append(line[indent:])
            else:
                blocks.append("\n".join(current))
                current = None
                indent = None
    if current is not None:
        blocks.append("\n".join(current))
    return blocks


def _extract_yaml_list_section(yaml_text, key_prefix):
    """Extract simple quoted/unquoted `- item` entries under a YAML key line."""
    lines = yaml_text.splitlines()
    results = []
    for idx, line in enumerate(lines):
        if line.strip() == key_prefix:
            base_indent = len(line) - len(line.lstrip(" "))
            items = []
            for follow in lines[idx + 1:]:
                if not follow.strip() or follow.lstrip().startswith("#"):
                    continue
                cur_indent = len(follow) - len(follow.lstrip(" "))
                if cur_indent <= base_indent:
                    break
                text = follow.strip()
                if text.startswith("- "):
                    items.append(text[2:].strip().strip('"').strip("'"))
            results.append(items)
    return results


class PackagingAndExamplesTests(unittest.TestCase):
    def test_pyproject_toml_valid_and_cli_entrypoint(self):
        pyproject = tomllib.loads((ROOT / "pyproject.toml").read_text())
        project = pyproject["project"]
        self.assertEqual(project["name"], "cpp-contracts")
        self.assertRegex(project["version"], r"^\d+\.\d+\.\d+")
        self.assertEqual(project["dependencies"], [])
        self.assertEqual(project["scripts"]["cpp-contracts"], "cpp_contracts.cli:main")
        self.assertIn("cpp_contracts*", pyproject["tool"]["setuptools"]["packages"]["find"]["include"])
        pkg_data = pyproject["tool"]["setuptools"]["package-data"]["cpp_contracts"]
        self.assertIn("**/*.antt", pkg_data)
        packaged = {p.name for glob in pkg_data for p in (ROOT / "cpp_contracts").glob(glob)}
        self.assertTrue({"Transfer.antt", "Temporal.antt"} <= packaged)
        self.assertIn("**/*.json", pkg_data)

        from cpp_contracts import cli
        subparsers = cli.parser()._subparsers._group_actions[0].choices
        for expected in ("inventory", "check", "verify", "scaffold", "lint", "verify-rust", "report"):
            self.assertIn(expected, subparsers)

    def test_compatibility_json_matches_repo_manifests_and_toolchain_lock(self):
        compat = json.loads((ROOT / "docs/compatibility.json").read_text())
        pyproject = tomllib.loads((ROOT / "pyproject.toml").read_text())
        lock = json.loads((ROOT / "environment/toolchain.lock.json").read_text())
        macros_toml = tomllib.loads((ROOT / "rust/contracts-macros/Cargo.toml").read_text())
        cargo_cmd_toml = tomllib.loads((ROOT / "rust/cargo-contracts/Cargo.toml").read_text())
        driver_toml = tomllib.loads((ROOT / "rust/driver/Cargo.toml").read_text())
        driver_tc = tomllib.loads((ROOT / "rust/driver/rust-toolchain.toml").read_text())
        contract_wf = (ROOT / ".github/workflows/contract-checks.yml").read_text()

        self.assertEqual(compat["schema_version"], 1)
        self.assertEqual(compat["core"]["package"], pyproject["project"]["name"])
        self.assertEqual(compat["core"]["version"], pyproject["project"]["version"])
        self.assertEqual(compat["core"]["shared_interface_schema_version"], 1)
        self.assertEqual(compat["core"]["shared_semantics"], "cpp-contracts.shared-scalar.v1")

        self.assertEqual(compat["cpp_adapter"]["clang_version"], lock["clang_version"])
        self.assertEqual(compat["cpp_adapter"]["sidecar_suffix"], ".contracts.hpp")
        self.assertFalse(compat["cpp_adapter"]["requires_rust"])

        ann = compat["rust_adapter"]["annotation_crate"]
        self.assertEqual(ann["package"], macros_toml["package"]["name"])
        self.assertEqual(ann["version"], macros_toml["package"]["version"])
        self.assertEqual(ann["runtime_dependencies"], 0)
        self.assertNotIn("dependencies", macros_toml)

        drv = compat["rust_adapter"]["driver"]
        self.assertEqual(drv["package"], driver_toml["package"]["name"])
        self.assertEqual(drv["version"], driver_toml["package"]["version"])
        self.assertEqual(drv["pinned_nightly"], driver_tc["toolchain"]["channel"])
        self.assertEqual(drv["required_components"], driver_tc["toolchain"]["components"])
        self.assertFalse(drv["requires_clang"])

        cmd = compat["rust_adapter"]["cargo_command"]
        self.assertEqual(cmd["package"], cargo_cmd_toml["package"]["name"])
        self.assertEqual(cmd["version"], cargo_cmd_toml["package"]["version"])

        pt = compat["proof_tools"]
        self.assertEqual(pt["rattle_revision"], lock["rattle"]["revision"])
        self.assertEqual(pt["antt_revision"], lock["antt"]["revision"])
        self.assertEqual(pt["bazel_version"], lock["bazel"]["version"])
        self.assertIn(pt["proof_image"], contract_wf)

    def test_downstream_rust_example_uses_annotation_crate_only_and_passes_stable_tests(self):
        example = ROOT / "examples/downstream-rust"
        manifest = tomllib.loads((example / "Cargo.toml").read_text())
        self.assertEqual(list(manifest["dependencies"].keys()), ["cpp-contracts-macros"])
        self.assertNotIn("dev-dependencies", manifest)
        self.assertNotIn("build-dependencies", manifest)

        lib_rs = (example / "src/lib.rs").read_text()
        self.assertIn("#[contract(", lib_rs)
        for fn_name in ("min_u32", "wrap_add_u32", "checked_inc_u32"):
            self.assertIn(f"pub fn {fn_name}", lib_rs)

        cargo = shutil.which("cargo")
        self.assertIsNotNone(cargo, "cargo is required to test examples/downstream-rust")
        with tempfile.TemporaryDirectory(prefix="downstream-rust-test-") as tmp:
            res = subprocess.run(
                [
                    cargo, "+stable", "test",
                    "--manifest-path", str(example / "Cargo.toml"),
                    "--target-dir", str(Path(tmp) / "target"),
                ],
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(res.returncode, 0, msg=res.stdout + "\n" + res.stderr)

        ci_yml = (example / ".github/workflows/ci.yml").read_text()
        build_job = ci_yml.split("  build-and-test:\n", 1)[1].split("  bounded-contract-verification:\n", 1)[0]
        self.assertIn("cargo +stable test", build_job)
        self.assertNotIn("PROOF_IMAGE", build_job)
        self.assertNotIn("LIBCLANG", build_job)

        bounded_job = ci_yml.split("  bounded-contract-verification:\n", 1)[1].split("  wider-nightly-verification:\n", 1)[0]
        for expected in (
            "actions/cache@",
            "--package downstream_rust_example",
            "--profile dev",
            "--declared-profile rust-dev",
            "--declared-profile rust-release",
            "--evidence-store",
            "if: always()",
            "actions/upload-artifact@",
        ):
            self.assertIn(expected, bounded_job)
        self.assertIn("schedule:", ci_yml)
        self.assertIn("wider-nightly-verification:", ci_yml)
        self.assertIn("--profile release", ci_yml.split("  wider-nightly-verification:\n", 1)[1])

        for block in _extract_multiline_run_blocks(ci_yml):
            subprocess.run(["bash", "-n"], input=block, text=True, check=True, timeout=5)

    def test_downstream_cpp_example_has_sidecar_and_passes_ordinary_build_without_proof_tools(self):
        example = ROOT / "examples/downstream-cpp"
        sidecar = example / "src/math_ops.cc.contracts.hpp"
        self.assertTrue(sidecar.is_file(), "examples/downstream-cpp must ship a real adjacent sidecar")
        self.assertTrue((example / "contracts/profiles.json").is_file())
        self.assertTrue((example / "scripts/build_and_test.sh").is_file())

        sidecar_text = sidecar.read_text()
        for fn_name in ("min_u32", "wrap_add_u32", "checked_inc_u32"):
            self.assertIn(f"//@ target downstream_cpp::{fn_name}(", sidecar_text)
        self.assertEqual(sidecar_text.count("//@ status ready"), 3)
        self.assertEqual(sidecar_text.count("//@ throws false"), 3)
        self.assertEqual(sidecar_text.count("//@ modifies nothing"), 3)
        bind_lines = [line for line in sidecar_text.splitlines() if line.startswith("//@ bind ")]
        self.assertEqual(len(bind_lines), 3)
        for line in bind_lines:
            payload = json.loads(line[len("//@ bind "):])
            self.assertTrue(payload["id"].startswith("clang:"))
            self.assertIn("c++23-dev", payload["profiles"])

        compiler = shutil.which("clang++") or shutil.which("g++")
        self.assertIsNotNone(compiler, "a C++23 compiler is required to test examples/downstream-cpp")
        with tempfile.TemporaryDirectory(prefix="downstream-cpp-test-") as tmp:
            res = subprocess.run(
                ["bash", str(example / "scripts/build_and_test.sh")],
                cwd=example,
                env={**os.environ, "BUILD_DIR": tmp, "CXX": compiler},
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(res.returncode, 0, msg=res.stdout + "\n" + res.stderr)

        ci_yml = (example / ".github/workflows/ci.yml").read_text()
        build_job = ci_yml.split("  build-and-test:\n", 1)[1].split("  bounded-contract-verification:\n", 1)[0]
        self.assertIn("./scripts/build_and_test.sh", build_job)
        self.assertNotIn("PROOF_IMAGE", build_job)
        self.assertNotIn("rattle", build_job.lower())
        self.assertNotIn("cargo", build_job.lower())

        bounded_job = ci_yml.split("  bounded-contract-verification:\n", 1)[1].split("  wider-nightly-verification:\n", 1)[0]
        for expected in (
            "actions/cache@",
            '"/source"',
            "--profile c++23-dev",
            "--include-prefix src",
            "if: always()",
            "actions/upload-artifact@",
        ):
            self.assertIn(expected, bounded_job)
        self.assertIn("schedule:", ci_yml)
        self.assertIn("wider-nightly-verification:", ci_yml)

        for block in _extract_multiline_run_blocks(ci_yml):
            subprocess.run(["bash", "-n"], input=block, text=True, check=True, timeout=5)

    def test_ci_workflow_triggers_frontend_separation_and_shared_coverage(self):
        rust_wf = (ROOT / ".github/workflows/rust-checks.yml").read_text()
        cpp_wf = (ROOT / ".github/workflows/contract-checks.yml").read_text()

        # Rust lane triggers on Rust + all shared + packaging paths for both PR and push
        rust_path_lists = _extract_yaml_list_section(rust_wf, "paths:")
        self.assertEqual(len(rust_path_lists), 2, "rust-checks.yml must define paths for pull_request and push")
        shared_paths = {
            "cpp_contracts/shared/**",
            "cpp_contracts/verification/**",
            "cpp_contracts/incremental/**",
            "cpp_contracts/cli.py",
            "cpp_contracts/reports.py",
            "pyproject.toml",
            "docs/compatibility.json",
            "environment/toolchain.lock.json",
        }
        for path_list in rust_path_lists:
            path_set = set(path_list)
            self.assertIn("rust/**", path_set)
            self.assertIn("cpp_contracts/rust_frontend/**", path_set)
            self.assertIn("examples/downstream-rust/**", path_set)
            self.assertTrue(shared_paths <= path_set, f"missing shared triggers: {shared_paths - path_set}")

        # Rust lane runs without Clang and keeps checker failures visible
        self.assertNotIn("LIBCLANG_LIBRARY", rust_wf)
        self.assertNotIn("clang++", rust_wf)
        for expected in (
            "rust-stable-macro-and-example:",
            "rust-mir-extraction-and-shared-schema:",
            "rust-bounded-proof:",
            "cargo +stable test --manifest-path examples/downstream-rust/Cargo.toml",
            "cargo +nightly-2026-08-20 build --manifest-path rust/driver/Cargo.toml",
            "--declared-profile rust-release",
            "if: always()",
            "actions/upload-artifact@",
        ):
            self.assertIn(expected, rust_wf)
        self.assertNotIn("|| true", rust_wf)

        for block in _extract_multiline_run_blocks(rust_wf):
            subprocess.run(["bash", "-n"], input=block, text=True, check=True, timeout=5)

        # C++ lane skips pure-Rust-only changes, exercises all shared changes, and needs no Rust driver
        cpp_ignore_lists = _extract_yaml_list_section(cpp_wf, "paths-ignore:")
        self.assertEqual(len(cpp_ignore_lists), 2, "contract-checks.yml must ignore pure-Rust paths on PR and push")
        for ignore_list in cpp_ignore_lists:
            ignore_set = set(ignore_list)
            self.assertIn("rust/**", ignore_set)
            self.assertIn("cpp_contracts/rust_frontend/**", ignore_set)
            self.assertIn("examples/downstream-rust/**", ignore_set)
            self.assertTrue(ignore_set.isdisjoint(shared_paths), "shared paths must never be ignored by C++ lane")
        self.assertNotIn("cpp-contracts-rustc-driver", cpp_wf)
        self.assertNotIn("nightly-2026-08-20", cpp_wf)

    def test_packaging_and_downstream_ci_docs_present_and_complete(self):
        packaging = (ROOT / "docs/packaging.md").read_text()
        downstream = (ROOT / "docs/downstream-ci.md").read_text()
        self.assertIn("compatibility.json", packaging)
        self.assertIn("downstream-ci.md", packaging)
        for required_topic in (
            "cold",
            "warm",
            "extraction",
            "proof",
            "ram",
            "unexamined",
            "cache",
            "evidence",
            "wider",
            "downstream-cpp",
            "downstream-rust",
        ):
            self.assertIn(required_topic, downstream.lower(), f"docs/downstream-ci.md missing topic {required_topic!r}")


if __name__ == "__main__":
    unittest.main()
