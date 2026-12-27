"""Tests for Cargo + pinned rustc_driver Rust contract & scalar MIR extraction (#46)."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.cli import main
from cpp_contracts.runs import load_run
from cpp_contracts.rust_frontend import (
    PINNED_NIGHTLY,
    RustContractError,
    RustExtractionError,
    decode_contract_metadata,
    ensure_driver_built,
    extract_rust_shared_input,
)
from cpp_contracts.rust_frontend.extract import _verify_driver_toolchain_match
from cpp_contracts.rust_frontend.inventory import inventory_rust
from cpp_contracts.shared.scalar import SharedUnsupported, check_unit_supported, generate_from_unit
from cpp_contracts.shared.schema import validate_shared_input
from cpp_contracts.verification import ProofTools

ROOT = Path(__file__).resolve().parents[1]
FIXTURE_WORKSPACE = ROOT / "tests/fixtures/rust_workspace"


class RustExtractorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.driver_bin, cls.tc_info = ensure_driver_built(toolchain=PINNED_NIGHTLY)

    def test_toolchain_stamp_publication_keeps_open_readers_consistent(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp)
            stamp = target / ".cpp-contracts-driver-toolchain"
            stamp.write_text("previous version\n")
            # This reader has opened the old file before Cargo completes.
            # It must keep seeing the old bytes after the publication.
            with stamp.open() as reader:
                binary, info = ensure_driver_built(target_dir=target)
                self.assertEqual(reader.read(), "previous version\n")
            self.assertEqual(stamp.read_text(), info["raw_version"] + "\n")
            _verify_driver_toolchain_match(binary, info)
            for invalid in (b"", b"other nightly\n", b"\xff"):
                stamp.write_bytes(invalid)
                with self.assertRaisesRegex(RustExtractionError, "driver/toolchain mismatch"):
                    _verify_driver_toolchain_match(binary, info)

    def test_checked_targets_use_initial_capture_and_recheck_dependency_with_restored_mtime(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(FIXTURE_WORKSPACE / "member_a/src", root / "src")
            manifest = root / "Cargo.toml"
            manifest.write_text(
                '[package]\nname="member_a"\nversion="0.1.0"\nedition="2021"\n'
                '[dependencies]\ndep={path="dep"}\n'
                f'cpp-contracts-macros={{path="{ROOT / "rust/contracts-macros"}"}}\n'
            )
            (root / "dep/src").mkdir(parents=True)
            (root / "dep/Cargo.toml").write_text('[package]\nname="dep"\nversion="0.1.0"\nedition="2021"\n')
            (root / "dep/src/lib.rs").write_text("pub mod values;")
            values = root / "dep/src/values.rs"
            values.write_text("pub const N: u32 = 1;")
            args = ["verify-rust", "--manifest-path", str(manifest), "--package", "member_a",
                    "--driver-binary", str(self.driver_bin), "--toolchain-lock", str(ROOT / "environment/toolchain.lock.json"),
                    "--rattle-root", str(root), "--antt", "/bin/false", "--antt-core", "/bin/false", "--bazel", "/bin/false"]
            # Unsupported bodies exercise selection without claiming a proof.
            out = root / "build/selected"
            names = ["member_a::unsafe_id", "member_a::unsafe_block_id"]
            with patch.object(ProofTools, "identity", return_value={}), \
                    patch("cpp_contracts.rust_frontend.extract_rust_shared_input", wraps=extract_rust_shared_input) as extract:
                self.assertEqual(main([*args, "--output-directory", str(out),
                                       "--checked-target", "rust-dev=" + names[0],
                                       "--checked-target", "rust-dev=" + names[1]]), 1)
                self.assertEqual(extract.call_count, 2)
            _, artifacts = load_run(out)
            report = artifacts["verification.json"]
            rows = {r["qualified_name"]: r for r in report["profiles"][0]["functions"]}
            pairs = [["rust-dev", rows[name]["target_id"]] for name in names]
            self.assertEqual(report["checked_targets"], pairs)
            for name, row in rows.items():
                self.assertEqual(row["binding"]["checked_targets"], pairs)
                self.assertEqual(row["outcome"], "unsupported" if name in names else "unproved")

            def edit_dependency(*args, **kwargs):
                stat = values.stat()
                values.write_text("pub const N: u32 = 2;")
                os.utime(values, ns=(stat.st_atime_ns, stat.st_mtime_ns))
                return {}

            out = root / "build/changed"
            with patch.object(ProofTools, "identity", side_effect=edit_dependency):
                self.assertEqual(main([*args, "--output-directory", str(out), "--source-components",
                                       "--checked-target", "rust-dev=" + pairs[0][1]]), 2)
            failed, artifacts = load_run(out)
            self.assertIn("changed during verification", failed["diagnostic"])
            self.assertEqual(artifacts, {})
            self.assertFalse((out / "proofs/report.json").exists())

    def test_body_configuration_and_compiled_dependency_bindings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            (root / "dep/src").mkdir(parents=True)
            (root / "Cargo.toml").write_text(
                '[package]\nname="consumer"\nversion="0.1.0"\nedition="2021"\n'
                '[dependencies]\ndep={path="dep"}\n'
            )
            (root / "dep/Cargo.toml").write_text(
                '[package]\nname="dep"\nversion="0.1.0"\nedition="2021"\n'
            )
            (root / "dep/src/lib.rs").write_text("pub mod values;")
            values = root / "dep/src/values.rs"
            values.write_text("pub const N: u32 = 1;")
            source = root / "src/lib.rs"
            source.write_text("pub fn f(x:u32)->u32 { /* one */ x }\npub fn g(x:u32)->u32 { x }\n")
            target = root / "target"
            target.mkdir()

            from cpp_contracts.incremental.keys import compute_proof_input_key

            def extract():
                bundle = extract_rust_shared_input(root / "Cargo.toml", package="consumer",
                    driver_binary=self.driver_bin, target_dir=target, include_uncontracted=True)
                profile = bundle["profiles"][0]
                return {u["qualified_name"]: {**u, "proof_key": compute_proof_input_key(
                    bundle, profile, u, tool_identity={}, verifier_identity={})["key"]}
                    for u in profile["units"]}

            first = extract()
            source.write_text(source.read_text().replace("one", "two"))
            changed = extract()
            f1, f2 = first["consumer::f"]["freshness"], changed["consumer::f"]["freshness"]
            self.assertEqual(f1["ir_fingerprint"], f2["ir_fingerprint"])
            self.assertNotEqual(f1["source_fingerprint"], f2["source_fingerprint"])
            self.assertNotEqual(first["consumer::f"]["proof_key"], changed["consumer::f"]["proof_key"])
            self.assertEqual(first["consumer::g"]["proof_key"], changed["consumer::g"]["proof_key"])
            values.write_text("pub const N: u32 = 345;")
            dep = extract()["consumer::f"]
            self.assertNotEqual(dep["freshness"]["dependency_fingerprint"], f2["dependency_fingerprint"])
            with patch.dict(os.environ, {"RUSTFLAGS": "--cfg alternate_receipt"}):
                configured = extract()["consumer::f"]
            self.assertNotEqual(dep["source_receipt"]["rustc_args_sha256"],
                                configured["source_receipt"]["rustc_args_sha256"])

    def test_workspace_builds_on_stable_and_extraction_needs_no_clang(self):
        # Verify in a clean subprocess that importing rust_frontend never loads Clang/inventory.
        probe = subprocess.run(
            [
                sys.executable,
                "-c",
                "import sys; import cpp_contracts.rust_frontend; "
                "assert 'cpp_contracts.inventory' not in sys.modules, 'Clang inventory imported'",
            ],
            capture_output=True,
            text=True,
            cwd=ROOT,
        )
        self.assertEqual(probe.returncode, 0, msg=probe.stderr)
        with tempfile.TemporaryDirectory() as tmp:
            res = subprocess.run(
                [
                    "cargo",
                    "+stable",
                    "check",
                    "--manifest-path",
                    str(FIXTURE_WORKSPACE / "Cargo.toml"),
                    "--target-dir",
                    str(Path(tmp) / "stable-target"),
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)

    def test_workspace_member_modules_features_and_wrapping_vs_checked(self):
        with tempfile.TemporaryDirectory() as tmp:
            shared_target = Path(tmp) / "target"
            bundle = extract_rust_shared_input(
                FIXTURE_WORKSPACE / "Cargo.toml",
                package="member_a",
                profile="dev",
                declared_profiles=("rust-dev", "rust-release"),
                driver_binary=self.driver_bin,
                target_dir=shared_target,
                force_rebuild=True,
            )
            validate_shared_input(bundle)
            self.assertEqual(bundle["language"], "rust")
            profiles = {p["id"]: p for p in bundle["profiles"]}
            self.assertEqual(profiles["rust-dev"]["status"], "extracted")
            self.assertEqual(profiles["rust-release"]["status"], "unexamined")

            units = {u["qualified_name"]: u for u in profiles["rust-dev"]["units"]}
            # Distinct same-named functions in distinct modules
            self.assertIn("member_a::alpha::pick", units)
            self.assertIn("member_a::beta::pick", units)
            self.assertNotEqual(units["member_a::alpha::pick"]["target_id"], units["member_a::beta::pick"]["target_id"])
            self.assertEqual(units["member_a::alpha::pick"]["source_receipt"]["def_path"], "alpha::pick")
            self.assertEqual(units["member_a::beta::pick"]["source_receipt"]["def_path"], "beta::pick")

            # Positive scalar wrapping & min lower cleanly
            for qname in ("member_a::min_u32", "member_a::wrap_add_u32", "member_a::alpha::pick", "member_a::beta::pick"):
                unit = units[qname]
                check_unit_supported(unit)
                out = Path(tmp) / ("gen-" + qname.replace("::", "_"))
                files = generate_from_unit(unit, out, Path("/opt/rattle/rattle"), Path("/opt/rattle/antt"))
                self.assertIn("src/main.rt", files)
                self.assertIn("antt/src/Lib.antt", files)

            # Wrapping add uses modulo-2^bits; checked add proves a separate assertion before the wrapped result.
            wrap_expr = units["member_a::wrap_add_u32"]["body"]["statements"][0]["value"]
            self.assertEqual(wrap_expr["domain"]["overflow"], "modulo-2^bits")
            self.assertEqual(wrap_expr["outcomes"], ["normal"])
            self.assertEqual(wrap_expr["requires"], [])

            checked = units["member_a::checked_add_u32"]
            assertion = checked["body"]["statements"][0]
            self.assertEqual(assertion["op"], "assert")
            self.assertEqual(assertion["failure"], "panic")
            self.assertEqual(assertion["condition"]["op"], "fits")
            self.assertEqual(assertion["condition"]["operator"], "+")
            self.assertEqual(assertion["then"]["value"]["domain"]["overflow"], "modulo-2^bits")
            project = Path(tmp) / "gen-checked"
            generate_from_unit(checked, project, Path("/opt/rattle/rattle"), Path("/opt/rattle/antt"))
            self.assertIn("(guard (fits_add", (project / "specs/Lib.antt").read_text())
            self.assertIn("(safe p0 p1) &&", (project / "antt/src/Lib.antt").read_text())

            # Unsupported constructs fail closed explicitly
            self.assertEqual(units["member_a::unsafe_id"]["extraction_status"], "unsupported")
            self.assertIn("unsafe", units["member_a::unsafe_id"]["unsupported_reason"])
            self.assertEqual(units["member_a::unsafe_block_id"]["extraction_status"], "unsupported")
            self.assertIn("unsafe", units["member_a::unsafe_block_id"]["unsupported_reason"])
            self.assertEqual(units["member_a::calls_helper"]["extraction_status"], "unsupported")
            self.assertTrue(any("helper" in d["qualified_name"] for d in units["member_a::calls_helper"]["dependencies"]))
            self.assertEqual(units["member_a::countdown_loop"]["extraction_status"], "unsupported")
            self.assertIn("loop", units["member_a::countdown_loop"]["unsupported_reason"])

            # Warm Cargo run without force_rebuild fails closed on missing compiler output!
            with self.assertRaisesRegex(RustExtractionError, "warm Cargo cache"):
                extract_rust_shared_input(
                    FIXTURE_WORKSPACE / "Cargo.toml",
                    package="member_a",
                    profile="dev",
                    driver_binary=self.driver_bin,
                    target_dir=shared_target,
                    force_rebuild=False,
                )

            # Feature-selected definition changes extracted contract/body and profile fingerprint!
            alt_bundle = extract_rust_shared_input(
                FIXTURE_WORKSPACE / "Cargo.toml",
                package="member_a",
                profile="dev",
                features=("alt_impl",),
                no_default_features=True,
                driver_binary=self.driver_bin,
                target_dir=shared_target,
                force_rebuild=True,
            )
            alt_units = {u["qualified_name"]: u for u in alt_bundle["profiles"][0]["units"]}
            self.assertEqual(alt_units["member_a::feature_selected"]["source_receipt"]["features"], ["alt_impl"])
            self.assertNotEqual(
                units["member_a::feature_selected"]["freshness"]["ir_fingerprint"],
                alt_units["member_a::feature_selected"]["freshness"]["ir_fingerprint"],
            )
            self.assertNotEqual(
                units["member_a::feature_selected"]["freshness"]["contract_fingerprint"],
                alt_units["member_a::feature_selected"]["freshness"]["contract_fingerprint"],
            )

            # Second workspace member extracts independently
            b_bundle = extract_rust_shared_input(
                FIXTURE_WORKSPACE / "Cargo.toml",
                package="member_b",
                profile="dev",
                driver_binary=self.driver_bin,
                target_dir=shared_target,
                force_rebuild=True,
            )
            b_names = [u["qualified_name"] for u in b_bundle["profiles"][0]["units"]]
            self.assertEqual(b_names, ["member_b::double_u32"])

    def test_inventory_separates_body_support_from_annotation_and_profile_status(self):
        with tempfile.TemporaryDirectory() as tmp:
            selection = dict(package="member_a", profile="dev", target_dir=Path(tmp) / "target",
                             driver_binary=self.driver_bin, declared_profiles=["rust-release"])
            manifest = FIXTURE_WORKSPACE / "Cargo.toml"
            inventory = inventory_rust(manifest, **selection)
            self.assertEqual(inventory, inventory_rust(manifest, **selection))
            selected, other = inventory["profiles"]
            self.assertEqual(other["status"], "unexamined")
            self.assertIsNone(other["counts"])
            rows = {row["qualified_name"]: row for row in selected["definitions"]}
            self.assertEqual(selected["counts"], {
                "definitions": 11, "supported": 7, "unsupported": 4, "pending": 1, "ready": 10,
            })
            self.assertEqual(len(rows), inventory["invocation"]["definition_count"])
            self.assertIn("--crate-name", inventory["invocation"]["rustc_args"])
            self.assertEqual(rows["member_a::helper"]["annotation"], "pending")
            self.assertEqual(rows["member_a::helper"]["body_support"], "supported")
            self.assertEqual(rows["member_a::checked_add_u32"]["body_support"], "supported")
            self.assertIsNone(rows["member_a::checked_add_u32"]["reason"])
            self.assertEqual(rows["member_a::calls_helper"]["dependencies"][0]["target_id"],
                             rows["member_a::helper"]["target_id"])
            self.assertNotEqual(rows["member_a::alpha::pick"]["target_id"],
                                rows["member_a::beta::pick"]["target_id"])
            with self.assertRaisesRegex(RustExtractionError, "warm Cargo cache"):
                inventory_rust(manifest, force_rebuild=False, **selection)
            alt = inventory_rust(manifest, **selection, features=["alt_impl"], no_default_features=True)
            variant = next(r for r in alt["profiles"][0]["definitions"]
                           if r["qualified_name"] == "member_a::feature_selected")
            self.assertEqual(variant["source_receipt"]["features"], ["alt_impl"])
            self.assertNotEqual(variant["source"], rows["member_a::feature_selected"]["source"])

    def test_metadata_version_and_driver_toolchain_mismatch_diagnostics(self):
        with self.assertRaisesRegex(RustContractError, "unsupported Rust contract metadata version"):
            decode_contract_metadata(["cpp-contracts:v99:e30="])
        with self.assertRaisesRegex(RustContractError, "duplicate cpp-contracts metadata"):
            decode_contract_metadata(["cpp-contracts:v1:e30=", "cpp-contracts:v1:e30="])
        with self.assertRaisesRegex(RustExtractionError, "driver/toolchain mismatch|unavailable|lacks `rustc-dev`"):
            extract_rust_shared_input(
                FIXTURE_WORKSPACE / "Cargo.toml",
                package="member_a",
                profile="dev",
                toolchain="stable",
                driver_binary=self.driver_bin,
            )
        # Missing explicit package selection fails closed
        with self.assertRaisesRegex(RustExtractionError, "explicit Cargo package"):
            extract_rust_shared_input(FIXTURE_WORKSPACE / "Cargo.toml", package="")


if __name__ == "__main__":
    unittest.main()
