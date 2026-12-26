"""Independent dev and release obligations from Cargo's actual library builds."""

import json
import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend.extract import PINNED_NIGHTLY
from cpp_contracts.verification import exits
from cpp_contracts.verification.check import file_hash
from cpp_contracts.verification.profiles import verify_profiles, validate_profiles
from tests.test_rust_exits import Fixture, LOCK, SAFE, TOOLS

GUARD = {"requires": "arg1 < 255", "ensures": "result == arg1"}
LAWS = {
    "exits::add": {**SAFE["exits::add"], "witness": [254]},
    "exits::guard": GUARD,
}


class Profiles(Fixture):
    def setUp(self):
        super().setUp()
        self.source.write_text(self.source.read_text() + """
pub fn guard(x: u8) -> u8 { debug_assert!(x != 255); x }
#[cfg(debug_assertions)]
pub fn helper(x: u8) -> u8 { x }
""")

    def pair(self, output, contracts=LAWS, **options):
        result = verify_profiles(self.manifest, LOCK, self.root / output, TOOLS, packages=["exits"],
                                 contracts=contracts, **options)
        self.assertEqual(result, json.loads((self.root / output / "pair.json").read_text()))
        self.assertEqual(result["whole_driver"], "unproved")
        self.assertEqual(result["executable_preservation"], "not-claimed")
        return result


class ProfileInputs(Profiles):
    def test_misconfigured_release_and_absent_claim(self):
        with self.manifest.open("a") as stream:
            stream.write("\n[profile.release]\noverflow-checks=true\n")
        result = self.pair("wrong", {"exits::absent": GUARD})
        self.assertFalse(result["passed"])
        self.assertEqual(result["profiles"]["dev"]["gaps"], {"exits::absent": "absent"})
        self.assertIn("unexpected compiler configuration", result["profiles"]["release"]["reason"])

    def test_failed_build_has_no_credit(self):
        self.source.write_text("pub fn broken(")
        result = self.pair("error")
        self.assertFalse(result["passed"])
        for summary in result["profiles"].values():
            self.assertEqual(summary["status"], "tool-error")
            self.assertFalse(summary["claims"])


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class ProfileProofs(Profiles):
    def test_clean_and_incremental_prove_their_own_mir(self):
        clean = self.pair("clean")
        warm = self.pair("warm", incremental=True)
        for pair in (clean, warm):
            self.assertTrue(pair["passed"], pair)
            dev, release = pair["profiles"].values()
            self.assertNotEqual(dev["theorem"], release["theorem"])
        for profile in ("dev", "release"):
            previous = None
            for folder in ("clean", "warm"):
                root = self.root / folder / profile
                report = json.loads((root / "report.json").read_text())
                self.assertEqual(report["source_correspondence"], "replayed")
                self.assertEqual(set(report["kernels"]), {"new", "proved"})
                manifest = json.loads((root / "manifest.json").read_text())
                inv, = manifest["profile"]["invocations"].values()
                self.assertEqual(inv["opt_level"], "No" if profile == "dev" else "Aggressive")
                self.assertEqual(["debug_assertions", None] in inv["cfg"], profile == "dev")
                self.assertEqual(inv["overflow_checks"], profile == "dev")
                self.assertEqual(inv["panic"], "unwind")
                self.assertEqual(any(a.startswith("incremental=") for a in inv["rustc_args"]),
                                 folder == "warm")
                spec = json.loads((root / "spec.json").read_text())
                claims = spec["claims"]
                self.assertEqual(set(claims), set(LAWS))
                self.assertEqual(claims["exits::add"]["graph"]["blocks"][0]["kind"],
                                 "assert" if profile == "dev" else "return")
                guard = claims["exits::guard"]["graph"]["blocks"][0]
                self.assertIs(guard["statements"][-1]["value"], profile == "dev")
                programs = {name: row["program"] for name, row in claims.items()}
                if previous is not None:
                    self.assertEqual(previous, programs)
                previous = programs

    def test_release_selects_only_primary_proc_macro_helpers(self):
        with self.manifest.open("a") as stream:
            stream.write("""
[workspace]
members = ["derive"]
resolver = "2"
[dependencies]
derive = { path = "derive" }
""")
        derive = self.root / "derive"
        (derive / "src").mkdir(parents=True)
        (derive / "Cargo.toml").write_text("""
[package]
name = "derive"
version = "0.1.0"
edition = "2021"
[lib]
proc-macro = true
""")
        (derive / "build.rs").write_text("""
fn main() {
    println!("cargo::rustc-check-cfg=cfg(unoptimized)");
    if std::env::var("OPT_LEVEL").unwrap() == "0" {
        println!("cargo::rustc-cfg=unoptimized");
    }
}
""")
        (derive / "src/lib.rs").write_text("""
#[cfg(unoptimized)]
fn host_only(x: u8) -> u8 { x }
fn duplicate(x: u8) -> u8 { x }
""")
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"],
                       cwd=self.root, check=True)
        output = self.root / "proc-macro"
        pair = verify_profiles(self.manifest, LOCK, output, TOOLS, packages=["exits", "derive"],
                               contracts={"derive::host_only": GUARD, "derive::duplicate": GUARD})
        self.assertFalse(pair["passed"])
        dev, release = pair["profiles"].values()
        self.assertEqual(dev["status"], "checked", dev)
        self.assertEqual(release["status"], "unproved", release)
        self.assertEqual(release["gaps"], {"derive::host_only": "absent"})
        self.assertEqual(set(release["claims"]), {"derive::duplicate"})
        build = json.loads((output / "release/manifest.json").read_text())["profile"]
        spec = json.loads((output / "release/spec.json").read_text())
        copies = [r for r in build["definitions"].values() if r["name"] == "derive::duplicate"]
        self.assertEqual(len(copies), 2)
        selected = spec["claims"]["derive::duplicate"]["unit"]
        self.assertEqual(build["invocations"][selected]["opt_level"], "Aggressive")
        host, = [r for r in build["definitions"].values() if r["name"] == "derive::host_only"]
        self.assertEqual(build["invocations"][host["unit"]]["opt_level"], "No")
        self.assertTrue(host["exits"])

    def test_bad_post_replay_transcript_preserves_other_profile(self):
        verify = exits._verify

        def damage(derive, lock, folder, *args):
            proof = verify(derive, lock, folder, *args)
            if folder.name == "dev":
                log = folder / "new.log"
                log.write_text("unexpected output\n")
                proof["kernels"]["new"]["log_sha256"] = file_hash(log)
            return proof

        with patch.object(exits, "_verify", damage):
            result = self.pair("bad-log")
        self.assertFalse(result["passed"])
        dev, release = result["profiles"].values()
        self.assertEqual(dev["status"], "tool-error")
        self.assertFalse(dev["claims"])
        self.assertIn("new receipt", dev["reason"])
        report = json.loads((self.root / "bad-log/dev/report.json").read_text())
        self.assertFalse(report["passed"])
        self.assertEqual(report["status"], "tool-error")
        self.assertEqual(release["status"], "checked", release)

    def test_missing_helper_does_not_hide_other_proofs(self):
        result = self.pair("partial", {**LAWS, "exits::helper": GUARD})
        self.assertFalse(result["passed"])
        dev, release = result["profiles"].values()
        self.assertEqual(dev["status"], "checked", dev)
        self.assertIn("exits::helper", dev["claims"])
        self.assertEqual(release["status"], "unproved")
        self.assertEqual(release["gaps"], {"exits::helper": "absent"})
        self.assertEqual(set(release["claims"]), set(LAWS))

    def test_overflow_counterexample_and_broken_debug_guard(self):
        result = self.pair("overflow", {"exits::add": {"ensures": "true", "witness": [255]}},
                           refute=True)
        for summary in result["profiles"].values():
            self.assertEqual(summary["status"], "violated", summary)
            self.assertEqual(summary["claims"]["exits::add"]["witness"], [255])
        self.source.write_text(self.source.read_text().replace("x != 255", "x != 254"))
        result = self.pair("mutated", {"exits::guard": {**GUARD, "witness": [254]}})
        self.assertFalse(result["passed"])
        self.assertEqual(result["profiles"]["dev"]["status"], "unproved")
        self.assertEqual(result["profiles"]["release"]["status"], "checked")

    def test_replay_rejects_swaps_changed_cfg_and_missing_release(self):
        self.pair("first")
        replay = self.pair("second")
        first = self.root / "first"
        validate_profiles(first, replay=replay)
        dev, release = first / "dev", first / "release"
        for name in ("report.json", "new.log", "proved.log", "spec.json", "manifest.json"):
            target = release / name
            before = target.read_bytes()
            target.write_bytes((dev / name).read_bytes())
            with self.subTest(name=name), self.assertRaises(ValueError):
                validate_profiles(first, replay=replay)
            target.write_bytes(before)
        release.rename(first / "omitted")
        with self.assertRaisesRegex(ValueError, "incomplete profile evidence"):
            validate_profiles(first, replay=replay)
        (first / "omitted").rename(release)
        with self.manifest.open("a") as stream:
            stream.write('\n[features]\ndefault=["extra"]\nextra=[]\n')
        changed = self.pair("changed")
        self.assertTrue(changed["passed"])
        with self.assertRaisesRegex(ValueError, "differs"):
            validate_profiles(first, replay=changed)
