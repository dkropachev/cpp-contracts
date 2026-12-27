"""Independent compilation and proof checks with identical cold and warm compiler flags."""

from copy import deepcopy
import os
from pathlib import Path
import shutil
import unittest
from unittest.mock import patch

from cpp_contracts.coverage_gate import evaluate_coverage_gate
from cpp_contracts.verification import replay, transfer
from tests import test_rust_nested
from tests.test_rust_profiles import LAWS, LOCK, Profiles, TOOLS


class DependencyTests(unittest.TestCase):
    def test_invalidation_follows_old_and_new_edges_through_cycles(self):
        node = replay._node
        previous = {
            "macro": node(1), "helper": node(2, ["macro", "caller"]),
            "caller": node(3, ["helper"]), "client": node(4, ["caller"]),
            "other": node(5),
        }
        for kind in ("edit", "remove"):
            current = deepcopy(previous)
            if kind == "remove":
                del current["macro"]
                current["helper"]["depends"].remove("macro")
            else:
                current["macro"] = node(9)
            with self.subTest(kind=kind):
                self.assertEqual(replay.invalidated(previous, current)["affected"],
                                 ["caller", "client", "helper", "macro"])
        del current["helper"]
        with self.assertRaisesRegex(ValueError, "missing dependency"):
            replay.invalidated(previous, current)

    def test_same_counts_do_not_justify_swapping_a_dependency(self):
        manifest = {"profile": {
            "edges": 1, "reachable_nodes": 2, "reachable_boundaries": 1,
            "definitions": {"root": {"uses": ["helper"]}}, "instances": {},
        }, "incremental": True}
        before = replay._coverage(manifest)
        manifest["profile"]["definitions"]["root"]["uses"] = ["replacement"]
        after = replay._coverage(manifest)
        self.assertNotEqual(before.pop("manifest"), after.pop("manifest"))
        self.assertEqual(before, after)


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class Replay(Profiles):
    def retain(self, name, source):
        if base := os.environ.get("CPP_CONTRACTS_REPLAY_ARTIFACTS"):
            destination = Path(base) / self._testMethodName / name
            shutil.copytree(self.root / name, destination / "evidence",
                            ignore=shutil.ignore_patterns("proof-cache"))
            shutil.copytree(source / "src", destination / "src")
            for path in ("Cargo.toml", "Cargo.lock"):
                shutil.copyfile(source / path, destination / path)

    def check(self, name, retained=None, contracts=LAWS, **options):
        out = replay.verify_replay(self.manifest, LOCK, self.root / name, TOOLS,
                                   packages=["exits"], contracts=contracts, retained=retained, **options)
        self.retain(name, self.root)
        self.assertEqual(out["whole_driver"], "unproved")
        self.assertEqual(out, replay._read(self.root / name / "replay.json"))
        return out

    def test_noop_relocation_tampering_and_omitted_dependency(self):
        cold = self.check("empty")
        self.assertTrue(cold["passed"], cold.get("reason", cold.get("outcomes")))
        self.source.write_bytes(self.source.read_bytes())
        retained = self.root / "moved"
        (self.root / "empty").rename(retained)
        warm = self.check("primed", retained)
        self.assertTrue(warm["equivalent"], warm.get("reason", warm.get("changes")))
        self.assertEqual(warm["evidence"], cold["evidence"])
        self.assertEqual(warm["changes"]["affected"], [])
        coverage = replay.workspace_coverage(self.root / "primed")
        gate = evaluate_coverage_gate(coverage_manifest=coverage, require_clean_equivalence=True)
        self.assertNotEqual(gate["status"], "passed")
        self.assertEqual(gate["overall_verdict"], "unproved")
        self.assertEqual(warm["cost"]["worker_concurrency"], 1)
        self.assertGreater(warm["cost"]["child_peak_kib"], 0)
        compared = replay.compare_coverage(retained / "profiles", self.root / "primed/profiles")
        self.assertTrue(all(row["identical"] for row in compared.values()))
        for claim in warm["evidence"]["claims"]["dev"].values():
            self.assertEqual(claim["source_correspondence"], "replayed")
            self.assertEqual(claim["model_validity"], "checked")
        for mutation in ("edge", "authority", "verdict"):
            bad = deepcopy(cold)
            if mutation == "edge":
                bad["evidence"]["nodes"]["release/obligations"]["depends"].remove("libraries")
            elif mutation == "authority":
                bad["whole_driver"] = "proved"
            else:
                bad["passed"] = False
            replay._write(retained / "replay.json", bad)
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "inconsistent"):
                replay._recheck(retained, ())
        replay._write(retained / "replay.json", cold)
        link = retained / "outside"
        link.symlink_to(self.source)
        with self.assertRaisesRegex(ValueError, "link"):
            replay._recheck(retained, ())
        link.unlink()
        for name in ("dev/new.log", "release/proved.log", "dev/spec.json",
                     "dev/manifest.json", "release/src/Lib.antt"):
            file = retained / "profiles" / name
            original = file.read_bytes()
            file.write_bytes(original + b"changed")
            with self.subTest(file=name), self.assertRaisesRegex(ValueError, "altered replay"):
                replay._recheck(retained, ())
            file.write_bytes(original)
        # A recomputed file digest cannot make a dev receipt cover release.
        log = retained / "profiles/release/new.log"
        log.write_bytes((retained / "profiles/dev/new.log").read_bytes())
        release = log.parent / "report.json"
        report = replay._read(release)
        report["kernels"]["new"]["log_sha256"] = replay.file_hash(log)
        replay._write(release, report)
        replay._write(retained / "replay.json", dict(cold, files=replay._files(retained)))
        with self.assertRaisesRegex(ValueError, "substituted new"):
            replay._recheck(retained, ())
        (retained / "profiles/release/manifest.json").unlink()
        stale = self.check("omission", retained)
        self.assertFalse(stale["passed"])
        self.assertFalse(stale["equivalent"])
        self.assertIn("missing", stale["reason"])

    def test_private_helper_and_macro_invalidate_selected_proofs(self):
        self.source.write_text(self.source.read_text() + """
fn private_add(x: u8) -> u8 { x + 1 }
macro_rules! expand { () => { 3 } }
pub fn extra() -> u8 { private_add(expand!()) }
""")
        self.assertTrue(self.check("initial")["passed"])
        before = self.source.read_text()
        for name, changed in (("helper", before.replace("{ x + 1 }", "{ x + 2 }")),
                              ("macro", before.replace("=> { 3 }", "=> { 4 }"))):
            self.assertNotEqual(before, changed)
            self.source.write_text(changed)
            result = self.check(name, self.root / "initial")
            self.assertFalse(result["equivalent"])
            self.assertEqual(set(result["outcomes"].values()), {"checked"})
            self.assertIn("release/claim/exits::guard", result["changes"]["affected"])

    def test_feature_contract_toolchain_and_missing_claim(self):
        with self.manifest.open("a") as stream:
            stream.write("\n[features]\nextra=[]\n")
        self.assertTrue(self.check("plain")["passed"])
        retained = self.root / "plain"
        feature = self.check("feat", retained, features=["extra"])
        self.assertFalse(feature["passed"])
        self.assertIn("release/coverage", feature["changes"]["changed"])
        weaker = {"ensures": "true", "requires": "arg1 < 255"}
        law = self.check("law", retained, contracts={**LAWS, "exits::guard": weaker})
        self.assertFalse(law["equivalent"])
        self.assertIn("dev/claim/exits::guard", law["changes"]["affected"])
        lock = self.root / "lock.json"
        lock.write_bytes(LOCK.read_bytes() + b" ")
        tool = replay.verify_replay(self.manifest, lock, self.root / "tool", TOOLS,
                                    packages=["exits"], contracts=LAWS, retained=retained)
        self.assertFalse(tool["passed"])
        self.assertIn("toolchain_lock", tool["changes"]["changed"])
        missing = self.check("missing", retained, contracts={**LAWS, "exits::absent": {"ensures": "true"}})
        self.assertFalse(missing["passed"])
        self.assertEqual(missing["status"], "unproved")
        self.assertNotIn("evidence", missing)

    def test_declared_environment_and_library_inputs(self):
        lib = self.root / "summary"
        lib.write_text("normal return")
        options = dict(summaries={"external": lib}, environment=["BUILD_PREMISE"])
        with patch.dict(os.environ, {"BUILD_PREMISE": "first"}):
            self.assertTrue(self.check("first", **options)["passed"])
            lib.write_text("may fail")
            os.environ["BUILD_PREMISE"] = "second"
            result = self.check("changed", self.root / "first", **options)
        self.assertFalse(result["equivalent"])
        self.assertEqual(result["changes"]["changed"], ["environment", "libraries"])
        self.assertIn("dev/certificate", result["changes"]["affected"])

    def test_counterexample_replay_is_never_positive(self):
        options = dict(contracts={"exits::add": {"ensures": "true", "witness": [255]}}, refute=True)
        cold = self.check("negative", **options)
        warm = self.check("witness", self.root / "negative", **options)
        self.assertTrue(warm["equivalent"], warm.get("reason"))
        for report in (cold, warm):
            self.assertFalse(report["passed"])
            self.assertEqual(report["status"], "violated")
            self.assertEqual(report["evidence"]["claims"]["dev"]["exits::add"]["witness"], [255])

    def test_late_source_mutation_invalidates_finished_certificates(self):
        verify = replay.profiles.verify_profiles

        def change_source(*args, **kwargs):
            pair = verify(*args, **kwargs)
            self.source.write_text(self.source.read_text().replace("x + 1", "x + 2"))
            return pair

        with patch.object(replay.profiles, "verify_profiles", change_source):
            result = self.check("late")
        self.assertEqual(set(result["outcomes"].values()), {"checked"})
        self.assertFalse(result["passed"])
        self.assertIn("workspace input changed", result["reason"])

    def test_kernel_failure_cannot_use_cache(self):
        self.assertTrue(self.check("ok")["passed"])
        invoke = transfer.invoke

        def fail(arguments, *args, **kwargs):
            if "proved" in arguments:
                return {"status": "tool-error"}
            return invoke(arguments, *args, **kwargs)

        with patch.object(transfer, "invoke", fail):
            result = self.check("failed", self.root / "ok")
        self.assertEqual(result["status"], "tool-error")
        self.assertFalse(result["passed"])
        self.assertNotIn("evidence", result)

    def test_nested_progress_preserves_fairness_and_omission_witnesses(self):
        fixture = test_rust_nested.CompositionTests()
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        fixture.source.write_text(fixture.source.read_text() + "\npub fn add(x: u8) -> u8 { x + 1 }\n")
        fixture.extract()  # Produce the fixture lock before the first locked build.
        premise = "A live waiter is eventually polled."

        def derive(manifest):
            self.assertEqual(manifest, fixture.manifest)
            spec, *rest = fixture.derive()
            key = next(k for k in spec["premises"] if k.endswith("scheduler"))
            spec["premises"][key]["statement"] = premise
            return spec, *rest

        def run(name, old=None):
            result = replay.verify_replay(fixture.manifest, LOCK, self.root / name, TOOLS,
                                           packages=["machine_widths"], progress={"request": (derive, ())},
                                           contracts={"machine_widths::add": LAWS["exits::add"]}, retained=old)
            self.retain(name, fixture.root)
            return result

        cold = run("baseline")
        self.assertTrue(cold["passed"], cold.get("reason", cold.get("outcomes")))
        warm = run("warm", self.root / "baseline")
        self.assertTrue(warm["equivalent"], warm.get("reason", warm.get("changes")))
        self.assertEqual(warm["status"], "conditional")
        case = warm["evidence"]["progress"]["request"]
        self.assertEqual(case["profiles"], ["dev"])
        self.assertTrue(any(w["cycle"] for w in case["omitted"].values()))
        path = self.root / "warm/progress/request/spec.json"
        swapped = replay._read(path)
        source = next(iter(swapped["sources"].values()))
        source["profile"]["workspace_sources"] = "0" * 64
        replay._write(path, swapped)
        with self.assertRaisesRegex(ValueError, "outside the selected build"):
            replay._index(self.root / "warm", ["request"])
        premise = "Each registered waiter gets another poll after delivery."
        changed = run("different", self.root / "baseline")
        self.assertFalse(changed["equivalent"])
        self.assertIn("progress/request", changed["changes"]["affected"])

        # A lost wake yields a concrete fair cycle without a transfer theorem.
        fixture.source.write_text(fixture.source.read_text().replace("w.wake();", "drop(w);", 1))
        broken = run("lost")
        replayed = run("lost_again", self.root / "lost")
        self.assertTrue(replayed["equivalent"], replayed.get("reason", replayed.get("changes")))
        for report in (broken, replayed):
            self.assertEqual(report["status"], "violated")
            self.assertFalse(report["passed"])
            result = report["evidence"]["progress"]["request"]
            self.assertEqual(result["model_validity"], "diagnostic")
            self.assertTrue(result["counterexample"]["cycle"])
