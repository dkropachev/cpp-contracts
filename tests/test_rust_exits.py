"""Panic freedom and exact results are distinct from cleanup after a panic."""

from copy import deepcopy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from cpp_contracts.rust_frontend.exits import derive_exits
from cpp_contracts.verification.exits import verify_exits
from tests.test_rust_source_proofs import ROOT, TOOLS

LOCK = ROOT / "environment/toolchain.lock.json"
FIXTURE = ROOT / "tests/fixtures/exits"
SUCCESS = "kind == 0 && result == if arg1 == 0 { 10 } else { 20 }"
DECODE = """if arg2 == 0 { kind == 1 && result == 3 } else {
    if failed0 || arg2 > 9223372036854775807 { kind == 1 && result == 1 } else {
        if !arg3 { kind == 1 && result == 2 } else { OUTCOME }
    }
}"""
SAFE = {
    "exits::decode": {"requires": "arg1 < 2", "ensures": DECODE.replace("OUTCOME", SUCCESS)},
    "exits::add": {"requires": "arg1 < 255", "ensures": "result == arg1 + 1"},
    "exits::checked": {"requires": "arg1 < 255", "ensures": "result == arg1 + 1"},
    "exits::saturate": {"ensures": "result == if arg1 == 340282366920938463463374607431768211455 "
                                   "{ arg1 } else { arg1 + 1 }"},
    "exits::wrap": {"ensures": "result == arg1.wrapping_sub(1)"},
    "exits::widen": {"ensures": "result == arg1"},
    "exits::divide": {"ensures": "result == if arg2 == 0 { 0 } else { arg1 / arg2 }"},
    "exits::lookup": {"ensures": "result == if arg1 == 0 { 10 } else { if arg1 == 1 {20} else {0} }"},
}


def cleanup(panic):
    tag = 2 if panic == "unwind" else 3
    outcome = f"if arg1 >= 2 {{ kind == {tag} }} else {{ {SUCCESS} }}"
    return {
        "exits::decode": {"mode": "cleanup", "ensures": DECODE.replace("OUTCOME", outcome)},
        "exits::boxed": {"mode": "cleanup",
                         "ensures": "if failed0 {kind == 3} else {kind == 0 && result == arg1}"},
    }


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "src/lib.rs"
        self.manifest = self.root / "Cargo.toml"
        shutil.copytree(FIXTURE, self.root, dirs_exist_ok=True, ignore=shutil.ignore_patterns("target"))

    def derive(self, contracts=SAFE, **options):
        return derive_exits(self.manifest, package="exits", contracts=contracts,
                            target_dir=self.root / "target", **options)

    def verify(self, output, contracts=SAFE, **options):
        return verify_exits(self.manifest, LOCK, self.root / output, TOOLS, package="exits",
                            contracts=contracts, target_dir=self.root / "target", **options)


class ExitTests(Fixture):
    def test_profiles_and_strategy(self):
        for profile in ("dev", "release"):
            spec = self.derive(profile=profile)
            self.assertEqual(spec["profile"]["overflow_checks"], profile == "dev")
            claims = spec["claims"]
            self.assertEqual(claims["exits::add"]["program"][-1],
                             ("finish", 2, ("literal", 0)) if profile == "dev" else "invalid")
            decode = claims["exits::decode"]
            self.assertTrue(decode["graph"]["unwinds"])
            self.assertEqual(decode["inputs"], ["arg1", "arg2", "arg3", "failed0"])
            drops = [b for b in decode["graph"]["blocks"] if b["cleanup"] and b["kind"] == "drop"]
            self.assertEqual(len(drops), 2)
            abort = self.derive(cleanup("abort"), profile=profile, panic="abort")
            claim = abort["claims"]["exits::decode"]
            self.assertFalse(claim["graph"]["unwinds"])
            self.assertIn("abort", str(claim["program"]))

    def test_replay_requires_exact_graph_contract_and_source(self):
        spec = self.derive()
        stale = deepcopy(spec)
        blocks = stale["claims"]["exits::decode"]["graph"]["blocks"]
        next(b for b in blocks if b["cleanup"] and b["kind"] == "drop")["normal"] = 0
        self.assertEqual(self.verify("stale", expected=stale)["stage"], "correspondence")
        changed = {**SAFE, "exits::lookup": {"ensures": "true"}}
        self.assertEqual(self.verify("changed", changed, expected=spec)["stage"], "correspondence")
        self.source.write_text(self.source.read_text().replace("prefix.push(7)", "prefix.push(8)"))
        self.assertEqual(self.verify("body", expected=spec)["stage"], "correspondence")

    def test_malformed_laws_have_durable_reports(self):
        for i, contract in enumerate(([], {"exits::add": []}, {"exits::add": {"ensures": ["true"]}},
                                      {"exits::add": {"requires": [], "ensures": "true"}},
                                      {"exits::add": {"ensures": "true", "witness": "0"}})):
            result = self.verify(str(i), contract)
            self.assertEqual(result["status"], "unsupported")
            self.assertEqual(json.loads((self.root / str(i) / "report.json").read_text()), result)

    def test_selection_and_tool_failures_are_distinct(self):
        result = self.verify("profile", profile="missing")
        self.assertEqual(result["status"], "unsupported")
        self.source.write_text("pub fn incomplete(")
        result = self.verify("build")
        self.assertEqual(result["status"], "tool-error")
        self.assertEqual(json.loads((self.root / "build/report.json").read_text()), result)

    def test_growth_without_reservation_is_unsupported(self):
        self.source.write_text(self.source.read_text() + """
pub fn growth() -> u8 {
    let mut bytes = Vec::<u8>::new();
    bytes.push(7);
    0
}
""")
        for refute in (False, True):
            result = self.verify(str(refute), {"exits::growth": {"ensures": "true", "mode": "cleanup"}},
                                 refute=refute)
            self.assertEqual(result["status"], "unsupported")
            self.assertIn("growth", result["reason"])

    def test_fail_closed(self):
        self.source.write_text(self.source.read_text() + """
pub fn opaque(x: u8) -> u8 { add(x) }
pub fn foreign(x: u8) -> u8 { unsafe { std::ptr::read(&x) } }
""")
        for name in ("opaque", "foreign", "missing"):
            result = self.verify(name, {"exits::" + name: {"ensures": "result == arg1"}})
            self.assertEqual(result["status"], "unsupported")
            self.assertFalse(result["passed"])
        with self.assertRaises(ValueError):
            self.derive({})
        with self.assertRaisesRegex(ValueError, "bit patterns"):
            self.derive({"exits::checked": {"ensures": "true", "witness": [256]}})


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class ExitKernelTests(Fixture):
    def test_safety_cleanup_and_replay(self):
        for profile in ("dev", "release"):
            spec = self.derive(profile=profile)
            result = self.verify(profile, profile=profile, expected=spec)
            self.assertTrue(result["passed"], result.get("reason"))
            self.assertEqual(result["source_correspondence"], "replayed")
            self.assertEqual(set(result["kernels"]), {"new", "proved"})
            self.assertEqual(set(result["claims"]), set(SAFE))
            panic = "unwind" if profile == "dev" else "abort"
            result = self.verify(panic, cleanup(panic), profile=profile, panic=panic)
            self.assertTrue(result["passed"], result.get("reason"))
            self.assertEqual(result["claims"]["exits::decode"]["mode"], "cleanup")
        vacuous = {"exits::add": {"requires": "arg1 < 0", "ensures": "true"}}
        self.assertEqual(self.verify("empty", vacuous)["stage"], "elaboration")

    def test_dynamic_growth_cannot_prove_or_refute_an_exit(self):
        self.source.write_text(self.source.read_text().replace("prefix.push(7);", "prefix.push(7); prefix.push(8);"))
        # A reservation for one byte does not guarantee room for a second.
        laws = {"exits::decode": {"ensures": "true", "mode": "cleanup", "witness": [0, 1, 1, 0]}}
        for refute in (False, True):
            result = self.verify(str(refute), laws, refute=refute)
            self.assertEqual(result["status"], "unproved")
            self.assertEqual(result["stage"], "elaboration")
            self.assertFalse(result["passed"])

    def test_concrete_violations(self):
        # Break implementations, retaining the original laws and witnesses.
        self.source.write_text(self.source.read_text()
                               .replace("index >= 2", "index > 2")
                               .replace("if d == 0", "if d == 1")
                               .replace("if !complete", "std::mem::forget(_suffix); if !complete")
                               .replace("x.saturating_add", "x.wrapping_add")
                               .replace("x as i128", "x as u8 as i128")
                               .replace("x.wrapping_sub", "x.wrapping_add"))
        laws = {name: {**SAFE[name], "witness": witness} for name, witness in {
            "exits::lookup": [2], "exits::divide": [10, 0], "exits::decode": [0, 1, 0, 0],
            "exits::saturate": [2**128 - 1], "exits::widen": [128], "exits::wrap": [128],
        }.items()}
        for name in ("exits::checked", "exits::add"):
            laws[name] = {"ensures": "true", "witness": [255]}
        for profile in ("dev", "release"):
            result = self.verify(profile, laws, profile=profile, refute=True)
            self.assertEqual(result["status"], "violated", result.get("reason"))
            self.assertEqual(set(result["kernels"]), {"new", "proved"})
            self.assertFalse(result["passed"])
            self.assertEqual(result["claims"]["exits::decode"]["witness"], [0, 1, 0, 0])
            spec = json.loads((self.root / profile / "spec.json").read_text())
            self.assertIn("std::mem::forget", str(spec["claims"]["exits::decode"]["library"]))
        # Also require cleanup on the panic leg. Reaching the correct panic
        # with an outstanding token is not a valid unwinding execution.
        laws = {"exits::decode": {**cleanup("unwind")["exits::decode"], "witness": [2, 1, 1, 0]},
                "exits::boxed": {"ensures": "true", "witness": [0, 1]}}
        result = self.verify("unwind", laws, refute=True)
        self.assertEqual(result["status"], "violated", result.get("reason"))
