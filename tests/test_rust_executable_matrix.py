"""The two production-profile enum shapes and the boundary of the loaded entry claim."""

from copy import deepcopy
import json
import os
import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend import coverage, linked_tag
from cpp_contracts.shared import scalar
from cpp_contracts.verification import loaded_tag, trace, transfer
from tests.test_rust_llvm import PROOFS
from tests.test_rust_preservation import Fixture, TOOLS

NAME = "machine_widths::Mode::selected"
BODY = "pub fn selected(&self) -> bool { matches!(self, Mode::Send | Mode::Receive) }"
OBSERVER = "machine_widths::cleanup"
FIXTURE = """
pub fn cleanup(x: &mut u8) { *x = 0; }
pub fn unobserved(x: &mut u8) { *x = 0; }
#[repr(u16)]
pub enum Mode { Idle, Busy, A, B, C, D, E, F, Send, Receive, Cancel }
impl Mode {
    #[cpp_contracts_macros::contract(ensures(result == (self.tag == 8 || self.tag == 9)))]
    """ + BODY + """
}
"""


class Predicate(Fixture):
    def setUp(self):
        super().setUp()
        self.source.write_text(FIXTURE)
        subprocess.run(["cargo", "+" + coverage.PINNED_NIGHTLY, "generate-lockfile"], cwd=self.root, check=True)
        self.records = {}
        with patch.dict(os.environ, CARGO_PROFILE_DEV_DEBUG="0"):
            inventory = coverage._inventory(
                self.manifest, ["machine_widths"], [], False, False, ("dev", "release"),
                scalar_roots=[NAME], cleanup_observers=[OBSERVER], link=self._observe,
                incremental=True, prime_incremental=False)
        self.dev, self.release = inventory["profiles"]

    def test_loaded_selection_retains_cleanup_observations(self):
        for profile in (self.dev, self.release):
            rows = {row["name"]: row for row in profile["definitions"].values()}
            self.assertTrue(rows[OBSERVER]["cleanup_effects"]["blocks"])
            self.assertIsNone(rows["machine_widths::unobserved"]["cleanup_effects"])
            self.assertIn(NAME, rows)

    def _observe(self, profile, target):
        self.records[profile["id"]] = linked_tag.provider(profile, NAME, target)

    def spec(self, profile, *, corrupt=False):
        *_, unit, _ = linked_tag.predicate(profile, NAME)
        code = bytearray.fromhex(self.records[profile["id"]]["text"])
        if corrupt:
            code[9] ^= 1  # Change the unsigned threshold or the comparison value.
        return dict(unit=unit, source=loaded_tag._source(unit, BODY),
                    loaded=dict(expression=linked_tag.decode(code, profile["id"])))

    def test_profile_copy_branch_and_source(self):
        self.assertNotEqual(self.spec(self.dev)["loaded"], self.spec(self.release)["loaded"])
        code = bytearray.fromhex(self.records["dev"]["text"])
        with self.assertRaisesRegex(ValueError, "release predicate"):
            linked_tag.decode(code, "release")
        code[11] -= 1
        with self.assertRaisesRegex(ValueError, "dev predicate"):
            linked_tag.decode(code, "dev")
        key, instance, _, unit, _ = linked_tag.predicate(self.dev, NAME)
        with self.assertRaisesRegex(ValueError, "different enum"):
            loaded_tag._source(unit, BODY.replace("Mode::Send", "Mode::Cancel"))
        for mutation in ("missing", "renamed", "call"):
            bad = deepcopy(self.dev)
            if mutation == "missing":
                del bad["instances"][instance]
            elif mutation == "renamed":
                bad["definitions"][key]["name"] += "2"
            else:
                bad["instances"][instance]["uses"].append(instance)
            with self.subTest(mutation), self.assertRaises(ValueError):
                linked_tag.predicate(bad, NAME)

    @unittest.skipUnless(PROOFS, "requires both AnTT kernels")
    def test_valid_tags_and_wrong_immediates(self):
        for profile in (self.dev, self.release):
            for corrupt in (False, True):
                spec = self.spec(profile, corrupt=corrupt)
                self.assertEqual(spec["source"]["tags"], list(range(11)))
                folder = self.root / (profile["id"] + str(corrupt))
                folder.mkdir()
                (folder / "spec.json").write_text(json.dumps(spec))
                report = dict(kernels={})

                def check():
                    transfer.check_certificate(report, folder, TOOLS, "test", loaded_tag._certificate(spec, "test"),
                                               project=loaded_tag.PROJECT, modules=[scalar.SCALAR_ANTT_PATH])

                if corrupt:
                    with self.assertRaises(trace.TransferFailure):
                        check()
                    self.assertIn("variant", (folder / "antt.log").read_text())
                else:
                    check()
                    self.assertEqual(report["kernels"].keys(), {"new", "proved"})
