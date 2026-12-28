"""Rebuild, change and replay compiler-selected row and adapter copies."""

from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.coverage import PINNED_NIGHTLY, inventory_workspace
from cpp_contracts.rust_frontend.specialization import RustExtractionError, specialization_plan
from cpp_contracts.verification.specialization import RULES, _generate, verify_specializations
from cpp_contracts.verification.trace import TransferFailure
from cpp_contracts.verification.transfer import certificate_digest, check_certificate
from tests.test_rust_source_proofs import ROOT, TOOLS

SOURCE = """
pub trait Row: Copy { fn value(self) -> u8; }
#[derive(Clone,Copy)] pub struct First(pub u8);
#[derive(Clone,Copy)] pub struct Second(pub u8);
impl Row for First { fn value(self) -> u8 { self.0 } }
impl Row for Second { fn value(self) -> u8 { self.0 + 1 } }
#[inline(never)]
pub fn read<T: Row>(value: T) -> u8 { value.value() }
#[inline(never)]
pub fn first(x: u8) -> u8 { read(First(x)) }
#[inline(never)]
pub fn second(x: u8) -> u8 { read(Second(x)) }
#[inline(never)]
pub fn make(x: String) -> Box<dyn FnOnce(u8) -> u8> { Box::new(move |i| x.len() as u8 + i) }
pub fn wrap() -> Box<dyn FnOnce(u8) -> u8> { Box::new(first) }
pub fn fptr(f:fn(u8)->u8) -> Box<dyn FnOnce(u8) -> u8> { Box::new(f) }
"""


def capture(source):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "Cargo.toml").write_text('[package]\nname="demo"\nversion="0.1.0"\nedition="2021"\n')
        (root / "src").mkdir()
        (root / "src/lib.rs").write_text(source)
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"], cwd=root, check=True)
        return inventory_workspace(root / "Cargo.toml", packages=["demo"])["profiles"]


def lookup(profile, name):
    key, = [k for k, row in profile["definitions"].items() if row["name"] == "demo::" + name]
    return key


class SpecializationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.profiles = capture(SOURCE)

    def test_distinct_substitutions_and_pointer_boundary(self):
        for profile in self.profiles:
            plan = specialization_plan(profile)
            generic = plan["generics"][lookup(profile, "read")]
            self.assertEqual(len(generic["copies"]), 2)
            copies = [plan["copies"][key] for key in generic["copies"]]
            self.assertEqual(len({c["substitution"] for c in copies}), 2)
            self.assertEqual(len({tuple(c["signature"]) for c in copies}), 2)
            self.assertTrue(all(c["bounds"] and c["rule"] == "specialize" for c in copies))
            self.assertEqual({profile["instances"][caller]["name"] for c in copies for caller in c["callers"]
                              if caller in profile["instances"]}, {"demo::first", "demo::second"})
            self.assertTrue(any(s["kind"] == "pointer" and "open" in s for s in plan["shims"].values()))
            self.assertTrue(any(s["kind"] == "pointer" and "rule" in s for s in plan["shims"].values()))

    def test_rebuild_each_change_invalidates_callers(self):
        for before, after, caller in (
            ("T: Row>", "T: Row + Sync>", "first"),
            ("read(First(x))", "read(Second(x))", "first"),
            ("Box::new(first)", "Box::new(second)", "wrap"),
        ):
            changed = capture(SOURCE.replace(before, after))
            for original, rebuilt in zip(self.profiles, changed, strict=True):
                with self.subTest(change=after, profile=original["id"]):
                    prior = specialization_plan(original)
                    current = specialization_plan(rebuilt)
                    key = lookup(original, "read")
                    if "Sync" in after:
                        self.assertNotEqual(prior["generics"][key]["parameters"]["schema"],
                                            current["generics"][key]["parameters"]["schema"])
                    else:
                        owner, = [k for k, row in original["instances"].items()
                                  if row["definition"] == lookup(original, caller)]
                        self.assertNotEqual(original["instances"][owner]["uses"], rebuilt["instances"][owner]["uses"])
                    with self.assertRaisesRegex(RustExtractionError, "including callers"):
                        specialization_plan(rebuilt, expected=prior)

    def test_bad_copy_signature_predicate_and_shim(self):
        for original in self.profiles:
            plan = specialization_plan(original)
            key = plan["generics"][lookup(original, "read")]["copies"][0]
            shim = next(k for k, row in plan["shims"].items() if row.get("emitted"))
            for owner, path, replacement, reason in (
                (key, ("instantiable",), False, "unsatisfied substitution"),
                (key, ("signature", "mir", 0), "changed", "different declaration"),
                (key, ("selected", "args"), "[]", "wrong specialization"),
                (shim, ("call", "actual", "symbol"), "wrong", "wrong shim target"),
                (shim, ("call", "cleanup"), "skip", "wrong shim cleanup"),
                (shim, ("call", "positions", 0), 2, "wrong shim arguments"),
            ):
                changed = deepcopy(original)
                value = changed["instances"][owner]["specialization"]
                for field in path[:-1]:
                    value = value[field]
                value[path[-1]] = replacement
                with self.assertRaisesRegex(RustExtractionError, reason):
                    specialization_plan(changed)

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_both_kernels_and_false_forwarding(self):
        with tempfile.TemporaryDirectory() as folder:
            output = Path(folder)
            for profile in self.profiles:
                root = output / profile["id"]
                report = verify_specializations(profile, ROOT / "environment/toolchain.lock.json", root, TOOLS)
                self.assertEqual(set(report["kernels"]), {"new", "proved"})
                certificate_digest(root, report, "specialization")

            source = _generate(specialization_plan(self.profiles[0]), "bad")
            for label, before, after in (
                ("args", "gather env (push 0 (push 1 empty))", "gather env (push 1 (push 0 empty))"),
                ("double", "finish release false unwind ≡ dropped abort",
                 "finish release false unwind ≡ dropped unwind"),
            ):
                root = output / label
                root.mkdir()
                (root / "spec.json").write_text("{}")
                self.assertIn(before, source)
                with self.assertRaises(TransferFailure) as failure:
                    check_certificate({"kernels": {}}, root, TOOLS, "bad", source.replace(before, after),
                                      project="specialization", modules=[RULES])
                self.assertEqual(failure.exception.stage, "elaboration")
                self.assertIn("TypeMismatch", (root / "antt.log").read_text())
