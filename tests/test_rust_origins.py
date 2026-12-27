"""Provider identity, recursive expansions and generated return equations."""

from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.coverage import PINNED_NIGHTLY, RustExtractionError, inventory_workspace
from cpp_contracts.rust_frontend.origins import origin_plan
from cpp_contracts.verification.origins import _generate, verify_origins
from cpp_contracts.verification.trace import TransferFailure
from cpp_contracts.verification.transfer import certificate_digest, check_certificate
from tests.test_rust_source_proofs import ROOT, TOOLS

SOURCE = """
use first::Check;
pub trait Mark { fn value(&self) -> bool; }
#[derive(Check)]
pub struct Sample { pub n: u8 }
pub struct Other { pub n: u8 }
pub use Sample as Name;
#[derive(Default)] pub enum Choice { #[default] A, B }
macro_rules! generate {
    (end) => { impl Mark for (u8,) { fn value(&self) -> bool { 2 - 1 == 0 } } };
    ($i:ident, $($rest:tt)*) => { generate!($($rest)*); }
}
generate!(a, b, c, end);
"""

DERIVE = """
extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro_derive(Check)]
pub fn derive_check(_: TokenStream) -> TokenStream {
    "impl Mark for Sample { fn value(&self) -> bool { true } }".parse().unwrap()
}
"""

ALIASES = {"TypeNS:api::Name": ("api::Sample", "Struct")}
PROVIDERS = {'Macro(Derive, "Check")': 'first::derive_check'}
EMPTY = "api::<(u8,) as Mark>::value"
DEFAULT = "api::<Choice as std::default::Default>::default"
LAWS = {
    EMPTY: dict(kind="empty", arity=1, macro='Macro(Bang, "generate")', chain=["api::generate"] * 4),
    DEFAULT: dict(kind="variant", enum="api::Choice", variant="A", macro='Macro(Derive, "Default")'),
}


def plan(profile):
    return origin_plan(profile, ALIASES, LAWS, contracts={}, providers=PROVIDERS)


class OriginTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.root = Path(work.name)
        (cls.root / "Cargo.toml").write_text(
            '[workspace]\nmembers=["api","first","second"]\nresolver="2"\n')
        for package in ("first", "second", "api"):
            path = cls.root / package
            (path / "src").mkdir(parents=True)
            config = ('[dependencies]\nfirst={path="../first"}\nsecond={path="../second"}\n'
                      if package == "api" else '[lib]\nproc-macro=true\n')
            (path / "Cargo.toml").write_text(
                f'[package]\nname="{package}"\nversion="0.1.0"\nedition="2021"\n{config}')
            (path / "src/lib.rs").write_text(SOURCE if package == "api" else DERIVE)
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"],
                       cwd=cls.root, check=True)
        cls.profiles = cls.capture(SOURCE)

    @classmethod
    def capture(cls, source):
        (cls.root / "api/src/lib.rs").write_text(source)
        return inventory_workspace(cls.root / "Cargo.toml", packages=["api", "first", "second"])["profiles"]

    def test_recursive_frames_and_provider_obligations(self):
        for profile in self.profiles:
            result = plan(profile)
            sample, = [c for c in result["expansions"].values() if "Sample as" in c["name"]]
            frame = result["sites"][sample["stack"][0]]
            self.assertEqual(result["macros"][frame["macro"]]["name"], "first::derive_check")
            self.assertEqual(len(result["methods"]), 2)
            self.assertEqual(len(result["aliases"]), 1)
            self.assertEqual(set(result["expansions"]),
                             {k for k, row in profile["definitions"].items() if row["expansion"]})

    def test_recompile_after_derive_input_provider_alias_and_body_edits(self):
        before = [plan(p) for p in self.profiles]
        for index, profile in enumerate(self.capture(SOURCE.replace("Sample { pub n: u8", "Sample { pub n: u16"))):
            with self.assertRaisesRegex(RustExtractionError, "provider plan differs from replay"):
                origin_plan(profile, ALIASES, LAWS, contracts={}, providers=PROVIDERS, expected=before[index])
        for change, reason in (
            (SOURCE.replace("first::Check", "second::Check"), "wrong macro provider"),
            (SOURCE.replace("Sample as Name", "Other as Name"), "wrong public target"),
            (SOURCE.replace("#[default] A, B", "A, #[default] B"), "wrong generated variant"),
            (SOURCE.replace("2 - 1", "2 - 2"), "wrong generated comparison"),
            (SOURCE.replace("2 - 1", "2 - 3"), "negative intermediate"),
        ):
            for profile in self.capture(change):
                with self.assertRaisesRegex(RustExtractionError, reason):
                    plan(profile)

    def test_omissions(self):
        for original in self.profiles:
            profile = deepcopy(original)
            row, = [r for r in profile["definitions"].values() if r["name"] == EMPTY]
            row["expansion"].pop()
            with self.assertRaisesRegex(RustExtractionError, "wrong provider chain"):
                plan(profile)
            row["expansion"].clear()
            with self.assertRaisesRegex(RustExtractionError, "omitted expansion"):
                plan(profile)
            profile["reexports"].clear()
            with self.assertRaisesRegex(RustExtractionError, "missing public alias"):
                plan(profile)

    @unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
    def test_kernels_reject_different_target_and_false_comparison(self):
        with tempfile.TemporaryDirectory() as directory:
            for profile in self.profiles:
                root = Path(directory) / profile["id"]
                result = verify_origins(profile, ALIASES, LAWS, ROOT / "environment/toolchain.lock.json",
                                        root, TOOLS, contracts={}, providers=PROVIDERS)
                certificate_digest(root, result, "origins")
            for mutation in ("alias", "empty"):
                changed = plan(self.profiles[0])
                if mutation == "alias":
                    key, = changed["aliases"]
                    changed["aliases"][key]["target"] = "1-2"
                else:
                    key, = [k for k, v in changed["methods"].items() if v["name"] == EMPTY]
                    changed["methods"][key]["proof"]["arity"] = 0
                source, names = _generate(changed, "negative")
                root = Path(directory) / mutation
                root.mkdir()
                (root / "spec.json").write_text("{}")
                with self.assertRaises(TransferFailure) as error:
                    check_certificate({"kernels": {}}, root, TOOLS, "negative", source, project="origins", modules=[])
                self.assertEqual(error.exception.stage, "elaboration")
                log = (root / "antt.log").read_text()
                self.assertIn("TypeMismatch", log)
                self.assertIn(names[key].split(".")[-1], log)
