"""Replay concrete methods, including an implementation generated in a consumer."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from cpp_contracts.rust_frontend.dispatch import derive_dispatch
from cpp_contracts.verification.dispatch import verify_dispatch
from tests.test_rust_source_proofs import ROOT, TOOLS


LOCK = ROOT / "environment/toolchain.lock.json"
CHOOSE = "demo::Choose::choose"
LAW = {"requires": ["arg2 > 0"], "witness": [1], "ensures": ["result == arg2"]}
CONTRACTS = {CHOOSE: LAW, "demo::copy": {"ensures": ["result == arg1"]}}
DERIVE = """
extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro_derive(Choose)]
pub fn derive(_: TokenStream) -> TokenStream {
    "impl Choose for Generated {
        type Item = u8;
        fn choose(&self, x: u8) -> u8 { x }
    }".parse().unwrap()
}
"""
SOURCE = """
pub trait Choose {
    type Item;
    fn choose(&self, value: u8) -> u8 { value }
}
pub struct A;
impl A {
    #[inline]
    pub fn through_method(&self, x: u8) -> u8 { self.choose(x) }
}
impl Choose for A { type Item = u8; }
pub struct B;
impl Choose for B {
    type Item = u8;
    fn choose(&self, x: u8) -> u8 { if x == 0 { 1 } else { x } }
}
#[derive(generator::Choose)]
pub struct Generated;

#[inline(never)]
pub fn relay<T: Choose<Item = u8>>(obj: &T, x: u8) -> u8 { obj.choose(x) }
pub fn concrete(a: &A, b: &B, x: u8) -> u8 { relay(a, relay(b, x)) }

#[inline(never)]
pub fn copy<T: Copy>(x: T) -> T { x }
pub fn widths(x: u16, y: u8) -> (u16, u8) { (copy(x), copy(y)) }

pub fn dynamic(flag: bool, a: &A, g: &Generated, x: u8) -> u8 {
    let r: &dyn Choose<Item = u8> = if flag { a } else { g };
    r.choose(x)
}
pub fn callback(f: fn(u8) -> u8, x: u8) -> u8 { f(x) }
#[test]
fn exercise() {
    assert_eq!(concrete(&A, &B, 42), 42);
    assert_eq!(widths(1000, 10), (1000, 10));
    for flag in [false, true] {
        assert_eq!(dynamic(flag, &A, &Generated, 7), 7);
    }
}
"""
OPEN = """
pub fn open(r: &dyn Choose<Item = u8>, x: u8) -> u8 { r.choose(x) }
pub fn mixed(flag: bool, r: &dyn Choose<Item = u8>, b: &B, x: u8) -> u8 {
    let receiver: &dyn Choose<Item = u8> = if flag { b } else { r };
    receiver.choose(x)
}
"""


class Fixture(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.manifest = self.root / "Cargo.toml"
        self.manifest.write_text('[workspace]\nmembers=["demo", "generator"]\nresolver="2"\n')
        for package, settings, source in (
                ("generator", "[lib]\nproc-macro=true", DERIVE),
                ("demo", '[dependencies]\ngenerator={path="../generator"}', SOURCE)):
            path = self.root / package
            (path / "src").mkdir(parents=True)
            (path / "Cargo.toml").write_text(
                f'[package]\nname="{package}"\nversion="1.0.0"\nedition="2021"\n{settings}\n')
            (path / "src/lib.rs").write_text(source)
        self.source = self.root / "demo/src/lib.rs"
        self.generator = self.root / "generator/src/lib.rs"
        subprocess.run(["cargo", "+stable", "generate-lockfile", "--offline"], cwd=self.root, check=True)

    def derive(self, **options):
        return derive_dispatch(self.manifest, contracts=CONTRACTS, packages=["demo"], **options)

    def verify(self, name, contracts=CONTRACTS, **options):
        return verify_dispatch(self.manifest, LOCK, self.root / name, TOOLS,
                               contracts=contracts, packages=["demo"], **options)


class DispatchTests(Fixture):
    def test_concrete_targets_and_expansion(self):
        subprocess.run(["cargo", "+stable", "test", "--locked", "--offline"], cwd=self.root, check=True)
        spec = self.derive()
        self.assertFalse(spec["blockers"])
        self.assertTrue(any(item[-1] == "indirect" for item in spec["unexamined"]))
        for profile in ("dev", "release"):
            sites = [s for s in spec["sites"] if s["profile"] == profile]
            self.assertFalse([b for s in sites for b in s["blockers"]])
            self.assertTrue(any(s["caller_name"].endswith("::through_method") for s in sites))
            copies = [s["models"][0] for s in sites if s["call"]["name"] == "demo::copy"]
            self.assertEqual({m["result_type"]["bits"] for m in copies}, {8, 16})
            self.assertEqual(len({m["unit_fingerprint"] for m in copies}), 2)
            relays = [s for s in sites if s["caller_name"] == "demo::relay"]
            self.assertEqual({s["args"] for s in relays}, {"[A]", "[B]"})
            self.assertEqual({s["call"]["targets"][0]["selection"] for s in relays}, {"default", "override"})
            for s in relays:
                self.assertTrue(any("Choose" in bound for bound in s["bounds"]))
                self.assertEqual(s["call"]["associated_types"][0]["value"], "u8")
            dynamic, = [s for s in sites if s["call"]["kind"] == "vtable"]
            self.assertEqual({t["receiver"] for t in dynamic["call"]["targets"]}, {"A", "Generated"})
            self.assertGreaterEqual(dynamic["call"]["slot"], 3)
            generated, = [m for m in dynamic["models"] if "Generated" in m["qualified_name"]]
            self.assertIn("Derive", str(generated["source_receipt"]["expansion"]))

    def test_open_and_missing(self):
        self.source.write_text(SOURCE + OPEN)
        spec = self.derive()
        opened = [s for s in spec["sites"] if s["call"]["kind"] == "open"]
        self.assertEqual(len(opened), 4)
        self.assertTrue(all(s["blockers"] for s in opened))
        self.assertEqual(sorted(len(s["models"]) for s in opened), [0, 0, 1, 1])
        external = {s["id"]: {"provider": "app", "contract": LAW} for s in opened}
        conditional = self.derive(external=external)
        self.assertFalse(conditional["blockers"])
        self.assertFalse([b for s in conditional["sites"] for b in s["blockers"]])
        external[opened[0]["id"]]["contract"] = {"ensures": ["true"]}
        self.assertTrue(self.derive(external=external)["blockers"])
        self.assertEqual(self.verify("missing", {"demo::missing": LAW})["status"], "unsupported")
        self.assertEqual(self.verify("open")["status"], "unsupported")

    def test_unsupported_implementation_keeps_the_call_blocked(self):
        self.source.write_text(SOURCE + """
            pub struct Stateful(u8);
            impl Choose for Stateful {
                type Item = u8;
                fn choose(&self, _: u8) -> u8 { self.0 }
            }
            pub fn read(s: &Stateful) -> u8 { s.choose(42) }
        """)
        spec = self.derive()
        reads = [s for s in spec["sites"] if s["caller_name"] == "demo::read"]
        self.assertEqual(len(reads), 2)
        self.assertTrue(all(s["blockers"] for s in reads))
        self.assertEqual(self.verify("blocked")["status"], "unsupported")

    def test_imported_generic_cannot_hide_a_bad_override(self):
        self.manifest.write_text('[workspace]\nmembers=["api", "demo"]\nresolver="2"\n')
        api = self.root / "api"
        (api / "src").mkdir(parents=True)
        (api / "Cargo.toml").write_text('[package]\nname="api"\nversion="1.0.0"\nedition="2021"\n')
        (self.source.parents[1] / "Cargo.toml").write_text(
            '[package]\nname="demo"\nversion="1.0.0"\nedition="2021"\n'
            '[dependencies]\napi={path="../api"}\n')
        (api / "src/lib.rs").write_text("""
            pub trait Choose { fn choose(&self) -> u8; }
            #[inline(never)]
            pub fn relay<T: Choose>(t: &T) -> u8 { t.choose() }
            pub struct Good;
            impl Choose for Good { fn choose(&self) -> u8 { 42 } }
            pub fn materialize() -> u8 { relay(&Good) }
            #[inline(always)]
            fn inner<T: Choose>(t: &T) -> u8 { t.choose() }
            #[inline(always)]
            pub fn outer<T: Choose>(t: &T) -> u8 { inner(t) }
        """)
        source = """
            use api::Choose;
            pub struct Good;
            impl Choose for Good { fn choose(&self) -> u8 { 42 } }
            pub struct Bad;
            impl Choose for Bad { fn choose(&self) -> u8 { 1 } }
            pub fn direct() -> u8 { Good.choose() }
        """
        subprocess.run(["cargo", "+stable", "generate-lockfile", "--offline"], cwd=self.root, check=True)
        selection = dict(packages=["api", "demo"], contracts={"api::Choose::choose": {"ensures": ["result == 42"]}})
        # Direct cross-crate call, emission without a direct call edge, and
        # a transitive import that release optimization can inline entirely.
        for index, (name, body) in enumerate((
            ("relay", "pub fn via() -> u8 { api::relay(&Bad) }"),
            ("relay", "#[inline(never)] pub fn pointer() -> fn(&Bad) -> u8 { api::relay::<Bad> }"),
            ("outer", "pub fn via() -> u8 { api::outer(&Bad) }"),
            ("relay", "pub fn pointer() -> fn(&Bad) -> u8 { api::relay::<Bad> }"),
            ("relay", "pub fn both() -> (u8, fn(&Bad) -> u8) { (api::relay(&Good), api::relay::<Bad>) }"),
        )):
            with self.subTest(body=body):
                self.source.write_text(source + body)
                output = self.root / f"cross-{index}"
                result = verify_dispatch(self.manifest, LOCK, output, TOOLS, **selection)
                self.assertEqual(result["status"], "unsupported")
                spec = json.loads((output / "spec.json").read_text())
                self.assertEqual({s["caller_name"] for s in spec["sites"]}, {"demo::direct", "api::relay"})
                for profile in spec["coverage"]["profiles"]:
                    if "fn(&Bad)" in body:
                        refs = [ref for rows in profile["dispatch"].values() for row in rows.values()
                                for ref in row.get("references", []) if ref["name"] == "api::relay"]
                        self.assertTrue(any(ref["args"] == "[Bad]" for ref in refs), refs)
                for profile in ("dev", "release"):
                    self.assertTrue(any(b.startswith(profile) and f"api::{name}" in b
                                        and "[Bad]" in b
                                        for b in spec["blockers"]), spec["blockers"])
                    self.assertTrue(any(gap[0] == profile for gap in spec["unexamined"]))

    def test_nested_bodies_have_independent_substitutions(self):
        self.source.write_text(SOURCE + """
            pub fn nested<T: Choose>(t: &T) -> u8 { (|| t.choose(7))() }
            pub fn run() -> (u8, u8) { (nested(&A), nested(&B)) }
        """)
        spec = self.derive()
        self.assertFalse(spec["blockers"])
        for profile in spec["coverage"]["profiles"]:
            symbols = set()
            for table in profile["dispatch"].values():
                for row in table.values():
                    if row["name"] != "demo::nested":
                        continue
                    ref, = [r for r in row["references"] if r["kind"] == "nested-body"]
                    nested = table[ref["symbol"]]
                    self.assertEqual(nested["args"], ref["args"])
                    self.assertEqual(nested["calls"][0]["substitution"], row["args"])
                    symbols.add(ref["symbol"])
            self.assertEqual(len(symbols), 2)

    def test_failed_compilation_is_a_tool_error(self):
        self.source.write_text('compile_error!("dispatch build failed");')
        result = self.verify("broken")
        self.assertEqual(result["status"], "tool-error")
        self.assertIn("dispatch build failed", result["reason"])
        self.assertEqual(json.loads((self.root / "broken/report.json").read_text()), result)

    def test_strict_replay(self):
        spec = self.derive()
        tampered = deepcopy(spec)
        next(s for s in tampered["sites"] if s["call"]["kind"] == "vtable")["call"]["targets"].clear()
        self.assertEqual(self.verify("empty", expected=tampered)["stage"], "correspondence")
        weaker = {**CONTRACTS, CHOOSE: {**LAW, "ensures": ["result >= arg2"]}}
        self.assertEqual(self.verify("weaker", weaker, expected=spec)["stage"], "correspondence")
        self.generator.write_text(DERIVE.replace("{ x }", "{ 0 }"))
        self.assertEqual(self.verify("expanded", expected=spec)["stage"], "correspondence")
        self.generator.write_text(DERIVE)
        self.source.write_text(SOURCE.replace("else { g }", "else { &B }"))
        self.assertEqual(self.verify("swap", expected=spec)["stage"], "correspondence")


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class DispatchKernelTests(Fixture):
    def test_replay_and_mutations(self):
        result = self.verify("checked")
        self.assertTrue(result["passed"], result.get("reason"))
        self.assertEqual(result["source_correspondence"], "replayed")
        self.assertEqual(set(result["kernels"]), {"new", "proved"})
        spec = json.loads((self.root / "checked/spec.json").read_text())
        self.assertEqual(len(result["concrete_claims"]), len(spec["sites"]))
        self.generator.write_text(DERIVE.replace("{ x }", "{ 0 }"))
        self.assertEqual(self.verify("wrong_dynamic")["stage"], "elaboration")
        self.generator.write_text(DERIVE)
        self.source.write_text(SOURCE.replace("else { x }", "else { 0 }"))
        self.assertEqual(self.verify("wrong_override")["stage"], "elaboration")
        self.source.write_text(SOURCE)
        wrong = {"demo::copy": {"ensures": ["result == 0"]}}
        self.assertEqual(self.verify("wrong_generic", wrong)["stage"], "elaboration")
        vacuous = {CHOOSE: {**LAW, "requires": ["arg2 > 0 && arg2 == 0"]}}
        self.assertEqual(self.verify("vacuous", vacuous)["stage"], "elaboration")

    def test_external_is_conditional(self):
        self.source.write_text(SOURCE + OPEN)
        external = {s["id"]: {"provider": "app", "contract": LAW}
                    for s in self.derive()["sites"] if s["call"]["kind"] == "open"}
        result = self.verify("conditional", external=external)
        self.assertEqual(result["status"], "conditional", result.get("reason"))
        self.assertFalse(result["passed"])
        self.assertEqual(result["external"], external)
        self.assertEqual(set(result["kernels"]), {"new", "proved"})
