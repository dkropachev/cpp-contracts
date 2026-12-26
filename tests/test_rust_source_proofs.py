"""Kernel checks for Rust state and arithmetic. Full Rattle suites run separately."""

from pathlib import Path
import tempfile
import unittest

from cpp_contracts.incremental import verify_incremental
from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.shared.scalar import generate_counterexample_from_unit, generate_from_unit
from cpp_contracts.shared.verify import assess_shared_source
from tests.test_rust_atomics import SOURCE as ATOMICS
from tests.test_rust_ownership import GUARDS
from tests.test_rust_cursor import SOURCE as CURSORS
from tests.test_rust_composition import SOURCE as CALLS
from cpp_contracts.verification import ProofTools
from tests.test_rust_integers import make_workspace

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ProofTools(Path("/opt/rattle/rattle"), Path("/usr/local/bin/antt"),
                   Path("/usr/local/bin/antt-core"), Path("/usr/local/bin/bazel"))

SOURCE = """
use cpp_contracts_macros::contract;

#[contract(ensures(result == if i < n { n } else { i }))]
pub fn count_to(mut i: u64, n: u64) -> u64 {
    while i < n { i += 1; }
    i
}

#[contract(ensures(result == 0))]
pub fn wrong_count(n: u32) -> u32 {
    let mut i = 0u32;
    while i < n { i += 1; }
    i
}

#[contract(requires((word & tag) == 0), ensures(result == word))]
pub fn preserve_word(word: u64, tag: u64) -> u64 { (word | tag) & !tag }

pub struct Config { count: std::num::NonZeroU16 }

#[contract(ensures(result == x.cast_unsigned() % config.count && result < config.count))]
pub fn route(config: &Config, x: i16) -> u16 {
    (x as u16) % config.count.get()
}

pub struct State { first: bool, second: bool }

impl State {
    #[contract(modifies(self), ensures(!self.first && !self.second))]
    pub fn reset(&mut self) { self.first = false; self.second = false; }

    #[contract(modifies(self), ensures(!self.first && !self.second))]
    pub fn partial(&mut self) { self.first = false; }
}

#[contract(requires(x >= -64 && x < 64), ensures(result == x * 2))]
pub fn twice(x: i8) -> i8 { x * 2 }

#[contract(requires(d != 0 && (x != -128 || d != -1)), ensures(result == x / d))]
pub fn divide(x: i8, d: i8) -> i8 { x / d }

#[contract(ensures(result == 0))]
pub fn discarded(x: i8, d: i8) -> i8 { let _ = x % d; 0 }

#[contract(ensures(result == if v.tag == 0 { 0 } else { v.Some }))]
pub fn optional(v: Option<u16>) -> u16 {
    match v { None => 0, Some(x) => x }
}

#[contract(ensures(result == if v.tag == 0 { 0 } else { v.Some }))]
pub fn wrong_variant(v: Option<u16>) -> u16 {
    match v { None => 1, Some(x) => x }
}

#[contract(ensures(result == if bytes.len == 0 { 0 } else { bytes[0] }))]
pub fn first(bytes: &[u8]) -> u8 { if bytes.len() == 0 { 0 } else { bytes[0] } }

#[contract(ensures(result == 0))]
pub fn out_of_bounds(bytes: &[u8]) -> u8 { let _ = bytes[0]; 0 }

#[contract(ensures(result == a[0].wrapping_add(a[1]).wrapping_add(a[2])))]
pub fn sum(a: &[u8; 3]) -> u8 {
    let mut s = 0u8;
    let mut i = 0;
    while i < 3 { s = s.wrapping_add(a[i]); i += 1; }
    s
}

#[contract(modifies(x), modifies(y), ensures(x == old(y) && y == old(x) && result == 0))]
pub fn exchange(x: &mut u16, y: &mut u16) -> u8 {
    let tmp = *x;
    *x = *y;
    *y = tmp;
    0
}

#[contract(modifies(x), modifies(y), ensures(x == old(y) && y == old(x) && result == 0))]
pub fn lost_update(x: &mut u16, y: &mut u16) -> u8 { *x = *y; 0 }
"""

WITNESSES = {
    "wrong_count": [4294967295],
    "partial": [False, True],
    "relaxed": [0, 1],
    "toggle": [0, 1],
    "broken_cleanup": [False],
    "skipped": [1, 2],
    "exact": [0, 0],
    "discarded": [-128, -1],
    "wrong_variant": [0, 0],
    "out_of_bounds": [0, 0],
    "lost_update": [1, 2],
}


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class RustSourceProofTests(unittest.TestCase):
    def test_incremental_caller_waits_for_its_callee(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            source = root / "src/lib.rs"
            source.write_text(CALLS.split("#[contract(ensures(result == x))]")[0])

            def extract():
                return extract_rust_shared_input(
                    manifest, package="machine_widths", target_dir=root / "target",
                    driver_binary=ROOT / "rust/driver/target/debug/cpp-contracts-rustc-driver",
                )

            def run(name, previous=None):
                return verify_incremental(
                    extract, ROOT / "environment/toolchain.lock.json", root / name, TOOLS,
                    evidence_store=root / "store", previous_index=previous, proof_scope="source-contracts",
                )

            cold, index = run("cold")
            self.assertEqual(cold["incremental"]["cache"]["stored"], 2)
            warm, index = run("warm", index)
            self.assertEqual(warm["incremental"]["cache"]["hits"], 2)
            caller = next(f for f in warm["profiles"][0]["functions"] if f["qualified_name"].endswith("::caller"))
            self.assertTrue(caller["binding"]["callee_proofs"])
            source.write_text(source.read_text().replace("{ 1 }", "{ 0 }", 1))
            changed, _ = run("changed", index)
            self.assertEqual(changed["incremental"]["cache"]["hits"], 0)
            caller = next(f for f in changed["profiles"][0]["functions"] if f["qualified_name"].endswith("::caller"))
            self.assertEqual(caller["outcome"], "unsupported")

    def test_checked_leaf_required_even_for_discarded_results(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(CALLS)

            def extract():
                return extract_rust_shared_input(
                    manifest, package="machine_widths", target_dir=root / "target",
                    driver_binary=ROOT / "rust/driver/target/debug/cpp-contracts-rustc-driver",
                )

            unchecked = next(u for u in extract()["profiles"][0]["units"]
                             if u["qualified_name"].endswith("::unchecked"))
            report = assess_shared_source(extract, ROOT / "environment/toolchain.lock.json",
                                          root / "assessment", TOOLS,
                                          counterexamples={unchecked["target_id"]: [0]})
            functions = {item["qualified_name"].split("::")[-1]: item
                         for item in report["profiles"][0]["functions"]}
            caller = functions["caller"]
            leaf = functions["floor"]
            self.assertEqual(caller["evidence_stages"]["source_contract"]["status"],
                             "checked", caller.get("reason", caller["checks"]))
            proof = caller["binding"]["callee_proofs"][leaf["target_id"]]
            self.assertEqual(proof["binding_fingerprint"], leaf["binding"]["fingerprint"])
            self.assertEqual(proof["evidence_stages"], leaf["evidence_stages"])
            self.assertEqual(caller["outcome"], "unproved")
            self.assertEqual(functions["discarded"]["outcome"], "unsupported")
            self.assertEqual(functions["unchecked"]["outcome"], "violated")
            self.assertEqual(functions["checked"]["evidence_stages"]["source_contract"]["status"], "checked")
            self.assertEqual(functions["unsupported"]["outcome"], "unsupported")

    def test_positive_theorems_and_negative_witnesses(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text(SOURCE + GUARDS + CURSORS + ATOMICS.replace("use cpp_contracts_macros::contract;", ""))
            bundle = extract_rust_shared_input(
                manifest, package="machine_widths", target_dir=root / "target",
                driver_binary=ROOT / "rust/driver/target/debug/cpp-contracts-rustc-driver",
            )
            units = bundle["profiles"][0]["units"]
            self.assertEqual(len(units), 27)
            for unit in units:
                name = unit["qualified_name"].split("::")[-1]
                with self.subTest(name=name):
                    project = root / name
                    generate_from_unit(unit, project, TOOLS.rattle_root, TOOLS.antt_root)
                    if name in WITNESSES:
                        generate_counterexample_from_unit(unit, project, WITNESSES[name], TOOLS.antt_root)
                        check = TOOLS.check_counterexample(project / "counterexample")
                        self.assertEqual(check["status"], "checked", check)
                    else:
                        checks = TOOLS.check(project, proof_scope="source-contracts")["checks"]
                        for stage in ("source_contract", "source_contract_kernel"):
                            self.assertEqual(checks[stage]["status"], "checked", checks[stage])
