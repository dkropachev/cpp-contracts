"""Scalar projections, snapshots and unsupported Rust aliasing boundaries."""

from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import RustContractError, extract_rust_shared_input
from cpp_contracts.shared.scalar import generate_from_unit
from tests.test_rust_integers import make_workspace


class RustDataTests(unittest.TestCase):
    def extract(self, root, source):
        manifest = make_workspace(root)
        (root / "src/lib.rs").write_text("use cpp_contracts_macros::contract;\n" + source)
        profile = extract_rust_shared_input(manifest, package="machine_widths",
                                            include_uncontracted=True)["profiles"][0]
        return {unit["qualified_name"].split("::")[-1]: unit for unit in profile["units"]}

    def test_shared_scalar_and_shared_record_reads_keep_field_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub struct Pair { pub left: u32, pub right: u32 }
#[contract(ensures(result == pair.right.wrapping_add(delta)))]
pub fn read(pair: &Pair, delta: &u32) -> u32 {
    pair.right.wrapping_add(*delta)
}
""")
            unit = units["read"]
            self.assertEqual([p["name"] for p in unit["parameters"]], ["pair.left", "pair.right", "delta"])
            pair, delta = unit["source_receipt"]["parameter_projections"]
            self.assertTrue(pair["shared"] and pair["record"])
            self.assertTrue(delta["shared"])
            self.assertFalse(delta["record"])
            self.assertEqual(pair["bindings"][1]["name"], "pair.right")
            project = root / "read"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            self.assertIn("(p1).wrapping_add(p2)", (project / "src/main.rt").read_text())

    def test_shared_nonzero_domain_is_checked_in_both_directions(self):
        from cpp_contracts.shared.scalar import generate_counterexample_from_unit

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub struct Config { count: std::num::NonZeroU16 }
#[contract(ensures(result < c.count))]
pub fn index(c: &Config, n: u16) -> u16 { n % c.count.get() }
pub struct Custom(u16);
impl Custom { fn get(&self) -> u16 { self.0 } }
pub struct Other { count: Custom }
pub fn unknown(c: &Other) -> u16 { c.count.get() }
""")
            unit = units["index"]
            self.assertTrue(unit["source_receipt"]["parameter_projections"][0]["bindings"][0]["nonzero"])
            self.assertEqual(units["unknown"]["extraction_status"], "unsupported")
            generate_from_unit(unit, root / "index", root, root)
            self.assertIn("0 < p0 →", (root / "index/antt/src/Lib.antt").read_text())
            with self.assertRaisesRegex(ValueError, "NonZero"):
                generate_counterexample_from_unit(unit, root / "index", [0, 5], root)

    def test_exclusive_record_fields_and_unit_result(self):
        from cpp_contracts.shared.scalar import SharedUnsupported

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub struct Pair { pub left: u32, pub right: u32 }
#[contract(modifies(pair), ensures(pair.left == old(pair.right) && pair.right == old(pair.right)))]
pub fn copy(pair: &mut Pair) { pair.left = pair.right; }

#[contract(ensures(pair.left == 0))]
pub fn undeclared(pair: &mut Pair) { pair.left = 0; }
""")
            unit = units["copy"]
            projection, = unit["source_receipt"]["parameter_projections"]
            self.assertTrue(projection["exclusive"])
            self.assertFalse(projection["shared"])
            self.assertEqual([f["name"] for f in unit["contract"]["modifies"]], ["pair.left", "pair.right"])
            self.assertEqual(unit["result_type"]["kind"], "unit")
            generate_from_unit(unit, root / "copy", root, root)
            self.assertEqual((root / "copy/src/main.rt").read_text().count("return p1;"), 2)
            with self.assertRaisesRegex(SharedUnsupported, "modifies"):
                generate_from_unit(units["undeclared"], root / "undeclared", root, root)

    def test_owned_field_update_is_path_local_and_preserves_old(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub struct Pair { pub left: u32, pub right: u32 }
#[contract(ensures(result == if old(pair.left) < pair.right { pair.right } else { old(pair.left) }))]
pub fn larger(mut pair: Pair) -> u32 {
    if pair.left < pair.right { pair.left = pair.right; }
    pair.left
}
""")
            unit = units["larger"]
            self.assertFalse(unit["source_receipt"]["parameter_projections"][0]["shared"])
            project = root / "larger"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            source = (project / "src/main.rt").read_text()
            self.assertIn("if (p0 < p1)", source)
            self.assertIn("return p1;", source)
            self.assertIn("return p0;", source)

    def test_checked_write_and_wrapping_calls_keep_branch_state_separate(self):
        with tempfile.TemporaryDirectory() as directory:
            unit = self.extract(Path(directory), """
pub fn update(x: &mut u8, flag: bool, n: u8) -> u8 {
    let seed = (*x).wrapping_add(1);
    if flag {
        *x = seed + 2;
    } else {
        *x = (*x).wrapping_sub(3);
    }
    (*x).wrapping_mul(n)
}
""")["update"]
            branch, = unit["body"]["statements"]
            self.assertEqual(branch["op"], "if")
            guard = branch["then"]
            self.assertEqual(guard["op"], "assert")
            self.assertEqual(guard["condition"]["op"], "fits")
            self.assertEqual(guard["failure"], "panic")
            for result in (guard["then"], branch["else"]):
                self.assertEqual(result["op"], "return")
                self.assertEqual(result["value"]["operator"], "*")
                self.assertEqual(result["value"]["right"]["parameter"], "p2")
            for value in (guard["then"]["state"]["p0"], guard["then"]["value"]["left"]):
                self.assertEqual(value["operator"], "+")
                self.assertEqual(value["right"]["value"], 2)
                self.assertEqual(value["left"]["right"]["value"], 1)
            for value in (branch["else"]["state"]["p0"], branch["else"]["value"]["left"]):
                self.assertEqual(value["operator"], "-")
                self.assertEqual(value["right"]["value"], 3)
                self.assertEqual(value["left"]["parameter"], "p0")

    def test_unmodelled_mutable_references_and_destruction_fail_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            units = self.extract(Path(directory), """
pub struct Owner { pub value: u32 }
impl Drop for Owner { fn drop(&mut self) {} }
pub fn consume(owner: Owner) -> u32 { owner.value }
pub fn discard(_owner: Owner) -> u32 { 0 }
pub fn store(x: &mut Owner) -> u32 { x.value = 7; x.value }
""")
            self.assertIn("cleanup model", units["discard"]["unsupported_reason"])
            for name in ("consume", "store", "discard"):
                self.assertEqual(units[name]["extraction_status"], "unsupported")
                self.assertEqual(units[name]["source_receipt"]["parameter_projections"], [])

    def test_unknown_field_is_never_a_fresh_symbol(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(RustContractError, "pair.typo"):
                self.extract(Path(directory), """
pub struct Pair { pub value: u32 }
#[contract(ensures(result == pair.typo))]
pub fn read(pair: &Pair) -> u32 { pair.value }
""")

    def test_integer_patterns_preserve_negative_discriminants(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            unit = self.extract(root, """
#[contract(ensures(result == if n == -2 { 2 } else { if n == -1 { 1 } else { 0 } }))]
pub fn classify(n: i32) -> u8 {
    match n { -2 => 2, -1 => 1, _ => 0 }
}
""")["classify"]
            project = root / "classify"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            source = (project / "src/main.rt").read_text()
            self.assertIn("p0 == 4294967294u32", source)
            self.assertIn("p0 == 4294967295u32", source)

    def test_unsigned_enum_output_uses_logical_discriminant(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
#[repr(u8)]
pub enum Kind { Value = 9, Missing = 2 }
#[contract(ensures(result == if n < 0 { 2 } else { 9 }))]
pub fn classify(n: i32) -> Kind {
    if n < 0 { Kind::Missing } else { Kind::Value }
}
#[repr(u8)]
pub enum Payload { Empty, Value(u8) }
pub fn invalid(n: u8) -> Payload { Payload::Value(n) }
""")
            unit = units["classify"]
            self.assertEqual(unit["source_receipt"]["result_variants"],
                             [{"tag": 9, "name": "Value"}, {"tag": 2, "name": "Missing"}])
            self.assertEqual(unit["result_type"]["source_type"], "u8")
            self.assertEqual(units["invalid"]["extraction_status"], "unsupported")
            generate_from_unit(unit, root / "classify", root, root)
            code = (root / "classify/src/main.rt").read_text()
            self.assertIn("return 2u8;", code)
            self.assertIn("return 9u8;", code)

    def test_shared_enum_observes_only_the_live_tag(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub enum Event { Empty, Message(String), Done(u64) }
#[contract(ensures(result == (event.tag == 1)))]
pub fn waiting(event: &Event) -> bool { matches!(event, Event::Message(_)) }
pub fn payload(event: &Event) -> u64 {
    match event { Event::Done(x) => *x, _ => 0 }
}
pub enum Never {}
pub enum Impossible { Absent, Bad(Never) }
pub fn invalid(event: &Impossible) -> bool { matches!(event, Impossible::Bad(_)) }
""")
            unit = units["waiting"]
            projection, = unit["source_receipt"]["parameter_projections"]
            self.assertTrue(projection["shared"])
            self.assertEqual([b["name"] for b in projection["bindings"]], ["event.tag"])
            self.assertTrue(all(v["payload_index"] is None for v in projection["variants"]))
            self.assertEqual(units["payload"]["extraction_status"], "unsupported")
            self.assertEqual(units["invalid"]["extraction_status"], "unsupported")
            generate_from_unit(unit, root / "waiting", root, root)

    def test_shared_enum_discriminants_follow_dense_wire_tags(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
#[repr(u16)]
pub enum Level { First = 0, Last = 2, Middle = 1 }
#[contract(ensures(result == (level.tag == 1)))]
pub fn middle(level: &Level) -> bool { matches!(level, Level::Middle) }
#[repr(u16)]
pub enum Sparse { First = 0, Last = 2 }
pub fn gap(level: &Sparse) -> bool { matches!(level, Sparse::Last) }
""")
            middle = units["middle"]
            projection, = middle["source_receipt"]["parameter_projections"]
            self.assertEqual([(v["tag"], v["name"]) for v in projection["variants"]],
                             [(0, "First"), (1, "Middle"), (2, "Last")])
            generate_from_unit(middle, root / "middle", root, root)
            self.assertEqual(units["gap"]["extraction_status"], "unsupported")

    def test_option_result_and_enum_switches_refine_payloads(self):
        from cpp_contracts.shared.scalar import generate_counterexample_from_unit

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
pub enum Decision { Abort, Same, Next }
#[contract(ensures(result == if v.tag == 0 { 0 } else { v.Some }))]
pub fn optional(v: Option<u16>) -> u16 {
    match v { None => 0, Some(x) => x }
}
#[contract(ensures(result == if v.tag == 0 { v.Ok } else { v.Err }))]
pub fn outcome(v: Result<u16, u32>) -> u32 {
    match v { Ok(x) => x as u32, Err(y) => y }
}
#[contract(ensures(result == if v.tag == 0 { 0 } else { 1 }))]
pub fn retry(v: Decision) -> u8 {
    match v { Decision::Abort => 0, _ => 1 }
}
""")
            for name, variants in (("optional", ["None", "Some"]), ("outcome", ["Ok", "Err"]),
                                   ("retry", ["Abort", "Same", "Next"])):
                unit = units[name]
                projection, = unit["source_receipt"]["parameter_projections"]
                self.assertEqual([v["name"] for v in projection["variants"]], variants)
                project = root / name
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                self.assertIn(f"p0 < {len(variants)} →", (project / "antt/src/Lib.antt").read_text())
                invalid = [len(variants)] + [0] * (len(unit["parameters"]) - 1)
                with self.assertRaisesRegex(ValueError, "enum"):
                    generate_counterexample_from_unit(unit, project, invalid, root / "antt")

    def test_exclusive_integer_write_has_independent_state_and_entry_terms(self):
        from cpp_contracts.shared.scalar import SharedUnsupported, generate_counterexample_from_unit

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
#[contract(modifies(x), ensures(result == old(x) && x == old(x).wrapping_add(1)))]
pub fn advance(x: &mut u32) -> u32 {
    let before = *x;
    *x = before.wrapping_add(1);
    before
}
#[contract(modifies(x), ensures(result == old(x) && x == old(x).wrapping_add(1)))]
pub fn lost_store(x: &mut u32) -> u32 { *x }
#[contract(ensures(result == 0))]
pub fn missing_footprint(x: &mut u32) -> u32 { *x = 1; 0 }
""")
            for name in ("advance", "lost_store"):
                unit = units[name]
                project = root / name
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                self.assertEqual(unit["source_receipt"]["mutable_parameters"], ["p0"])
                program = (project / "src/main.rt").read_text()
                self.assertIn("pub fn verified_state_0", program)
                self.assertIn("result ≡ specs.state_0 p0", program)
                theorem = (project / "antt/src/Lib.antt").read_text()
                self.assertIn("(eqb result p0)", theorem)
                self.assertIn("(eqb (state_0 p0) ((p0 + 1) % 4294967296))", theorem)
                if name == "lost_store":
                    generate_counterexample_from_unit(unit, project, [0], root / "antt")
                    witness = (project / "counterexample/src/Lib.antt").read_text()
                    self.assertIn("(state_0 0)", witness)
            with self.assertRaisesRegex(SharedUnsupported, "modifies"):
                generate_from_unit(units["missing_footprint"], root / "missing", root / "rattle", root / "antt")

    def test_updates_to_two_exclusive_inputs_keep_distinct_snapshots(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            unit = self.extract(root, """
#[contract(modifies(x), modifies(y), ensures(x == old(y) && y == old(x) && result == 0))]
pub fn exchange(x: &mut u16, y: &mut u16) -> u8 {
    let tmp = *x;
    *x = *y;
    *y = tmp;
    0
}
""")["exchange"]
            project = root / "exchange"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            theorem = (project / "antt/src/Lib.antt").read_text()
            self.assertIn("(eqb (state_0 p0 p1) p1)", theorem)
            self.assertIn("(eqb (state_1 p0 p1) p0)", theorem)

    def test_indexing_and_owned_array_updates_keep_bounds_assertions(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
#[contract(requires(i < 2), ensures(result == if i == 0 { bytes[0] } else { bytes[1] }))]
pub fn byte(bytes: &[u8; 2], i: usize) -> u8 { bytes[i] }
#[contract(requires(i < 2), ensures(result == if i == 0 { x } else { old(a[0]) }))]
pub fn set(mut a: [u16; 2], i: usize, x: u16) -> u16 { a[i] = x; a[0] }
#[contract(ensures(result == 0))]
pub fn discarded(bytes: &[u8; 2], i: usize) -> u8 { let _ = bytes[i]; 0 }
""")
            for name, unit in units.items():
                project = root / name
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                source = (project / "src/main.rt").read_text()
                self.assertIn("if (p2 < 2u", source)
                self.assertEqual(unit["body"]["statements"][0]["failure"], "panic")
                if name == "byte":
                    self.assertIn("{ p0 } else { p1 }", source)
                elif name == "set":
                    self.assertIn("{ p3 } else { p0 }", source)
                else:
                    self.assertIn("return 0u8", source)

    def test_boolean_entry_and_exit_states_are_constrained_to_bits(self):
        from cpp_contracts.shared.scalar import generate_counterexample_from_unit

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            unit = self.extract(root, """
#[contract(modifies(taken),
           ensures(result == (allow && !old(taken)) && taken == (old(taken) || allow)))]
pub fn consume(taken: &mut bool, allow: bool) -> bool {
    if !*taken && allow { *taken = true; true } else { false }
}
""")["consume"]
            project = root / "consume"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            self.assertIn("p0 < 2 → p1 < 2 →", (project / "antt/src/Lib.antt").read_text())
            source = (project / "src/main.rt").read_text()
            self.assertIn("p0 != 0u8", source)
            self.assertIn("verified_state_0(p0: u8, p1: u8) -> u8", source)
            with self.assertRaisesRegex(ValueError, "boolean"):
                generate_counterexample_from_unit(unit, project, [2, False], root / "antt")

    def test_slice_metadata_and_fixed_observations(self):
        from cpp_contracts.shared.scalar import generate_counterexample_from_unit

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
#[contract(ensures(result == bytes.len))]
pub fn size(bytes: &[u8]) -> usize { bytes.len() }
#[contract(requires(bytes.len >= 2), ensures(result == bytes[1]))]
pub fn second(bytes: &[u8]) -> u8 { bytes[1] }
#[contract(ensures(result == if bytes.len == 0 { 0 } else { bytes[0] }))]
pub fn first(bytes: &[u8]) -> u8 { if bytes.len() == 0 { 0 } else { bytes[0] } }
pub fn variable(bytes: &[u8], n: usize) -> u8 { bytes[n] }
""")
            self.assertEqual(units.pop("variable")["extraction_status"], "unsupported")
            for name, unit in units.items():
                project = root / name
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                theorem = (project / "antt/src/Lib.antt").read_text()
                width = unit["source_receipt"]["pointer_width"]
                self.assertIn(f"p0 < {1 << (width - 1)} →", theorem)
                if name == "second":
                    self.assertIn("(ltb 1 p0)", theorem)
                    self.assertEqual([p["name"] for p in unit["parameters"]], ["bytes.len", "bytes[1]"])
                    with self.assertRaisesRegex(ValueError, "slice"):
                        generate_counterexample_from_unit(unit, project, [1 << (width - 1), 0], root / "antt")

    def test_bounded_loop_expands_only_when_the_exit_is_established(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            units = self.extract(root, """
#[contract(ensures(result == a[0].wrapping_add(a[1]).wrapping_add(a[2])))]
pub fn sum(a: &[u8; 3]) -> u8 {
    let mut s = 0u8;
    let mut i = 0;
    while i < 3 { s = s.wrapping_add(a[i]); i += 1; }
    s
}
#[contract(ensures(result == x.wrapping_add(3)))]
pub fn increment(mut x: u32) -> u32 {
    let mut i = 0u32;
    while i < 3 { x = x.wrapping_add(1); i += 1; }
    x
}
#[contract(ensures(result == n))]
pub fn symbolic(n: u32) -> u32 {
    let mut i = 0u32;
    while i < n { i += 1; }
    i
}
pub fn wrong_step(n: u32) -> u32 {
    let mut i = 0u32;
    while i < n { i += 2; }
    i
}
pub fn unknown(mut n: u32) -> u32 {
    let mut i = 0u32;
    while i < n { i += 1; n -= 1; }
    i
}
pub fn over_budget() -> u32 {
    let mut i = 0u32;
    while i < 10 { i += 1; }
    i
}
""")
            for name in ("sum", "increment"):
                unit = units[name]
                self.assertEqual(unit["source_receipt"]["unrolled_backedges"], 3)
                project = root / name
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                program = (project / "src/main.rt").read_text()
                self.assertIn("wrapping_add", program)
            symbolic = units["symbolic"]
            self.assertEqual(symbolic["source_receipt"]["induction"]["initial"], {"literal": 0})
            exits, = symbolic["body"]["statements"]
            self.assertEqual(exits["then"]["value"]["parameter"], "p0")
            self.assertEqual(exits["else"]["value"]["value"], 0)
            generate_from_unit(symbolic, root / "symbolic", root, root)
            self.assertIn("Count 4294967296 p0 0 (source p0)",
                          (root / "symbolic/antt/src/Lib.antt").read_text())
            for name in ("wrong_step", "unknown"):
                self.assertIn("invariant", units[name]["unsupported_reason"])
            self.assertIn("budget", units["over_budget"]["unsupported_reason"])
