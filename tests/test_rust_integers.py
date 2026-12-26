"""Rust machine widths and representation boundaries on compiler-selected definitions."""

from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import (
    RustContractError, extract_rust_shared_input, parse_rust_contract_expr,
)
from cpp_contracts.shared.scalar import generate_from_unit

MACROS = Path(__file__).resolve().parents[1] / "rust/contracts-macros"


def make_workspace(root):
    manifest = root / "Cargo.toml"
    manifest.write_text(
        '[package]\nname="machine_widths"\nversion="0.1.0"\nedition="2021"\n'
        f'[dependencies]\ncpp-contracts-macros={{path="{MACROS}"}}\n'
    )
    (root / "src").mkdir()
    body = ["use cpp_contracts_macros::contract;"]
    for kind in ("u8", "u16", "u32", "u64", "u128", "usize"):
        bound = str((1 << int(kind[1:])) - 1) if kind != "usize" else "1"
        body.append(f"""
#[contract(ensures(result == x.wrapping_add({bound}{kind})))]
pub fn wrap_{kind}(x: {kind}) -> {kind} {{
    x.wrapping_add({bound}{kind})
}}""")
    (root / "src/lib.rs").write_text("\n".join(body))
    return manifest


class RustIntegerTests(unittest.TestCase):
    def test_signed_shift_is_shared_across_multiple_uses(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(ensures(result == 0))]
pub fn twice(x: i64) -> i64 { let sign = x >> 62; sign ^ sign }
""")
            bundle = extract_rust_shared_input(manifest, package="machine_widths")
            unit, = bundle["profiles"][0]["units"]
            generate_from_unit(unit, root / "p", root, root)
            code = (root / "p/src/main.rt").read_text()
            self.assertEqual(code.count("if p0 <"), 1)
            self.assertIn("return (shift_0 ^ shift_0)", code)
            self.assertIn("62u32 < 64u32", code)

    def test_bit_pattern_cast_does_not_hide_bit_operations_under_a_modulus(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(ensures(result == x.cast_unsigned()))]
pub fn bits(x: i64) -> u64 { x as u64 }
#[contract(ensures(result == 0))]
pub fn low(x: u64) -> u16 { x as u16 }
""")
            units = extract_rust_shared_input(manifest, package="machine_widths")["profiles"][0]["units"]
            for unit in units:
                name = unit["qualified_name"].split("::")[-1]
                generate_from_unit(unit, root / name, root, root)
            self.assertIn("(returns (parameter 0))", (root / "bits/specs/Lib.antt").read_text())
            self.assertIn("(convert 65536 (parameter 0))", (root / "low/specs/Lib.antt").read_text())

    def test_unsigned_view_keeps_machine_width(self):
        for suffix in ("8", "16", "32", "64", "128", "size"):
            signed = parse_rust_contract_expr(f"1i{suffix}", {}, pointer_width=32)["type"]
            cast = parse_rust_contract_expr("x.cast_unsigned()", {"x": signed}, pointer_width=32)
            self.assertEqual(cast["type"], {**signed, "source_type": "u" + suffix, "signed": False})
            with self.assertRaises(RustContractError):
                parse_rust_contract_expr("x.cast_unsigned()", {"x": cast["type"]})
            with self.assertRaises(RustContractError):
                parse_rust_contract_expr("x.cast_unsigned(1)", {"x": signed})

    def test_machine_literal_ranges_and_target_width(self):
        for width in (8, 16, 32, 64, 128):
            for signed in (True, False):
                suffix = ("i" if signed else "u") + str(width)
                limit = 1 << (width - int(signed))
                minimum = -limit if signed else 0
                for n in (minimum, limit - 1):
                    self.assertEqual(parse_rust_contract_expr(f"{n}{suffix}", {})["value"], n)
                for n in (minimum - 1, limit):
                    with self.assertRaises(RustContractError):
                        parse_rust_contract_expr(f"{n}{suffix}", {})
        for width in (16, 32, 64):
            literal = parse_rust_contract_expr("1usize", {}, pointer_width=width)
            self.assertEqual(literal["type"]["bits"], width)
        with self.assertRaisesRegex(RustContractError, "pointer width"):
            parse_rust_contract_expr("1usize", {})

    def test_full_width_mir_constants_and_wrapping_projects(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            bundle = extract_rust_shared_input(make_workspace(root), package="machine_widths")
            profile = bundle["profiles"][0]
            self.assertEqual(len(profile["units"]), 6)
            for unit in profile["units"]:
                kind = unit["result_type"]["source_type"]
                width = unit["result_type"]["bits"]
                self.assertEqual(unit["source_receipt"]["pointer_width"], profile["configuration"]["pointer_width"])
                if kind == "usize":
                    self.assertEqual(width, profile["configuration"]["pointer_width"])
                value = 1 if kind == "usize" else (1 << width) - 1
                expression = unit["body"]["statements"][0]["value"]
                self.assertEqual(expression["right"]["value"], value)
                project = root / kind
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                self.assertIn(f"{value}u{width}", (project / "src/main.rt").read_text())
                self.assertIn(f"(add {1 << width} ", (project / "specs/Lib.antt").read_text())

    def test_masks_and_xor_lower_to_independent_scalar_and_rattle_terms(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(ensures(result == ((x & 255u64) | 256u64) ^ y))]
pub fn bits(x: u64, y: u64) -> u64 { ((x & 255) | 256) ^ y }
""")
            bundle = extract_rust_shared_input(manifest, package="machine_widths")
            unit, = bundle["profiles"][0]["units"]
            project = root / "bitwise"
            generate_from_unit(unit, project, root / "rattle", root / "antt")
            self.assertIn("(((p0 & 255u64) | 256u64) ^ p1)", (project / "src/main.rt").read_text())
            self.assertIn("(xor_bits (union_bits (mask", (project / "specs/Lib.antt").read_text())
            self.assertIn("grind bit_laws", (project / "antt/src/Lib.antt").read_text())
            self.assertIn("(bit_xor (bit_or (bit_and", (project / "antt/src/Lib.antt").read_text())

    def test_discarded_checked_operation_still_obliges_the_caller(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(ensures(result == 0))]
pub fn discarded(x: u32) -> u32 { let _ = x + 1; 0 }
""")
            for profile in ("dev", "release"):
                bundle = extract_rust_shared_input(manifest, package="machine_widths", profile=profile)
                unit, = bundle["profiles"][0]["units"]
                statement = unit["body"]["statements"][0]
                if profile == "dev":
                    self.assertEqual(statement["op"], "assert")
                    self.assertEqual(statement["condition"]["operator"], "+")
                    self.assertEqual(statement["then"]["value"]["value"], 0)
                else:
                    self.assertEqual(statement["op"], "return")

    def test_division_and_remainder_require_the_correct_nonzero_guard(self):
        from cpp_contracts.shared.scalar import SharedSerialize, SharedUnsupported

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(requires(d > 0), ensures(result == x % d))]
pub fn rem(x: u16, d: u16) -> u16 { x % d }
#[contract(requires(d > 0), ensures(result == x / d))]
pub fn div(x: u16, d: u16) -> u16 { x / d }
""")
            for profile in ("dev", "release"):
                units = extract_rust_shared_input(manifest, package="machine_widths", profile=profile)["profiles"][0]["units"]
                self.assertEqual(len(units), 2)
                for unit in units:
                    stmt, = unit["body"]["statements"]
                    self.assertEqual(stmt["op"], "assert")
                    value = stmt["then"]["value"]
                    self.assertEqual(value["requires"], ["nonzero-divisor"])
                    name = unit["qualified_name"].split("::")[-1]
                    project = root / profile / name
                    generate_from_unit(unit, project, root / "rattle", root / "antt")
                    spec = (project / "specs/Lib.antt").read_text()
                    self.assertIn("(guard (negate (equal (parameter 1) (literal 0)))", spec)
                    self.assertIn("(divide " if name == "div" else "(modulo ", spec)
                    serializer = SharedSerialize(unit)
                    with self.assertRaisesRegex(SharedUnsupported, "dominating"):
                        serializer.code(stmt["then"])
                    value["right"] = value["left"]
                    with self.assertRaisesRegex(SharedUnsupported, "dominating"):
                        serializer.code(stmt)

    def test_shift_counts_follow_the_selected_overflow_profile(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(requires(n < 64), ensures(result == x << n))]
pub fn shift(x: u64, n: u8) -> u64 { x << n }
#[contract(ensures(result == x >> 64))]
pub fn high(x: u128) -> u64 { (x >> 64) as u64 }
""")
            for profile in ("dev", "release"):
                units = extract_rust_shared_input(manifest, package="machine_widths", profile=profile)["profiles"][0]["units"]
                self.assertEqual(len(units), 2)
                for unit in units:
                    name = unit["qualified_name"].split("::")[-1]
                    project = root / profile / name
                    generate_from_unit(unit, project, root / "rattle", root / "antt")
                    stmt, = unit["body"]["statements"]
                    self.assertEqual(stmt["op"], "assert" if profile == "dev" else "return")
                    rt = (project / "src/main.rt").read_text()
                    self.assertIn("p0 << (p1 % 64u8)" if name == "shift" else "p0 >> 64", rt)

    def test_signed_casts_comparisons_and_counterexample_domain(self):
        from cpp_contracts.shared.scalar import generate_counterexample_from_unit

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            (root / "src/lib.rs").write_text("""
use cpp_contracts_macros::contract;
#[contract(ensures(result == x))]
pub fn widen(x: i8) -> i128 { x as i128 }
#[contract(ensures(result == if x < y { x } else { y }))]
pub fn minimum(x: i16, y: i16) -> i16 { if x < y { x } else { y } }
#[contract(ensures(result == x.wrapping_add(1)))]
pub fn add(x: i128) -> i128 { x.wrapping_add(1) }
#[contract(ensures(result == 0 - x))]
pub fn negate(x: i64) -> i64 { -x }
#[contract(ensures(result == x >> 7))]
pub fn sign(x: i8) -> i8 { x >> 7 }
""")
            units = extract_rust_shared_input(manifest, package="machine_widths")["profiles"][0]["units"]
            expected = {
                "widen": "(extend 256 340282366920938463463374607431768211456",
                "minimum": "(less (xor_bits (parameter 0) (literal 32768))",
                "add": "(add 340282366920938463463374607431768211456",
                "negate": "(guard (negate (equal (parameter 0) (literal 9223372036854775808)))",
                "sign": "(subtract 256 (literal 0) (shift_right 8",
            }
            for unit in units:
                name = unit["qualified_name"].split("::")[-1]
                project = root / name
                generate_from_unit(unit, project, root / "rattle", root / "antt")
                self.assertIn(expected.pop(name), (project / "specs/Lib.antt").read_text())
                if name == "negate":
                    for invalid in (1 << 63, -(1 << 63) - 1, True):
                        with self.assertRaises(ValueError):
                            generate_counterexample_from_unit(unit, project, [invalid], root / "antt")
                    generate_counterexample_from_unit(unit, project, [-(1 << 63)], root / "antt")
                    witness = (project / "counterexample/src/Lib.antt").read_text()
                    self.assertIn("safe 9223372036854775808", witness)
            self.assertFalse(expected)

    def test_signed_checked_operations_and_division_guards(self):
        from cpp_contracts.shared.scalar import SharedSerialize, SharedUnsupported

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = make_workspace(root)
            functions = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%"}
            body = ["use cpp_contracts_macros::contract;"]
            for name, op in functions.items():
                body.append(f"""
#[contract(ensures(result == x {op} y))]
pub fn {name}(x: i8, y: i8) -> i8 {{ x {op} y }}
""")
            (root / "src/lib.rs").write_text("\n".join(body))
            for profile in ("dev", "release"):
                units = extract_rust_shared_input(manifest, package="machine_widths", profile=profile)["profiles"][0]["units"]
                self.assertEqual(len(units), len(functions))
                for unit in units:
                    name = unit["qualified_name"].split("::")[-1]
                    project = root / profile / name
                    generate_from_unit(unit, project, root / "rattle", root / "antt")
                    stmt, = unit["body"]["statements"]
                    spec = (project / "specs/Lib.antt").read_text()
                    if name in {"div", "rem"}:
                        self.assertIn(f"(signed_{name} 256", spec)
                        self.assertEqual(stmt["then"]["op"], "assert")
                        stmt["then"] = stmt["then"]["then"]
                        with self.assertRaisesRegex(SharedUnsupported, "MIN / -1"):
                            SharedSerialize(unit).code(stmt)
                    elif profile == "dev":
                        self.assertIn(f"(signed_{name}_ok 256", spec)
                    else:
                        self.assertEqual(stmt["op"], "return")
