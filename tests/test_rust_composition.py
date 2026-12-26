"""Local call expansion and proof receipt validation."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.rust_frontend import extract_rust_shared_input
from cpp_contracts.shared.scalar import SharedUnsupported, generate_from_unit
from cpp_contracts.shared.schema import SharedSchemaError, unit_fingerprint, validate_unit
from cpp_contracts.shared.verify import _local_call_proofs
from tests.test_rust_integers import make_workspace

SOURCE = """
use cpp_contracts_macros::contract;
#[contract(ensures(result == if x == 0 { 1 } else { x }))]
pub fn floor(x: u32) -> u32 { if x == 0 { 1 } else { x } }

#[contract(ensures(result > 0))]
pub fn caller(x: u32) -> u32 { floor(floor(x)) }

#[contract(ensures(result == x))]
pub fn broken(x: u32) -> u32 { x + 1 }

#[contract(ensures(result == 1))]
pub fn discarded(x: u32) -> u32 { let _ = broken(x); 1 }

#[contract(requires(x > 0), ensures(result == x))]
pub fn positive(x: u32) -> u32 { x }

#[contract(ensures(result == x))]
pub fn unchecked(x: u32) -> u32 { positive(x) }

#[contract(ensures(result == x))]
pub fn checked(x: u32) -> u32 { if x == 0 { 0 } else { positive(x) } }

#[contract(requires(x + 1 > 1), ensures(result == x))]
pub fn complex(x: u32) -> u32 { x }

#[contract(ensures(result == x))]
pub fn unsupported(x: u32) -> u32 { complex(x) }
"""


class RustCompositionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.manifest = make_workspace(self.root)
        (self.root / "src/lib.rs").write_text(SOURCE)
        self.units = self.extract()

    def extract(self):
        bundle = extract_rust_shared_input(self.manifest, package="machine_widths",
                                          target_dir=self.root / "target")
        return {u["qualified_name"].split("::")[-1]: u for u in bundle["profiles"][0]["units"]}

    def test_compiler_selected_calls_require_verified_leaves(self):
        caller, leaf = self.units["caller"], self.units["floor"]
        sites = caller["source_receipt"]["expanded_calls"]
        # The second call runs once on each of the first call's two paths.
        self.assertEqual(len(sites), 3)
        self.assertEqual(len({s["arguments"] for s in sites}), 2)
        self.assertEqual(len({str(s["source"]) for s in sites}), 2)
        self.assertEqual({s["target_id"] for s in sites}, {leaf["target_id"]})
        self.assertEqual(caller["body"]["statements"][0]["op"], "if")
        self.assertFalse(caller["dependencies"][0]["used_as_axiom"])
        with self.assertRaisesRegex(SharedUnsupported, "checked callee"):
            generate_from_unit(caller, self.root / "unchecked", self.root, self.root)
        guard = self.units["unchecked"]["body"]["statements"][0]
        self.assertEqual(guard["op"], "assert")
        self.assertEqual(guard["condition"]["operator"], ">")
        self.assertIn("precondition", self.units["unsupported"]["unsupported_reason"])
        self.assertEqual(self.units["discarded"]["body"]["statements"][0]["op"], "assert")
        self.assertEqual(_local_call_proofs(caller, {}, "full"), {})

    def test_call_receipts_must_cover_the_exact_compiler_dependencies(self):
        caller = deepcopy(self.units["caller"])
        sites = caller["source_receipt"]["expanded_calls"]
        sites[0]["unit_fingerprint"] = "a" * 64
        caller["unit_fingerprint"] = unit_fingerprint(caller)
        with self.assertRaisesRegex(SharedSchemaError, "inconsistent expanded call"):
            validate_unit(caller)
        sites.clear()
        caller["unit_fingerprint"] = unit_fingerprint(caller)
        with self.assertRaisesRegex(SharedSchemaError, "incomplete expanded call"):
            validate_unit(caller)

    def test_stale_callee_or_missing_mir_cannot_supply_full_proof(self):
        caller, leaf = self.units["caller"], self.units["floor"]
        target = leaf["target_id"]
        item = {
            "binding": {"unit_fingerprint": leaf["unit_fingerprint"], "contract": leaf["contract"],
                        "external_assumptions": [], "fingerprint": "binding"},
            "outcome": "proved",
            "evidence_stages": {
                "source_to_model": {"status": "checked"},
                "source_contract": {"status": "checked", "kernel_log_sha256": "kernel"},
                "ir_to_rattle_mir": {"status": "checked", "selected_verdict": "verdict",
                                     "retained_artifacts": {"checked": "artifact"}},
            },
        }
        self.assertIn(target, _local_call_proofs(caller, {target: item}, "full"))
        incomplete = deepcopy(item)
        incomplete["evidence_stages"]["ir_to_rattle_mir"]["status"] = "unproved"
        self.assertFalse(_local_call_proofs(caller, {target: incomplete}, "full"))
        source = self.root / "src/lib.rs"
        source.write_text(SOURCE.replace("result == if x", "result >= if x"))
        new_caller = self.extract()["caller"]
        self.assertNotEqual(new_caller["freshness"]["dependency_fingerprint"],
                            caller["freshness"]["dependency_fingerprint"])
        self.assertFalse(_local_call_proofs(new_caller, {target: item}, "full"))
