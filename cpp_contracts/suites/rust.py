"""Run a Cargo-selected safety suite against fresh full verification results."""

from dataclasses import asdict
import hashlib
from pathlib import Path

from ..runs import read_json, write_json
from ..rust_frontend import extract_rust_shared_input
from ..rust_frontend.inventory import inventory_from_bundle
from ..shared.schema import canonical_digest
from ..shared.verify import verify_shared_source
from ..verification.check import _fresh_preset_cache
from .provenance import assert_build_directory_path
from .runner import Suite, SuiteError, _check_negative, _check_positive


def _check_case(case, unit, item, profile):
    binding = item["binding"]
    receipt = unit["source_receipt"]
    if (item["target_id"] != case.target_id or item["outcome"] != case.expected_outcome
            or binding["unit_fingerprint"] != unit["unit_fingerprint"]
            or binding["source_receipt"] != receipt or binding["profile_id"] != case.profile_id
            or binding["profile_configuration"] != profile["configuration"]
            or binding["external_assumptions"] != list(case.external_assumptions)):
        return False, "outcome, assumptions or source binding differs from the case"
    if (receipt["language"] != "rust" or any(
        receipt.get(key) != profile["configuration"][key]
        for key in ("crate_name", "package", "profile_name", "features", "mir_stage",
                    "target_triple", "pointer_width", "rustc_args_sha256", "overflow_checks", "opt_level")
    )):
        return False, "Rust source receipt does not match selected Cargo configuration"
    stages = item["evidence_stages"]
    mir = stages["ir_to_rattle_mir"]
    if (stages["source_to_model"]["status"] != "checked"
            or stages["source_to_model"]["receipt"] != receipt
            or mir["status"] != "checked" or not mir["selected_verdict"] or not mir["retained_artifacts"]):
        return False, "missing checked source or Rattle correspondence"
    witness = item.get("counterevidence")
    if case.expected_outcome == "violated":
        return _check_negative(item["checks"], witness,
                               expected_failed_obligation=case.expected_failed_obligation,
                               obligations=[{"id": "source_contract"}])
    return _check_positive(item["checks"], witness)


def _implementation():
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(Path(__file__).parent.glob("*.py"))}


def run_rust_suite(suite, manifest_path, toolchain_lock, output_directory, tools, *,
                   counterexamples, **selection):
    """Check one package/profile. Only the installed Cargo frontend can supply evidence."""
    if type(suite) is not Suite:
        raise SuiteError("a concrete Suite is required")
    suite.validate(language="rust")
    expected = {(c.profile_id, c.target_id) for c in suite.cases}
    negatives = {c.target_id for c in suite.cases if c.expected_outcome == "violated"}
    if not isinstance(counterexamples, dict) or set(counterexamples) != negatives:
        raise SuiteError("provide concrete arguments for exactly the negative Rust cases")
    if not selection.get("force_rebuild", True):
        raise SuiteError("Rust suites require fresh extraction")
    root = Path(manifest_path).resolve(strict=True).parent
    output = assert_build_directory_path(root, output_directory, require_fresh=True, error_cls=SuiteError)
    output.mkdir(parents=True)
    plan = {"suite": asdict(suite), "counterexamples": counterexamples}
    plan_hash = canonical_digest(plan)
    implementation = _implementation()
    write_json(output / "suite.json", plan)

    def extract():
        bundle = extract_rust_shared_input(manifest_path, include_uncontracted=True, **selection)
        if not bundle["source_revision"] or bundle["source_dirty"] is not False:
            raise SuiteError("Rust suites require a clean source revision")
        inventory = inventory_from_bundle(bundle)
        write_json(output / "inventory.json", inventory)
        # Bind even skipped and pending rows while keeping per-case proof projects small.
        bundle["metadata"]["inventory_digest"] = canonical_digest(inventory)
        found = set()
        for profile in bundle["profiles"]:
            selected = [u for u in profile["units"] if (profile["id"], u["target_id"]) in expected]
            found.update((profile["id"], u["target_id"]) for u in selected)
            dependencies = {site["target_id"] for u in selected for site in u["source_receipt"].get("expanded_calls", ())}
            profile["units"] = [u for u in profile["units"] if u["target_id"] in dependencies
                                or (profile["id"], u["target_id"]) in expected]
        if found != expected:
            raise SuiteError(f"missing selected Rust definitions: {sorted(expected - found)}")
        return bundle

    with _fresh_preset_cache(output / "verification", suite=True):
        verification = verify_shared_source(
            extract, toolchain_lock, output / "verification", tools, counterexamples=counterexamples,
        )
    if implementation != _implementation() or canonical_digest(plan) != plan_hash:
        raise SuiteError("suite implementation or plan changed during verification")
    bundle = read_json(output / "verification/shared-input.json")
    inventory = read_json(output / "inventory.json")
    if (verification["inputs_fingerprint"] != canonical_digest(bundle)
            or bundle["metadata"]["inventory_digest"] != canonical_digest(inventory)):
        raise SuiteError("retained Rust inventory or proof inputs changed")
    profiles = {p["id"]: p for p in bundle["profiles"]}
    results = {(p["id"], item["target_id"]): item
               for p in verification["profiles"] for item in p["functions"]}
    cases = []
    for case in suite.cases:
        profile = profiles[case.profile_id]
        unit = next(u for u in profile["units"] if u["target_id"] == case.target_id)
        item = results[case.profile_id, case.target_id]
        passed, reason = _check_case(case, unit, item, profile)
        cases.append({**asdict(case), "outcome": item["outcome"], "passed": passed,
                      "reason": item.get("reason") or reason, "source": unit["source"],
                      "qualified_name": unit["qualified_name"], "dependencies": unit["dependencies"],
                      "binding": item["binding"], "evidence_stages": item["evidence_stages"],
                      "counterevidence": item.get("counterevidence")})
    report = {
        "kind": "rust-proof-suite", "schema_version": 1, "name": suite.name,
        "passed": all(row["passed"] for row in cases), "cases": cases,
        "source_revision": bundle["source_revision"], "suite_fingerprint": plan_hash,
        "suite_implementation": implementation, "verification_digest": canonical_digest(verification),
        "inventory_digest": canonical_digest(inventory),
        "profiles": [{k: v for k, v in p.items() if k != "definitions"} for p in inventory["profiles"]],
        "area_coverage": {area: [row["name"] for row in cases if area in row["areas"]]
                          for area in suite.required_areas},
        "progress": {"discharged_by_safety_suite": False, "premises": suite.progress_premises,
                     "scheduling_premises": [asdict(p) for p in suite.scheduling_premises]},
        "trusted_components": verification["trusted_components"],
        "guarantee_level": verification["guarantee_level"],
    }
    write_json(output / "report.json", report)
    return report
