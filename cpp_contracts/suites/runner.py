"""Require real positive and negative source results for every suite obligation.

This module selects results from a fresh invocation of the common verifier. It
never imports historical proof reports, interprets source, or runs proof tools.
"""

from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification import verify


class SuiteError(ValueError):
    pass


@dataclass(frozen=True)
class Case:
    name: str
    target_id: str
    profile_id: str
    areas: tuple[str, ...]
    expected_outcome: str = "proved"
    external_assumptions: tuple[str, ...] = ()


@dataclass(frozen=True)
class Suite:
    name: str
    required_areas: tuple[str, ...]
    cases: tuple[Case, ...]
    progress_premises: tuple[str, ...] = ()

    def validate(self):
        def strings(values):
            return type(values) is tuple and all(type(value) is str and value for value in values)
        if (type(self.name) is not str or not strings(self.required_areas)
                or type(self.cases) is not tuple or not strings(self.progress_premises)):
            raise SuiteError("suite collections must be immutable tuples of nonempty strings")
        if not self.name or not self.required_areas or not self.cases:
            raise SuiteError("a suite needs a name, required semantic areas and cases")
        if len(set(self.required_areas)) != len(self.required_areas):
            raise SuiteError("duplicate required semantic area")
        names, targets, positive_areas = set(), set(), set()
        negative = False
        for case in self.cases:
            if (type(case) is not Case or not all(type(value) is str and value
                    for value in (case.name, case.target_id, case.profile_id))
                    or not strings(case.areas) or not case.areas or not strings(case.external_assumptions)) :
                raise SuiteError("each case needs a name, canonical target, profile and semantic areas")
            key = (case.profile_id, case.target_id)
            if case.name in names or key in targets:
                raise SuiteError("duplicate case name or canonical target/profile")
            names.add(case.name)
            targets.add(key)
            if len(set(case.areas)) != len(case.areas) or not set(case.areas) <= set(self.required_areas):
                raise SuiteError("case has duplicate or undeclared semantic areas")
            if case.expected_outcome not in {"proved", "conditional", "violated"}:
                raise SuiteError("cases require a checked positive result or checked counterevidence")
            if case.expected_outcome == "conditional" and not case.external_assumptions:
                raise SuiteError("a conditional case must name its external assumptions")
            if case.expected_outcome == "proved" and case.external_assumptions:
                raise SuiteError("a proved positive case cannot declare external assumptions")
            if len(set(case.external_assumptions)) != len(case.external_assumptions):
                raise SuiteError("duplicate external assumption")
            if case.expected_outcome == "violated":
                negative = True
            else:
                positive_areas.update(case.areas)
        if positive_areas != set(self.required_areas):
            raise SuiteError("every required area needs a positive source proof case")
        if not negative:
            raise SuiteError("a proof suite needs a negative source fixture with checked counterevidence")


def _select(suite, verification, ir):
    """Selection policy only; callers must first perform fresh verification."""
    targets = {}
    definitions = {}
    for profile in verification["profiles"]:
        for function in profile["functions"]:
            key = (profile["id"], function["target_id"])
            if key in targets:
                raise SuiteError("verification returned duplicate canonical target/profile")
            targets[key] = function
    for profile in ir["profiles"]:
        for function in profile["functions"]:
            definitions[(profile["id"], function["id"])] = function
    full = verification["kind"] == "checked-verification" and verification["proof_scope"] == "full"
    cases = []
    for case in suite.cases:
        key = (case.profile_id, case.target_id)
        function, definition = targets.get(key), definitions.get(key)
        result = {"case": asdict(case), "status": "incomplete"}
        cases.append(result)
        if function is None or definition is None:
            result["reason"] = "canonical target/profile was not freshly examined"
            continue
        checks = function["checks"]
        result.update(verification=function, dependencies=definition["dependencies"],
                      closure_status=definition["closure_status"], source_obligations=definition["obligations"])
        actual_assumptions = function["binding"]["external_assumptions"]
        complete_checks = bool(checks) and all(check["status"] == "checked" for check in checks.values())
        source_checked = checks.get("source_contract", {}).get("status") == "checked"
        kernel_checked = checks.get("source_contract_kernel", {}).get("status") == "checked"
        mir_checked = checks.get("ir_to_rattle_mir", {}).get("status") == "checked"
        common = (full and function["annotation_status"] == "ready" and mir_checked
                  and definition["closure_status"] == "extracted"
                  and not any(dependency["used_as_axiom"] for dependency in definition["dependencies"])
                  and sorted(actual_assumptions) == sorted(case.external_assumptions)
                  and function["outcome"] == case.expected_outcome)
        if case.expected_outcome == "violated":
            witness = function.get("counterevidence", {})
            accepted = common and witness.get("status") == "checked"
            result["reason"] = "negative fixture requires checked counterevidence and MIR correspondence"
        else:
            accepted = common and complete_checks and source_checked and kernel_checked
            result["reason"] = "positive fixture requires all actual source, kernel and MIR checks"
        if accepted:
            result.update(status="passed", reason="fresh checked result matches the declared case")
    backlog = [{"profile_id": profile["id"], "target_id": function["target_id"],
                "source": function["source"], "annotation_status": function["annotation_status"],
                "outcome": function["outcome"], "reason": function.get("reason")}
               for profile in verification["profiles"] for function in profile["functions"]
               if function["annotation_status"] != "ready"]
    return {"schema_version": 1, "kind": "source-proof-suite", "suite": asdict(suite),
            "status": "passed" if cases and all(case["status"] == "passed" for case in cases) else "incomplete",
            "cases": cases, "annotation_backlog": backlog,
            "profiles": [{"id": p["id"], "status": p["status"], "reason": p["reason"]} for p in verification["profiles"]],
            "trusted_components": verification["trusted_components"],
            "external_assumptions": verification["external_assumptions"],
            "progress": {"status": "unproved", "premises": list(suite.progress_premises),
                         "reason": "safety suite results do not establish eventual completion or termination"}}


def run_suite(suite, source_root, compilation_database, profiles, toolchain_lock,
              output_directory, tools, **options):
    """Run the shared full verifier once, retain its complete report, select cases.

    Strategies are concrete installed objects passed to the common verifier;
    suite inputs cannot load code or replace the checker. No assessment mode or
    supplied proof report can satisfy this API.
    """
    if type(suite) is not Suite:
        raise SuiteError("a concrete Suite is required")
    suite.validate()
    if "proof_scope" in options:
        raise SuiteError("suite acceptance always requires full verification")
    root = Path(source_root).resolve(strict=True)
    output = Path(output_directory).resolve()
    if not output.is_relative_to(root / "build") or output == root / "build":
        raise SuiteError("suite output must be inside the original source build directory")
    if output.exists():
        raise SuiteError("suite output must be fresh")
    output.mkdir(parents=True)
    implementation = {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                      for path in sorted(Path(__file__).parent.glob("*.py"))}
    plan = asdict(suite)
    (output / "suite.json").write_text(json.dumps(plan, indent=2) + "\n")
    verification = verify(source_root, compilation_database, profiles, toolchain_lock,
                          output / "verification", tools, **options)
    if implementation != {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                           for path in sorted(Path(__file__).parent.glob("*.py"))} or digest(plan) != digest(asdict(suite)):
        raise SuiteError("suite implementation or plan changed during verification")
    ir_path = output / "verification/input-ir.json"
    report = _select(suite, verification, json.loads(ir_path.read_text()))
    report["suite_fingerprint"] = digest(plan)
    report["suite_implementation"] = implementation
    report["verification_artifacts"] = {
        path.relative_to(output).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in (ir_path, output / "verification/input-contracts.json", output / "verification/report.json")}
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
