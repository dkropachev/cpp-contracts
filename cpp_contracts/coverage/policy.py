"""Keep the initial backlog explicit and require ready contracts after changes."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.inventory import SourceContext
from cpp_contracts.inventory.extract import EXCLUDED_PARTS


class CoverageError(ValueError):
    pass


_LIMITS = (
    "passing policy is not whole-library annotation completeness",
    "ready annotations are not proofs",
    "unobserved files and unexamined configurations remain outside any completeness claim",
)


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def _profile_summary(profiles):
    return {
        "declared_profiles": [p["id"] for p in profiles],
        "examined_profiles": [p["id"] for p in profiles if p["status"] == "inventoried"],
        "unexamined_profiles": [p["id"] for p in profiles if p["status"] != "inventoried"],
    }


def source_files(report):
    """Audit actual in-scope files, including files absent from the compile DB."""
    root = Path(report["source_root"]).resolve()
    scope = report["scope"]
    excluded = set(scope.get("excluded_path_components", ()))
    if excluded != EXCLUDED_PARTS:
        raise CoverageError("inventory excluded_path_components differs from agreed exclusion policy")
    context = SourceContext(root, scope["include_prefixes"], exclude_prefixes=scope.get("exclude_prefixes", ()))
    extensions = {".h", ".hh", ".hpp", ".hxx", ".c", ".cc", ".cpp", ".cxx"}
    result = []
    for directory, directories, filenames in os.walk(root):
        directories[:] = [name for name in directories if name not in excluded and name != ".git"]
        for filename in filenames:
            path = Path(directory) / filename
            if path.suffix in extensions and not context.exclusion(str(path)):
                result.append(path.relative_to(root).as_posix())
    return sorted(result)


def snapshot(report, checked):
    if report.get("schema_version") != 1 or report.get("kind") != "source-inventory":
        raise CoverageError("requires schema-1 source-inventory")
    profiles = report["profiles"]
    if not profiles or len({p["id"] for p in profiles}) != len(profiles):
        raise CoverageError("requires distinct declared profiles")
    definitions = report.get("profile_definitions")
    if isinstance(definitions, dict) and "dialects" in definitions and "modes" in definitions:
        expected_declared = {f"{dialect}-{mode}" for dialect in definitions["dialects"]
                             for mode in definitions["modes"]}
        if {p["id"] for p in profiles} != expected_declared:
            raise CoverageError("inventory profiles differ from declared profile definitions")
    if not any(p["status"] == "inventoried" for p in profiles):
        raise CoverageError("no inventoried profiles")
    if any(p["status"] not in {"inventoried", "unexamined"} for p in profiles):
        raise CoverageError("failed inventory cannot establish coverage")
    if checked.get("status") != "passed":
        raise CoverageError("contract lint failed")
    if checked.get("toolchain_fingerprint") != report["toolchain"]["lock_fingerprint"]:
        raise CoverageError("lint and inventory toolchains differ")
    expected_profiles = [{"id": p["id"], "status": p["status"], "input_fingerprint": p.get("input_fingerprint")} for p in profiles]
    if checked.get("profiles") != expected_profiles:
        raise CoverageError("lint and inventory profiles differ")
    contracts = {}
    for item in checked["contracts"]:
        key = (item["profile_id"], item["target_id"])
        if key in contracts:
            raise CoverageError("duplicate lint binding")
        contracts[key] = item
    functions = []
    type_inputs = {}
    for item in checked["types"]:
        if item.get("proof_status", "unproved") != "unproved":
            raise CoverageError("type contract lint cannot assert proved status")
        type_inputs.setdefault(item["profile_id"], []).append(item)
    type_fingerprints = {p["id"]: digest(type_inputs.get(p["id"], [])) for p in profiles}
    for profile in profiles:
        identifiers = set()
        for entry in profile["functions"]:
            if entry["id"] in identifiers:
                raise CoverageError("duplicate inventory identity")
            identifiers.add(entry["id"])
            if entry.get("classification") not in {"definition", "declaration-only", "defaulted", "deleted"}:
                raise CoverageError("function requires explicit inventory classification")
            if entry.get("annotation_required") is not True:
                raise CoverageError("inventoried function must require annotation")
            key = (profile["id"], entry["id"])
            item = contracts.pop(key, None)
            if item is None:
                raise CoverageError("missing canonical function/profile contract")
            if item["status"] not in {"pending", "ready"}:
                raise CoverageError("unknown annotation state")
            if item.get("proof_status", "unproved") != "unproved":
                raise CoverageError("contract lint cannot assert proved status")
            if any(item[field] != entry[field] for field in ("source_fingerprint", "dependency_fingerprint")):
                raise CoverageError("lint and source fingerprints differ")
            # Type contracts, handwritten proof bytes and typed models are inputs,
            # even when only a shared type rather than this function was edited.
            inputs = {"source": entry["source_fingerprint"], "dependencies": entry["dependency_fingerprint"],
                      "classification": entry["classification"], "contract": item,
                      "types": type_fingerprints[profile["id"]],
                      "profile": profile.get("input_fingerprint"), "definitions": report["profile_definitions"],
                      "toolchain": report["toolchain"]["lock_fingerprint"]}
            functions.append({"target_id": entry["id"], "profile_id": profile["id"], "name": entry["qualified_name"],
                              "source": entry["owner"], "classification": entry["classification"],
                              "annotation_status": item["status"], "input_fingerprint": digest(inputs),
                              "source_fingerprint": entry["source_fingerprint"],
                              "dependency_fingerprint": entry["dependency_fingerprint"]})
    if contracts:
        raise CoverageError("lint contains contracts outside the inventory")
    files = source_files(report)
    scope_profiles = []
    for profile in profiles:
        observed = {entry["owner"]["file"] for entry in profile["functions"]}
        for tu in profile["translation_units"]:
            if tu["status"] == "parsed":
                observed.add(tu["file"])
            for dependency in tu.get("dependencies", ()):
                observed.add(dependency["path"])
        scope_profiles.append({"id": profile["id"], "status": profile["status"], "reason": profile.get("reason"),
                               "input_fingerprint": profile.get("input_fingerprint"),
                               "function_count": len(profile["functions"]),
                               "unobserved_source_files": [name for name in files if name not in observed]})
    return {"source_revision": report.get("source_revision"), "source_dirty": report.get("source_dirty"),
            "profile_definitions": report["profile_definitions"],
            **_profile_summary(scope_profiles), "profiles": scope_profiles,
            "scope": report["scope"], "source_files": files, "functions": functions,
            "toolchain_fingerprint": report["toolchain"]["lock_fingerprint"]}


def synchronized_ancestor(report, record):
    try:
        revision = record["baseline"]["sha"]
        repository = record["baseline"]["repository"]
        if not re.fullmatch(r"[0-9a-f]{40}", revision) or not repository or not record["synchronization"]["method"]:
            raise CoverageError("invalid fork synchronization record")
        upstream = record["upstream"]["sha"]
        if not re.fullmatch(r"[0-9a-f]{40}", upstream):
            raise CoverageError("invalid synchronized upstream revision")
        git = ["git", "-c", "safe.directory=" + report["source_root"], "-C", report["source_root"]]
        for ancestor, descendant in ((upstream, revision), (revision, "HEAD")):
            result = subprocess.run([*git, "merge-base", "--is-ancestor", ancestor, descendant],
                                    capture_output=True, timeout=30)
            if result.returncode:
                raise CoverageError("source checkout does not descend from the recorded fork synchronization")
    except (KeyError, TypeError, OSError, subprocess.TimeoutExpired) as error:
        raise CoverageError("requires a usable fork synchronization record and Git checkout") from error
    return {"repository": repository, "revision": revision, "record_fingerprint": digest(record)}


def bootstrap(report, synchronization, *, library=None):
    """Scaffold only after recorded synchronization; freeze the initial backlog.

    Persist this result once under version control. Replacing it is an explicit
    policy reset, never an automatic response to a failing completion gate.
    """
    synchronized = synchronized_ancestor(report, synchronization)
    created = scaffold(report, library=library)
    checked = lint(report, library=library)
    result = {"schema_version": 1, "kind": "annotation-baseline", "synchronization": synchronized,
              **snapshot(report, checked)}
    result["baseline_fingerprint"] = digest(result)
    return result, created


def check(report, baseline, *, library=None):
    """Reparse/lint current source and compare it with the immutable backlog."""
    return _check(report, baseline, library=library)


def _check(report, baseline, *, library, lint_results=None):
    """Optionally expose the fresh lint to the CLI for retention."""
    if baseline.get("schema_version") != 1 or baseline.get("kind") != "annotation-baseline":
        raise CoverageError("requires schema-1 annotation-baseline")
    if baseline.get("baseline_fingerprint") != digest({k: v for k, v in baseline.items() if k != "baseline_fingerprint"}):
        raise CoverageError("baseline fingerprint mismatch")
    checked = lint(report, library=library)
    if lint_results is not None:
        lint_results.append(checked)
    if checked["status"] != "passed":
        reasons = {p["id"]: p.get("reason") for p in report["profiles"]}
        failed_profiles = [{"id": p["id"], "status": p["status"],
                            "reason": p.get("reason", reasons.get(p["id"])),
                            "input_fingerprint": p.get("input_fingerprint")}
                           for p in checked.get("profiles", report["profiles"])]
        return {"schema_version": 1, "kind": "annotation-coverage", "status": "failed",
                "diagnostics": checked["diagnostics"], "lint": checked,
                "scope": report["scope"], "profile_definitions": report["profile_definitions"],
                **_profile_summary(failed_profiles), "profiles": failed_profiles,
                "whole_library_status": report["scope"]["whole_library_status"],
                "annotation_completeness": "unknown", "proof_status": "unproved", "functions": [],
                "limits": list(_LIMITS)}
    current = snapshot(report, checked)
    previous = {(f["profile_id"], f["target_id"]): f for f in baseline["functions"]}
    diagnostics, functions = [], []
    # Scope restrictions must not remove an old pending obligation silently.
    if current["scope"] != baseline["scope"]:
        diagnostics.append({"code": "scope-changed", "message": "inventory scope changed; review the coverage boundary explicitly"})
    for function in current["functions"]:
        prior = previous.get((function["profile_id"], function["target_id"]))
        unchanged = bool(prior and prior["input_fingerprint"] == function["input_fingerprint"])
        backlog = function["annotation_status"] == "pending" and unchanged and prior["annotation_status"] == "pending"
        completion = "backlog" if backlog else "complete" if function["annotation_status"] == "ready" else "required"
        if completion == "required":
            diagnostics.append({"code": "completion-required", "target_id": function["target_id"],
                                "profile_id": function["profile_id"], "source": function["source"],
                                "message": "new or changed function requires a ready annotation"})
        functions.append({**function, "completion": completion, "review_status": "unchanged" if unchanged else "invalidated",
                          "review_input_fingerprint": function["input_fingerprint"],
                          "proof_input_fingerprint": function["input_fingerprint"], "proof_status": "unproved"})
    present = {(f["profile_id"], f["target_id"]) for f in functions}
    for prior in baseline["functions"]:
        if (prior["profile_id"], prior["target_id"]) not in present:
            diagnostics.append({"code": "function-unexamined", "target_id": prior["target_id"],
                                "profile_id": prior["profile_id"], "source": prior["source"],
                                "message": "baseline function disappeared; review deletion or inventory visibility explicitly"})
    new_files = set(current["source_files"]) - set(baseline["source_files"])
    for profile in current["profiles"]:
        if profile["status"] == "inventoried":
            for filename in sorted(new_files.intersection(profile["unobserved_source_files"])):
                diagnostics.append({"code": "new-unobserved-source", "profile_id": profile["id"],
                                    "source": {"file": filename}, "message": "new in-scope source has not been inventoried"})
    current_profiles = {p["id"]: p for p in current["profiles"]}
    for old in baseline["profiles"]:
        new = current_profiles.get(old["id"])
        if old["status"] == "inventoried" and (new is None or new["status"] != "inventoried"):
            diagnostics.append({"code": "profile-unexamined", "profile_id": old["id"],
                                "message": "a previously inventoried profile is now unexamined"})
    counts = {state: sum(f["completion"] == state for f in functions) for state in ("backlog", "complete", "required")}
    completeness = ("incomplete" if counts["required"] else "backlog" if counts["backlog"]
                    else "complete-in-inventoried-inputs")
    return {"schema_version": 1, "kind": "annotation-coverage", "status": "failed" if diagnostics else "passed",
            "diagnostics": diagnostics, **{k: v for k, v in current.items() if k != "functions"},
            "whole_library_status": current["scope"]["whole_library_status"],
            "annotation_completeness": completeness,
            "counts": counts,
            "proof_status": "unproved", "functions": functions,
            "limits": list(_LIMITS)}
