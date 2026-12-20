"""Present retained results without promoting historical records to current proofs."""

from .runs import RunError, load_run


OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")
PROFILE_STATES = {"inventoried", "extracted", "checked", "unexamined", "unsupported", "tool-error"}
KINDS = {"source-inventory", "contract-scaffold", "contract-lint", "annotation-coverage",
         "checked-verification", "verification-ir", "ci-baseline", "ci-test-execution"}


def objects(value, field):
    if not isinstance(value, list) or any(not isinstance(row, dict) for row in value):
        raise RunError(field + " must be an array of objects")
    return value


def overview(report):
    kind = report.get("kind")
    if report.get("schema_version") != 1 or kind not in KINDS:
        raise RunError("unknown report kind or schema")
    result = {"kind": kind, "status": report.get("status"), "profiles": []}
    if kind in {"contract-scaffold", "ci-baseline", "ci-test-execution"}:
        return result
    profiles = objects(report.get("profiles"), "profiles")
    if not profiles or len({p.get("id") for p in profiles if isinstance(p.get("id"), str)}) != len(profiles):
        raise RunError("profiles require distinct string IDs")
    for profile in profiles:
        if profile.get("status") not in PROFILE_STATES:
            raise RunError("unknown profile status")
        row = {"id": profile["id"], "status": profile["status"], "reason": profile.get("reason")}
        if kind in {"source-inventory", "verification-ir", "checked-verification"}:
            functions = objects(profile.get("functions"), "profile functions")
            row["function_count"] = len(functions)
            if kind == "checked-verification":
                row["proof_outcomes"] = {outcome: 0 for outcome in OUTCOMES}
                row["annotations"] = {"pending": 0, "ready": 0}
                for function in functions:
                    outcome, annotation = function.get("outcome"), function.get("annotation_status")
                    if outcome not in OUTCOMES or annotation not in {"pending", "ready"}:
                        raise RunError("unknown proof outcome or annotation state")
                    if not isinstance(function.get("binding"), dict):
                        raise RunError("verification function lacks its source/proof binding")
                    row["proof_outcomes"][outcome] += 1
                    row["annotations"][annotation] += 1
        result["profiles"].append(row)
    if kind == "contract-lint":
        contracts = objects(report.get("contracts"), "contracts")
        by_profile = {p["id"]: p for p in result["profiles"]}
        for profile in by_profile.values():
            profile["annotations"] = {"pending": 0, "ready": 0}
        for contract in contracts:
            if contract.get("profile_id") not in by_profile or contract.get("status") not in {"pending", "ready"}:
                raise RunError("contract has unknown profile or annotation state")
            by_profile[contract["profile_id"]]["annotations"][contract["status"]] += 1
    if kind == "annotation-coverage":
        result["annotation_completeness"] = report.get("annotation_completeness")
        result["counts"] = report.get("counts")
        result["whole_library_status"] = report.get("whole_library_status")
    if "diagnostics" in report:
        result["diagnostics"] = objects(report["diagnostics"], "diagnostics")
    return result


def summarize(directory):
    manifest, artifacts = load_run(directory)
    omitted = [name for name, report in artifacts.items()
               if manifest["state"] != "completed" and report.get("kind") == "checked-verification"]
    artifacts = {name: report for name, report in artifacts.items() if name not in omitted}
    stages = [{"artifact": name, **overview(report)} for name, report in artifacts.items()]
    return {"schema_version": 1, "kind": "contract-work-report", "run": manifest,
            "evidence_state": "recorded-not-revalidated" if manifest["state"] == "completed" else "incomplete-run",
            "current_source_status": "not-revalidated", "current_proof_status": "unproved",
            "limits": ["reading a report does not rerun extraction or proof checking",
                       "digests detect artifact changes; they do not prove semantic correctness or authenticity",
                       "annotation readiness and coverage are separate from proof outcomes",
                       "unexamined profiles have no completeness or proof claim"],
            "omitted_partial_proof_artifacts": omitted, "stages": stages, "artifacts": artifacts}


def render_text(report):
    run = report["run"]
    lines = ["Recorded run; current source and proofs have not been revalidated.",
             f"{run['command']}: {run['state']} (exit {run.get('exit_code', 'not completed')})",
             "Source: " + run["source_root"]]
    if run.get("diagnostic"):
        lines.append(run["diagnostic"])
    for stage in report["stages"]:
        lines.append(stage["kind"] + ": " + str(stage["status"] or "recorded"))
        for profile in stage["profiles"]:
            text = "  " + profile["id"] + ": " + profile["status"]
            if "function_count" in profile:
                text += ", " + str(profile["function_count"]) + " functions"
            if "annotations" in profile:
                text += ", annotations " + ", ".join(f"{key}={value}" for key, value in profile["annotations"].items())
            if "proof_outcomes" in profile:
                text += ", recorded proofs " + ", ".join(f"{key}={value}" for key, value in profile["proof_outcomes"].items())
            if profile.get("reason"):
                text += " (" + str(profile["reason"]) + ")"
            lines.append(text)
        for diagnostic in stage.get("diagnostics", []):
            source = diagnostic.get("source") or {}
            location = str(source.get("file", "<input>")) + ":" + str(source.get("line", 1))
            lines.append("  " + location + ": " + str(diagnostic.get("code", "diagnostic")) + ": " + str(diagnostic.get("message", "")))
    return "\n".join(lines) + "\n"
