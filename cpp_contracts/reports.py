"""Present retained results without promoting historical records to current proofs."""

import re

from .runs import RunError, load_run


OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")
PROFILE_STATES = {"inventoried", "extracted", "checked", "unexamined", "unsupported", "tool-error"}
KINDS = {"source-inventory", "contract-scaffold", "contract-lint", "annotation-coverage",
         "checked-verification", "source-contract-assessment", "verification-ir", "ci-baseline", "ci-test-execution",
         "source-suite-plan", "source-proof-suite", "proof-resource-preflight", "durable-inventory-reference",
         "shared-verification-input", "shared-verification-report", "incremental-verification-index"}
PROOF_KINDS = {"checked-verification", "source-contract-assessment", "source-proof-suite", "shared-verification-report"}
INCOMPLETE_OMITTED_KINDS = PROOF_KINDS | {"incremental-verification-index"}


def _is_hex64(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def objects(value, field):
    if not isinstance(value, list) or any(not isinstance(row, dict) for row in value):
        raise RunError(field + " must be an array of objects")
    return value


def overview(report, ir=None, shared_input=None):
    kind = report.get("kind")
    versions = {1, 2, 4, 5, 6} if kind == "verification-ir" else {1}
    if type(report.get("schema_version")) is not int or report["schema_version"] not in versions or kind not in KINDS:
        raise RunError("unknown report kind or schema")
    if kind == "verification-ir" and report["schema_version"] in {4, 5, 6}:
        from .lifetime.schema import validate
        version = report["schema_version"]
        validate(report, schema_version=version, semantics=f"cpp-contracts.record-lifetime-cpp23.v{version}")
    if kind == "verification-ir" and report["schema_version"] in {1, 2}:
        # Historical dialect readers check identities, not every old node rule.
        if not isinstance(report.get("semantics"), str) or not report["semantics"]:
            raise RunError("historical IR lacks its semantics identity")
        if (not isinstance(report.get("implementation"), dict)
                or not isinstance(report["implementation"].get("fingerprint"), str)
                or not re.fullmatch(r"[0-9a-f]{64}", report["implementation"]["fingerprint"])):
            raise RunError("historical IR lacks its implementation identity")
    result = {"kind": kind, "status": report.get("status"), "profiles": []}
    if kind == "durable-inventory-reference":
        summary = report["summary"]
        result.update(source_revision=summary["source_revision"], source_dirty=summary["source_dirty"],
                      scope=summary["scope"], profiles=summary["profiles"], location=report["location"],
                      manifest_fingerprint=report["manifest_fingerprint"],
                      logical_report_sha256=report["logical_report_sha256"], proof_status="unproved")
        return result
    for key in ("schema_version", "semantics", "language", "guarantee_level", "source_to_model",
                "source_revision", "source_dirty", "proof_scope", "external_assumptions",
                "trusted_components", "progress", "backend", "checked_targets", "selected_definitions",
                "native_lifecycle_owners", "source_evidence", "incremental"):
        if key in report:
            result[key] = report[key]
    if "progress" in result and not isinstance(result["progress"], (str, dict)):
        raise RunError("unknown progress record")
    if kind == "source-suite-plan":
        if not isinstance(report.get("suite"), dict):
            raise RunError("suite plan requires its declarative suite")
        result["suite"] = report["suite"]
        return result
    if kind == "proof-resource-preflight":
        if report.get("status") not in {"passed", "failed", "tool-error"} or report.get("scope") not in {"host", "container"}:
            raise RunError("unknown resource preflight scope or status")
        if (not isinstance(report.get("failures", []), list)
                or any(not isinstance(f, str) for f in report.get("failures", []))
                or not isinstance(report.get("diagnostic", ""), str)):
            raise RunError("malformed resource preflight diagnostics")
        for key in ("scope", "failures", "diagnostic", "effective_cpus", "effective_memory_limit_bytes"):
            if key in report:
                result[key] = report[key]
        return result
    if kind == "source-proof-suite":
        if report.get("status") not in {"passed", "incomplete"} or not isinstance(report.get("suite"), dict):
            raise RunError("unknown proof suite status or missing suite plan")
        cases = objects(report.get("cases"), "suite cases")
        if not cases or any(c.get("status") not in {"passed", "incomplete"}
                            or not isinstance(c.get("case"), dict) for c in cases):
            raise RunError("suite cases require explicit passed/incomplete states")
        progress = report.get("progress")
        if (not isinstance(progress, dict) or progress.get("status") != "unproved"
                or progress.get("discharged_by_safety_suite") is True):
            raise RunError("proof suite safety does not establish progress")
        result.update(suite=report["suite"], cases=cases,
                      annotation_backlog=objects(report.get("annotation_backlog"), "suite annotation backlog"))
        if "incomplete_dependencies" in report:
            result["incomplete_dependencies"] = objects(
                report["incomplete_dependencies"], "suite incomplete dependencies"
            )
        for key in ("area_coverage", "core_seastar_coverage", "backlog_summary", "dependency_summary",
                    "differential_traces"):
            if key in report:
                if not isinstance(report[key], dict):
                    raise RunError(f"malformed suite {key}")
                result[key] = report[key]
        traces = result.get("differential_traces")
        if traces is not None and (traces.get("certifies_correspondence") is not False
                                   or traces.get("proof_status") != "unproved"):
            raise RunError("differential traces cannot certify correspondence or proof status")
    if kind == "incremental-verification-index":
        profiles_map = report.get("profiles")
        if not isinstance(profiles_map, dict):
            raise RunError("incremental index requires a profiles mapping")
        result["profiles"] = [
            {"id": pid, "status": p.get("status", "extracted"), "function_count": len(p.get("units", {}))}
            for pid, p in sorted(profiles_map.items())
            if isinstance(p, dict)
        ]
        result["global_env_fingerprint"] = report.get("global_env_fingerprint")
        return result
    if kind == "contract-scaffold":
        result["created"] = report.get("created", [])
        result["proof_status"] = report.get("proof_status", "unproved")
        return result
    if kind == "ci-baseline":
        for key in ("revision", "path", "sha256"):
            if key in report:
                result[key] = report[key]
        return result
    if kind == "ci-test-execution":
        for key in ("suite", "tests_selected", "tests_run", "proof_selection"):
            if key in report:
                result[key] = report[key]
        for field in ("skipped", "failures", "errors", "expected_failures"):
            if isinstance(report.get(field), list):
                result[field + "_count"] = len(report[field])
        return result
    profiles = objects(report.get("profiles"), "profiles")
    if not profiles or len({p.get("id") for p in profiles if isinstance(p.get("id"), str)}) != len(profiles):
        raise RunError("profiles require distinct string IDs")
    for profile in profiles:
        if profile.get("status") not in PROFILE_STATES:
            raise RunError("unknown profile status")
        row = {"id": profile["id"], "status": profile["status"], "reason": profile.get("reason")}
        if kind == "shared-verification-input":
            units = objects(profile.get("units"), "profile units")
            row["function_count"] = len(units)
        if kind in {"source-inventory", "verification-ir", "checked-verification", "source-contract-assessment", "shared-verification-report"}:
            functions = objects(profile.get("functions"), "profile functions")
            if kind == "verification-ir":
                if any(not isinstance(f.get("id"), str) or not f["id"] for f in functions):
                    raise RunError("IR functions require explicit identities")
                if len({f["id"] for f in functions}) != len(functions):
                    raise RunError("IR function identities must be distinct")
            row["function_count"] = len(functions)
            if kind in PROOF_KINDS:
                row["proof_outcomes"] = {outcome: 0 for outcome in OUTCOMES}
                row["annotations"] = {"pending": 0, "ready": 0}
                row["functions"] = []
                for function in functions:
                    outcome, annotation = function.get("outcome"), function.get("annotation_status")
                    if outcome not in OUTCOMES or annotation not in {"pending", "ready"}:
                        raise RunError("unknown proof outcome or annotation state")
                    if not isinstance(function.get("binding"), dict):
                        raise RunError("verification function lacks its source/proof binding")
                    row["proof_outcomes"][outcome] += 1
                    row["annotations"][annotation] += 1
                    detail = {key: function.get(key) for key in
                              ("target_id", "qualified_name", "source", "annotation_status", "outcome", "reason", "obligations")}
                    if "cache_status" in function:
                        detail["cache_status"] = function.get("cache_status")
                    if "reused" in function:
                        detail["reused"] = function.get("reused")
                    binding = function["binding"]
                    detail.update(source_revision=binding.get("source_revision"), source_dirty=binding.get("source_dirty"),
                                  external_assumptions=binding.get("external_assumptions", []),
                                  checks={key: value.get("status") for key, value in function.get("checks", {}).items()})
                    if "evidence_stages" in function:
                        detail["evidence_stages"] = function["evidence_stages"]
                    if kind == "shared-verification-report":
                        unit_candidates = [
                            u for p in (shared_input or {}).get("profiles", []) if p.get("id") == profile["id"]
                            for u in p.get("units", []) if u.get("target_id") == function["target_id"]
                        ]
                        binding_fresh = binding.get("freshness") if isinstance(binding.get("freshness"), dict) else {}
                        unit_fresh = (
                            unit_candidates[0].get("freshness")
                            if len(unit_candidates) == 1 and isinstance(unit_candidates[0].get("freshness"), dict)
                            else {}
                        )
                        if (
                            len(unit_candidates) == 1
                            and _is_hex64(binding.get("unit_fingerprint"))
                            and unit_candidates[0].get("unit_fingerprint") == binding["unit_fingerprint"]
                            and all(
                                _is_hex64(binding_fresh.get(key)) and unit_fresh.get(key) == binding_fresh[key]
                                for key in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint")
                            )
                        ):
                            detail.update(
                                dependency_status=unit_candidates[0].get("closure_status"),
                                dependencies=unit_candidates[0].get("dependencies", []),
                            )
                        else:
                            detail.update(dependency_status="not-recorded", dependencies=[])
                    else:
                        candidates = [f for p in (ir or {}).get("profiles", []) if p.get("id") == profile["id"]
                                      for f in p.get("functions", []) if f.get("id") == function["target_id"]]
                        if len(candidates) == 1 and all(_is_hex64(binding.get(key)) and candidates[0].get(key) == binding[key]
                            for key in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint")):
                            detail.update(dependency_status=candidates[0].get("closure_status"),
                                          dependencies=candidates[0].get("dependencies", []))
                        else:
                            detail.update(dependency_status="not-recorded", dependencies=[])
                    row["functions"].append(detail)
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
        result["proof_status"] = report.get("proof_status", "unproved")
    if "diagnostics" in report:
        result["diagnostics"] = objects(report["diagnostics"], "diagnostics")
    return result


def summarize(directory):
    manifest, artifacts = load_run(directory)
    omitted = [name for name, report in artifacts.items()
               if manifest["state"] != "completed" and report.get("kind") in INCOMPLETE_OMITTED_KINDS]
    artifacts = {name: report for name, report in artifacts.items() if name not in omitted}
    stages = [
        {"artifact": name, **overview(report, artifacts.get("ir.json"), artifacts.get("shared-input.json"))}
        for name, report in artifacts.items()
    ]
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
    if report.get("omitted_partial_proof_artifacts"):
        lines.append("Omitted partial proof artifacts: " + ", ".join(report["omitted_partial_proof_artifacts"]))
    for stage in report["stages"]:
        lines.append(stage["kind"] + ": " + str(stage["status"] or "recorded"))
        if stage.get("language"):
            lines.append("  language: " + str(stage["language"]))
        if stage.get("guarantee_level"):
            lines.append("  guarantee level: " + str(stage["guarantee_level"]))
        if stage.get("source_revision"):
            lines.append("  revision: " + str(stage["source_revision"]) + ", dirty=" + str(stage.get("source_dirty")))
        if stage["kind"] == "ci-baseline" and stage.get("revision"):
            lines.append("  baseline: " + str(stage["revision"]) + ":" + str(stage.get("path"))
                         + " (sha256=" + str(stage.get("sha256")) + ")")
        if stage["kind"] == "annotation-coverage":
            lines.append("  coverage: completeness=" + str(stage.get("annotation_completeness"))
                         + ", whole_library=" + str(stage.get("whole_library_status"))
                         + ", proof_status=" + str(stage.get("proof_status", "unproved")))
            if isinstance(stage.get("counts"), dict):
                lines.append("  coverage counts: " + ", ".join(f"{k}={v}" for k, v in stage["counts"].items()))
        if stage["kind"] == "ci-test-execution":
            suite_label = str(stage.get("suite"))
            if stage.get("proof_selection"):
                suite_label += " (" + str(stage["proof_selection"]) + ")"
            lines.append(
                f"  suite: {suite_label}, ran={stage.get('tests_run')}/{stage.get('tests_selected')}, "
                f"skipped={stage.get('skipped_count', 0)}, failures={stage.get('failures_count', 0)}, "
                f"errors={stage.get('errors_count', 0)}"
            )
        if stage.get("proof_scope"):
            lines.append("  proof scope: " + stage["proof_scope"])
        if isinstance(stage.get("incremental"), dict):
            inc = stage["incremental"]
            cache = inc.get("cache", {})
            metrics = inc.get("metrics", {})
            lines.append(
                f"  incremental: workers={inc.get('max_workers')}, "
                f"cache hits={cache.get('hits', 0)}, misses={cache.get('misses', 0)}, stored={cache.get('stored', 0)}, "
                f"total={metrics.get('total_wall_seconds')}s, proof={metrics.get('proof_wall_seconds')}s"
            )
        for profile, target in stage.get("checked_targets", []):
            lines.append("  selected proof target: " + profile + "=" + target)
        for key in ("selected_definitions", "native_lifecycle_owners"):
            for target in stage.get(key, []):
                lines.append("  " + key.replace("_", " ") + ": " + target)
        for component in stage.get("trusted_components", []):
            lines.append("  trusted: " + str(component))
        for assumption in stage.get("external_assumptions", []):
            lines.append("  external assumption: " + str(assumption))
        for case in stage.get("cases", []):
            declared = case["case"]
            lines.append("  suite case " + str(declared.get("name")) + ": " + case["status"]
                         + "; profile=" + str(declared.get("profile_id")) + "; target=" + str(declared.get("target_id"))
                         + "; expected=" + str(declared.get("expected_outcome"))
                         + "; recorded=" + str(case.get("verification", {}).get("outcome", "not-recorded")))
            if case.get("reason"):
                lines.append("    reason: " + str(case["reason"]))
        if "annotation_backlog" in stage:
            lines.append("  annotation backlog: " + str(len(stage["annotation_backlog"])))
        if isinstance(stage.get("incomplete_dependencies"), list):
            lines.append("  incomplete/unsupported dependencies: " + str(len(stage["incomplete_dependencies"])))
        if isinstance(stage.get("core_seastar_coverage"), dict):
            core = stage["core_seastar_coverage"]
            covered = len(core.get("covered_areas", []))
            required = len(core.get("required_areas", []))
            lines.append(
                f"  core Seastar coverage: {covered}/{required} areas (complete={core.get('complete')})"
            )
        if isinstance(stage.get("differential_traces"), dict):
            traces = stage["differential_traces"]
            if traces.get("status") != "not-provided":
                lines.append(
                    f"  differential traces (non-certifying, {traces.get('proof_status')}): "
                    f"{traces.get('status')}, observations={traces.get('observation_count', 0)}, "
                    f"mismatches={traces.get('mismatch_count', 0)}"
                )
        if stage.get("progress"):
            progress = stage["progress"]
            if isinstance(progress, str):
                lines.append("  progress: " + progress)
            elif isinstance(progress, dict):
                lines.append("  progress: " + str(progress.get("status")))
                for premise in progress.get("premises", []):
                    lines.append("    premise: " + str(premise))
            else:
                raise RunError("unknown progress record")
        if stage["kind"] == "annotation-coverage":
            lines.append("  annotation completeness: " + str(stage.get("annotation_completeness"))
                         + "; proof status: " + str(stage.get("proof_status", "unproved")))
            if stage.get("counts"):
                lines.append("  completion counts: " + ", ".join(f"{key}={value}" for key, value in stage["counts"].items()))
            if stage.get("whole_library_status"):
                lines.append("  whole library: " + str(stage["whole_library_status"]))
        if stage["kind"] == "proof-resource-preflight":
            lines.append("  resource scope: " + stage["scope"])
            for failure in stage.get("failures", []):
                lines.append("  resource failure: " + str(failure))
            if stage.get("diagnostic"):
                lines.append("  resource error: " + str(stage["diagnostic"]))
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
            for function in profile.get("functions", []):
                source = function.get("source") or {}
                location = str(source.get("file", "<input>")) + ":" + str(source.get("line", 1))
                header = ("    " + location + ": " + str(function["qualified_name"]) + ": " + function["outcome"]
                          + "; annotation=" + function["annotation_status"]
                          + "; dependencies=" + str(function["dependency_status"]))
                if function.get("cache_status"):
                    header += "; cache=" + str(function["cache_status"])
                lines.append(header)
                lines.append("      revision: " + str(function["source_revision"]) + ", dirty=" + str(function["source_dirty"]))
                if function.get("reason"):
                    lines.append("      reason: " + str(function["reason"]))
                for assumption in function["external_assumptions"]:
                    lines.append("      assumption: " + str(assumption))
                for name, state in function["checks"].items():
                    lines.append("      " + name + ": " + str(state))
                for stage_name, stage_info in (function.get("evidence_stages") or {}).items():
                    if isinstance(stage_info, dict) and "status" in stage_info:
                        lines.append("      stage " + stage_name + ": " + str(stage_info["status"]))
                for name, path in (function.get("obligations") or {}).items():
                    if path:
                        lines.append("      obligation " + name + ": " + str(path))
        for diagnostic in stage.get("diagnostics", []):
            source = diagnostic.get("source") or {}
            location = str(source.get("file", "<input>")) + ":" + str(source.get("line", 1))
            lines.append("  " + location + ": " + str(diagnostic.get("code", "diagnostic")) + ": " + str(diagnostic.get("message", "")))
    return "\n".join(lines) + "\n"
