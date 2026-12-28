"""Present retained results without promoting historical records to current proofs."""

import re

from .runs import RunError, fingerprint, load_run, require_completed_run


OUTCOMES = ("proved", "conditional", "violated", "unproved", "unsupported", "tool-error")
PROFILE_STATES = {"inventoried", "extracted", "checked", "unexamined", "unsupported", "tool-error"}
WAVE1_ASSESSMENT_KINDS = {
    "async-entry-assessment",
    "async-suite-assessment",
    "preservation-evidence-summary",
    "preservation-to-codegen-bridge",
    "abi-linking-boundary-assessment",
}
KINDS = {
    "source-inventory", "contract-scaffold", "contract-lint", "annotation-coverage",
    "checked-verification", "source-contract-assessment", "verification-ir", "ci-baseline", "ci-test-execution",
    "source-suite-plan", "source-proof-suite", "proof-resource-preflight", "durable-inventory-reference",
    "shared-verification-input", "shared-verification-report", "incremental-verification-index",
    "verification-replay-bundle", "replay-verification-report", "incremental-equivalence-report",
    "complete-coverage-gate-report",
    "rust-function-inventory", "rust-proof-suite", "rust-workspace-coverage",
} | WAVE1_ASSESSMENT_KINDS
PROOF_KINDS = {"rust-proof-suite", "checked-verification", "source-contract-assessment", "source-proof-suite", "shared-verification-report"}
INCOMPLETE_OMITTED_KINDS = (
    PROOF_KINDS
    | {"incremental-verification-index", "verification-replay-bundle", "complete-coverage-gate-report"}
    | WAVE1_ASSESSMENT_KINDS
)

_OUTCOME_RANK = {
    "tool-error": 0,
    "violated": 1,
    "unsupported": 2,
    "unproved": 3,
    "conditional": 4,
    "proved": 5,
}


def _is_hex64(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def objects(value, field):
    if not isinstance(value, list) or any(not isinstance(row, dict) for row in value):
        raise RunError(field + " must be an array of objects")
    return value


def _string_list(value, field):
    if not isinstance(value, list) or any(not isinstance(item, str) or not item for item in value):
        raise RunError(field + " must be an array of nonempty strings")
    return list(value)


def _profile_partition(profiles, *, coverage_mode=False):
    declared = [p["id"] for p in profiles]
    if coverage_mode:
        examined = [p["id"] for p in profiles if p["status"] == "inventoried"]
        unexamined = [p["id"] for p in profiles if p["status"] != "inventoried"]
    else:
        examined = [p["id"] for p in profiles if p["status"] in {"inventoried", "extracted", "checked"}]
        unexamined = [p["id"] for p in profiles if p["status"] == "unexamined"]
    return {
        "declared_profiles": declared,
        "examined_profiles": examined,
        "unexamined_profiles": unexamined,
    }


def _validate_codegen_bridge(report):
    allowed = {"unproved", "unsupported", "tool-error"}
    if report.get("outcome") not in allowed:
        raise RunError("preservation-to-codegen bridge cannot claim proved or unknown outcome")
    expected_fp = fingerprint({k: v for k, v in report.items() if k != "bridge_fingerprint"})
    if report.get("bridge_fingerprint") != expected_fp:
        raise RunError("preservation-to-codegen bridge fingerprint mismatch")


def _validate_abi_boundaries(report):
    if report.get("outcome") not in {"conditional", "unproved", "unsupported", "tool-error"}:
        raise RunError("ABI/linking boundary assessment cannot claim proved or unknown outcome")
    if report.get("unconditional_proved") is not False:
        raise RunError("ABI/linking boundary assessment cannot claim unconditional proof")
    manifest = report.get("manifest")
    if not isinstance(manifest, dict):
        raise RunError("ABI/linking boundary assessment requires a manifest object")
    if report.get("manifest_fingerprint") != fingerprint(manifest):
        raise RunError("ABI/linking boundary manifest fingerprint mismatch")
    core_keys = (
        "manifest", "boundaries", "call_edges", "elf_observations",
        "composition_status", "outcome", "applicability", "unconditional_proved", "blocking_reasons",
    )
    if any(k not in report for k in core_keys):
        raise RunError("ABI/linking boundary assessment is missing required core fields")
    core_payload = {k: report[k] for k in core_keys}
    if report.get("report_fingerprint") != fingerprint(core_payload):
        raise RunError("ABI/linking boundary report fingerprint mismatch")


def _function_obligation_locations(profile_id, function):
    locations = []
    source = function.get("source") if isinstance(function.get("source"), dict) else None
    obligations = function.get("obligations")
    if isinstance(obligations, dict):
        for name, path in sorted(obligations.items()):
            if path:
                locations.append({
                    "profile_id": profile_id,
                    "target_id": function.get("target_id"),
                    "qualified_name": function.get("qualified_name"),
                    "obligation": name,
                    "path": path,
                    "source": source,
                })
    elif isinstance(obligations, list):
        for item in obligations:
            if isinstance(item, dict):
                locations.append({
                    "profile_id": profile_id,
                    "target_id": function.get("target_id"),
                    "qualified_name": function.get("qualified_name"),
                    "obligation": item.get("kind", "obligation"),
                    "path": item.get("path"),
                    "source": item.get("source") or source,
                })
    return locations


def _dependency_lookup(profile, companion, collection, id_key):
    """Index a profile on first use, after the proof row has been validated."""
    by_target = None

    def entries():
        for source in (companion or {}).get("profiles", []):
            if source.get("id") == profile["id"]:
                yield from source.get(collection, [])

    def lookup(function):
        nonlocal by_target
        target = function.get("target_id")
        if len(profile["functions"]) == 1 or not isinstance(target, str):
            # A single query needs no index. Preserve equality and conditional
            # target_id access for unhashable or missing historical identities.
            matches = [entry for entry in entries() if entry.get(id_key) == function["target_id"]]
            return matches[0] if len(matches) == 1 else None
        if by_target is None:
            by_target = {}
            for entry in entries():
                key = entry.get(id_key)
                if isinstance(key, str):
                    # Even a stale duplicate makes the identity ambiguous.
                    by_target[key] = None if key in by_target else entry
        return by_target.get(target)

    return lookup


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
    if kind == "rust-workspace-coverage":
        from .rust_frontend.coverage import validate_coverage
        validate_coverage(report)
        profiles = report["profiles"]
        return {
            **result, "status": report["whole_driver"], "language": "rust",
            "source_revision": report["source_revision"], "source_dirty": report["source_dirty"],
            "profiles": [{k: p[k] for k in ("id", "status", "counts", "reachable_boundaries")}
                         for p in profiles],
            "unexamined": report["unexamined"], **_profile_partition(profiles),
        }
    if kind == "durable-inventory-reference":
        summary = report["summary"]
        profiles = summary["profiles"]
        result.update(
            source_revision=summary["source_revision"],
            source_dirty=summary["source_dirty"],
            scope=summary["scope"],
            profiles=profiles,
            **_profile_partition(profiles),
            location=report["location"],
            manifest_fingerprint=report["manifest_fingerprint"],
            logical_report_sha256=report["logical_report_sha256"],
            proof_status="unproved",
        )
        return result
    if kind in {"async-entry-assessment", "async-suite-assessment"}:
        from .asynchronous.assessment import validate_async_assessment
        try:
            validate_async_assessment(report)
        except Exception as error:
            raise RunError(str(error)) from error
        result["profile"] = report["profile"]
        result["source_revision"] = report["source_revision"]
        if kind == "async-entry-assessment":
            result["status"] = report["safety"]["status"]
            result["function"] = report["function"]
            result["qualified_name"] = report["qualified_name"]
            result["safety"] = report["safety"]
            result["progress"] = report["progress"]
            result["shard_audit"] = report["shard_audit"]
            result["dependency_propagation"] = report["dependency_propagation"]
            result["trace_audit"] = report["trace_audit"]
        else:
            result["status"] = "assessed"
            result["summary"] = report["summary"]
            result["progress"] = {
                "status": "unproved",
                "discharged_by_safety": False,
                "progress_statuses": dict(report["summary"]["progress_statuses"]),
            }
            result["trace_supplement"] = report["trace_supplement"]
            result["entry_count"] = report["summary"]["entry_count"]
        return result
    if kind == "preservation-evidence-summary":
        from .preservation.check import verify_preservation_summary
        try:
            verify_preservation_summary(report)
        except Exception as error:
            raise RunError(str(error)) from error
        compiler_profiles = report["compiler_inputs"]["profiles"]
        profile_rows = [
            {"id": p["id"], "status": p["status"], "reason": None}
            for p in compiler_profiles
        ]
        result.update(
            status=report["outcome"],
            semantics=report["semantics"],
            counts=report["counts"],
            assumptions=report["assumptions"],
            unsupported_constructs=report["unsupported_constructs"],
            trusted_bridges=report["trusted_bridges"],
            propagates_unsupported=report["propagates_unsupported"],
            profiles=profile_rows,
            **_profile_partition(profile_rows),
        )
        return result
    if kind == "preservation-to-codegen-bridge":
        _validate_codegen_bridge(report)
        pres = report.get("preservation") or {}
        result.update(
            status=report["outcome"],
            profile=report.get("profile_id"),
            target_id=report.get("target_id"),
            correspondence_status=report.get("correspondence_status"),
            source_revision=pres.get("source_revision"),
            source_dirty=pres.get("source_dirty"),
            trusted_backend_components=list(report.get("trusted_backend_components", ())),
            conditional_assumptions=list(report.get("conditional_assumptions", ())),
            unsupported_observed=list(report.get("unsupported_observed", ())),
        )
        return result
    if kind == "abi-linking-boundary-assessment":
        _validate_abi_boundaries(report)
        manifest = report["manifest"]
        trusted_externals = [
            item.get("component", item.get("name", str(item))) if isinstance(item, dict) else str(item)
            for item in manifest.get("trusted_external_components", [])
        ]
        result.update(
            status=report["outcome"],
            composition_status=report["composition_status"],
            applicability=report["applicability"],
            unconditional_proved=False,
            blocking_reasons=list(report["blocking_reasons"]),
            boundaries=report["boundaries"],
            manifest_fingerprint=report["manifest_fingerprint"],
            trusted_external_components=trusted_externals,
        )
        return result
    for key in ("schema_version", "semantics", "language", "guarantee_level", "source_to_model",
                "source_revision", "source_dirty", "proof_scope", "external_assumptions",
                "trusted_components", "progress", "backend", "checked_targets", "selected_definitions",
                "native_lifecycle_owners", "source_evidence", "incremental"):
        if key in report:
            result[key] = report[key]
    if "progress" in result and not isinstance(result["progress"], (str, dict)):
        raise RunError("unknown progress record")
    if isinstance(result.get("progress"), dict):
        if result["progress"].get("discharged_by_safety_suite") is True or result["progress"].get("discharged_by_safety") is True:
            raise RunError("safety verification cannot discharge progress")
    if kind == "rust-proof-suite":
        cases = objects(report.get("cases"), "Rust suite cases")
        if (not cases or type(report.get("passed")) is not bool
                or any(type(c.get("passed")) is not bool or c.get("outcome") not in OUTCOMES
                       or (c["passed"] and c["outcome"] != c.get("expected_outcome")) for c in cases)
                or report["passed"] != all(c["passed"] for c in cases)):
            raise RunError("inconsistent Rust suite verdicts")
        result.update(language="rust", status="passed" if report["passed"] else "incomplete",
                      cases=[{"case": c, "status": "passed" if c["passed"] else "incomplete",
                              "verification": {"outcome": c["outcome"]}, "reason": c.get("reason")}
                             for c in cases])
        result["progress"] = {**report["progress"], "status": "unproved"}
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
        result.update(_profile_partition(result["profiles"]))
        result["global_env_fingerprint"] = report.get("global_env_fingerprint")
        if report.get("strategy"):
            result["strategy"] = report["strategy"]
        return result
    if kind == "verification-replay-bundle":
        expected_sha = report.get("bundle_sha256")
        body = {k: v for k, v in report.items() if k != "bundle_sha256"}
        if not _is_hex64(expected_sha) or fingerprint(body) != expected_sha:
            raise RunError("verification replay bundle integrity digest mismatch")
        progress = report.get("progress")
        if not isinstance(progress, dict) or progress.get("discharged_by_safety") is not False:
            raise RunError("replay bundle cannot claim safety discharges progress")
        source_profiles = (report.get("source_mappings") or {}).get("profiles", {})
        if not isinstance(source_profiles, dict):
            raise RunError("replay bundle requires source_mappings.profiles")
        result["status"] = report.get("report_status")
        result["strategy"] = report.get("strategy")
        result["language"] = report.get("language")
        result["proof_scope"] = report.get("proof_scope")
        result["bundle_sha256"] = expected_sha
        result["coverage"] = report.get("coverage")
        result["progress"] = progress
        result["profiles"] = [
            {
                "id": pid,
                "status": p.get("status", "unexamined"),
                "function_count": len(p.get("targets", {})),
            }
            for pid, p in sorted(source_profiles.items())
            if isinstance(p, dict)
        ]
        result.update(_profile_partition(result["profiles"]))
        return result
    if kind == "replay-verification-report":
        for key in ("strategy", "language", "proof_scope", "integrity", "source_correspondence",
                    "model_proof_validity", "coverage", "progress", "equivalence"):
            if key in report:
                result[key] = report[key]
        return result
    if kind == "incremental-equivalence-report":
        for key in ("equivalent", "clean_status", "incremental_status", "compared_targets",
                    "coverage_match", "verdicts_match", "premises_match", "counterexamples_match",
                    "discrepancies"):
            if key in report:
                result[key] = report[key]
        return result
    if kind == "complete-coverage-gate-report":
        from .coverage_gate import CoverageGateError, validate_gate_report
        try:
            validate_gate_report(report)
        except CoverageGateError as error:
            raise RunError(str(error)) from error
        scope = report.get("scope") or {}
        profiles = objects(report.get("profiles"), "gate report profiles")
        result.update(
            status=report["status"],
            overall_verdict=report["overall_verdict"],
            unconditional_proved=report["unconditional_proved"],
            exit_code=report.get("exit_code"),
            language=report.get("language"),
            source_revision=report.get("source_revision"),
            source_dirty=report.get("source_dirty"),
            scope=scope,
            coverage=report.get("coverage"),
            profiles=profiles,
            declared_profiles=list(scope.get("declared_profiles", ())),
            examined_profiles=list(scope.get("examined_profiles", ())),
            unexamined_profiles=list(scope.get("unexamined_profiles", ())),
            active_assumptions=report.get("active_assumptions"),
            trusted_assumptions={
                "trusted_components": list((report.get("active_assumptions") or {}).get("trusted_components", ())),
                "external_assumptions": list((report.get("active_assumptions") or {}).get("ids", ())),
            },
            progress=report["progress"],
            boundaries=report.get("boundaries"),
            clean_incremental_equivalence=report.get("clean_incremental_equivalence"),
            telemetry=report.get("telemetry"),
            replay_commands=report.get("replay_commands"),
            blockers=list(report.get("blockers", ())),
            report_sha256=report["report_sha256"],
        )
        return result
    if kind == "contract-scaffold":
        result["created"] = report.get("created", [])
        proof_status = report.get("proof_status", "unproved")
        if proof_status != "unproved":
            raise RunError("contract scaffold cannot claim proved status")
        result["proof_status"] = proof_status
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
    stage_obligation_locations = []
    stage_assumptions = set(report.get("external_assumptions") or ())
    for profile in profiles:
        if profile.get("status") not in PROFILE_STATES:
            raise RunError("unknown profile status")
        row = {"id": profile["id"], "status": profile["status"], "reason": profile.get("reason")}
        if kind in {"rust-function-inventory", "rust-proof-suite"}:
            result["language"] = "rust"
            counts = profile.get("counts")
            if profile["status"] == "extracted":
                fields = ("definitions", "supported", "unsupported", "pending", "ready")
                if (not isinstance(counts, dict)
                        or any(type(counts.get(k)) is not int or counts[k] < 0 for k in fields)
                        or counts["supported"] + counts["unsupported"] != counts["definitions"]
                        or counts["pending"] + counts["ready"] != counts["definitions"]):
                    raise RunError("inconsistent Rust inventory counts")
                row["function_count"] = counts["definitions"]
                row["body_support"] = {k: counts[k] for k in ("supported", "unsupported")}
                row["annotations"] = {k: counts[k] for k in ("pending", "ready")}
            elif counts is not None:
                raise RunError("only extracted Rust profiles can supply counts")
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
                if kind == "shared-verification-report":
                    lookup = _dependency_lookup(profile, shared_input, "units", "target_id")
                else:
                    lookup = _dependency_lookup(profile, ir, "functions", "id")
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
                    fn_assumptions = list(binding.get("external_assumptions", []))
                    stage_assumptions.update(fn_assumptions)
                    fn_obligations = _function_obligation_locations(profile["id"], function)
                    stage_obligation_locations.extend(fn_obligations)
                    detail.update(
                        source_revision=binding.get("source_revision"),
                        source_dirty=binding.get("source_dirty"),
                        external_assumptions=fn_assumptions,
                        trusted_assumptions=fn_assumptions,
                        obligation_locations=fn_obligations,
                        checks={key: value.get("status") for key, value in function.get("checks", {}).items()},
                    )
                    if "evidence_stages" in function:
                        detail["evidence_stages"] = function["evidence_stages"]
                    candidate = lookup(function)
                    if kind == "shared-verification-report":
                        binding_fresh = binding.get("freshness") if isinstance(binding.get("freshness"), dict) else {}
                        unit_fresh = (
                            candidate.get("freshness")
                            if candidate is not None and isinstance(candidate.get("freshness"), dict)
                            else {}
                        )
                        fresh = (
                            candidate is not None
                            and _is_hex64(binding.get("unit_fingerprint"))
                            and candidate.get("unit_fingerprint") == binding["unit_fingerprint"]
                            and all(
                                _is_hex64(binding_fresh.get(key)) and unit_fresh.get(key) == binding_fresh[key]
                                for key in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint")
                            )
                        )
                    else:
                        fresh = candidate is not None and all(
                            _is_hex64(binding.get(key)) and candidate.get(key) == binding[key]
                            for key in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint")
                        )
                    if fresh:
                        detail.update(dependency_status=candidate.get("closure_status"),
                                      dependencies=candidate.get("dependencies", []))
                    else:
                        detail.update(dependency_status="not-recorded", dependencies=[])
                    row["functions"].append(detail)
        result["profiles"].append(row)
    partition = _profile_partition(result["profiles"], coverage_mode=(kind == "annotation-coverage"))
    result.update(partition)
    if kind in PROOF_KINDS:
        result["trusted_assumptions"] = {
            "trusted_components": list(report.get("trusted_components") or ()),
            "external_assumptions": sorted(stage_assumptions),
        }
        result["obligation_locations"] = stage_obligation_locations
    if kind == "contract-lint":
        contracts = objects(report.get("contracts"), "contracts")
        by_profile = {p["id"]: p for p in result["profiles"]}
        for profile in by_profile.values():
            profile["annotations"] = {"pending": 0, "ready": 0}
        for contract in contracts:
            if contract.get("profile_id") not in by_profile or contract.get("status") not in {"pending", "ready"}:
                raise RunError("contract has unknown profile or annotation state")
            if contract.get("proof_status", "unproved") != "unproved":
                raise RunError("contract lint cannot claim proved status")
            by_profile[contract["profile_id"]]["annotations"][contract["status"]] += 1
    if kind == "annotation-coverage":
        proof_status = report.get("proof_status", "unproved")
        if proof_status != "unproved":
            raise RunError("annotation coverage cannot claim proved status")
        for key in ("declared_profiles", "examined_profiles", "unexamined_profiles"):
            if key in report:
                supplied = _string_list(report[key], key)
                if supplied != partition[key]:
                    raise RunError(f"annotation coverage {key} differs from profile statuses")
        result["annotation_completeness"] = report.get("annotation_completeness")
        result["counts"] = report.get("counts")
        result["whole_library_status"] = report.get("whole_library_status")
        result["proof_status"] = proof_status
    if "diagnostics" in report:
        result["diagnostics"] = objects(report["diagnostics"], "diagnostics")
    return result


def _collect_provenance(stages):
    revisions = []
    dirty = None
    declared, examined, unexamined = [], [], []
    trusted_components = set()
    external_assumptions = set()
    obligation_locations = []
    dep_statuses = {}
    for stage in stages:
        rev = stage.get("source_revision")
        if isinstance(rev, str) and rev and rev not in revisions:
            revisions.append(rev)
        if stage.get("source_dirty") is True:
            dirty = True
        elif stage.get("source_dirty") is False and dirty is None:
            dirty = False
        for pid in stage.get("declared_profiles", ()):
            if pid not in declared:
                declared.append(pid)
        for pid in stage.get("examined_profiles", ()):
            if pid not in examined:
                examined.append(pid)
        for pid in stage.get("unexamined_profiles", ()):
            if pid not in unexamined:
                unexamined.append(pid)
        for comp in stage.get("trusted_components", ()):
            trusted_components.add(str(comp))
        for comp in stage.get("trusted_backend_components", ()):
            trusted_components.add(str(comp))
        for comp in stage.get("trusted_bridges", ()):
            trusted_components.add(str(comp))
        for comp in stage.get("trusted_external_components", ()):
            trusted_components.add(str(comp))
        for assumption in stage.get("external_assumptions", ()):
            external_assumptions.add(str(assumption))
        for assumption in stage.get("conditional_assumptions", ()):
            external_assumptions.add(str(assumption))
        if isinstance(stage.get("assumptions"), dict):
            for assumption in stage["assumptions"].get("external_assumptions", ()):
                external_assumptions.add(str(assumption))
        if isinstance(stage.get("trusted_assumptions"), dict):
            for comp in stage["trusted_assumptions"].get("trusted_components", ()):
                trusted_components.add(str(comp))
            for assumption in stage["trusted_assumptions"].get("external_assumptions", ()):
                external_assumptions.add(str(assumption))
        obligation_locations.extend(stage.get("obligation_locations", ()))
        for prof in stage.get("profiles", ()):
            for fn in prof.get("functions", ()):
                frev = fn.get("source_revision")
                if isinstance(frev, str) and frev and frev not in revisions:
                    revisions.append(frev)
                if fn.get("source_dirty") is True:
                    dirty = True
                elif fn.get("source_dirty") is False and dirty is None:
                    dirty = False
                key = f"{prof['id']}:{fn.get('target_id')}"
                dep_statuses[key] = fn.get("dependency_status", "not-recorded")
    unexamined = [pid for pid in unexamined if pid not in examined]
    if not dep_statuses:
        dep_overall = "not-recorded"
    elif any(v in {"unsupported", "incomplete"} for v in dep_statuses.values()):
        dep_overall = "incomplete"
    elif all(v == "extracted" for v in dep_statuses.values()):
        dep_overall = "extracted"
    else:
        dep_overall = "not-recorded"
    return {
        "source_revision": revisions[0] if len(revisions) == 1 else (revisions if revisions else None),
        "source_dirty": dirty,
        "declared_profiles": declared,
        "examined_profiles": examined,
        "unexamined_profiles": unexamined,
        "trusted_assumptions": {
            "trusted_components": sorted(trusted_components),
            "external_assumptions": sorted(external_assumptions),
        },
        "obligation_locations": obligation_locations,
        "dependency_status": {
            "overall": dep_overall,
            "functions": dep_statuses,
        },
    }


def combine_reports(
    *,
    coverage=None,
    verification=None,
    ir=None,
    shared_input=None,
    async_assessment=None,
    preservation_summary=None,
    codegen_bridge=None,
    abi_boundaries=None,
    profile=None,
):
    """Combine validated component reports without promoting coverage or safety claims."""
    if all(item is None for item in (coverage, verification, async_assessment,
                                      preservation_summary, codegen_bridge, abi_boundaries)):
        raise RunError("combine_reports requires at least one report component")

    stages = []
    coverage_view = None
    if coverage is not None:
        if coverage.get("kind") != "annotation-coverage":
            raise RunError("coverage argument must be an annotation-coverage report")
        coverage_view = overview(coverage)
        stages.append(coverage_view)

    verification_view = None
    if verification is not None:
        if verification.get("kind") not in PROOF_KINDS:
            raise RunError("verification argument must be a proof report kind")
        verification_view = overview(verification, ir=ir, shared_input=shared_input)
        stages.append(verification_view)

    async_view = None
    if async_assessment is not None:
        if async_assessment.get("kind") not in {"async-entry-assessment", "async-suite-assessment"}:
            raise RunError("async_assessment must be an async-entry-assessment or async-suite-assessment")
        async_view = overview(async_assessment)
        stages.append(async_view)

    preservation_view = None
    if preservation_summary is not None:
        if preservation_summary.get("kind") != "preservation-evidence-summary":
            raise RunError("preservation_summary must be a preservation-evidence-summary")
        preservation_view = overview(preservation_summary)
        stages.append(preservation_view)

    bridge_view = None
    if codegen_bridge is not None:
        if codegen_bridge.get("kind") != "preservation-to-codegen-bridge":
            raise RunError("codegen_bridge must be a preservation-to-codegen-bridge")
        bridge_view = overview(codegen_bridge)
        stages.append(bridge_view)

    abi_view = None
    if abi_boundaries is not None:
        if abi_boundaries.get("kind") != "abi-linking-boundary-assessment":
            raise RunError("abi_boundaries must be an abi-linking-boundary-assessment")
        abi_view = overview(abi_boundaries)
        stages.append(abi_view)

    # Check source_revision consistency across supplied stages (ignore None).
    explicit_revs = []
    for stage in stages:
        rev = stage.get("source_revision")
        if isinstance(rev, str) and rev:
            explicit_revs.append(rev)
        for prof in stage.get("profiles", ()):
            for fn in prof.get("functions", ()):
                frev = fn.get("source_revision")
                if isinstance(frev, str) and frev:
                    explicit_revs.append(frev)
    unique_revs = sorted(set(explicit_revs))
    if len(unique_revs) > 1:
        raise RunError("combined reports disagree on source_revision: " + ", ".join(unique_revs))

    provenance = _collect_provenance(stages)
    selected_profile = profile
    if selected_profile is None:
        if len(provenance["examined_profiles"]) == 1:
            selected_profile = provenance["examined_profiles"][0]
        elif async_view is not None:
            selected_profile = async_view.get("profile")
        elif bridge_view is not None:
            selected_profile = bridge_view.get("profile")

    # Never promote ready/coverage or supplementary assessments to proved.
    proof_status = "unproved"
    if verification_view is not None:
        raw_status = verification_view.get("status")
        proof_status = raw_status if raw_status in OUTCOMES else "unproved"

    # Conservative downgrade if any attached assessment has a stronger failure/blocking outcome.
    def _downgrade(current, candidate):
        if candidate not in _OUTCOME_RANK:
            return current
        return candidate if _OUTCOME_RANK[candidate] < _OUTCOME_RANK[current] else current

    if preservation_view is not None:
        if preservation_view["status"] == "tool-error":
            proof_status = _downgrade(proof_status, "tool-error")
        elif preservation_view["propagates_unsupported"]:
            proof_status = _downgrade(proof_status, "unsupported")
        else:
            proof_status = _downgrade(proof_status, "unproved")
    if bridge_view is not None:
        proof_status = _downgrade(proof_status, bridge_view["status"])
    if abi_view is not None:
        proof_status = _downgrade(proof_status, abi_view["status"])
    if async_view is not None:
        if async_view["kind"] == "async-entry-assessment":
            if async_view["shard_audit"].get("has_violations"):
                proof_status = _downgrade(proof_status, "violated" if async_view["status"] == "violated" else "unproved")
            elif async_view["status"] in {"unsupported", "unproved", "violated", "tool-error", "conditional"}:
                proof_status = _downgrade(proof_status, async_view["status"])
            elif async_view["status"] == "incomplete":
                proof_status = _downgrade(proof_status, "unproved")
        else:
            summary = async_view["summary"]
            if summary.get("shard_violation_entries", 0) > 0:
                proof_status = _downgrade(proof_status, "unproved")
            if summary.get("propagated_unsupported_entries", 0) > 0:
                proof_status = _downgrade(proof_status, "unsupported")
            elif summary.get("propagated_incomplete_entries", 0) > 0:
                proof_status = _downgrade(proof_status, "unproved")

    premises = []
    if verification_view is not None and isinstance(verification_view.get("progress"), dict):
        premises.extend(verification_view["progress"].get("premises", ()))
    if async_view is not None and isinstance(async_view.get("progress"), dict):
        premises.extend(async_view["progress"].get("premises", ()))

    proof_outcomes_total = {outcome: 0 for outcome in OUTCOMES}
    annotations_total = {"pending": 0, "ready": 0}
    if verification_view is not None:
        for prof in verification_view["profiles"]:
            for outcome, count in prof.get("proof_outcomes", {}).items():
                proof_outcomes_total[outcome] += count
            for state, count in prof.get("annotations", {}).items():
                annotations_total[state] += count

    dep_status = dict(provenance["dependency_status"])
    incomplete_deps = []
    if async_view is not None and async_view["kind"] == "async-entry-assessment":
        eff = async_view["dependency_propagation"].get("effective_closure_status")
        if eff in {"unsupported", "incomplete"}:
            incomplete_deps.append({"source": "async-entry-assessment", "status": eff})
    if preservation_view is not None and preservation_view["unsupported_constructs"]:
        incomplete_deps.append({
            "source": "preservation-evidence-summary",
            "count": len(preservation_view["unsupported_constructs"]),
        })
    if incomplete_deps:
        dep_status["overall"] = "incomplete"
        dep_status["incomplete_or_unsupported"] = incomplete_deps

    return {
        "schema_version": 1,
        "kind": "combined-contract-report",
        "source_revision": unique_revs[0] if unique_revs else None,
        "source_dirty": provenance["source_dirty"],
        "profile": selected_profile,
        "declared_profiles": provenance["declared_profiles"],
        "examined_profiles": provenance["examined_profiles"],
        "unexamined_profiles": provenance["unexamined_profiles"],
        "coverage": (
            {
                "status": coverage_view["status"],
                "annotation_completeness": coverage_view["annotation_completeness"],
                "counts": coverage_view.get("counts"),
                "whole_library_status": coverage_view.get("whole_library_status"),
                "declared_profiles": coverage_view["declared_profiles"],
                "examined_profiles": coverage_view["examined_profiles"],
                "unexamined_profiles": coverage_view["unexamined_profiles"],
                "proof_status": "unproved",
            }
            if coverage_view is not None
            else None
        ),
        "proof": {
            "status": proof_status,
            "proof_outcomes": proof_outcomes_total,
            "annotations": annotations_total,
            "profiles": verification_view["profiles"] if verification_view is not None else [],
        },
        "progress": {
            "status": "unproved",
            "discharged_by_safety": False,
            "premises": sorted(set(str(p) for p in premises)),
        },
        "trusted_assumptions": provenance["trusted_assumptions"],
        "obligation_locations": provenance["obligation_locations"],
        "dependency_status": dep_status,
        "async_assessment": async_view,
        "preservation_summary": preservation_view,
        "codegen_bridge": bridge_view,
        "abi_boundaries": abi_view,
        "limits": [
            "annotation readiness and coverage are strictly separate from proof outcomes",
            "safety verification does not discharge progress or termination",
            "unexamined profiles have no completeness or proof claim",
            "combining historical reports does not revalidate current source",
        ],
    }


def summarize(directory, *, require_completed=False, require_success=False):
    if require_completed or require_success:
        manifest, artifacts = require_completed_run(directory, require_success=require_success)
    else:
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
            "provenance": _collect_provenance(stages),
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
        if stage["kind"] == "rust-workspace-coverage":
            for profile in stage["profiles"]:
                lines.append(f"  {profile['id']}: {profile['reachable_boundaries']} reachable boundaries")
                for crate, counts in profile["counts"].items():
                    lines.append(f"    {crate}: " + ", ".join(f"{k}={v}" for k, v in counts.items()))
        if stage["kind"] == "annotation-coverage":
            lines.append("  coverage: completeness=" + str(stage.get("annotation_completeness"))
                         + ", whole_library=" + str(stage.get("whole_library_status"))
                         + ", proof_status=" + str(stage.get("proof_status", "unproved")))
            if isinstance(stage.get("counts"), dict):
                lines.append("  coverage counts: " + ", ".join(f"{k}={v}" for k, v in stage["counts"].items()))
            lines.append("  declared profiles: " + ", ".join(stage.get("declared_profiles", [])))
            lines.append("  examined profiles: " + ", ".join(stage.get("examined_profiles", [])))
            lines.append("  unexamined profiles: " + ", ".join(stage.get("unexamined_profiles", [])))
        if stage["kind"] in {"async-entry-assessment", "async-suite-assessment"}:
            lines.append("  profile: " + str(stage.get("profile")))
            if stage["kind"] == "async-suite-assessment":
                summary = stage.get("summary", {})
                lines.append(
                    f"  async entries: {summary.get('entry_count', 0)}, "
                    f"shard_violations={summary.get('shard_violation_entries', 0)}, "
                    f"trace_mismatches={summary.get('trace_mismatch_count', 0)}"
                )
        if stage["kind"] == "preservation-evidence-summary":
            counts = stage.get("counts", {})
            lines.append(
                f"  preservation: semantics={stage.get('semantics')}, "
                f"functions={counts.get('total_functions', 0)}, "
                f"unsupported={len(stage.get('unsupported_constructs', []))}"
            )
        if stage["kind"] == "preservation-to-codegen-bridge":
            lines.append(
                f"  codegen bridge: profile={stage.get('profile')}, target={stage.get('target_id')}, "
                f"correspondence={stage.get('correspondence_status')}"
            )
        if stage["kind"] == "abi-linking-boundary-assessment":
            lines.append(
                f"  abi boundaries: composition={stage.get('composition_status')}, "
                f"applicability={stage.get('applicability')}, unconditional_proved=False"
            )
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
            sel_cov = inc.get("selection_coverage", {})
            extra = []
            if inc.get("strategy"):
                extra.append(f"strategy={inc['strategy']}")
            if inc.get("run_mode"):
                extra.append(f"mode={inc['run_mode']}")
            prefix = (", ".join(extra) + ", ") if extra else ""
            lines.append(
                f"  incremental: {prefix}workers={inc.get('max_workers')}, "
                f"cache hits={cache.get('hits', 0)}, misses={cache.get('misses', 0)}, stored={cache.get('stored', 0)}, "
                f"obligations selected={metrics.get('selected_obligations', 0)} reused={metrics.get('reused_obligations', 0)}, "
                f"total={metrics.get('total_wall_seconds')}s, proof={metrics.get('proof_wall_seconds')}s, "
                f"peak_rss={metrics.get('peak_rss_kib')}KiB"
            )
            widened = sel_cov.get("all_widened_reasons") or []
            if widened:
                lines.append("  widened reasons: " + ", ".join(widened))
        if stage["kind"] == "verification-replay-bundle":
            cov = stage.get("coverage") or {}
            lines.append(
                f"  replay bundle: strategy={stage.get('strategy')}, scope={stage.get('proof_scope')}, "
                f"targets={cov.get('total_targets', 0)}, complete={cov.get('complete')}"
            )
        if stage["kind"] == "complete-coverage-gate-report":
            cov = stage.get("coverage") or {}
            anns = cov.get("annotations") or {}
            outs = cov.get("proof_outcomes") or {}
            telem = stage.get("telemetry") or {}
            lines.append(
                f"  gate verdict: {stage.get('overall_verdict')} "
                f"(unconditional_proved={stage.get('unconditional_proved')}, exit={stage.get('exit_code')})"
            )
            lines.append(
                f"  gate coverage: annotations ready={anns.get('ready', 0)} pending={anns.get('pending', 0)}; "
                + ", ".join(f"{o}={outs.get(o, 0)}" for o in OUTCOMES)
            )
            lines.append(
                f"  gate profiles: declared={len(stage.get('declared_profiles', ()))}, "
                f"examined={len(stage.get('examined_profiles', ()))}, "
                f"unexamined={', '.join(stage.get('unexamined_profiles', ())) or 'none'}"
            )
            lines.append(
                f"  gate telemetry: total={telem.get('total_wall_seconds', 0.0)}s, "
                f"proof={telem.get('proof_wall_seconds', 0.0)}s, "
                f"peak_rss={telem.get('peak_rss_kib', 0)}KiB, "
                f"hits={telem.get('evidence_hits', 0)}, misses={telem.get('evidence_misses', 0)}"
            )
            blockers = stage.get("blockers") or []
            if blockers:
                lines.append(f"  gate blockers: {len(blockers)}")
                for blk in blockers:
                    lines.append(f"    blocker {blk.get('code')}: {blk.get('message')}")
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
            if "body_support" in profile:
                text += ", bodies " + ", ".join(f"{k}={v}" for k, v in profile["body_support"].items())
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
