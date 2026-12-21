"""Join distinct actual configurations without merging canonical identities."""

import copy

from .policy import CoverageError, digest


def combine(reports):
    """Combine ``{selected_profile_id: complete_inventory_report}``.

    Each input must examine only its named profile. Preserve the complete input
    reports separately; hashes here identify them without hiding failed or
    unexamined results. Actual compile-context provenance stays in each profile.
    """
    if not reports:
        raise CoverageError("no configuration reports")
    first = next(iter(reports.values()))
    if first.get("schema_version") != 1 or first.get("kind") != "source-inventory":
        raise CoverageError("requires schema-1 source inventories")
    shared = ("source_root", "source_revision", "toolchain", "profile_definitions", "scope")
    declared = [p["id"] for p in first["profiles"]]
    if len(set(declared)) != len(declared):
        raise CoverageError("duplicate declared profile")
    selected = {}
    for identifier, report in reports.items():
        if report.get("schema_version") != 1 or report.get("kind") != "source-inventory":
            raise CoverageError("requires schema-1 source inventories")
        if any(report[key] != first[key] for key in shared):
            raise CoverageError("configuration reports differ in source, toolchain, profiles or scope")
        if [p["id"] for p in report["profiles"]] != declared or identifier not in declared:
            raise CoverageError("configuration reports declare different profiles")
        for profile in report["profiles"]:
            if profile["id"] != identifier and profile["status"] != "unexamined":
                raise CoverageError("each configuration input may examine only its named profile")
            if profile["id"] == identifier:
                selected[identifier] = copy.deepcopy(profile)
    combined = copy.deepcopy(first)
    combined["profiles"] = [selected.get(p["id"], copy.deepcopy(p)) for p in first["profiles"]]
    combined["source_dirty"] = any(r.get("source_dirty") for r in reports.values())
    combined["configuration_reports"] = [{"profile_id": identifier, "report_fingerprint": digest(report)} for identifier, report in reports.items()]
    visible = {p["id"]: {f["id"] for f in p["functions"]} for p in combined["profiles"]}
    for profile in combined["profiles"]:
        for entry in profile["functions"]:
            entry["profile_visibility"] = {p["id"]: ("visible" if entry["id"] in visible[p["id"]] else "absent")
                                           if p["status"] == "inventoried" else p["status"] for p in combined["profiles"]}
    return combined
