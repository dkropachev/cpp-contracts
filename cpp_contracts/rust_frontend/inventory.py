"""Compiler-selected Rust definitions, scalar body support and annotation backlog."""

from ..shared.schema import canonical_digest
from ..shared.scalar import SharedUnsupported, check_scalar_body
from .extract import RustExtractionError, extract_rust_shared_input


def _definition(unit):
    try:
        check_scalar_body(unit)
    except SharedUnsupported as error:
        support, reason = "unsupported", unit["unsupported_reason"] or str(error)
    else:
        support, reason = "supported", None
    return {
        "target_id": unit["target_id"],
        "qualified_name": unit["qualified_name"],
        "source": unit["source"],
        "source_receipt": unit["source_receipt"],
        "dependencies": unit["dependencies"],
        "body_support": support,
        "reason": reason,
        "annotation": unit["contract"]["status"],
        "profile_id": unit["profile_id"],
        "freshness": unit["freshness"],
        "receipt_sha256": canonical_digest(unit["source_receipt"]),
        "unit_fingerprint": unit["unit_fingerprint"],
    }


def inventory_rust(manifest_path, **selection):
    """List all selected functions, including definitions without annotations.

    Counts are unknown for unexamined profiles. A supported body has passed
    both scalar translations, which says nothing about theorem validity.
    """
    bundle = extract_rust_shared_input(manifest_path, include_uncontracted=True, **selection)
    return inventory_from_bundle(bundle)


def inventory_from_bundle(bundle):
    """Project an all-definition extraction without a second compiler invocation."""
    invocation = bundle["metadata"]
    profiles = []
    for profile in bundle["profiles"]:
        rows = [_definition(unit) for unit in profile["units"]]
        counts = None
        if profile["status"] == "extracted":
            if len(rows) != invocation["definition_count"]:
                raise RustExtractionError("inventory does not cover all compiler-selected functions")
            supported = sum(row["body_support"] == "supported" for row in rows)
            pending = sum(row["annotation"] == "pending" for row in rows)
            counts = {
                "definitions": len(rows),
                "supported": supported,
                "unsupported": len(rows) - supported,
                "pending": pending,
                "ready": len(rows) - pending,
            }
        profiles.append({
            **{key: profile[key] for key in ("id", "configuration", "input_fingerprint", "status", "reason")},
            "counts": counts,
            "definitions": rows,
        })
    return {
        "kind": "rust-function-inventory",
        "schema_version": 1,
        "source_root": bundle["source_root"],
        "source_revision": bundle["source_revision"],
        "source_dirty": bundle["source_dirty"],
        "frontend": bundle["frontend"],
        "toolchain": bundle["toolchain"],
        "invocation": invocation,
        "profiles": profiles,
    }


def internal_call_sites(caller, callee):
    """Resolve a selected call edge, including those in nested coroutine bodies.

    Direct dependency entries have no block index. For an async constructor
    the calls in its future must be resolved in promoted MIR by DefPathHash.
    Neither form implies that the call is reached or that its contract holds.
    """
    sites = []
    for dep in caller["dependencies"]:
        if (dep["kind"] == "internal" and dep["target_id"] == callee["target_id"]
                and dep["qualified_name"] == callee["qualified_name"]):
            sites.append({"kind": "dependency"})
    target = callee["source_receipt"]
    for frame in caller["source_receipt"]["coroutines"]:
        for block in frame.get("blocks") or ():
            if (not block["cleanup"] and block["kind"] in ("call", "poll")
                    and block.get("def_hash") == target["def_hash"]
                    and block.get("callee") == target["def_path"]):
                sites.append({"kind": "coroutine", "frame": frame["def_hash"],
                              "block": block["block"], "source": block["source"]})
    return sites
