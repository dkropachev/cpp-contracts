"""Compiler-selected Rust definitions, scalar body support and annotation backlog."""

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
