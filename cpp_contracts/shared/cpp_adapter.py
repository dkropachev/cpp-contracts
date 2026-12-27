"""Adapt C++ Clang inventory, sidecar lint, and scalar IR to the shared interface (#44).

Preserves canonical Clang identities, exact parse contexts, sidecar bindings,
C++ machine arithmetic semantics, dependency closures, and toolchain freshness
without requiring any Rust packages or compiler driver.
"""

import hashlib
from pathlib import Path

from .scalar import SharedUnsupported
from .schema import (
    INPUT_KIND,
    SCHEMA_VERSION,
    SEMANTICS,
    canonical_digest,
    unit_fingerprint,
    validate_shared_input,
    validate_unit,
)

_SOURCE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()

CPP_ADAPTER_VERSION = "1.0.0"

SCALAR_CPP_CLEANUP = {
    "order": "reverse-completed-declarations",
    "on": ["fallthrough", "return", "break", "continue", "exception"],
    "transition": "end-scalar-lifetime",
    "nontrivial_destructors": "unsupported",
}


def cpp_adapter_identity():
    here = Path(__file__).parent
    data = {
        "adapter": "cpp_contracts.shared.cpp_adapter",
        "version": CPP_ADAPTER_VERSION,
        "schema_version": SCHEMA_VERSION,
        "semantics": SEMANTICS,
        "cpp_adapter_sha256": canonical_digest((here / "cpp_adapter.py").read_text()),
        "schema_sha256": canonical_digest((here / "schema.py").read_text()),
    }
    return {**data, "fingerprint": canonical_digest(data)}


def adapt_cpp_type(cpp_type):
    if not isinstance(cpp_type, dict) or not isinstance(cpp_type.get("kind"), str):
        raise SharedUnsupported("invalid C++ type descriptor")
    kind = cpp_type["kind"]
    if kind == "mathematical-integer":
        return {"kind": "mathematical-integer"}
    if kind == "bool":
        return {"kind": "bool", "bits": 1, "signed": False}
    if kind == "integer":
        result = {"kind": "integer", "bits": cpp_type["bits"], "signed": cpp_type["signed"]}
        if cpp_type.get("cpp"):
            result["source_type"] = cpp_type["cpp"]
        return result
    if kind == "void":
        return {"kind": "void"}
    if kind == "pointer":
        result = {"kind": "pointer"}
        if cpp_type.get("cpp"):
            result["source_type"] = cpp_type["cpp"]
        return result
    if kind == "record":
        result = {"kind": "record"}
        if cpp_type.get("cpp"):
            result["source_type"] = cpp_type["cpp"]
        return result
    return {"kind": "opaque", **({"source_type": cpp_type["cpp"]} if cpp_type.get("cpp") else {})}


def _adapt_span(source):
    if isinstance(source, dict) and set(source) == {"begin", "end"}:
        return source
    if isinstance(source, dict) and {"file", "line", "column"} <= set(source):
        loc = {
            "file": source["file"],
            "line": int(source["line"]),
            "column": int(source["column"]),
            "offset": int(source.get("offset", 0)),
        }
        return {"begin": loc, "end": loc}
    loc = {"file": "<unknown>", "line": 1, "column": 1, "offset": 0}
    return {"begin": loc, "end": loc}


def adapt_cpp_contract_expr(node):
    op = node.get("op")
    type_ = adapt_cpp_type(node["type"])
    if op == "literal":
        return {"op": "literal", "type": type_, "value": node["value"]}
    if op == "symbol":
        return {"op": "symbol", "type": type_, "name": node["name"]}
    if op == "to-math":
        return {"op": "to-math", "type": type_, "value": adapt_cpp_contract_expr(node["value"])}
    if op == "old":
        return {"op": "old", "type": type_, "value": adapt_cpp_contract_expr(node["value"])}
    if op == "unary!":
        return {"op": "unary!", "type": type_, "value": adapt_cpp_contract_expr(node["value"])}
    if op == "conditional":
        return {
            "op": "conditional",
            "type": type_,
            "condition": adapt_cpp_contract_expr(node["condition"]),
            "then": adapt_cpp_contract_expr(node["then"]),
            "otherwise": adapt_cpp_contract_expr(node["otherwise"]),
        }
    if op in {"+", "-", "*", "/", "%"}:
        domain = node.get("domain", "mathematical")
        adapted = {
            "op": op,
            "type": type_,
            "domain": domain,
            "left": adapt_cpp_contract_expr(node["left"]),
            "right": adapt_cpp_contract_expr(node["right"]),
        }
        if domain == "machine":
            adapted["overflow"] = "undefined" if node["type"].get("signed") else "modulo-2^bits"
        return adapted
    if op in {"==", "!=", "<", "<=", ">", ">=", "&&", "||", "==>"}:
        return {
            "op": op,
            "type": type_,
            "left": adapt_cpp_contract_expr(node["left"]),
            "right": adapt_cpp_contract_expr(node["right"]),
        }
    raise SharedUnsupported("C++ contract expression needs a checked shared rule: " + str(op))


def adapt_cpp_contract(contract, *, strict=True):
    predicates = contract["predicates"]
    if strict and (predicates.get("loop-invariant") or predicates.get("ghost") or contract.get("models")):
        raise SharedUnsupported("loop/ghost/model obligations need an extended semantics")
    if strict and any(p.get("op") != "empty-footprint" for p in predicates.get("modifies", [])):
        raise SharedUnsupported("nonempty modification footprint needs a checked state model")
    throws = predicates.get("throws", [])
    if strict and (
        not throws or any(p.get("op") != "literal" or p.get("value") is not False for p in throws)
    ):
        raise SharedUnsupported("only explicit throws false is supported for this nonthrowing subset")

    def adapt_list(items):
        out = []
        for item in items:
            out.append(adapt_cpp_contract_expr(item))
        return out

    try:
        requires = adapt_list(predicates.get("requires", []))
        ensures = adapt_list(predicates.get("ensures", []))
    except SharedUnsupported:
        if strict:
            raise
        requires = []
        ensures = []

    adapted_throws = []
    for item in throws:
        if item.get("op") == "literal" and item.get("type", {}).get("kind") == "bool":
            adapted_throws.append({"op": "literal", "type": {"kind": "bool", "bits": 1, "signed": False}, "value": item["value"]})
        else:
            adapted_throws.append({"op": "exception-outcome", "raw": item})

    contract_payload = {
        "status": contract["status"],
        "requires": requires,
        "ensures": ensures,
        "outcomes": {"throws": adapted_throws, "panics": "forbidden"},
        "modifies": list(predicates.get("modifies", [])),
        "models": dict(contract.get("models", {})),
        "proof": contract.get("proof"),
    }
    return {
        **contract_payload,
        "annotation_source": contract.get("annotation_source") or {"file": "<sidecar>", "line": 1, "column": 1},
        "contract_fingerprint": canonical_digest({**contract_payload, "pure": bool(contract.get("pure", False))}),
    }


def _adapt_cpp_expr(node, param_ids):
    op = node["op"]
    type_ = adapt_cpp_type(node["type"])
    base = {"id": node["id"], "op": op, "source": _adapt_span(node["source"]), "type": type_}
    if op == "literal":
        if type_["kind"] not in {"integer", "bool"} or not isinstance(node["value"], int) or node["value"] < 0:
            raise SharedUnsupported("negative/nonintegral source literal")
        return {**base, "value": bool(node["value"]) if type_["kind"] == "bool" else int(node["value"])}
    if op == "load":
        place = node.get("place", {})
        if place.get("op") != "variable" or place.get("variable") not in param_ids:
            raise SharedUnsupported("load needs an initialized live scalar parameter")
        return {
            "id": node["id"],
            "op": "parameter",
            "source": _adapt_span(node["source"]),
            "type": type_,
            "parameter": place["variable"],
            "requires": list(node["requires"]),
        }
    if op == "convert":
        return {
            **base,
            "value": _adapt_cpp_expr(node["value"], param_ids),
            "rule": node["rule"],
            "requires": [],
            "outcomes": ["normal"],
        }
    if op == "binary":
        operator = node["operator"]
        if operator in {"==", "!=", "<", "<=", ">", ">=", "&&", "||"}:
            domain = {
                "arithmetic": "non-arithmetic",
                "type": type_,
                "overflow": "not-applicable",
            }
        else:
            domain = {
                "arithmetic": node["domain"]["arithmetic"],
                "type": adapt_cpp_type(node["domain"]["type"]),
                "overflow": node["domain"]["overflow"],
            }
        requires = list(node["requires"])
        outcomes = ["normal"]
        if domain["overflow"] == "undefined":
            outcomes.append("ub")
        elif domain["overflow"] in {"panic-on-overflow", "trap"}:
            outcomes.append("overflow-trap")
        return {
            **base,
            "operator": operator,
            "left": _adapt_cpp_expr(node["left"], param_ids),
            "right": _adapt_cpp_expr(node["right"], param_ids),
            "domain": domain,
            "requires": requires,
            "outcomes": outcomes,
        }
    if op == "unary":
        domain = {
            "arithmetic": node["domain"]["arithmetic"],
            "type": adapt_cpp_type(node["domain"]["type"]),
            "overflow": node["domain"]["overflow"],
        }
        requires = list(node["requires"])
        outcomes = ["normal"]
        if domain["overflow"] == "undefined":
            outcomes.append("ub")
        return {
            **base,
            "operator": node["operator"],
            "operand": _adapt_cpp_expr(node["operand"], param_ids),
            "domain": domain,
            "requires": requires,
            "outcomes": outcomes,
        }
    if op == "conditional":
        return {
            **base,
            "condition": _adapt_cpp_expr(node["condition"], param_ids),
            "then": _adapt_cpp_expr(node["then"], param_ids),
            "else": _adapt_cpp_expr(node["else"], param_ids),
        }
    raise SharedUnsupported("no checked expression rule for " + op)


def _adapt_cpp_stmt(node, param_ids):
    if isinstance(node, list):
        raise SharedUnsupported("declaration groups need checked local/lifetime semantics")
    op = node["op"]
    type_ = adapt_cpp_type(node["type"])
    base = {"id": node["id"], "op": op, "source": _adapt_span(node["source"]), "type": type_}
    if op == "scope":
        if len(node["statements"]) != 1 or node["cleanup"] != SCALAR_CPP_CLEANUP:
            raise SharedUnsupported("scope needs a single terminal return/branch and scalar cleanup")
        return {
            **base,
            "cleanup": {
                "order": "reverse-completed-declarations",
                "transition": "end-scalar-lifetime",
            },
            "statements": [_adapt_cpp_stmt(node["statements"][0], param_ids)],
        }
    if op == "return":
        if node["value"] is None:
            raise SharedUnsupported("void return is outside the scalar unsigned subset")
        return {**base, "value": _adapt_cpp_expr(node["value"], param_ids)}
    if op == "if":
        if node["else"] is None:
            raise SharedUnsupported("if statement without else is outside the terminal scalar subset")
        return {
            **base,
            "condition": _adapt_cpp_expr(node["condition"], param_ids),
            "then": _adapt_cpp_stmt(node["then"], param_ids),
            "else": _adapt_cpp_stmt(node["else"], param_ids),
        }
    raise SharedUnsupported("no checked terminal control rule for " + op)


def _adapt_dependencies(deps):
    adapted = []
    for dep in deps:
        kind = dep.get("kind", "internal")
        if kind not in {"internal", "external", "intrinsic", "unresolved"}:
            kind = "external" if dep.get("external") else "internal"
        status = dep.get("status", "unproved")
        if status not in {"extracted", "incomplete", "unsupported", "unproved", "proved"}:
            status = "unproved"
        adapted.append({
            "target_id": dep.get("target_id") or dep.get("id") or dep.get("qualified_name") or "<unknown>",
            "qualified_name": dep.get("qualified_name") or dep.get("name") or dep.get("target_id") or "<unknown>",
            "kind": kind,
            "status": status,
            "used_as_axiom": bool(dep.get("used_as_axiom", False)),
        })
    return adapted


def adapt_cpp_function(function, contract, *, profile=None, ir=None, strict=True):
    """Adapt one C++ IR function + typed sidecar contract into a validated shared VerificationUnit."""
    adapter_id = cpp_adapter_identity()
    profile_id = profile["id"] if profile else contract.get("profile_id", "c++23-dev")
    profile_fp = (
        profile["input_fingerprint"]
        if profile and profile.get("input_fingerprint")
        else canonical_digest({"profile_id": profile_id})
    )
    compiler_fp = (
        canonical_digest(ir["toolchain"])
        if ir and ir.get("toolchain")
        else canonical_digest({"compiler": "clang"})
    )
    params = [
        {
            "id": p["id"],
            "name": p["name"],
            "type": adapt_cpp_type(p["type"]),
            "source": _adapt_span(p["source"]),
        }
        for p in function.get("parameters", [])
    ]
    param_ids = {p["id"] for p in params}
    result_type = adapt_cpp_type(function["result_type"]) if function.get("result_type") else {"kind": "void"}

    extraction_status = function["extraction_status"]
    closure_status = function["closure_status"]
    unsupported_reason = function.get("unsupported_reason")
    body = None

    if extraction_status == "extracted":
        try:
            body = _adapt_cpp_stmt(function["body"], param_ids)
        except SharedUnsupported as error:
            if strict:
                raise
            extraction_status = "unsupported"
            closure_status = "unsupported"
            unsupported_reason = str(error)
            body = None
    else:
        unsupported_reason = unsupported_reason or ("C++ IR extraction status is " + extraction_status)

    adapted_contract = adapt_cpp_contract(contract, strict=strict)
    owner = function.get("owner") or contract.get("source") or {"file": "<unknown>", "line": 1, "column": 1}
    sidecar_file = (
        contract.get("annotation_source", {}).get("file")
        or (owner["file"] + ".contracts.hpp")
    )
    source_receipt = {
        "language": "cpp",
        "canonical_signature": function.get("canonical_signature") or function.get("qualified_name", "<unknown>"),
        "sidecar_file": sidecar_file,
        "usr": function.get("usr", ""),
        "noexcept": bool(function.get("noexcept", False)),
        "observing_contexts": function.get("observing_contexts", []),
    }

    target_id = function["id"]
    if not target_id.startswith("clang:"):
        target_id = "clang:" + canonical_digest(target_id)

    unit = {
        "target_id": target_id,
        "qualified_name": function.get("qualified_name") or target_id,
        "language": "cpp",
        "profile_id": profile_id,
        "source": _adapt_span(owner),
        "extraction_status": extraction_status,
        "closure_status": closure_status,
        "unsupported_reason": unsupported_reason,
        "parameters": params,
        "result_type": result_type,
        "body": body,
        "dependencies": _adapt_dependencies(function.get("dependencies", [])),
        "assumptions": list(function.get("assumptions", [])),
        "contract": adapted_contract,
        "freshness": {
            "source_fingerprint": function.get("source_fingerprint") or canonical_digest({"source": owner}),
            "dependency_fingerprint": function.get("dependency_fingerprint") or canonical_digest({"deps": []}),
            "ir_fingerprint": canonical_digest({
                "profile_id": profile_id,
                "extraction_status": extraction_status,
                "closure_status": closure_status,
                "parameters": params,
                "result_type": result_type,
                "body": body if body is not None else function.get("body"),
                "noexcept": bool(function.get("noexcept", False)),
                "observable_outcomes": function.get("observable_outcomes", []),
                "observing_contexts": function.get("observing_contexts", []),
                "unsupported_reason": unsupported_reason,
            }),
            "contract_fingerprint": adapted_contract["contract_fingerprint"],
            "profile_input_fingerprint": profile_fp,
            "compiler_fingerprint": compiler_fp,
            "frontend_fingerprint": adapter_id["fingerprint"],
        },
        "source_receipt": source_receipt,
    }
    unit["unit_fingerprint"] = unit_fingerprint(unit)
    return validate_unit(unit, expected_language="cpp", expected_profile=profile_id)


def adapt_cpp_bundle(ir, contracts):
    """Adapt complete C++ IR and typed sidecar lint reports to a shared-verification-input bundle."""
    adapter_id = cpp_adapter_identity()
    joined = {(entry["profile_id"], entry["target_id"]): entry for entry in contracts["contracts"]}
    profiles = []
    for profile in ir["profiles"]:
        units = []
        for function in profile["functions"]:
            contract = joined.get((profile["id"], function["id"]))
            if contract is None:
                raise SharedUnsupported(f"missing canonical sidecar contract for {function['id']} in {profile['id']}")
            units.append(adapt_cpp_function(function, contract, profile=profile, ir=ir, strict=False))
        profiles.append({
            "id": profile["id"],
            "status": profile["status"],
            "reason": profile.get("reason"),
            "input_fingerprint": profile.get("input_fingerprint"),
            "configuration": {
                "profile_id": profile["id"],
                "definitions": ir.get("profile_definitions", {}),
            },
            "units": units,
        })

    bundle = {
        "schema_version": SCHEMA_VERSION,
        "kind": INPUT_KIND,
        "semantics": SEMANTICS,
        "language": "cpp",
        "frontend": {
            "name": "cpp-clang-sidecar",
            "version": CPP_ADAPTER_VERSION,
            "stage": "clang-ast-to-verification-ir",
            "implementation_fingerprint": canonical_digest({
                "ir_implementation": ir["implementation"],
                "adapter": adapter_id,
            }),
            "compiler_identity": ir["toolchain"],
        },
        "source_root": ir.get("source_root") or contracts.get("source_root", "."),
        "source_revision": ir.get("source_revision"),
        "source_dirty": ir.get("source_dirty"),
        "toolchain": ir["toolchain"],
        "trusted_components": list(ir.get("trusted_components", ["pinned Clang AST extraction"])),
        "profiles": profiles,
    }
    return validate_shared_input(bundle)


def extract_cpp_shared_input(source_root, compilation_database, profiles, toolchain_lock, **options):
    """Extract fresh C++ inventory, sidecar lint, and scalar IR into the shared interface."""
    from cpp_contracts.verification.check import source_inputs
    ir, contracts, _ = source_inputs(source_root, compilation_database, profiles, toolchain_lock, **options)
    return adapt_cpp_bundle(ir, contracts)
