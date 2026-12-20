"""Versioned, JSON-compatible verification IR and its structural validator.

This schema is an extraction format, not a proof certificate. See docs/ir/v1.md
for transition rules and the source correspondence obligations.
"""

SCHEMA_VERSION = 1
SEMANTICS = "cpp-contracts.scalar-cpp23.v1"

# Every field here is required. Optional constructs have an explicit null value.
NODE_FIELDS = {
    "scope": {"statements", "cleanup"},
    "declare": {"variable", "initializer"},
    "evaluate": {"expression"},
    "if": {"condition", "then", "else"},
    "while": {"condition", "body"},
    "return": {"value"},
    "break": set(), "continue": set(), "nop": set(),
    "try": {"body", "handlers"},
    "catch": {"variable", "exception_type", "body"},
    "throw": {"value", "exception_type", "outcomes", "lifetime"},
    "literal": {"value"},
    "load": {"place", "requires"},
    "variable": {"variable"},
    "deref": {"pointer", "requires"},
    "address": {"place"},
    "convert": {"value", "rule"},
    "binary": {"operator", "left", "right", "domain", "requires", "evaluation"},
    "unary": {"operator", "operand", "domain", "requires"},
    "assign": {"place", "value", "operator", "domain", "requires", "evaluation"},
    "conditional": {"condition", "then", "else"},
    "call": {"target", "arguments", "outcomes", "evaluation"},
    "allocate": {"initializer", "allocated_type", "outcomes", "allocation_kind"},
    "deallocate": {"pointer", "requires", "allocation_kind"},
}


class IRError(ValueError):
    """Malformed IR or unsupported extraction request."""


def walk_nodes(value):
    if isinstance(value, dict):
        if "op" in value:
            yield value
        for child in value.values():
            yield from walk_nodes(child)
    elif isinstance(value, list):
        for child in value:
            yield from walk_nodes(child)


def validate(report):
    """Reject schema/semantics drift before serializing or interpreting a report."""
    if report.get("schema_version") != SCHEMA_VERSION or report.get("semantics") != SEMANTICS:
        raise IRError("unsupported IR schema or semantics version")
    if report.get("kind") != "verification-ir":
        raise IRError("expected verification-ir")
    if not report.get("implementation", {}).get("fingerprint"):
        raise IRError("missing extractor/semantics implementation identity")
    for profile in report["profiles"]:
        identities = set()
        for function in profile["functions"]:
            if function["id"] in identities:
                raise IRError("duplicate canonical function identity")
            identities.add(function["id"])
            seen = set()
            if function["extraction_status"] != "extracted" and function["body"] is not None:
                raise IRError("partial unsupported bodies must not escape extraction")
            for node in walk_nodes(function["body"]):
                expected = NODE_FIELDS.get(node["op"])
                if expected is None or set(node) != expected | {"id", "op", "source", "type"}:
                    raise IRError("invalid fields for IR node " + node["op"])
                if node["id"] in seen:
                    raise IRError("duplicate node identity")
                seen.add(node["id"])
                if not node["source"]["begin"]["file"]:
                    raise IRError("node missing source location")
    return report
