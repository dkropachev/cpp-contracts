"""Opt-in lifetime IR identity and validation; scalar consumers reject this dialect."""

import hashlib
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import (NODE_FIELDS, CHILD_FIELDS, STATEMENTS, EXPRESSIONS,
    PLACES, IRError, validate_type as scalar_type, _source, _variable)

SCHEMA_VERSION = 1
SEMANTICS = "cpp-contracts.record-lifetime-cpp23.v1"
FIELDS = {**NODE_FIELDS,
          "record-reference": {"variable"},
          "field": {"receiver", "name", "requires"},
          "construct": {"variable", "invocation", "cleanup", "partial_construction"},
          "destroy": {"receiver", "invocation", "requires"},
          "initialize-field": {"field", "value"}}
CHILDREN = {**CHILD_FIELDS, "field": {"receiver": "expression"},
            "construct": {"invocation": "expression", "cleanup": "expression"},
            "destroy": {"receiver": "expression", "invocation": "expression"},
            "initialize-field": {"field": "place", "value": "expression?"}}


def implementation_identity():
    modules = [{"module": "cpp_contracts.lifetime." + path.stem,
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
               for path in sorted(Path(__file__).parent.glob("*")) if path.suffix in {".py", ".antt"}]
    import cpp_contracts.contracts as contracts_package
    contract_root = Path(contracts_package.__file__).parent
    helpers = {name: hashlib.sha256((contract_root / name).read_bytes()).hexdigest() for name in ("__init__.py", "source.py")}
    doc = Path(__file__).resolve().parents[2] / "docs/lifetime/README.md"
    specification = {"sha256": hashlib.sha256(doc.read_bytes()).hexdigest()} if doc.is_file() else {"state": "not-packaged"}
    return {"extractor": "cpp_contracts.lifetime", "semantics": SEMANTICS,
            "modules": modules, "shared_record_helpers": helpers, "specification": specification,
            "fingerprint": digest({"modules": modules, "shared_record_helpers": helpers, "specification": specification, "semantics": SEMANTICS})}


def validate_type(value):
    if not isinstance(value, dict):
        raise IRError("invalid lifetime type")
    if value.get("kind") == "reference":
        if set(value) != {"kind", "referent", "category"} or value["category"] not in {"lvalue", "rvalue"}:
            raise IRError("invalid record reference type")
        validate_type(value["referent"])
        if value["referent"]["kind"] != "record":
            raise IRError("only record references supported")
    elif value.get("kind") == "record":
        if set(value) != {"kind", "id", "usr", "cpp", "fields", "destructor"}:
            raise IRError("invalid record descriptor")
        if any(not isinstance(value[k], str) or not value[k] for k in ("id", "usr", "cpp", "destructor")) or not isinstance(value["fields"], list):
            raise IRError("invalid record identity/fields")
        names = set()
        for field in value["fields"]:
            if not isinstance(field, dict) or set(field) != {"name", "type", "source"}:
                raise IRError("invalid record field")
            if not isinstance(field["name"], str) or not field["name"] or field["name"] in names:
                raise IRError("invalid/duplicate record field name")
            names.add(field["name"])
            scalar_type(field["type"])
            if field["type"]["kind"] not in {"integer", "bool", "pointer"}:
                raise IRError("only scalar record fields supported")
            _source(field["source"])
    else:
        scalar_type(value)


def _roles(value, seen, role="statement"):
    if role.endswith("?"):
        if value is None:
            return
        role = role[:-1]
    if role in {"statements", "expressions", "handlers"}:
        if not isinstance(value, list):
            raise IRError("expected lifetime child list")
        role = {"statements": "statement", "expressions": "expression", "handlers": "handler"}[role]
        for child in value:
            _roles(child, seen, role)
        return
    if role == "statement" and isinstance(value, list):
        for child in value:
            _roles(child, seen, role)
        return
    if not isinstance(value, dict) or not isinstance(value.get("op"), str):
        raise IRError("lifetime child missing node discriminator")
    op = value["op"]
    allowed = {"statement": STATEMENTS | {"construct", "initialize-field"},
               "expression": EXPRESSIONS | {"record-reference", "destroy"},
               "place": PLACES | {"field"}, "handler": {"catch"}}
    if op not in allowed.get(role, set()):
        raise IRError("invalid operation for lifetime " + role)
    if value["id"] in seen:
        raise IRError("duplicate lifetime node identity")
    seen.add(value["id"])
    for field, child_role in CHILDREN.get(op, {}).items():
        _roles(value[field], seen, child_role)
    if op == "construct":
        _variable(value["variable"], validate_type)
        if (value["variable"]["type"]["kind"] != "record" or value["invocation"].get("op") != "call"
                or value["cleanup"].get("op") != "destroy" or value["partial_construction"] != "scalar-fields-no-record-subobjects"):
            raise IRError("invalid record construction rule")
    if op == "destroy" and (value["receiver"].get("type", {}).get("kind") != "record" or value["invocation"].get("op") != "call"):
        raise IRError("invalid record destruction rule")
    if op == "record-reference" and (not isinstance(value["variable"], str) or not value["variable"] or value["type"]["kind"] != "record"):
        raise IRError("invalid record reference")
    if op == "field":
        receiver_type = value["receiver"].get("type", {})
        if receiver_type.get("kind") != "record" or not isinstance(value["name"], str):
            raise IRError("invalid field receiver")
        fields = {field["name"]: field["type"] for field in receiver_type["fields"]}
        if fields.get(value["name"]) != value["type"]:
            raise IRError("field differs from exact receiver record")
    if op == "initialize-field" and value["field"].get("op") != "field":
        raise IRError("initializer does not target a field")


def validate_node_descriptors(node, *, type_validator=validate_type):
    from cpp_contracts.ir import validate_node_descriptors as scalar_descriptors
    if node["op"] == "scope":
        if node["cleanup"] != {"order": "reverse-completed-declarations", "on": ["fallthrough", "return", "break", "continue", "exception"], "transition": "invoke-destructor-then-end-lifetime", "partial": "completed-records-only"}:
            raise IRError("invalid lifetime cleanup descriptor")
    else:
        scalar_descriptors(node, type_validator=type_validator)


def validate(report):
    from cpp_contracts.ir.schema import validate as core_validate
    core_validate(report, semantics=SEMANTICS, schema_version=SCHEMA_VERSION, node_fields=FIELDS, type_validator=validate_type, node_descriptor_validator=validate_node_descriptors)
    for profile in report["profiles"]:
        for function in profile["functions"]:
            if function["extraction_status"] == "extracted":
                _roles(function["body"], set())
    return report
