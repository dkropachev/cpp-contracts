"""Opt-in lifetime IR identity and validation; scalar consumers reject this dialect."""

import hashlib
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import (NODE_FIELDS, CHILD_FIELDS, STATEMENTS, EXPRESSIONS,
    PLACES, IRError, validate_type as scalar_type, _source, _variable)

SCHEMA_VERSION = 2
SEMANTICS = "cpp-contracts.record-lifetime-cpp23.v2"
FIELDS = {**NODE_FIELDS,
          "record-reference": {"variable"},
          "field": {"receiver", "name", "requires"},
          "construct": {"variable", "invocation", "cleanup", "partial_construction"},
          "destroy": {"receiver", "invocation", "requires"},
          "subobject-reference": {"receiver", "name", "field_usr"},
          "construct-subobject": {"receiver", "invocation"},
          "constructor-body": {"body", "cleanups", "cleanup_origins"},
          "destructor-body": {"body", "cleanups", "cleanup_origins"},
          "initialize-field": {"field", "value"}}
CHILDREN = {**CHILD_FIELDS, "field": {"receiver": "expression"},
            "construct": {"invocation": "expression", "cleanup": "expression"},
            "destroy": {"receiver": "expression", "invocation": "expression"},
            "subobject-reference": {"receiver": "expression"},
            "construct-subobject": {"receiver": "expression", "invocation": "expression"},
            "constructor-body": {"body": "statement", "cleanups": "expressions"},
            "destructor-body": {"body": "statement", "cleanups": "expressions"},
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


def validate_type(value, _records=()):
    if not isinstance(value, dict):
        raise IRError("invalid lifetime type")
    if value.get("kind") == "reference":
        if set(value) != {"kind", "referent", "category"} or value["category"] not in {"lvalue", "rvalue"}:
            raise IRError("invalid record reference type")
        validate_type(value["referent"], _records)
        if value["referent"]["kind"] != "record":
            raise IRError("only record references supported")
    elif value.get("kind") == "record":
        if set(value) != {"kind", "id", "usr", "cpp", "fields", "destructor"}:
            raise IRError("invalid record descriptor")
        if any(not isinstance(value[k], str) or not value[k] for k in ("id", "usr", "cpp", "destructor")) or not isinstance(value["fields"], list):
            raise IRError("invalid record identity/fields")
        if value['id'] in _records or len(_records) >= 64:
            raise IRError('recursive or excessively deep by-value record descriptor')
        names, usrs = set(), set()
        for field in value["fields"]:
            if not isinstance(field, dict) or set(field) != {"name", "usr", "type", "source"}:
                raise IRError("invalid record field")
            if not isinstance(field["name"], str) or not field["name"] or field["name"] in names:
                raise IRError("invalid/duplicate record field name")
            names.add(field["name"])
            if not isinstance(field['usr'],str) or not field['usr'] or field['usr'] in usrs:
                raise IRError('record field requires its actual declaration USR')
            usrs.add(field['usr'])
            validate_type(field["type"], (*_records, value['id']))
            if field["type"]["kind"] not in {"integer", "bool", "pointer", "record"}:
                raise IRError("unsupported record field type")
            _source(field["source"])
    else:
        scalar_type(value)


def _roles(value, seen, role="statement", function=None):
    if role.endswith("?"):
        if value is None:
            return
        role = role[:-1]
    if role in {"statements", "expressions", "handlers"}:
        if not isinstance(value, list):
            raise IRError("expected lifetime child list")
        role = {"statements": "statement", "expressions": "expression", "handlers": "handler"}[role]
        for child in value:
            _roles(child, seen, role, function)
        return
    if role == "statement" and isinstance(value, list):
        for child in value:
            _roles(child, seen, role, function)
        return
    if not isinstance(value, dict) or not isinstance(value.get("op"), str):
        raise IRError("lifetime child missing node discriminator")
    op = value["op"]
    allowed = {"statement": STATEMENTS | {"construct", "initialize-field", "construct-subobject", "constructor-body", "destructor-body"},
               "expression": EXPRESSIONS | {"record-reference", "destroy", "subobject-reference"},
               "place": PLACES | {"field"}, "handler": {"catch"}}
    if op not in allowed.get(role, set()):
        raise IRError("invalid operation for lifetime " + role)
    if value["id"] in seen:
        raise IRError("duplicate lifetime node identity")
    seen.add(value["id"])
    for field, child_role in CHILDREN.get(op, {}).items():
        _roles(value[field], seen, child_role, function)
    if op == "construct":
        _variable(value["variable"], validate_type)
        if (value["variable"]["type"]["kind"] != "record" or value["invocation"].get("op") != "call"
                or value["cleanup"].get("op") != "destroy" or value["partial_construction"] != "recursive-completed-subobjects"):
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
    if op == 'subobject-reference':
        receiver = value['receiver'].get('type', {})
        fields = receiver.get('fields', []) if receiver.get('kind') == 'record' else []
        matches = [field for field in fields if field['name'] == value['name'] and field['usr'] == value['field_usr']]
        if len(matches) != 1 or matches[0]['type'] != value['type'] or value['type']['kind'] != 'record':
            raise IRError('subobject differs from exact canonical receiver field')
    if op == 'construct-subobject' and (value['receiver']['op'] != 'subobject-reference' or value['invocation']['op'] != 'call'):
        raise IRError('subobject construction requires its explicit canonical call')
    if op in {'constructor-body', 'destructor-body'}:
        origins = value['cleanup_origins']
        if function is None or value is not function['body'] or not isinstance(origins,list) or len(origins) != len(value['cleanups']):
            raise IRError('member cleanup wrapper must bind its owning function and children')
        parameters = function['parameters']
        if not parameters or parameters[0]['type']['kind'] != 'reference':
            raise IRError('member cleanup wrapper requires its represented self parameter')
        owner = parameters[0]['type']['referent']
        members = [field for field in owner['fields'] if field['type']['kind'] == 'record']
        if [origin.get('field_usr') for origin in origins] != [field['usr'] for field in reversed(members)]:
            raise IRError('member cleanup must include every record field in reverse declaration order')
        if op == 'constructor-body':
            prefix = value['body'].get('statements', [])[:len(owner['fields'])]
            initialized = [node['receiver']['field_usr'] for node in prefix if node['op'] == 'construct-subobject']
            if len(prefix) != len(owner['fields']) or initialized != [field['usr'] for field in members]:
                raise IRError('constructor must initialize every record field in declaration order')
        for cleanup, origin in zip(value['cleanups'],origins):
            receiver = cleanup.get('receiver', {})
            fields = receiver.get('receiver', {}).get('type', {}).get('fields', [])
            field = next((field for field in fields if field['usr'] == receiver.get('field_usr')), None)
            if (cleanup.get('op') != 'destroy' or receiver.get('op') != 'subobject-reference' or field is None
                    or origin != {'cleanup_node_id':cleanup['id'], 'invocation_node_id':cleanup['invocation']['id'],
                        'parent_function_id':function['id'], 'field_usr':field['usr'], 'field_source':field['source']}
                    or cleanup['invocation']['target'] != field['type']['destructor']
                    or receiver['receiver'].get('variable') != parameters[0]['id']
                    or receiver['receiver']['type'] != owner
                    or cleanup['invocation']['arguments'][0].get('field_usr') != field['usr']):
                raise IRError('member cleanup does not bind its actual field and destructor call')
    if op == 'load' and value['type']['kind'] == 'record':
        raise IRError('record values require explicit alias/construction rules')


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
                _roles(function["body"], set(), function=function)
    return report
