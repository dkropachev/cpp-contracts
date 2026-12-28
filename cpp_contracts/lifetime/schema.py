"""Opt-in lifetime IR identity and validation; scalar consumers reject this dialect."""

import hashlib
from dataclasses import dataclass
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import (NODE_FIELDS, CHILD_FIELDS, STATEMENTS, EXPRESSIONS,
    PLACES, IRError, validate_type as scalar_type, _source, _variable)

SCHEMA_VERSION = 6
SEMANTICS = "cpp-contracts.record-lifetime-cpp23.v6"
FIELDS = {**NODE_FIELDS,
          "record-reference": {"variable"},
          "record-reference-return": {"receiver"},
          "record-alias-call": {"invocation"},
          "field": {"receiver", "name", "requires"},
          "construct": {"variable", "invocation", "cleanup", "partial_construction"},
          "destroy": {"receiver", "invocation", "requires"},
          "subobject-reference": {"receiver", "name", "field_usr"},
          "construct-subobject": {"receiver", "invocation"},
          "constructor-body": {"body", "cleanups", "cleanup_origins"},
          "destructor-body": {"body", "cleanups", "cleanup_origins"},
          "record-result": set(),
          "record-initializer": {"receiver", "invocation", "mode", "prvalue"},
          "aggregate-initialize": {"receiver"},
          "trivial-copy": {"receiver", "value", "declaration"},
          "nrvo-body": {"body", "candidate", "return_node_id"},
          "nrvo-return": {"candidate", "copy", "cleanup"},
          "record-return": {"initializer", "cleanup"},
          "materialize-record": {"variable", "initializer", "cleanup"},
          "record-argument": {"variable", "initializer", "cleanup", "parameter"},
          "full-expression": {"body"},
          "defaulted-body": {"body", "declaration"},
          "initialize-field": {"field", "value"}}
CHILDREN = {**CHILD_FIELDS, "field": {"receiver": "expression"},
            "record-reference-return": {"receiver":"expression"},
            "record-alias-call": {"invocation":"expression"},
            "construct": {"invocation": "expression", "cleanup": "expression"},
            "destroy": {"receiver": "expression", "invocation": "expression?"},
            "subobject-reference": {"receiver": "expression"},
            "construct-subobject": {"receiver": "expression", "invocation": "expression"},
            "constructor-body": {"body": "statement", "cleanups": "expressions"},
            "destructor-body": {"body": "statement", "cleanups": "expressions"},
            "record-initializer": {"receiver": "expression", "invocation": "expression"},
            "aggregate-initialize": {"receiver": "expression"},
            "trivial-copy": {"receiver":"expression","value":"expression"},
            "nrvo-body": {"body":"statement"},
            "nrvo-return": {"copy":"expression","cleanup":"expression"},
            "record-return": {"initializer": "expression", "cleanup": "expression"},
            "materialize-record": {"initializer": "expression", "cleanup": "expression"},
            "record-argument": {"initializer": "expression", "cleanup": "expression"},
            "full-expression": {"body": "statement"},
            "defaulted-body": {"body": "statement"},
            "initialize-field": {"field": "place", "value": "expression?"}}
_BUILTIN_OPERATIONS_BY_ROLE = {
    "statement": STATEMENTS | {
        "construct", "initialize-field", "construct-subobject", "constructor-body",
        "destructor-body", "record-return", "full-expression", "defaulted-body",
        "nrvo-body", "nrvo-return", "record-reference-return",
    },
    "expression": EXPRESSIONS | {
        "record-reference", "destroy", "subobject-reference", "record-result",
        "record-initializer", "materialize-record", "record-argument",
        "aggregate-initialize", "trivial-copy", "record-alias-call",
    },
    "place": PLACES | {"field"},
    "handler": {"catch"},
}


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
        keys={"kind", "id", "usr", "cpp", "fields", "destructor"}
        if "borrowed_getter" in value or "borrowed_update" in value:
            if _records or value.get("destructor") is None:
                raise IRError("a projected getter cannot be a subobject or trivial record")
            keys.add("borrowed_update" if "borrowed_update" in value else "borrowed_getter")
        if value.get('destructor') is None:keys.add('trivial_destruction')
        if set(value) != keys:
            raise IRError("invalid record descriptor")
        if any(not isinstance(value[k], str) or not value[k] for k in ("id", "usr", "cpp")) or not isinstance(value["fields"], list):
            raise IRError("invalid record identity/fields")
        if value['destructor'] is None:
            fact=value['trivial_destruction']
            if (not isinstance(fact,dict) or set(fact)!={'record_id','record_usr','source','binding',
                    'aggregate','trivial_destructor','trivial_copy','trivial_move'}
                    or fact['record_id']!=value['id'] or fact['record_usr']!=value['usr']
                    or fact['trivial_destructor'] is not True
                    or any(type(fact[key])is not bool for key in ('aggregate','trivial_copy','trivial_move'))):
                raise IRError('implicit cleanup lacks exact native trivial record facts')
            _source(fact['source'])
            binding=fact['binding']
            if binding=={'kind':'primary-definition'}:pass
            elif (isinstance(binding,dict) and set(binding)=={'kind','target_id','source'}
                  and binding['kind']=='canonical-method-parent' and isinstance(binding['target_id'],str)
                  and binding['target_id'].startswith('clang:')):_source(binding['source'])
            else:raise IRError('record trait lacks its canonical native declaration binding')
        elif not isinstance(value['destructor'],str) or not value['destructor']:
            raise IRError('record destructor must be canonical or explicitly trivial')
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
            if value['destructor'] is None and field['type']['kind']=='record':
                raise IRError('implicit trivial cleanup currently requires flat fields')
            _source(field["source"])
        if "borrowed_getter" in value or "borrowed_update" in value:
            from .projected_getter import validate_record
            validate_record(value)
    else:
        scalar_type(value)


def _record_place(value):
    if value.get('op') == 'record-reference':return ('variable',value['variable'])
    if value.get('op') == 'record-result':return ('result',)
    if value.get('op') == 'materialize-record':return ('variable',value['variable']['id'])
    if value.get('op') == 'subobject-reference':return ('field',_record_place(value['receiver']),value['field_usr'])
    raise IRError('record initialization/cleanup needs an exact destination place')


@dataclass(frozen=True)
class NodeRule:
    """Installed additive dialect rule; common lifetime rules cannot be replaced.

    The owning extraction extension must bind this configuration and every
    validator's defining source in its implementation identity.
    """
    operation: str
    fields: frozenset
    children: dict
    roles: frozenset
    validate: object


def _node_rules(rules):
    if type(rules) is not tuple:
        raise IRError('lifetime node rules must be an installed tuple')
    result = {}
    child_roles = {'statement', 'statement?', 'statements', 'expression', 'expression?',
                   'expressions', 'place', 'place?', 'handler', 'handlers'}
    for rule in rules:
        if (type(rule) is not NodeRule or not isinstance(rule.operation,str) or not rule.operation
                or rule.operation in FIELDS or rule.operation in result
                or type(rule.fields) is not frozenset or type(rule.children) is not dict
                or type(rule.roles) is not frozenset or not rule.roles
                or not rule.roles <= {'statement','expression','place','handler'}
                or any(not isinstance(name,str) or not name or name in {'id','op','source','type'} for name in rule.fields)
                or not set(rule.children) <= rule.fields
                or any(role not in child_roles for role in rule.children.values())
                or not callable(rule.validate)):
            raise IRError('invalid or overriding lifetime extension node rule')
        result[rule.operation] = rule
    return result


def _roles(value, seen, role="statement", function=None, full_expression=False, parameter_initializer=False,
           node_rules=None):
    node_rules = node_rules or {}
    if role.endswith("?"):
        if value is None:
            return
        role = role[:-1]
    if role in {"statements", "expressions", "handlers"}:
        if not isinstance(value, list):
            raise IRError("expected lifetime child list")
        role = {"statements": "statement", "expressions": "expression", "handlers": "handler"}[role]
        for child in value:
            _roles(child, seen, role, function, full_expression, node_rules=node_rules)
        return
    if role == "statement" and isinstance(value, list):
        for child in value:
            _roles(child, seen, role, function, full_expression, node_rules=node_rules)
        return
    if not isinstance(value, dict) or not isinstance(value.get("op"), str):
        raise IRError("lifetime child missing node discriminator")
    op = value["op"]
    rule = node_rules.get(op)
    if op not in _BUILTIN_OPERATIONS_BY_ROLE.get(role, ()) and not (rule and role in rule.roles):
        raise IRError("invalid operation for lifetime " + role)
    if value["id"] in seen:
        raise IRError("duplicate lifetime node identity")
    seen.add(value["id"])
    children = rule.children if rule else CHILDREN.get(op, {})
    for field, child_role in children.items():
        _roles(value[field], seen, child_role, function, full_expression or op == 'full-expression',
               op == 'record-argument' and field == 'initializer', node_rules=node_rules)
    if rule:
        rule.validate(value, function=function, role=role)
        return
    if op == "construct":
        _variable(value["variable"], validate_type)
        if (value["variable"]["type"]["kind"] != "record" or value["invocation"].get("op") not in {"call", "record-initializer"}
                or value["cleanup"].get("op") != "destroy" or value["partial_construction"] != "recursive-completed-subobjects"):
            raise IRError("invalid record construction rule")
        if value['invocation']['op']=='record-initializer' and _record_place(value['invocation']['receiver']) != ('variable',value['variable']['id']):
            raise IRError('record declaration initializer targets different storage')
        if _record_place(value['cleanup']['receiver']) != ('variable',value['variable']['id']):
            raise IRError('record declaration cleanup targets different storage')
    if op == 'record-result' and (function is None or function['result_type'] != value['type']
                                  or value['type']['kind'] != 'record'):
        raise IRError('record destination must be the owning function result type')
    if op=='record-reference-return':
        parameters=function['parameters']if function else []
        if (function is None or function['result_type']['kind']!='reference' or len(parameters)!=1
                or parameters[0]['type']['kind']!='reference'
                or parameters[0]['type']['referent']!=function['result_type']['referent']
                or value['receiver'].get('op')!='record-reference'
                or value['receiver'].get('variable')!=parameters[0]['id']
                or value['receiver']['type']!=function['result_type']['referent']):
            raise IRError('record reference return must retain its exact sole parameter alias')
    if op=='return' and function and function['result_type']['kind']=='reference':
        raise IRError('reference helper requires an explicit record alias return')
    if op=='record-alias-call':
        invocation=value['invocation']
        if (invocation.get('op')!='call' or invocation['type']['kind']!='reference'
                or invocation['type']['referent']!=value['type'] or len(invocation['arguments'])!=1
                or invocation['arguments'][0]['type']!=value['type']):
            raise IRError('record alias call must retain its actual reference invocation/argument')
    if op == 'record-initializer':
        fact = value['prvalue']
        if (value['receiver']['op'] not in {'record-reference','record-result','subobject-reference'}
                or value['receiver']['type']['kind'] != 'record' or value['invocation']['op'] not in {'call','aggregate-initialize','trivial-copy'}
                or value['mode'] not in {'constructor', 'prvalue-call','aggregate','trivial-copy'}
                or not isinstance(fact, dict) or set(fact) != {'native_kind','value_category','elision','source'}
                or fact['native_kind'] not in ({'InitListExpr'} if value['mode']=='aggregate' else
                    {'CXXTemporaryObjectExpr','CallExpr','CXXMemberCallExpr','CXXConstructExpr','CXXFunctionalCastExpr'}
                    if parameter_initializer or value['mode']=='trivial-copy' else {'CXXTemporaryObjectExpr','CallExpr','CXXMemberCallExpr','CXXFunctionalCastExpr'})
                or fact['value_category'] != 'prvalue'
                or fact['elision'] != ('parameter-object' if parameter_initializer else
                    'memberwise-copy' if value['mode']=='trivial-copy' else 'mandatory-same-record-prvalue')
                or fact['source'] != value['source']):
            raise IRError('record initializer lacks its actual same-record prvalue occurrence')
        _source(fact['source'])
        if (value['mode']=='aggregate') != (value['invocation']['op']=='aggregate-initialize'):
            raise IRError('aggregate initialization must retain its language operation')
        if (value['mode']=='trivial-copy') != (value['invocation']['op']=='trivial-copy'):
            raise IRError('trivial copy must retain its actual language operation')
        if value['mode']in{'aggregate','trivial-copy'} and _record_place(value['receiver'])!=_record_place(value['invocation']['receiver']):
            raise IRError('aggregate initialization targets a different result object')
        if value['mode'] == 'prvalue-call' and value['invocation']['type'] != value['receiver']['type']:
            raise IRError('prvalue call result differs from caller-owned destination')
        if value['mode'] == 'constructor' and (not value['invocation']['arguments'] or
                value['invocation']['arguments'][0]['type'] != value['receiver']['type'] or
                _record_place(value['invocation']['arguments'][0]) != _record_place(value['receiver'])):
            raise IRError('constructor does not receive its record destination')
    if op=='aggregate-initialize':
        record=value['receiver']['type']
        if record.get('kind')!='record' or record['fields'] or not record.get('trivial_destruction',{}).get('aggregate'):
            raise IRError('empty aggregate rule needs its actual native aggregate declaration')
    if op=='trivial-copy':
        record=value['receiver']['type'];declaration=value['declaration']
        if (record.get('kind')!='record' or record!=value['value']['type'] or not record.get('trivial_destruction')
                or not isinstance(declaration,dict) or set(declaration)!={'target_id','usr','owner_id','source','kind','defaulted','deleted'}
                or declaration['owner_id']!=record['id'] or declaration['kind']not in{'copy','move'}
                or not record['trivial_destruction']['trivial_'+declaration['kind']]
                or declaration['defaulted']is not True or declaration['deleted']is not False
                or not isinstance(declaration['target_id'],str) or not declaration['target_id'].startswith('clang:')
                or not isinstance(declaration['usr'],str) or not declaration['usr']):
            raise IRError('memberwise copy requires the actual defaulted trivial selected constructor')
        _source(declaration['source'])
    if op=='nrvo-body':
        from cpp_contracts.ir.schema import walk_nodes
        variable=value['candidate'];_variable(variable,validate_type)
        returns=[node for node in walk_nodes(value['body'])if node['op']in{'nrvo-return','record-return'}]
        constructs=[node for node in walk_nodes(value['body'])if node['op']=='construct'and node['variable']['id']==variable['id']]
        if (function is None or value is not function['body'] or variable['type']!=function['result_type']
                or not variable['type'].get('trivial_destruction') or len(constructs)!=1
                or constructs[0]['variable']!=variable or len(returns)!=1 or returns[0]['op']!='nrvo-return'
                or returns[0]['id']!=value['return_node_id'] or returns[0]['candidate']!=variable['id']):
            raise IRError('NRVO alternatives must bind one actual same-record automatic local and return')
    if op=='nrvo-return':
        if (function is None or function['body']['op']!='nrvo-body'
                or value['candidate']!=function['body']['candidate']['id']
                or value['copy']['op']!='trivial-copy' or value['copy']['receiver']['op']!='record-result'
                or value['copy']['value'].get('variable')!=value['candidate']
                or value['cleanup']['op']!='destroy' or value['cleanup']['receiver']['op']!='record-result'):
            raise IRError('NRVO return must copy or elide its exact named candidate')
    if op == 'record-return' and (function is None or function['result_type']['kind'] != 'record'
            or value['initializer']['op'] != 'record-initializer'
            or value['initializer']['receiver']['op'] != 'record-result'
            or value['cleanup']['op'] != 'destroy' or value['cleanup']['receiver']['op'] != 'record-result'):
        raise IRError('record return must initialize the caller-owned result')
    if op in {'materialize-record','record-argument'}:
        _variable(value['variable'], validate_type)
        if (not full_expression or value['type'] != value['variable']['type'] or value['type']['kind'] != 'record'
                or value['initializer']['op'] != 'record-initializer'
                or value['initializer']['receiver'].get('variable') != value['variable']['id']
                or value['cleanup']['op'] != 'destroy'):
            raise IRError('materialized temporary lacks its exact initialization and cleanup')
        if op=='record-argument':
            parameter=value['parameter']
            if (not isinstance(parameter,dict) or set(parameter)!={'function_id','index','source'}
                    or not isinstance(parameter['function_id'],str) or type(parameter['index']) is not int
                    or parameter['index']<0):raise IRError('record argument lacks its actual callee parameter')
            _source(parameter['source'])
    if op in {'defaulted-body','native-lifecycle-body'}:
        declaration=value['declaration']
        rules={'defaulted-member-destructor','defaulted-scalar-copy','defaulted-scalar-move','defaulted-default-constructor'}
        if (function is None or value is not function['body'] or not isinstance(declaration,dict)
                or set(declaration)!={'id','usr','kind','source','defaulted','deleted','rule'}
                or declaration['id']!=function['id'] or declaration['usr']!=function.get('selected_definition',{}).get('selected_usr',function['usr'])
                or declaration['kind'] not in {'CXXConstructor','CXXDestructor'}
                or declaration['source']!=value['source'] or declaration['defaulted'] is not True
                or declaration['deleted'] is not False or declaration['rule'] not in rules):
            raise IRError('defaulted rule must bind the actual owning special-member declaration')
        if (declaration['kind']=='CXXDestructor') != (declaration['rule']=='defaulted-member-destructor'):
            raise IRError('defaulted language rule differs from its special-member kind')
        body=value['body']['body'] if value['body']['op'] in {'constructor-body','destructor-body'} else value['body']
        if body['op']!='scope':raise IRError('defaulted member rule needs its derived scope')
        if declaration['rule']=='defaulted-member-destructor' and body['statements']:
            raise IRError('defaulted destructor cannot invent a user-written body')
        if declaration['rule'] in {'defaulted-scalar-copy','defaulted-scalar-move'}:
            parameters=function['parameters']
            if len(parameters)!=2 or any(parameter['type']['kind']!='reference' for parameter in parameters):
                raise IRError('defaulted copy/move requires its actual self and source references')
            fields=parameters[0]['type']['referent']['fields']
            if parameters[0]['type']['referent']!=parameters[1]['type']['referent'] or len(body['statements'])!=len(fields):
                raise IRError('defaulted copy/move must initialize every scalar field once')
            for initialization,field in zip(body['statements'],fields):
                source=initialization.get('value',{}).get('place',{})
                destination=initialization.get('field',{})
                if (field['type']['kind']=='record' or initialization.get('op')!='initialize-field'
                        or destination.get('name')!=field['name']
                        or destination.get('receiver',{}).get('variable')!=parameters[0]['id']
                        or initialization.get('value',{}).get('op')!='load' or source.get('op')!='field'
                        or source.get('name')!=field['name']
                        or source.get('receiver',{}).get('variable')!=parameters[1]['id']):
                    raise IRError('defaulted copy/move differs from declaration-order memberwise initialization')
    if op == 'destroy' and value['invocation'] is None:
        if value['receiver'].get('type',{}).get('kind')!='record' or value['receiver']['type']['destructor'] is not None:
            raise IRError('only an authoritative trivial destructor can omit invocation')
    elif op == "destroy" and (value["receiver"].get("type", {}).get("kind") != "record" or value["invocation"].get("op") != "call"):
        raise IRError("invalid record destruction rule")
    if op == 'destroy' and value['invocation'] is not None and (value['invocation']['target'] != value['receiver']['type']['destructor']
            or len(value['invocation']['arguments']) != 1
            or _record_place(value['invocation']['arguments'][0]) != _record_place(value['receiver'])):
        raise IRError('destructor call differs from its exact record cleanup destination')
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
    if op == 'construct-subobject':
        invocation=value['invocation']
        if value['receiver']['op']!='subobject-reference' or invocation['op']not in{'call','trivial-copy'}:
            raise IRError('subobject construction requires its actual selected constructor rule')
        destination=invocation['receiver']if invocation['op']=='trivial-copy'else next(iter(invocation['arguments']),None)
        if destination is None or _record_place(value['receiver'])!=_record_place(destination):
            raise IRError('subobject constructor must target its exact canonical destination')
    if op in {'constructor-body', 'destructor-body'}:
        origins = value['cleanup_origins']
        owner_body=function['body'] if function else None
        if owner_body and owner_body['op']=='defaulted-body':owner_body=owner_body['body']
        if function is None or value is not owner_body or not isinstance(origins,list) or len(origins) != len(value['cleanups']):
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
                    or origin != {'cleanup_node_id':cleanup['id'], 'invocation_node_id':cleanup['invocation']['id'] if cleanup['invocation'] else None,
                        'parent_function_id':function['id'], 'field_usr':field['usr'], 'field_source':field['source']}
                    or (cleanup['invocation'] is not None and cleanup['invocation']['target'] != field['type']['destructor'])
                    or receiver['receiver'].get('variable') != parameters[0]['id']
                    or receiver['receiver']['type'] != owner
                    or (cleanup['invocation'] is not None and cleanup['invocation']['arguments'][0].get('field_usr') != field['usr'])):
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


def validate(report, *, semantics=SEMANTICS, schema_version=SCHEMA_VERSION, node_rules=()):
    from cpp_contracts.ir.schema import validate as core_validate
    rules = _node_rules(node_rules)
    if rules and semantics == SEMANTICS:
        raise IRError('additional lifetime operations require a distinct dialect identity')
    from .boundary import OPERATION as ENTRY_BOUNDARY, validate_node as validate_entry
    entry_rule=NodeRule(ENTRY_BOUNDARY,frozenset({'body','descriptor'}),{'body':'statement'},frozenset({'statement'}),validate_entry)
    if entry_rule.operation in rules:raise IRError('source entry boundary rule cannot be overridden')
    # Archived v4 and v5 reports predate source-bound entry descriptors.
    if schema_version not in {4, 5}:
        rules[entry_rule.operation] = entry_rule
    from .conversion_path import OPERATION as CONVERSION, validate_node as validate_conversion
    if CONVERSION in rules:
        raise IRError("borrowed conversion rule cannot be overridden")
    if schema_version == SCHEMA_VERSION:
        rules[CONVERSION] = NodeRule(CONVERSION, frozenset({"variable", "projection"}), {},
                                     frozenset({"expression"}), validate_conversion)
        from .templates import OPERATION as TEMPLATE_SPEC, validate_node as validate_template_spec
        from .subobjects import SUBOBJECT_NODE_RULES
        from .intrusive import INTRUSIVE_NODE_RULES
        from .dispatch import DISPATCH_NODE_RULES
        from .unwinding import UNWINDING_NODE_RULE
        extended = (
            NodeRule(TEMPLATE_SPEC, frozenset({"body", "receipt"}), {"body": "statement"},
                     frozenset({"statement"}), validate_template_spec),
            *SUBOBJECT_NODE_RULES,
            *INTRUSIVE_NODE_RULES,
            *DISPATCH_NODE_RULES,
            UNWINDING_NODE_RULE,
        )
        for ext_rule in extended:
            if ext_rule.operation in rules:
                raise IRError("extended lifetime rule cannot be overridden: " + ext_rule.operation)
            rules[ext_rule.operation] = ext_rule
    from .native import validate_native_body
    native_rule=NodeRule('native-lifecycle-body',frozenset({'body','definition_id','definition_fingerprint'}),
        {'body':'statement'},frozenset({'statement'}),validate_native_body)
    if native_rule.operation in rules:raise IRError('native lifecycle rule cannot be overridden')
    rules={**rules,native_rule.operation:native_rule}
    from .builtin import report_targets, validate_alias, OPERATION
    builtin_targets=report_targets(report)
    if OPERATION in rules:raise IRError('builtin alias rule cannot be overridden')
    if builtin_targets:
        def check_alias(value, **options):
            _source(value['argument_source'])
            validate_alias(value,selected_targets=builtin_targets,**options)
        rules[OPERATION]=NodeRule(OPERATION,frozenset({'argument','argument_source','descriptor'}),
            {'argument':'expression'},frozenset({'expression'}),check_alias)
    fields = {**FIELDS, **{op:set(rule.fields) for op,rule in rules.items()}}
    core_validate(report, semantics=semantics, schema_version=schema_version, node_fields=fields, type_validator=validate_type, node_descriptor_validator=validate_node_descriptors)
    for profile in report["profiles"]:
        functions={function['id']:function for function in [*profile['functions'],*profile.get('supporting_definitions',[]),*profile.get('native_supporting_definitions',[])]}
        def native_records(value):
            if isinstance(value,dict):
                if value.get("kind") == "record" and ("borrowed_getter" in value or "borrowed_update" in value):
                    from .projected_getter import validate_use
                    validate_use(function, value)
                if value.get('kind')=='record' and str(value.get('destructor')).startswith('native-lifecycle:'):
                    endpoint=functions.get(value['destructor'])
                    descriptor=endpoint.get('native_lifecycle_definition') if endpoint else None
                    if (not descriptor or value['id']!=descriptor['owner']['id'] or value['usr']!=descriptor['owner']['usr']
                            or [(f['usr'],f['name'],f['source'])for f in value['fields']] !=
                               [(f['usr'],f['name'],f['source'])for f in descriptor['fields']]):
                        raise IRError('record destructor lacks its exact installed native lifecycle owner/fields')
                    if endpoint['extraction_status']=='extracted':
                        parameters=endpoint['parameters']
                        if (len(parameters)!=1 or parameters[0]['type'].get('kind')!='reference'
                                or value!=parameters[0]['type']['referent']):
                            raise IRError('record differs from the exact native destructor receiver')
                for child in value.values():native_records(child)
            elif isinstance(value,list):
                for child in value:native_records(child)
        for function in functions.values():
            for key in ('parameters','result_type','body'):native_records(function[key])
            if function["extraction_status"] == "extracted":
                _roles(function["body"], set(), function=function, node_rules=rules)
                if schema_version == SCHEMA_VERSION:
                    from .subobjects import validate_function_subobjects
                    validate_function_subobjects(function["body"])
                from cpp_contracts.ir.schema import walk_nodes
                for node in walk_nodes(function['body']):
                    if node['op']==ENTRY_BOUNDARY:
                        context=node['descriptor']['source_context']
                        if (context.get('profile_id')!=profile['id']
                                or context.get('profile_input_fingerprint')!=profile['input_fingerprint']
                                or context.get('source_revision')!=report['source_revision']
                                or context.get('source_dirty')!=report['source_dirty']
                                or context.get('toolchain')!=report['toolchain']
                                or context.get('context') not in function['observing_contexts']):
                            raise IRError('entry descriptor differs from actual source/profile context')
                    if node['op']==OPERATION:
                        context=node['descriptor']['source_context']
                        if (context['profile_id']!=profile['id']
                                or context['profile_input_fingerprint']!=profile['input_fingerprint']
                                or context['source_revision']!=report['source_revision']
                                or context['source_dirty']!=report['source_dirty']
                                or tuple(context.get('selected_definitions',[]))!=tuple(report.get('selected_definitions',[]))
                                or tuple(context.get('native_lifecycle_owners',[]))!=tuple(report.get('native_lifecycle_owners',[]))):
                            raise IRError('builtin observation differs from the exact source/profile/selection inputs')
                    if node['op']=='record-alias-call':
                        invocation=node['invocation'];callee=functions.get(invocation['target'])
                        if callee and callee['extraction_status']=='extracted':
                            if (callee['result_type']!=invocation['type'] or len(callee['parameters'])!=1
                                    or callee['parameters'][0]['type']['kind']!='reference'
                                    or callee['parameters'][0]['type']['referent']!=node['type']):
                                raise IRError('record alias call differs from its exact canonical callee')
                    if node['op']!='call':continue
                    if 'native_lifecycle_definition' in function:
                        callee=functions.get(node['target'])
                        if callee and callee['extraction_status']=='extracted':
                            if (callee['result_type']!=node['type'] or len(callee['parameters'])!=len(node['arguments'])
                                    or any(p['type'].get('referent',p['type'])!=a['type']
                                           for p,a in zip(callee['parameters'],node['arguments']))):
                                raise IRError('native body call differs from canonical callee signature/receiver')
                    for index,argument in enumerate(node['arguments']):
                        if argument['op']!='record-argument':continue
                        parameter=argument['parameter'];callee=functions.get(node['target'])
                        if parameter['function_id']!=node['target'] or parameter['index']!=index:
                            raise IRError('record argument is not its actual call parameter occurrence')
                        if callee and callee['extraction_status']=='extracted':
                            if (index>=len(callee['parameters']) or callee['parameters'][index]['source']!=parameter['source']
                                    or callee['parameters'][index]['type']!=argument['type']):
                                raise IRError('record argument differs from the actual canonical callee parameter')
    return report
