"""Explicit pinned-Clang reference semantics, separate from callable definitions."""
import copy
import re

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import (IRError, capture_builtin_calls, builtin_producer_identity,
                              validate_builtin_call_descriptor, validate_builtin_capture_receipt)

ASSUMPTION = 'clang-ca7933-builtin-move-998-v1'
OPERATION = 'builtin-record-alias'


def targets(value):
    if (type(value)is not tuple or len(value)>128
            or any(not isinstance(item,str)or not re.fullmatch(r'clang:[0-9a-f]{64}',item)for item in value)
            or len(set(value))!=len(value)):
        raise IRError('builtin targets require distinct canonical function IDs')
    return value


def report_targets(report):
    if not isinstance(report,dict) or not isinstance(report.get('implementation'),dict):
        raise IRError('lifetime source report needs its implementation identity')
    extension=report['implementation'].get('extension')
    if not isinstance(extension,dict):raise IRError('lifetime source report needs its extension identity')
    configuration=extension.get('native_builtins')
    if configuration is None:return ()
    if (not isinstance(configuration,dict)or set(configuration)!={'targets','producer','assumption'}
            or configuration['assumption']!=ASSUMPTION or configuration['producer']!=builtin_producer_identity()
            or not isinstance(configuration['targets'],list)):
        raise IRError('invalid lifetime builtin implementation configuration')
    return targets(tuple(configuration['targets']))


def extent_span(source):
    return {edge:{mode:{key:source[edge][key]for key in ('file','offset')}
                       for mode in ('spelling','expansion')}for edge in ('begin','end')}


def validate_alias(value, *, function, role, selected_targets):
    descriptor=value['descriptor'];validate_builtin_call_descriptor(descriptor)
    argument=value['argument'];record=value['type'];owner=descriptor['owner']
    selected=function.get('selected_definition')if function else None
    owner_usr=selected['selected_usr']if selected else function['usr']if function else None
    if (role!='expression' or not function or descriptor['callee']['source_id']not in selected_targets
            or record.get('kind')!='record' or argument['type']!=record
            or descriptor['builtin']!={'id':998,'symbol':'BImove'}
            or descriptor['body_claim']!='none' or descriptor['native_call']['value_category']!='xvalue'
            or descriptor['native_call']['argument_value_category']not in{'lvalue','xvalue'}
            or descriptor['result']['pointee']['kind']!=105
            or descriptor['result']['pointee']['declaration_usr']!=record['usr']
            or descriptor['result']['pointee']['cpp']!=record['cpp']
            or descriptor['result']['pointee']['const']or descriptor['result']['pointee']['volatile']
            or descriptor['source']!=extent_span(value['source'])
            or descriptor['arguments'][0]['source']!=extent_span(value['argument_source'])
            or owner['source_id']!=function['id']or owner['source_usr']!=function['usr']
            or owner['selected_usr']!=owner_usr
            or descriptor['source_context']['context']not in function['observing_contexts']):
        raise IRError('builtin alias differs from exact record/call/argument/owner/context binding')
    inner=argument['source'];outer=value['argument_source']
    if (any(inner[edge]['file']!=outer[edge]['file']for edge in ('begin','end'))
            or not outer['begin']['offset']<=inner['begin']['offset']<=inner['end']['offset']<=outer['end']['offset']):
        raise IRError('builtin evaluated argument is outside its exact original occurrence')


def configure_extension(base, selected_targets, receipts=None, *, evidence=None):
    """Compose an installed language extension, never source-selected Python code.

    Receipt contents are outside semantic identity. Distinct original/final
    observations append to the same explicit sink; identity has no side effects.
    """
    selected_targets=targets(selected_targets)
    if not selected_targets:return base
    if receipts is not None and (type(receipts)is not list or receipts):
        raise IRError('builtin receipts require an initially empty plain list')
    observed_tus={}

    class BuiltinLowerer(base.Lowerer):
        def record_value(self,cursor):
            c=self.clang;target=c.getCursorReferenced(cursor)
            if (c.kind(cursor)=='CallExpr'and c.kind(target)=='FunctionDecl'):
                from cpp_contracts.inventory import canonical_identity
                identity=canonical_identity(c,target,self.source)[0]
                if identity in selected_targets:
                    if receipts is None and evidence is None:raise IRError('builtin extraction requires explicit full receipt sink')
                    observations=capture_builtin_calls(c,self.tu,self.source,self.source_context,
                        selected_targets=selected_targets)
                    source=self.source.extent(c,cursor);owner_usr=c.string(c.getCursorUSR(target))
                    matches=[item for item in observations if item.descriptor['source']==extent_span(source)
                        and item.descriptor['owner']['source_id']==self.entry['id']
                        and item.descriptor['callee']['selected_usr']==owner_usr]
                    if len(matches)!=1:self.fail(cursor,'builtin call lacks its unique original owner/callee observation')
                    observation=matches[0];descriptor=observation.descriptor
                    validate_builtin_capture_receipt(observation.capture_receipt,descriptor=descriptor)
                    # Deduplicate nodes within an observation, never distinct
                    # initial/final TUs even if their raw bytes happen to match.
                    observed=observed_tus.setdefault(self.tu,set())
                    if observation.capture_receipt['fingerprint']not in observed:
                        if receipts is not None:
                            receipts.append(copy.deepcopy(observation.capture_receipt))
                        if evidence is not None:
                            evidence.observe_builtin(observation.capture_receipt,descriptor=descriptor)
                        observed.add(observation.capture_receipt['fingerprint'])
                    operand=c.Cursor_getArgument(cursor,0)
                    argument=self.record_value(operand)
                    return self.node(cursor,OPERATION,type_=argument['type'],argument=argument,
                        argument_source=self.source.extent(c,operand),descriptor=copy.deepcopy(descriptor))
            return super().record_value(cursor)

    def identity():
        configuration={'targets':list(selected_targets),'producer':builtin_producer_identity(),'assumption':ASSUMPTION}
        value={'base':base.implementation_identity(),'native_builtins':configuration}
        return {**value,'fingerprint':digest(value)}

    class Extension:
        Lowerer=BuiltinLowerer
        semantics=base.semantics
        schema_version=base.schema_version
        implementation_identity=staticmethod(identity)
        validate=staticmethod(base.validate)
    if getattr(base,'evidence',None) is not None:
        Extension.evidence = base.evidence
    return Extension
