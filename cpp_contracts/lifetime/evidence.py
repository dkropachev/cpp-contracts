"""Installed validation of genuine lifecycle and builtin producer observations.

Output seals detect corruption, not authenticity. Only the actual guarded
original-TU producers supply packets; strict fresh semantic IR equality remains
the verifier's responsibility. No observation grants a proof verdict.
"""
import copy
import hashlib
import inspect
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import (IRError, validate_lifecycle_capture_receipt,
    validate_builtin_capture_receipt, builtin_producer_identity)
from cpp_contracts.ir.native_lifecycle import lifecycle_selection, lifecycle_producer_identity
from .builtin import targets, OPERATION


def _sealed(value):
    return isinstance(value, dict) and value.get('fingerprint') == digest(
        {key:item for key,item in value.items() if key != 'fingerprint'})


class LifetimeEvidence:
    protocol_version = 1

    def __init__(self, *, native_lifecycle_owners=(), builtin_targets=(), delegate=None):
        lifecycle_selection(native_lifecycle_owners)
        self.native_lifecycle_owners = tuple(native_lifecycle_owners)
        self.builtin_targets = targets(builtin_targets)
        self.delegate = delegate
        self._stages = {}
        self._stage = None

    def identity(self):
        delegate = None
        if self.delegate is not None:
            if type(getattr(self.delegate,'protocol_version',None)) is not int or self.delegate.protocol_version != 1:
                raise IRError('delegated evidence requires protocol version one')
            sources = {}
            for name in ('identity','begin_stage','snapshot','validate'):
                callback = getattr(self.delegate,name,None)
                path = inspect.getsourcefile(callback) if callable(callback) else None
                if path is None or not Path(path).is_file():
                    raise IRError('delegated evidence requires an installed inspectable implementation')
                sources[name] = {'name':callback.__qualname__,
                                 'sha256':hashlib.sha256(Path(path).read_bytes()).hexdigest()}
            delegate = {'identity':self.delegate.identity(),'sources':sources}
        value = {'module':__name__,'protocol_version':1,
            'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'native_lifecycle_owners':list(self.native_lifecycle_owners),
            'builtin_targets':list(self.builtin_targets),
            'lifecycle_producer':lifecycle_producer_identity(),
            'builtin_producer':builtin_producer_identity(),'delegate':delegate}
        return {**value,'fingerprint':digest(value)}

    def begin_stage(self, name):
        if not isinstance(name,str) or not name or name in self._stages:
            raise IRError('lifetime evidence requires a fresh explicit stage')
        if self.delegate is not None:
            self.delegate.begin_stage(name)
        self._stage = name
        self._stages[name] = {'name':name,'native_lifecycle':[], 'builtins':[], 'delegate':None}

    def ingest_extractor_evidence(self, kind, observations):
        if kind != 'native-lifecycle' or self._stage is None or type(observations) is not list:
            raise IRError('unknown or unstaged lifetime extractor evidence')
        row = self._stages[self._stage]
        if row['native_lifecycle']:
            raise IRError('lifecycle producer observations were already ingested')
        row['native_lifecycle'] = copy.deepcopy(observations)

    def observe_builtin(self, packet, *, descriptor):
        if self._stage is None:
            raise IRError('builtin producer evidence requires an explicit extraction stage')
        validate_builtin_capture_receipt(packet,descriptor=descriptor)
        rows = self._stages[self._stage]['builtins']
        if not any(row['fingerprint'] == packet['fingerprint'] for row in rows):
            rows.append(copy.deepcopy(packet))

    def snapshot(self):
        if self._stage is not None and self.delegate is not None:
            self._stages[self._stage]['delegate'] = copy.deepcopy(self.delegate.snapshot())
        value = {'kind':'lifetime-source-evidence','schema_version':1,'identity':self.identity(),
                 'stages':copy.deepcopy(list(self._stages.values())), 'proof_status':'unproved'}
        return {**value,'fingerprint':digest(value)}

    def validate(self, value, report, *, stage):
        if (not _sealed(value) or set(value) != {'kind','schema_version','identity','stages','proof_status','fingerprint'}
                or value['kind'] != 'lifetime-source-evidence' or type(value['schema_version']) is not int
                or value['schema_version'] != 1 or value['identity'] != self.identity()
                or value['proof_status'] != 'unproved' or not isinstance(value['stages'],list)):
            raise IRError('lifetime evidence identity or snapshot is invalid')
        if tuple(report.get('native_lifecycle_owners',())) != self.native_lifecycle_owners:
            raise IRError('lifetime evidence owner configuration differs from actual extraction')
        from .builtin import report_targets
        if report_targets(report) != self.builtin_targets:
            raise IRError('lifetime evidence builtin configuration differs from actual extraction')
        descriptors = {'native_lifecycle':{},'builtins':{}}
        for profile in report['profiles']:
            for function in [*profile['functions'],*profile.get('supporting_definitions',[]),
                             *profile.get('native_supporting_definitions',[])]:
                definition = function.get('native_lifecycle_definition')
                candidates = [('native_lifecycle',definition)] if definition else []
                from cpp_contracts.ir.schema import walk_nodes
                candidates += [('builtins',node['descriptor']) for node in walk_nodes(function['body'])
                               if node['op'] == OPERATION]
                for kind, descriptor in candidates:
                    context = descriptor['source_context']
                    if (context['profile_id'] != profile['id']
                            or context['profile_input_fingerprint'] != profile['input_fingerprint']
                            or context['source_revision'] != report['source_revision']
                            or context['source_dirty'] != report['source_dirty']
                            or context.get('selected_definitions',[]) != report.get('selected_definitions',[])
                            or context.get('native_lifecycle_owners',[]) != report.get('native_lifecycle_owners',[])
                            or context['context'] not in function['observing_contexts']):
                        raise IRError('lifetime packet observing context differs from actual source IR')
                    if kind == 'native_lifecycle':
                        if (descriptor['owner']['selected_method_id'] not in self.native_lifecycle_owners
                                or descriptor['producer'] != lifecycle_producer_identity()):
                            raise IRError('lifecycle descriptor lacks its configured actual owner/producer')
                    elif descriptor['callee']['source_id'] not in self.builtin_targets:
                        raise IRError('builtin descriptor lacks its configured actual selected target')
                    descriptors[kind][descriptor['fingerprint']] = descriptor
        names = set()
        for row in value['stages']:
            if (not isinstance(row,dict) or set(row) != {'name','native_lifecycle','builtins','delegate'}
                    or not isinstance(row['name'],str) or not row['name'] or row['name'] in names):
                raise IRError('lifetime evidence has invalid or duplicate extraction stages')
            names.add(row['name'])
            for kind, validator in [('native_lifecycle',validate_lifecycle_capture_receipt),
                                    ('builtins',validate_builtin_capture_receipt)]:
                packets = row[kind]
                if not isinstance(packets,list) or any(not _sealed(packet) for packet in packets):
                    raise IRError('lifetime evidence lost a complete producer packet')
                if len({packet['fingerprint'] for packet in packets}) != len(packets):
                    raise IRError('lifetime evidence duplicates a producer observation')
                covered = set()
                binding_key = 'definitions' if kind == 'native_lifecycle' else 'calls'
                for packet in packets:
                    matches = [descriptor for fingerprint,descriptor in descriptors[kind].items()
                               if {'id':descriptor['id'],'fingerprint':fingerprint} in packet.get(binding_key,[])]
                    if not matches:
                        raise IRError('producer packet has no actual IR descriptor binding')
                    for descriptor in matches:
                        validator(packet,descriptor=descriptor)
                        covered.add(descriptor['fingerprint'])
                if covered != set(descriptors[kind]):
                    raise IRError('lifetime IR descriptor lacks its full producer packet in this stage')
            if self.delegate is None:
                if row['delegate'] is not None:
                    raise IRError('unexpected delegated lifetime evidence')
            else:
                if self.delegate.validate(row['delegate'],report,stage=row['name']) is not None:
                    raise IRError('delegated evidence validator cannot grant a verdict')
        if stage not in names:
            raise IRError('lifetime evidence omitted the requested extraction stage')


def configure_evidence(base, evidence):
    if type(evidence) is not LifetimeEvidence:
        raise IRError('lifetime extraction needs the installed LifetimeEvidence collector')
    if getattr(base,'evidence',None) is not evidence.delegate:
        raise IRError('lifetime evidence must retain the exact delegated extension collector')

    def identity():
        value = {key:item for key,item in base.implementation_identity().items() if key != 'fingerprint'}
        if 'evidence' in value:
            value['delegated_evidence'] = value['evidence']
        value['evidence'] = evidence.identity()
        return {**value,'fingerprint':digest(value)}

    class Extension:
        Lowerer = base.Lowerer
        semantics = base.semantics
        schema_version = base.schema_version
        implementation_identity = staticmethod(identity)
        validate = staticmethod(base.validate)
    Extension.evidence = evidence
    return Extension
