"""Stable semantic bindings and separately retained complete native observations.

Seals detect accidental changes; they do not authenticate compiler output. The
producer is the installed, live original-TU capture pipeline. Fresh extraction
and the shared complete-IR equality check remain mandatory.
"""
import copy
import hashlib
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError
from cpp_contracts.ir.identity import implementation_identity as core_identity

PROTOCOL_VERSION = 1


def implementation_identity():
    value = {'module': __name__, 'protocol_version': PROTOCOL_VERSION,
             'sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'validators': {name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                            for name in ('frame_nodes.py','native_endpoints.py','intrinsics.py')},
             'capture':core_identity()}
    return {**value, 'fingerprint': digest(value)}


def sealed(value):
    return isinstance(value, dict) and value.get('fingerprint') == digest(
        {key: item for key, item in value.items() if key != 'fingerprint'})


def validate_native(native):
    """Check the complete retained packet and its public deterministic binding."""
    if (not sealed(native) or native.get('kind') != 'native-ast-capture'
            or type(native.get('schema_version'))is not int or native['schema_version'] != 1 or native.get('implementation') != core_identity()
            or native.get('ast', {}).get('kind') != 'TranslationUnitDecl'
            or native.get('vfs', {}).get('fallthrough') is not False):
        raise IRError('frame evidence requires a complete current native capture')
    expected = digest({'context': native['source_context'],
                       'implementation': native['implementation']['fingerprint'],
                       'selected_definitions': native['supporting_definitions']})
    if native.get('input_fingerprint') != expected:
        raise IRError('frame evidence native input binding differs')
    toolchain = native['source_context'].get('toolchain', {})
    if any(not isinstance(toolchain.get(key), dict) or set(toolchain[key]) != {'path', 'sha256'}
           for key in ('driver_executable', 'libclang_library')):
        raise IRError('frame evidence requires exact driver and libclang byte identities')
    if any(not isinstance(native.get(key), list) for key in
           ('source_locations', 'declaration_joins', 'declarations', 'capture_flags')):
        raise IRError('frame evidence native observation is incomplete')
    return native


def native_binding(native):
    """No process-local pointers, temporary output paths or raw-output seals."""
    validate_native(native)
    value = {'kind': 'frame-native-input-binding', 'schema_version': 1,
             'input_fingerprint': native['input_fingerprint'],
             'source_context_fingerprint': digest(native['source_context']),
             'toolchain': {key:copy.deepcopy(native['source_context']['toolchain'][key])
                           for key in ('driver_executable','libclang_library')},
             'capture_implementation': copy.deepcopy(native['implementation']),
             'producer': implementation_identity()}
    return {**value, 'fingerprint': digest(value)}


def validate_binding(value):
    if (not sealed(value) or set(value) != {'kind', 'schema_version', 'input_fingerprint',
            'source_context_fingerprint', 'toolchain', 'capture_implementation', 'producer', 'fingerprint'}
            or value['kind'] != 'frame-native-input-binding' or type(value['schema_version'])is not int or value['schema_version'] != 1
            or value['producer'] != implementation_identity()
            or value['capture_implementation'] != core_identity()
            or not isinstance(value['toolchain'], dict)
            or set(value['toolchain']) != {'driver_executable','libclang_library'}
            or not isinstance(value['source_context_fingerprint'], str) or len(value['source_context_fingerprint']) != 64
            or not isinstance(value['input_fingerprint'], str) or len(value['input_fingerprint']) != 64):
        raise IRError('frame semantic evidence binding is invalid or stale')
    return value


def _nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.get('inner', []):
            yield from _nodes(child)


class _ObservationIndex:
    def __init__(self,native):
        self.nodes={}
        for node in _nodes(native['ast']):self.nodes.setdefault(node.get('id'),[]).append(node)
        self.owners={}
        for row in native['declaration_joins']:
            if row['status']=='joined':self.owners.setdefault(row['target_id'],set()).add(row['json_id'])
        self.trees={}

    def within(self,owner):
        if owner not in self.trees:
            self.trees[owner]=[node for identity in self.owners.get(owner,set())
                for body in self.nodes.get(identity,[]) for node in _nodes(body)]
        return self.trees[owner]


def validate_witness(native, descriptor, witness):
    """Check observation-local joins; no pointer identity crosses observations."""
    _validate_witness(native,descriptor,witness,native_binding(native),_ObservationIndex(native))


def _validate_witness(native, descriptor, witness, binding, index):
    if (not sealed(descriptor) or not isinstance(witness, dict)
            or set(witness) != {'kind', 'owner', 'node', 'evaluation'}
            or descriptor.get('native_input') != binding):
        raise IRError('frame descriptor does not bind this complete observation')
    owner = witness['owner']
    subtree = index.within(owner)
    within = [node for node in subtree if node.get('id') == witness['node']]
    if witness['kind'] == 'builtin':
        within = index.nodes.get(witness['node'],[])
        if not any(node.get('referencedDecl', {}).get('id') == witness['node'] for node in subtree):
            raise IRError('builtin declaration is not referenced by the actual canonical owner')
    unique = {digest(node): node for node in within}
    if len(unique) != 1 or descriptor.get('owner') != owner:
        raise IRError('frame descriptor lacks its exact canonical owner/node join')
    node = next(iter(unique.values()))
    from .intrinsics import implementation_identity as builtin_identity
    if descriptor.get('implementation') != builtin_identity():
        raise IRError('frame native descriptor producer is stale')
    if witness['kind'] == 'alignment':
        if (node.get('kind') != 'UnaryExprOrTypeTraitExpr' or node.get('name') not in {'alignof', '__alignof'}
                or node.get('argType') is None or witness['evaluation'] != descriptor.get('value')
                or node.get('type', {}).get('qualType') != descriptor.get('type_spelling')):
            raise IRError('alignment witness differs from the actual native type trait/evaluation')
    elif witness['kind'] == 'pointer-view':
        if (node.get('kind') != descriptor.get('native_kind') or node.get('castKind') != descriptor.get('cast_kind')
                or node.get('type', {}).get('qualType') != descriptor.get('destination_type')
                or len(node.get('inner', [])) != 1
                or node['inner'][0].get('type', {}).get('qualType') != descriptor.get('source_type')
                or witness['evaluation'] is not None):
            raise IRError('pointer witness differs from the actual native cast')
    elif witness['kind'] == 'builtin':
        attributes = [child for child in node.get('inner', []) if child.get('kind') == 'BuiltinAttr']
        if (node.get('kind') != 'FunctionDecl' or node.get('name') != descriptor.get('name')
                or node.get('type', {}).get('qualType') != descriptor.get('signature')
                or node.get('isImplicit') is not True or len(attributes) != 1
                or attributes[0].get('implicit') is not True or witness['evaluation'] is not None):
            raise IRError('builtin witness lost its actual implicit BuiltinAttr declaration')
    else:
        raise IRError('unknown frame native evidence witness')


class FrameEvidence:
    """Output-only evidence sink, explicitly attached to an installed extension.

    A stage is named by the caller around each extraction. The same observing
    context has one group per stage; each distinct complete native observation
    and every descriptor/witness association is retained. Mutable outputs never
    participate in the extension's implementation identity.
    """
    protocol_version = PROTOCOL_VERSION

    def __init__(self):
        self._stage = None
        self._groups = {}
        self._observations = {}

    def identity(self):
        return implementation_identity()

    def begin_stage(self, name):
        if not isinstance(name, str) or not name or name in self._groups:
            raise IRError('frame evidence stage must be a new nonempty name')
        self._stage = name
        self._groups[name] = {}

    def _observation(self,native):
        if self._stage is None:
            raise IRError('frame evidence requires an explicit extraction stage')
        key=(self._stage,native.get('fingerprint'))
        if key not in self._observations:
            binding=native_binding(native)
            group=self._groups[self._stage].setdefault(binding['fingerprint'],{'binding':binding,'observations':{}})
            observation={'native':copy.deepcopy(native),'bindings':{},'endpoints':{},'frames':{}}
            group['observations'][native['fingerprint']]=observation
            self._observations[key]=(binding,observation,_ObservationIndex(observation['native']))
        return self._observations[key]

    def observe(self,native):
        """Retain a complete successful capture even if semantic lowering refuses."""
        self._observation(native)

    def record(self, native, descriptor, witness):
        binding,observation,index=self._observation(native)
        _validate_witness(observation['native'],descriptor,witness,binding,index)
        item={'descriptor':copy.deepcopy(descriptor),'witness':copy.deepcopy(witness)}
        observation['bindings'][digest(item)]=item

    def record_frame(self, native, endpoints, factory, regions, node):
        binding,observation,index=self._observation(native)
        item = {'factory': copy.deepcopy(factory), 'regions': copy.deepcopy(regions),
                'node': copy.deepcopy(node), 'endpoints': endpoints['fingerprint']}
        observation['endpoints'][endpoints['fingerprint']] = copy.deepcopy(endpoints)
        observation['frames'][digest(item)] = item

    def validate(self, snapshot, ir, *, stage):
        validate_evidence(snapshot, report=ir, stage=stage)

    def snapshot(self):
        stages = []
        for name, groups in self._groups.items():
            stages.append({'name': name, 'contexts': [
                {'binding': copy.deepcopy(group['binding']), 'observations': [
                    {'association':'bindings-present'if observation['bindings']or observation['frames']else'diagnostic-only',
                     'native': copy.deepcopy(observation['native']), 'bindings': [copy.deepcopy(item)
                        for _, item in sorted(observation['bindings'].items())],
                     'endpoints': [copy.deepcopy(item) for _,item in sorted(observation['endpoints'].items())],
                     'frames': [copy.deepcopy(item) for _,item in sorted(observation['frames'].items())]}
                    for _, observation in sorted(group['observations'].items())]}
                for _, group in sorted(groups.items())]})
        value = {'kind': 'async-frame-evidence', 'schema_version': 1,
                 'producer': self.identity(), 'stages': stages, 'proof_status': 'unproved'}
        result = {**value, 'fingerprint': digest(value)}
        return result


def validate_evidence(value, *, report=None, stage=None):
    if (not sealed(value) or set(value) != {'kind', 'schema_version', 'producer', 'stages', 'proof_status', 'fingerprint'}
            or value['kind'] != 'async-frame-evidence' or type(value['schema_version'])is not int or value['schema_version'] != 1
            or value['producer'] != implementation_identity() or value['proof_status'] != 'unproved'
            or not isinstance(value['stages'], list)):
        raise IRError('frame evidence receipt is invalid or stale')
    names = set()
    for step in value['stages']:
        if (set(step) != {'name', 'contexts'} or not isinstance(step['name'], str)
                or not step['name'] or step['name'] in names or not isinstance(step['contexts'], list)):
            raise IRError('frame evidence stage is invalid or duplicated')
        names.add(step['name']); contexts = set()
        for group in step['contexts']:
            if set(group) != {'binding', 'observations'} or not isinstance(group['observations'], list) or not group['observations']:
                raise IRError('frame evidence context is incomplete')
            binding = validate_binding(group['binding'])
            if binding['fingerprint'] in contexts:
                raise IRError('frame evidence context is duplicated')
            contexts.add(binding['fingerprint']); observations = set()
            for observation in group['observations']:
                if (set(observation) != {'association','native', 'bindings', 'endpoints', 'frames'}
                        or observation['association']!=('bindings-present'if observation['bindings']or observation['frames']else'diagnostic-only')):
                    raise IRError('frame evidence observation is incomplete')
                native = validate_native(observation['native'])
                if native_binding(native) != binding or native['fingerprint'] in observations:
                    raise IRError('frame evidence observation/context binding differs or is duplicated')
                observations.add(native['fingerprint'])
                endpoints = {item['fingerprint']:item for item in observation['endpoints']}
                if len(endpoints) != len(observation['endpoints']):
                    raise IRError('frame evidence endpoint observation is duplicated')
                for item in observation['frames']:
                    if item.get('endpoints') not in endpoints:
                        raise IRError('frame evidence selected endpoint observation is missing')
                    validate_frame_observation(native, endpoints[item['endpoints']], item)
                index=_ObservationIndex(native)
                for item in observation['bindings']:
                    if set(item) != {'descriptor', 'witness'}:
                        raise IRError('frame evidence descriptor association is incomplete')
                    _validate_witness(native, item['descriptor'], item['witness'], binding, index)
    if report is not None:
        if stage not in names:
            raise IRError('frame evidence has no requested extraction stage')
        retained = {item['descriptor']['fingerprint']
            for step in value['stages'] if step['name'] == stage
            for group in step['contexts'] for observation in group['observations']
            for item in observation['bindings']}
        retained_frames = {item['node']['binding']['fingerprint']
            for step in value['stages'] if step['name'] == stage
            for group in step['contexts'] for observation in group['observations']
            for item in observation['frames']}
        retained_allocations = {item['node']['allocation']['fingerprint']
            for step in value['stages'] if step['name'] == stage
            for group in step['contexts'] for observation in group['observations']
            for item in observation['frames']}
        retained |= retained_frames | retained_allocations
        def facts(item):
            if isinstance(item, dict):
                if 'native_input' in item and 'fingerprint' in item:
                    yield item
                for child in item.values():
                    yield from facts(child)
            elif isinstance(item, list):
                for child in item:
                    yield from facts(child)
        for descriptor in facts(report):
            if not sealed(descriptor) or descriptor['fingerprint'] not in retained:
                raise IRError('frame IR descriptor has no complete receipt in this extraction stage')
    return value


def validate_frame_observation(native, endpoints, item):
    """Retain/recheck the full endpoint packet and explicit frame role mapping."""
    from .frame_nodes import project_frame_binding, validate_frame
    from .native_endpoints import validate_endpoints
    if (not isinstance(item, dict) or set(item) != {'factory','regions','node','endpoints'}
            or not sealed(endpoints) or item['endpoints'] != endpoints['fingerprint']):
        raise IRError('frame evidence source-role observation is incomplete')
    validate_endpoints(native,endpoints)
    node = item['node']; factory = item['factory']; regions = item['regions']
    parts = {key:node[key] for key in ('copies','promise','caller_result','initial','body','final',
                                      'exception_handler','fallthrough')}
    binding, allocation, substitutions = project_frame_binding(factory, regions, native, endpoints, parts)
    if node['binding'] != binding or node['allocation'] != allocation or node['substitutions'] != substitutions:
        raise IRError('frame semantic node differs from its complete retained source observation')
    if (node['copies'] != factory['copies'] or node['promise'] != factory['promise']
            or node['caller_result'] != factory['return_statement']
            or node['exception_handler'] != regions['exception_handler']
            or node['fallthrough'] != regions['fallthrough']):
        raise IRError('frame prefix or hidden calls differ from their actual source roles')
    def await_role(actual, source):
        if (actual['op'] != 'full-expression' or actual['source'] != source['source']
                or actual['body']['op'] != 'coro-await'):
            raise IRError('frame await lost its actual source full-expression boundary')
        expected = {'phase':source['phase'],'storage':source['storage'],
            'construction':source['construction'],'ready':source['calls']['ready'],
            'suspend':source['calls']['suspend'],'resume':source['calls']['resume'],'cleanup':source['cleanup']}
        if any(actual['body'][key] != value for key,value in expected.items()):
            raise IRError('frame await differs from its actual source protocol calls or storage')
    def body_role(actual, source):
        if source['kind'] == 'ordinary':
            if actual != source['statement']:raise IRError('frame ordinary statement changed')
        elif source['kind'] == 'await':await_role(actual,source['await'])
        elif source['kind'] == 'co-return':
            if (actual['op'] != 'coro-return' or actual['source'] != source['source']
                    or actual['invocation'] != source['invocation'] or actual['promise'] != factory['promise_binding']):
                raise IRError('frame co_return differs from its actual source promise invocation')
        elif source['kind'] == 'scope':
            if (actual['op'] != 'scope' or actual['source'] != source['source']
                    or len(actual['statements']) != len(source['regions'])):
                raise IRError('frame lexical scope differs from its actual source regions')
            for child, original in zip(actual['statements'],source['regions']):body_role(child,original)
        else:raise IRError('unknown frame source region')
    await_role(node['initial'],regions['initial']);await_role(node['final'],regions['final'])
    body_role(node['body'],regions['body'])
    validate_frame(node,function={'body':node,'id':factory['function'],'parameters':factory['parameters'],
                                 'result_type':factory['result_type']},role='statement')
