"""Additive, source-bound coroutine primitive nodes over the lifetime dialect.

Ordinary functions and record operations keep the shared rules. This module does
not yet admit a complete CoroutineBodyStmt: the source-linked frame factory,
continuations and destruction table must be installed before that admission.
"""
import hashlib
import copy
from contextlib import contextmanager
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError, capture_native_ast, current_implementation
from cpp_contracts.lifetime import schema
from cpp_contracts.lifetime.algebra import Reify, Unsupported, code, lit, seq
from cpp_contracts.lifetime.lower import LifetimeLowerer

from .frame_runtime import FrameRuntime
from .temporaries import TemporaryCapture, TEMPORARY_OPERATIONS
from .frame_nodes import FRAME_NODE_RULES
from .exceptions import HandledBody, HandledException, needs_context
from .evidence import FrameEvidence, validate_binding
from .intrinsics import CompilerBuiltins, OPERATIONS, implementation_identity as builtin_identity

SEMANTICS = 'cpp-contracts.coroutine-frame-cpp23.v1'
SCHEMA_VERSION = 1
REQUIRES = ['registered-frame', 'live-frame-storage', 'operation-lifecycle',
            'source-continuation-and-cleanup']
_BINDING_FIELDS = {'kind','schema_version','operation','name','arity','canonical_id','selected_usr',
                   'signature','declaration_source','call_source','owner','native_input',
                   'implementation','proof_status','fingerprint'}


def validate_primitive(node, *, function, role):
    fact=node['binding']
    if (role!='expression' or not isinstance(fact,dict) or set(fact)!=_BINDING_FIELDS
            or fact['kind']!='source-compiler-coro-builtin' or type(fact['schema_version']) is not int
            or fact['schema_version']!=2 or fact['proof_status']!='unproved'
            or fact['implementation']!=builtin_identity()
            or digest({k:v for k,v in fact.items() if k!='fingerprint'})!=fact['fingerprint']
            or not isinstance(fact['name'],str) or fact['name'] not in OPERATIONS
            or OPERATIONS[fact['name']]!=(node['operation'],fact['arity'])
            or fact['operation']!=node['operation'] or type(fact['arity']) is not int
            or len(node['arguments'])!=fact['arity'] or node['source']!=fact['call_source']
            or node['requires']!=REQUIRES
            or not isinstance(fact['canonical_id'],str) or not fact['canonical_id'].startswith('clang:')
            or any(not isinstance(fact[key],str) or not fact[key] for key in
                   ('selected_usr','signature','owner'))):
        raise IRError('coroutine primitive lacks its exact source compiler declaration binding')
    validate_binding(fact['native_input'])
    arguments=node['arguments'];operation=node['operation']
    pointer=lambda type_: type_.get('kind')=='pointer' and type_.get('pointee')=={'kind':'void'}
    if arguments and not pointer(arguments[0]['type']):
        raise IRError('coroutine primitive operand must retain the actual void pointer conversion')
    if operation=='promise' and (arguments[1]['type']['kind']!='integer' or arguments[2]['type']!={'kind':'bool','bits':1,'signed':False}):
        raise IRError('coroutine promise primitive needs actual integral alignment and Boolean direction')
    if ((operation=='done' and node['type']!={'kind':'bool','bits':1,'signed':False})
            or (operation in {'resume','destroy'} and node['type']!={'kind':'void'})
            or (operation in {'promise','current-frame','allocation-address'} and not pointer(node['type']))
            or (operation=='allocation-size' and (node['type'].get('kind')!='integer' or node['type'].get('signed') is not False))):
        raise IRError('coroutine builtin result type differs from its compiler operation')


PRIMITIVE_RULE = schema.NodeRule('coro-primitive',frozenset({'operation','arguments','binding','requires'}),
    {'arguments':'expressions'},frozenset({'expression'}),validate_primitive)


def validate_alignment(node, *, function, role):
    fact=node['alignment']
    if (role!='expression' or not isinstance(fact,dict)
            or set(fact)!={'value','type_spelling','source','owner','native_input','operation','implementation','proof_status','fingerprint'}
            or fact['operation']!='alignof-type' or fact['proof_status']!='unproved'
            or fact['implementation']!=builtin_identity() or node['source']!=fact['source']
            or digest({k:v for k,v in fact.items() if k!='fingerprint'})!=fact['fingerprint']
            or type(fact['value']) is not int or fact['value']<1
            or node['type'].get('kind')!='integer' or node['type'].get('signed') is not False
            or fact['value']>=2**node['type']['bits']
            or any(not isinstance(fact[key],str) or not fact[key] for key in ('type_spelling','owner'))):
        raise IRError('type alignment lacks its actual instantiated Clang evaluation')
    validate_binding(fact['native_input'])


def validate_pointer_view(node, *, function, role):
    fact=node['cast'];address=node['op']=='record-storage-address'
    if (role!='expression' or not isinstance(fact,dict)
            or set(fact)!={'kind','schema_version','native_kind','cast_kind','source','source_type','destination_type',
                          'bits','owner','native_input','implementation','proof_status','fingerprint'}
            or fact['kind']!='source-promise-pointer-view' or type(fact['schema_version']) is not int or fact['schema_version']!=2
            or fact['native_kind'] not in {'ImplicitCastExpr','CStyleCastExpr','CXXReinterpretCastExpr','CXXStaticCastExpr'}
            or fact['cast_kind'] not in {'BitCast','NoOp'} or fact['proof_status']!='unproved'
            or fact['implementation']!=builtin_identity() or node['source']!=fact['source']
            or digest({k:v for k,v in fact.items() if k!='fingerprint'})!=fact['fingerprint']
            or type(fact['bits']) is not int or node['type'].get('kind')!='pointer' or node['type']['bits']!=fact['bits']
            or any(not isinstance(fact[key],str) or not fact[key] for key in
                   ('source_type','destination_type','owner'))):
        raise IRError('promise pointer view lacks its exact actual cast observation')
    validate_binding(fact['native_input'])
    if address:
        if (node['receiver']['op'] not in {'record-reference','subobject-reference'}
                or node['receiver']['type']['kind']!='record'
                or node['type']['pointee'].get('kind')!='integer' or node['type']['pointee'].get('bits')!=8):
            raise IRError('record address is restricted to a source byte pointer in a promise operand')
    elif (node['operand']['op'] not in {'record-storage-address','promise-pointer-view'}
            or node['type']['pointee']!={'kind':'void'} or node['operand']['type']['bits']!=fact['bits']):
        raise IRError('promise pointer erasure must preserve the original record object address')


def validate_rethrow(node, *, function, role):
    if (role != 'expression' or node['type'] != {'kind':'void'}
            or node['requires'] != ['dynamic-current-exception-or-terminate']):
        raise IRError('bare throw needs its dynamic handled-exception interpretation')


NODE_RULES = (PRIMITIVE_RULE,
    schema.NodeRule('coro-rethrow',frozenset({'requires'}),{},frozenset({'expression'}),validate_rethrow),
    schema.NodeRule('coro-type-alignment',frozenset({'alignment'}),{},frozenset({'expression'}),validate_alignment),
    schema.NodeRule('record-storage-address',frozenset({'receiver','cast'}),{'receiver':'expression'},frozenset({'expression'}),validate_pointer_view),
    schema.NodeRule('promise-pointer-view',frozenset({'operand','cast'}),{'operand':'expression'},frozenset({'expression'}),validate_pointer_view)) + FRAME_NODE_RULES


def validate(report,*,semantics=SEMANTICS):
    schema.validate(report,semantics=semantics,schema_version=SCHEMA_VERSION,node_rules=NODE_RULES)
    def restricted(value, allowed=False):
        if isinstance(value,list):
            for child in value:restricted(child,allowed)
        elif isinstance(value,dict):
            if value.get('op')=='coro-primitive':
                for index,argument in enumerate(value['arguments']):
                    restricted(argument,value['operation']=='promise' and index==0)
                return
            if value.get('op') in {'record-storage-address','promise-pointer-view'} and not allowed:
                raise IRError('promise pointer representation cannot escape to byte access or ordinary source operations')
            for child in value.values():restricted(child,allowed)
    for profile in report['profiles']:
        for function in [*profile['functions'],*profile.get('supporting_definitions',[])]:
            if function['extraction_status']=='extracted':restricted(function['body'])
    return report


def implementation_identity():
    root=Path(__file__).parent
    modules={path.name:hashlib.sha256(path.read_bytes()).hexdigest()
             for path in sorted(root.iterdir()) if path.suffix in {'.py','.antt'}}
    value={'module':__name__,'semantics':SEMANTICS,'schema_version':SCHEMA_VERSION,
           'lifetime':schema.implementation_identity(),'modules':modules,
           'rules':[{'op':rule.operation,'fields':sorted(rule.fields),'children':rule.children,
                     'roles':sorted(rule.roles),'callback':rule.validate.__module__+'.'+rule.validate.__name__}
                    for rule in NODE_RULES]}
    return {**value,'fingerprint':digest(value)}


class FrameLowerer(LifetimeLowerer):
    def begin_function(self,cursor):
        self.function_cursor=cursor
        self.primitive_pointer_depth=0

    def lower(self,cursor):
        self.begin_function(cursor)
        return super().lower(cursor)

    def compiler(self):
        if not hasattr(self,'_compiler_builtins'):
            native=capture_native_ast(self.clang,self.tu,self.source,self.source_context)
            self._compiler_builtins=CompilerBuiltins(self.clang,self.tu,self.source,native,
                evidence=getattr(self,'frame_evidence',None))
        return self._compiler_builtins

    @staticmethod
    def cursor_key(cursor):
        # Only used during this live TU. Never serialized or replayed as an ID.
        return (cursor.kind, cursor.xdata, *cursor.data)

    def record_value(self, cursor):
        receiver = getattr(self, '_frame_receiver_aliases', {}).get(self.cursor_key(cursor))
        if receiver is not None:
            return self.occurrence_copy(receiver)
        return super().record_value(cursor)

    def record_initializer(self, cursor, receiver, *, parameter=False):
        original = cursor
        c = self.clang
        while c.kind(cursor) in {'UnexposedExpr', 'ParenExpr', 'CXXFunctionalCastExpr'}:
            children = [child for child in c.children(cursor)
                        if c.kind(child) not in {'TypeRef', 'NamespaceRef'}]
            if len(children) != 1:break
            cursor = children[0]
        fact = getattr(self, '_frame_prvalue_facts', {}).get(self.cursor_key(cursor))
        if fact is None:
            return super().record_initializer(original, receiver, parameter=parameter)
        if (c.kind(cursor) != 'CallExpr' or c.kind(c.getCursorReferenced(cursor)) == 'CXXConstructor'
                or self.type(c.getCursorType(cursor), cursor) != receiver['type']):
            self.fail(cursor, 'hidden coroutine prvalue needs its actual same-record ordinary call')
        # The source-role mapper joins this exact native occurrence and live
        # canonical callee. Shared call/storage rules still handle execution.
        return self.node(cursor, 'record-initializer', receiver=receiver,
            invocation=self.ordinary_call(cursor), mode='prvalue-call', prvalue={
                **fact, 'elision': 'parameter-object' if parameter else 'mandatory-same-record-prvalue'})

    @staticmethod
    def effectful(expression):
        from cpp_contracts.ir.schema import walk_nodes
        return (LifetimeLowerer.effectful(expression)
                or any(node['op'] in {'coro-primitive','coro-rethrow'} for node in walk_nodes(expression)))

    def expression(self, cursor, place=False):
        c=self.clang
        kind=c.kind(cursor)
        if kind=='CXXThrowExpr' and not c.children(cursor):
            if place:self.fail(cursor,'bare throw is not an lvalue')
            return self.node(cursor,'coro-rethrow',requires=['dynamic-current-exception-or-terminate'])
        if kind=='UnaryExpr' and c.token_spellings(cursor)[:1] in [['alignof'],['__alignof'],['__alignof__']]:
            if place:self.fail(cursor,'type alignment is not an lvalue')
            fact=self.compiler().alignment(cursor,owner=self.function_cursor)
            return self.node(cursor,'coro-type-alignment',type_=self.type(c.getCursorType(cursor),cursor),alignment=fact)
        if self.primitive_pointer_depth and kind in {'UnexposedExpr','CStyleCastExpr','CXXReinterpretCastExpr','CXXStaticCastExpr'}:
            expressions=[child for child in c.children(cursor) if c.kind(child) not in {'TypeRef','TemplateRef','NamespaceRef'}]
            canonical=c.getCanonicalType(c.getCursorType(cursor))
            if len(expressions)==1 and canonical.kind==101:
                child=expressions[0]
                if (c.kind(child)=='UnaryOperator' and c.operator(child,'Unary')=='&'
                        and len(c.children(child))==1
                        and c.getCanonicalType(c.getCursorType(c.children(child)[0])).kind==105):
                    fact=self.compiler().pointer_view(cursor,owner=self.function_cursor)
                    return self.node(cursor,'record-storage-address',type_=self.type(c.getCursorType(cursor),cursor),
                        receiver=self.record_value(c.children(child)[0]),cast=fact)
                child_type=c.getCanonicalType(c.getCursorType(child))
                if (child_type.kind==101 and c.getCanonicalType(c.getPointeeType(canonical)).kind==2
                        and c.getCanonicalType(c.getPointeeType(child_type)).kind!=2):
                    fact=self.compiler().pointer_view(cursor,owner=self.function_cursor)
                    operand=self.expression(child)
                    if operand['op'] not in {'record-storage-address','promise-pointer-view'}:
                        self.fail(cursor,'promise pointer erasure needs its exact original source record address')
                    return self.node(cursor,'promise-pointer-view',type_=self.type(c.getCursorType(cursor),cursor),operand=operand,cast=fact)
        # Names alone only decide whether to inspect the authoritative compiler
        # endpoint. CompilerBuiltins must establish the actual implicit BuiltinAttr.
        if c.kind(cursor)=='CallExpr':
            target=c.getCursorReferenced(cursor)
            if c.string(c.getCursorSpelling(target)) in OPERATIONS:
                if place:self.fail(cursor,'coroutine builtin result is not an lvalue')
                fact=self.compiler().classify(cursor,owner=self.function_cursor)
                if fact is None:self.fail(cursor,'coroutine builtin has no actual compiler endpoint')
                arguments=[]
                for index in range(fact['arity']):
                    previous=self.primitive_pointer_depth
                    self.primitive_pointer_depth=int(fact['operation']=='promise' and index==0)
                    try:arguments.append(self.expression(c.Cursor_getArgument(cursor,index)))
                    finally:self.primitive_pointer_depth=previous
                if len(arguments)>1 and any(self.effectful(argument) for argument in arguments):
                    self.fail(cursor,'effectful coroutine builtin operands need sequencing alternatives')
                return self.node(cursor,'coro-primitive',type_=self.type(c.getCursorType(cursor),cursor),
                    operation=fact['operation'],arguments=arguments,binding=fact,requires=list(REQUIRES))
        return super().expression(cursor,place=place)


class FrameExtension:
    Lowerer=FrameLowerer
    semantics=SEMANTICS
    schema_version=SCHEMA_VERSION
    validate=staticmethod(validate)
    implementation_identity=staticmethod(implementation_identity)


def frame_extension(*, evidence):
    """Explicit installed descriptor with output-only complete native evidence."""
    if type(evidence) is not FrameEvidence:
        raise IRError('frame extension requires an installed FrameEvidence sink')
    class CapturedFrameLowerer(FrameLowerer):
        frame_evidence = evidence
    class CapturedFrameExtension(FrameExtension):
        Lowerer = CapturedFrameLowerer
        @staticmethod
        def implementation_identity():
            value = {'language': implementation_identity(), 'evidence': evidence.identity()}
            return {**value, 'fingerprint': digest(value)}
    CapturedFrameExtension.evidence = evidence
    return CapturedFrameExtension


class FrameReify(Reify):
    def __init__(self,*arguments,**options):
        self.frame_runtime=FrameRuntime()
        self.active_frame=None
        self.handled_exception=None
        self._exception_scan_complete=False
        self._resolving_frame_allocations=False
        self._temporary_captures=[]
        super().__init__(*arguments,**options)

    @contextmanager
    def capture_temporary_objects(self):
        if not isinstance(self.temporary_active,list):
            raise Unsupported('source temporary capture needs its full-expression cleanup boundary')
        capture=TemporaryCapture(self.temporary_active)
        if any(item.collection is capture.collection for item in self._temporary_captures):
            raise Unsupported('source temporary cleanup collection has ambiguous capture owners')
        self._temporary_captures.append(capture)
        try:yield capture
        finally:
            if not self._temporary_captures or self._temporary_captures[-1]is not capture:
                raise Unsupported('source temporary capture stack was rebound')
            self._temporary_captures.pop()

    def record(self,node,*,unstarted=False):
        captures=[item for item in self._temporary_captures
                  if item.collection is self.temporary_active]
        if len(captures)>1:
            raise Unsupported('source temporary has multiple active capture owners')
        capture=captures[0]if captures and node['op']in TEMPORARY_OPERATIONS else None
        if capture is not None:
            collection=self.temporary_active;before=len(collection);registered=len(capture.records)
            context={'functions':list(self.call_stack),'sites':list(self.call_sites)}
        action,binding=super().record(node,unstarted=unstarted)
        if capture is not None:
            capture.register(node,binding,self.temporary_active,before=before,
                registered_before=registered,call_context=context)
        return action,binding

    def resolve_allocated(self,value):
        # Close installed source callback links before the common allocation
        # and checkpoint pass sees their actual effects. No link is serialized.
        if self._resolving_frame_allocations:return super().resolve_allocated(value)
        self._resolving_frame_allocations=True
        try:return super().resolve_allocated(self.frame_runtime.resolve(value))
        finally:self._resolving_frame_allocations=False

    def function(self,identity,arguments,node,**options):
        initialize=False
        if not self.call_stack and not self._exception_scan_complete:
            self._exception_scan_complete=True
            if needs_context(self.functions,identity):
                self.handled_exception=HandledException(self,self.functions[identity]['body'])
                initialize=True
        body=super().function(identity,arguments,node,**options)
        return seq(self.handled_exception.initialize(),body) if initialize else body

    def statement(self,node):
        if isinstance(node,HandledBody):
            return self.handled_exception.handler(node.body)
        if self.handled_exception is not None and isinstance(node,dict) and node['op']=='try':
            # Delegate matching, catch-variable storage and cleanup to the same
            # shared compiler. Only its actual handler body gains dynamic context.
            node=copy.deepcopy(node)
            for clause in node['handlers']:clause['body']=HandledBody(clause['body'])
        return super().statement(node)

    def expression(self,node):
        if node['op']=='coro-rethrow':
            if self.handled_exception is None:
                raise Unsupported('bare throw lacks its installed dynamic exception context')
            return self.handled_exception.rethrow(),lit(0)
        if (node['op']=='convert' and node['value']['op']=='coro-type-alignment'
                and node['type'].get('kind')=='integer' and node['type'].get('signed') is True):
            value=node['value']['alignment']['value']
            if node['rule']!='congruent-modulo-destination-width' or value>=2**(node['type']['bits']-1):
                raise Unsupported('actual type alignment is outside the signed builtin operand range')
            return code('skip'),lit(value)
        if node['op']=='coro-type-alignment':return code('skip'),lit(node['alignment']['value'])
        if node['op']=='record-storage-address':
            before,binding=self.record(node['receiver'])
            return before,lit(binding.address)
        if node['op']=='promise-pointer-view':return self.expression(node['operand'])
        if node['op']!='coro-primitive':return super().expression(node)
        before=[];values=[]
        for argument in node['arguments']:
            action,value=self.expression(argument);before.append(action);values.append(value)
        result=self.temporary(node)
        operation=node['operation']
        if operation=='current-frame':
            if (self.active_frame is None or not self.call_stack
                    or self.call_stack[-1]!=self.active_frame.slots.function
                    or node['binding']['owner']!=self.active_frame.slots.function):
                raise Unsupported('current-frame needs its own actual active source coroutine frame')
            action=self.frame_runtime.current(self.active_frame,result)
        elif operation=='allocation-size':
            raise Unsupported('compiler frame allocation size needs an actual source allocation context')
        else:
            action=self.frame_runtime.dispatch(operation,tuple(values),result)
        return seq(*before,action),lit(0) if node['type']['kind']=='void' else self.slot(result)

    @staticmethod
    def slot(address):
        from cpp_contracts.lifetime.algebra import cell
        return cell(address)


def frame_implementation(*,selected_definitions=()):
    return current_implementation(extension=FrameExtension,selected_definitions=selected_definitions)


def component_adapter(*,evidence=None):
    from cpp_contracts.lifetime.adapters import ComponentAdapter, BASE_OPERATIONS
    from .frame_code import FRAME_OPERATIONS
    return ComponentAdapter(extension=FrameExtension if evidence is None else frame_extension(evidence=evidence),Reifier=FrameReify,
        algebra_source=Path(__file__).with_name('FrameLifetime.antt'),
        operations=BASE_OPERATIONS+FRAME_OPERATIONS,configuration={'frame_language_version':1},
        algebra_dependencies={'ScalarLifetime.antt':Path(schema.__file__).with_name('Lifetime.antt')})
