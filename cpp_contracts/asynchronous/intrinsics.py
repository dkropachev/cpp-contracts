"""Bind coroutine compiler primitives to actual BuiltinAttr declarations.

This selects language-extension operations, never promise/handle class bodies.
It does not provide their execution semantics or a correspondence verdict.
"""
import ctypes as C
import hashlib
from pathlib import Path

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir import IRError, capture_native_ast
from cpp_contracts.ir.identity import implementation_identity as core_identity
from .evidence import native_binding

OPERATIONS = {
    '__builtin_coro_done': ('done', 1),
    '__builtin_coro_resume': ('resume', 1),
    '__builtin_coro_destroy': ('destroy', 1),
    '__builtin_coro_promise': ('promise', 3),
    '__builtin_coro_frame': ('current-frame', 0),
    '__builtin_coro_size': ('allocation-size', 0),
    '__builtin_coro_free': ('allocation-address', 1),
}


def implementation_identity():
    value = {'module': __name__, 'sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'compiler': core_identity(), 'operations': {name:{'operation':op,'arity':arity} for name,(op,arity) in OPERATIONS.items()}}
    return {**value, 'fingerprint': digest(value)}


def nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.get('inner', []):
            yield from nodes(child)


class CompilerBuiltins:
    """Live CAPI reference → same-source native BuiltinAttr declaration."""
    def __init__(self, clang, tu, source, native, *, evidence=None):
        if (native.get('kind') != 'native-ast-capture' or native.get('implementation') != core_identity()
                or digest({k:v for k,v in native.items() if k != 'fingerprint'}) != native.get('fingerprint')):
            raise IRError('compiler builtin binding requires current native capture')
        fresh = capture_native_ast(clang, tu, source, native['source_context'])
        # Across observations only deterministic source/input facts are compared.
        # Native pointer IDs are used solely within the retained JSON below.
        if fresh['input_fingerprint'] != native['input_fingerprint']:
            raise IRError('compiler builtin native inputs differ from the original live TU')
        self.clang, self.tu, self.source, self.native = clang, tu, source, native
        self.evidence = evidence
        self.native_input = native_binding(native)
        if evidence is not None:evidence.observe(native)
        self.locations = {(row['json_id'], row['kind']):row for row in native['source_locations']}
        self.declarations = [row for row in nodes(native['ast']) if row.get('kind') == 'FunctionDecl'
                             and row.get('name') in OPERATIONS]

    def _fact(self, value, *, owner, node, kind, evaluation=None):
        value.update(owner=canonical_identity(self.clang, owner, self.source)[0], native_input=self.native_input)
        result = {**value, 'fingerprint': digest(value)}
        if self.evidence is not None:
            self.evidence.record(self.native, result, {'kind':kind, 'owner':result['owner'],
                'node':node['id'], 'evaluation':evaluation})
        return result

    def classify(self, call, *, owner):
        c, source = self.clang, self.source
        if c.kind(call) != 'CallExpr':
            return None
        target = c.getCursorReferenced(call)
        name = c.string(c.getCursorSpelling(target))
        if name not in OPERATIONS:
            return None
        if c.kind(target) != 'FunctionDecl' or c.isCursorDefinition(target):
            raise IRError('coroutine primitive is not an implicit compiler builtin declaration')
        point = source.location(c.location(c.getCursorLocation(target)))
        anchor = {key:point[key] for key in ('file','offset')}
        signature = c.string(c.getTypeSpelling(c.getCursorType(target)))
        candidates = []
        for declaration in self.declarations:
            location = self.locations.get((declaration['id'], 'FunctionDecl'), {}).get('location')
            if (declaration.get('name') == name and declaration.get('type', {}).get('qualType') == signature
                    and location is not None and location['spelling'] == anchor == location['expansion']):
                candidates.append(declaration)
        by_id = {row['id']:row for row in candidates}
        if len(by_id) != 1:
            raise IRError('coroutine builtin has no unique original source/type/native declaration join')
        declaration = next(iter(by_id.values()))
        attributes = [child for child in declaration.get('inner', []) if child.get('kind') == 'BuiltinAttr']
        if (declaration.get('isImplicit') is not True or len(attributes) != 1
                or attributes[0].get('implicit') is not True):
            raise IRError('coroutine primitive lacks authoritative implicit compiler BuiltinAttr')
        operation, arity = OPERATIONS[name]
        if c.Cursor_getNumArguments(call) != arity:
            raise IRError('coroutine compiler builtin arity differs')
        usr = c.string(c.getCursorUSR(target))
        if not usr:
            raise IRError('coroutine compiler builtin has no original native USR')
        value = {'kind':'source-compiler-coro-builtin', 'schema_version':2,
                 'operation':operation, 'name':name, 'arity':arity,
                 'canonical_id':canonical_identity(c,target,source)[0], 'selected_usr':usr,
                 'signature':signature, 'declaration_source':point,
                 'call_source':source.extent(c,call), 'implementation':implementation_identity(),
                 'proof_status':'unproved'}
        return self._fact(value,owner=owner,node=declaration,kind='builtin')

    def alignment(self, expression, *, owner):
        """Evaluate only a joined type-alignment AST node, never a callee body."""
        c, source = self.clang, self.source
        if c.kind(expression) != 'UnaryExpr':
            raise IRError('native alignment needs the actual unary type-trait expression')
        extent = source.extent(c,expression)
        begin = {key:extent['begin'][key] for key in ('file','offset')}
        identifier = canonical_identity(c, owner, source)[0]
        owner_ids = {row['json_id'] for row in self.native['declaration_joins']
                     if row['status'] == 'joined' and row['target_id'] == identifier}
        bodies = [node for node in nodes(self.native['ast']) if node.get('id') in owner_ids]
        selected = [node for body in bodies for node in nodes(body) if node.get('kind') == 'UnaryExprOrTypeTraitExpr'
                    and node.get('name') in {'alignof','__alignof'} and node.get('argType') is not None
                    and (location := self.locations.get((node.get('id'),node['kind']), {}).get('range'))
                    and location['begin']['spelling'] == begin == location['begin']['expansion']]
        if len({node['id'] for node in selected}) != 1:
            raise IRError('alignment expression has no unique original native type-trait join')
        from cpp_contracts.inventory.clang import Cursor
        c._bind('Cursor_Evaluate', C.c_void_p, Cursor)
        c._bind('EvalResult_getKind', C.c_int, C.c_void_p)
        c._bind('EvalResult_isUnsignedInt', C.c_uint, C.c_void_p)
        c._bind('EvalResult_getAsUnsigned', C.c_ulonglong, C.c_void_p)
        c._bind('EvalResult_dispose', None, C.c_void_p)
        result = c.Cursor_Evaluate(expression)
        if not result:
            raise IRError('actual instantiated type alignment is not evaluated by pinned Clang')
        try:
            if c.EvalResult_getKind(result) != 1 or not c.EvalResult_isUnsignedInt(result):
                raise IRError('actual alignment is not an unsigned integer constant')
            value = int(c.EvalResult_getAsUnsigned(result))
        finally:
            c.EvalResult_dispose(result)
        if value < 1:
            raise IRError('actual type alignment is invalid')
        result = {'value':value, 'type_spelling':c.string(c.getTypeSpelling(c.getCursorType(expression))),
                'source':extent, 'operation':'alignof-type',
                'implementation':implementation_identity(), 'proof_status':'unproved'}

        return self._fact(result,owner=owner,node=next(iter({node['id']:node for node in selected}.values())),
                          kind='alignment',evaluation=value)

    def pointer_view(self, expression, *, owner):
        """Join a pointer erasure cast to the actual selected owner's native AST.

        This provides source evidence only. The consumer restricts it to the
        compiler promise operand and does not admit byte reads or arithmetic.
        """
        c,source=self.clang,self.source
        kinds={'CStyleCastExpr':'CStyleCastExpr','CXXReinterpretCastExpr':'CXXReinterpretCastExpr',
               'CXXStaticCastExpr':'CXXStaticCastExpr','UnexposedExpr':'ImplicitCastExpr'}
        native_kind=kinds.get(c.kind(expression))
        children=[child for child in c.children(expression) if c.kind(child) not in {'TypeRef','TemplateRef','NamespaceRef'}]
        if native_kind is None or len(children)!=1:
            raise IRError('pointer view needs one actual pointer-cast operand')
        result_type=c.getCanonicalType(c.getCursorType(expression))
        operand_type=c.getCanonicalType(c.getCursorType(children[0]))
        if result_type.kind!=101 or operand_type.kind!=101 or c.Type_getSizeOf(result_type)!=c.Type_getSizeOf(operand_type):
            raise IRError('pointer view needs equal-width source pointer types')
        extent=source.extent(c,expression)
        identifier=canonical_identity(c,owner,source)[0]
        owner_ids={row['json_id'] for row in self.native['declaration_joins']
                   if row['status']=='joined' and row['target_id']==identifier}
        signatures=(c.string(c.getTypeSpelling(c.getCursorType(expression))),
                    c.string(c.getTypeSpelling(c.getCursorType(children[0]))))
        selected={}
        for body in nodes(self.native['ast']):
            if body.get('id') not in owner_ids:continue
            for node in nodes(body):
                if node.get('kind')!=native_kind or node.get('castKind') not in {'BitCast','NoOp'}:continue
                location=self.locations.get((node.get('id'),native_kind),{}).get('range')
                if not location or any(not point or point['spelling']!=point['expansion'] for point in location.values()):continue
                begin,end=location['begin']['spelling'],location['end']['spelling']
                expected_begin={key:extent['begin'][key] for key in ('file','offset')}
                expected_end={key:extent['end'][key] for key in ('file','offset')}
                if begin!=expected_begin or {**end,'offset':end['offset']+node['range']['end']['tokLen']}!=expected_end:continue
                operands=node.get('inner',[])
                if (len(operands)!=1 or node.get('type',{}).get('qualType')!=signatures[0]
                        or operands[0].get('type',{}).get('qualType')!=signatures[1]):continue
                selected[node['id']]=node
        if len(selected)!=1:
            raise IRError('pointer cast lacks a unique actual owner/source/type native join')
        native=next(iter(selected.values()))
        value={'kind':'source-promise-pointer-view','schema_version':2,'native_kind':native_kind,
               'cast_kind':native['castKind'],'source':extent,'source_type':signatures[1],
               'destination_type':signatures[0],'bits':c.Type_getSizeOf(result_type)*8,
               'implementation':implementation_identity(),'proof_status':'unproved'}
        return self._fact(value,owner=owner,node=native,kind='pointer-view')
