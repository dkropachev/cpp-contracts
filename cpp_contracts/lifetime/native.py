"""Explicit typed rules for compiler-instantiated lifecycle bodies.

This consumes the shared sealed producer, never a template-pattern CAPI body.
Only the listed native constructs are admitted. The independent runtime and
checked algebra continue to consume ordinary lifetime IR operations.
"""
import copy
from cpp_contracts.ir import IRError, validate_lifecycle_descriptor
from cpp_contracts.ir.extract import Unsupported

CLEANUP = {'order':'reverse-completed-declarations',
    'on':['fallthrough','return','break','continue','exception'],
    'transition':'invoke-destructor-then-end-lifetime','partial':'completed-records-only'}


class NativeBody:
    def __init__(self, definition, parameter):
        validate_lifecycle_descriptor(definition)
        self.definition, self.parameter = definition, parameter
        self.record = parameter['type']['referent']
        self.counter = 0
        if (self.record['id'] != definition['owner']['id']
                or self.record['usr'] != definition['owner']['usr']
                or self.record['destructor'] != definition['id']):
            raise IRError('native destructor receiver differs from concrete owner')
        if [(f['usr'],f['name'],f['source']) for f in self.record['fields']] != [
                (f['usr'],f['name'],f['source']) for f in definition['fields']]:
            raise IRError('native destructor fields differ from concrete CAPI fields')

    def fail(self, node, reason):
        raise Unsupported('native lifecycle: '+reason, self.source(node))

    def source(self, node):
        span=node.get('range')
        if not span:raise IRError('native body node lacks its actual source range')
        # The producer publishes exact offsets. Zero line/column explicitly
        # means unavailable; no line information is invented from template text.
        return {end:{'file':span[end]['expansion']['file'],
            'offset':span[end]['expansion']['offset'],'line':0,'column':0}
            for end in ('begin','end')}

    def node(self, native, op, type_=None, **fields):
        self.counter+=1
        return {'id':self.definition['id']+'/native/n'+str(self.counter),
            'op':op,'source':self.source(native),'type':type_ or {'kind':'void'},**fields}

    def exact_type(self, native, expected):
        observed=native.get('type',{})
        spelling=observed.get('desugaredQualType',observed.get('qualType'))
        if expected['kind']=='bool':valid=spelling=='bool'
        elif expected['kind']=='record':valid=spelling==expected['cpp']
        elif expected['kind']=='void':valid=spelling=='void'
        else:valid=False
        if not valid:self.fail(native,'native expression type lacks an exact supported rule')

    def expression(self, native, *, place=False):
        kind=native.get('kind');children=native.get('inner',[])
        if kind=='CXXThisExpr':
            if place or children or native.get('type',{}).get('qualType')!=self.record['cpp']+' *':
                self.fail(native,'this receiver must be the actual concrete record pointer')
            return self.node(native,'record-reference',self.record,variable=self.parameter['id'])
        if kind=='MemberExpr':
            joined=native.get('referencedMemberDecl',{}).get('field')
            if not joined or len(children)!=1:self.fail(native,'member needs its actual field and receiver')
            matches=[f for f in self.record['fields'] if f['usr']==joined['usr']]
            if len(matches)!=1 or joined not in self.definition['fields']:
                self.fail(native,'member field does not join this concrete owner')
            field=matches[0];self.exact_type(native,field['type'])
            receiver=self.expression(children[0])
            if receiver['type']!=self.record:self.fail(native,'member receiver differs from concrete owner')
            if field['type']['kind']=='record':
                if place:self.fail(native,'record member is an object reference, not a scalar place')
                return self.node(native,'subobject-reference',field['type'],receiver=receiver,
                    name=field['name'],field_usr=field['usr'])
            result=self.node(native,'field',field['type'],receiver=receiver,name=field['name'],
                requires=['record-alive-or-under-construction-or-destruction'])
            if not place:self.fail(native,'scalar lvalue needs its original lvalue-to-rvalue conversion')
            return result
        if kind=='ImplicitCastExpr' and native.get('castKind')=='LValueToRValue' and len(children)==1:
            if place:self.fail(native,'value conversion cannot be a place')
            value=self.expression(children[0],place=True);self.exact_type(native,value['type'])
            return self.node(native,'load',value['type'],place=value,requires=['object-alive','initialized'])
        if kind=='UnaryOperator' and native.get('opcode')=='!' and len(children)==1 and not place:
            value=self.expression(children[0]);self.exact_type(native,{'kind':'bool'})
            if value['type']['kind']!='bool' or native.get('isPostfix') is not False:
                self.fail(native,'logical negation currently requires a boolean operand')
            return self.node(native,'unary',value['type'],operator='!',operand=value,
                domain={'arithmetic':'machine','type':value['type'],'overflow':'modulo-2^bits'},requires=[])
        if kind=='CXXOperatorCallExpr' and not place and len(children)==2:
            decay,receiver=children
            if (decay.get('kind')!='ImplicitCastExpr' or decay.get('castKind')!='FunctionToPointerDecay'
                    or len(decay.get('inner',[]))!=1):self.fail(native,'operator call lacks exact selected function decay')
            reference=decay['inner'][0]
            declaration=reference.get('referencedDecl',{}).get('id',{}).get('declaration')
            if (reference.get('kind')!='DeclRefExpr' or declaration not in self.definition['callees']
                    or declaration['kind']!='CXXMethod' or declaration['deleted']
                    or reference.get('type')!=decay['inner'][0].get('referencedDecl',{}).get('type')):
                self.fail(native,'operator call lacks its actual canonical member join')
            self.exact_type(native,{'kind':'void'})
            if declaration['canonical_signature'] not in {'void ()','void () noexcept','void () noexcept(false)'}:
                self.fail(native,'operator call requires a no-argument void canonical signature')
            argument=self.expression(receiver)
            if argument['type']['kind']!='record':self.fail(native,'operator receiver must be its concrete record subobject')
            return self.node(native,'call',target=declaration['id'],arguments=[argument],
                outcomes=['normal','exception','terminate','undefined','incomplete'],evaluation='pure-arguments')
        self.fail(native,'unsupported typed expression '+str(kind))

    def statement(self, native):
        kind=native.get('kind');children=native.get('inner',[])
        if kind=='CompoundStmt':
            return self.node(native,'scope',statements=[self.statement(ch) for ch in children],cleanup=copy.deepcopy(CLEANUP))
        if kind=='NullStmt' and not children:return self.node(native,'nop')
        if kind=='IfStmt' and len(children) in {2,3} and not any(native.get(flag) for flag in ('hasInit','hasVar','isConstexpr')):
            condition=self.expression(children[0])
            if condition['type']['kind']!='bool':self.fail(native,'if condition needs its actual boolean conversion')
            return self.node(native,'if',condition=condition,then=self.statement(children[1]),
                **{'else':self.statement(children[2]) if len(children)==3 else None})
        if kind=='CXXOperatorCallExpr':return self.node(native,'evaluate',expression=self.expression(native))
        self.fail(native,'unsupported statement '+str(kind))

    def body(self):
        return self.statement(self.definition['body'])


def validate_native_body(value, *, function, role):
    if role!='statement' or not function or 'native_lifecycle_definition' not in function:
        raise IRError('native lifecycle body needs its exact native supporting function')
    definition=function['native_lifecycle_definition']
    if (value['definition_id']!=definition['id'] or value['definition_fingerprint']!=definition['fingerprint']
            or len(function['parameters'])!=1 or function['result_type']!={'kind':'void'}):
        raise IRError('native lifecycle rule differs from sealed definition or receiver')
    expected=NativeBody(definition,function['parameters'][0]).body()
    if value['body']!=expected:
        raise IRError('native lifecycle translation differs from actual typed body rules')
