"""Record lifetime rules layered on the shared Clang scalar lowerer.

No source-token statement parser or named RAII intrinsic is used. Constructors,
move constructors, destructors and member bodies are ordinary extracted callees.
"""

import ctypes as C
import copy

from cpp_contracts.inventory import canonical_identity
from cpp_contracts.contracts import canonical_record_identity
from cpp_contracts.inventory.clang import Cursor
from cpp_contracts.ir.extract import Lowerer
from cpp_contracts.ir.schema import walk_nodes


class LifetimeLowerer(Lowerer):
    @staticmethod
    def accepts_declaration(clang, cursor, entry):
        return (clang.kind(cursor) in {'CXXConstructor','CXXDestructor'}
                and bool(clang.CXXMethod_isDefaulted(cursor))
                and not bool(clang.CXXMethod_isDeleted(cursor)))

    def __init__(self, *arguments, **options):
        super().__init__(*arguments, **options)
        self.clang._bind("CXXMethod_isVirtual", C.c_uint, Cursor)
        self.clang._bind("Cursor_isBitField", C.c_uint, Cursor)
        for name in ('CXXConstructor_isCopyConstructor','CXXConstructor_isMoveConstructor','CXXConstructor_isDefaultConstructor'):
            self.clang._bind(name,C.c_uint,Cursor)
        self.record_stack = []
        self.temporary_count = 0
        self.full_expression_depth = 0
        self.nrvo_returns = []

    def trivial_copy(self, cursor, target, receiver):
        c=self.clang
        record=receiver['type'];fact=record.get('trivial_destruction')
        copy=bool(c.CXXConstructor_isCopyConstructor(target))
        move=bool(c.CXXConstructor_isMoveConstructor(target))
        if (not fact or not c.CXXMethod_isDefaulted(target) or c.CXXMethod_isDeleted(target)
                or not(copy or move) or not fact['trivial_copy' if copy else 'trivial_move']
                or c.Cursor_getNumArguments(cursor)!=1):
            self.fail(cursor,'implicit copy/move requires its actual defaulted flat trivial language rule')
        owner=canonical_record_identity(c,c.getCursorType(c.getCursorSemanticParent(target)),self.source)
        if owner['id']!=record['id']:
            self.fail(cursor,'selected trivial constructor differs from its exact record specialization')
        value=self.record_value(c.Cursor_getArgument(cursor,0))
        if value['type']!=record:self.fail(cursor,'trivial copy source differs from its destination type')
        return self.node(cursor,'trivial-copy',receiver=self.occurrence_copy(receiver),value=value,
            declaration={'target_id':canonical_identity(c,target,self.source)[0],
                'usr':c.string(c.getCursorUSR(target)),'owner_id':owner['id'],
                'source':self.source.extent(c,target),'kind':'copy' if copy else 'move',
                'defaulted':True,'deleted':False})

    def finish_nrvo(self, parameters, result_type, body, cursor):
        if not self.nrvo_returns:return parameters,result_type,body
        if len(self.nrvo_returns)!=1 or any(node['op']=='record-return'for node in walk_nodes(body)):
            self.fail(cursor,'NRVO currently requires one actual named-local return occurrence')
        variable,return_id=self.nrvo_returns[0]
        constructs=[node for node in walk_nodes(body)if node['op']=='construct'and node['variable']['id']==variable['id']]
        if len(constructs)!=1:self.fail(cursor,'NRVO candidate must have one actual automatic construction')
        return parameters,result_type,self.node(cursor,'nrvo-body',body=body,candidate=variable,return_node_id=return_id)

    def occurrence_copy(self, value):
        value = copy.deepcopy(value)
        for node in walk_nodes(value):
            self.counter += 1
            node['id'] = self.entry['id'] + '/n' + str(self.counter)
        return value

    def record_cleanup(self, cursor, receiver):
        invocation = self.node(cursor, 'call', target=receiver['type']['destructor'],
            arguments=[self.occurrence_copy(receiver)],
            outcomes=['normal', 'exception', 'terminate', 'undefined', 'incomplete'], evaluation='pure-arguments') if receiver['type']['destructor'] is not None else None
        return self.node(cursor, 'destroy', receiver=self.occurrence_copy(receiver), invocation=invocation,
                         requires=['record-alive', 'destructor-not-already-started'])

    def record_initializer(self, cursor, receiver, *, parameter=False):
        from .results import prvalue_fact
        c = self.clang
        while c.kind(cursor) in {'UnexposedExpr', 'ParenExpr', 'CXXFunctionalCastExpr'}:
            children = [child for child in c.children(cursor) if c.kind(child) not in {'TypeRef', 'NamespaceRef'}]
            if len(children) != 1:
                self.fail(cursor, 'record prvalue wrapper needs one actual operand')
            cursor = children[0]
        if c.kind(cursor)=='InitListExpr' and self.type(c.getCursorType(cursor),cursor)==receiver['type']:
            record=receiver['type']
            if (record['fields'] or not record.get('trivial_destruction',{}).get('aggregate')
                    or c.children(cursor)):
                self.fail(cursor,'aggregate initialization currently requires an authoritative empty aggregate')
            invocation=self.node(cursor,'aggregate-initialize',receiver=self.occurrence_copy(receiver))
            return self.node(cursor,'record-initializer',receiver=receiver,invocation=invocation,mode='aggregate',
                             prvalue=prvalue_fact(self,cursor,parameter=parameter))
        if c.kind(cursor) != 'CallExpr' or self.type(c.getCursorType(cursor), cursor) != receiver['type']:
            self.fail(cursor, 'record initialization requires a same-type constructor or prvalue call')
        target = c.getCursorReferenced(cursor)
        if c.kind(target) == 'CXXConstructor':
            if receiver['type']['destructor'] is None and c.CXXMethod_isDefaulted(target) and (
                    c.CXXConstructor_isCopyConstructor(target) or c.CXXConstructor_isMoveConstructor(target)):
                invocation=self.trivial_copy(cursor,target,receiver)
                return self.node(cursor,'record-initializer',receiver=receiver,invocation=invocation,
                    mode='trivial-copy',prvalue=prvalue_fact(self,cursor,parameter=parameter,copy=True))
            arguments = self.call_arguments(cursor,target,1)
            if len(arguments) > 1 and any(self.effectful(arg) for arg in arguments):
                self.fail(cursor, 'multiple effectful constructor arguments need sequencing alternatives')
            invocation = self.node(cursor, 'call', target=canonical_identity(c, target, self.source)[0],
                arguments=[self.occurrence_copy(receiver)] + arguments,
                outcomes=['normal', 'exception', 'terminate', 'undefined', 'incomplete'], evaluation='pure-arguments')
            mode = 'constructor'
        else:
            invocation = self.ordinary_call(cursor)
            if invocation['op'] != 'call' or invocation['type'] != receiver['type']:
                self.fail(cursor, 'record result must retain its ordinary canonical call')
            mode = 'prvalue-call'
        return self.node(cursor, 'record-initializer', receiver=receiver, invocation=invocation,
                         mode=mode, prvalue=prvalue_fact(self,cursor,parameter=parameter))

    def materialize_record(self, cursor):
        if not self.full_expression_depth:
            self.fail(cursor, 'record temporary needs an explicit full-expression boundary')
        self.temporary_count += 1
        type_ = self.type(self.clang.getCursorType(cursor), cursor)
        variable = {'id':self.entry['id'] + '/temporary/' + str(self.temporary_count),
                    'name':'temporary', 'type':type_, 'source':self.source.extent(self.clang, cursor)}
        receiver = self.node(cursor, 'record-reference', type_=type_, variable=variable['id'])
        initializer = self.record_initializer(cursor, receiver)
        return self.node(cursor, 'materialize-record', type_=type_, variable=variable,
                         initializer=initializer, cleanup=self.record_cleanup(cursor, receiver))

    def call_arguments(self, cursor, target, offset=0):
        c=self.clang
        definition=c.getCursorDefinition(target)
        if c.kind(definition) in {'InvalidFile','NoDeclFound'}:definition=target
        arguments=[]
        for index in range(c.Cursor_getNumArguments(cursor)):
            argument=c.Cursor_getArgument(cursor,index)
            formal=c.Cursor_getArgument(definition,index)
            if c.kind(formal)!='ParmDecl':self.fail(cursor,'callee parameter declaration is unavailable')
            type_=self.type(c.getCursorType(formal),formal)
            if type_['kind']=='record':
                if not self.full_expression_depth:self.fail(argument,'record parameter needs a full-expression boundary')
                self.temporary_count+=1
                variable={'id':self.entry['id']+'/argument/'+str(self.temporary_count),'name':'argument',
                          'type':type_,'source':self.source.extent(c,argument)}
                receiver=self.node(argument,'record-reference',type_=type_,variable=variable['id'])
                arguments.append(self.node(argument,'record-argument',type_=type_,variable=variable,
                    initializer=self.record_initializer(argument,receiver,parameter=True),
                    cleanup=self.record_cleanup(argument,receiver),parameter={
                        'function_id':canonical_identity(c,target,self.source)[0], 'index':index+offset,
                        'source':self.source.extent(c,formal)}))
            else:arguments.append(self.expression(argument))
        return arguments

    def record_declaration(self, type_, cursor):
        c = self.clang
        declaration = c.getTypeDeclaration(c.getCanonicalType(type_))
        definition = c.getCursorDefinition(declaration)
        if c.kind(definition) not in {"InvalidFile", "NoDeclFound"}:
            declaration = definition
        if c.kind(declaration) not in {"StructDecl", "ClassDecl"}:
            self.fail(cursor, "record specialization/union requires a lifetime extension")
        return declaration

    def default_member_initializer(self, field):
        c = self.clang
        if c.Cursor_isBitField(field):
            self.fail(field, "bit-field storage/arithmetic requires a dedicated rule")
        children = c.children(field)
        for child in children:
            if c.kind(child).endswith("Attr"):
                self.fail(child, "field attribute requires an explicit lifetime rule")
        values = [child for child in children if c.kind(child) not in {"TypeRef", "NamespaceRef", "TemplateRef"}]
        if len(values) > 1:
            self.fail(field, "field needs a unique original-AST default initializer")
        return values[0] if values else None

    def record(self, type_, cursor):
        declaration = self.record_declaration(type_, cursor)
        identity = canonical_record_identity(self.clang, self.clang.getCursorType(declaration), self.source)
        if identity['id'] in self.record_stack:
            self.fail(cursor, "recursive by-value record layout is unsupported")
        self.record_stack.append(identity['id'])
        try:
            return self.record_fields(declaration, cursor, identity)
        finally:
            self.record_stack.pop()

    def record_fields(self, declaration, cursor, identity):
        from .traits import fields as instantiated_fields, record_fact
        c = self.clang
        fields, destructor = [], None
        for child in c.children(declaration):
            kind = c.kind(child)
            if kind in {"C++ base class specifier", "ClassTemplate"} or (kind.endswith("Attr") and kind != "WarnUnusedResultAttr"):
                self.fail(child, "base subobjects/record attributes require partial-construction rules")
            if kind in {"CXXMethod", "CXXDestructor"} and c.CXXMethod_isVirtual(child):
                self.fail(child, "virtual dispatch requires an object-layout extension")
            if kind == "CXXDestructor":
                if c.CXXMethod_isDeleted(child):
                    self.fail(child, "deleted destructor cannot supply cleanup")
                destructor = canonical_identity(c, child, self.source)[0]
        for child in instantiated_fields(c,c.getCursorType(declaration)):
            from .boundary import declared_field
            if not hasattr(self,'entry_declared_fields'):self.entry_declared_fields={}
            self.entry_declared_fields[identity['id'],c.string(c.getCursorUSR(child))]=declared_field(c,child)
            self.default_member_initializer(child)
            field_type=self.type(c.getCursorType(child),child)
            if field_type['kind'] not in {'integer','bool','pointer','record'}:
                self.fail(child,'field type needs an explicit lifetime rule')
            fields.append({'name':c.string(c.getCursorSpelling(child)),'usr':c.string(c.getCursorUSR(child)),
                           'type':field_type,'source':self.source.extent(c,child)})
        result={"kind": "record", **identity, "fields": fields, "destructor": destructor}
        native=[d for d in self.native_lifecycle_definitions if d['owner']['id']==identity['id'] and d['owner']['usr']==identity['usr']]
        if len(native)>1:self.fail(cursor,'multiple native lifecycle definitions for concrete record')
        if native:
            if destructor is not None:self.fail(cursor,'native and CAPI destructor definitions overlap')
            result['destructor']=native[0]['id']
            return result
        if destructor is None:
            fact=record_fact(self,c.getCursorType(declaration),cursor)
            if not fact['trivial_destructor'] or any(field['type']['kind']=='record'for field in fields):
                self.fail(cursor,'implicit record cleanup needs an authoritative flat trivial destructor rule')
            result['trivial_destruction']=fact
        return result

    def lower_native(self, native_definition, *, owner_type):
        from .native import NativeBody
        record_type=self.record(owner_type,self.clang.getTypeDeclaration(owner_type))
        self.self_variable={'id':self.entry['id']+'/self','name':'self',
            'type':{'kind':'reference','referent':record_type,'category':'lvalue'},
            'source':native_definition['pattern']['source']}
        self.result_type={'kind':'void'}
        body=NativeBody(native_definition,self.self_variable).body()
        body={'id':self.entry['id']+'/native-body','op':'native-lifecycle-body',
            'source':body['source'],'type':{'kind':'void'},'body':body,
            'definition_id':native_definition['id'],
            'definition_fingerprint':native_definition['fingerprint']}
        from .traits import fields as instantiated_fields
        declarations={self.clang.string(self.clang.getCursorUSR(ch)):ch for ch in instantiated_fields(self.clang,owner_type)}
        cleanups,origins=[],[]
        for field in reversed(record_type['fields']):
            if field['type']['kind']=='record':
                cleanup,origin=self.member_cleanup(declarations[field['usr']],field)
                cleanups.append(cleanup);origins.append(origin)
        if cleanups:
            body=self.node(self.clang.getTypeDeclaration(owner_type),'destructor-body',
                body=body,cleanups=cleanups,cleanup_origins=origins)
        return [self.self_variable],self.result_type,body

    def type(self, type_, cursor):
        c = self.clang
        canonical = c.getCanonicalType(type_)
        if canonical.kind == 101 and c.getCanonicalType(c.getPointeeType(canonical)).kind == 2:
            if c.isVolatileQualifiedType(canonical):
                self.fail(cursor,'volatile pointer storage needs a memory-model rule')
            return {'kind':'pointer','bits':c.Type_getSizeOf(canonical)*8,'pointee':{'kind':'void'}}
        if canonical.kind == 105:
            if c.isVolatileQualifiedType(canonical):
                self.fail(cursor, "volatile record requires a memory-model extension")
            return self.record(canonical, cursor)
        if canonical.kind in {103, 104}:
            target = self.type(c.getPointeeType(canonical), cursor)
            if target["kind"] != "record":
                self.fail(cursor, "only record reference parameters are supported")
            return {"kind": "reference", "referent": target,
                    "category": "rvalue" if canonical.kind == 104 else "lvalue"}
        return super().type(type_, cursor)

    def record_value(self, cursor):
        c = self.clang
        children = [child for child in c.children(cursor) if c.kind(child) not in {"TypeRef", "NamespaceRef"}]
        kind = c.kind(cursor)
        if kind == 'UnaryOperator' and c.operator(cursor, 'Unary') == '*' and len(children) == 1 and c.kind(children[0]) == 'CXXThisExpr':
            result = self.record_value(children[0])
            if self.type(c.getCursorType(cursor), cursor) != result['type']:
                self.fail(cursor, 'this dereference differs from its exact receiver record')
            return self.node(cursor, 'record-reference', type_=result['type'], variable=result['variable'])
        if kind=='CXXStaticCastExpr' and len(children)!=1:
            from .results import record_cast_operand
            children=[record_cast_operand(self,cursor,children)]
        if kind in {"UnexposedExpr", "ParenExpr", "CXXStaticCastExpr"} and len(children) == 1:
            # This is an alias/category conversion, never a copy or new owner.
            result=self.record_value(children[0])
            target=self.type(c.getCursorType(cursor),cursor)
            if target.get('referent',target)!=result['type']:
                self.fail(cursor,'record category conversion changes its exact record type')
            return result
        if kind == "DeclRefExpr":
            variable = self.variable(c.getCursorReferenced(cursor))
            if variable["id"] not in self.local_ids:
                self.fail(cursor, "external record storage has no checked lifetime")
            type_ = variable["type"].get("referent", variable["type"])
            return self.node(cursor, "record-reference", type_=type_, variable=variable["id"])
        if kind == "CXXThisExpr":
            receiver = getattr(self, 'self_variable', None)
            if receiver is None:
                self.fail(cursor, "this without a represented receiver")
            pointer = c.getCanonicalType(c.getCursorType(cursor))
            if pointer.kind != 101 or c.getCanonicalType(c.getPointeeType(pointer)).kind != 105:
                self.fail(cursor, 'this requires its actual record pointer type')
            identity = canonical_record_identity(c, c.getPointeeType(pointer), self.source)
            record = receiver['type']['referent']
            if identity['id'] != record['id'] or identity['usr'] != record['usr']:
                self.fail(cursor, 'this pointer differs from its exact receiver record')
            return self.node(cursor, "record-reference", type_=record, variable=receiver["id"])
        if kind == "MemberRefExpr":
            field = self.field(cursor)
            if field['type']['kind'] != 'record':
                self.fail(cursor, 'record alias must select an exact record subobject')
            descriptor = next(f for f in field['receiver']['type']['fields'] if f['name'] == field['name'])
            return self.node(cursor, 'subobject-reference', type_=field['type'], receiver=field['receiver'],
                             name=field['name'], field_usr=descriptor['usr'])
        if kind=='CallExpr' and c.kind(c.getCursorReferenced(cursor))in{'FunctionDecl','FunctionTemplate'}:
            result=c.getCanonicalType(c.getCursorResultType(c.getCursorReferenced(cursor)))
            if result.kind in {103,104}:
                invocation=self.ordinary_call(cursor)
                return self.node(cursor,'record-alias-call',type_=invocation['type']['referent'],invocation=invocation)
        if kind in {'CallExpr','InitListExpr','CXXFunctionalCastExpr'} and c.getCanonicalType(c.getCursorType(cursor)).kind == 105:
            return self.materialize_record(cursor)
        self.fail(cursor, "record expression needs an explicit alias/lifetime rule: " + kind)

    def self_value(self, cursor):
        return self.node(cursor, "record-reference", type_=self.self_variable["type"]["referent"], variable=self.self_variable["id"])

    def field(self, cursor):
        c = self.clang
        target = c.getCursorReferenced(cursor)
        if c.kind(target) != "FieldDecl":
            self.fail(cursor, "member is not a data field")
        children = c.children(cursor)
        receiver = self.record_value(children[0]) if children else self.self_value(cursor)
        name = c.string(c.getCursorSpelling(target))
        fields = {field["name"]: field for field in receiver["type"]["fields"]}
        if name not in fields:
            self.fail(cursor, "field is absent from exact receiver record")
        return self.node(cursor, "field", type_=fields[name]["type"], receiver=receiver, name=name,
                         requires=["record-alive-or-under-construction-or-destruction"])

    def discarded_field_update(self, cursor):
        c = self.clang
        # Only the discarded forms have identical pre/post effects. A
        # direct implicit receiver has no operand effects to duplicate.
        children = c.children(cursor)
        if (not getattr(self, "self_variable", None) or len(children) != 1
                or c.kind(children[0]) != "MemberRefExpr" or c.children(children[0])):
            self.fail(cursor, "discarded update needs an implicit receiver field")
        member = children[0]
        declared = c.getCursorType(member)
        type_ = self.type(declared, member)
        if (type_["kind"] != "integer" or type_["signed"] or type_["bits"] not in {32, 64}
                or c.getCanonicalType(declared).kind not in {9, 10, 11}
                or c.isVolatileQualifiedType(declared)):
            self.fail(cursor, "discarded field update needs a nonvolatile unsigned int, long or long long")
        field = self.field(member)
        usr = c.string(c.getCursorUSR(c.getCursorReferenced(member)))
        if field["type"] != type_ or not any(
                f["name"] == field["name"] and f["usr"] == usr for f in field["receiver"]["type"]["fields"]):
            self.fail(cursor, "discarded update differs from its receiver declaration")
        operator = c.operator(cursor, "Unary")[0]
        value = self.node(cursor, "binary", type_=type_, operator=operator,
                          left=self.expression(member), right=self.node(cursor, "literal", type_=type_, value=1),
                          domain=self.domain(type_), requires=[], evaluation="pure-operands")
        assignment = self.node(cursor, "assign", type_=type_, place=field, value=value, operator="=",
                               domain=self.domain(type_), requires=[], evaluation="right-before-left")
        return self.node(cursor, "discard", place=None, expression=assignment)

    def discarded(self, cursor):
        c = self.clang
        kind = c.kind(cursor)
        if kind == "UnaryOperator" and c.operator(cursor, "Unary") in {"++", "--"}:
            return self.discarded_field_update(cursor)
        if kind in {'DeclRefExpr', 'UnexposedExpr'} and c.getCanonicalType(c.getCursorType(cursor)).kind in {103, 104, 105}:
            if kind == 'UnexposedExpr':
                children = [child for child in c.children(cursor)
                            if c.kind(child) not in {'TypeRef', 'TemplateRef', 'NamespaceRef'}]
                if len(children) != 1:
                    self.fail(cursor, 'discarded record wrapper needs one actual operand')
                return self.discarded(children[0])
            # Naming discarded record storage neither reads the object nor
            # performs a reference's lvalue-to-rvalue conversion.
            self.record_value(cursor)
            variable = self.variable(c.getCursorReferenced(cursor))
            return self.node(cursor, 'discard', place=self.node(cursor, 'variable',
                type_=variable['type'], variable=variable['id']), expression=None)
        if (c.kind(cursor) == 'MemberRefExpr'
                and c.kind(c.getCursorReferenced(cursor)) == 'FieldDecl'):
            # Type admission still rejects volatile fields. Evaluate the
            # receiver and field place, without reading the discarded value.
            type_ = self.type(c.getCursorType(cursor), cursor)
            if type_['kind'] in {'integer', 'bool', 'pointer', 'record'}:
                return self.node(cursor, 'discard', place=self.field(cursor), expression=None)
        return super().discarded(cursor)

    def expression(self, cursor, place=False):
        c = self.clang
        kind = c.kind(cursor)
        canonical = c.getCanonicalType(c.getCursorType(cursor))
        if kind == "CallExpr" and not place and getattr(self, "self_variable", None):
            update = self.self_variable["type"]["referent"].get("borrowed_update")
            if update and self.source.extent(c, cursor) == update["call_source"]:
                from .conversion_path import OPERATION
                return self.node(cursor, OPERATION, type_=self.type(c.getCursorType(cursor), cursor),
                                 variable=self.self_variable["id"], projection=update["fingerprint"])
        if kind == "CXXFunctionalCastExpr" and not place and getattr(self, "self_variable", None):
            view = self.self_variable["type"]["referent"].get("borrowed_getter", {})
            if "conversion" in view:
                from .conversion_path import OPERATION
                return self.node(cursor, OPERATION, type_=self.type(c.getCursorType(cursor), cursor),
                                 variable=self.self_variable["id"], projection=view["fingerprint"])
        if kind == 'CXXFunctionalCastExpr' and canonical.kind != 105:
            children=[child for child in c.children(cursor)
                      if c.kind(child) not in {'TypeRef','TemplateRef','NamespaceRef'}]
            if place or len(children)!=1:
                self.fail(cursor,'scalar functional cast needs one value operand')
            return self.convert(cursor,self.expression(children[0]),self.type(c.getCursorType(cursor),cursor))
        if kind == "MemberRefExpr" and c.kind(c.getCursorReferenced(cursor)) == "FieldDecl":
            if canonical.kind == 105:
                return self.record_value(cursor)
            field = self.field(cursor)
            return field if place else self.node(cursor, "load", type_=field["type"], place=field, requires=["object-alive", "initialized"])
        if canonical.kind in {105, 103, 104} and kind != "CallExpr":
            return self.record_value(cursor)
        if kind == "CallExpr":
            target=c.getCursorReferenced(cursor)
            if (c.kind(target)in{'FunctionDecl','FunctionTemplate'}
                    and c.getCanonicalType(c.getCursorResultType(target)).kind in{103,104}):
                return self.record_value(cursor)
            if canonical.kind == 105:
                return self.materialize_record(cursor)
            return self.ordinary_call(cursor)
        return super().expression(cursor, place)

    def ordinary_call(self, cursor):
        c = self.clang
        if c.kind(cursor) == 'CallExpr':
            target = c.getCursorReferenced(cursor)
            target_kind = c.kind(target)
            if target_kind == 'CXXMethod' and c.CXXMethod_isStatic(target):
                arguments = self.call_arguments(cursor,target)
                if len(arguments)>1 and any(self.effectful(arg) for arg in arguments):
                    self.fail(cursor, 'multiple effectful static-call arguments need sequencing alternatives')
                call = self.node(cursor,'call',type_=self.type(c.getCursorResultType(target),cursor),
                    target=canonical_identity(c,target,self.source)[0],arguments=arguments,
                    outcomes=['normal','exception','terminate','undefined','incomplete'],evaluation='pure-arguments')
                children = c.children(cursor)
                member = children[0] if children else None
                while member is not None and c.kind(member) in {'UnexposedExpr', 'ParenExpr'}:
                    wrapped = c.children(member)
                    if len(wrapped) != 1:
                        self.fail(cursor, 'static callee wrapper needs one actual operand')
                    member = wrapped[0]
                if member is None or c.kind(member) not in {'MemberRefExpr', 'DeclRefExpr'}:
                    self.fail(cursor, 'static call has no unique member or qualified declaration')
                bases = ([child for child in c.children(member)
                          if c.kind(child) not in {'TypeRef', 'TemplateRef', 'NamespaceRef'}]
                         if member is not None and c.kind(member) == 'MemberRefExpr' else [])
                if not bases:
                    return call
                if len(bases) != 1:
                    self.fail(cursor, 'static member access needs one actual object expression')
                receiver = self.discarded(bases[0])
                return self.node(cursor, 'binary', type_=call['type'], operator=',',
                    left=receiver, right=call, domain=self.domain(receiver['type']),
                    requires=[], evaluation='left-before-right')
            if target_kind in {"CXXMethod", "CXXDestructor", "CXXConversion"}:
                children = c.children(cursor)
                member = children[0] if children else None
                if member is None or c.kind(member) != "MemberRefExpr":
                    self.fail(cursor, "member call has no unique static receiver")
                bases = c.children(member)
                receiver = self.record_value(bases[0]) if bases else self.self_value(member)
                if target_kind=='CXXDestructor' and receiver['type']['destructor'] is None:
                    return self.record_cleanup(cursor,receiver)
                arguments = [receiver] + self.call_arguments(cursor,target,1)
                if len(arguments) > 2 and any(self.effectful(arg) for arg in arguments[1:]):
                    self.fail(cursor, "effectful member arguments require sequencing rules")
                target_id=canonical_identity(c,target,self.source)[0]
                if target_kind=='CXXDestructor' and receiver['type']['destructor'].startswith('native-lifecycle:'):
                    matches=[d for d in self.native_lifecycle_definitions if d['id']==receiver['type']['destructor']
                        and d['owner']['id']==receiver['type']['id'] and d['owner']['usr']==receiver['type']['usr']
                        and d['source_id']==target_id]
                    if len(matches)!=1:self.fail(cursor,'explicit destructor lacks exact native owner/source declaration join')
                    target_id=matches[0]['id']
                call = self.node(cursor, "call", type_=self.type(c.getCursorResultType(target), cursor),
                                 target=target_id, arguments=arguments,
                                 outcomes=["normal", "exception", "terminate", "undefined", "incomplete"], evaluation="pure-arguments")
                if target_kind == "CXXDestructor":
                    if receiver['op']=='materialize-record':
                        call['arguments'][0]=self.node(cursor,'record-reference',type_=receiver['type'],
                                                      variable=receiver['variable']['id'])
                        return self.node(cursor,'destroy',receiver=receiver,invocation=call,
                                         requires=['record-alive','destructor-not-already-started'])
                    return self.node(cursor, "destroy", receiver=self.record_value(bases[0]) if bases else self.self_value(member), invocation=call,
                                     requires=["record-alive", "destructor-not-already-started"])
                return call
            if target_kind == "CXXConstructor":
                self.fail(cursor, "record temporaries/copy elision require explicit temporary lifetime rules")
            if target_kind in {'FunctionDecl','FunctionTemplate'}:
                arguments=self.call_arguments(cursor,target)
                if len(arguments)>1 and any(self.effectful(arg) for arg in arguments):
                    self.fail(cursor,'multiple effectful call arguments require sequencing alternatives')
                return self.node(cursor,'call',type_=self.type(c.getCursorResultType(target),cursor),
                    target=canonical_identity(c,target,self.source)[0],arguments=arguments,
                    outcomes=['normal','exception','terminate','undefined','incomplete'],evaluation='pure-arguments')
        return super().expression(cursor)

    @staticmethod
    def effectful(expression):
        return any(n["op"] in {"destroy", "construct", "assign", "call", "allocate", "deallocate", "throw"} for n in walk_nodes(expression))

    def declaration(self, cursor):
        c = self.clang
        if c.getCanonicalType(c.getCursorType(cursor)).kind != 105:
            return super().declaration(cursor)
        if c.Cursor_getStorageClass(cursor) not in {0, 1} or c.getCursorTLSKind(cursor):
            self.fail(cursor, "record storage must be automatic")
        variable = self.variable(cursor)
        self.local_ids.add(variable["id"])
        children = [ch for ch in c.children(cursor) if c.kind(ch) not in {"TypeRef", "NamespaceRef", "TemplateRef"}]
        if len(children) != 1 or c.kind(children[0]) != "CallExpr":
            # Native/CIndex wrappers may hide the prvalue's cleanup boundary.
            if len(children) != 1:
                self.fail(cursor, 'record declaration requires a unique initializer')
        constructor = children[0]
        while c.kind(constructor) in {'UnexposedExpr','ParenExpr'}:
            operands=[child for child in c.children(constructor) if c.kind(child) not in {'TypeRef','NamespaceRef','TemplateRef'}]
            if len(operands)!=1:self.fail(constructor,'record initializer wrapper needs one actual operand')
            constructor=operands[0]
        target = c.getCursorReferenced(constructor)
        if c.kind(target) != 'CXXConstructor':
            receiver = self.node(cursor, 'record-reference', type_=variable['type'], variable=variable['id'])
            invocation = self.record_initializer(constructor, receiver)
            return self.node(cursor, 'construct', variable=variable, invocation=invocation,
                cleanup=self.record_cleanup(cursor, receiver), partial_construction='recursive-completed-subobjects')
        if variable['type']['destructor'] is None and c.CXXMethod_isDefaulted(target) and (
                c.CXXConstructor_isCopyConstructor(target) or c.CXXConstructor_isMoveConstructor(target)):
            receiver=self.node(cursor,'record-reference',type_=variable['type'],variable=variable['id'])
            return self.node(cursor,'construct',variable=variable,invocation=self.record_initializer(constructor,receiver),
                cleanup=self.record_cleanup(cursor,receiver),partial_construction='recursive-completed-subobjects')
        if c.CXXMethod_isDeleted(target):
            self.fail(cursor, 'deleted constructor cannot initialize a record')
        receiver = self.node(cursor, "record-reference", type_=variable["type"], variable=variable["id"])
        args = self.call_arguments(constructor,target,1)
        if len(args)>1 and any(self.effectful(arg) for arg in args):
            self.fail(cursor, "effectful constructor arguments require sequencing rules")
        invocation = self.node(constructor, "call", target=canonical_identity(c, target, self.source)[0], arguments=[receiver] + args,
                               outcomes=["normal", "exception", "terminate", "undefined", "incomplete"], evaluation="pure-arguments")
        # Use a distinct node occurrence for cleanup's receiver: IR node IDs are unique.
        cleanup = self.record_cleanup(cursor, receiver)
        return self.node(cursor, "construct", variable=variable, invocation=invocation, cleanup=cleanup,
                         partial_construction="recursive-completed-subobjects")

    def subobject(self, cursor, field):
        return self.node(cursor, 'subobject-reference', type_=field['type'], receiver=self.self_value(cursor),
                         name=field['name'], field_usr=field['usr'])

    def initialize_subobject(self, member, value, field):
        c = self.clang
        target = c.getCursorReferenced(value)
        if c.kind(value) != 'CallExpr' or c.kind(target) != 'CXXConstructor':
            self.fail(value, 'subobject initialization needs an explicit source-resolved constructor')
        if c.CXXMethod_isDefaulted(target):
            invocation=self.trivial_copy(value,target,self.subobject(member,field))
            return self.node(member,'construct-subobject',receiver=self.subobject(member,field),invocation=invocation)
        arguments = [self.expression(c.Cursor_getArgument(value, i)) for i in range(c.Cursor_getNumArguments(value))]
        if len(arguments)>1 and any(self.effectful(arg) for arg in arguments):
            self.fail(value, 'effectful subobject constructor arguments require sequencing rules')
        invocation = self.node(value, 'call', target=canonical_identity(c, target, self.source)[0],
            arguments=[self.subobject(member, field)] + arguments,
            outcomes=['normal', 'exception', 'terminate', 'undefined', 'incomplete'], evaluation='pure-arguments')
        return self.node(member, 'construct-subobject', receiver=self.subobject(member, field), invocation=invocation)

    def member_cleanup(self, declaration, field):
        invocation = self.node(declaration, 'call', target=field['type']['destructor'],
            arguments=[self.subobject(declaration, field)],
            outcomes=['normal', 'exception', 'terminate', 'undefined', 'incomplete'], evaluation='pure-arguments') if field['type']['destructor'] is not None else None
        cleanup = self.node(declaration, 'destroy', receiver=self.subobject(declaration, field), invocation=invocation,
                            requires=['record-alive', 'destructor-not-already-started'])
        return cleanup, {'cleanup_node_id':cleanup['id'], 'invocation_node_id':invocation['id'] if invocation else None,
            'parent_function_id':self.entry['id'], 'field_usr':field['usr'], 'field_source':field['source']}

    def statement(self, cursor):
        c = self.clang
        before = self.temporary_count
        kind = c.kind(cursor)
        full_expression = kind in {'DeclStmt', 'ReturnStmt'} or bool(c.isExpression(cursor.kind))
        if full_expression:self.full_expression_depth += 1
        try:
            if kind=='ReturnStmt' and self.result_type['kind']=='reference':
                children=c.children(cursor)
                if len(children)!=1:self.fail(cursor,'record reference return needs one actual operand')
                receiver=self.record_value(children[0])
                if (len(self.reference_parameters)!=1 or receiver['op']!='record-reference'
                        or receiver['variable']!=self.reference_parameters[0]['id']
                        or receiver['type']!=self.result_type['referent']):
                    self.fail(cursor,'record reference return must alias its sole actual reference parameter')
                result=self.node(cursor,'record-reference-return',receiver=receiver)
            elif kind == 'ReturnStmt' and self.result_type['kind'] == 'record':
                children = c.children(cursor)
                if len(children) != 1:
                    self.fail(cursor, 'record return needs one source prvalue')
                receiver = self.node(cursor, 'record-result', type_=self.result_type)
                operand=children[0]
                while c.kind(operand)in{'UnexposedExpr','ParenExpr'}and len(c.children(operand))==1:
                    operand=c.children(operand)[0]
                target=c.getCursorReferenced(operand)
                named=None
                if (c.kind(operand)=='CallExpr' and c.kind(target)=='CXXConstructor'
                        and c.Cursor_getNumArguments(operand)==1):
                    argument=c.Cursor_getArgument(operand,0)
                    while c.kind(argument)in{'UnexposedExpr','ParenExpr','CXXStaticCastExpr'}and len(c.children(argument))==1:
                        argument=c.children(argument)[0]
                    declaration=c.getCursorReferenced(argument)
                    if c.kind(argument)=='DeclRefExpr' and c.kind(declaration)=='VarDecl':named=declaration
                if named is not None and self.result_type.get('trivial_destruction'):
                    if (c.Cursor_getStorageClass(named)not in{0,1} or c.getCursorTLSKind(named)
                            or c.isVolatileQualifiedType(c.getCursorType(named))):
                        self.fail(named,'NRVO candidate must be a nonvolatile automatic local')
                    variable=self.variable(named)
                    if variable['id']not in self.local_ids or variable['type']!=self.result_type:
                        self.fail(named,'NRVO candidate differs from the actual same-type local')
                    result=self.node(cursor,'nrvo-return',candidate=variable['id'],
                        copy=self.trivial_copy(operand,target,receiver),cleanup=self.record_cleanup(cursor,receiver))
                    self.nrvo_returns.append((variable,result['id']))
                else:
                    result = self.node(cursor, 'record-return', initializer=self.record_initializer(children[0], receiver),
                                       cleanup=self.record_cleanup(cursor, receiver))
            else:
                result = super().statement(cursor)
        finally:
            if full_expression:self.full_expression_depth -= 1
        if isinstance(result, dict) and result["op"] == "scope":
            result["cleanup"] = {"order": "reverse-completed-declarations", "on": ["fallthrough", "return", "break", "continue", "exception"],
                                 "transition": "invoke-destructor-then-end-lifetime", "partial": "completed-records-only"}
        # A declaration initializer, return operand or discarded value is a
        # full-expression. Lexical declarations remain owned by their scope;
        # only materialized temporaries use this separate cleanup boundary.
        if self.temporary_count != before and (kind in {'DeclStmt', 'ReturnStmt'} or
                (isinstance(result, dict) and result.get('op') == 'evaluate')):
            result = self.node(cursor, 'full-expression', body=result)
        return result

    def substatement(self, cursor):
        result = super().substatement(cursor)
        if isinstance(result, dict) and result["op"] == "scope":
            result["cleanup"] = {"order": "reverse-completed-declarations", "on": ["fallthrough", "return", "break", "continue", "exception"],
                                 "transition": "invoke-destructor-then-end-lifetime", "partial": "completed-records-only"}
        return result

    def member_formals(self, cursor, children):
        """Read genuine CAPI formals, including implicit ones omitted by visitChildren."""
        c = self.clang

        def key(value):
            canonical = c.getCanonicalCursor(value)
            return (canonical.kind, canonical.xdata, *canonical.data)

        count = c.Cursor_getNumArguments(cursor)
        if count < 0:
            self.fail(cursor, 'member parameter declarations are unavailable')
        parameters = [c.Cursor_getArgument(cursor, index) for index in range(count)]
        owner = key(cursor)
        if (any(c.kind(parameter) != 'ParmDecl' or key(c.getCursorSemanticParent(parameter)) != owner
                for parameter in parameters) or len({key(parameter) for parameter in parameters}) != count):
            self.fail(cursor, 'member parameters need distinct actual owned declarations')
        actual = {key(parameter) for parameter in parameters}
        if any(key(child) not in actual for child in children if c.kind(child) == 'ParmDecl'):
            self.fail(cursor, 'member child and argument parameter declarations differ')
        return parameters

    def lower(self, cursor):
        c = self.clang
        kind = c.kind(cursor)
        selected=self.entry.get('selected_definition')
        concrete_selected=(selected and selected['selected_usr']==c.string(c.getCursorUSR(cursor)))
        if kind=='FunctionDecl':
            result=self.type(c.getCursorResultType(cursor),cursor)
            if result['kind']!='reference':
                is_template_spec = (
                    bool(self.entry['template_context'] or self.entry['template_parameters'])
                    or c.kind(c.getSpecializedCursorTemplate(cursor)) == 'FunctionTemplate'
                )
                if is_template_spec and concrete_selected:
                    spec = self.entry['qualifiers']['exception_specification']
                    raw_sig = c.string(c.getTypeSpelling(c.getCursorType(cursor)))
                    canonical_sig = c.string(c.getTypeSpelling(c.getCanonicalType(c.getCursorType(cursor))))
                    literal_noexcept = spec == 5 and (
                        raw_sig.endswith(" noexcept(false)")
                        or raw_sig.endswith(" noexcept(true)")
                        or canonical_sig.endswith(" noexcept"))
                    if spec not in {0, 1, 4, 9} and not literal_noexcept:
                        self.fail(cursor, "computed/dynamic exception specification requires an extension")
                    if c.isFunctionTypeVariadic(c.getCursorType(cursor)):
                        self.fail(cursor, "variadic function template requires an ABI extension")
                    self.result_type = result
                    self.local_ids = set()
                    parameters = []
                    for child in c.children(cursor):
                        if c.kind(child).endswith("Attr"):
                            self.fail(child, "function attribute requires an explicit semantic rule")
                        if c.kind(child) == "ParmDecl":
                            variable = self.variable(child)
                            self.local_ids.add(variable["id"])
                            parameters.append(variable)
                    bodies = [child for child in c.children(cursor) if c.kind(child) == "CompoundStmt"]
                    if len(bodies) != 1:
                        self.fail(cursor, "no unique source function template body")
                    body = self.statement(bodies[0])
                    parameters, result, body = self.finish_nrvo(parameters, result, body, cursor)
                    from .templates import OPERATION as TEMPLATE_SPEC, capture_specialization_receipt
                    receipt = capture_specialization_receipt(c, self.tu, self.source, cursor)
                    if body["op"] == "nrvo-body":
                        body["body"] = self.node(cursor, TEMPLATE_SPEC, body=body["body"], receipt=receipt)
                    else:
                        body = self.node(cursor, TEMPLATE_SPEC, body=body, receipt=receipt)
                    from .boundary import wrap
                    return wrap(self, cursor, (parameters, result, body))
                spec = self.entry['qualifiers']['exception_specification']
                raw_sig = c.string(c.getTypeSpelling(c.getCursorType(cursor)))
                canonical_sig = c.string(c.getTypeSpelling(c.getCanonicalType(c.getCursorType(cursor))))
                if (not (self.entry['template_context'] or self.entry['template_parameters'])
                        and spec == 5 and (raw_sig.endswith(" noexcept(true)") or raw_sig.endswith(" noexcept(false)")
                                           or canonical_sig.endswith(" noexcept"))):
                    if c.isFunctionTypeVariadic(c.getCursorType(cursor)):
                        self.fail(cursor, "variadic function requires an ABI extension")
                    self.result_type = result
                    self.local_ids = set()
                    parameters = []
                    for child in c.children(cursor):
                        if c.kind(child).endswith("Attr"):
                            self.fail(child, "function attribute requires an explicit semantic rule")
                        if c.kind(child) == "ParmDecl":
                            variable = self.variable(child)
                            self.local_ids.add(variable["id"])
                            parameters.append(variable)
                    bodies = [child for child in c.children(cursor) if c.kind(child) == "CompoundStmt"]
                    if len(bodies) != 1:
                        self.fail(cursor, "no unique source function body")
                    body = self.statement(bodies[0])
                    from .boundary import wrap
                    return wrap(self, cursor, self.finish_nrvo(parameters, result, body, cursor))
                from .boundary import wrap
                return wrap(self,cursor,self.finish_nrvo(*super().lower(cursor),cursor))
            if (self.entry['template_context']or self.entry['template_parameters'])and not concrete_selected:
                self.fail(cursor,'reference-result template needs an exact selected concrete definition')
            if self.entry['qualifiers']['exception_specification']not in{0,1,4,9}:
                self.fail(cursor,'reference helper exception specification requires a rule')
            if c.isFunctionTypeVariadic(c.getCursorType(cursor)):
                self.fail(cursor,'variadic reference helper requires an ABI rule')
            self.result_type=result;self.local_ids=set();parameters=[]
            children=c.children(cursor)
            for child in children:
                child_kind=c.kind(child)
                if child_kind.endswith('Attr')or child_kind.startswith('attribute('):
                    # These affect diagnostics/inlining, not abstract execution.
                    if not(child_kind=='attribute(warn_unused_result)'or
                            (child_kind=='UnexposedAttr'and c.token_spellings(child)==['__gnu__','::','__always_inline__'])):
                        self.fail(child,'reference helper attribute requires an explicit rule')
                if child_kind=='ParmDecl':
                    variable=self.variable(child);self.local_ids.add(variable['id']);parameters.append(variable)
            if (len(parameters)!=1 or parameters[0]['type'].get('kind')!='reference'
                    or parameters[0]['type']['referent']!=result['referent']):
                self.fail(cursor,'reference helper needs one same-record reference parameter')
            self.reference_parameters=parameters
            bodies=[child for child in children if c.kind(child)=='CompoundStmt']
            if len(bodies)!=1:self.fail(cursor,'reference helper requires its actual unique source body')
            from .boundary import wrap
            return wrap(self,cursor,(parameters,result,self.statement(bodies[0])))
        if kind not in {"CXXConstructor", "CXXDestructor", "CXXMethod", "CXXConversion"} or ((self.entry["template_context"] or self.entry["template_parameters"]) and not concrete_selected):
            self.fail(cursor, "member/template requires a specialization rule")
        static = self.entry['qualifiers']['static']
        specification = self.entry["qualifiers"]["exception_specification"]
        raw_spelling = c.string(c.getTypeSpelling(c.getCursorType(cursor)))
        type_spelling = c.string(c.getTypeSpelling(c.getCanonicalType(c.getCursorType(cursor))))
        literal_may_throw = specification == 5 and (
            raw_spelling.endswith(" noexcept(false)") or raw_spelling.endswith(" noexcept(true)")
            or type_spelling.endswith(" noexcept"))
        from .projected_getter import project
        record_type = None if static else project(self, cursor)
        if not static and record_type is None:
            record_type = self.record(c.getCursorType(c.getCursorSemanticParent(cursor)), cursor)
        scalar_defaulted = (not static and bool(c.CXXMethod_isDefaulted(cursor))
            and not any(field['type']['kind']=='record' for field in record_type['fields'])
            and (kind=='CXXDestructor' or (kind=='CXXConstructor' and
                (c.CXXConstructor_isCopyConstructor(cursor) or c.CXXConstructor_isMoveConstructor(cursor)))))
        if specification not in {0, 1, 4, 9} and not literal_may_throw and not scalar_defaulted:
            self.fail(cursor, "computed/dynamic exception specification requires an extension")
        self.self_variable = None if static else {"id": self.entry["id"] + "/self", "name": "self",
                              "type": {"kind": "reference", "referent": record_type, "category": "lvalue"},
                              "source": self.source.extent(c, cursor)}
        self.local_ids = set() if static else {self.self_variable["id"]}
        self.result_type = {"kind": "void"} if kind in {"CXXConstructor", "CXXDestructor"} else self.type(c.getCursorResultType(cursor), cursor)
        if self.result_type['kind']=='reference':
            self.fail(cursor,'member reference results need an explicit receiver alias rule')
        parameters = [] if static else [self.self_variable]
        children = c.children(cursor)
        for child in children:
            if c.kind(child).endswith("Attr"):
                self.fail(child, "member attribute requires an explicit rule")
        for formal in self.member_formals(cursor, children):
            variable = self.variable(formal)
            self.local_ids.add(variable["id"])
            parameters.append(variable)
        bodies = [child for child in children if c.kind(child) == "CompoundStmt"]
        defaulted = bool(c.CXXMethod_isDefaulted(cursor))
        special_rule = None
        if defaulted and kind in {'CXXConstructor','CXXDestructor'} and not c.CXXMethod_isDeleted(cursor):
            if kind=='CXXDestructor':special_rule='defaulted-member-destructor'
            elif c.CXXConstructor_isCopyConstructor(cursor):special_rule='defaulted-scalar-copy'
            elif c.CXXConstructor_isMoveConstructor(cursor):special_rule='defaulted-scalar-move'
            elif c.CXXConstructor_isDefaultConstructor(cursor):special_rule='defaulted-default-constructor'
            if special_rule is None:self.fail(cursor,'defaulted special member needs an explicit language rule')
            body = self.node(cursor,'scope',statements=[],cleanup={'order':'reverse-completed-declarations',
                'on':['fallthrough','return','break','continue','exception'],
                'transition':'invoke-destructor-then-end-lifetime','partial':'completed-records-only'})
        elif len(bodies) != 1:
            self.fail(cursor, "member needs one explicit source body")
        else:
            body = self.statement(bodies[0])
        if special_rule in {'defaulted-scalar-copy','defaulted-scalar-move'}:
            if len(parameters)!=2 or parameters[1]['type'].get('kind')!='reference' or parameters[1]['type']['referent']!=record_type:
                self.fail(cursor,'defaulted copy/move needs its actual same-record reference parameter')
            if any(field['type']['kind']=='record' for field in record_type['fields']):
                self.fail(cursor,'defaulted subobject copy/move needs authoritative selected child constructors')
            for field in record_type['fields']:
                destination=self.node(cursor,'field',type_=field['type'],receiver=self.self_value(cursor),name=field['name'],
                    requires=['record-alive-or-under-construction-or-destruction'])
                other=self.node(cursor,'record-reference',type_=record_type,variable=parameters[1]['id'])
                source=self.node(cursor,'field',type_=field['type'],receiver=other,name=field['name'],
                    requires=['record-alive-or-under-construction-or-destruction'])
                value=self.node(cursor,'load',type_=field['type'],place=source,requires=['object-alive','initialized'])
                body['statements'].append(self.node(cursor,'initialize-field',field=destination,value=value))
        elif kind == "CXXConstructor":
            initializers = [child for child in children if c.kind(child) not in {"ParmDecl", "TypeRef", "CompoundStmt", "NamespaceRef"}]
            assignments = {}
            while initializers:
                member = initializers.pop(0)
                if c.kind(member) != "MemberRef" or not initializers:
                    self.fail(member, "delegating/base/implicit initialization needs partial-construction rules")
                value = initializers.pop(0)
                name = c.string(c.getCursorSpelling(member))
                if name in assignments:
                    self.fail(member, "duplicate member initializer")
                field = self.field(member)
                descriptor = next(f for f in record_type['fields'] if f['name'] == name)
                assignments[name] = (self.initialize_subobject(member, value, descriptor) if field['type']['kind'] == 'record'
                    else self.node(member, "initialize-field", field=field,
                                   value=self.convert(value, self.expression(value), field["type"])))
            # C++ initializes fields in declaration order, regardless of spelling order.
            prefix = []
            from .traits import fields as instantiated_fields
            defining_fields = {c.string(c.getCursorSpelling(child)): child for child in
                instantiated_fields(c,c.getCursorType(c.getCursorSemanticParent(cursor)))}
            for field in record_type["fields"]:
                if field["name"] in assignments:
                    prefix.append(assignments[field["name"]])
                else:
                    defining_field = defining_fields[field["name"]]
                    if field['type']['kind'] == 'record':
                        self.fail(defining_field, 'default subobject construction needs an explicit source-resolved constructor')
                    default = self.default_member_initializer(defining_field)
                    if default is not None:
                        field_node = self.node(defining_field, "field", type_=field["type"], receiver=self.self_value(defining_field),
                                               name=field["name"], requires=["record-alive-or-under-construction-or-destruction"])
                        prefix.append(self.node(defining_field, "initialize-field", field=field_node,
                                                value=self.convert(default, self.expression(default), field["type"])))
                        continue
                    if field["type"].get("cpp") in {"unsigned char", "char"} and not field["type"].get("signed"):
                        self.fail(cursor, "uninitialized-friendly record byte requires an extension")
                    field_node = self.node(cursor, "field", type_=field["type"], receiver=self.self_value(cursor), name=field["name"], requires=["record-alive-or-under-construction-or-destruction"])
                    prefix.append(self.node(cursor, "initialize-field", field=field_node, value=None))
            body["statements"] = prefix + body["statements"]
        if kind in {'CXXConstructor', 'CXXDestructor'} and any(f['type']['kind'] == 'record' for f in record_type['fields']):
            from .traits import fields as instantiated_fields
            declarations = {c.string(c.getCursorUSR(ch)):ch for ch in
                instantiated_fields(c,c.getCursorType(c.getCursorSemanticParent(cursor)))}
            cleanups, origins = [], []
            for field in reversed(record_type['fields']):
                if field['type']['kind'] == 'record':
                    cleanup, origin = self.member_cleanup(declarations[field['usr']], field)
                    cleanups.append(cleanup); origins.append(origin)
            body = self.node(cursor, 'constructor-body' if kind == 'CXXConstructor' else 'destructor-body',
                             body=body, cleanups=cleanups, cleanup_origins=origins)
        if special_rule:
            body=self.node(cursor,'defaulted-body',body=body,declaration={'id':self.entry['id'],
                'usr':c.string(c.getCursorUSR(cursor)),'kind':kind,'source':self.source.extent(c,cursor),
                'defaulted':True,'deleted':False,'rule':special_rule})
        from .boundary import wrap
        return wrap(self,cursor,self.finish_nrvo(parameters, self.result_type, body, cursor))
