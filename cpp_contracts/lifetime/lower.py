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

    def occurrence_copy(self, value):
        value = copy.deepcopy(value)
        for node in walk_nodes(value):
            self.counter += 1
            node['id'] = self.entry['id'] + '/n' + str(self.counter)
        return value

    def record_cleanup(self, cursor, receiver):
        invocation = self.node(cursor, 'call', target=receiver['type']['destructor'],
            arguments=[self.occurrence_copy(receiver)],
            outcomes=['normal', 'exception', 'terminate', 'undefined', 'incomplete'], evaluation='pure-arguments')
        return self.node(cursor, 'destroy', receiver=self.occurrence_copy(receiver), invocation=invocation,
                         requires=['record-alive', 'destructor-not-already-started'])

    def record_initializer(self, cursor, receiver, *, parameter=False):
        from .results import prvalue_fact
        c = self.clang
        while c.kind(cursor) in {'UnexposedExpr', 'ParenExpr'}:
            children = [child for child in c.children(cursor) if c.kind(child) not in {'TypeRef', 'NamespaceRef'}]
            if len(children) != 1:
                self.fail(cursor, 'record prvalue wrapper needs one actual operand')
            cursor = children[0]
        if c.kind(cursor) != 'CallExpr' or self.type(c.getCursorType(cursor), cursor) != receiver['type']:
            self.fail(cursor, 'record initialization requires a same-type constructor or prvalue call')
        fact = prvalue_fact(self, cursor, parameter=parameter)
        target = c.getCursorReferenced(cursor)
        if c.kind(target) == 'CXXConstructor':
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
                         mode=mode, prvalue=fact)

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
        c = self.clang
        fields, destructor = [], None
        for child in c.children(declaration):
            kind = c.kind(child)
            if kind in {"CXXBaseSpecifier", "ClassTemplate"} or kind.endswith("Attr"):
                self.fail(child, "base subobjects/record attributes require partial-construction rules")
            if kind in {"CXXMethod", "CXXDestructor"} and c.CXXMethod_isVirtual(child):
                self.fail(child, "virtual dispatch requires an object-layout extension")
            if kind == "FieldDecl":
                self.default_member_initializer(child)
                field_type = self.type(c.getCursorType(child), child)
                if field_type["kind"] not in {"integer", "bool", "pointer", "record"}:
                    self.fail(child, "field type needs an explicit lifetime rule")
                fields.append({"name": c.string(c.getCursorSpelling(child)), "usr": c.string(c.getCursorUSR(child)), "type": field_type,
                               "source": self.source.extent(c, child)})
            if kind == "CXXDestructor":
                if c.CXXMethod_isDeleted(child):
                    self.fail(child, "deleted destructor cannot supply cleanup")
                destructor = canonical_identity(c, child, self.source)[0]
        if destructor is None:
            self.fail(cursor, "record needs an explicit first-party destructor body")
        return {"kind": "record", **identity, "fields": fields, "destructor": destructor}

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
        if kind in {"UnexposedExpr", "ParenExpr", "CXXStaticCastExpr"} and len(children) == 1:
            # This is an alias/category conversion, never a copy or new owner.
            return self.record_value(children[0])
        if kind == "DeclRefExpr":
            variable = self.variable(c.getCursorReferenced(cursor))
            if variable["id"] not in self.local_ids:
                self.fail(cursor, "external record storage has no checked lifetime")
            type_ = variable["type"].get("referent", variable["type"])
            return self.node(cursor, "record-reference", type_=type_, variable=variable["id"])
        if kind == "CXXThisExpr":
            if not hasattr(self, "self_variable"):
                self.fail(cursor, "this without a represented receiver")
            return self.node(cursor, "record-reference", type_=self.self_variable["type"]["referent"], variable=self.self_variable["id"])
        if kind == "MemberRefExpr":
            field = self.field(cursor)
            if field['type']['kind'] != 'record':
                self.fail(cursor, 'record alias must select an exact record subobject')
            descriptor = next(f for f in field['receiver']['type']['fields'] if f['name'] == field['name'])
            return self.node(cursor, 'subobject-reference', type_=field['type'], receiver=field['receiver'],
                             name=field['name'], field_usr=descriptor['usr'])
        if kind == 'CallExpr' and c.getCanonicalType(c.getCursorType(cursor)).kind == 105:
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

    def expression(self, cursor, place=False):
        c = self.clang
        kind = c.kind(cursor)
        canonical = c.getCanonicalType(c.getCursorType(cursor))
        if kind == "MemberRefExpr" and c.kind(c.getCursorReferenced(cursor)) == "FieldDecl":
            if canonical.kind == 105:
                return self.record_value(cursor)
            field = self.field(cursor)
            return field if place else self.node(cursor, "load", type_=field["type"], place=field, requires=["object-alive", "initialized"])
        if canonical.kind in {105, 103, 104} and kind != "CallExpr":
            return self.record_value(cursor)
        if kind == "CallExpr":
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
                return self.node(cursor,'call',type_=self.type(c.getCursorResultType(target),cursor),
                    target=canonical_identity(c,target,self.source)[0],arguments=arguments,
                    outcomes=['normal','exception','terminate','undefined','incomplete'],evaluation='pure-arguments')
            if target_kind in {"CXXMethod", "CXXDestructor"}:
                children = c.children(cursor)
                member = children[0] if children else None
                if member is None or c.kind(member) != "MemberRefExpr":
                    self.fail(cursor, "member call has no unique static receiver")
                bases = c.children(member)
                receiver = self.record_value(bases[0]) if bases else self.self_value(member)
                arguments = [receiver] + self.call_arguments(cursor,target,1)
                if len(arguments) > 2 and any(self.effectful(arg) for arg in arguments[1:]):
                    self.fail(cursor, "effectful member arguments require sequencing rules")
                call = self.node(cursor, "call", type_=self.type(c.getCursorResultType(target), cursor),
                                 target=canonical_identity(c, target, self.source)[0], arguments=arguments,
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
                return self.node(cursor,'call',type_=self.type(c.getCursorType(cursor),cursor),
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
        children = [ch for ch in c.children(cursor) if c.kind(ch) not in {"TypeRef", "NamespaceRef"}]
        if len(children) != 1 or c.kind(children[0]) != "CallExpr":
            # Native/CIndex wrappers may hide the prvalue's cleanup boundary.
            if len(children) != 1:
                self.fail(cursor, 'record declaration requires a unique initializer')
        constructor = children[0]
        target = c.getCursorReferenced(constructor)
        if c.kind(target) != 'CXXConstructor':
            receiver = self.node(cursor, 'record-reference', type_=variable['type'], variable=variable['id'])
            invocation = self.record_initializer(constructor, receiver)
            return self.node(cursor, 'construct', variable=variable, invocation=invocation,
                cleanup=self.record_cleanup(cursor, receiver), partial_construction='recursive-completed-subobjects')
        if c.CXXMethod_isDeleted(target):
            self.fail(cursor, 'deleted constructor cannot initialize a record')
        receiver = self.node(cursor, "record-reference", type_=variable["type"], variable=variable["id"])
        args = self.call_arguments(constructor,target,1)
        if len(args)>1 and any(self.effectful(arg) for arg in args):
            self.fail(cursor, "effectful constructor arguments require sequencing rules")
        invocation = self.node(constructor, "call", target=canonical_identity(c, target, self.source)[0], arguments=[receiver] + args,
                               outcomes=["normal", "exception", "terminate", "undefined", "incomplete"], evaluation="pure-arguments")
        # Use a distinct node occurrence for cleanup's receiver: IR node IDs are unique.
        cleanup_receiver = self.node(cursor, "record-reference", type_=variable["type"], variable=variable["id"])
        cleanup_call = self.node(cursor, "call", target=variable["type"]["destructor"], arguments=[cleanup_receiver],
                                outcomes=["normal", "exception", "terminate", "undefined", "incomplete"], evaluation="pure-arguments")
        cleanup = self.node(cursor, "destroy", receiver=self.node(cursor, "record-reference", type_=variable["type"], variable=variable["id"]),
                            invocation=cleanup_call, requires=["record-alive", "destructor-not-already-started"])
        return self.node(cursor, "construct", variable=variable, invocation=invocation, cleanup=cleanup,
                         partial_construction="recursive-completed-subobjects")

    def subobject(self, cursor, field):
        return self.node(cursor, 'subobject-reference', type_=field['type'], receiver=self.self_value(cursor),
                         name=field['name'], field_usr=field['usr'])

    def initialize_subobject(self, member, value, field):
        c = self.clang
        target = c.getCursorReferenced(value)
        if c.kind(value) != 'CallExpr' or c.kind(target) != 'CXXConstructor' or c.CXXMethod_isDefaulted(target):
            self.fail(value, 'subobject initialization needs an explicit source-resolved constructor')
        arguments = [self.expression(c.Cursor_getArgument(value, i)) for i in range(c.Cursor_getNumArguments(value))]
        if any(self.effectful(arg) for arg in arguments):
            self.fail(value, 'effectful subobject constructor arguments require sequencing rules')
        invocation = self.node(value, 'call', target=canonical_identity(c, target, self.source)[0],
            arguments=[self.subobject(member, field)] + arguments,
            outcomes=['normal', 'exception', 'terminate', 'undefined', 'incomplete'], evaluation='pure-arguments')
        return self.node(member, 'construct-subobject', receiver=self.subobject(member, field), invocation=invocation)

    def member_cleanup(self, declaration, field):
        invocation = self.node(declaration, 'call', target=field['type']['destructor'],
            arguments=[self.subobject(declaration, field)],
            outcomes=['normal', 'exception', 'terminate', 'undefined', 'incomplete'], evaluation='pure-arguments')
        cleanup = self.node(declaration, 'destroy', receiver=self.subobject(declaration, field), invocation=invocation,
                            requires=['record-alive', 'destructor-not-already-started'])
        return cleanup, {'cleanup_node_id':cleanup['id'], 'invocation_node_id':invocation['id'],
            'parent_function_id':self.entry['id'], 'field_usr':field['usr'], 'field_source':field['source']}

    def statement(self, cursor):
        c = self.clang
        before = self.temporary_count
        kind = c.kind(cursor)
        full_expression = kind in {'DeclStmt', 'ReturnStmt'} or bool(c.isExpression(cursor.kind))
        if full_expression:self.full_expression_depth += 1
        try:
            if kind == 'ReturnStmt' and self.result_type['kind'] == 'record':
                children = c.children(cursor)
                if len(children) != 1:
                    self.fail(cursor, 'record return needs one source prvalue')
                receiver = self.node(cursor, 'record-result', type_=self.result_type)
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

    def lower(self, cursor):
        c = self.clang
        kind = c.kind(cursor)
        if kind == "FunctionDecl":
            return super().lower(cursor)
        if kind not in {"CXXConstructor", "CXXDestructor", "CXXMethod"} or self.entry["template_context"] or self.entry["template_parameters"]:
            self.fail(cursor, "member/template requires a specialization rule")
        static = self.entry['qualifiers']['static']
        specification = self.entry["qualifiers"]["exception_specification"]
        literal_may_throw = specification == 5 and c.string(c.getTypeSpelling(c.getCursorType(cursor))).endswith(" noexcept(false)")
        record_type = None if static else self.record(c.getCursorType(c.getCursorSemanticParent(cursor)), cursor)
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
        parameters = [] if static else [self.self_variable]
        children = c.children(cursor)
        for child in children:
            if c.kind(child).endswith("Attr"):
                self.fail(child, "member attribute requires an explicit rule")
            if c.kind(child) == "ParmDecl":
                variable = self.variable(child)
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
            defining_fields = {c.string(c.getCursorSpelling(child)): child
                               for child in c.children(self.record_declaration(c.getCursorType(c.getCursorSemanticParent(cursor)), cursor))
                               if c.kind(child) == "FieldDecl"}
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
            declarations = {c.string(c.getCursorUSR(ch)):ch for ch in c.children(
                self.record_declaration(c.getCursorType(c.getCursorSemanticParent(cursor)), cursor)) if c.kind(ch) == 'FieldDecl'}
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
        return parameters, self.result_type, body
