"""Original-AST interpretation of explicit flat-record construction and RAII.

Only original Clang observations are used here. Canonical IR/storage joins are
performed later, after the independent source program is complete.
"""
from .closure import AstClosure
from .generate import Unsupported, position
from .state import action, followed, number, read, save, same, source_type, term


class AstRecords(AstClosure):
    constructing, alive, destroying, dead = 11, 12, 13, 14

    def record_type(self, raw):
        definition = self.record_definitions.get(raw.get("record", {}).get("id"))
        if raw["volatile"] or definition is None or definition["kind"] not in {"StructDecl", "ClassDecl"}:
            raise Unsupported("source record has no original nonvolatile class definition")
        if any(node["kind"] != "CXXAccessSpecifier" for node in definition["other_declarations"]):
            raise Unsupported("source base/subobject/template/attribute needs another record rule")
        if any(member["virtual"] for member in definition["members"]):
            raise Unsupported("source virtual dispatch needs an object-layout rule")
        destructors = [member for member in definition["members"] if member["kind"] == "CXXDestructor"]
        if len(destructors) != 1 or destructors[0]["defaulted"] or destructors[0]["deleted"]:
            raise Unsupported("source record needs a unique explicit destructor")
        fields = []
        for field in definition["fields"]:
            if field.get("bit_field") or any(child["kind"].endswith("Attr") for child in field["children"]):
                raise Unsupported("source field bit layout/attribute needs another rule")
            fields.append({"name": field["declaration_name"], "type": source_type(field["type"]), "source": field["source"]})
        if len({field["name"] for field in fields}) != len(fields):
            raise Unsupported("source anonymous/duplicate fields need another rule")
        return {"kind": "record", **{key: definition[key] for key in ("id", "usr", "cpp")},
                "fields": fields, "destructor": destructors[0]["target_id"]}

    def object(self, node, kind, **extra):
        if node["type"]["clang_kind"] != 105:
            return super().object(node, kind, **extra)
        type_ = self.record_type(node["type"])
        binding = {"address": self.fresh_address(), "kind": "record", "source": node["source"],
                   "type": type_, "call_context": self.context(), "fields": {}, **extra}
        self.objects.append(binding)
        for field in self.record_definitions[type_["id"]]["fields"]:
            value = {"address": self.fresh_address(), "kind": "field", "source": field["source"],
                     "type": source_type(field["type"]), "call_context": self.context(),
                     "record": binding["address"], "field_usr": field["declaration_usr"],
                     "field_name": field["declaration_name"], "declaration": field["declaration"]}
            binding["fields"][field["declaration_usr"]] = value
            self.objects.append(value)
        return binding

    @staticmethod
    def callable_kind(kind, receiver):
        return (kind == "FunctionDecl" and receiver is None or receiver is not None
                and kind in {"CXXConstructor", "CXXDestructor", "CXXMethod"})

    def bind_record_parameter(self, parameter, binding):
        raw = parameter["type"]
        if raw["clang_kind"] not in {103, 104} or self.record_type(raw["referent"]) != binding["type"]:
            raise Unsupported("source alias argument differs from original record reference parameter")
        self.bind(parameter, binding)

    def callable_prefix(self, observation, extras, receiver):
        kind = observation["tree"]["kind"]
        if receiver is None:
            return super().callable_prefix(observation, extras, receiver)
        if observation["record_owner"] != receiver["type"]["id"]:
            raise Unsupported("source member canonical owner differs from receiver")
        member = next((member for member in self.record_definitions[observation["record_owner"]]["members"]
                       if member["target_id"] == observation["target_id"]), None)
        if member is None or member["defaulted"] or member["deleted"] or member["virtual"]:
            raise Unsupported("source member has no explicit statically dispatched body")
        extras = [node for node in extras if node["kind"] not in {"TypeRef", "NamespaceRef"}]
        if kind != "CXXConstructor":
            if extras:
                raise Unsupported("source member attribute needs another rule")
            return action("nothing")
        initializers = {}
        for offset in range(0, len(extras), 2):
            member_node = extras[offset]
            if offset + 1 >= len(extras) or member_node["kind"] != "MemberRef":
                raise Unsupported("source base/delegating/hidden constructor initializer needs another rule")
            key = member_node["declaration_usr"]
            if key in initializers or key not in receiver["fields"]:
                raise Unsupported("source constructor member initializer is not a unique original field")
            initializers[key] = extras[offset + 1]
        statements = []
        # The original FieldDecl order, not the initializer spelling order.
        for field in self.record_definitions[receiver["type"]["id"]]["fields"]:
            key, binding = field["declaration_usr"], receiver["fields"][field["declaration_usr"]]
            default = [node for node in field["children"] if node["kind"] not in {"TypeRef", "NamespaceRef"}]
            if key in initializers:
                initializer = initializers[key]
            elif len(default) == 1:
                initializer = default[0]
            else:
                raise Unsupported("source field needs an explicit or original default initializer")
            pre, value = self.expression(initializer)
            value = self.convert(value, initializer["type"], field["type"])
            statements.append(followed(self.record_access(receiver), pre, save(binding["address"], value),
                save(binding["address"] + 1, number(1)), save(binding["address"] + 2, number(1))))
        return followed(*statements)

    def record_value(self, node):
        children = [child for child in node["children"] if child["kind"] not in {"TypeRef", "NamespaceRef"}]
        if node["kind"] in {"UnexposedExpr", "ParenExpr", "CXXStaticCastExpr", "CStyleCastExpr"} and len(children) == 1:
            return self.record_value(children[0])
        if node["kind"] == "CXXThisExpr" and not children:
            binding = self.receiver
        elif node["kind"] == "DeclRefExpr" and not children:
            binding = self.environment.get(position(node["declaration"]))
        else:
            raise Unsupported("source record expression needs another alias rule")
        if binding is None or binding["type"]["kind"] != "record":
            raise Unsupported("source record reference has no original bound object")
        return binding

    def record_access(self, binding):
        address = binding["address"]
        phases = term("disjunction", same(read(address), number(self.constructing)),
                      term("disjunction", same(read(address), number(self.alive)), same(read(address), number(self.destroying))))
        return action("defined_when", term("conjunction", phases, read(address + 3)))

    def place(self, node):
        if node["kind"] != "MemberRefExpr" or node.get("declaration_kind") != "FieldDecl":
            return super().place(node)
        if len(node["children"]) > 1:
            raise Unsupported("source member receiver shape is ambiguous")
        receiver = self.record_value(node["children"][0]) if node["children"] else self.receiver
        if receiver is None:
            raise Unsupported("source implicit receiver is absent")
        field = receiver["fields"].get(node["declaration_usr"])
        if field is None or field["declaration"] != node["declaration"]:
            raise Unsupported("source field canonical declaration does not belong to actual receiver")
        return self.record_access(receiver), number(field["address"])

    def call(self, node, receiver=None):
        identity = node.get("callee")
        if identity not in self.definitions or node.get("arguments") is None:
            raise Unsupported("source call lacks independently captured canonical definition/arguments")
        if any(not self.pure_argument(argument) for argument in node["arguments"]):
            raise Unsupported("source member/constructor argument effects need permitted-order rules")
        prefix, arguments = [], []
        for argument in node["arguments"]:
            if argument["type"]["clang_kind"] in {103, 104, 105}:
                binding = self.record_value(argument)
                prefix.append(self.record_access(binding))
                arguments.append(binding)
            else:
                pre, value = self.expression(argument)
                temporary = self.fresh_address()
                prefix.extend([pre, save(temporary, value)])
                arguments.append(read(temporary))
        destination = self.fresh_address()
        body = self.function(self.definitions[identity], arguments, node["source"], receiver)
        return followed(*prefix, action("call_function", body, destination)), read(destination)

    def destroy(self, binding, site):
        identity = binding["type"]["destructor"]
        if identity not in self.definitions:
            raise Unsupported("source destructor lacks its original explicit body")
        body = self.function(self.definitions[identity], [], site, binding)
        invocation = action("call_function", body, self.fresh_address())
        end_fields = followed(*(save(field["address"] + 1, number(0)) for field in reversed(list(binding["fields"].values()))),
                              save(binding["address"], number(self.dead)))
        return followed(self.record_access(binding), action("defined_when", same(read(binding["address"]), number(self.alive))),
                        save(binding["address"], number(self.destroying)), action("finally_do", invocation, end_fields))

    def end(self, binding):
        if binding["type"]["kind"] != "record":
            return super().end(binding)
        cleanup = self.destroy(binding, binding["source"])
        release = followed(*(save(field["address"] + 3, number(0)) for field in binding["fields"].values()),
                           save(binding["address"] + 3, number(0)))
        return action("choose_action", same(read(binding["address"]), number(self.alive)),
                      action("finally_do", cleanup, release), action("nothing"))

    def expression(self, node):
        if node["kind"] == "MemberRefExpr" and node.get("declaration_kind") == "FieldDecl":
            pre, pointer = self.place(node)
            return followed(pre, self.access(pointer)), read(pointer)
        if node["kind"] == "CallExpr" and node.get("callee_kind") in {"CXXMethod", "CXXDestructor"}:
            members = [child for child in node["children"] if child["kind"] == "MemberRefExpr"]
            if len(members) != 1 or len(members[0]["children"]) > 1:
                raise Unsupported("source member call lacks a unique original receiver")
            receiver = self.record_value(members[0]["children"][0]) if members[0]["children"] else self.receiver
            if node["callee_kind"] == "CXXDestructor":
                if node["callee"] != receiver["type"]["destructor"] or node["arguments"]:
                    raise Unsupported("source explicit destructor canonical target differs")
                return self.destroy(receiver, node["source"]), number(0)
            pre, value = self.call(node, receiver)
            return followed(self.record_access(receiver), pre), value
        if node["kind"] == "CallExpr" and any(argument["type"]["clang_kind"] in {103, 104, 105}
                for argument in (node.get("arguments") or [])):
            return self.call(node)
        return super().expression(node)

    def statement(self, node):
        if node["kind"] == "CompoundStmt":
            enclosing, self.active = self.active, []
            body = followed(*(self.statement(child) for child in node["children"]))
            cleanup = action("nothing")
            for binding in reversed(self.active):
                # An earlier object's cleanup still runs after a later
                # destructor throws; a second exception terminates unwinding.
                cleanup = action("finally_do", cleanup, self.end(binding))
            self.active = enclosing
            return action("finally_do", body, cleanup)
        if node["kind"] != "VarDecl" or node["type"]["clang_kind"] != 105:
            return super().statement(node)
        if node["storage_class"] not in {0, 1} or node["tls_kind"]:
            raise Unsupported("source record storage must be automatic")
        children = [child for child in node["children"] if child["kind"] not in {"TypeRef", "NamespaceRef"}]
        if len(children) != 1 or children[0]["kind"] != "CallExpr" or children[0].get("callee_kind") != "CXXConstructor":
            raise Unsupported("source automatic record needs an explicit original constructor call")
        binding = self.object(node, "record")
        self.bind(node, binding)
        invocation, _ = self.call(children[0], binding)
        self.active.append(binding)
        reserve = followed(self.reserve(binding), save(binding["address"], number(self.constructing)),
                           *(self.reserve(field) for field in binding["fields"].values()))
        failed = followed(*(followed(save(field["address"] + 1, number(0)), save(field["address"] + 3, number(0)))
                            for field in binding["fields"].values()),
                          save(binding["address"] + 3, number(0)), save(binding["address"], number(self.dead)))
        cleanup = action("choose_action", same(read(binding["address"]), number(self.alive)), action("nothing"), failed)
        return followed(reserve, action("finally_do", followed(invocation,
                         save(binding["address"], number(self.alive))), cleanup))
