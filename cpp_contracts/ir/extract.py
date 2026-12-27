"""Source-linked scalar C++ extraction; no text parser or handwritten counterpart."""

import copy
from functools import cached_property, partial
import hashlib
from pathlib import Path

from cpp_contracts.inventory import (SourceContext, canonical_identity, function_cursors,
                                     selected_definition_cursors, InventoryError)
from cpp_contracts.inventory import native_roles
from cpp_contracts.inventory.native_replay import _snapshot, NativeReplayError
from cpp_contracts.inventory.extract import (digest, _function, _definition_selection, FUNCTION_KINDS,
                                             _inventory, _check_toolchain, _InventoryChanged)

from .clang import IRClang
from .identity import implementation_identity
from .schema import IRError, SCHEMA_VERSION, SEMANTICS, validate, walk_nodes


class Unsupported(IRError):
    def __init__(self, reason, source):
        self.reason, self.source = reason, source
        super().__init__(reason)


class Lowerer:
    @staticmethod
    def accepts_declaration(clang, cursor, entry):
        """Opt-in extension boundary; the scalar core requires a native body."""
        return False

    def lower_native(self, native_definition, *, owner_type):
        """Explicit extension boundary; the core supplies no native-body semantics."""
        raise Unsupported("native lifecycle body requires an explicit extension rule",
                          native_definition["pattern"]["source"])

    def __init__(self, clang, tu, source, entry, allocation_replacements=False):
        self.clang, self.tu, self.source, self.entry = clang, tu, source, entry
        self.counter = 0
        self.variables = {}
        self.loop_depth = 0
        self.allocation_replacements = allocation_replacements
        # Extensions receive an isolated context for the active parse. Scalar
        # lowering uses the live source directly.
        self.source_context = None
        self.native_lifecycle_definitions = ()

    @cached_property
    def source_context(self):
        """Materialize a deferred snapshot once, then release the unit's factory."""
        context = self._copy_source_context()
        del self._copy_source_context
        return context

    def fail(self, cursor, reason):
        raise Unsupported(reason, self.source.extent(self.clang, cursor))

    def type(self, type_, cursor):
        c = self.clang
        type_ = c.getCanonicalType(type_)
        if c.isVolatileQualifiedType(type_):
            self.fail(cursor, "volatile/atomic accesses require a memory-model extension")
        spelling = c.string(c.getTypeSpelling(type_))
        kind = type_.kind
        if kind == 2:
            return {"kind": "void"}
        if kind == 3:
            return {"kind": "bool", "bits": 1, "signed": False}
        if kind in {4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20}:
            size = c.Type_getSizeOf(type_)
            if size < 1 or size > 8:
                self.fail(cursor, "only target integral widths up to 64 bits are implemented")
            return {"kind": "integer", "bits": size * 8, "signed": kind in {13, 14, 15, 16, 17, 18, 19, 20},
                    "cpp": spelling}
        if kind == 101:
            pointee = self.type(c.getPointeeType(type_), cursor)
            if pointee["kind"] not in {"integer", "bool"}:
                self.fail(cursor, "only pointers to scalar objects are implemented")
            return {"kind": "pointer", "bits": c.Type_getSizeOf(type_) * 8, "pointee": pointee}
        if kind == 24:
            return {"kind": "null"}
        self.fail(cursor, "type requires an extension: " + spelling)

    def node(self, cursor, op, *, type_=None, **fields):
        self.counter += 1
        return {"id": self.entry["id"] + "/n" + str(self.counter), "op": op,
                "source": self.source.extent(self.clang, cursor),
                "type": type_ if type_ is not None else {"kind": "void"}, **fields}

    def variable(self, cursor):
        c = self.clang
        if any(c.kind(child).endswith("Attr") for child in c.children(cursor)):
            self.fail(cursor, "variable/parameter attribute requires an explicit semantic rule")
        # Expansion locations are provenance, not declaration identities: one
        # macro invocation can introduce several parameters or shadowed locals.
        # Canonical cursor data stays internal to this translation-unit lifetime.
        canonical = c.getCanonicalCursor(cursor)
        key = (canonical.kind, canonical.xdata, *canonical.data)
        if key not in self.variables:
            self.variables[key] = {"id": self.entry["id"] + "/v" + str(len(self.variables)),
                                   "name": c.string(c.getCursorSpelling(cursor)),
                                   "type": self.type(c.getCursorType(cursor), cursor),
                                   "source": self.source.extent(c, cursor)}
        return self.variables[key]

    @staticmethod
    def effectful(expression):
        return any(node["op"] in {"assign", "call", "allocate", "deallocate", "throw"}
                   for node in walk_nodes(expression))

    def domain(self, type_):
        if type_["kind"] not in {"integer", "bool"}:
            return {"arithmetic": "non-arithmetic", "type": type_, "overflow": "not-applicable"}
        return {"arithmetic": "machine", "type": type_,
                "overflow": "undefined" if type_.get("signed") else "modulo-2^bits"}

    def guards(self, operator, type_):
        guards = []
        if operator in {"+", "-", "*", "neg"} and type_.get("signed"):
            guards.append("signed-result-representable")
        if operator in {"/", "%"}:
            guards.append("divisor-nonzero")
            if type_.get("signed"):
                guards.append("not-signed-min-divided-by-minus-one")
        if operator in {"<<", ">>"}:
            guards.append("shift-count-in-range")
        return guards

    def convert(self, cursor, value, type_):
        if value["type"] == type_:
            return value
        src, dst = value["type"]["kind"], type_["kind"]
        if src in {"integer", "bool"} and dst in {"integer", "bool"}:
            rule = "nonzero" if dst == "bool" else "congruent-modulo-destination-width"
        elif src in {"pointer", "null"} and dst == "bool":
            rule = "nonnull"
        elif src == "null" and dst == "pointer":
            rule = "null-pointer"
        elif src == dst == "pointer" and value["type"] == type_:
            return value
        else:
            self.fail(cursor, "conversion requires an extension")
        return self.node(cursor, "convert", type_=type_, value=value, rule=rule)

    def discarded(self, cursor):
        """Evaluate effects without imposing an lvalue-to-rvalue conversion."""
        c, children = self.clang, self.clang.children(cursor)
        kind = c.kind(cursor)
        type_ = self.type(c.getCursorType(cursor), cursor)
        if kind == "ParenExpr" or (kind in {"CXXStaticCastExpr", "CStyleCastExpr"} and type_["kind"] == "void"):
            expressions = [child for child in children if c.kind(child) not in {"TypeRef", "TemplateRef", "NamespaceRef"}]
            if len(expressions) != 1:
                self.fail(cursor, "discarded expression has no unique operand")
            return self.discarded(expressions[0])
        if kind == "DeclRefExpr" or (kind == "UnaryOperator" and c.operator(cursor, "Unary") == "*"):
            return self.node(cursor, "discard", place=self.expression(cursor, True), expression=None)
        if kind == "BinaryOperator" and c.operator(cursor, "Binary") == ",":
            left, right = (self.discarded(child) for child in children)
            return self.node(cursor, "binary", operator=",", left=left, right=right,
                             domain=self.domain(left["type"]), requires=[], evaluation="left-before-right")
        if kind == "ConditionalOperator":
            return self.node(cursor, "conditional", condition=self.expression(children[0]),
                             then=self.discarded(children[1]), **{"else": self.discarded(children[2])})
        return self.node(cursor, "discard", place=None, expression=self.expression(cursor))

    def expression(self, cursor, place=False):
        c, children = self.clang, self.clang.children(cursor)
        kind = c.kind(cursor)
        type_ = self.type(c.getCursorType(cursor), cursor)
        if kind in {"UnexposedExpr", "ParenExpr", "CXXStaticCastExpr", "CStyleCastExpr"}:
            if not place and kind in {"CXXStaticCastExpr", "CStyleCastExpr"} and type_["kind"] == "void":
                return self.discarded(cursor)
            expressions = [child for child in children if c.kind(child) not in {"TypeRef", "TemplateRef", "NamespaceRef"}]
            if len(expressions) != 1:
                self.fail(cursor, "unexposed or cast expression has no unique operand")
            result = self.expression(expressions[0], place)
            if place and (kind in {"CXXStaticCastExpr", "CStyleCastExpr"} or result["type"] != type_):
                self.fail(cursor, "cast lvalue requires a reference/aliasing extension")
            return result if place else self.convert(cursor, result, type_)
        if kind in {"IntegerLiteral", "CharacterLiteral", "CXXBoolLiteralExpr"}:
            return self.node(cursor, "literal", type_=type_, value=c.integer(cursor))
        if kind == "CXXNullPtrLiteralExpr":
            return self.node(cursor, "literal", type_=type_, value=None)
        if kind == "DeclRefExpr":
            target = c.getCursorReferenced(cursor)
            if c.kind(target) not in {"ParmDecl", "VarDecl"}:
                self.fail(cursor, "only local scalar references are implemented")
            variable = self.variable(target)
            if variable["id"] not in self.local_ids:
                self.fail(cursor, "global/static state requires a storage extension")
            result = self.node(cursor, "variable", type_=type_, variable=variable["id"])
            return result if place else self.node(cursor, "load", type_=type_, place=result,
                                                  requires=["object-alive", "initialized"])
        if kind == "UnaryOperator":
            operator = c.operator(cursor, "Unary")
            if operator == "&":
                return self.node(cursor, "address", type_=type_, place=self.expression(children[0], True))
            if operator == "*":
                result = self.node(cursor, "deref", type_=type_, pointer=self.expression(children[0]),
                                   requires=["nonnull", "storage-valid", "type-compatible"])
                return result if place else self.node(cursor, "load", type_=type_, place=result,
                                                      requires=["object-alive", "initialized"])
            if operator not in {"+", "-", "~", "!"} or place:
                self.fail(cursor, "unary operator requires an extension: " + operator)
            value = self.expression(children[0])
            return self.node(cursor, "unary", type_=type_, operator=operator, operand=value,
                             domain=self.domain(value["type"]), requires=self.guards("neg" if operator == "-" else operator, value["type"]))
        if kind in {"BinaryOperator", "CompoundAssignOperator"}:
            operator = c.operator(cursor, "Binary")
            if operator in {"=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "|=", "^="}:
                if place:
                    self.fail(cursor, "assignment as lvalue requires an extension")
                # C++17 and later sequence the right operand before the left.
                value, target = self.expression(children[1]), self.expression(children[0], True)
                if operator != "=" and (target["type"] != value["type"] or target["type"]["kind"] != "integer"):
                    self.fail(cursor, "compound assignment with promotion requires an extension")
                value = self.convert(cursor, value, target["type"])
                return self.node(cursor, "assign", type_=type_, place=target, value=value, operator=operator,
                                 domain=self.domain(target["type"]), requires=self.guards(operator[:-1], target["type"]),
                                 evaluation="right-before-left")
            left = self.discarded(children[0]) if operator == "," else self.expression(children[0])
            right = self.expression(children[1])
            if operator not in {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "&&", "||", ","}:
                self.fail(cursor, "binary operator requires an extension: " + operator)
            if operator not in {"&&", "||", ","} and (self.effectful(left) or self.effectful(right)):
                self.fail(cursor, "unsequenced effectful operands require an evaluation-order extension")
            if any(item["type"]["kind"] in {"pointer", "null"} for item in (left, right)) and operator not in {"==", "!=", "&&", "||", ","}:
                self.fail(cursor, "pointer arithmetic/ordering requires an array provenance extension")
            if place:
                self.fail(cursor, "binary expression as lvalue requires an extension")
            return self.node(cursor, "binary", type_=type_, operator=operator, left=left, right=right,
                             domain=self.domain(left["type"]), requires=self.guards(operator, left["type"]),
                             evaluation="short-circuit" if operator in {"&&", "||"} else "left-before-right" if operator == "," else "pure-operands")
        if kind == "ConditionalOperator":
            if place:
                self.fail(cursor, "conditional lvalue requires an extension")
            return self.node(cursor, "conditional", type_=type_, condition=self.expression(children[0]),
                             then=self.expression(children[1]), **{"else": self.expression(children[2])})
        if kind == "CallExpr":
            target = c.getCursorReferenced(cursor)
            if c.kind(target) not in {"FunctionDecl", "FunctionTemplate"}:
                self.fail(cursor, "indirect/member/constructor call requires an extension")
            identity, _, _ = canonical_identity(c, target, self.source)
            count = c.Cursor_getNumArguments(cursor)
            if count < 0:
                self.fail(cursor, "call arguments are unavailable")
            arguments = [self.expression(c.Cursor_getArgument(cursor, index)) for index in range(count)]
            if any(self.effectful(argument) for argument in arguments) and len(arguments) > 1:
                self.fail(cursor, "indeterminately sequenced effectful call arguments require an extension")
            return self.node(cursor, "call", type_=type_, target=identity, arguments=arguments,
                             outcomes=["normal", "exception", "terminate", "undefined", "incomplete"], evaluation="pure-arguments")
        if kind == "CXXNewExpr":
            if self.allocation_replacements:
                self.fail(cursor, "first-party replacement operator new/delete needs checked call semantics")
            tokens = c.token_spellings(cursor)
            if not tokens or tokens[0] != "new" or tokens[1:2] == ["("] or "[" in tokens or "{" in tokens:
                self.fail(cursor, "placement/array/list allocation requires an extension")
            if len(children) > 1 or type_["kind"] != "pointer":
                self.fail(cursor, "non-scalar allocation requires a lifetime extension")
            implicit_zero = (len(children) == 1 and c.kind(children[0]) == "UnexposedExpr"
                             and not c.children(children[0]) and tokens[-2:] == ["(", ")"])
            initial = self.node(cursor, "literal", type_=type_["pointee"], value=0) if implicit_zero else self.expression(children[0]) if children else None
            if initial is not None:
                initial = self.convert(cursor, initial, type_["pointee"])
            elif "(" in tokens:
                initial = self.node(cursor, "literal", type_=type_["pointee"], value=0)
            if initial is None and type_["pointee"].get("cpp") in {"unsigned char", "char"} and not type_["pointee"].get("signed"):
                self.fail(cursor, "uninitialized-friendly byte propagation requires an extension")
            return self.node(cursor, "allocate", type_=type_, initializer=initial, allocated_type=type_["pointee"],
                             outcomes=["normal", "std::bad_alloc"], allocation_kind="scalar-new")
        if kind == "CXXDeleteExpr":
            if self.allocation_replacements:
                self.fail(cursor, "first-party replacement operator new/delete needs checked call semantics")
            if "[" in c.token_spellings(cursor) or len(children) != 1:
                self.fail(cursor, "array delete requires an extension")
            return self.node(cursor, "deallocate", type_=type_, pointer=self.expression(children[0]),
                             requires=["null-or-live-scalar-new-base", "matching-allocation-kind"], allocation_kind="scalar-new")
        if kind == "CXXThrowExpr":
            if len(children) != 1:
                self.fail(cursor, "rethrow requires an active-exception extension")
            value = self.expression(children[0])
            if value["type"]["kind"] not in {"integer", "bool"}:
                self.fail(cursor, "only scalar exception objects are implemented")
            return self.node(cursor, "throw", value=value, exception_type=value["type"],
                             outcomes=["exception", "terminate-on-exception-storage-failure"],
                             lifetime={"begin": "after-payload-evaluation", "end": "after-last-handler", "representation": "scalar-payload"})
        self.fail(cursor, "expression requires an extension: " + kind)

    def declaration(self, cursor):
        c = self.clang
        if c.Cursor_getStorageClass(cursor) not in {0, 1} or c.getCursorTLSKind(cursor):
            self.fail(cursor, "static/thread/extern local storage requires an extension")
        variable = self.variable(cursor)
        self.local_ids.add(variable["id"])
        children = [child for child in c.children(cursor) if c.kind(child) not in {"TypeRef", "NamespaceRef"}]
        if len(children) > 1:
            self.fail(cursor, "declaration initializer requires an extension")
        initial = self.convert(cursor, self.expression(children[0]), variable["type"]) if children else None
        if initial is None and variable["type"].get("cpp") in {"unsigned char", "char"} and not variable["type"].get("signed"):
            self.fail(cursor, "uninitialized-friendly byte propagation requires an extension")
        return self.node(cursor, "declare", variable=variable, initializer=initial)

    def statement(self, cursor):
        c, children = self.clang, self.clang.children(cursor)
        kind = c.kind(cursor)
        if kind == "CompoundStmt":
            return self.node(cursor, "scope", statements=[self.statement(child) for child in children],
                             cleanup={"order": "reverse-completed-declarations", "on": ["fallthrough", "return", "break", "continue", "exception"],
                                      "transition": "end-scalar-lifetime", "nontrivial_destructors": "unsupported"})
        if kind == "DeclStmt":
            # A declaration group shares its enclosing scope, not a nested lifetime.
            return [self.declaration(child) for child in children]
        if kind == "ReturnStmt":
            value = self.convert(cursor, self.expression(children[0]), self.result_type) if children else None
            return self.node(cursor, "return", value=value)
        if kind == "IfStmt":
            if len(children) not in {2, 3} or c.kind(children[0]) in {"VarDecl", "DeclStmt"}:
                self.fail(cursor, "if initializer/condition declaration requires an extension")
            return self.node(cursor, "if", condition=self.expression(children[0]), then=self.substatement(children[1]),
                             **{"else": self.substatement(children[2]) if len(children) == 3 else None})
        if kind == "WhileStmt":
            if len(children) != 2 or c.kind(children[0]) in {"VarDecl", "DeclStmt"}:
                self.fail(cursor, "while condition declaration requires an extension")
            self.loop_depth += 1
            try:
                body = self.substatement(children[1])
            finally:
                self.loop_depth -= 1
            return self.node(cursor, "while", condition=self.expression(children[0]), body=body)
        if kind in {"BreakStmt", "ContinueStmt"}:
            if not self.loop_depth:
                self.fail(cursor, "break/continue has no represented loop")
            return self.node(cursor, "break" if kind == "BreakStmt" else "continue")
        if kind == "CXXTryStmt":
            return self.node(cursor, "try", body=self.statement(children[0]), handlers=[self.statement(child) for child in children[1:]])
        if kind == "CXXCatchStmt":
            variable = None
            if len(children) == 2:
                variable = self.variable(children[0])
                self.local_ids.add(variable["id"])
                if variable["type"]["kind"] not in {"integer", "bool"}:
                    self.fail(cursor, "only scalar catch by value is implemented")
            return self.node(cursor, "catch", variable=variable, exception_type=variable["type"] if variable else None,
                             body=self.statement(children[-1]))
        if kind == "NullStmt":
            return self.node(cursor, "nop")
        if kind.endswith("Stmt"):
            self.fail(cursor, "statement requires a control-flow extension: " + kind)
        return self.node(cursor, "evaluate", expression=self.discarded(cursor))

    def substatement(self, cursor):
        body = self.statement(cursor)
        if self.clang.kind(cursor) == "CompoundStmt":
            return body
        return self.node(cursor, "scope", statements=[body],
                         cleanup={"order": "reverse-completed-declarations", "on": ["fallthrough", "return", "break", "continue", "exception"],
                                  "transition": "end-scalar-lifetime", "nontrivial_destructors": "unsupported"})

    def lower(self, cursor):
        c = self.clang
        if c.kind(cursor) != "FunctionDecl" or self.entry["template_context"] or self.entry["template_parameters"]:
            self.fail(cursor, "member/template definition requires a specialization/lifetime extension")
        if self.entry["qualifiers"]["exception_specification"] not in {0, 1, 4, 9}:
            self.fail(cursor, "computed/dynamic exception specification requires an extension")
        self.result_type = self.type(c.getCursorResultType(cursor), cursor)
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
        if c.isFunctionTypeVariadic(c.getCursorType(cursor)):
            self.fail(cursor, "variadic function requires an ABI extension")
        body = self.statement(bodies[0])
        if self.entry["qualified_name"] == "main":
            # Hosted C++ defines reaching main's closing brace as return 0.
            zero = self.node(bodies[0], "literal", type_=self.result_type, value=0)
            body["statements"].append(self.node(bodies[0], "return", value=zero))
        return parameters, self.result_type, body


def _link(functions):
    by_id = {function["id"]: function for function in functions}
    callers = {}
    pending = []
    for function in functions:
        dependencies = []
        status = function["extraction_status"]
        targets = {node["target"] for node in walk_nodes(function["body"]) if node["op"] == "call"}
        references = {ref["id"]: ref for ref in function["source_references"]}
        for target in sorted(targets):
            external = references.get(target, {}).get("external", False)
            resolved = target in by_id
            if resolved:
                callers.setdefault(target, []).append(function)
            elif status == "extracted":
                status = "incomplete"
            dependencies.append({"target": target, "kind": "external" if external else "internal",
                                 "status": "unproved" if resolved else "assumption-required" if external else "missing",
                                 "used_as_axiom": False})
        function["dependencies"] = dependencies
        function["closure_status"] = status
        if len(function["assumptions"]) > 1:
            function["assumptions"] = sorted(set(function["assumptions"]))
        if status != "extracted" or function["assumptions"]:
            pending.append(function)

    # Even in a cycle, only a stricter status or a new assumption can requeue a caller.
    severity = {"extracted": 0, "incomplete": 1, "unsupported": 2}
    while pending:
        callee = pending.pop()
        status = callee["closure_status"]
        for caller in callers.get(callee["id"], ()):
            changed = severity[status] > severity[caller["closure_status"]]
            if changed:
                caller["closure_status"] = status
            if callee["assumptions"]:
                assumptions = sorted(set(caller["assumptions"]).union(callee["assumptions"]))
                if assumptions != caller["assumptions"]:
                    caller["assumptions"] = assumptions
                    changed = True
            if changed:
                pending.append(caller)

    for function in functions:
        for dependency in function["dependencies"]:
            target = by_id.get(dependency["target"])
            if target and target["closure_status"] != "extracted":
                dependency["status"] = target["closure_status"]
        function["proof_status"] = "unproved" if function["closure_status"] == "extracted" else function["closure_status"]


def _extension_configuration(extension):
    core = implementation_identity()
    if extension is None:
        return Lowerer, SEMANTICS, SCHEMA_VERSION, core, validate, []
    lowerer = getattr(extension, "Lowerer", None)
    semantics = getattr(extension, "semantics", None)
    version = getattr(extension, "schema_version", None)
    identity = getattr(extension, "implementation_identity", None)
    validator = getattr(extension, "validate", None)
    if (not isinstance(lowerer, type) or not issubclass(lowerer, Lowerer)
            or not isinstance(semantics, str) or not semantics or semantics == SEMANTICS
            or type(version) is not int or version < 1 or not callable(identity) or not callable(validator)):
        raise IRError("invalid opt-in IR extension descriptor")
    extension_identity = copy.deepcopy(identity())
    if not isinstance(extension_identity, dict) or not isinstance(extension_identity.get("fingerprint"), str) or not extension_identity["fingerprint"]:
        raise IRError("extension must identify its implementation and configuration")
    name = lowerer.__module__ + "." + lowerer.__qualname__
    implementation = {"extractor": name, "semantics": semantics, "core": core, "extension": extension_identity}
    implementation["fingerprint"] = digest({"implementation": implementation, "schema_version": version})
    return lowerer, semantics, version, implementation, validator, [name]


def _selected_implementation(implementation, selected_definitions):
    try:
        _definition_selection(selected_definitions)
    except InventoryError as error:
        raise IRError(str(error)) from error
    if not selected_definitions:
        return implementation
    result = {**copy.deepcopy(implementation), "selected_definitions": list(selected_definitions)}
    result["fingerprint"] = digest(result)
    return result


def _lifecycle_implementation(implementation, owners):
    from .native_lifecycle import lifecycle_selection, lifecycle_producer_identity
    lifecycle_selection(owners)
    if not owners:
        return implementation
    result = {**copy.deepcopy(implementation), "native_lifecycle_owners": list(owners),
              "native_lifecycle_producer": lifecycle_producer_identity()}
    result["fingerprint"] = digest(result)
    return result


def current_implementation(*, extension=None, selected_definitions=(), native_lifecycle_owners=()):
    """Return the exact installed identity used by extraction and evidence joins."""
    from .native_lifecycle import lifecycle_selection
    implementation = _selected_implementation(_extension_configuration(extension)[3], selected_definitions)
    lifecycle_selection(native_lifecycle_owners)
    if not set(native_lifecycle_owners) <= set(selected_definitions):
        raise IRError("native lifecycle owners must be explicitly selected definitions")
    return _lifecycle_implementation(implementation, native_lifecycle_owners)


def _lower_native_definition(lowerer_class, clang, tu, source, compilation_context,
                             descriptor, owner_type, profile, lifecycle_descriptors):
    """Assemble ordinary IR bookkeeping without manufacturing a CAPI callable."""
    identifier = descriptor["id"]
    entry = {"id": identifier, "native_lifecycle_definition": copy.deepcopy(descriptor)}
    lowerer = lowerer_class(clang, tu, source, entry)
    lowerer.source_context = copy.deepcopy(compilation_context)
    lowerer.native_lifecycle_definitions = copy.deepcopy(lifecycle_descriptors)
    try:
        if descriptor["unsupported_kinds"] or descriptor["unresolved_references"]:
            raise Unsupported("native lifecycle body contains unsupported kinds or unresolved declarations",
                              descriptor["pattern"]["source"])
        parameters, result_type, body = lowerer.lower_native(copy.deepcopy(descriptor), owner_type=owner_type)
        observation = {"parameters": parameters, "result_type": result_type, "body": body,
                       "extraction_status": "extracted", "unsupported": []}
    except Unsupported as error:
        observation = {"parameters": [], "result_type": None, "body": None,
                       "extraction_status": "unsupported", "unsupported": [{"reason": error.reason, "source": error.source}]}
    location = descriptor["pattern"]["source"]["begin"]
    function = {"id": identifier, "usr": descriptor["source_usr"],
                "qualified_name": descriptor["owner"]["cpp"] + "::" + descriptor["native_name"],
                "canonical_signature": descriptor["type"]["qualType"], "owner": location,
                "source_fingerprint": digest({key: descriptor[key] for key in (
                    "id", "pattern", "body", "fields", "callees", "type")}),
                "dependency_fingerprint": digest({"context": compilation_context, "producer": descriptor["producer"]}),
                "source_references": [{"id": callee["id"], "usr": callee["usr"],
                    "location": callee["location"], "external": bool(source.exclusion(callee["location"]["file"]))}
                    for callee in descriptor["callees"]],
                "observing_contexts": [compilation_context["context"]],
                "observable_outcomes": ["normal", "terminate", "undefined", "incomplete"]
                    + ([] if descriptor["noexcept"] else ["exception"])
                    + (["erroneous"] if profile["id"].startswith("c++26-") else []),
                "noexcept": descriptor["noexcept"], **observation,
                "native_lifecycle_definition": copy.deepcopy(descriptor),
                "obligations": [{"kind": "source-correspondence", "status": "unproved", "source": descriptor["pattern"]["source"]}],
                "assumptions": []}
    function["obligations"] += [{"kind": "defined-behavior", "status": "unproved", "node": node["id"],
        "requires": node["requires"], "source": node["source"]} for node in walk_nodes(function["body"]) if node.get("requires")]
    return function


def _requires_extension(arguments):
    return any(arg in {"-fwrapv", "-ftrapv", "-fno-strict-overflow", "-fno-exceptions", "-ffreestanding"}
               or arg.startswith("-ftrivial-auto-var-init=") for arg in arguments)


def _can_reparse_inventory(report, options):
    """Require repeatable scope options and a checked IR parse for every inventoried command."""
    for key in ("selected_profiles", "include_prefixes", "exclude_prefixes"):
        values = options.get(key)
        if values is not None and (type(values) not in (tuple, list) or any(type(v) is not str for v in values)):
            return False
    library = options.get("library")
    if (type(options.get("parse_excluded_translation_units", False)) is not bool
            or (library is not None and type(library) not in (str, type(Path())))):
        return False
    for profile in report["profiles"]:
        if profile["status"] != "inventoried" and profile["reason"] != "not selected":
            return False
        for unit in profile["translation_units"]:
            if unit["status"] == "parsed" and _requires_extension(unit["arguments"]):
                return False
    return True


def extract_ir(source_root, compilation_database, profiles, toolchain_lock, *, selected_profiles=None,
               include_prefixes=(".",), exclude_prefixes=(), parse_excluded_translation_units=False,
               library=None, extension=None, selected_definitions=(), native_lifecycle_owners=(),
               native_lifecycle_receipts=None):
    """Inventory then extract actual AST bodies under the exact same build inputs.

    Failed profiles publish no bodies. Failed functions publish no partial body.
    All internal functions remain unproved; extraction never introduces axioms.
    """
    return _extract_ir(None, source_root, compilation_database, profiles, toolchain_lock,
                       selected_profiles=selected_profiles, include_prefixes=include_prefixes,
                       exclude_prefixes=exclude_prefixes, parse_excluded_translation_units=parse_excluded_translation_units,
                       library=library, extension=extension, selected_definitions=selected_definitions,
                       native_lifecycle_owners=native_lifecycle_owners, native_lifecycle_receipts=native_lifecycle_receipts)


def _extract_ir(linted, /, source_root, compilation_database, profiles, toolchain_lock, *, selected_profiles=None,
                include_prefixes=(".",), exclude_prefixes=(), parse_excluded_translation_units=False,
                library=None, extension=None, selected_definitions=(), native_lifecycle_owners=(),
                native_lifecycle_receipts=None):
    lowerer_class, semantics, schema_version, implementation, validator, extension_trust = _extension_configuration(extension)
    # Configuration validation does not depend on any profile/TU being examined.
    implementation = _lifecycle_implementation(
        _selected_implementation(implementation, selected_definitions), native_lifecycle_owners)
    if not set(native_lifecycle_owners) <= set(selected_definitions):
        raise IRError("native lifecycle owners must be explicitly selected definitions")
    if ((native_lifecycle_owners or native_lifecycle_receipts is not None)
            and (type(native_lifecycle_receipts) is not list or native_lifecycle_receipts)):
        raise IRError("native lifecycle extraction requires an empty receipt list outside semantic IR")
    source_root = Path(source_root).resolve()
    inputs = _inventory(source_root, compilation_database, profiles, toolchain_lock, linted,
                        selected_profiles=selected_profiles, include_prefixes=include_prefixes,
                        exclude_prefixes=exclude_prefixes,
                        parse_excluded_translation_units=parse_excluded_translation_units, library=library)
    if linted is not None:
        include_prefixes = inputs["scope"]["include_prefixes"]
        exclude_prefixes = inputs["scope"]["exclude_prefixes"]
    mismatch = _InventoryChanged if linted is not None else IRError
    report = {"schema_version": schema_version, "kind": "verification-ir", "semantics": semantics,
              "source_root": inputs["source_root"],
              "implementation": implementation,
              "source_revision": inputs["source_revision"], "source_dirty": inputs["source_dirty"],
              "toolchain": inputs["toolchain"], "profile_definitions": inputs["profile_definitions"],
              "scope": inputs["scope"],
              "trusted_components": ["pinned Clang parser/type checker", "cpp-contracts AST extractor", semantics, *extension_trust],
              "external_assumptions": [], "profiles": []}
    if selected_definitions:
        report["selected_definitions"] = list(selected_definitions)
    if native_lifecycle_owners:
        report["native_lifecycle_owners"] = list(native_lifecycle_owners)
    clang = IRClang(library)
    for profile in inputs["profiles"]:
        result = {"id": profile["id"], "status": profile["status"], "reason": profile["reason"], "functions": []}
        report["profiles"].append(result)
        if profile["status"] != "inventoried":
            continue
        result["status"] = "extracted"
        result["input_fingerprint"] = profile["input_fingerprint"]
        entries = {entry["id"]: entry for entry in profile["functions"]}
        supporting_entries, supporting_records, supporting_inputs = {}, {}, {}
        native_functions = {}
        if native_lifecycle_owners:
            result["native_supporting_definitions"] = []
        if selected_definitions:
            result["supporting_definitions"] = []
        allocation_replacements = any(entry["qualified_name"] in {"operator new", "operator delete"}
                                      for entry in entries.values())
        observations = {}
        try:
            for evidence in profile["translation_units"]:
                if evidence["status"] != "parsed":
                    continue
                arguments = evidence["arguments"]
                if _requires_extension(arguments):
                    raise Unsupported("compiler mode requires a semantics extension", None)
                filename = source_root / evidence["file"]
                directories = [arg.split("=", 1)[1] for arg in arguments if arg.startswith("-working-directory=")]
                if len(directories) != 1:
                    raise IRError("inventory evidence has no unique working directory")
                directory = directories[0]
                source = SourceContext(source_root, include_prefixes, directory, exclude_prefixes)
                source.native_role_backend = inputs["toolchain"]["native_role_backend"]
                context = evidence["context"]
                with clang.parse(filename, arguments) as tu:
                    diagnostics = tu.diagnostics()
                    if any(item["severity"] >= 3 for item in diagnostics):
                        raise mismatch("Clang rejected extraction reparse")
                    if linted is not None and evidence["diagnostics"] != [
                            {**item, "location": source.location(item["location"])} for item in diagnostics]:
                        raise _InventoryChanged("Clang diagnostics changed between inventory and IR parse")
                    actual = sorted(({"path": source.path(path),
                                      "sha256": hashlib.sha256(clang.file_contents(tu.handle, path)).hexdigest()}
                                     for path in tu.includes()), key=lambda item: item["path"])
                    if actual != evidence["dependencies"]:
                        raise mismatch("source/build inputs changed between inventory and IR parse")
                    if evidence.get("native_roles", {}).get("kind") == "native-associated-roles":
                        try:
                            tu._native_role_facts = native_roles.capture(clang, tu, source)
                        except native_roles.NativeReplayError as error:
                            raise IRError(str(error)) from error
                    actual_roles = getattr(tu, "native_role_receipt", {"status": "not-needed; no role-sensitive declarations"})
                    if actual_roles != evidence.get("native_roles"):
                        raise mismatch("native source-role evidence changed between inventory and IR parse")

                    supporting = selected_definition_cursors(clang, tu, source, selected_definitions)
                    if supporting:
                        _snapshot(clang, tu, source, evidence["dependencies"], 64 * 1024 * 1024)
                    for cursor, record in supporting:
                        identity = record["id"]
                        if identity in entries:
                            raise IRError("supporting definition duplicates first-party inventory identity")
                        if identity in supporting_records and supporting_records[identity] != record:
                            raise IRError("selected native instantiation differs across compilation contexts")
                        supporting_records[identity] = record
                        entry = _function(clang, cursor, source, {})
                        entry["annotation_required"] = False
                        entry["selected_definition"] = copy.deepcopy(record)
                        entry["owner"] = record["location"]
                        entry["source_fingerprint"] = digest({"selection": record, "buffer": hashlib.sha256(
                            clang.file_contents(tu.handle, source.absolute(record["location"]["file"]))).hexdigest()})
                        pending = list(clang.children(cursor))
                        while pending:
                            node = pending.pop()
                            if clang.kind(node) in {"CallExpr", "DeclRefExpr", "MemberRefExpr"}:
                                target = clang.getCursorReferenced(node)
                                if clang.kind(target) in FUNCTION_KINDS:
                                    target_id, usr, _ = canonical_identity(clang, target, source)
                                    ref = {"id": target_id, "usr": usr,
                                           "location": source.location(clang.location(clang.getCursorLocation(node))),
                                           "external": bool(source.exclusion(clang.location(clang.getCursorLocation(target))["file"]))}
                                    if ref not in entry["references"]:
                                        entry["references"].append(ref)
                            pending.extend(clang.children(node))
                        previous = supporting_entries.get(identity)
                        if previous is not None and any(previous[key] != entry[key] for key in (
                                "canonical_signature", "parameters", "result_type", "qualifiers", "references")):
                            raise IRError("selected definition facts differ across compilation contexts")
                        supporting_inputs.setdefault(identity, []).append({"context": context, "evidence": digest(evidence)})
                        entry["dependency_fingerprint"] = digest({"profile": profile["input_fingerprint"],
                            "toolchain": inputs["toolchain"], "contexts": sorted(supporting_inputs[identity],
                                                                                key=lambda item: item["context"])})
                        if previous is None:
                            supporting_entries[identity] = entry
                        else:
                            previous["dependency_fingerprint"] = entry["dependency_fingerprint"]
                    if extension is not None or native_lifecycle_owners:
                        compilation_context = {
                            "profile_id": profile["id"], "context": context,
                            "translation_unit": evidence["file"], "working_directory": directory,
                            "arguments": list(arguments), "dependencies": copy.deepcopy(evidence["dependencies"]),
                            "native_roles": copy.deepcopy(evidence["native_roles"]),
                            "toolchain": copy.deepcopy(inputs["toolchain"]),
                            "profile_input_fingerprint": profile["input_fingerprint"],
                            "source_revision": inputs["source_revision"], "source_dirty": inputs["source_dirty"]}
                        if selected_definitions:
                            compilation_context["selected_definitions"] = list(selected_definitions)
                    lifecycle_descriptors = ()
                    if native_lifecycle_owners:
                        compilation_context["native_lifecycle_owners"] = list(native_lifecycle_owners)
                        from .native_lifecycle import capture_lifecycle_definitions
                        definitions = capture_lifecycle_definitions(clang, tu, source, compilation_context,
                                                                   owners=native_lifecycle_owners)
                        lifecycle_descriptors = tuple(item.descriptor for item in definitions)
                        if definitions:
                            # One inspectable full capture per observing context,
                            # with every stable definition binding in its seal.
                            native_lifecycle_receipts.append(copy.deepcopy(definitions[0].capture_receipt))
                        for definition in definitions:
                            descriptor = definition.descriptor
                            native_function = _lower_native_definition(lowerer_class, clang, tu, source,
                                compilation_context, descriptor, definition.owner_type, profile, lifecycle_descriptors)
                            identity = native_function["id"]
                            if identity in entries or identity in supporting_entries or identity in native_functions:
                                raise IRError("duplicate or multiple-context native supporting definition")
                            native_functions[identity] = native_function
                    # Bind this unit's detached evidence even if the first read occurs later.
                    copy_context = (partial(copy.deepcopy, compilation_context)
                                    if getattr(extension, "defer_source_context", False) else None)
                    for cursor, _is_lambda in [*function_cursors(clang, tu, source),
                                               *((cursor, False) for cursor, _ in supporting)]:
                        identity, _, _ = canonical_identity(clang, cursor, source)
                        entry = entries.get(identity) or supporting_entries.get(identity)
                        admitted = bool(clang.isCursorDefinition(cursor))
                        if entry and not admitted:
                            admitted = lowerer_class.accepts_declaration(clang, cursor, entry)
                            if type(admitted) is not bool:
                                raise IRError("declaration admission hook must return a boolean")
                        if entry and admitted:
                            try:
                                lowerer = lowerer_class(clang, tu, source, entry, allocation_replacements)
                                if copy_context is not None:
                                    lowerer._copy_source_context = copy_context
                                    del lowerer.source_context  # Unshadow the cached property.
                                elif extension is not None:
                                    lowerer.source_context = copy.deepcopy(compilation_context)
                                lowerer.native_lifecycle_definitions = copy.deepcopy(lifecycle_descriptors)
                                parameters, result_type, body = lowerer.lower(cursor)
                                observation = {"parameters": parameters, "result_type": result_type, "body": body,
                                               "extraction_status": "extracted", "unsupported": []}
                            except Unsupported as error:
                                observation = {"parameters": [], "result_type": None, "body": None,
                                               "extraction_status": "unsupported", "unsupported": [{"reason": error.reason, "source": error.source}]}
                            if native_lifecycle_owners:
                                observation["native_lifecycle_inputs"] = [{"id": item["id"], "fingerprint": item["fingerprint"]}
                                                                         for item in lifecycle_descriptors]
                            observations.setdefault(identity, []).append((context, observation))
                    actual_roles = getattr(tu, "native_role_receipt", {"status": "not-needed; no role-sensitive declarations"})
                    if actual_roles != evidence.get("native_roles"):
                        raise mismatch("native source-role evidence changed between inventory and IR parse")
                    if supporting:
                        _snapshot(clang, tu, source, evidence["dependencies"], 64 * 1024 * 1024)
            for identity, entry in {**entries, **supporting_entries}.items():
                items = observations.get(identity, [])
                if not items:
                    selected = {"parameters": [], "result_type": None, "body": None,
                                "extraction_status": "incomplete" if entry["classification"] == "declaration-only" else "unsupported",
                                "unsupported": [{"reason": "no extracted definition (declaration/defaulted/deleted/lambda)", "source": entry["declarations"][0]["extent"]}]}
                else:
                    selected = items[0][1]
                    if any(observation != selected for _, observation in items[1:]):
                        selected = {"parameters": [], "result_type": None, "body": None, "extraction_status": "unsupported",
                                    "unsupported": [{"reason": "definition semantics differ across compilation contexts", "source": entry["declarations"][0]["extent"]}]}
                is_noexcept = (
                    entry["qualifiers"]["exception_specification"] in {1, 4, 9}
                    or (entry["qualifiers"]["exception_specification"] == 5
                        and (entry["canonical_signature"].endswith(" noexcept")
                             or entry["canonical_signature"].endswith(" noexcept(true)")))
                )
                function = {"id": identity, "usr": entry["usr"], "qualified_name": entry["qualified_name"],
                            "canonical_signature": entry["canonical_signature"], "owner": entry["owner"],
                            "source_fingerprint": entry["source_fingerprint"], "dependency_fingerprint": entry["dependency_fingerprint"],
                            "source_references": entry["references"], "observing_contexts": sorted(context for context, _ in items),
                            "observable_outcomes": ["normal", "terminate", "undefined", "incomplete"]
                                + ([] if is_noexcept else ["exception"])
                                + (["erroneous"] if profile["id"].startswith("c++26-") else []),
                            "noexcept": is_noexcept,
                            **copy.deepcopy(selected)}
                function["obligations"] = [{"kind": "source-correspondence", "status": "unproved", "source": declaration["extent"]}
                                           for declaration in entry["declarations"] if declaration["is_definition"]]
                function["obligations"] += [{"kind": "defined-behavior", "status": "unproved", "node": node["id"],
                                              "requires": node["requires"], "source": node["source"]}
                                             for node in walk_nodes(function["body"]) if node.get("requires")]
                function["assumptions"] = []
                if any(node["op"] in {"allocate", "deallocate"} for node in walk_nodes(function["body"])):
                    assumption = "standard-scalar-allocation-v1"
                    function["assumptions"].append(assumption)
                    if assumption not in report["external_assumptions"]:
                        report["external_assumptions"].append(assumption)
                if identity in supporting_entries:
                    function["selected_definition"] = copy.deepcopy(supporting_records[identity])
                    result["supporting_definitions"].append(function)
                else:
                    result["functions"].append(function)
            if native_lifecycle_owners:
                result["native_supporting_definitions"] = list(native_functions.values())
            combined = [*result["functions"], *result.get("supporting_definitions", []),
                        *result.get("native_supporting_definitions", [])]
            _link(combined)
            for function in combined:
                function["ir_fingerprint"] = digest({"semantics": semantics, "profile": profile["id"],
                                                     "implementation": report["implementation"]["fingerprint"],
                                                     "toolchain": report["toolchain"], "input_fingerprint": profile["input_fingerprint"],
                                                     "source_revision": report["source_revision"], "function": function})
        except Unsupported as error:
            result.update(status="unsupported", reason=str(error), functions=[])
            if selected_definitions:
                result["supporting_definitions"] = []
            if native_lifecycle_owners:
                result["native_supporting_definitions"] = []
        except _InventoryChanged:
            raise
        except (IRError, InventoryError, NativeReplayError, OSError, RuntimeError) as error:
            result.update(status="tool-error", reason=str(error), functions=[])
            if selected_definitions:
                result["supporting_definitions"] = []
            if native_lifecycle_owners:
                result["native_supporting_definitions"] = []
    if linted is not None:
        _check_toolchain(clang, inputs["toolchain"])
    if validator(report) is not report:
        raise IRError("extension validator must return the validated report")
    return report
