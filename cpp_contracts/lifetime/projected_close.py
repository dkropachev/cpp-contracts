"""Two guarded reads around an unresolved installation on a borrowed receiver."""

from cpp_contracts.inventory.extract import digest

from .algebra import code, expr, lit, seq
from .entry import static_store_bound
from .member import _tree, require
from .projected_update import companion


def _parts(node, *kinds):
    parts = node["children"]
    require(tuple(n["kind"] for n in parts) == kinds, "different guarded installation body")
    return parts


def _one(node, kind):
    return _parts(node, kind)[0]


def _operation(node, kind, op):
    require(node["kind"] == kind and node["operator"] == op and node["type"] == "bool",
            "different guarded installation predicate")


def _checked_assertion(statement, conversion):
    # do { if (!(!member && "message")) [[unlikely]] { fail(...); } } while (0)
    block, loop = _parts(statement, "CompoundStmt", "UnexposedExpr")
    zero = _one(loop, "IntegerLiteral")
    require(loop["type"] == "bool" and zero["value"] == 0, "expected a single assertion iteration")
    guard, failure = _parts(_one(block, "IfStmt"), "UnaryOperator", "UnexposedStmt")
    _operation(guard, "UnaryOperator", "!")
    conjunction = _one(_one(guard, "ParenExpr"), "BinaryOperator")
    _operation(conjunction, "BinaryOperator", "&&")
    negate, message = _parts(conjunction, "UnaryOperator", "UnexposedExpr")
    _operation(negate, "UnaryOperator", "!")
    require(_one(negate, "UnexposedExpr") == conversion, "different assertion receiver")
    pointer = _one(message, "UnexposedExpr")
    _one(pointer, "StringLiteral")
    require(message["type"] == "bool" and pointer["type"] == "const char *", "expected a literal message")
    call = _one(_one(failure, "CompoundStmt"), "CallExpr")
    require(call["type"] == "void", "expected a void assertion handler")
    return call


def _unwrapped(node):
    # Only inspect calls within an opaque effect. Their wrappers remain
    # part of the reviewed statement and are never evaluated here.
    while node["kind"] == "UnexposedExpr":
        require(len(node["children"]) == 1, "ambiguous effect operand")
        node = node["children"][0]
    return node


def _arrow(call, member):
    ref = _one(call, "MemberRefExpr")
    arrow = _one(ref, "CallExpr")
    obj, function = _parts(arrow, "MemberRefExpr", "UnexposedExpr")
    require(ref["usr"] == call["usr"] and obj == member and "@F@operator->#" in arrow["usr"]
            and _one(function, "DeclRefExpr")["usr"] == arrow["usr"], "different payload access")
    return arrow


def _sites(shared):
    assertion, install, branch, result = _parts(shared.body, "DoStmt", "UnexposedExpr", "IfStmt", "ReturnStmt")
    conversion = _tree(shared.cap, shared.cast)
    failure = _checked_assertion(assertion, conversion)
    member = _one(_one(_one(_one(conversion, "CallExpr"), "MemberRefExpr"), "UnexposedExpr"), "MemberRefExpr")
    assignment = _one(install, "CallExpr")
    dest, function, value = _parts(assignment, "MemberRefExpr", "UnexposedExpr", "UnexposedExpr")
    require(dest == member and "@F@operator=#" in assignment["usr"]
            and _one(function, "DeclRefExpr")["usr"] == assignment["usr"]
            and _unwrapped(value)["kind"] == "CallExpr" and value["type"] == member["type"],
            "different installation destination or value")
    test, block = _parts(branch, "UnaryOperator", "CompoundStmt")
    _operation(test, "UnaryOperator", "!")
    boolean = _one(test, "UnexposedExpr")
    read = _one(boolean, "UnexposedExpr")
    field = _one(read, "MemberRefExpr")
    _parts(field)
    require(boolean["type"] == "bool" and read["type"] == field["type"] == "unsigned long"
            and field["usr"] == shared.count.field_path[-1]["field_usr"], "different installation counter")
    notify = _one(block, "CallExpr")
    require(len(result["children"]) == 1, "missing handle result")
    handle = _unwrapped(result["children"][0])
    require(notify["type"] == "void" and handle["kind"] == "CallExpr" and handle["type"] != "void"
            and _arrow(notify, member) == _arrow(handle, member), "different handle or notification receiver")
    return [(assertion, failure), (install, assignment), (notify, notify), (result, handle)]


def lower_close_branches(c, tu, context, method, model, counter_call, flag_call):
    """Return two independent Code fragments and their pending effect sites.

    Both stop with status 7. Cell 1 identifies the *next* unevaluated
    operation. After installation the client must supply a new receiver
    state and independently establish its relation to the first fragment.
    """
    shared = companion(c, tu, context, method, model, counter_call, flag_call)
    sites = _sites(shared)
    labels = ("failure", "install", "notify", "result")
    effects = {label: dict(index=i, subtree_sha256=digest(node), callee=call["usr"])
               for i, (label, (node, call)) in enumerate(zip(labels, sites, strict=True))}

    def stop(label):
        return code("finish", 7, lit(effects[label]["index"]), lit(0))

    counter, flag = shared.counter, shared.flag
    before = seq(model.entry_program, flag["guard"],
                 code("branch", flag["value"], stop("failure"), stop("install")))
    empty = expr("negate", expr("nonzero", counter["value"]))
    after = seq(model.entry_program, counter["guard"],
                code("branch", empty, stop("notify"), stop("result")))
    programs = dict(before_install=before, after_install=after)
    return programs, dict(**shared.binding, effects=effects, programs_sha256=digest(programs),
                          frames={k: static_store_bound(v, shared.limit) for k, v in programs.items()},
                          cutoff=7, source_acceptance=False, outcome="unproved")
