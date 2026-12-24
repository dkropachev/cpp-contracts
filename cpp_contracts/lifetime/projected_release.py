"""Lower a borrowed counter release up to its conditional notification call.

The companion increment supplies the existing lifetime layout and getter
bindings. No statement at or after the unresolved call is executed here.
"""

from cpp_contracts.inventory.extract import digest

from .algebra import cell, code, expr, lit, seq, write
from .borrowed_capture import BorrowedCapture
from .conversion_path import capture
from .entry import static_store_bound
from .member import _tree, capture_members, require
from .projected_update import capture_update


def _release(cap, method, field, conversion):
    c = cap.c

    def children(node, *expected):
        parts = c.children(node)
        require(tuple(c.kind(n) for n in parts) == expected, "different release body")
        return parts

    def one(node, kind):
        return children(node, kind)[0]

    def counter(node):
        member = one(node, "MemberRefExpr")
        children(member)
        require(cap.signature(node) == cap.signature(member) == "unsigned long"
                and cap.usr(c.getCursorReferenced(member)) == field, "different release counter")

    require(cap.signature(method) == "void () noexcept", "expected a void release")
    block = one(method, "CompoundStmt")
    decrement, branch = children(block, "UnaryOperator", "IfStmt")
    require(c.getCursorUnaryOperatorKind(decrement) == 4 and c.operator(decrement, "Unary") == "--",
            "expected an unsigned prefix decrement")
    counter(decrement)
    guard, then = children(branch, "BinaryOperator", "CompoundStmt")
    negate, cast = children(guard, "UnaryOperator", "UnexposedExpr")
    require(c.operator(guard, "Binary") == "&&" and c.operator(negate, "Unary") == "!"
            and cap.signature(guard) == cap.signature(negate) == "bool", "different release condition")
    boolean = one(negate, "UnexposedExpr")
    require(cap.signature(boolean) == "bool", "different counter conversion")
    counter(one(boolean, "UnexposedExpr"))
    # Compare the complete implicit conversion, including the cv adjustment
    # and implicit member reference, to the call in this TU's increment.
    require(_tree(cap, cast) == _tree(cap, conversion), "different release conversion")
    effect = one(then, "CallExpr")
    require(cap.signature(effect) == "void", "expected a discarded void notification")
    return effect


def lower_release_prefix(c, tu, context, method, model, counter_call, flag_call):
    """Return Lifetime.Code and its source binding. Status 7 means call pending.

    model is the Reify instance for the receiver's conditional increment.
    counter_call and flag_call are pure getter expressions on that receiver.
    The client must check the returned call identity before composing effects.
    """
    require(not tu.diagnostics(), "release translation unit has diagnostics")
    parameters = model.root["parameters"]
    require(len(parameters) == 1 and parameters[0]["type"]["kind"] == "reference",
            "expected one borrowed receiver")
    cap = BorrowedCapture(c, tu, context)
    owner = c.getCursorSemanticParent(method)
    record = parameters[0]["type"]["referent"]
    view = record.get("borrowed_update")
    require(view and cap.usr(owner) == record["usr"], "expected the same borrowed update receiver")
    usr, companion = cap.usr(method), model.root["usr"]
    observed = capture_members(c, tu, context, owner, {usr, companion})
    require(observed["layout"] == view["layout"]
            and observed["methods"][companion]["id"] == view["target"], "different release layout")
    updates = [m for m in c.children(owner) if c.kind(m) == "CXXMethod" and cap.usr(m) == companion]
    require(len(updates) == 1, "missing companion increment")
    update = capture_update(cap, updates[0])
    require(cap.usr(update.field) == view["field"]
            and capture(c, tu, context, updates[0], update=update) == view["conversion"],
            "different companion increment")
    effect = _release(cap, method, view["field"], update.cast)
    counter = model.observe_getter(counter_call)
    flag = model.observe_getter(flag_call)
    receiver = model.entry_bindings[parameters[0]["id"]]
    descriptor, = record["fields"]
    count = receiver.fields[descriptor["name"]]
    terminal = receiver.projected[-1]
    require(counter["receiver"] == flag["receiver"] == receiver.address
            and counter["value"] == cell(count.address) and flag["value"] == cell(terminal.address),
            "different release getter paths")

    modulus = 1 << count.type["bits"]
    decrement = write(count.address, expr("subtract", modulus, counter["value"], lit(1)))
    empty = expr("negate", expr("nonzero", counter["value"]))
    stop = code("finish", 7, lit(0), lit(0))
    inspect = seq(flag["guard"], code("branch", flag["value"], stop, code("skip")))
    prefix = seq(model.entry_program, counter["guard"], decrement, counter["guard"],
                 code("branch", empty, inspect, code("skip")), code("finish", 1, lit(0), lit(0)))
    target = observed["methods"][usr]
    call = _tree(cap, effect)
    return prefix, dict(target=target["id"], source=target["source"], body_sha256=digest(target["body"]),
                        companion=view["target"], projection=view["fingerprint"],
                        getters=[counter["target"], flag["target"]], prefix_sha256=digest(prefix),
                        unresolved_call=digest(call), callee=call["usr"], call_source=cap._source(effect),
                        frame=static_store_bound(prefix, terminal.address + 4),
                        cutoff=7, source_acceptance=False, outcome="unproved")
