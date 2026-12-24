"""Lower a borrowed counter release up to its conditional notification call.

The companion increment supplies the existing lifetime layout and getter
bindings. No statement at or after the unresolved call is executed here.
"""

from cpp_contracts.inventory.extract import digest

from .algebra import code, expr, lit, seq, write
from .entry import static_store_bound
from .member import _tree, require
from .projected_update import companion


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
    shared = companion(c, tu, context, method, model, counter_call, flag_call)
    field = shared.count.field_path[-1]["field_usr"]
    effect = _release(shared.cap, method, field, shared.cast)
    counter, flag, count = shared.counter, shared.flag, shared.count
    modulus = 1 << count.type["bits"]
    decrement = write(count.address, expr("subtract", modulus, counter["value"], lit(1)))
    empty = expr("negate", expr("nonzero", counter["value"]))
    stop = code("finish", 7, lit(0), lit(0))
    inspect = seq(flag["guard"], code("branch", flag["value"], stop, code("skip")))
    prefix = seq(model.entry_program, counter["guard"], decrement, counter["guard"],
                 code("branch", empty, inspect, code("skip")), code("finish", 1, lit(0), lit(0)))
    call = _tree(shared.cap, effect)
    return prefix, dict(**shared.binding, prefix_sha256=digest(prefix),
                        unresolved_call=digest(call), callee=call["usr"], call_source=shared.cap._source(effect),
                        frame=static_store_bound(prefix, shared.limit),
                        cutoff=7, source_acceptance=False, outcome="unproved")
