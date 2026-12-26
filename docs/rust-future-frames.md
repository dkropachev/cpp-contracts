# Ownership of a compiled Rust future

Use `cpp_contracts.rust_frontend.frame` with the selected Rust bundle or
inventory, its unit and one coroutine in `unit["source_receipt"]["coroutines"]`.
Each nested async body has its own compiler definition and needs its own
proof. The [compiled examples](../tests/test_rust_frame.py) include a nested
async block, two simultaneously live boxed futures of the same type, a
repeated selection, a captured mutable loan and conditional drop glue.

```python
from cpp_contracts.rust_frontend.frame import check_frame, verify_frame

relation = check_frame(frame)
if relation["status"] != "checked":
    raise ValueError((relation["path"], relation["reason"]))
report = verify_frame(bundle, unit, frame, lock, output, proof_tools, tools=identities)
```

`check_frame` enumerates reachable ownership states. It has no kernel
verdict. `derive_frame(bundle, unit, frame, tools=identities)` returns the
inputs to [the refinement checker](rust-async-refinement.md). `verify_frame`
uses that adapter to build and replay the relation and check the generated
theorem in both AnTT kernels. A failed derivation raises `ValueError` before
a theorem is submitted. The proof is about the selected compiler receipt.
Fresh extraction and selection of all relevant frames are the caller's
responsibility.

## What the relation preserves

The extractor takes separate snapshots of promoted MIR, lowered poll MIR
and coroutine drop glue. Drop elaboration can remove promoted fields or
introduce boolean flags. The checker uses the **lowered** variant table to
resolve each downcast and field to a saved-local index. Captures occupy a
different index space. It joins the compiler's await local across stages by
source scope and span, requires the exact IntoFuture destination and move,
and follows the mutable reborrow through Pin into the corresponding poll.
Distinct type-equal slots cannot stand in for one another.

The concrete search starts with the captured arguments. It interprets the
selected switch arms, moves, loans, call destinations, flags, returns and
destructors. It also explores cleanup successors. A call consumes its moved
inputs on either outcome. A destructor consumes its subject before taking
the normal or unwind edge. A second panic in cleanup can terminate the
process. Abort, panic, cancellation and Ready are distinct outcomes.
Only abort permits abandoning live resources.

At each poll boundary the checker saves the local environment. A Pending
return must set the correct discriminant and preserve all frame-resident
values, loans and flags required by that variant. The next step may resume
the same frame or dispatch its drop glue. Cancellation is also possible
before the first poll. The work queue closes on repeated environments,
including the backedge from Ready of one child to a new selection. A cycle
between boundaries or a depleted search budget fails the check.

The abstract protocol uses promoted poll destinations. It requires identical
ownership snapshots across Pending, resumption and the start of cancellation.
The transfer proof checks that each concrete edge maps to an allowed step,
that results agree and that the saved future and consumed-frame predicates
hold on all reachable concrete states. An explicit delay loop permits
arbitrarily postponed scheduling and nonreturning calls. No progress or
fairness premise is needed for these safety claims.

## Scope

The trusted adapter interprets whole captures and saved slots. Rust typing,
borrow checking and valid discriminants are trusted. Non-owning reborrows
end on conflicting access and later use without reinitialization fails.
Partial moves from owned frame resources, unrecognized alias operations,
missing unwind actions, indirect calls and unsupported layouts fail closed.
A diagnostic identifies either the failed layout link or the current phase,
MIR stage and block path. The returned edges retain one representative path
per source and destination.

Ownership transfer into a call or the return value ends the frame's
responsibility. The checker does not prove the implementation of that
callee, the internal fields of a moved aggregate, allocator behavior or a
destructor body. Those require separate source bindings. For selection
macros, `frame["closures"]` records ordinary closures under the nearest
coroutine, with immediate parent and child definition hashes. A missing
body or null effects graph cannot justify a claim about the closure.
