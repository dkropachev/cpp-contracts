# Coroutine language integration in development

Actual coroutine semantics and correspondence remain incomplete. The operation
map in `cpp_contracts.asynchronous.frames` is a source map for the next lowering
step. It is not an executable interpretation or a checked frame theorem.

The capture uses the same live translation unit, canonical identity helper,
parsed buffers and active compilation context as ordinary extraction. It follows
actual referenced definitions transitively, including awaiter, promise, handle,
constructor and destructor bodies. A missing definition stays visible. Referenced
record types use the shared canonical record identity; the absence of an exposed
destructor does not establish trivial destruction. Captured callee source buffers
must match the active parsed dependency snapshot.

The pinned libclang expansion exposes each await as five children: its initializer,
an opaque reference to the awaiter, the ready call, the suspend call, and the
resume call. Repeated initializer subtrees under the opaque references are not
additional evaluations or additional objects. The operation map retains exact
AST paths and canonical targets for these roles. It distinguishes user awaits,
initial suspension and final suspension using the compiler's actual protocol
calls. These protocol names are language roles; no runtime class name selects a
semantic rule. Unknown shapes and missing operations remain blockers.

The current fixtures expose an ordinary lexical Guard and an awaiter temporary
with an explicit destructor and side effects. Valid native cases cover a true
suspension followed by resumption, suspended-frame destruction, an already-ready
awaiter and a boolean suspend call returning false. The temporary must survive
suspension. Resumption runs its resume body and then ends its full-expression
lifetime. Destruction while suspended skips the resume body and cleans the
live temporary before the lexical Guard. These native observations supplement
future semantic checks; they do not discharge them.

## Proposed typed nodes

The async dialect will own these nodes and its language rules. The shared
lifetime helper will supply a versioned installed component adapter, rather than
an additional extraction, reification, contract or checking pipeline.

| Node | Source-bound fields and types |
| --- | --- |
| `coroutine-frame` | Exact source parameters and their frame copies; promise record storage with canonical constructor/destructor invocations; return-object invocation; initial await; source body; final await; unhandled-exception invocation; allocation and deallocation. |
| `await` | One awaiter slot and its canonical record type; initializer expression; boolean ready invocation; suspend invocation returning void, bool or a typed handle; resume invocation and result type; temporary cleanup invocation; original source occurrence. |
| `co-return` | Actual promise return-void/value invocation, completed temporary cleanup and lexical unwind before final await. |
| `frame-resume` | Typed handle expression, live suspended frame requirement, nonfinal requirement and continuation program counter. |
| `frame-destroy` | Typed handle expression, live suspended frame requirement and reverse cleanup of completed retained objects. |

The frame state needs allocated/initializing/running/suspended/final/destroyed
lifecycle states, a program counter, retained parameter copies, promise storage,
and a stack of completed lexical and temporary constructions. Scalar and record
loads, stores, lifetime, initialization, storage, exception payload/type and source
callee invocation keep their shared meanings. Frame addresses must be distinct
from scalar-new blocks and arbitrary source pointers.

## Required transitions and obligations

- Initialize parameter copies before the promise. Copies are indeterminately
  sequenced amongst themselves; a model must represent that freedom or prove it
  irrelevant, rather than selecting source order silently. A failure
  destroys only already-completed objects, releases frame storage and follows the
  actual applicable allocation/exception path. Do not invoke a failed object's
  destructor or infer an unavailable implicit special member.
- Evaluate each awaiter initializer once. Ready true skips the suspend call.
  Ready false makes the frame suspended before invoking the suspend call.
  A boolean false result resumes it immediately. A
  handle result needs an explicit symmetric-transfer rule and cannot silently
  become either boolean case.
- Save the continuation and retain live lexical and temporary storage at a real
  suspension. Resume requires a live, suspended, nonfinal frame and executes the
  actual resume callee. Ready and declined-suspension paths continue immediately.
- Preserve the distinct exception paths through initializer, ready, suspend,
  resume, cleanup and the actual unhandled-exception callee. A suspend-call
  exception resumes and immediately rethrows without calling await-resume.
  Published handles need explicit reentrancy/lifetime rules; do not access an
  awaiter after a publication without accounting for possible destruction.
  Do not assume these operations are nonthrowing from their names.
- Normal completion invokes the actual promise return operation, cleans completed
  body objects, and proceeds to final await in their C++ order. Destruction while suspended
  runs no skipped resume operation; it cleans completed temporaries and locals,
  promise, parameter copies and storage exactly once.
- Keep invalid-handle states as semantic precondition/guard failures. Tests here
  exercise only valid coroutine lifecycles; no destroyed handle is resumed.
- Check safety and cleanup over source parameters, environmental choices and
  lifecycle states. Check completion outcomes as nonvacuous obligations. Eventual
  resumption/completion needs separate explicit fairness, producer, delivery and
  cancellation-policy assumptions and a progress theorem.

Same-source native endpoints and selected ordinary definitions now bind hidden
promise construction and the admitted parameter-copy and trivial-member rules.
Unavailable selected bodies and language rules still fail closed. Independently
relating original AST transitions, verification IR, the generic frame algebra and
emitted Rattle state remains mandatory. No captured AST, hash, finite native trace
or generic component certificate supplies that relation.

Retained temporary cleanup is associated with the exact IR materialization node
and the actual returned object binding when the shared reifier registers its
cleanup. Registration order can differ from a preorder walk of nested source
expressions. The consumer preserves the original completion, storage and
parameter-destruction guards and checks a complete, unique descriptor-to-object
association. Missing, duplicate or rebound associations are unsupported.

The nested-materialization correction regression checks environmental values 0,
1 and 2. It requires complete final-store equalities over every natural output
index, the expected trace 1342, released inner/outer storage, both kernels with no
axioms, rejection of the former positional mapping and a valid native reference.
These finite input cases do not prove the remaining universal input obligations.
Earlier universal tactic refusals remain retained failures. The subsequent
original development model has a checked full-store theorem over all 13 natural
environmental slots, as detailed in the [acceptance map](acceptance.md). That
model theorem does not establish source correspondence; default complete-coroutine
admission and exact allocation-omission refinement remain unavailable.

The draft's [coroutine definition rules](https://eel.is/c++draft/dcl.fct.def.coroutine)
also distinguish exceptions before initial-await-resume from later exceptions:
the former escape, while the latter reach the promise handler. If that handler
throws, the coroutine is final-suspended. The draft's
[await rules](https://eel.is/c++draft/expr.await) establish the suspension-before-call
and exception-rethrow order above. The pinned Clang profiles remain the concrete
compiler boundary; reading the current draft does not establish their conformance.

## Installed helper boundary

The coordinated adapter proposal supplies a protocol version, the installed IR
extension/validator, a Reify subclass, an algebra source, declared algebra module
dependencies, operation names and JSON configuration. The shared helper binds
actual Python and algebra bytes, combined extractor identity and configuration;
it preserves ordinary source contract, safety, ownership, expected outcome and
checker requirements. Extra claims may add obligations and cannot replace the
mandatory claims. No annotation-selected importer or returned proof verdict is
part of this boundary. Full Rattle/MIR correspondence remains a separate gate.
