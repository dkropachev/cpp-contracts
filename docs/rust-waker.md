# Notification and repoll of an owned Rust wait

The theorem starts with a live poll of a future that owns one slot. Its
ticket names the same mutex as both resolvers. The slot initially holds
`Waiting(None)` or an already published `Ready`. Exactly one waiter can
take that result. These are the domain and initial conditions of this local
rule. Proving how a caller obtains such a ticket, routes a response or visits
a slot during shutdown requires a separate caller proof.

For every resolution in this domain, a live waiter eventually returns
`Ready`. A cancellation ends the obligation. No resolution is assumed to
arrive. An unresolved waiter can sleep forever. The observation ends at
`Ready` or cancellation, so late notifications after destruction cannot
create another poll obligation.

## From MIR to the handoff

The fixture is [a Rust Future with two resolvers](../tests/fixtures/waker/lib.rs).
The adapter checks the selected await against the compiler's saved field,
producer, pin, resume and cancellation paths. It binds the poll implementation
to the lowered type and trait, follows the ticket taken from the pinned
future through its local call, and requires that only Pending restores that
same ticket. Each relevant normal MIR path must match a supported sequence
of argument origins, branches, guard operations, writes and returns.

| First critical section | Consequence |
| --- | --- |
| Completion or shutdown before registration | The poll takes the published result directly. No waker is required. |
| Completion or shutdown during a spurious repoll, before replacement | The old registration can be woken, even on another task. The active poll sees Ready. |
| Initial registration or replacement | The same guard covers observation and writing the context waker. A later resolver takes this registration. |
| Repeated completion or shutdown on Ready | Completion restores the original result. Shutdown leaves it alone. Neither wakes again. |

The normal resolution arm moves the optional waker with `mem::take`.
Shutdown takes the field with `Option::take`. Both publish the result,
unlock, and invoke that exact waker on the Some path. Unlock, invocation,
delivery, scheduling and the next poll are separate observations. A wake
delivered before Pending returns keeps the task runnable. A spurious poll
can take the result before delivery. Duplicate notifications can coalesce
while runnable. Cancellation can win at any suspended boundary.

Only equality with the latest polling task matters for the single stored
registration. On each unsolicited poll the old target can be current or
previous. Successful replacement makes it current again. This finite
partition permits arbitrarily many changes of task. The independent
abstract protocol permits only one delivery per issued notification.
Terminal states have no outgoing program operations.

## Scope and premises

- The Rust library provides mutex exclusion and publication on handoff,
  ordinary moves and drops, and task-preserving Waker cloning.
- Lock acquisition progress is an environmental condition. The model
  contracts terminating synchronous sections, requiring worker CPU time,
  normal library returns, no reentrant drops and no poisoning or unwinding.
- The executor serializes polls with destruction and preserves a runnable
  bit across coalescing. Wake delivery and fair scheduling are **separate**
  justice conditions. Removing the former permits an infinite delay in
  `issued.waiting`. Removing the latter permits one in `runnable.waiting`.
- The extractor, pinned Rust compiler, path interpreter and trusted caller
  adapter belong to the source correspondence boundary. AnTT checks the
  finite trace simulation and temporal claim in both kernels. Executable
  preservation lies outside this proof.

## Replay

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-verify` in the pinned proof
image. Outside the image the kernel test skips when AnTT is unavailable.
`check_waker` reports compiler block paths and diagnostic cycles, including
source mutations that drop the wake or retain an obsolete registration.
It cannot grant a source verdict. `verify_waker` re-extracts the direct-slot
fixture for the transfer and compares the derivations before and after the
kernel checks.

Indexed clients use `derive_waker` with an independently checked binding.
The binding supplies the ticket field, release definition, exact event
prefixes before each lock and the expected mutex receivers. The caller
must establish address selection, lifetime, the shutdown traversal and
release semantics. The local rule checks the guarded actions and every
notification itself. Unsupported effects and missing paths fail closed.

## Completion and cancellation of nested cooperative futures

For an async function that polls a finite cooperative task, declare the
response and the three services it needs.

```rust
#[contract(ensures(true), progress(
    assumes(runnable_eventually_polled, wake_eventually_delivered,
            external_call_eventually_completes),
    eventually(CompletedOrCancelled)
))]
```

The obligation begins when the executor has a runnable task. It ends
when the outer poll returns Ready or the executor cancels by dropping
the task. Every acquired release marker must be set at that point. A
marker is a local guard with a single exclusive Boolean borrow. The
extractor checks that its actual destructor stores true through that
borrow. A guard created on entry has no release obligation before the
first poll. Forgetting a suspended task violates the executor contract.

The three premises have separate jobs.

| Service | Required behavior |
| --- | --- |
| `runnable_eventually_polled` | Poll a runnable task eventually, unless the executor cancels it. |
| `wake_eventually_delivered` | Preserve the notification across Pending and eventually make the task runnable, unless cancelled. |
| `external_call_eventually_completes` | The task's waker callback returns normally in finite time. |

The model assumes the standard library semantics of `poll_fn`, pinning,
`IntoFuture` on a future, and context access. The executor serializes
polls and destruction. It may coalesce notifications and poll spuriously.
The prime example is a wake inside the first poll, before Pending reaches
the caller. No sleep bound is required. A timer or peer premise alone
supplies no transition or completion proof.

The compiler follows one await per frame through nested async blocks. It
records the saved child type and identity, the pin and context passed to
the poll, the two poll outcomes, and the drop glue. Each suspended frame
must resume at the corresponding poll. Each Ready and cancellation path
must drop every owned field exactly once. Initial and completed frames
must have no outstanding releases.

The leaf must be a local `poll_fn` closure with at most six Boolean
captures and at most 512 MIR blocks. The extractor executes every capture
valuation. It follows branches, field writes and reborrows from the
poll's current context. Each Pending row must invoke that context's
`wake_by_ref` once and lead to another checked row. Ready returns unit.
A lost wake, unknown call, cyclic callback path, unexplained effect or
unresolved child leaves the response open. The proof covers all possible
initial capture values. A counterexample for one of those values can keep
a claim open even if the caller only constructs a subset.

The verifier checks the closed transition graph and finds a repeating
counterexample when each service is withdrawn in turn. Its diagnostic
records the per-frame block paths, Boolean transition table, wake sites
and omission traces. Both AnTT kernels check the temporal composition
over the extracted successor function and compare observed drop effects
against required slots on every terminal path. The compiler adapter and
path interpreter belong to the source correspondence boundary. A cached
response must match the project regenerated from the current extraction.
A successful proof is conditional. It gives no executable or independent
requirements approval.

Run the [live regression](../rust/crates/contracts-cli/tests/rust_response.rs)
inside the pinned proof image after building the compiler wrapper.

```sh
RUSTC_RECEIPT_DRIVER="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --manifest-path rust/Cargo.toml --locked -p contracts-cli \
    --test rust_response -- --ignored --nocapture
```

The test exercises a notification before the first poll, two successive
Pending polls, completion, and cancellation before and after suspension.
It checks fresh and cached reports from separate Cargo builds. It also
removes a wake, changes a release, leaks a guard, repeats a state, changes
the declared response, inserts an opaque await, and withdraws each service.
Each changed program must reject the original sealed response.

## Checking a dependency that takes its state at poll entry

A future may replace its enum state with a terminal variant while it
processes an event. If it returns Pending without restoring a live state,
the next ordinary poll can enter an explicit panic branch. A proof of
cleanup during unwinding cannot rule this out.

For an unannotated dependency, the compiler wrapper looks for an
implementation of the standard Future trait that takes the enum out
of the receiver with `Pin::get_mut` and `mem::replace`. The replacement
must be a fieldless variant. The compiler supplies the discriminants of
all variants, the initial switch and all normal successors. An unexpected
use of the receiver or an ambiguous source for a replacement leaves
the proof open.

For each input variant the verifier follows the control flow to a fixed
point over the block, stored variant and return value. It considers every
arm of later switches. Both kernels check the resulting observations.

| Input | Exit | Required stored state |
| --- | --- | --- |
| Live | Pending | A live variant |
| Live | Ready | The terminal variant |
| Terminal | Direct panic | No further poll allowed |

A matching dependency verdict has an additional
`obligations.poll_state_…` theorem bound to the compiler target, provider,
MIR and transition graph. The ordinary unwind boundary stays in force.
The proof covers the explicit panic branch on normal control flow. It
does not establish the constructor's initial state, correct polling by
callers, termination, wake delivery, cancellation, or panic freedom of
calls and destructors. A workspace caller can still fail the unwind
check. Replaying the dependency group recompiles the provider and
compares the complete verdict and its proofs.

Run the [poll regression](../rust/crates/contracts-cli/tests/rust_replay/poll_state.rs)
in the pinned toolchain image.

```sh
CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_replay -- --ignored poll_restoration
```

### A wrapper that polls a field

A dependency can implement `Future::poll` by pinning one of its fields and
returning the result of polling that field with the caller's context. The
compiler follows the receiver through the field borrow, pin construction,
resolved poll call and return. It accepts a direct return or the standard
`Poll<Result<_, _>>::map_err` with a closure that captures nothing.
Extra calls, receiver writes, substituted contexts and ambiguous dispatch
leave this proof open.

The verifier compares every step with the normal successors and resolved
calls. It looks up the inner implementation by compiler definition and
provider in the same build, reconstructs its state theorem and checks the
receipt against that project. Missing inner evidence leaves the wrapper
without a forwarding theorem.

For each observed inner exit, both kernels check whether a further poll is
permitted by the returned tag exactly when the field is live. The mapped
case takes a premise that the adapter preserves that permission on normal
return. The theorem makes no claim about the error payload. The receipt
records the additional `obligations.poll_forward_…` theorem on the wrapper.
It retains the existing conditions on delegated calls, destruction and
unwind. A caller must still establish that it starts with a live field,
leaves the field alone between polls and stops polling after Ready.

Run the live dependency test in the pinned toolchain image with the same
compiler wrapper as above.

```sh
CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_replay -- --ignored compose_the_verified_field_poll
```

### Constructing a future in a live state

For a wrapper with one enum field, the compiler resolves the returned
type's implementation of `Future::poll`. It traces fresh enum aggregates
through moves into the returned field. It also recognizes a function
that forwards a helper's entire result unchanged. An input supplied by
the caller, an ambiguous write or a borrow of the result prevents this
inference.

The verifier checks the field and both type identities against the
forwarding proof. It follows the normal successors with the temporary,
variant and return slot as part of the state. Two arms that reach a shared
return can carry different variants. Every returning path must start the
future in a live variant. A helper must have a checked proof for the same
poll implementation in the same provider. Cycles without evidence and
chains beyond 32 forwarding calls receive no additional theorem.

Both kernels check `obligations.poll_entry_…` for each accepted constructor.
The claim concerns the value on normal return. A caller still has to
preserve that state until the first poll and respect the returned tag on
subsequent polls. Existing unwind and progress requirements still apply.

Run the constructor and replay tests in the pinned toolchain image.

```sh
CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_replay -- --ignored verify_initial_poll_state
```

### Checking a direct await

In a dependency group the verifier can follow a constructor call into a
workspace coroutine. It checks a local invariant at the point where the
caller pins the saved field for polling.

| Path to the pin | Required evidence |
| --- | --- |
| Initial call | The verified constructor returns a live field. The standard identity conversion moves that value into the frame. |
| Resume | The preceding poll returned Pending. The coroutine saved the matching suspension tag and the dispatcher returns to the same field. |
| Ready | The caller enters drop for this field. This path cannot resume the same value. |

The compiler captures the frame layout and the control flow before
optimization. It traces the saved local across all variants, including
other projections that could refer to the same storage. It checks the
poll context and follows the result discriminant through both branches.
The verifier checks the normal successors, predecessor sets and resolved
calls. It compares the constructor and poll identities and their counts
with the optimized call inventory. The two MIR stages have independent
block numbers.

The workspace pass rebuilds the state, forwarding and construction
projects and checks each receipt. For every matching site both kernels
check the initial and resume cases against those proofs. The mapped case
retains the tag preservation premise. The constructor's verdict records
the additional `obligations.await_poll_…` theorem and identifies the
caller, coroutine, suspension and saved field. A failed caller keeps its
original verdict.

The current check requires a direct constructor, an unaliased field and
an explicit drop on Ready. It proves when a poll is permitted on normal
control flow. It cannot establish that the executor wakes the task or
polls it again, that cancellation releases resources, or that a delegated
call or destructor returns without unwinding.

Run the live test in the pinned toolchain image.

```sh
CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_replay -- --ignored check_direct_await
```

### Resolving calls and drops for an emitted poll

A generic poll can invoke a trait method through a type parameter. Its
source MIR can also contain a drop whose implementation depends on that
parameter. The concrete implementation can differ for each instantiation
of the same coroutine.

For a dependency group built with code generation, the verifier starts
with the emitted symbols for a coroutine that has a checked direct await.
It follows the selected wrapper and field polls through the compiler's
actual substitutions. All three instances must be present in the
consumer's code generation inventory. The caller, dependency, method and
provider identities must agree with the await proof.

The verifier compares the defining crate's generic sites with the loaded
optimized MIR before applying the type arguments. A match requires a
compiler source file identity, byte range, generic type, operation and
cleanup role. A single expression can produce several blocks. The check
keeps every possible pairing, requires equal multiplicity and rejects
conflicting selections. Block numbers can be compared directly only
between the same optimized body before and after substitution.

The report records each attempted mapping under
`rust_builds[].poll_dispatch`. The `sites` list includes the original
block and the candidate concrete edges. The `interactions` list retains
the surrounding calls, compiler shims and destructor edges. A selected
method or glue instance can reside in another compilation unit. Its
`emitted` flag says whether the current consumer emitted it.

Both kernels check `obligations.poll_dispatch_…` for complete direct
mappings. Each selected method must implement the source trait item.
Each drop must match the instantiated place type, including a type for
which the compiler determined that no drop was needed. Both checks
preserve the distinction between normal and cleanup paths.

The theorem identifies the operations to verify. It establishes no
callee postcondition or guarantee that destruction succeeds. Unresolved
operations inside a shim remain visible, as do the original generic
boundaries and the caller's independent obligations. A result for one
emitted substitution gives no credit to other instantiations.

Run the cross-crate regression in the pinned toolchain image.

```sh
CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver" \
  cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_replay -- --ignored resolve_emitted_poll
```

### Cleanup of a boxed trait object

An emitted poll can reach drop glue for a `Box<dyn Trait>` through
several enclosing shims. The compiler can know the box destructor even
when the vtable target for the pointee's destructor remains unknown.
The verifier checks the two continuations of that dynamic drop
separately.

The compiler resolves the box type, its ownership fields and its
`Drop` implementation from the instantiated declarations. The verifier
compares these identities with the projection, receiver and selected
calls in the generated MIR. Every statement, block and interaction in
the box shim must belong to the supported control flow.

| Dynamic drop | If the box destructor returns | If the box destructor unwinds |
| --- | --- | --- |
| Returns | Return to the caller | Resume unwinding |
| Unwinds | Resume the original unwind | Terminate |

Both kernels check that either exit invokes the selected box destructor
exactly once on a copy of the original owner reference. The result is
local to one invocation of the shim. It does not establish that the
dynamic drop ever exits, that the reference is valid or that the
destructor frees memory. The dynamic target stays in `interactions` as
`unknown-drop`. The safety, memory and progress gates retain their
separate obligations.

Inspect `rust_builds[].poll_dispatch[].box_cleanup` for the shim digest,
compiler trace and `obligations.box_cleanup_…` theorem or diagnostic.
Custom allocators, unrecognized layouts and additional effects receive
no theorem. The cross-crate test above exercises a boxed trait object
and a different instantiation with no box. It also inserts a second
destructor call on the unwind path and checks that replay rejects the
modified report even after its checksum is recomputed.

## Checking registration on normal Pending returns

The Rust verifier can check a local ordering property in a synchronous
function returning `Poll` with one mutable `Context` parameter. It follows
the context waker through cloning, a call returning a standard mutex
guard, mutable access to that guard's state, and a branch on its enum tag.
The selected field must receive that clone through `Option::replace`.
The function must explicitly drop the same guard, then the displaced
optional waker, before constructing `Pending` and returning normally.

The compiler identifies the types, methods, fields and return writes.
The verifier reconciles the transfer records with the synchronization
graph and call edges. It requires a unique path to each construction of
`Pending` and follows known drop flags through shared return blocks.
An unknown effect on such a path, an indirect write to the return place
or a second unverified path prevents the entire registration proof.
Both kernels check the order and shared operand identities for each
projected trace. Look for `obligations.pending_registration_` in the
target's conjuncts. Cache replay reconstructs the project from fresh MIR.
The scorecard and feature checks regenerate the theorem and its input
from the recorded origin trace. They reject a missing or mismatched
conjunct and award no additional coverage for registration.

This is a partial correctness result under standard library semantics
and normal returns from the observed calls. It establishes neither which
mutex a helper acquired nor what callbacks do, whether a resolver takes
the field, or whether the task receives a wake. Unwinding, cancellation,
execution of the path and eventual response remain separate obligations.
The check leaves progress and safety classifications unchanged.

Run the live controls with the pinned compiler wrapper and AnTT tools
available in the proof image.

```sh
RUSTC_RECEIPT_DRIVER=/path/to/cpp-contracts-rustc-driver \
  cargo test --manifest-path rust/Cargo.toml --locked -p contracts-cli \
  --test rust_registration -- --ignored --nocapture
```

## Checking notification after publication

The source verifier can check a producer that acquires a standard mutex
guard over an enum with one direct `Option<Waker>` field. The local
obligation starts when the guard factory returns and the protected value
has the variant containing that field. It covers two ways to remove the
registration.

- Take the guarded enum with `mem::take`, test the returned discriminant
  and move the field out of the selected variant.
- Test the discriminant through the guard and call `Option::take` on
  the matching mutable field.

The verifier checks both possible contents of the displaced option. The
producer must write a different variant through the same guard and drop
that guard. For `Some`, the producer must move the stored waker into
exactly one direct `Waker::wake` call. For `None`, it must skip the
call. Both paths must reach a common normal return or go back to a block
on the guard's unique incoming path. A join after the wake is insufficient
because the shared code could issue another wake.

The two kernels check the ordering, operand identities and variant change.
Look for `obligations.waker_resolution_` among the target's conjuncts.
Each build records the resolver paths in `resolutions` and the poll paths
in `registrations`. Where a unique slot exists, compare the declaration,
provider, concrete type fingerprint, discriminant and field within that
build. Equal descriptors establish a common field definition. They cannot
establish that a caller used the same mutex or that the field retained
its value between the two calls.

This result assumes normal execution, including normal returns from any
payload clone and previous-state destructor. It covers direct calls on
the checked paths. Callbacks, the meaning of the new variant, selection
of a particular slot, iteration coverage, unwinding, cancellation, eventual
delivery and scheduling remain separate obligations. The theorem adds no
credit to safety, functional or progress counts. The registration test
above exercises both forms, including repeated polls and changed producers.
