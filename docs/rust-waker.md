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

Run `cargo test --manifest-path rust/Cargo.toml --locked -p contracts-verify -p contracts-scylla` in the pinned proof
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
