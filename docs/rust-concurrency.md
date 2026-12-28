# Rust reservation and shutdown safety

The [fixture](../tests/fixtures/concurrency/src/lib.rs) implements one bit,
its protected slot and two publication locations. The compiler selects its
operations. The native Rust adapter in `contracts-frontend-rust`
interprets their MIR effects. Its output is a finite concrete system and a
separately defined abstract ownership protocol for the
[trace transfer checker](rust-async-refinement.md).

## Scope and caller contract

Start with a clear bit, a free slot, an empty tracker and both OnceLocks
uninitialized. Use the same reservation object throughout. Only the winner
installs a fresh nonzero generation. The holder serializes take and cancel
and stops using the handle once cancelled or delivered. A true return from
take, cancel or complete authorizes exactly one call of release after unlock.
A scan runs once. Other claim attempts, incoming completions and release can
race with it. After shutdown the final owner may destroy an idle object or
its abandoned reservation once no concurrent operation can access it. No
panic, poisoning, generation wraparound or external mutation is modeled.

These are **caller obligations of this fixture**. The checker derives the
return values and their effects. Its client must separately establish cleanup
invocation and ownership of references in a larger program. In particular,
a wire protocol carrying only an ID needs a transport contract excluding a
previous generation's response after reuse, or an equivalent checked filter.
This fixture compares the supplied generation explicitly.

## Memory model

* Each AtomicU64 has a single modification order. An RMW reads its immediate
  predecessor and updates the word indivisibly. An Acquire fetch-or wins
  precisely when the returned word has that bit clear. A Release fetch-and
  with the complemented mask publishes the reset. All intervening changes
  must be RMWs, so release sequences carry the reset to the next acquiring
  winner. For any one bit an operation on another bit is the identity.
* A relaxed scan may nominate candidates. No such load confers ownership.
  If all writes happen before the loads and there is no concurrent change,
  reading every word full proves exhaustion. Otherwise a scan can read the
  first word full, race with a clear of that word and a claim filling the
  second, then read the second full. There need never be a full snapshot.
  The `scan_words` helper distinguishes these conclusions. Its caller supplies
  the stable snapshot and must justify the happens-before condition.
* A successful MutexGuard excludes all other holders on the same mutex.
  Unlock is release and the next successful lock acquires those writes.
  The slot lock spans each critical section including a nested tracker update.
  The model contracts each such section to one step. No reader outside that
  discipline observes an intermediate write. Claim, install, retirement and
  atomic release remain distinct steps.
* Each OnceLock publishes at most once and never resets. A successful read
  or repeated initialization acquires the published value. We model a miss
  as coherence-before the successful publication on the same location.
  This is an explicit implementation premise about the synchronization
  underlying OnceLock, including the in-progress case.
* Both SeqCst fences participate in one total order. A miss following a
  reader's fence, coherence-before a publication preceding the other fence,
  orders the reader's fence first. Two misses therefore require a cycle.
  If scan sees the slot and locks first, its unlock carries closure to the
  subsequent registration. If registration locks first, scan sees its write.
  With either fence weakened, two misses and a skipped lock are permitted
  absent further synchronization.

[Memory.antt](../rust/crates/contracts-antt/antt/verification/Memory.antt) checks the bit
projection for an arbitrary sequence of other-bit operations, the two fence
orders, and both lock orders. It also constructs both weak-fence witnesses.
These theorems are conditional on the stated Rust and library semantics.

For a cross-task proof that includes callbacks, channel waits and teardown,
see [Rust interference and internal wait cycles](rust-interference.md).

## Source and proof boundary

For a conditional source verdict use
`verify_concurrency(manifest, toolchain_lock, output, tools, package="reservation")`.
This wrapper re-extracts the named Rust functions before and after checking
the transfer. It records the selected Rust compiler and adapter file hashes.

The lower-level `derive_concurrency(bundle, units, tools)` takes one extracted Rust
profile and a role-to-unit mapping for `claim`, `install`, `cancel`, `complete`,
`take`, `release` and `scan`. The fixture defines the supported field layout
and signatures. The adapter binds the atomic mask and decision, guard
receivers and projections, generation comparison, tracker writes, publication
closures and fence positions. Unknown effects block derivation. The reusable
`guarded_paths` helper admits an exclusion predicate only for independently
discharged infeasible paths. The fixture excludes none.

The concrete system distinguishes fresh ownership, installation, abandoned
tracking, delivery, retirement and reuse. Each claim renames a fresh
generation to current. A completion may match the stored tag or differ from
it at any point, including while the slot is free. A stale result must be
inert. A shutdown publication can intervene before installation. The model
overapproximates the scan of a nonwaiting slot by permitting either discovery
outcome. The abstract protocol has a fixed unsafe terminal and a separate
transition table. The kernel checks simulation and absence of unsafe states
in the concrete projection. The trusted adapter constructs the state space
and classifies failed observations. Compiler extraction, this interpretation
and the mapping of API roles remain outside the kernels. No scheduler fairness,
progress, executable preservation or whole-program conclusion follows.

## Separate checks

Run these from the repository root.

```sh
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-frontend-rust -p contracts-verify
cargo +stable test --manifest-path tests/fixtures/concurrency/Cargo.toml
cargo +nightly-2026-08-20 miri test --manifest-path tests/fixtures/concurrency/Cargo.toml
```

The first command uses the pinned proof image in CI. Both kernels check the
positive transfer and the separate memory rules. A broken Rust operation
creates a reachable fault and AnTT rejects the false invariant at elaboration.
Unsupported operations fail earlier during interpretation. Cargo interleavings
and Miri are separate executions and sample schedules.
