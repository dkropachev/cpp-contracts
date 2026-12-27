# Rust interference and internal wait cycles

[Protocol](../cpp_contracts/rust_frontend/interference.py) names compiler
definitions, shared resources and service providers. The [regression
test](../tests/test_rust_interference.py) adds a callback, a blocking
bounded sender and a suspended future to the
[reservation fixture](rust-concurrency.md).

Use `analyze_interference(inventory, policy)` to inspect an existing
`inventory_rust` result. It raises `ValueError` on unsupported
synchronization. For a fresh proof call
`verify_interference(manifest, policy, toolchain_lock, output, tools,
package=package, target_dir=target)` from
[interference_proof.py](../cpp_contracts/rust_frontend/interference_proof.py).
Supply an unused output directory, pinned proof tools and optional adapter
files in `context`.

## Contract and scope

* `tasks` maps roles to exact definition paths. Selected calls are joined
  by compiler definition hash. At entry, tasks hold no locks besides
  those accounted for by their callers.
* `locks` maps each task's symbolic mutex receivers to order classes.
  A concrete mutex always has the same class across loop iterations,
  callbacks and teardown. Independent mutexes can share a class when
  they are never nested. The client establishes allocation identity,
  reference validity and the association of each protected value with
  one concrete mutex throughout concurrent use.
* `calls` maps a crate and compiler callee path to every possible wait or
  reentry target. Where the compiler supplies a collection implementation,
  bind the concrete method path. Include callbacks, closures and implicit operations
  inside summarized calls. An empty tuple promises no such dependency.
  `drops` supplies the union for implicit destructors per task.
  Summaries also promise no escaping guards, unprotected conflicting
  accesses or unlisted changes to synchronization state. Opaque operations
  without summaries block verification.
* `services` lists local providers for each queue, callback or other
  service. Include all local dependencies even when only one is needed.
  An empty provider list assumes an independent external service.
  Every internal wait must depend on an owner or provider in this graph.
  Rule out abandoned resources and missing producers separately. A
  saturated channel may depend on a receiver that needs a lock held
  by the sender. Such a cycle blocks the proof.
* `awaits` assigns each lowered future type to its service. The compiler
  links poll, pending return, resume and cancellation paths. The checker
  unions possible calls and waits for each frame. It rejects direct mutex
  synchronization in a frame and saved guards. The caller rules out
  guards hidden in opaque captures and returned values. Normal synchronous
  helper calls can use locks internally.
* `atomics` binds AtomicU64 receivers to modification orders. A relaxed
  load only nominates a candidate. The checker requires an acquiring
  fetch-or and a releasing fetch-and on each word. The [one-bit
  model](rust-concurrency.md) requires matching masks, RMW release
  sequences and an independently checked winner test. Only the acquiring
  winner can use the previous reset. A successful lock also acquires
  writes published at the previous unlock of that concrete mutex.
* `publication` identifies registration and scan, with publication and
  observation events for each. The checker binds the order of both
  publications, SC fences and observations, the registration read under
  lock, the scan lock after observation and the shared lock class. It
  compares direct OnceLock receiver origins. For indirect events the
  client binds locations and call semantics. Visibility requires coherent
  one-way publication and a scan that locks the same concrete mutex on
  discovery. The client checks that condition and the guarded state changes.

The checker includes every normal path and the prefix leading to each
diverging panic call. A task may block before it reaches that call. A
prefix can end with live guards and gives no guarantee about panic hooks,
unwinding or poisoning. Normal returns and loop backedges require an empty
guard stack. The same receiver classes and summaries must apply on
reentry. Shared access here covers guard borrows and projected stores.
The result excludes arbitrary data invariants of opaque callees.

## Proof and diagnostics

The trusted adapter collects program paths, checks receiver origins and
emits a finite relation containing every possible wait by a task and every
dependency of every held lock. Services add edges to their providers.
[Interference.antt](../cpp_contracts/verification/Interference.antt) checks
the generated path derivations and strict rank increase on every edge.
Induction on a nonempty chain excludes cycles of any length. Induction
on a reachable access shows that its guard is live. Mutual exclusion
then excludes conflicting accesses to that cell by different tasks.
[Memory.antt](../cpp_contracts/verification/Memory.antt) covers the two
fence orders, mutex handoffs and weak-fence countermodels.

The report separates source correspondence from the safety model. Both
kernels replay the named declarations. Fresh extraction after replay must
reproduce the evidence and generated theorem source. A compiler or proof
tool failure leaves a `tool-error` report. Unknown effects yield
`unsupported`. Failed ordering requirements or a possible cycle yield
`violated`. A cycle in this conservative graph may be infeasible.
`lock_interleavings` searches complete lock projections for a stalled
schedule. It excludes panic prefixes because they can end with live guards.
Check the feasibility of its branch prefixes separately.
A search limit never counts as success.

An acyclic internal dependency graph allows unbounded contention,
scheduler starvation and an external service that never responds.
No temporal fairness or eventual completion theorem follows.

## Reproduction

Use the pinned proof image for the Python suite and the Rust toolchains
for stable and Miri execution.

```sh
python3 -m unittest tests.test_rust_interference tests.test_rust_synchronization tests.test_rust_concurrent -v
cargo +stable test --manifest-path tests/fixtures/concurrency/Cargo.toml
cargo +nightly-2026-08-20 miri test --manifest-path tests/fixtures/concurrency/Cargo.toml
```

For [#160](https://github.com/dkropachev/cpp-contracts/issues/160), use the
driver fork's `experiments/cpp-contracts` checkout with
`contracts/test_stream_interference.py`. The reference run used Linux
x86-64, the default dev build, the [#154 lockfile](rust-coverage.md)
and the production sources at `c942a3cb`. Mount the clean fork at
`/driver`, its writable ignored `build` directory at `/driver/build`
and the verifier at `/workspace` in the pinned image.

```sh
PYTHONPATH=/workspace python3 /driver/contracts/test_stream_interference.py \
    /driver/build/interference --lock /workspace/environment/toolchain.lock.json
```

Thirteen selected definitions gave 44 normal paths and frames, 12
prefixes before panic and 43 distinct dependency edges. A single
registration visited three lock
states. The competing registration, completion, shutdown and cancellation
search visited 80 states. Direct and saturated channel routes were
checked separately against the driver protocol. Reversing the nested
order in a recompiled source copy left two tasks waiting on each other's
mutexes. Weakening one registration fence permitted two stale observations.
A reentrant clone contract also produced a cycle. These observations apply
only to the selected definitions and stated contracts.
