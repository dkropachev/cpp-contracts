# Composing progress through nested Rust futures

A Future can keep returning Pending after its child resolves. Even when
every child finishes, a loop creating immediately ready children can
prevent the enclosing poll from yielding. The [composition checker](../cpp_contracts/rust_frontend/nested.py)
checks the entire continuation for these behaviors.

## Deriving a plan

See the [compiled examples](../tests/test_rust_nested.py) for a direct
await using the [owned waker protocol](rust-waker.md) and a model of a
spawned child using a FIFO channel. Call
`verify_nested(derive, toolchain_lock, output, tools, context=...)` from
[the verifier](../cpp_contracts/verification/nested.py). Supply a new
output directory. The file-backed adapter `derive()` must independently
select and re-extract its Rust bodies each time. Pass any additional
adapter files in `context`.

The adapter returns the following four objects in order.

1. A composed [transfer input](rust-async-refinement.md) with a single
   progress claim named `outer`. The trigger is entry and the goal is one
   of the declared terminal observations. A terminal can denote an error
   or cancellation. The theorem concerns termination and makes no claim
   that the payload is correct.
2. A map from each actor to all services or other actors it can wait for.
   Include service providers even if they have no outgoing dependencies.
3. Each concrete justice name mapped to a pair of waiting actor and
   provider. The map must cover exactly the declared justice conditions.
   A matching dependency edge must exist. Each justice condition has an
   environmental premise describing its scope.
4. Optional fresh [interference evidence](rust-interference.md) from
   `analyze_interference` on the same Rust inventory. Use the same names
   for common actors and resources. The union of the wait edges must have
   a strict rank, including dependencies via locks and callbacks. Mutual
   promises of eventual service cannot close a proof.

The adapter owns path selection, external contract meaning, alias and
argument correspondence, entry invariants and the completeness of
declared service dependencies. An opaque operation requires a contract.
The checker cannot infer the actual providers from natural language.
A caller that supplies arbitrary transition tables has only a theorem
about those relations. Source coverage extends only to the paths checked
by the adapter. No rule consumes a saved child verdict.

## Composition rules

* `sequence(parts, entry, links, caller)` imports both sides of every
  child relation with separate state and premise namespaces. Each link
  sends a pair of stage and result label to the next stage. Unlinked
  outcomes remain terminal. `from_state` selects a reachable suffix when
  an adapter has established the corresponding entry state. The adapter
  must justify any restriction, including which result the preceding
  stage actually supplies. A child justice set counts every edge outside
  that invocation. On an infinite stay within a child only that child's
  own justice can force progress. Infinite returns to a child through the
  outer loop still require a global proof.
* `nested` requires the actual async constructor, capture order, and the
  [frame ownership check](rust-future-frames.md). For each suspension
  variant supply a pair of an independently reviewed `AwaitContract` and
  the child input. Set the contract's producer to the compiler definition
  path. Select its exact async frame by source role, the child entry state
  and the complete map of terminal states to outcomes. The checker matches
  this policy to the lowered type, compiler-selected frame and both sides
  of the relation. A permit grant is insufficient if the call still owes
  a response. A fresh `std::future::Ready` takes its full type and an
  `immediate` summary. Other external future types are unsupported at
  this boundary. The adapter binds arguments and instantiations. Every
  child completion continues through the enclosing Ready arm. The
  reserved `cancelled` result propagates cancellation instead. Promotion
  and lowering must agree on the intervening calls, branches and targets.
  A cycle between poll sites blocks extraction. Synchronous calls and
  drops still need explicit normal-return and CPU service premises.
* `immediate` models an initially ready value. `service` adds a named
  environmental obligation to leave a specified waiting region, including
  any replacement polls. It must describe an external service. For a
  pending owned wait the resolver is distinct from delivery of the
  current waker and the eventual repoll.
* `channel` covers one send or receive. The operation has a direct
  outcome, a waiting phase on a full or empty channel, and closure. The
  library contract preserves a grant or closure, replaces the waker and
  retains a wake racing registration. The environment owes service for
  this particular waiter. FIFO ordering alone cannot move a queue if its
  counterpart never runs.
* `spawn_join` covers a single spawn followed by waiting for the handle.
  A scheduled child executes its full contract. Its result can be observed
  immediately or delivered by a join wake. Neither the spawn nor the
  runnable parent implies that the child returns.
* `select_drop` covers an owned child against an optional stopper. The
  child contract must expose Ready and cancellation at legal suspension
  points. A stopper win cancels that child. A child win cancels the
  stopper. Both routes drop the loser before completion. The external
  selector must poll the child fairly until either branch wins. Drop must
  terminate. This rule excludes detached losers and makes no claim about
  later cleanup by other owners.

## Checks and scope

`spec.json` contains the combined plan. `report.json` retains the enabled
actions, decreasing ranks on every silent edge, service dependencies and
individual omitted-justice diagnostics. The finite search requires a
reachable trigger and a fair continuation after every prefix. Violations
include a path and a repeating cycle. Even an unfair silent cycle must
be excluded independently. The transfer proof checks simulated steps,
terminal agreement, projection of fairness, unconditional internal
progress and the outer temporal conclusion through both AnTT kernels.
The derivation is rebuilt before and after kernel replay.

A passing result is conditional. It does not bound elapsed time, prove
executor fairness, or establish executable preservation. Run
`python3 -m unittest tests.test_rust_nested -v` in the pinned proof image.
The controls include a removed wake, a retained obsolete waker, an
immediately ready loop, a missing drop, an unfair silent loop and a
circular service dependency.
