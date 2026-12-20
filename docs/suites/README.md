# Source proof suites

The suite runner is development infrastructure for issue 12. No complete core
Seastar suite is accepted. The actual Seastar integration probe has checked a
scalar source contract with AnTT and both kernels; its MIR correspondence and
source-linked outcome remain unproved. A scalar probe does not demonstrate gate
state, ownership, cleanup, cancellation, futures, coroutines or shard transfer.

`cpp_contracts.suites.run_suite` invokes the shared `verification.verify` API on
fresh actual C++ inputs. It has no historical-report or handwritten-program
input and does not implement another extractor, model, parser or checker. A
concrete installed strategy uses the shared strategy protocol. Full verification
is mandatory; source-contract assessments cannot pass the suite. Outputs must be
fresh directories inside the original source's `build` directory. The complete
IR, typed contracts, bindings, generated programs and checker receipts remain in
`verification/`. Input changes are checked by the shared verifier; suite plan
and implementation changes are also checked before its report is written.

A `Suite` declares required semantic areas and canonical target/profile `Case`
records. Each area needs a positive case. A negative case requires the verifier's
`violated` outcome, checked concrete counterevidence, and checked independent MIR
correspondence. A timeout, unsupported target, absent tool, failed proof, or
unexamined profile cannot pass a negative case. Conditional positives must name
exactly their allowed external assumptions. Incomplete internal bodies and
internal callee axioms cannot pass. Case labels organize reviewed obligations;
labels do not establish that a theorem covers an area. Review must inspect the
actual typed clauses, theorem, state relation and dependency closure.

The report retains canonical source locations, dependency status, source
obligations, assumptions, trust, all profile statuses and pending annotation
backlog. Suite `passed` means its declared positive/negative cases match fresh
checked verifier results. It does not mean whole-library verification. Progress
always remains separate and unproved in this safety runner, with any proposed
scheduling/fairness/environment premises listed explicitly. No eventual future
completion, termination or cancellation delivery follows from a safety proof.

The policy regression tests deliberately use synthetic input records to test
rejection of incomplete evidence. They are not proof results or backend
acceptance. Actual integration evidence must come from the real common driver
and retained source and tool inputs.

## Required Seastar cases

The consumer manifest belongs in `dkropachev/seastar`, alongside the actual
sidecars/models. The reusable runner does not hardcode C++ class names or replace
internal source definitions with intrinsics. Original issue 12 still requires:

| Area | Required actual source proof | Current dependency boundary |
| --- | --- | --- |
| Gate closure and accounting | `gate` enter/leave/close state, owner shard, waiter and cleanup relations; preserve issue 6's ready clauses | Record/heap/async semantics and complete internal closure pending |
| Semaphore accounting | Actual count, wait-list and units acquisition/release, including failure/cancellation | Template/record/container/async support pending |
| Cancellation | Actual abort subscriptions, at-most-once callbacks and resource cleanup | Callback/container/exception/async support pending |
| Future completion | Actual promise/future state and continuation semantics | Checked issue 11 strategy and source correspondence pending |
| Cleanup | Actual normal and exceptional RAII cleanup and ownership transfer | Issue 10 generic store/lifetime strategy and independent emitter pending |
| Coroutine lifetimes | Actual expanded coroutine frames, suspension/resumption and destruction | Checked frame semantics pending; explicitly unsupported today |
| Shard ownership | Actual transfer, delivery, cleanup and owner-shard constraints | Checked issue 11 message/scheduler semantics pending |

Every demonstration needs its canonical ID, actual source revision and obligation
locations. Positive and incorrect fixtures, native differential traces,
source/contract/dependency/model/profile/toolchain invalidation, supported profile
and trust reports, annotation backlog, and separate progress premises are still
mandatory. The eventual suite must integrate issue 13's retained CLI/CI artifacts.
The scalar integration probe is useful development evidence only.

## Configured stateful-source integration checkpoint

The fork now retains actual configured include-only contexts and adjacent
sidecars for the gate and semaphore headers. The configuration adapter checks
the original header-probe manifest, full compilation context and original
header/probe hashes. It refreshes generated bindings with the shared parser and
canonical identity APIs; it does not alter ready clauses or model meanings.
Two pending gate constructor identities were explicitly migrated because the
real `SEASTAR_SSTRING` configuration uses a different canonical string type than
the earlier standalone smoke context. The fork retains that migration record.

Actual lifetime extraction found 41 gate and 77 semaphore functions and passed
annotation lint for both headers, while reporting every complete function
unsupported. The first source-located gate blocker is its default member
initializer at `gate.hh:76`. Semaphore members require template specialization
rules, including `try_wait` at `semaphore.hh:453`. Subsequent generic record
subobject, object-layout, root-state and ownership-predicate semantics also
remain required. These are concrete integration diagnostics, not source proofs
or satisfaction of any required semantic area. Shared source assessments keep
unsupported and pending states visible and remain globally unproved.

## Published selected-definition integration

The suite branch now consumes the published shared selected-definition and
lifetime APIs (issue 9 `fe84cfd4`, issue 10 `ba81a618`, additive composition
`e8a7d62`). Shared owner implementations are preserved exactly. The full suite
runner still calls full `verify`; component extraction and native observations
cannot satisfy its positive or negative cases.

The fork's next actual component calls original
`seastar::deferred_action<CountAction>` constructor, move, cancellation and
destructor paths. Its four actual callers have ready callback-count statements
for normal cleanup, cancellation, move and exceptional unwinding. Actual shared
selection resolves three Seastar definitions with concrete native USRs and
canonical source IDs. Template rules and authoritative automatic user-destructor
admission remain unsupported. The native ASan/UBSan supplement observes the
expected 1/0/1/1 counts; no source theorem or MIR check was invoked.

The fork's `contracts/core-suite/source-obligations.md` maps all seven required
areas to original source bodies and their state/dependency obligations. It is
an incomplete source plan, not an accepted suite or model-only substitute.
Generic fixture results do not fulfill actual Seastar requirements. Full issue
12 remains incomplete and globally unproved; review cycles remain zero.
