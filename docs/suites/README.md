# Source proof suites

The suite runner is development infrastructure for issue 12. No complete core
Seastar suite is accepted. The actual Seastar probes have checked a scalar source contract and four original
deferred-action caller components with AnTT and both kernels. Their MIR
correspondence and source-linked outcomes remain unproved. A scalar probe does not demonstrate gate
state, ownership, cleanup, cancellation, futures, coroutines or shard transfer.

`contracts-verify` / `contracts-seastar` (`contracts verify --suite` and `contracts seastar suite`) invokes the shared verification engine on
fresh actual C++ inputs. It has no historical-report or handwritten-program
input and does not implement another extractor, model, parser or checker. A
concrete installed strategy uses the shared strategy protocol. Full verification
is mandatory; source-contract assessments cannot pass the suite. Outputs must be
fresh directories inside the original source's `build` directory. The complete
IR, typed contracts, bindings, generated programs and checker receipts remain in
`verification/`. Input changes are checked by the shared verifier; suite plan
and implementation changes are also checked before its report is written.
The [API and report contract](api.md) specifies its arguments, selection and
evidence semantics, retained artifacts and CLI integration boundary.

A `Suite` declares required semantic areas and canonical `clang:<64-hex>`
target/profile `Case` records. Each area needs a positive case, and suites can
enforce per-area negative fixtures (`require_negative_per_area=True`);
`validate_core_seastar_suite` enforces all seven `CORE_SEASTAR_AREAS`
(`gate-closure-accounting`, `semaphore-accounting`, `cancellation`,
`future-completion`, `cleanup`, `coroutine-lifetimes`, `shard-ownership`) with
both positive and negative regression fixtures. A negative case requires the
verifier's `violated` outcome, source or kernel refusal (never contradictory
all-checked source/kernel receipts), checked concrete counterevidence with
explicit arguments plus AnTT elaboration and both-kernel receipts, checked
independent MIR correspondence, and a checked backend verdict action graph. A
timeout, unsupported target, absent tool, tool error, dirty working tree,
missing source obligation location, failed proof, or unexamined profile cannot
pass a case. Conditional positives must name exactly their allowed external
assumptions. A negative case may declare the external assumptions on which its
checked violation depends; its binding must match that list exactly. This does
not make the violation unconditional or remove the counterevidence and MIR
requirements. Proved positives cannot declare such assumptions. Incomplete
internal bodies, missing/unsupported transitive dependencies, and internal
callee axioms cannot pass. Case labels organize reviewed obligations; labels do
not establish that a theorem covers an area. Review must inspect the actual
typed clauses, theorem, state relation and dependency closure.

The report retains canonical source locations, clean revision and full
per-case provenance bindings, transitive dependency audits, suite-wide
`incomplete_dependencies` and `dependency_summary`, source obligations,
assumptions, trust, all profile statuses, `area_coverage`,
`core_seastar_coverage`, pending `annotation_backlog` with `backlog_summary`,
and strictly non-certifying `differential_traces` summaries.
`validate_suite_provenance` and `invalidated_cases` verify retained report
provenance and pinpoint invalidated cases whenever source, contracts,
dependencies, IR/models, strategy, profile, toolchain, proof tools, or suite
implementation change. Suite `passed` means its declared positive/negative cases
match fresh checked verifier results. It does not mean whole-library
verification. Progress always remains separate (`discharged_by_safety_suite:
false`) and unproved in this safety runner, with explicit progress obligations
and any proposed scheduling/fairness/environment premises listed explicitly. No
eventual future completion, termination or cancellation delivery follows from a
safety proof.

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
| Cleanup | Actual normal and exceptional RAII cleanup and ownership transfer | Four original deferred-action source components checked; independent MIR, native boundary and wider ownership coverage remain |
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
selection initially resolved three Seastar definitions and stopped at template
and automatic destructor rules. Published generic support now resolves complete
original caller closures and their actual destructor/callback/builtin evidence.
A fresh clean-revision run checks all 16 source-component roots, with equal
initial/final IR and both full native receipt sets. The native ASan/UBSan
supplement remains finite evidence; independent MIR has not been invoked.

The fork's `contracts/core-suite/source-obligations.md` maps all seven required
areas to original source bodies and their state/dependency obligations. It is
an incomplete source plan, not an accepted suite or model-only substitute.
Generic fixture results do not fulfill actual Seastar requirements. Full issue
12 remains incomplete and globally unproved; review cycles remain zero.


## Current partial source milestone and cancellation obligations

The source-only cleanup milestone uses exact clean Seastar revision
`a090d791793d673c120dcd3752747ddc59c6476d`. Four original included guard callers
retain their original requires/ensures/throws/modifies clauses and 1/0/1/1 exact
outcomes, including every environmental exception-storage case. An isolated
wrong postcondition 1→2 receives actual source-theorem refusal and an independently
checked typed model counterexample; it is not a certified source violation.
Original full Code and input domains match the positive fixture. Both outcomes
remain globally unproved without independent MIR, and native return-unwind
acceptance remains false.

New runtime receipts retain actual immutable 7702 created/running/terminal
image, CID, PID and resource observations. They do not retroactively repair the
earlier owner10 tag-only image-attestation and unknown source-Git gaps. The
installed high-level strategy now transports native lifecycle owner/receipt
evidence. The development component recipe cannot pass this runner's
full-verification policy.

The actual original abort_source header now has 22 pending adjacent contracts,
with typed partial constructor fields and query purity permissions. Callback,
intrusive list, reentrancy, self-destruction, exception, ownership and termination
obligations remain explicit. Pending clauses and getter permissions are never
body axioms or cancellation acceptance. All seven original issue 12 areas,
full MIR/freshness/negative/profile/trust/backlog/progress and CLI/CI integration
remain required. Review cycles remain zero.

## High-level cleanup integration

Lifetime composition `06ab2b8` provides installed `LifetimeEvidence` and canonical
`checked_targets`. The companion Seastar integration plan preserves four
original cleanup callers, all eight first-party rows, three selected Seastar
bodies and the instantiated user destructor. Selection limits proof dispatch;
complete source/contract/IR freshness and unselected rows remain intact.

A separate full check of the original `cleanup_move` target returned success
for all nine driver checks, with a conditional selected result and incomplete
global status. Named MIR/provider inspection and native compiler adequacy remain
pending. This is not a complete suite result. Applying the installed collector
to all four original callers remains planned.

Thirteen host policy/consumer tests pass. These synthetic or mocked checks
do not establish source or MIR acceptance. All seven semantic areas and the
remaining source-preservation, negative, freshness and progress obligations
remain required.

### Borrowed declaration paths

The borrowed declaration path checker in `contracts-frontend-cpp` checks a path
in a reviewed map of concrete record declarations. Supply the canonical
receiver ID, method ID, original parsed buffers, an independent record-map
digest and the ordered edges. A base edge uses the canonical base record ID.
A field edge uses the field USR. The path ends at a field. The reader checks
the source extent, full buffer and slice digests, nonvirtual receiver method,
owner identity and declared qualifiers. Its current scope requires exact
canonical spelling at each intermediate record edge.

This is a declaration check. It cannot infer which path the method actually
uses, the live union alternative, a valid borrow, initialization, runtime
access rights or the owner shard. It cannot establish that an unlinked field
is scalar. Those obligations remain open even when the path matches.
The reader leaves owning construction and destruction rules unchanged.

### Field references in borrowed methods

Use `observe_borrowed_member` with the same record pin and path, an inline
method definition, its body container, an exact occurrence ID and a separately
reviewed digest of `[container, callable_record]`. The reader checks the full
preorder forest, including root children outside the body. It requires a leaf
`MemberRefExpr` in the method body and checks its referenced declaration against
the first field of the path. Repeated metadata may occur at different tree
positions. Only the selected occurrence identifies the source expression.

For a reference to `_stopped`, the first edge binds the field in the method.
Any subsequent optional payload edges describe the record layout declarations.
The reader leaves the runtime receiver, private access, aliasing, lifetime,
initialization and correspondence with emitted code unresolved.

Use `observe_borrowed_chain` for a nested expression such as
`_M_payload._M_engaged`. Supply one occurrence ID per field in receiver
order. The reader checks the enclosing member expression and source range
for each step. It retains intermediate single-child `UnexposedExpr` nodes
that reference the same input field. Their cast semantics remain unresolved.
Base edges between those fields still require distinct nonvirtual declarations
and matching canonical types.

`observe_borrowed_calls` connects a sequence of inline bodies to a final
member expression. Supply a reviewed digest per body, the selected call
occurrences and the terminal fields in receiver order. Each call must be a
no-argument call to a const method on a field or a nonvirtual base of
`this`. Both the call and the bound member reference must identify the same
reviewed callee. The reader keeps the receiver expression and any intervening
wrapper for further checking. It leaves implicit conversions, authority to
access the base, object identity and runtime behavior unresolved.

### Discarded counter updates

The lifetime lowerer handles discarded prefix and postfix increments and
decrements on direct implicit receiver fields of nonvolatile unsigned int,
long or long long at 32 or 64 bits. The emitted program loads the same
field, adds or subtracts one modulo its width and writes it back. A consumed
result, an explicit receiver or a narrow operand needing promotion stays
unsupported. The borrowed fixture checks the branch, return and unchanged
neighboring field at both wrap boundaries. In particular, incrementing the
maximum count yields zero. A mathematical count contract still needs a
separate bound or counterexample. Caller authority and source certification
remain unresolved.
