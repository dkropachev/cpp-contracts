# Asynchronous source development

Issue 11 is incomplete. This package is development infrastructure; it does not
produce a proved asynchronous safety, correspondence, or progress result.

The branch integrates accepted main `df8f3da` without changing its shared
inventory, IR, lifetime, verifier, CLI or reports. The
[acceptance map](acceptance.md) separates the retained checked model results from
the remaining C++ source relation, allocation-omission eligibility, final
freshness, independent MIR and progress requirements. Integration checks on the
host do not refresh historical source or proof receipts.

The miniature fixture runtime has one shared completion state and one message
slot. Its promise, future, continuation, cancellation, enqueue, receive and
ownership-transfer functions are actual C++ definitions. They are extracted as
ordinary canonical callees through the shared lifetime extension. Their names
and class names carry no semantic privilege. In particular, the deliberately
broken sender cannot inherit the correct sender's guard or ownership update.
The resource is an actual scalar heap allocation, accessed after a successful
transfer and released by cancellation or destruction. Owner-shard fields encode
the miniature runtime's explicit access policy; they are not facts inferred
about the Seastar allocator or runtime.

The explicit fixture guards throw unsigned error codes on wrong-shard access,
duplicate completion, completion after cancellation and invalid resource
transfer. Compiled outcomes and source-IR reference outcomes are differential
evidence only. No failed proof is classified as a confirmed bug, and no trace
comparison certifies source correspondence.

Async extraction validates the lifetime IR once through the shared extractor,
then checks the artifact fingerprint, implementation identity and coroutine
evidence. Inspection, assessment and reference traces each revalidate the
entire artifact and use the result returned by `validate`. The artifact must
be a plain dictionary containing only built-in JSON values with plain string
keys. Containers may share subtrees, but cycles raise `IRError`.
Subclasses are rejected at every level because custom lookups or
finalizers can change the IR after validation. Keep the artifact unchanged
during each call. Each trace passes the checked IR directly to the lifetime
machine.

Actual C++ coroutine fixtures use `co_await`, `co_return`,
`std::coroutine_handle`, initial and final suspension, and a guard whose lifetime
crosses suspension. Native cases exercise normal resumption and cleanup,
destruction of a suspended frame, and destruction before the first resume. The
capture adapter runs inside the same shared libclang parse as source extraction,
using canonical identities and exact parsed source bytes. It records the actual
expanded coroutine AST, including compiler-synthesized calls, while the owning
translation unit is alive. It does not generate a hand-written suspension model.
Default source admission for those functions remains explicitly unsupported until frame storage, suspension,
resumption, cancellation and cleanup have checked semantics and correspondence.
The [native frame implementation status](native-frames.md) records the installed
selected-constructor transaction, typed partial frame copies/promise construction
and checked generic control rules. The [coroutine integration plan](coroutines.md) records concrete language nodes,
storage transitions, canonical call roles and the remaining shared-helper boundary.
The current source map follows actual referenced definitions transitively and
captures explicit lexical and awaiter-temporary destructors. Native temporary
cases also cover ready awaits and boolean suspend calls that decline suspension.
The shared Lowerer supplies its exact active profile, inventory compilation
context, translation unit, working directory, parse arguments and parsed
dependency hashes. The async adapter requests a private copy on first access,
so ordinary functions that never read the context skip the copy. Coroutine
capture and borrowed entry boundaries still receive the complete snapshot.
Capture copies those values and joins them to that profile's
canonical function observation. The exact source-buffer hash must appear in the
active dependency snapshot. Older shared extractors that do not supply this API
are explicitly labelled context unavailable; merged observations are never
guessed to be the active context.

Distinct Promise and Future fixture records also share borrowed local scalar
storage through explicit pointer fields. Their constructors, destructors,
completion, cancellation, abandonment and consume-once guards are ordinary
source bodies. The shared lifetime strategy can check their source-IR model
components, while the full source-level theorem remains unproved.

The component tests use the shared actual-source assessment API and generic
lifetime algebra. They check `distinct_handles(input)` returns `input` for every
unsigned machine input, cancellation throws unsigned payload 64, and promise
abandonment throws payload 63. All environmental vectors are covered, including
the guarded throw sites that never execute on successful completion: 32, 32 and
16 vectors respectively. Exception-storage failure must terminate; successful
storage must produce the declared exception. These are explicit completion
obligations alongside safety and cleanup, rather than implications conditional
on a normal return. Source parameters remain universal and require no stronger
precondition than `true`.

Both kernels check these IR-model obligations with no axioms. The suite also
asks the real checker to prove deliberately incorrect outcomes (always terminate
and cancellation payload 63), and checks concrete counterexamples in the same
generated model. These checks do not establish IR-to-Rattle correspondence or a
source-level violated result. The assessment always reports global and target
outcomes `unproved`, with MIR explicitly unproved. The checked component profile
is C++23 debug; the other profiles are unexamined for these proofs. The report
lists the shared strategy's scalar-allocation and scalar-exception-unwinding
assumptions. None supplies an unproved internal callee body or scheduler fact.

Additional checked components cover cancellation with exactly one release,
wrong-shard rejection, broken-transfer rejection and an undispatched message
remaining pending. Scalar allocation failure is explicitly covered and does not
become a successful completion. Deliberately false normal outcomes for the
wrong-shard and broken-transfer entries are refused; concrete exceptional model
outcomes have both kernel checks. These are policy guards in the actual miniature
source, with heap cleanup, rather than a general shard-ownership theorem.

The continuation observers compare the actual callback result with unsigned
machine addition for every input, including wraparound. A transferred-resource
entry checks the owner/destination updates and reads the actual scalar allocation.
Their source-contract, safety, cleanup and exhaustive expected-outcome
obligations now pass through the shared source assessor and both kernels with
no axioms. The continuation results equal 2 for every unsigned input, including
wraparound; transferred storage yields 73. Original source preconditions remain
`true`. The seven/eight total natural-valued inputs are not restricted to Boolean
values: exhaustive zero/arbitrary-successor clauses cover all environmental
Nats (128, 128 and 64 decoder classes respectively). These are source-IR model
components; target, global and independent MIR correspondence remain unproved.

`AsyncProofStrategy` preserves the exact four public propositions and original
serialized evaluator. It emits intermediate whole-store equations against that
same `Code`/`run` and composes them with checked generic sequence, branch, call,
exception and cleanup equations. Candidate store reductions are proof obligations,
not trusted source semantics. Input-dependent branches retain both sides and
temporary-cell effects. Two whole-store case lemmas suffice for each entry:
allocation succeeds or fails; every other environmental slot remains universally
quantified. Their allocation decoder premises are discharged inside every original
public proof clause. No source parameter is split and no source requirement is
strengthened. The retained receipt maps each original predicate to its observed
control, result, exception-tag and allocation-storage cells; whole-store case
lemmas also retain the source effects on all other cells.

Factoring visits each zero/successor vector once, in input order. A case
that uses every environmental slot applies only to its own vector. For a
partial case, the generator indexes both values of each unused slot and
keeps the first matching case for each vector. The eight-slot limit bounds
this index to 256 entries. The receipt still lists every vector in order.

The installed strategy binds its Python generator, checked AnTT rules and shared
lifetime implementation. Generated projects retain the unchanged model bytes,
original theorem scripts, full environmental coverage and intermediate states.
A private proof-normalization refusal leaves the original claims for the real
checker; it does not reclassify supported C++ as an unsupported language feature.
The real checker rejects a deliberately altered intermediate result (73 to 74).
Earlier resource-limited projects, including the failed 188-cell independent
summary attempt, remain retained as failures. The new Code-state equations do not
discharge that independent summary, actual coroutine transitions, scheduler
progress or source-to-AST/IR/MIR correspondence.

Run `python3 -m unittest discover -s tests -p test_async_components.py -v` with
actual `ANTT`, `ANTT_CORE` and `RATTLE_SOURCE` paths. Without those checker
binaries the component tests explicitly skip; that run is not proof evidence.

Safety obligations and eventual-completion obligations are separate. The
`never_dispatched` fixture may leave a pending message without performing an
unsafe access. That says nothing about whether a scheduler ever runs it.
Eventual completion would additionally require explicit scheduler fairness,
message delivery, producer completion and cancellation-policy assumptions,
and a checked progress obligation. These assumptions cannot repair a safety
violation or become silent facts about an unproved internal implementation.
`cpp_contracts.asynchronous.progress` models typed progress obligations and
the four scheduling premise categories (`fairness`, `message_delivery`,
`producer_completion`, `cancellation_policy`), and `validate_safety_progress_separation`
rejects reports that infer eventual completion from safety alone, omit
scheduling assumptions, leak scheduling premises into safety assumptions, or
treat any internal dependency as an axiom.

`cpp_contracts.asynchronous.shards` provides an explicit shared-nothing shard
ownership, message-slot, and cross-shard transfer policy model (`ShardModel`)
together with `enforce_shard_transfer_soundness`, which rejects reports that
assign `proved` or `conditional` outcomes to shard-ownership or cross-shard
transfer violations. `cpp_contracts.asynchronous.dependencies` audits
transitive propagation of `incomplete` and `unsupported` dependencies (and
captured unsupported coroutines) to callers and is enforced inside
`inspect_entry`. `cpp_contracts.asynchronous.traces` builds and validates
fingerprinted compiled-trace differential supplements (`CompiledTraceObservation`,
`supplemental_trace_evidence`) and `enforce_supplement_cannot_certify` ensures
trace agreement never certifies MIR correspondence or upgrades an unproved
target. None of these modules substitutes for actual Seastar runtime closures,
checked IR-to-Rattle MIR correspondence, or both-kernel progress proofs.

The source boundary trusts the declared Clang/extraction/lifetime semantics and
lists dependencies explicitly. Unsupported source operations and unavailable
runtime bodies propagate through the canonical call closure. No internal callee
is an axiom. Profiles are the pinned Linux x86-64 C++23/26 dev/debug/release
profiles; actual Seastar runtime behavior remains outside these miniature tests.

Remaining acceptance work includes complete universal async safety obligations
over actual source IR and scheduler/store states, independent generated Rattle
semantics and checked correspondence, both kernel checks of that full scope, actual coroutine
frame transition semantics, ready typed contracts, ownership and cleanup
negatives, and root inspection of the first complete source-linked theorem.
Source hashes and captured ASTs bind evidence; they are not that theorem.

`tests/test_async_factoring.py` requires the three original continuation/transfer
claim groups to pass the shared high-level assessor. It verifies all original
signatures and natural domains, byte-identical source models, complete decoder
coverage, both-kernel receipts and the false-intermediate-store rejection. Proof
calls use a 120-second bound in the accepted image; raising a blanket tactic
limit is not part of this factoring.
