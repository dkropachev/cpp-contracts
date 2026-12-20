# Asynchronous source development

Issue 11 is incomplete. This package is development infrastructure; it does not
produce a proved asynchronous safety, correspondence, or progress result.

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

Actual C++ coroutine fixtures use `co_await`, `co_return`,
`std::coroutine_handle`, initial and final suspension, and a guard whose lifetime
crosses suspension. Native cases exercise normal resumption and cleanup,
destruction of a suspended frame, and destruction before the first resume. The
capture adapter runs inside the same shared libclang parse as source extraction,
using canonical identities and exact parsed source bytes. It records the actual
expanded coroutine AST, including compiler-synthesized calls, while the owning
translation unit is alive. It does not generate a hand-written suspension model.
Those functions remain explicitly unsupported until frame storage, suspension,
resumption, cancellation and cleanup have checked semantics and correspondence.
The shared Lowerer supplies its exact active profile, inventory compilation
context, translation unit, working directory, parse arguments and parsed
dependency hashes. Capture copies those values and joins them to that profile's
canonical function observation. The exact source-buffer hash must appear in the
active dependency snapshot. Older shared extractors that do not supply this API
are explicitly labelled context unavailable; merged observations are never
guessed to be the active context.

Distinct Promise and Future fixture records also share borrowed local scalar
storage through explicit pointer fields. Their constructors, destructors,
completion, cancellation, abandonment and consume-once guards are ordinary
source bodies. This allocation-free fixture is a candidate for the first
universal functional theorem; no such theorem is claimed by this package.

Safety obligations and eventual-completion obligations are separate. The
`never_dispatched` fixture may leave a pending message without performing an
unsafe access. That says nothing about whether a scheduler ever runs it.
Eventual completion would additionally require explicit scheduler fairness,
message delivery, producer completion and cancellation-policy assumptions,
and a checked progress obligation. These assumptions cannot repair a safety
violation or become silent facts about an unproved internal implementation.

The source boundary trusts the declared Clang/extraction/lifetime semantics and
lists dependencies explicitly. Unsupported source operations and unavailable
runtime bodies propagate through the canonical call closure. No internal callee
is an axiom. Profiles are the pinned Linux x86-64 C++23/26 dev/debug/release
profiles; actual Seastar runtime behavior remains outside these miniature tests.

Remaining acceptance work includes genuine universal safety obligations over
actual source IR and scheduler/store states, independent generated Rattle
semantics and checked correspondence, both AnTT kernel checks, actual coroutine
frame transition semantics, ready typed contracts, ownership and cleanup
negatives, and root inspection of the first complete source-linked theorem.
Source hashes and captured ASTs bind evidence; they are not that theorem.
