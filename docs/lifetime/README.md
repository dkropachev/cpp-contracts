# Record lifetime extension (development)

This opt-in dialect extends the shared scalar AST lowerer and reference executor.
It is not yet a proof backend or completed issue #10 acceptance. Concrete traces
always carry `proof_status: unproved` and never establish universal safety.

The actual Clang constructor, move constructor, destructor and member bodies are
extracted as canonical internal dependencies. No class name, C++ annotation or
ghost resource declaration replaces these bodies with a trusted ownership axiom.
Member initializers run in field declaration order. Only completed automatic
objects enter the cleanup stack. Every scope cleans up in reverse order on normal
fallthrough, return, break, continue and exception propagation. A destructor's
exception replaces a pending return; a second exception during unwinding
terminates. No cleanup or final heap guarantee is made after termination or UB.

The initial record rules support scalar fields and scalar-pointer fields,
references to local records, direct explicit special members and static member
calls. A move is the actual constructor body: copying a pointer and nulling the
source is observed as such. There is no invented move primitive or assumption
that C++ move syntax establishes ownership.

Records with base/member record subobjects, defaulted/implicit special members,
virtual dispatch, record temporaries, aggregate initialization, nontrivial
exception objects, rethrow and dynamic record allocation require further rules.
They produce explicit unsupported outcomes, including partial construction of
record subobjects. A throwing constructor of a supported scalar-field record
never invokes that incomplete object's destructor. Completed scalar fields end;
raw dynamic resources that its body failed to release remain visible as leaks.

Trust boundaries remain the pinned Clang frontend, extraction, declared transition
rules and the platform C++ scalar allocation/unwinding semantics. Allocation may
fail before initialization; the shared standard-scalar-allocation-v1 assumption
covers allocator alignment/freshness and no first-party replacement allocation.
The platform unwinder must invoke cleanup frames as specified by the selected
C++ profile; exception-storage failure and exceptions escaping noexcept terminate.
Native/ASan fixture evidence supplements these assumptions and correspondence
obligations. Eventual completion remains a separate progress obligation.

Type/loop invariants, ownership ghost predicates, modifies footprints and
exceptional contracts must be joined to canonical IDs and fingerprints before a
proof verdict. The reference executor does not discharge those obligations.
