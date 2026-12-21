# Next source-to-MIR candidate

This is a preparation plan for issue #15, not a checked composition receipt.
The dependency baseline is accepted main
`54787b180509f7ad21088f2d971283f3831af786`, normally merged into the
preservation branch after `49c483f`, and published lifetime
`06ab2b83038279713dc08fad90a9efbcd0213a83`. The original `49c483f` source
proofs remain historical evidence at their exact earlier implementation pin.

## Finite first selection

Use these original functions without changing their source bodies or typed
predicates:

| Function | Original source | Purpose |
| --- | --- | --- |
| `preservation::wrap` | `tests/fixtures/preservation/src/cases.cc` | Unsigned 32-bit wrapping arithmetic through the stateful correspondence adapter and the same public Code interpreter. |
| `builtin_fixture::ordinary` | `tests/fixtures/lifetime-builtin/src/cases.cc` | Actual `std::move` occurrence, explicit original scalar/move constructors and destructor, moved-from value, cleanup and retained root-parameter value. |

The retained historical canonical ID of `ordinary` is
`clang:a7b4b068379c5393bc3bf443926181fe6f9fe05c6dfdd17410dd2d5f3e413107`.
Fresh extraction must reproduce that identity and all source/context joins; the
ID alone is not evidence. Its historical independent AST relation covered six
source objects and the actual V layout ended at cell 64. These are planning
observations, not current generated-layout assertions.

Both inputs retain the full unsigned 32-bit domain. `ordinary` has original
`requires true` and `ensures result == 1`. No environmental choice is needed for
these two roots. The later exceptional case must retain arbitrary Nat source
environmental inputs and all corresponding machine environment values; it must
not acquire a Boolean input restriction.

## Required checked chain

The existing public entry is
`StateCorrespondenceStrategy(source_root, compilation_database, profiles,
toolchain_lock, **source_options)`. For the builtin source, pass the explicit
canonical `builtin_targets` tuple reproduced from its genuine source facts.
The adapter independently captures the original AST. Its source interpreter
does not read V, Lowerer output or the target Code tree. It compares canonical
objects, fields, call contexts, input sites and builtin occurrences only after
the source and V programs have been built separately.

The source theorem must preserve the complete existing `state_relation`:
outcome, returned payload, exception type, lifetime/initialization/storage,
record phases, live object values and every retained root-parameter postvalue.
The state interpreter operand is exactly `cpp_contracts_checked.source`.
The source implementation is `AstBuiltinRecords`/`AstRecords`, producing Action
terms interpreted by `AstState.antt`. The target is the exact base lifetime
`Reify`, producing Code terms interpreted by `Lifetime.antt`. The lifetime
delegate uses no installed adapter. Do not present the independent AST reifier
as a base Code reifier or weaken a generator's exact-base-reifier guard. The
preservation-owned strategy appends its separate source relation after the
ordinary base lifetime generator has finished.

The lifetime generator independently traverses actual V with `Emit`; it does
not emit from serialized Code. It checks actual input/origin association, emits
the complete store, and generates `source_form`, `source_zero_tail` and the
universal MIR return goal. That goal quantifies every machine input and every
unsigned 64-bit cell selector. Exhaustive checked selector cases plus the
arbitrary tail discharge the original goal. This cannot be replaced by a
returned-scalar projection or finite tests.

One operand join needs explicit checking in the combined candidate. The source
adapter currently names `cpp_contracts_checked.source`, while Rattle imports
`Rattle.checked.specs.source`. Before claiming composition, import the actual
literal emitted specification modules without rewriting their definitions and
check the complete-state relation against that operand too. A namespace
replacement, equal digest, matching encoding JSON or two successful reports
does not itself establish this semantic equality. The preservation-owned
state-operand emitter now generates these additional goals. Focused transport
and actual source generator tests are separate from checking the equalities:
the source and MIR proof dispatches remain pending.
The new selected root must quantify all original parameters, preserve precisely
the same object/input mapping, and assert `state_relation(ast_result,
Rattle.checked.specs.source ...) == true`. An additional direct all-cell source
operand equality must compare `cpp_contracts_checked.source` and the imported
literal `Rattle.checked.specs.source` for every Nat selector. Copy the complete
actual specification module tree under its original namespace, retain its exact
bytes and use package declarations only to make the import possible. Preserve
all real constructor/destructor/helper calls; the sole bodyless primitive remains
the explicit source-bound builtin-998 rule with its named frontend assumption.

## Root selection and evidence retention

By default, accepted `verify` checks every ready contract. Its `selected_definitions`
argument selects supporting source definitions for extraction, not proof roots.
Do not pass a fictitious target-selector keyword, alter unrelated ready entries
to pending, remove source functions or silently change sidecar predicates.

A finite diagnostic can instead freshly call `source_inputs` on each whole
original source context, select the two explicit roots in that in-memory result,
and use the production strategy, manifest validator and `ProofTools.check` for
those projects only. Retain every source/contract target and separately report
the exact selected set. Re-extract the whole source before publication and
compare source, IR, typed contracts, strategy and tool identities. Such a result
is a selected composition component; it is not the whole `verify` report or full
issue #15 acceptance. A production root-selection API, if needed, belongs to
the verification owner and requires its own reviewed semantics.

The verifier now provides that narrow API: optional exact canonical
`(profile_id, target_id)` pairs validated against full fresh input, all
unselected functions retained as unproved, and strict final whole-input
freshness. Use `checked_targets=((profile_id, canonical_id),)` on the shared
assessor; no preservation-owned selector is introduced.

The published lifetime baseline provides `LifetimeEvidence`. Configure its exact
`builtin_targets`, pass the same instance as `source_evidence` to the preservation
strategy and shared verifier, and retain initial/final evidence. The delegate's
installed component adapter selects the actual base Code reifier and its
configured extension validator; the AST Action reifier remains separate. The
same collector must be the exact selected `extension.evidence` and its stable
identity must be bound by the extension. Omitting the collector remains valid
only when the selected extension has none. Raw snapshots and receipts are
retained observations, never proof verdicts. The independent AST and source/V
builtin receipts remain required separately.

## Proposed resource envelope and acceptance record

No job is launched by this document. Request separate approval of the exact
frozen inputs and public dependency pin before either stage:

1. Preparation/source stage: one container, two CPUs, 4 GiB, 1024 PIDs, network
   disabled, 120 seconds per checker and 600 seconds outer limit. Generate the
   two selected projects and inspect their actual operands, statements, layout,
   manifest and complete context. Check the source and literal-operand roots
   with AnTT and both kernels, with every selected axiom census empty.
   Use the installed `LiteralStateSourceStrategy` with
   `assess_source_contracts`. It genuinely full-generates the MIR source and
   specification, including the literal imports, but the shared source proof
   scope does not invoke MIR. Its complete generated dependency manifest is
   checked before dispatch. The report stays globally `unproved` and retains
   all unselected original targets.
2. MIR stage: one selected project at a time, two CPUs, 12 GiB, Bazel jobs 2 and
   memory resource 10000 MiB, 1800 seconds per invocation and a 2400 second outer
   limit. Run `wrap` first, then request the `ordinary` run after the first
   terminal result and resource review. No broad corpus, cache copy or cleanup
   of another owner's cache is included.

Use the immutable accepted image
`sha256:7702c5d1fda92a5c02e6f19d70c5f1f631a4b0a5e52f6f3b3fbdd5c6d4d0b04d`.
Retain actual container/image inspection before startup, actual resource limits,
checker hashes, producer identities, all input hashes before and after, raw
statements, selected kernel censuses, actual MIR/theorem/verdict/action graph,
exit codes and exact owned-process cleanup. An expected image tag is insufficient.
The held source launcher has one 660-second total budget, including control
loading, streaming input hashes, Docker creation/inspection, execution and final
cleanup. It reserves up to 30 seconds for cleanup; every non-execution Docker
call has its own shorter bound. SIGTERM/SIGINT preserve their primary exit while
ownership-checked cleanup runs. A fresh nonce, exact owned name, plan label and
full CID must match before kill/removal. An ambiguous create followed only by
missing-name diagnostics is unresolved, not verified absence. Terminal PID zero
and a final exact missing-CID diagnostic are retained when observed. Cleanup
failure prevents a successful overall launch even after a zero primary exit.

Implementation, source, configuration and Git metadata mounts are read-only.
The container root filesystem is also read-only; only the new owned output
directory is writable, with temporary files directed beneath it. Inspect the
actual bind modes before startup. Input hashes use 1 MiB streaming reads. These
launcher controls provide runtime evidence, not semantic preservation proofs.
Run the source translation mutants against these same operands after a positive;
refusal or timeout alone is not a semantic counterexample. Preserve failure
artifacts and full valid-input mismatch witnesses.

## Remaining original scope

These two roots do not cover the original control-flow, arithmetic, heap,
lifetime, exception and loop matrix. The existing `effects`, `exceptional`,
recursive-member construction/partial cleanup, destructor/double-exception and
unbounded-loop source relations still need current same-V/MIR composition.
Source rules for native selected/defaulted methods, result objects, NRVO,
full-expression temporaries and the original defer closure remain incomplete.
No support is inferred from the builtin reference primitive. Coroutine frame,
backend artifact, ABI and process claims need their respective independent
relations. All unsupported cases and named frontend/model assumptions must
remain visible to dependent claims. Final accepted dependency integration,
MAIN retarget and the two remaining review cycles are also outstanding.
