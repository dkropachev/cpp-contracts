# Opt-in native builtin call observations

Some selected concrete declarations have no function body because the pinned
frontend treats the call as a compiler builtin. The builtin adapter observes
that fact independently of supporting definitions. It supplies no function
body, CAPI cursor, library axiom, annotation readiness or execution rule.

```python
from cpp_contracts.ir import capture_builtin_calls

observations = capture_builtin_calls(
    clang, original_live_tu, source, verified_source_context,
    selected_targets=(canonical_source_function_id,),
    # Optional: the same original TU's guarded, cached native JSON capture.
    native_capture=None,
)
```

Selection is explicit and opt-in. Empty tuples do not run a frontend. Targets
are canonical source IDs; every actual occurrence still joins its concrete
selected USR, mangling, signature, owning callable and original source range.
The reference closure contains ordinary inventoried functions and explicitly
selected supporting definitions. It does not expand annotation scope or create
an automatic standard-library inventory. Missing targets, body-bearing concrete
callees, ambiguous instantiations and unsupported transport are rejected.

The initial adapter accepts only the exact installed Clang 22.1.8/ca7933 frontend,
driver, CAPI and query identities recorded in `native_builtins_v1.json`. That
pinned table identifies numeric 998 as `Builtin::BImove`. Native text must expose
that numeric attribute on the actual selected free-function declaration and a
`BuiltinFnToFnPtr` conversion on its actual call. The declaration must be
nonvariadic, nonthrowing, bodyless and have one reference parameter and an
rvalue-reference result to the same canonical pointee. A spelling or
`BuiltinAttr` name alone cannot select or authorize the operation.

The adapter reuses the guarded public native query transaction and JSON capture:
original parsed buffers, closed overlay, availability and semantic-read guards,
preprocessing, complete dependency closure, compilation diagnostics and exact
tool receipts. Original CAPI declarations join native JSON by declaration-name
spelling/expansion anchors, native kind, signature and mangling; the selected
call must belong to that exact owning callable. JSON and text retain matching
call/declaration/type/reference relationships. Native handles correlate records
inside one capture only and never enter stable identity.

This opt-in current-call API additionally checks bounded disk-byte equality to
the original dependency hashes before and after observation, including cache
hits. The shared historical native replay remains able to retain a truthful
original-TU snapshot after disk changes. Observations cache only on that live
TU, keyed by input/configuration/producer identity; returned plain data is copied.

Each `NativeBuiltinCall` contains:

- A stable schema 1 `native-builtin-call` descriptor with a distinct
  `native-builtin-call:` ID, actual callee and owner source/selected identities,
  original spelling/expansion spans, reference/argument/result type facts,
  native value categories, source context, input fingerprints and producer seal.
- A separate schema 1 `native-builtin-capture-receipt` containing the complete
  guarded JSON document and full raw query text/receipt, bound to every returned
  descriptor ID/fingerprint from that observation.

Descriptors use `body_claim="none"` and `proof_status="unproved"`; the actual
callee's `is_definition=false` is retained. Argument source ranges use exclusive
token ends. Each canonical CType fact contains `kind`, `cpp` and the genuine
CAPI `declaration_usr` (empty for types without declarations), plus the exact raw
CAPI `spelling`. JSON's context-relative argument `qualType` must equal that raw
spelling or the canonical spelling; a present `desugaredQualType` must equal the
canonical spelling. These are representations of the exact joined expression,
not rules for resolving a short type name. Reference facts
also retain canonical pointee kind/spelling/USR and const/volatile qualifiers.
The live CAPI `clang_equalTypes` join requires identical actual parameter/result
pointee types and the original argument's canonical CType. Record/enum pointees require a real declaration USR; the ordinary
argument's declaration USR must match it. No spelling-based record identity is
inferred.
`owner.selected_usr` identifies an actual supporting instantiation separately
from its primary `owner.source_id/source_usr`. Consumers must bind both owner
facts, exact call/argument ranges and the active observing context.

`validate_builtin_call_descriptor` checks the installed producer/table/compiler
and descriptor structure/seal. `validate_builtin_capture_receipt` also validates
the retained full documents, typed JSON/query joins and context binding. These
are corruption/cross-binding checks, not signatures or independent compiler
proofs. `builtin_producer_identity()` (also `native_builtins.producer_identity`)
includes actual implementation module bytes, the pinned table bytes, commands
and transport schema. The optional `expected` list compares complete stable
descriptors with historical evidence; source, header, callee, profile, tool or
producer changes invalidate that comparison.

Persist each full receipt beside semantic IR. Several occurrences share the same
receipt; consumers can deduplicate identical seals. Raw pointers, raw-output
hashes and per-capture seals remain outside semantic IR. Two fresh observations
must preserve exact full semantic-IR and descriptor equality without filtering
fields. A versioned consumer may install an explicitly trusted frontend
primitive; it must independently check argument evaluation/effects and reference
semantics. The producer installs none. Default inventory, CAPI extraction and
scalar execution paths remain unchanged.

## Pinned table derivation

The table records immutable source URLs/hashes for ca7933 `Builtins.td`,
`BuiltinsBase.td`, `ClangBuiltinsEmitter.cpp`, `Decl.cpp`, the attribute dumper
generator and `CGBuiltin.cpp`. In the accepted image, native `llvm-tblgen 22.1.8`
parsed those exact TD inputs using `--dump-json` and emitted native record order
using `-print-enums -class=Builtin`. This order is numeric-aware, not lexical.
The pinned official enum emitter places atomic records first, ordinary
unprefixed records next and prefixed records last; it expands template affixes,
spellings and any builtin-prefixed library alias in that order. With
`NotBuiltin=0`, the resulting 1532 enumerators assign `BImove=998`.
`derivation.enumerators_sha256` records the complete derived table artifact.

The exact native attribute dumper serializes `BuiltinAttr.ID`, and
`FunctionDecl::getBuiltinID` reads that numeric field. The pinned CodeGen case
for `BImove` returns the evaluated argument 0 lvalue pointer; this is evidence for
a separately reviewed compiler primitive, not a source-defined function body.
No generated SDK headers, ABI guesses, Sema plugin or compiler build are needed
for this observation route.
