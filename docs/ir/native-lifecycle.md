# Opt-in native lifecycle definitions

Some instantiated user destructors have no exposed CAPI callable cursor, even
though the compiler instantiated their bodies for an observed automatic object.
The native lifecycle adapter retains that distinction. It creates neither a
CAPI cursor nor a concrete Clang USR, and never substitutes a template body for
the actual instantiated body.

`extract_ir` and `current_implementation` accept `native_lifecycle_owners=()`.
Nonempty selections contain existing canonical callable IDs also listed in
`selected_definitions`. Each selected concrete constructor or method must join
one actual complete `ClassTemplateSpecializationDecl` through the existing
native capture. The adapter requires one explicit nonvirtual user destructor,
one body and an exact compiler `TemplateInstantiationPattern` edge. That edge
joins the original CAPI source declaration and its canonical source ID. Bases,
unions, virtual records, multiple/prospective destructors, missing bodies and
ambiguous joins are rejected. Version 1 requires one observing TU per resulting
native definition; it rejects a repeated definition across contexts.

The public helper is:

```python
definitions = capture_lifecycle_definitions(
    clang, tu, source, verified_source_context, owners=(selected_constructor_id,)
)
```

Each `NativeLifecycleDefinition` contains a stable serializable `descriptor`, a
separately sealed `capture_receipt`, and the genuine live specialization
`owner_type`. The type is valid only during that
original TU's lifetime. The helper reuses `capture_native_ast` and its frozen
buffers, closed overlay, preprocessing, dependencies, diagnostics and tool
receipts. Empty selections perform no native capture. The default inventory
and ordinary CAPI extraction path do not opt in.

Descriptors have kind `native-lifecycle-definition`, schema 2. Their distinct
`native-lifecycle:` ID identifies the compiler endpoint using its canonical
source key/USR, concrete record USR, native declaration kind, mangling and prototype.
It is not a Clang canonical ID. The genuine primary Clang `source_id/source_usr`
establish identity provenance only. `is_native_definition=true` and
`capi_cursor_available=false` are separate facts; there is no fabricated CAPI
`is_definition` result. The descriptor retains:

- The selected method/actual record binding and exact instantiation-pattern edge.
- Actual native body structure, kinds, types, operators and source ranges.
- CAPI/native instantiated field joins and canonical callable reference joins.
- Original header bytes, source/body spans, source context, profile, tools,
  stable capture input identity and the installed producer implementation identity, including
  the public record-identity implementation dependency.

Process-local dump addresses become local body-node references or explicit
canonical declaration/field joins. Unknown references remain unresolved, and
unhandled native node kinds remain listed as unsupported; no node or attribute
is silently discarded. The bounded pinned native function-prototype transport
currently accepts only void/no-argument destructor spellings, including explicit
nonthrowing and potentially throwing variants. This does not select a target by
its name or type spelling.

An optional `expected` descriptor list compares the complete stable descriptors
with historical evidence. Schema 1 descriptors require regeneration. All body,
identity, file, caller, context and producer facts remain in the stable seal.
Unchanged inputs yield identical complete semantic IR across fresh captures;
neither replay nor correspondence checking removes fields before comparison.

Native source ranges use exclusive token ends. The spelling and expansion
endpoints are adjusted independently, even when Clang's ordinary location
representation shares one point object. This corrects the earlier doubled
token length for such endpoints. Lifecycle spans, descriptor seals and IR
fingerprints produced by that older implementation require fresh extraction;
historical captures retain their original implementation identity.

Raw compiler addresses and temporary capture paths vary across observations.
Each separate schema 1 `native-lifecycle-capture-receipt` retains the complete
existing native capture document: AST, source joins, preprocessing, VFS, tools,
diagnostics, raw-output hash and full capture seal. Its own seal binds that
document to every stable descriptor ID/fingerprint from the observing context.
`validate_lifecycle_capture_receipt(receipt, descriptor=descriptor)` checks the
seals and input/context/producer binding. These seals detect mutations; they are
not signatures or independent compiler proofs.

Lifecycle extraction requires an explicit caller-owned empty receipt list:

```python
receipts = []
report = extract_ir(..., selected_definitions=selected,
                    native_lifecycle_owners=owners,
                    native_lifecycle_receipts=receipts)
```

Persist `receipts` beside the semantic IR as separate evidence. There is one
full-document receipt per observing context, shared by its returned definitions.
It remains available if later lowering fails. Receipts never enter semantic IR
or its fingerprints, and the default path requires no receipt sink. Missing,
non-list or nonempty sinks are rejected when this new opt-in path is requested.

## Explicit semantic admission

An extension can override:

```python
def lower_native(self, native_definition, *, owner_type):
    # Explicit versioned language rules return (parameters, result_type, body).
    ...
```

Before either ordinary CAPI lowering or the native hook,
`self.native_lifecycle_definitions` contains the same sealed descriptor tuple.
Consumers join concrete records by their actual `owner.usr`/`owner.id`. The
verified `source_context` remains nonrecursive; ordinary IR observations bind
the installed descriptor IDs/fingerprints as `native_lifecycle_inputs`.

The core implementation reports unsupported and supplies no language rule.
Extensions receive no substitute destructor cursor. Shared extraction assembles
ordinary IR bookkeeping under each profile's separate
`native_supporting_definitions`, validates descriptors, links dependencies and
binds fingerprints. Unresolved native references or unsupported native kinds
cannot reach the admission hook. Native supporting functions remain outside
annotation inventory and unproved. A missing or unsupported callee propagates
through the ordinary closure rules.

The descriptor proves neither C++ automatic-cleanup scheduling nor destructor
semantics. The language extension owns scheduling, member cleanup, body lowering,
independent validation and downstream correspondence obligations. A record's
destructor declaration alone is not evidence that a particular cleanup ran.
