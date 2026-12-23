# ABI, linking and runtime composition

This development layer binds typed scalar ABI obligations to the actual
three-crate call proof for the [selected closed Rattle route](../route.md).
The selected MIR call/link composition has checked roots; the emitted-object
ABI relation remains conditional. Reports remain `unproved` or `unsupported`.
Issue 17 acceptance and an executable guarantee remain open.

The public API is:

```python
from cpp_contracts.executable.composition import (
    LinkInput, capture_composition, revalidate,
)

report = capture_composition(
    backend_assessment=backend_report_path,
    rattle_root=pinned_checkout,
    ordered_link_inputs=[
        LinkInput(program_object, "rattle-object"),
        LinkInput(runtime_object, "rattle-runtime"),
    ],
    abi_configuration={
        "route": "closed-generated-rattle-x86_64-linux",
        "target": "x86_64-linux",
        "calling_convention": "rattle-internal",
        "word_bits": 64,
        "endianness": "little",
        "processor": "x86-64-v3",
    },
    external_models={},
    executable=generated_executable,
    requested_boundaries=["allocation", "system-calls"],
    directory=fresh_output_directory,
)
```

The backend assessment is retained as an opaque input. Its JSON `outcome`
cannot establish proof success. Integration with the exact current backend
receipt and shared high-level verifier is still required. `LinkInput.role` is
an explicit caller classification, not a checked property of the file.

Input capture binds the exact ordered link inputs, repeated inputs, runtime
bytes, ABI configuration, external-model names and contents, backend report,
executable and selected Rattle model sources. It records physical targets of
symlinks, revision and dirty state. The model source index covers nonignored
files under the complete backend (including object formats and x86 support), logic and library
directories. It does not establish a complete build closure or include every
ignored/generated file. Actual Bazel action inputs, generated objects and
theorem dependencies must discharge that separate obligation.

`revalidate(report, ...)` requires the current inputs and configuration again.
Changing an input, its order, its symlink target, model source, ABI setting,
collector implementation or executable bytes makes the capture stale. Even a
matching capture returns `unproved`, with no checked composition theorems.
Historical input equality is not a source, compiler, ABI or loader theorem.

Output directories must be fresh and outside the Rattle checkout. Input
changes during capture raise an error. Failed attempts leave no report to
reuse as a successful assessment; use a new directory on a subsequent attempt.

## Checked boundary still required

At Rattle revision `3237c1496bb7566637d2bacf51c67d8c984d4e56`, relevant definitions
are in the retained checkout:

| Boundary | Actual upstream definition | Project obligation |
| --- | --- | --- |
| Internal calls, methods, statics and type heads | `compiler/backend/codegen/specs/Closed.antt`, `IsClosed` | Instantiate this predicate for the actual whole MIR. Every reachable internal body remains required. |
| Data layout and calling convention | `compiler/backend/abi/layout/specs`, `backend/x86/inst/specs/Abi.antt` and codegen refinement | Check exact MIR types/layouts and call/return conventions for the selected target. The internal ABI is not asserted to be the C++/SysV ABI. |
| Symbol resolution and linking | `compiler/backend/link/specs/Link.antt`, `CanLink` | Check unique/placeable definitions, exact imported declarations, all relocation targets, runtime start, size and reachability. |
| ELF loading | `compiler/backend/link/specs/Loading.antt`, `IsStaticPie` and `WhenLoaded` | Bind the checked loader relation to actual final bytes. |
| Backend and runtime | `compiler/backend/codegen/specs/Program.antt`, `IsBuiltFrom`; `refinement/linux/specs/Executable.antt`, `IsCompiledFrom` | Compose the actual checked backend result with source/IR/MIR evidence. |
| Main/process claim | `refinement/linux/specs/Claim.antt` | Bind the main contract and process observations under exact environment and progress premises. |

`CanLink.has_imports` requires the complete declaration to match a definition;
it covers stale layouts and signatures, subject to the compiler importing all
types it used. `IsClosed` also covers generic method targets, function pointers
and static function references. A list of ordinary direct-call names is
insufficient. These predicates are not yet checked by this collector.

The ELF reader compares the x86-64 static PIE load layout to the pinned
Rattle linker in `backend/link/src/elf.rt`. It checks the seven ordered
program headers, file-backed entry, page boundaries, dynamic table, empty
dynamic symbols and the relative relocation records. Each pointer write
must fit in the writable data bytes. A matching layout leaves target words,
symbol placement, loading and execution unproved. The selected call collector
rejects a different layout even if executable and verdict digests agree.
The general collector retains unsupported envelopes as diagnostics. The
model snapshot includes `x86-model/` and `rattle/compiler/limits/` so a
change to loader semantics or image limits invalidates the inputs.

## Runtime and external boundaries

The selected route has no checked adapter for ordinary C++ unwinding, foreign
objects or user assembly. Requesting one produces `unsupported`; it does not
add an axiom. Rattle's checked assembly route, `IsBuiltWithRoutines`, would need
separate integration before this restriction can change. Allocation and system
calls need the actual runtime/model composition; listing their names cannot
prove them. Missing internal implementations cannot be external assumptions.

[assumptions.json](../../../cpp_contracts/executable/composition/assumptions.json)
summarizes the upstream trust, environment, resource and progress conditions.
The complete retained `refinement/DETAILS.md` remains the authoritative scope;
the summary is not an additional checked theorem. In particular, the backend
allows stack/table overflow, does not bound time, and models system-call
requests/replies rather than effects on the outside world. Fair scheduling,
system-call responses and source-level progress need their own premises.

## Validation and remaining delivery

`python3 -m unittest discover -s tests -p test_composition.py -v` checks input
freshness and refusal of unsupported claims, including changed model/runtime,
link order, ABI, external models, backend inputs and executable bytes. Its
synthetic input records and ELF envelopes are test stimuli. One test reads the
actual Python ELF without executing it. These tests are not semantic proofs.

The separate Rattle call fixture at `tests/fixtures/composition` remains
unexamined. The selected dev fixture has an actual positive verdict and a
semantic wrong-bridge negative, described below. The final API must join issue
9's fresh verification output, issue 15's matching preservation relation and
issue 16's backend relation, retaining any explicitly conditional edge.
Current tool/dependency pins must be integrated again before final evidence.
Mandatory independent reviews and merge remain pending.

## Source-derived cross-crate call prototype

`composition.calls.materialize_closed_calls(source_project, fresh_directory)`
accepts the current generated single-u32 observable-entry shape. It retains the
actual `verified` body and encoded IR/evaluator from that source-linked project,
moves the function to a leaf crate, adds a universally contracted forwarding
crate and changes the nonempty main to call through that forwarding crate at
the original input 41. The specification module qualification changes from
`Rattle.checked.specs` to `Rattle.leaf.specs`; the encoded program and evaluator
bytes remain the same. The fresh Rattle check must establish each relocated
specification and caller/callee contract. The adapter is explicitly restricted
to this shape and introduces no callee axiom.

The caller declares both bridge and leaf dependencies: its code calls bridge,
while its specification imports the original entry result from leaf. Rattle
requires this explicit dependency to resolve the specification module.

The `wrong_leaf=True` candidate changes the actual increment to add two while
leaving the encoded source specification and caller contracts unchanged. Only
a semantic proof rejection counts as negative evidence; a parser, missing-tool
or resource failure does not. Materialization returns `unproved`. A successful
cross-crate MIR check still leaves the concrete ABI/backend/process theorem and
the emitted-machine relation conditional. The current public source operand
component joins this exact leaf to the original restricted C++ AST model.
