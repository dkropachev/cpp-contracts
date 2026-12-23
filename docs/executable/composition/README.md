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
files under the complete backend (including object formats and x86 support), compiler base and limits, logic and library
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

## Selected typed ABI and checked call evidence

The retained dev example uses `main → bridge.forward → leaf.verified`. Leaf
and bridge take and return `u32`; main takes no parameter and returns `u8`.
The call at input 41 remains observable. Its actual build, verdict, action
graph capture and MIR replay passed. The selected action graph has 48 producer
actions and 464 edges; its complete kernel input closure has 23 directories.
Both kernels completed those inputs with no limited task, and all 15 selected
root statements have `axioms: none`. The **whole kernel command exited 1**:
its final global guard rejected loaded `Prim.Axiom.ac` and `Prim.Axiom.lem`.
The scoped root evidence and that whole-command failure are retained separately.

The real wrong-bridge negative adds one after the checked leaf call while
retaining the original universal postcondition. Rattle rejected its return
goal with input 0, leaf result 1 and bridge result 2. All positive inputs,
artifacts and 23 proof-cache inventories remained unchanged. The exact positive
ELF also returned 42 in one constrained functional observation. That single
observation is not a compiler or ABI theorem.

`prepare_selected_composition` derives ordered MIR/proof inputs from the
actual selected verdict action, checks the selected source headers, and binds
the actual printed `IsVerified` context: main ID, quoted crates and limits.
It prepares [model/Lib.antt](../../../cpp_contracts/executable/composition/model/Lib.antt)
against the pinned upstream ABI definitions. All eleven obligations have now checked with both kernels and `axioms: none`.
The full producer closure contains 53 kernel inputs (120 actions, 2731 edges).
Both phases completed without limited tasks. The whole command exited 1 on
the final global `Prim.Axiom.ac`/`Prim.Axiom.lem` guard; this failure is retained
separately from the scoped terms. Their scope is:

| Selected boundary | Actual pinned model and obligation |
| --- | --- |
| `u32 → u32` leaf and bridge | `Internal.Frame.signature_for` gives one word parameter and one word result, independently of generic layout answers. |
| Argument/result carriers | `Convention.word_register 0 = Rdi`, `result_register 0 = Rax`, and the scalar signature spills no argument. |
| Scalar layout | `Convention.type_size` gives four bytes for `u32` and one for `u8` on x86-64. |
| Call entry/return | `Convention.IsStart` requires `rsp % 16 = 8`, valid argument representation, generic tables, TLS and stack-limit conditions. `HasReturned` requires the result representation, return address, stack restoration and preserved registers. |
| Link interface | The actual upstream `CanLink` requires placement and unique definitions, runtime `Start`, complete declaration equality for imports, all relocation/pointer targets and reachability. Its full predicate is an explicit premise until actual objects are exported. |

This is Rattle's direct-call convention, shared across optimization levels.
It does not assert that a foreign C++/System V call can use it. The compiler's
preservation of this convention and the equality of its actual objects to the
model inputs remain explicit conditional dependencies; the actual internal
callee bodies are checked and are never replaced by callee assumptions.

The new API takes `positive_run`, `kernel_audit`, `rattle_root`, a fresh
`directory`, a `SelectedAbi` profile and explicitly named `external_models`.
`revalidate_selected` checks those current inputs again. Runtime body/proof
bytes, argument order and repetition, source/specification bindings, ABI
settings, external models, all selected backend sources and the owned model
implementation participate in freshness. A matching snapshot leaves the
conditional result `unproved`. Model proof success must be established by an
actual checker invocation; no JSON status is a premise.

The prepared model-only check uses existing upstream model contracts read-only,
with at most two CPUs, 4 GiB and 120 seconds per proof attempt (600-second outer
bound). It requires no compiler build, MIR rerun or cache copying. Source/profile
correspondence uses issue 15's public scalar operand API at `8fb3426` for this
exact generated scalar program.
Allocation and system calls retain the pinned runtime/host assumptions;
ordinary C++ unwinding, foreign code and user assembly remain unsupported.


## Composing current source and model components

`compose_selected_evidence` extends the selected preparation with
`call_kernel_run`, `model_kernel_run`, `source_operand_report` and concrete
public `AnTTTools`. It reads the actual retained BOTH-kernel transcripts,
extracts all 15 call roots and 11 scalar ABI roots, checks complete current
cache inventories and preserves each whole-command exit. A selected term with
an axiom, a missing phase, a limited task or another failure is rejected.
Neither a saved `status` nor an edited `outcome` supplies a theorem.

For source correspondence the API calls
`preservation.operand.require_current_scalar_operand_inputs`. It compares the
full original source binding, typed contract, canonical target, profile and
observing contexts, and checks that the imported `Lib.antt` and `Scalar.antt`
are the byte-unaltered selected leaf operands. The three actual source roots
relate the independent AST model, verification IR and `Rattle.leaf.specs.source`
for every uint32 input, including wraparound. Their whole source kernel commands
passed with no axioms. Source parsing, restricted AST-model adequacy, reification,
installed kernels/native extensions and retained execution/publication remain
explicit trusted bridges.

The resulting chain joins that source-model equality to the checked leaf,
forwarder and nonempty main contracts, and retains the upstream direct-call
scalar ABI facts. It returns global `unproved` with conditional applicability.
It does not construct `CanLink` for actual emitted objects. The exact backend
certificate still needs literal actual17 MIR/ELF `Compiles`, including MIR
`read_file` equality and `is_compiled`, then `IsBuiltFrom`; its decoded
limits/main/crates/hints/configuration must join the selected `Program.theorem`.
Actual `CanLink`, `IsLinked` and `IsCompiledFrom` witnesses, exported object
layouts, signatures, relocation targets and ABI equality also remain conditional. Issue 16's mathematical model context and certificate
consumer do not supply those missing witnesses.

`revalidate_composed` repeats the public source freshness check, rehashes all
selected cache and transcript inputs, and revalidates the selected source,
runtime, ordered link inputs, external models and typed ABI. Any changed
component invalidates the chain. It always returns `unproved`; the one native
exit-42 observation is not an input. No additional proof, compiler or native
execution occurs during composition or freshness checking. Consumers must
select the same pinned libclang (the retained binding records its exact path
and bytes); the public freshness API rejects another installed libclang even
when its release version matches. Independent reviews
remain 0/3 and issue 17 acceptance remains open.

## Literal selected main and finite link obligations

`prepare_literal_composition` takes the same selected positive inputs, a fresh
output directory and an independently requested unsigned8 `expected_result`.
It calls issue16's public `scalar_fragment_sources` API (development pin
`075ed19`) for the actual retained ELF. The function ID comes from the printed
selected `Program.theorem`; it is not an asserted ELF-symbol identifier. The
adapter checks the source-derived u32/u8 headers and direct ABI profile,
literal function spans and unique executable mappings. It emits the complete
literal ELF/parser, encoding, raw CPU, ABI and parameterized structural body
goals. An added `Selected.source_entry_status` goal requires the byte-unaltered
leaf's `entry_status` to equal the requested result. That result is never read
from the executable immediate. Preparation runs no proof or compiler and
returns `unproved` with `checked_roots=[]`.

The actual three-crate ELF has `calls::main` at `0x3000`, six bytes
`b8 2a 00 00 00 c3`, and `_start` at `0x3010`, 1,334 bytes. It has no ELF
relocations. There are no separate emitted function symbols for
`bridge::forward` or `leaf::verified`. Their checked source/MIR call relations
remain separate from compiler optimization preservation. The adapter records
their absence and constructs no substitute compiler objects. The literal
runtime range is retained; its name does not prove `Runtime Start` or runtime
correctness. Issue16's parameterized structural `HasBody` candidate leaves
the declaration name and interface as parameters. It is not an exported
compiler object, `IsPiece`, or semantic origin witness.

The pinned native `Header.declare` uses the encoded `PackedFunction` without
its body as `Declaration.interface`. `without_body` retains generics,
parameters and result, and empties variables/body with `Entry.Start`. The
runtime's main import independently constructs the no-argument/u8 header.
The actual decoded header/encoding equality and its agreement with the source
and selected MIR still need checked evidence. A source signature, final ELF
name, or guessed empty interface cannot fill this relation.

The finite upstream construction path is explicit:

| Predicate | Required actual inputs and checks |
| --- | --- |
| `CanLink` | Ordered object definitions/imports; distinct symbols; well-formed contents and pointers; alignments/footprints; name capacity; `Runtime Start`; full imported declaration equality; every relocation/pointer target; near-reference image bounds after `as_linked`. |
| `IsLinkOf` | Equal limits/main; actual pieces, origins and joined definitions with `IsPiece`/`AreJoined`; `UsesNone`; actual copies and `StartsListed`; `WithRuntime` including TLS/tables/byte routines/fills/holders; correct local IDs; `CanLink`; literal `IsStaticPie`; and `WhenLoaded bytes (HasProgram (as_linked objects))`. |
| `HasProgram` | Actual symbol offsets and markers, relocated item bytes/rights/alignment/ranges/disjointness/labels; text/cache placement; zeroed cache/TLS; pointer entries; memory bounds and initial entry registers, for every permitted loaded process. |
| `IsLinked.for_any` | Actual origins, program coverage, all-code and owned-data relations, yielding `IsBuiltFrom` for the exact limits/main/runtime/bytes. |

Those definitions live in upstream `link/specs/{Link,Memory,Placement,Stubs}.antt`
and `codegen/specs/{Files,Internal/Pieces,Internal/Definitions}.antt`.
The final ELF does not preserve the compiler's original ordered objects,
interfaces, origins, omitted functions or relocation descriptions. Their
export/validation and the loader/runtime relations remain explicit gaps;
the adapter neither invents a list model nor treats an ELF parse as `CanLink`.
`revalidate_literal_composition` binds current source, MIR/runtime inputs,
literal bytes, generated goals, ABI, upstream models and public generator
implementation. Currentness still returns only `unproved`. Generated goals
require a separately coordinated real checker run with the complete producer
context. This scalar component supplies no operand for an unrelated gate.

## Complete native interfaces and the selected Program

`prepare_interface_composition` consumes the original sixteen-crate Program
(root `12675127335416648791`) and the complete three native objects. It runs no
checker, compiler, container, linker or executable. Its inputs are the selected
positive run and call audit, the retained Program and object-decoder plans and
runs, the scalar ABI run, all four complete function records, the ordered object
files, and the original source-operand receipt. Runtime inputs and external
models must be supplied explicitly; their names do not establish model coverage.

The consumer checks the actual BOTH-kernel transcripts, exact ordered input
summaries, immediate axiom-free censuses, retained invocation/tool/image records,
current cache file sets and bytes, and the original producer references. The
Program has 13 checked closed roots: its `IsVerified` alias, four actual function
memberships, four complete quoted-function equalities and four joins to the
independently decoded full functions. The object decoder has 20 checked roots,
including complete file/store/header decoding and the two internal complete
import-declaration equalities. Each whole command exited **1** solely at the
final loaded `Prim.Axiom.ac`/`Prim.Axiom.lem` guard. The consumer retains those
whole failures separately from scoped statements. Neither a saved outcome nor
an edited status supplies a proof.

The new report emits eight **unchecked** obligations: three exact native-header
matches, three scalar calling-convention signatures and the two internal
complete-declaration equality reexports. The native checksum-bearing interfaces
are 20 bytes for main and 26 bytes for bridge/leaf. Their canonical MIR payloads
are 12/18 bytes; replacing the native interface with that payload is invalid.
The proposed header equality retains generics, parameters and result, and clears
only variables, body and entry in the same structural rule used by the pinned
`without_body` implementation. A checked equality would identify those typed
headers; it would not establish the native function's machine semantics.

The boundary matrix retains **all 29 definitions, 11 imports and eight blocks**,
including code, allocator wrappers, heap data, thunks, every relocation and
pointer. It identifies the two matched internal declarations and all nine
unresolved imports. The arithmetic helper has a checked source Program body but
no native definition in this three-object list; it is reported as a missing
native internal body. `Runtime Start` is also absent. This list is therefore
not a closed native link, and the report constructs no `CanLink`, `IsLinked`,
`Origin`, `IsCode` or `Compiles` witness. Allocation, overflow, runtime loading and
Linux/system behavior retain explicit conditions. Ordinary C++ unwinding,
foreign objects/ABI and user assembly remain unsupported.

The original source component is retained under observing producer `8fb3426`.
The reader checks its literal operands, typed source contract, original parsed
source bytes, generated/imported inputs and three actual source transcripts.
It records the original implementation identity and **does not** call that
report current under a later issue15 implementation or rerun source extraction.
A new source-assessor claim requires its own current public API validation.

`revalidate_interface_composition` repeats the host-side validation and compares
the full saved JSON snapshot. Object order/repetition, runtime inputs, ABI,
source, proof/cache bytes, model files, external models, generated bridge goals
and implementation changes invalidate it. A matching result remains `unproved`
with no checked bridge roots. Immutable accepted-image identity binds the
original image-only source observations; this host reader does not freshly
inspect image-only files. Retained execution/publication, extraction, the
mathematical models, installed kernels and enabled native extensions remain
explicit trust boundaries.

The next proof request must identify the complete actual producer dependency
union for these eight goals and use a fresh output. Preparation does not
authorize a job. Full object-origin/backend/load proofs remain conditional
issue16 edges for a source-to-machine guarantee; proving every OS/C++ ABI
behavior is not an additional issue17 requirement. A representative typed
composition and precise drift/unsupported propagation remain required.

### Object file consistency

The bounded RTO reader checks the versions and limits, both listing lengths,
the listing head, the object index and its length, and every definition block
against their Rattle file checksums. It matches import symbols and declaration
sums, accounts for the declaration bytes in order and compares each full
declaration with the index. This rejects damaged inputs before composing
the selected interfaces. Page contents, layout agreement, kernel decoder
equalities and actual linking still require independent evidence.

## Rebuilding the selected call and library objects

The source-freshness shard uses the observable entry generator shared with
issue 16. Starting with a fresh C++23 inventory, it checks the source and the
entry at 41 with both kernels. The leaf keeps the generated function, and
the bridge and main call through its contract. The proved dev rule builds
the three crates together. CI repeats the verdict with `--mir` and retains
the ordered proof inputs, compiler hash, verdict and published ELF. The
proof inputs consist of seven library theorems, the type-checked leaf and
bridge files, and the main theorem.
The regression never executes the ELF.

A separate pass runs the pinned compiler's `interface` and `object --baseline`
steps for all ten crates. `composition.baseline.inspect_baseline(directory)`
reads each named RTO up to 16 MiB and retains complete import declarations
and provider locations. The literal proof generator still limits objects
to 64 KiB. The scan verifies dependency versions and compares each import
to a unique definition using the symbol, name and entire interface. It
resolves imports after reading all objects because the application supplies
allocator wrappers to the allocation library.

The local development capture found 78,609 definitions, 1,921 matching
imports and 265,270 pointer or relocation references. The 317 distinct
targets without definitions consist of 316 runtime symbols and static
2001, the runtime's input bounds in `compiler/base/src/item.rt`. These
references cover the full objects, including potentially unreachable code.
The baseline files have no optimized origin witness. Runtime construction,
reachable target placement, loading and the kernel link relation stay open.


The version 2 baseline report also checks the local declaration rule from
`Link.antt`. Each pointer and relocation must name a local definition or
import unless it refers to a linker marker or a runtime symbol, including
static 2001. Runtime references still need definitions. A regression changes
a bridge relocation to an existing core function without importing it and
updates the block and index checksums. The scanner rejects this reference.

The host computes the layout bounds over those ten objects, including
unused definitions. It checks symbol and content kinds, alignment,
pointer slots and addends, name sizes, and the range for relocations
without stubs. In the local capture the image bound was 9,116,592 bytes,
the name budget used was 1,559,277 bytes and the largest alignment was 16.
These bounds exclude missing runtime definitions. Adding those definitions
requires recomputing the bounds and checking the complete link in the kernel.

### Selected baseline link

The native test passes the same ten objects in dependency order to
`rattle link --unproved` in a separate step. It inspects the resulting
`baseline.elf` without executing it. Passing its bytes as `linked` to
`inspect_baseline` adds a placement check for the four selected Program
items. The host derives the function addresses from the ordered recipes,
empty thunks, body lengths and alignment. It checks the relocated bodies,
the recipe distances, the four relative descriptor pointers, and the
startup call through the exit sequence and overflow trap. It does not
use the ELF symbol table to select addresses.

The comparison is restricted to this Linux baseline startup layout.
Changing the code or the linker may require a new layout check. The
unproved linker prunes unused definitions before it constructs the runtime.
The report retains unresolved targets from the entire input set. The
remaining runtime bytes, pruning, actual loader actions, optimized verdict
and kernel link correspondence are still open. The baseline ELF cannot
substitute for the verdict executable.

The native test also checks the complete literal baseline ELF with the
x86 model and both kernels. For input 41, the Intel and AMD paths start
at the call to main. They check 81 instruction steps through bridge, leaf,
the arithmetic helper and back to the exit syscall. Each step checks the
PC, decodes executable bytes and matches all dispatch requests. Stack loads
use the preceding modeled writes. The result and the exit status must
agree with the original generated source model. Rebuilding and relinking
a leaf that adds two instead of one still passes placement, but fails
both path proofs. Neither executable runs.

This path assumes a particular load address, aligned stack, limit and
frame pointer, successful address translations and no interference. The
Linux exit check assumes an isolated root thread with default seccomp,
no exit hooks and no mapped files. The check leaves startup reachability,
the loader, other schedules and whole-program preservation open.
