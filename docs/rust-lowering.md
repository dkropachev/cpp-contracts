# Preservation through optimized Rust MIR

## Checking an ordinary library build

Run this command in the pinned proof image with the matching compiler wrapper.

```sh
contracts --root "$repo" --output "$out" exec rust \
  --manifest-path "$repo/Cargo.toml" --package "$package" \
  --profiles rust-dev,rust-release --json
```

The command resolves each declared Cargo profile, adds its cfgs, rustflags
and features, and checks the extracted target triple. It reads the typed
source and both MIR graphs during the same codegen run. The profile digest
in the kernel input covers the build configuration, compiler evidence,
claims and artifact hashes, including profiles with no semantic claims.

When a matrix receipt carries semantic claims, `contracts scorecard`
rebuilds that package from the root Cargo manifest and reruns both kernels.
The comparison checks every definition's source and signature, extracted
lowering, compiler settings, LLVM partition digest, symbol, object digest
and instructions. It uses paths relative to the private Cargo target
directory. Each build separately seals its full extraction and archive
hashes because rustc's provider hashes and archive metadata can vary
between builds. Direct proofs admit no call or drop edges.

Each entry in `profiles[].source_to_optimized` identifies a directly emitted
monomorphic Rust definition by its compiler identity, source digest, symbol
and codegen units. The current adapter accepts safe, single-block integer
AND, OR and XOR operations on two same-width arguments. It independently
follows source parameter bindings and MIR local copies, moves, storage ends
and return assignments. These operators act independently at each bit
position. Each kernel checks equality for arbitrary Boolean input bits at
each stage and for the composition from source to optimized MIR.

For unoptimized 64-bit instances with one codegen unit and LTO off, the
adapter also reads the compiler's LLVM partitions and the corresponding
ELF function from the rlib. It checks the partition inventory, signature,
layout and instruction semantics. The `llvm`, `object` and `source_object`
theorems compare optimized MIR with LLVM, LLVM with the symbolic x86-64
return value, and source with that return value. Each theorem is bound to
the exact evidence. The CPU model assumes the baseline Linux x86-64 ABI.
A missing direct emission, an unsupported form or a missing stage supplies
no proof for that stage. A reported correspondence must replay in both
kernels. The live negative control takes a fresh receipt in
`CONTRACTS_RUST_M2_REPORT` and runs with the following command.

```sh
cargo test --release --locked --manifest-path rust/Cargo.toml \
  -p contracts-cli --lib changes_to_optimized_mir -- --ignored
```

The certificate covers the observed stages. Linking, inlining into other
callers, runtime bindings and loaded code identity remain separate
obligations. The scorecard retains every end-to-end obligation. Evaluation
with `--eval-only` emits no semantic claims.

## Broader preservation model

The following sections describe the requirements for extending the adapter
beyond its current direct integer operations.

## Endpoints and composition

The wrapper reads all selected `mir_drops_elaborated_and_const_checked`
bodies at `Runtime(PostCleanup)` before optimization can consume them.
For a monomorphic function the backend requests `instance_mir(Item(def))`.
The wrapper reads that query from the same compiler session, checks that
it is the same body as `optimized_mir`, and records its
`Runtime(Optimized)` CFG. It records codegen unit membership from
`collect_and_partition_mono_items`. An unreferenced optimized body with
neither a codegen unit nor a supported inline site blocks the result.

The compiler version and arguments, target and layout, panic and overflow
modes, optimization and debug levels, MIR optimization level, pass overrides,
inlining option, phases, inlined identities, source and dependencies are
bound to the proof. Pass overrides, nondefault MIR optimization levels or
inlining overrides block this adapter. Other changes need fresh evidence.
A supplied `expected` spec must match an independent extraction. Successful
verification repeats the build and checks all bindings after kernel replay.

Each claim retains the four source-to-MIR theorems and adds the following
obligations in one certificate checked by both AnTT kernels.

| Theorem | Requirement |
| --- | --- |
| `layout` | Scalar size and alignment, reference and byte-owner width, and tuple field offsets match the typed slot model at both endpoints. |
| `lowers` | Executing input MIR and optimized MIR yields the same externally visible observation for every input bit pattern and first failing allocation. |
| `composes` | Direct evaluation of the typed source and optimized MIR establishes the composed relation independently. |
| `optimizedLaw` | For every input satisfying the contract and sufficient resources the optimized body returns normally with the required result and memory. |
| `inlined`, `composedInline` | For each inline-only entry the corresponding physical program fragment agrees with the input MIR and the typed source respectively. |

This end-to-end proof spans all intervening optimizations. Intermediate
pass dumps are unnecessary. The source-to-input theorem already checks
drop elaboration against lexical cleanup. The second relation hides
private call and return events of total scalar leaves so that a call may
inline. It still observes ordered writes, allocations with initialized
bytes, deallocations by serial, final memory, panic disposition, terminal
allocation failure and normal results. Both interpreters must finish
validly. Reachable `Unreachable` and arithmetic overflow on an unchecked
operation are invalid. Every expanded CFG is finite. A cycle or exceeded
expansion budget blocks verification even if the cycle might be dead.

## Codegen scope

For a standalone mono item the theorem ends at that item's own codegen
input. It makes no claim about additional copies in other functions. For
an inline-only root the wrapper inventories matching source scopes in the
MIR of every function item in every local codegen partition, including
shims. Each entry binds the unit, owner instance and scope. A matching shim,
nonlocal owner, unresolved instance, missing site or unsupported instruction
blocks the proof. The trusted boundary includes rustc's complete partition
and scope attribution. Completely erased calls without surviving source
scopes cannot be reconstructed from a caller.

Supported inline-only sites consume one scalar and produce one scalar.
They comprise a single assignment between a local definition and a
consuming operation, or a conditional overwrite joining at one continuation.
The latter can have separate constant entries. Each constant bypass must
carry its observed operand to that same join. Each normal path from the
join must hand the unchanged local to one identified aggregate field before
a write, storage change or other use. These are structural checks on the
surrounding context. The semantic theorem starts at the live input and
ends at the live output of the selected scope. It assumes the compiler's
typed storage and scope mapping, including no external aliases to the local.
It does not verify the caller's preparation of that input, behavior after
the join, or progress of intervening caller operations.

## Limits and controls

The [source premises](rust-preservation.md) apply. Additional rules cover
integer switches, checked arithmetic inlined through `Option<u8>`, the
pure cold-path hint, and one immediate partial move from a pair of
`Box<u8>` allocations. Moving a field transfers its serial, leaving the
other live. Each clear requires vacant owner slots. Explicit drops and
their execution order must match source cleanup on all paths, including
early returns and unwind. Byte deallocation cannot panic. Unsupported
layout, projections, calls and instructions fail closed. Rust's type and
borrow checking, typed serialization, translation to AnTT and library
summaries remain trusted. No raw byte reinterpretation, ABI, LLVM lowering,
linking or executable correctness follows from these claims.

The tests cover dev and release, abort and unwind, a redundant conditional,
a folded constant, a local inlined leaf, partial moves and early return.
They mutate fresh target observations while preserving source contracts.
A lost live drop, wrong assertion, skipped unwind cleanup, changed tuple
offset or wrong inlined constant fails an AnTT obligation. A loop, stage
mismatch, absent unit or unsupported pass override blocks generation.

For supported standalone and inline transfers, request the next
[LLVM IR correspondence check](rust-llvm.md) in the same build with
`codegen=True, llvm=True`.
