# Preservation through optimized Rust MIR

`contracts exec rust --check-mir` checks the library of one Cargo package.
The driver resolves the exact workspace package and library target from
locked Cargo metadata, including a custom `[lib]` name. It rechecks the
selection before executing the plan. The default profiles are `rust-dev`
and `rust-release`. Both `exec rust` and `exec rust --check-mir` combine the
declared profile features with explicit `--features`, apply the profile cfgs
and rustflags, and check the target triple against compiler output. When
the Rust project declares profiles, select one or more of those names with
`--profiles`. Two distinct names may select the same Cargo mode. The MIR
receipt keys each build by its requested name and records its Cargo mode
separately. Each profile has its own build identity and result. The endpoint is the MIR that rustc
supplies to code generation. LLVM, object code, executable correctness,
source contracts and progress remain separate obligations.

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

Declare each package under [`rust_artifacts`](contracts-toml.md).
`contracts scorecard` rebuilds every declared package from the root Cargo
manifest and reruns both kernels, including packages with no lowering proofs.
Every configured profile must occur exactly once with its configured flags.
The comparison checks every definition's source and signature, extracted
lowering, compiler settings, LLVM partition digest, symbol, object digest
and instructions. Rustc provides the exact primary archive and LLVM
partition paths. The verifier compares the full extraction digest, every
LLVM partition and the entire rlib byte-for-byte even if no direct proof
was emitted. To keep generated paths reproducible the verifier reserves
the same private directory for a build request on each run. A pre-existing
directory blocks the run. The direct source proofs admit no call or drop
edges. The separate [optimized MIR to LLVM check](rust-llvm.md) records
each codegen instance, including arithmetic and aggregate updates with
conditional destructor and panic continuations.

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
kernels. The live negative control compiles a temporary Cargo library, checks
its object correspondence and invalidates individual stages. In the pinned
image with `CPP_CONTRACTS_DRIVER_BIN` set, run the following command.

```sh
cargo test --release --locked --manifest-path rust/Cargo.toml \
  -p contracts-cli --lib changes_to_optimized_mir -- --ignored
```

The certificate covers the observed stages. Linking, inlining into other
callers, runtime bindings and loaded code identity remain separate
obligations. The scorecard retains every end-to-end obligation. Evaluation
with `--eval-only` emits no semantic claims.

## Run and replay the MIR inventory with `--check-mir`

In the pinned proof image, use the compiler wrapper built from this checkout.
The following commands check the [generic library](../tests/fixtures/mir-preservation)
and then reproduce the receipt with fresh builds and proofs.

```sh
cargo +nightly-2026-08-20 build --locked --manifest-path rust/driver/Cargo.toml
cargo build --locked --manifest-path rust/Cargo.toml -p contracts-cli
export CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver"
set -- exec rust --check-mir --package mir-preservation \
  --manifest-path tests/fixtures/mir-preservation/Cargo.toml
rust/target/debug/contracts --output build/mir.json "$@"
rust/target/debug/contracts "$@" --expected-mir build/mir.json
```

An exit code of 0 requires every definition and every emitted function
instance in every requested profile to have a proof. Exit code 1 means the
inventory contains open obligations. Exit code 2 signals a tool, extraction
or integrity failure, including stale evidence. The gate rejects
`--eval-only`. The default `exec rust` artifact accounting mode has its own
receipt and cannot supply this proof.

## What the receipt binds

The pinned driver enumerates all local HIR functions, methods and closures
in the selected library. It records source identities, signatures and
compiler fingerprints. It snapshots the drop-elaborated input before
asking rustc to collect and partition mono items. It then enumerates every
function in every codegen unit, including external instantiations and shims.
The map from each definition hash to its rows uses rustc's stable hash of
the concrete instance, including its substitutions, and the owning unit.
The symbol and printed name are diagnostic information.

Each supported row includes independently captured typed HIR and two
concrete graphs. Rustc instantiates the source types and both MIR bodies
with the actual instance arguments. The checker compares the source and
both MIR signatures, slot layouts, phases and identities. The input comes
from `mir_drops_elaborated_and_const_checked` at `Runtime(PostCleanup)`.
The output must be the same query result as `instance_mir` and
`optimized_mir` at `Runtime(Optimized)`.

The transformation record retains both CFGs, source locations, cleanup
edges, inline scopes and the per-instance proof. A shared symbol across
different instances, any inlined fragment, an absent pair, an unsupported
instruction or an unmatched local definition leaves the gate open.
`elimination-unproved` means rustc emitted no standalone instance and the
checker has no proof of elimination. A surviving inline scope records
its owner, callee, scope and call location and blocks the corresponding
definition. Completely erased calls cannot be inferred from symbol counts.

The receipt includes the Cargo invocation, rustc flags, target configuration,
optimization and panic settings, driver digest, compiler revision, source
and manifest hashes and digests of the compiler-declared artifacts and
direct dependency files. Each invocation performs two fresh locked Cargo
builds with separate nonces. The second pass reuses a successful proof
only for an identical generated AnTT project in the same process. It
requires identical inventories, compiled artifacts and proof results.
Cargo incremental compilation is disabled. Generated source paths can be
embedded in Rust metadata, so both builds exclusively create a private
directory at the same request-specific path. Concurrent identical requests
need distinct temporary roots. Replaying a receipt requires the same source
and build environment, including paths. A supplied receipt only supplies
the expected result.

## Semantics and trust

The translator independently expands HIR and each MIR control-flow graph
into an observation over arbitrary input bit patterns. It follows boolean
branches, early returns, scalar copies and moves, bitwise operations,
equality and unsigned comparisons. One exclusive scalar referent supports
direct reads and writes. Each write appears in order, including overwritten
values. The checker tracks storage on each MIR path. Locals without
storage markers are always live. A `StorageLive` starts a fresh,
uninitialized lifetime and `StorageDead` ends it. Reads and writes to
dead slots block the proof. A normal exit includes the return value and
final cell. The source implicitly drops one untouched owned parameter that
requires destruction.
Each MIR graph must explicitly drop that same argument at the right point.
A drop is an observable interaction with normal and panic continuations.
The proof compares both continuations, including unwind or abort. The
implementation and termination of the destructor require separate proofs.

For each credited instance, the generated AnTT source and receipt contain
three universally quantified equalities. `lower` compares HIR with input
MIR, `optimize` compares both MIRs and `compose` compares HIR directly with
optimized MIR. The theorem names bind the entire build and the specific
row. Both AnTT kernels must pass with zero axioms and holes. No external
premises or requirement approvals are accepted. This gate cannot approve
a requirement, including one supplied by a target repository.

Trust includes rustc parsing, type and borrow checking, the completeness
of its body and codegen inventories, the driver, symbolic translation and
the proof tools. The model assumes valid, initialized Rust inputs. Calls,
unsafe code, async bodies, aliases, unsupported owner transfers, cycles
and expansions over 256 steps block the affected proof. The checker also
rejects nondefault MIR optimization settings and explicit pass overrides.

## Validation

```sh
ANTT_REQUIRE_REAL_TOOLS=1 RUSTC_DRIVER_REQUIRE_LIVE=1 \
  cargo test --locked --manifest-path rust/Cargo.toml -p contracts-cli \
    --test rust_mir_preservation -- --nocapture
```

The default fixture emits two concrete instances of a generic exchange
with an early return and ordered stores. The `cleanup` feature adds two
instances with a destructor. They must pass in both profiles while the
emitted external functions and shims remain unproved. The `unmatched`
feature checks inline and elimination blockers. The negative controls
exchange instance identities, remove a store, omit a drop and change
optimization settings before replay.
