# Preservation through optimized Rust MIR

`contracts exec rust --check-mir` checks the library of one Cargo package.
The driver resolves the exact workspace package and library target from
locked Cargo metadata, including a custom `[lib]` name. It rechecks the
selection before executing the plan. The default profiles are `rust-dev`
and `rust-release`. Each profile has
its own build identity and result. The endpoint is the MIR that rustc
supplies to code generation. LLVM, object code, executable correctness,
source contracts and progress remain separate obligations.

## Run and replay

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
