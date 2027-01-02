# Rust memory proofs

Use `--require-memory` on a compiled Cargo target and
`--require-rust-memory` on the scorecard to require unconditional memory
proofs. A failed gate still emits a receipt if compilation and verification
finished. Keep a separate report for each configured profile.

```sh
contracts --root "$PWD" --container never --format json verify \
  --manifest-path Cargo.toml --profile checked --all-targets \
  --check-error-sources --require-memory --target-dir "$PWD/build/cargo" \
  --cache-dir "$PWD/build/proofs" --json > checked.json
contracts --root "$PWD" --container never --format json scorecard \
  --verify checked.json --rust-target-dir "$PWD/build/cargo" \
  --require-rust-memory
```

The compiler wrapper distinguishes a Cargo compilation from a metadata
probe that a build script runs in its own output directory. That probe
may use the same crate name as the dependency. The compiler answers the
probe without recording an extra unit or changing the build script's
configuration decision. The actual Cargo unit still needs its own
compiler identity, instance inventory and memory proofs.

## What the result means

Each `rust_builds[].memory` records one obligation for every source definition,
including unannotated and unsupported bodies. It also records the instantiated
pre-inline graph digest, compiler symbols bound to those bodies, unbound
instances and unknown external instantiations. The binding check uses HIR
owner, compiler selection, substitutions and the codegen signature. A shim
sharing a function's definition hash cannot inherit that function's proof.

The compiler emits a trace only when all executable statements and all
reachable exits fit the supported rules. Each theorem binds the actual
build, graph, definition, MIR and trace. A shared project per build is
checked by both AnTT kernels with zero axioms and holes. The checker
compares the actual theorem set and file digests with the regenerated
project. An unsupported obligation has no theorem. Every submitted memory
report is recompiled and compared during scorecard replay, even if the
requirement flag is omitted. The flag also rejects missing evidence, open
premises or any failed obligation. Removing the inventory or increasing its
unresolved count regresses the baseline.

Memory proofs leave functional verification, unwind safety, progress and
executable preservation independent. In particular, the ordinary source
status and the CLI exit code can differ. A memory proof on unannotated
code grants no functional credit. No external premise can be accepted by a
source receipt. Independent human review against a trusted integration
baseline remains necessary for requirements, and conditional rows always
block this gate.

## Supported traces

* A unique reference to an initialized integer or boolean supplies a live,
  aligned extent. MIR can write through it, derive a single raw pointer for
  a write and read at offset zero, or reborrow through distinct temporary
  locals for a direct call. The callee must be the exact non-throwing local
  scalar writer with matching target layout. The exclusive holder moves
  down the loan chain and the caller can read again after the call. The
  bound theorem covers each byte within the target ABI extent. It assumes
  the Rust input reference is valid.
* A stack guard can hold an exclusive scalar reference and move between
  locals before invoking a callback. Both its return and unwind edges must
  drop the last owner exactly once. Only empty jumps to the corresponding
  return or resume may follow. The compiler links the actual destructor,
  which must write the scalar without further calls, drops or unwinding.
  The callback's behavior remains an open premise.
* Successful `Box::new` and `Box::pin` construction can transfer a handle
  before such a callback. The compiler identifies Box and Pin by their
  language items and requires a nonzero target layout and a payload that
  needs no drop. The proof keeps the allocation and pin state through
  every handle move and checks both final drop locations. Allocation,
  initialization, callback isolation and deallocation by sysroot glue
  remain conditional. No out-of-memory or destructor liveness claim follows.
* A producer stores an atomic integer payload followed by a true flag. A
  consumer loads that flag and loads the payload only on its true branch.
  Rustc identifies the actual Atomic and Ordering diagnostic items, methods,
  nominal container and projected fields. The proof composes program order
  with the release/acquire edge for a matching flag read. Sequentially
  consistent operations also qualify. The same live object, an initially
  false flag, the matching read and absence of competing writes remain
  external requirements. A weakened flag order has a checked negative
  result for this protocol. This does not assert an observed hardware
  execution or a data race.

Other operations stay open. Examples include pointer arithmetic, escaping
references, custom allocators, arbitrary destructor effects, unresolved
callbacks, generic substitutions, unmatched publication sites and nested
coroutines. A successful prefix never discharges the remainder of a body.

## Live regression

Build the pinned driver and run the integration test in the proof toolchain.
The optional evidence directory must already exist.

```sh
(cd rust/driver && cargo build --locked)
export CPP_CONTRACTS_DRIVER_BIN="$PWD/rust/driver/target/debug/cpp-contracts-rustc-driver"
mkdir -p build/memory
export CONTRACTS_MEMORY_EVIDENCE="$PWD/build/memory"
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-cli \
  --test rust_memory -- --ignored --nocapture
```

The test compares complete fresh and incremental receipt digests. It saves
the compiler and kernel evidence for each compiled variant and logs the
build identities. Rustc rejects the expired reference (E0597), overlapping
exclusive loan (E0499) and second drop (E0382) before a receipt can be
issued. Separate mutations weaken each ordering, change the container,
introduce an extra write and an open generic, or forget a guard. Replay
also rejects deleted, resealed and stale evidence.
