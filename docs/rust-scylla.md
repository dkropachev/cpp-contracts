# Scylla Rust driver jobs

The experiment on [the driver fork](https://github.com/dkropachev/scylla-rust-driver/tree/experiments/cpp-contracts) pins this repository in `contracts/verifier.rev`. Both `contracts scylla` and `cargo contracts scylla` call the same Rust library on Linux. Use the checkout at that pin to build the CLI and the separate nightly compiler helper.

```bash
cargo +stable build --manifest-path rust/Cargo.toml --locked --release -p contracts-cli
cargo +nightly-2026-08-20 build --manifest-path rust/driver/Cargo.toml --locked
cargo +stable test --manifest-path rust/Cargo.toml --locked -p contracts-scylla
```

## Running a job

Use a clean driver checkout with its experiment lock applied. The fork's
`contracts/CI.md` describes preparation, image and Cargo mounts, the
three-node runtime setup, and how to collect a full attempt. The proof
image sees the pinned verifier at `/workspace` and the driver at
`/driver`. Only the driver's ignored `build/` directory needs to be
writable in either checkout.

```bash
runner=/workspace/rust/target/release/contracts
"$runner" --root /driver boundaries validate
"$runner" --root /driver scylla run source --verifier /workspace --run-id example-1
"$runner" --root /driver scylla gate source --verifier /workspace --run-id example-1
```

Each worker starts with a fresh build directory. A source gate needs only
the source receipt. A full gate needs the full, matrix, loaded, benchmark
and runtime receipts from the same driver revision, verifier revision,
lockfiles, image declaration, boundary registry and attempt. Copy these
five JSON files to one driver's `build/receipts/`. Run the gate from a
checkout of that same revision with the same lock. The gate needs no
network, proof binaries or cluster. It trusts artifact delivery
from the workflow. Receipt checks alone cannot re-execute the proofs.

The gate writes `build/coverage.json` and `build/coverage.md`. A passing
selection still reports the whole driver as unproved. Add
`--require-whole` to return exit code 1 while blockers remain. Failed
workers retain the stage log, partial timing data and any available
failed scalar cases. Use a fresh attempt after a failure.

## What runs where

The Rust workspace owns the job plan, process deadlines and resource
measurements, source and full evidence reconstruction, default and
all-feature operation ledgers, public law selection, task registration
ownership, replay checks, Cargo request selection, benchmark phases,
runtime controls and final gate. The manifest declares two base profiles.
The matrix probes distinguish additional feature requests. Grouping two
requests into one class gives neither request proof credit.

`contracts-scylla` (`rust/crates/contracts-scylla`) is 100% native Rust with
zero Python. All pilot `.antt` models, harnesses, selector specifications,
source-contract and temporal/incremental/executable/dual-kernel proof stages,
and receipts are constructed and executed directly in Rust inside
`dkropachev/cpp-contracts`. The target driver fork
(`dkropachev/scylla-rust-driver`) remains a thin overlay containing only
`contracts.toml`, `contracts/boundaries.toml`, `contracts/verifier.rev`, source
`#[contract(...)]` annotations, library tests, and thin CI workflows.

## Standalone inventory

From the driver root, run the following command with the experiment lock
in place and `VERIFIER` set to the pinned checkout. Use a fresh output
directory for each collection.

```bash
mkdir -p build
"$VERIFIER/rust/target/release/contracts" scylla collect build/inventory \
  --rustc-wrapper "$VERIFIER/rust/driver/target/debug/cpp-contracts-rustc-driver"
```

The collector stores the raw compiler invocation, source receipts, call
dependencies and coroutine dispatch mappings. Cargo builds in a fresh
directory at a stable path for each checkout because dependency metadata
can contain that path. Concurrent collections need separate checkouts.
Every invocation has its own nonce. Compare the profile fingerprints and
units across runs. The raw extraction digest includes the nonce.

A successful collection identifies dev targets. It leaves scalar
translation and contract type checking unexamined. Use the source or full
job to check proof obligations and the release profile.

## Loaded executable replay

Use `contracts scylla loaded build/matrix --verifier "$VERIFIER"`
from the prepared driver checkout in the proof image. Add
`--requests FILE` to include more stable Cargo requests. The file must
contain an array of objects such as
`[{"defaults":false,"features":["scylla/metrics"]}]`.
The Rust CLI matches each cold result to its primed build, checks the
selected predicate and its assumptions and hashes the retained files.
The compiler and executable adapter runs once per request and cache
state. The CI selection always uses the two standard requests.
`--require-whole` rejects a conditional entry as evidence for the entire
executable.

The default job records 852 files. Each request has a cold and a primed
build. Each build has three shared files and 105 files per profile.
The gate derives their paths from the selection. It requires a digest for
every path and checks the image, link, entry index and operation listing
against the profile record. The worker also reads and hashes the files.
Keep the complete packages to repeat that check.

## Checking retained packages

Keep the entire worker checkout, including the uncompressed proof
packages. The following comparison independently reconstructs the
selection from the source worker's files. It leaves both the inputs and
the original receipt unchanged.

```bash
SCYLLA_JOB=source SCYLLA_JOB_ROOT=/driver cargo +stable test --release --locked \
  --manifest-path rust/Cargo.toml -p contracts-scylla --test jobs -- --ignored
```

Use `SCYLLA_JOB=full` with a full worker checkout or `SCYLLA_JOB=loaded`
to check the retained executable packages. For a matrix checkout,
set `SCYLLA_REPLAY_BUILD=/driver/build` and run the ignored
`features_retained` and `replay_retained` tests. These controls exercise
missing kernel logs, changed compiler inputs and incomplete selections on
private copies.
