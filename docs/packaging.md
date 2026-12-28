# Packaging and Version Compatibility

All C++ and Rust contract verification components live in
`dkropachev/cpp-contracts` as a native Rust workspace (`rust/Cargo.toml`),
allowing downstream repositories to install only the crates/binaries required
for their language and job lane.

See [`docs/compatibility.json`](compatibility.json) for the machine-readable
supported version matrix, [`docs/cli.md`](cli.md) for the full CLI reference,
and [`docs/contracts-toml.md`](contracts-toml.md) for `contracts.toml` and
`contracts/boundaries.toml`.

## Components and Installation

### 1. Rust Annotation Crate (`cpp-contracts-macros`, stable Cargo)

Downstream Rust crates only add `cpp-contracts-macros` as a normal dependency.
It has zero external dependencies, emits inert HIR `#[doc = "cpp-contracts:v1:..."]`
metadata only, and adds no runtime checks or proof-toolchain dependencies.

```toml
[dependencies]
cpp-contracts-macros = { git = "https://github.com/dkropachev/cpp-contracts.git", tag = "v0.1.0" }
# Or local checkout path:
# cpp-contracts-macros = { path = "../cpp-contracts/rust/contracts-macros" }
```

Verify on stable Cargo without any verifier or Clang installed:

```sh
cargo +stable test
```

### 2. Native Rust Unified CLI (`contracts` and `cargo-contracts`)

Install the unified `contracts` binary (`rust/crates/contracts-cli`) and/or the
`cargo contracts` subcommand (`rust/cargo-contracts`) on stable Cargo:

```sh
cargo +stable install --locked --path rust/crates/contracts-cli
cargo +stable install --locked --path rust/cargo-contracts
# Or directly from Git:
cargo +stable install --locked --git https://github.com/dkropachev/cpp-contracts.git --tag v0.1.0 contracts-cli cargo-contracts
```

For C++ inventory and IR extraction, point `LIBCLANG_LIBRARY` to pinned Clang
22.1.8 or allow `--container auto` (default) to delegate toolchain-dependent
commands to the pinned proof image (`--rm --network none`).

> **Note:** Legacy Python packaging (`pyproject.toml`, `pip install`) has been
> retired. `cpp_contracts/scylla/` (and its transitive Python closure) remains
> temporarily in-tree for the parallel `driver-153` `contracts-scylla` migration.

### 3. Rust MIR Extractor Driver (`cpp-contracts-rustc-driver`)

Install the pinned nightly toolchain and components for Rust MIR extraction:

```sh
rustup toolchain install nightly-2026-08-20 --component rustc-dev --component llvm-tools-preview --component rust-src
cargo +nightly-2026-08-20 install --path rust/driver
```

Rust-only extraction and verification do not require Clang.

### 4. Proof Backend (Rattle, AnTT, Bazel) & `xtask`

Full proof verification uses the pinned toolchain container recorded in
[`environment/toolchain.lock.json`](../environment/toolchain.lock.json) and
[`docs/compatibility.json`](compatibility.json):

```text
ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e
```

Repository CI, proof-resource preflight, accepted-toolchain checking/publication,
and downstream telemetry run natively via `xtask`:

```sh
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- --help
```

Ordinary downstream build and test jobs NEVER depend on this image or proof toolchain.

## Downstream CI Integration and Measured Budgets

See [`docs/downstream-ci.md`](downstream-ci.md) for copyable downstream C++ and
Cargo CI patterns, measured cold and warm build/extraction/proof costs, warm
cache separation from immutable evidence stores, and when to run wider
multi-profile suites:

- C++ downstream example: [`examples/downstream-cpp/`](../examples/downstream-cpp/README.md)
- Rust downstream example: [`examples/downstream-rust/`](../examples/downstream-rust/README.md)
