# Packaging and Version Compatibility

All C++ and Rust contract verification components live in
`dkropachev/cpp-contracts`, while allowing downstream repositories to install
only the packages required for their language and job lane.

See [`docs/compatibility.json`](compatibility.json) for the machine-readable
supported version matrix.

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

### 2. Core Python Package & C++ Tooling (`cpp-contracts`)

Install the Python package (provides `cpp-contracts` CLI and `cpp_contracts` modules):

```sh
python3 -m pip install --no-build-isolation .
# Or directly from Git:
python3 -m pip install "git+https://github.com/dkropachev/cpp-contracts.git@v0.1.0"
```

C++-only consumers need only pinned Clang (`LIBCLANG_LIBRARY`) for inventory,
sidecar linting, and IR extraction — no Rust toolchain is required.

### 3. Rust Verifier Driver and Cargo Command (`cpp-contracts-rustc-driver`, `cargo-contracts`)

Install the pinned nightly toolchain and components for MIR extraction:

```sh
rustup toolchain install nightly-2026-08-20 --component rustc-dev --component llvm-tools-preview --component rust-src
cargo +nightly-2026-08-20 install --path rust/driver
cargo +stable install --path rust/cargo-contracts
```

Rust-only extraction and verification do not require Clang.

### 4. Proof Backend (Rattle, AnTT, Bazel)

Full proof verification uses the pinned toolchain container recorded in
[`environment/toolchain.lock.json`](../environment/toolchain.lock.json) and
[`docs/compatibility.json`](compatibility.json):

```text
ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e
```

Ordinary downstream build and test jobs NEVER depend on this image or proof toolchain.

## Downstream CI Integration and Measured Budgets

See [`docs/downstream-ci.md`](downstream-ci.md) for copyable downstream C++ and
Cargo CI patterns, measured cold and warm build/extraction/proof costs, warm
cache separation from immutable evidence stores, and when to run wider
multi-profile suites:

- C++ downstream example: [`examples/downstream-cpp/`](../examples/downstream-cpp/README.md)
- Rust downstream example: [`examples/downstream-rust/`](../examples/downstream-rust/README.md)
