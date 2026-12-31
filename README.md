# cpp-contracts

Source-linked formal contract verification infrastructure for C++ and Rust, with Seastar and `scylla-rust-driver` as pilots.

All core contract inventory, sidecar authoring/linting, boundary registry auditing, dual-kernel axiom-free AnTT verification, mutation testing, incremental replay, complete-coverage gating, M2 executable assurance, and CI/toolchain automation run 100% natively in Rust with zero Python via the workspace in [`rust/`](rust/Cargo.toml):

- **`contracts`** (`rust/crates/contracts-cli`) — unified native CLI for C++ and Rust repositories.
- **`cargo contracts`** (`rust/cargo-contracts`) — native Cargo subcommand forwarding identically to `contracts-cli`.
- **`xtask`** (`rust/xtask`) — native CI orchestration, Linux proof-resource preflight, accepted-toolchain verification/publication (`publish-worker`, `publish-guard`, `publish-selftest`), and downstream CI telemetry (`cargo run --manifest-path rust/Cargo.toml -p xtask -- ...`).
- **`cpp-contracts-macros`** (`rust/contracts-macros`) — zero-dependency stable Rust annotation macro crate emitting inert `#[doc = "cpp-contracts:v1:..."]` metadata only.
- **`cpp-contracts-rustc-driver`** (`rust/driver`) — pinned nightly `rustc_driver` MIR extractor (`nightly-2026-08-20`).
- **`contracts-cpp`** (`rust/crates/contracts-cpp`, `contracts cpp`) — generic, repository-agnostic C++ full verification, generated-source & FSM verification, whole-binary ELF64 deployment verification, executable matrix, pilots, core-suite alignment, Tier 2 protocol progress (`contracts/protocols.toml`), and multi-profile coverage orchestration driven by `contracts.toml` and `contracts/cpp-project.toml`.

```text
Actual C++ AST (libclang) / Rust MIR (rustc_driver)
  → declarative contracts.toml & contracts/boundaries.toml
  → adjacent <source>.contracts.hpp sidecars / #[contract(...)] annotations
  → dual-kernel axiom-free AnTT obligations (antt + antt-core) & M2 executable checks
  → fail-closed JSON / Markdown / SARIF reports, replay bundles, and complete-coverage gates
```

The entire repository is 100% native Rust with zero Python code or runtime dependency.

## Documentation

| Document | Scope |
| --- | --- |
| [Quickstarts (`v0.1.0`)](docs/quickstart.md) | Copy-pasteable end-to-end quickstarts for C++, unmodified 3rd-party C / Linux kernel overlays, Rust workspaces, and AWS AMI / ELF64 production deployment gates. |
| [Frozen `v0.1.0` Schema Inventory](docs/schemas-v0.1.md) | Canonical `v0.1.0` `schema_version`, `kind`, required fields, and fail-closed invariants for all TOML manifests and sealed JSON receipts. |
| [End-to-End User Flows](docs/user-flows.md) | Day-0 bootstrap, author loop, bounded PR CI, release complete-coverage gate, and M2 executable assurance walkthroughs. |
| [CLI Reference](docs/cli.md) | Complete command, flag, output format (`human`/`table`/`json`/`markdown`/`sarif`), container delegation, and exit-code reference for `contracts`, `cargo contracts`, and `xtask`. |
| [`contracts.toml` & `boundaries.toml` Reference](docs/contracts-toml.md) | Strict `deny_unknown_fields` manifest schemas, profile declarations, budget enforcement, and fail-closed boundary registry rules. |
| [Behavioral Expectations](docs/expectations.md) | Specify required behavior, check independent review and replay contract implication proofs. |
| [Verification Coverage Metrics](docs/verification-metrics.md) | Standard 6-axis verification scorecard (Breadth, Depth L0–L4, 3-Tier Progress, Trust/Closure, Integrity/Budgets, Specification Adequacy) and reporting rules for C++ and Rust repositories. |
| [Packaging & Compatibility](docs/packaging.md) | Installing `contracts`, `cargo-contracts`, `cpp-contracts-macros`, and `cpp-contracts-rustc-driver`. |
| [Downstream CI Adoption](docs/downstream-ci.md) | Copyable C++ and Rust downstream CI lanes, measured cold/warm budgets, and warm-cache vs. immutable evidence separation. |
| [Pinned Development Environment](environment/README.md) | Digest-pinned proof toolchain container (`environment/toolchain.lock.json`) containing Clang 22.1.8, Rattle, AnTT, `antt-core`, and Bazel. |
| [`v0.1.0` Release Checklist](docs/release-checklist.md) | Step-by-step release procedure for tagging the toolchain image, freezing versions, running full CI/replay gates, cutting `v0.1.0`, and transitioning `AGENTS.md`. |
| [Changelog](CHANGELOG.md) | Summary of capabilities and changes shipped for `v0.1.0`. |

## Quick Start

```bash
# Build and test the native Rust workspace
cargo test --manifest-path rust/Cargo.toml --workspace --locked

# Initialize declarative contracts.toml and contracts/boundaries.toml in a repository
cargo run --manifest-path rust/Cargo.toml -p contracts-cli --locked -- \
  init --lang cpp --build cmake --name my_cpp_lib
# Or via the Cargo subcommand for Rust repositories:
cargo contracts init --lang rust --build cargo --name my_rust_crate

# Inspect environment, contracts.toml, and container delegation plan
contracts doctor --check-container

# Validate the trust & impossibility boundary registry
contracts boundaries validate

# Verify locked toolchain manifest, accepted @sha256 image, and workflow policies via xtask
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain check --check-workflows .github/workflows

# Run host CI checks via xtask
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  ci source --output build/ci/source
```

## Repository boundaries

`dkropachev/cpp-contracts` is a **generic, repository-agnostic** verifier with zero target-specific crates. Target-specific proof models, protocol tables, selector tables, harnesses, and fixtures live in their target repositories (such as `dkropachev/seastar/contracts/` or `dkropachev/scylla-rust-driver/contracts/`), not in `cpp-contracts`.

| Repository | Purpose |
| --- | --- |
| [dkropachev/cpp-contracts](https://github.com/dkropachev/cpp-contracts) | Generic, repository-agnostic native Rust verification tooling, frontends, proof engines, incremental replay, coverage/boundary gates, pinned proof environment, and project planning (`main`). Must not accumulate target-specific `.antt` models, harnesses, selector specs, or hardcoded mock bindings. |
| [dkropachev/seastar](https://github.com/dkropachev/seastar) | Seastar integration: `contracts.toml`, `contracts/boundaries.toml`, `contracts/verifier.rev`, adjacent `*.contracts.hpp` sidecars, Seastar-specific `.antt` models/harnesses/fixtures, library tests, and CI workflows (`experiments/cpp-contracts`). |
| [dkropachev/scylla-rust-driver](https://github.com/dkropachev/scylla-rust-driver) | Scylla Rust driver integration: `contracts.toml`, `contracts/boundaries.toml`, `contracts/verifier.rev`, `#[contract(...)]` source annotations, Scylla-specific `.antt` models/harnesses/specs, library tests, and CI workflows (`experiments/cpp-contracts`). |
| [scylladb/seastar](https://github.com/scylladb/seastar) | Read-only upstream synchronization source. |
| [scylladb/scylla-rust-driver](https://github.com/scylladb/scylla-rust-driver) | Read-only upstream synchronization source. |

Never push, open PRs, comment, or trigger workflows on read-only upstream repositories. Seastar work starts from the [recorded baseline](docs/baselines/seastar.md); the [full issue backlog](https://github.com/dkropachev/cpp-contracts/issues) tracks ongoing work.

## Verification principles

- **Repository-agnostic verifier:** Keep `cpp-contracts` strictly generic across C++ and Rust repositories. Do not place target-specific proof models, selector catalogs, harnesses, or hardcoded mock bindings in `cpp-contracts`.
- **Inventory and explicit coverage:** Inventory all in-scope first-party library functions. Bootstrap explicit `pending` contracts, reject missing entries, and require completed contracts for new or changed functions.
- **Annotation readiness != proof verdict:** Keep annotation readiness (`ready`/`pending`) strictly separate from proof outcomes (`proved`, `conditional`, `violated`, `unproved`, `unsupported`, `tool-error`, `unexamined`). Source-linked correspondence is required; handwritten models, hardcoded template bindings, canonical domain fixtures, name-only anchor checks, copied standalone pilot snippets, or catch-all prefix classification never certify the original C++ or Rust functions and must never satisfy a whole-project coverage gate.
- **Safety != progress:** Safety proofs never discharge liveness/progress (`progress.discharged_by_safety = false`). Conditional progress requires explicit scheduler, fairness, wakeup, timer, memory, and I/O premises.
- **Dual-kernel, axiom-free checking:** Verification requires both `antt` and `antt-core` (`antt_kernel = "both"`) with `allow_axioms = false` and `allow_holes = false`; `--allow-axioms` and `--allow-holes` fail closed everywhere.
- **Explicit trust boundaries & provenance:** State trusted components, external assumptions, and examined build profiles in `contracts/boundaries.toml`. Unsupported constructs and incomplete dependencies propagate to callers. Bind evidence and caches to source, contracts, dependencies, models, profiles, and toolchains; executable assurance also binds build/link inputs and binary artifacts.
- **Fail-closed CI & bounded PR lanes:** Run bounded incremental checks on PRs and full multi-profile verification / complete-coverage gating (`contracts gate`) on wider lanes.

Initial C++ target profiles are Linux x86-64, C++23/26 and dev/debug/release; Rust target profiles are `rust-dev` and `rust-release`. Unexamined configurations must be reported explicitly.

## License

[Apache License 2.0](LICENSE).

### Checking derive macros in a Rust workspace

Run `contracts --root . verify-macros --dep demo_macros=demo-macros --derive demo_macros::MyDerive --target-dir build/probes`.
The dependency key is the Rust import alias. The package name comes from the
dependency manifest. Each temporary crate starts with a copy of the workspace
lockfile when available. Cargo can update that copy offline without modifying
the workspace. The optional target directory reuses compiled dependencies
across runs. Configure supported field types and attributes in `[proc_macros]`
in `contracts.toml`. Probe results describe compilation of the generated code.

To check generated methods too, run the command inside the proof environment
with `--container never` and append `--verify-expanded-mir --driver-bin <path>`.
For every probe that compiles, this runs fresh source verification with the
pinned driver and embeds the verification receipt in the JSON report.
Methods without contracts can compile and still be unproved. A failed probe
or proof returns exit code 1. A verifier or receipt error returns 2.
