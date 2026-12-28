# End-to-End User Flows (Native Rust `contracts`, `cargo contracts`, and `xtask`)

All verification, boundary auditing, incremental replay, complete-coverage gating, M2 executable assurance, and CI/toolchain workflows execute natively in Rust with zero Python dependency.

For full flag references and manifest schemas, see [CLI Reference](cli.md) and [`contracts.toml` & `boundaries.toml` Reference](contracts-toml.md).

---

## Quick Reference: Exit Codes & Integrity Guarantees

| Exit Code | Meaning |
| --- | --- |
| `0` | Pass — check, validation, proof suite, or release gate succeeded cleanly. |
| `1` | Gate failed — policy/hygiene violation, boundary regression, resource threshold unmet, budget breach, or non-proved/violated proof verdict. |
| `2` | Tool or integrity error — invalid config, symlink/path-traversal rejection, forbidden `--allow-axioms`/`--allow-holes`, tampered `terminal_seal`, or missing toolchain binary. |
| `130` | Interrupted (`SIGINT`). |

- **Annotation readiness (`ready`/`pending`) != Proof verdict (`proved`/`conditional`/`violated`/`unproved`/`unsupported`/`tool-error`)**.
- **Safety != Progress** (`progress.discharged_by_safety` is strictly `false`).
- **Dual-kernel axiom-free checking** (`antt` + `antt-core`, `allow_axioms = false`, `allow_holes = false`).

---

## Flow 1: Day-0 Bootstrap

Initialize a new C++ or Rust repository with declarative `contracts.toml`, `contracts/boundaries.toml`, and CI workflow, then verify host/container diagnostics and the accepted toolchain lockfile:

```bash
# 1. Scaffold manifests (C++ / CMake)
contracts init --lang cpp --build cmake --name my_cpp_lib

#    Or for a Rust / Cargo repository:
cargo contracts init --lang rust --build cargo --name my_rust_crate

# 2. Verify contracts.toml, host tools, and hardened container delegation plan
contracts doctor --check-container
contracts --format json doctor --check-container

# 3. Validate the boundary registry schema and on-disk regular non-symlink paths
contracts boundaries validate

# 4. Verify the locked toolchain manifest, immutable @sha256 image, and workflow policies
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain check \
  --image ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e \
  --strict-accepted \
  --check-workflows .github/workflows \
  --output build/ci/toolchain-check.json
```

`contracts init` refuses to overwrite existing files unless `--force` is passed, and always refuses symlinks.

---

## Flow 2: Day-to-Day Author Loop

Iterate rapidly on C++ sidecar contracts (`*.contracts.hpp`) or Rust `#[contract(...)]` annotations, checking readiness, hygiene, fast frontend checks, dual-kernel verification, and adversarial mutation controls:

```bash
# 1. Extract profile inventory (unselected profiles remain explicitly `unexamined`)
contracts inventory --profile c++23-dev \
  --compilation-database build/dev/compile_commands.json \
  --output build/contracts/inventory-dev

# 2. Non-destructively scaffold missing sidecar stubs (preserves existing ready blocks byte-exact)
contracts scaffold --from-inventory build/contracts/inventory-dev/inventory.json

# 3. Inspect annotation readiness backlog (strictly separate from proof status)
contracts backlog --by-subsystem
contracts backlog --pending --format table

# 4. Lint sidecar syntax, bindings, anti-boilerplate rules, and boundary hygiene
contracts lint --strict-hygiene --format human

# 5. Fast developer frontend check on changed files since origin/main
contracts check --changed-since origin/main --strict-hygiene --format human

# 6. Run dual-kernel AnTT verification (antt + antt-core, zero axioms/holes)
contracts verify --suite all --profile c++23-dev --json

# 7. Run adversarial mutation negative controls proving broken contracts fail closed
contracts mutate --suite all --json
```

If host `clang++`/`antt`/`antt-core` are absent, `--container auto` (default) delegates toolchain-dependent steps to the pinned `[toolchain].image` with `--rm --network none`.

---

## Flow 3: Bounded PR CI

Every pull request runs fast incremental diff widening, hygiene/boundary regression checks, incremental cache/budget enforcement, and native Rust workspace CI checks:

```bash
# 1. Bounded PR incremental verification lane with SARIF v2.1.0 + budget enforcement
contracts ci \
  --base origin/main \
  --sarif build/contracts/pr.sarif \
  --budget-check \
  --strict-hygiene \
  --format markdown

# 2. Fail-closed boundary diff rejecting dropped entries, hollowed assumptions, or loosened verdicts
contracts boundaries diff \
  --base build/base/boundaries.toml \
  --head contracts/boundaries.toml

# 3. Host resource preflight (CPU affinity, cgroup v2 memory, kernel, and storage free space)
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  proof-resources host --output build/ci/host-preflight.json

# 4. Native Rust source CI lane (clippy -D warnings, workspace tests, boundary & matrix checks)
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  ci source --output build/ci/source

# 5. Native Rust sharded container proof lane (e.g. cli-positive, closed-calls, cli-violation,
#    source-freshness, codegen, tool-freshness, or bounded)
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  ci proof \
  --proof-selection bounded \
  --image ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e \
  --require-real-tools \
  --output build/ci/proof
```

---

## Flow 4: Whole-Project Release Gate

Before cutting a release or certifying a branch, run durable multi-profile inventory, export and replay self-contained two-phase bundles, audit the boundary registry, and pass the complete-coverage gate:

```bash
# 1. Durable multi-profile inventory across ALL declared profiles (gzipped SHA-256 TU chunks)
contracts inventory --all-profiles --durable --jobs 4 \
  --output build/contracts/release-inventory --format json

# 2. Export and inspect a self-contained two-phase replay bundle from a sealed run
contracts bundle export \
  --run build/contracts/runs/<run-id> \
  --out build/contracts/release-bundle --format json
contracts bundle inspect build/contracts/release-bundle --format json

# 3. Phase 1 fail-closed replay against the live source tree
contracts replay build/contracts/release-bundle \
  --verify-against-source . --strict --format json

# 4. Audit verification report against contracts/boundaries.toml
contracts boundaries audit \
  --report build/contracts/runs/<run-id>/report.json \
  --format sarif

# 5. Whole-library complete-coverage gate + clean-vs-incremental Phase 2 equivalence
contracts gate \
  --all-profiles \
  --profile-reports build/contracts/profile-reports.json \
  --clean-reference build/contracts/clean-bundle \
  --incremental build/contracts/incremental-bundle \
  --budget-check \
  --format table

# 6. Render cryptographically sealed run artifacts in Markdown or SARIF v2.1.0
contracts report --run build/contracts/runs/<run-id> --format markdown
contracts report --run build/contracts/runs/<run-id> --format sarif
```

`contracts gate` refuses exit `0` unless `pending == 0`, `unobserved_source_files == []`, `unexamined_profiles == []`, zero omitted sidecar targets remain, per-profile configuration fingerprints are distinct, `source_revision` agrees across all profiles, `#219` boundaries are never promoted to `proved`, `progress.discharged_by_safety == false`, and clean/incremental bundles are Phase 2 equivalent.

---

## Flow 5: Executable Pilot & 10-Axis Invalidation

Verify compilation preservation from source contracts through LLVM IR, x86-64 ELF64 machine code, TSO concurrency/coroutine lowering, declarative 4-stage pilots, and 5-stage executable coverage matrices:

```bash
# 1. Individual M2 executable assurance stages (dual-kernel AnTT replay)
contracts exec ir   --lang cpp --profile dev     --function scalar_convert_add --json
contracts exec x86  --lang cpp --profile release --function scalar_convert_add --json
contracts exec conc --lang cpp --profile release --json

# 2. Run a declarative 4-stage axiom-clean pilot declared in [exec.pilots.<name>]
contracts exec pilot --name semaphore --profile c++23-dev --json \
  --output build/contracts/pilot-semaphore

# 3. Verify the sealed PilotEvidenceReceipt against live on-disk inputs across all 10 axes
contracts exec verify \
  --receipt build/contracts/pilot-semaphore/pilot-receipt.json \
  --expected-profile c++23-dev --json

# 4. Evaluate the 5-stage executable coverage matrix and replay ExecutableMatrix.antt
contracts exec matrix --repo seastar --json
contracts exec matrix --repo seastar --eval-only --json
```

`contracts exec verify` fails closed if **any of the 10 invalidation axes** drift from the sealed receipt:
1. Target header/source SHA-256
2. Adjacent sidecar SHA-256
3. Executable harness SHA-256
4. Pilot AnTT model files SHA-256
5. Declared build profile ID / optimization flags
6. Compiler binary identity & version
7. Emitted LLVM IR & `DataLayout` digest
8. Compiled x86-64 ELF64 `.o` object digest
9. Dual-kernel `antt` / `antt-core` replay digests
10. Receipt canonical SHA-256 `terminal_seal`

---

## Flow 6: Rust Driver Flow (`cargo contracts` & `contracts scylla`)

Verify Rust crates and the Scylla Rust driver using stable Cargo builds (zero nightly requirement for ordinary builds/tests) alongside pinned `rustc_driver` MIR extraction, M2 executable assurance, Scylla driver suites, and downstream telemetry:

```bash
# 1. Ordinary stable Cargo build/test (proc-macro crate has zero proof-tool dependencies)
cargo +stable test --manifest-path examples/downstream-rust/Cargo.toml

# 2. Rust crate inventory & Cargo feature-space partitioning (#185)
cargo contracts inventory --profile rust-dev \
  --driver rust/driver/target/debug/cpp-contracts-rustc-driver \
  --format json

# 3. Dual-kernel verification and 5-stage executable coverage matrix for Rust driver
cargo contracts verify --suite all --manifest-path examples/downstream-rust/Cargo.toml --json
cargo contracts exec matrix --repo rust-driver --json

# 4. Scylla Rust driver native suites (inventory, backlog, ledger, job execution, and gate)
contracts --root /path/to/scylla-rust-driver scylla collect build/inventory \
  --rustc-wrapper rust/driver/target/debug/cpp-contracts-rustc-driver
contracts --root /path/to/scylla-rust-driver scylla backlog build/inventory
contracts --root /path/to/scylla-rust-driver scylla ledger source build/inventory
contracts --root /path/to/scylla-rust-driver scylla run source --verifier . --run-id local-001
contracts --root /path/to/scylla-rust-driver scylla gate source --verifier . --run-id local-001

# 5. Measure cold/warm downstream wall time, Linux wait4 peak RSS, and cache reuse
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  measure-downstream \
  --repo examples/downstream-rust \
  --lang rust \
  --iterations 2 \
  --output build/ci/downstream-rust-telemetry.json
```

---

## Related Documents

- [Native Rust CLI Reference](cli.md)
- [`contracts.toml` & `boundaries.toml` Manifest Reference](contracts-toml.md)
