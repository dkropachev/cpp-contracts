# Downstream CI Adoption and Measured Budgets

This document records the bounded downstream CI pattern for adopting
`cpp-contracts` in C++ and Rust repositories without placing proof tooling on
the ordinary build and unit-test path, together with real cold and warm
measurements collected using `cargo xtask measure-downstream` (replacing the retired `scripts/measure_downstream_ci.py`).

See [`docs/packaging.md`](packaging.md) and [`docs/compatibility.json`](compatibility.json)
for package installation and supported tool versions.

## Copyable Downstream Examples

- **C++**: [`examples/downstream-cpp/`](../examples/downstream-cpp/README.md)
  ([workflow](../examples/downstream-cpp/.github/workflows/ci.yml))
  - Ordinary build/test (`./scripts/build_and_test.sh`) requires only a C++23
    compiler (`clang++` or `g++`); adjacent `.contracts.hpp` sidecars are never
    included by ordinary translation units and require no proof tools or Rust.
  - Bounded PR verification runs inside the pinned toolchain container using the
    project's compilation database (`build/compile_commands.json`), adjacent
    sidecar (`src/math_ops.cc.contracts.hpp`), and explicit `--profile c++23-dev`
    and `--include-prefix src`.
- **Rust**: [`examples/downstream-rust/`](../examples/downstream-rust/README.md)
  ([workflow](../examples/downstream-rust/.github/workflows/ci.yml))
  - Ordinary build/test (`cargo +stable test`) depends **only** on
    `cpp-contracts-macros` (zero runtime dependencies, inert doc metadata only)
    and requires no nightly toolchain, Clang, or proof tools.
  - Bounded PR verification installs the pinned nightly extractor
    (`nightly-2026-08-20` with `rustc-dev`, `llvm-tools-preview`, `rust-src`)
    and invokes `cargo-contracts verify` inside the pinned proof image for
    explicit `--package downstream_rust_example` and `--profile dev`
    (`rust-dev`).

## Measured Cold vs. Warm Downstream Runs

Measurements were collected in the pinned proof toolchain container
(`ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e`,
Clang 22.1.8, Python 3.14.8, AnTT/AnTT-core `3237c149`, Rust `stable` 1.98.1 +
`nightly-2026-08-20`) using:

```sh
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  measure-downstream --repo examples/downstream-rust --lang rust --proof-scope source-contracts
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  measure-downstream --repo examples/downstream-cpp --lang cpp --proof-scope source-contracts
```

Each fixture contains 3 scalar functions (`min_u32`, `wrap_add_u32`,
`checked_inc_u32`). The C++ fixture was also run in its own process so per-language
peak RSS is measured independently without inheriting Rust's high-water mark.

### Selected Scope and Unexamined Profiles

| Fixture | Selected scope | Checked functions | Unexamined profiles (kept explicit in reports) |
| --- | --- | --- | --- |
| `examples/downstream-cpp` | `c++23-dev`, `--include-prefix src` | 3 | `c++23-debug`, `c++23-release`, `c++26-dev`, `c++26-debug`, `c++26-release` |
| `examples/downstream-rust` | package `downstream_rust_example`, `rust-dev` (`dev`) | 3 | `rust-release` |

Unselected profiles and targets are never silently dropped or treated as passed:
the shared verification schema records every unselected profile with
`"status": "unexamined"`.

### Ordinary Build & Test Cost and Overhead (No Proof Tools)

| Fixture | Cold build + test | Warm build / test | Annotation / sidecar overhead | Peak RAM (ordinary build) |
| --- | ---: | ---: | --- | ---: |
| `examples/downstream-cpp` | `0.0559 s` | `0.0006 s` | `0.0000 s` (adjacent sidecar is not compiled) | `66,576 KiB` (`65.0 MiB`) cold; `27,684 KiB` (`27.0 MiB`) warm |
| `examples/downstream-rust` (plain baseline) | `0.3581 s` | `0.0147 s` | baseline | `115,652 KiB` (`112.9 MiB`) cold |
| `examples/downstream-rust` (`cpp-contracts-macros`) | `0.2214 s` | `0.0153 s` | `+0.0006 s` warm (`-0.1367 s` cold within first-touch container OS page-cache variance; `+24.5 MiB` cold proc-macro RSS) | `140,724 KiB` (`137.4 MiB`) cold; `62,456 KiB` (`61.0 MiB`) warm |

### Extraction and Source-Contract Proof Costs

| Fixture | Extraction (cold) | Extraction (warm) | Source-contract proof wall time (cold / warm) | End-to-end incremental run wall time (cold / warm) | Peak RAM (extraction + proof) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `examples/downstream-cpp` | `1.1557 s` | `1.1137 s` | `0.9134 s` / `0.8640 s` | `4.7925 s` / `3.3251 s` | `66,576 KiB` (`65.0 MiB`) extract; `88,660 KiB` (`86.6 MiB`) with AnTT |
| `examples/downstream-rust` | `0.7502 s` | `0.1361 s` | `0.8622 s` / `0.8612 s` | `5.9084 s` / `1.2178 s` (`1.2301 s` small 1-fn edit) | `140,724 KiB` (`137.4 MiB`) |

> **Scope note on proof measurements**: The proof numbers above measure
> `--proof-scope source-contracts` (AnTT elaboration + dual-kernel `antt-core`
> checking across 2 workers). Source-contract checking is intentionally
> reported as `unproved` (`ir_to_rattle_mir` is not run) and therefore never
> populates the immutable checked-evidence store (`hits: 0`, `stored: 0` above),
> while still validating incremental dependency selection (for example, editing
> only `checked_inc_u32` selects only `rustc:28928445...` as `directly_changed`
> and marks `min_u32` and `wrap_add_u32` as `reusable_candidates`). Full
> `--proof-scope full` runs add the Bazel/Rattle MIR compilation and proof
> actions; those require the pinned proof container with `BuildResources`
> budgets (typically 2 build jobs and 8–12 GiB memory ceiling per shard, as
> enforced in `.github/workflows/proof-shard.yml`) and MUST be measured on the
> target repository's real fixtures before widening the required PR lane.

## Warm Cache Strategy and Evidence Separation

Downstream workflows keep mutable build caches strictly separate from immutable
proof evidence:

1. **Ordinary build cache** (`build/` for C++, `~/.cargo/registry` + `target/`
   for stable Rust): accelerates ordinary compilation and unit tests only; never
   consulted by proof reuse.
2. **Extractor build cache** (`target-contracts/` for Rust nightly
   `rustc_driver`): caches upstream dependency crates across PR runs, yielding
   a ~5.5x extraction speedup (`0.7502 s` cold -> `0.1361 s` warm) while
   `force_rebuild=True` guarantees the target crate is freshly extracted on
   every verification run.
3. **Immutable checked-evidence store** (`--evidence-store .cache/contracts-evidence`):
   supports all five verification strategies (`scalar`, `shared`, `lifetime`,
   `async`, and `state-preservation`) and stores only verified records keyed by
   versioned `proof_input_key` (source, IR, contract, dependency, profile/config,
   feature/macro/template expansion, model/strategy, fairness/progress premise,
   compiler/frontend, toolchain, and verifier digests) plus per-target replay
   metadata. Any change in these inputs misses and forces fresh re-verification,
   and incomplete dependency closures (unknown callees or missing dependency
   edges) conservatively widen selection to re-verify all potentially affected
   callers with explicit `widened_reasons`.
4. **Independent replay bundles and cost telemetry**:
   each incremental run writes `replay-bundle.json` (`verification-replay-bundle`)
   packaging source mappings, proof inputs, build/profile identities,
   assumptions, fairness/progress premises (`discharged_by_safety: false`),
   dual-kernel logs, and dependency edges, together with structured cost
   telemetry in `verification.json` (`incremental.run_mode` across `cold`,
   `warm`, and `incremental` runs; extraction/selection/proof/total wall times;
   `peak_rss_kib` / `peak_rss_mb`; `worker_concurrency`; `selected_obligations`;
   `reused_obligations`; `evidence_hits` / `evidence_misses`; and
   `widened_reasons`). CI jobs can audit equivalence against clean reference
   runs and verify source correspondence independently of model/proof validity
   via `contracts replay --bundle ... --compare-bundle ... --evidence-store ...`.

For a full verification of multiple targets, the shared scalar driver opens
an empty private Bazel disk cache after extraction and removes it before
rechecking freshness. The Rust example can build the pinned Rattle libraries
once for all three functions. Each function keeps its own Bazel output tree,
AnTT cache, kernel checks, theorem and verdict. The driver checks the captured
action graph for `no-cache` on every Rattle action for `//:checked`. This
temporary cache is independent of incremental verification and never supplies
results to another run.

## Retained Proof Evidence and Visible Failures

Every verification job uploads its run output directory (`build/contracts-pr` or
`build/contracts-nightly`) using `if: always()` so reports, extracted shared
inputs, bindings, and diagnostics remain inspectable after both passes and
failures. Checker commands never mask exit codes (e.g., no `|| true`):

- Exit `0`: selected scope proved with zero tool errors.
- Exit `1`: incomplete proof, unproved obligation, or checked contract violation.
- Exit `2`: tool, freshness, or configuration error.

## Consolidated Complete-Coverage CI Gate (`coverage-gate` / `gate`)

Multi-profile C++/Seastar (e.g. the 6-profile `c++23`/`c++26` x `dev`/`debug`/`release`
matrix) and Rust (`rust-dev` + `rust-release`) CI pipelines join their per-job
artifacts in a final fail-closed gate using `contracts gate` (or `cargo contracts gate`):

1. **Manifest join**: validates the coverage/inventory manifest
   (`annotation-coverage`, `rust-workspace-coverage`, or `rust-function-inventory`),
   all per-profile `verification-replay-bundle` outputs (#186), clean reference
   replay bundles (`--clean-replay-bundle` checked via
   `compare_clean_and_incremental`), the required configuration matrix
   (`--profile-matrix`), and the repository's boundary registry & accounting
   report (`--boundary-registry` + `--boundary-report`, compatible with
   Seastar's `contracts/boundaries/impossible-and-trusted.json`, #219).
2. **Fail-closed regression prevention**: blocks any whole-project complete
   verdict if any required profile is unexamined, any annotation is `pending`,
   any source file is unobserved, any reachable helper is unchecked or treated
   as an axiom, any proof is stale/tampered/unreplayed/cross-profile, any
   incremental run lacks clean-vs-incremental equivalence, any boundary is
   dropped/weakened/promoted to unconditional `proved`, or any artifact leaks
   `progress.discharged_by_safety=True`.
3. **Consolidated JSON + Markdown publishing**: pass `--write-json` and
   `--write-markdown` (suitable for `$GITHUB_STEP_SUMMARY`) to publish
   per-operation outcomes, per-profile configuration status, active
   assumptions, strict coverage/outcome counts, blockers, aggregated wall-time /
   peak-RSS / cache-hit telemetry, and exact replay commands. Exit codes remain
   `0` (complete pass: `proved` or `conditional`), `1` (coverage/proof/policy/boundary
   failure), and `2` (tool/integrity/input error).

## When to Run the Wider Suite and Expand the Required PR Lane

| Trigger | Recommended C++ scope | Recommended Rust scope |
| --- | --- | --- |
| Every pull request (required bounded lane) | Single default profile (`c++23-dev`), scoped `--include-prefix` | Single default package/profile (`rust-dev`), warm `target-contracts` + `--evidence-store` |
| Nightly schedule (`cron`) and release tags (`workflow_dispatch`) | Multi-profile matrix (`c++23-dev`, `c++23-debug`, `c++23-release`, `c++26-dev`) | Full target set under `--profile release` (`rust-release`) and feature variants |
| Shared semantics / proof backend / toolchain upgrade | Full bounded C++ shards (`contract-checks.yml`) AND bounded Rust proof (`rust-checks.yml`) | Both lanes required before merge |

Before expanding the required PR proof lane to additional profiles, packages, or
full Rattle/Bazel MIR targets:

1. Re-run `cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- measure-downstream` against the proposed expanded
   selection (both cold and warm).
2. Record the new selected scope, remaining unexamined profiles, extraction
   time, proof wall time, and peak RAM in this document (or the target repo's
   CI budget doc).
3. Verify the cold wall time and peak RAM stay within the runner's timeout and
   memory limits (`timeout-minutes` and `--build-memory-mb`).

## Repository CI Lane Separation

Within `dkropachev/cpp-contracts`:

- [`.github/workflows/rust-checks.yml`](../.github/workflows/rust-checks.yml)
  runs Rust stable macro/example tests, pinned nightly MIR extraction tests,
  packaging/example tests, and bounded Rust proof verification without Clang.
- [`.github/workflows/contract-checks.yml`](../.github/workflows/contract-checks.yml)
  runs C++ source regressions and bounded C++ proof shards without the Rust
  driver, skipping pure-Rust-only changes via `paths-ignore`.
- Shared changes (`rust/**`, `docs/cli.md`, `docs/contracts-toml.md`,
  `docs/user-flows.md`, `docs/compatibility.json`,
  `environment/toolchain.lock.json`) trigger **both** workflows so both
  frontends stay verified together. (`cpp_contracts/scylla/` remains temporarily
  in-tree for the parallel `driver-153` `contracts-scylla` migration.)
