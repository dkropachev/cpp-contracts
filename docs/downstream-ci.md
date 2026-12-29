# Downstream CI Adoption and Measured Budgets

This document records the bounded downstream CI pattern for adopting
`cpp-contracts` in C++ and Rust repositories without placing proof tooling on
the ordinary build and unit-test path, together with real cold and warm
measurements collected via `cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- measure-downstream`.

See [`docs/packaging.md`](packaging.md), [`docs/cli.md`](cli.md), and
[`docs/contracts-toml.md`](contracts-toml.md) for package installation,
CLI flags, and manifest schemas.

## Copyable Downstream Examples

- **C++**: [`examples/downstream-cpp/`](../examples/downstream-cpp/README.md)
  ([workflow](../examples/downstream-cpp/.github/workflows/ci.yml))
  - Ordinary build/test (`./scripts/build_and_test.sh`) requires only a C++23
    compiler (`clang++` or `g++`); adjacent `.contracts.hpp` sidecars are never
    included by ordinary translation units and require no proof tools or Rust.
  - Bounded PR verification runs inside the pinned toolchain container using
    `contracts --container never --root /source --output /source/build/contracts-pr verify --suite all --profile c++23-dev --json`,
    the project's compilation database (`build/compile_commands.json`), and
    adjacent sidecar (`src/math_ops.cc.contracts.hpp`).
- **Rust**: [`examples/downstream-rust/`](../examples/downstream-rust/README.md)
  ([workflow](../examples/downstream-rust/.github/workflows/ci.yml))
  - Ordinary build/test (`cargo +stable test`) depends **only** on
    `cpp-contracts-macros` (zero runtime dependencies, inert doc metadata only)
    and requires no nightly toolchain, Clang, or proof tools.
  - Bounded PR verification installs the pinned nightly extractor
    (`nightly-2026-08-20` with `rustc-dev`, `llvm-tools-preview`, `rust-src`)
    and invokes `cargo-contracts --container never --root /source --output /source/build/contracts-pr verify --suite all --profile rust-dev --json`
    inside the pinned proof image (or scopes a package explicitly via
    `--manifest-path` and `--package downstream_rust_example`).

## Measured Cold vs. Warm Downstream Runs

Measurements were collected in the pinned proof toolchain container
(`ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e`,
Clang 22.1.8, AnTT/AnTT-core `3237c149`, Rust `stable` 1.98.1 +
`nightly-2026-08-20`). Reproduce downstream build/test and verification
telemetry with:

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
| `examples/downstream-cpp` | `c++23-dev`, `source_roots = ["src"]` in `contracts.toml` | 3 | `c++23-debug`, `c++23-release`, `c++26-dev`, `c++26-debug`, `c++26-release` |
| `examples/downstream-rust` | package `downstream_rust_example`, `rust-dev` | 3 | `rust-release` |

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
> actions; those require the pinned proof container with explicit host resource
> preflight (`xtask proof-resources host`) and `[budgets]` limits in
> `contracts.toml`, and MUST be measured on the target repository's real
> fixtures before widening the required PR lane.

## Warm Cache Strategy and Evidence Separation

Downstream workflows keep mutable build caches strictly separate from immutable
proof evidence:

1. **Ordinary build cache** (`build/` for C++, `~/.cargo/registry` + `target/`
   for stable Rust): accelerates ordinary compilation and unit tests only; never
   consulted by proof reuse.
2. **Extractor build cache** (`target-contracts/` for Rust nightly
   `rustc_driver`): caches upstream dependency crates across PR runs, yielding
   a ~5.5x extraction speedup (`0.7502 s` cold -> `0.1361 s` warm) while
   ensuring the target crate is freshly extracted on every verification run.
3. **Immutable checked-evidence store** (managed under `.cache/contracts-evidence`
   by `contracts-incremental`):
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
   each sealed run exports a replay bundle via `contracts bundle` packaging
   source mappings, proof inputs, build/profile identities, assumptions,
   fairness/progress premises (`discharged_by_safety: false`), dual-kernel
   receipts, and dependency edges, together with structured cost telemetry
   (extraction/selection/proof/total wall times, `peak_rss_kib`, cache hits and
   misses, and `widened_reasons`). CI jobs verify Phase 1 bundle integrity and
   source correspondence fail-closed via
   `contracts replay <BUNDLE> --verify-against-source <DIR> --strict`
   and enforce Phase 2 clean-vs-incremental equivalence via
   `contracts gate --clean-reference <CLEAN_BUNDLE> --incremental <INC_BUNDLE>`.

## Retained Proof Evidence and Visible Failures

Every verification job uploads its run output directory (`build/contracts-pr` or
`build/contracts-nightly`) using `if: always()` so reports, extracted shared
inputs, bindings, and diagnostics remain inspectable after both passes and
failures. Checker commands never mask exit codes (e.g., no `|| true`):

- Exit `0`: selected scope proved with zero tool errors.
- Exit `1`: incomplete proof, unproved obligation, budget/policy failure, or checked contract violation.
- Exit `2`: tool, freshness, symlink/path-traversal, or configuration error.

## Consolidated Complete-Coverage CI Gate (`contracts gate`)

Multi-profile C++/Seastar (e.g. the 6-profile `c++23`/`c++26` x `dev`/`debug`/`release`
matrix declared in `contracts.toml`) and Rust (`rust-dev` + `rust-release`) CI
pipelines join their per-job artifacts in a final fail-closed gate using
`contracts gate` (or `cargo contracts gate`):

```sh
contracts gate \
  --all-profiles \
  --clean-reference build/ci/clean-bundle \
  --incremental build/ci/incremental-bundle \
  --profile-reports build/ci/profile-reports.json \
  --boundary-registry contracts/boundaries.toml \
  --boundary-report build/ci/boundary-report.json \
  --budget-check \
  --format markdown \
  --output build/ci/gate
```

1. **Manifest and artifact join**: validates the declarative `contracts.toml`
   profile matrix (`--all-profiles`), multi-profile reconciliation inputs
   (`--profile-reports`), Phase 1 & Phase 2 clean-vs-incremental replay bundle
   equivalence (`--clean-reference` + `--incremental`), and the repository's
   boundary registry & accounting report (`--boundary-registry` +
   `--boundary-report`, enforcing canonical `contracts/boundaries.toml`, #219).
2. **Fail-closed regression prevention**: blocks any whole-project complete
   verdict if any required profile is unexamined, any annotation is `pending`,
   any source file is unobserved, any reachable helper is unchecked or treated
   as an axiom, any proof is stale/tampered/unreplayed/cross-profile, any
   incremental run lacks clean-vs-incremental equivalence, any boundary is
   dropped/weakened/promoted to unconditional `proved`, or any artifact leaks
   `progress.discharged_by_safety=true`.
3. **Structured publishing & budget enforcement**: pass `--budget-check` to
   enforce `[budgets]` thresholds from `contracts.toml`, `--format`
   (`human`, `table`, `markdown`, `json`, or `sarif`), and `--output <DIR>` to
   retain canonical gate outputs (and Markdown suitable for
   `$GITHUB_STEP_SUMMARY`). Exit codes remain `0` (complete pass: `proved` or
   `conditional`), `1` (coverage/proof/policy/boundary/budget failure), and `2`
   (tool/integrity/input error).

## When to Run the Wider Suite and Expand the Required PR Lane

| Trigger | Recommended C++ scope | Recommended Rust scope |
| --- | --- | --- |
| Every pull request (required bounded lane) | Single default profile (`c++23-dev`) via `contracts ci --base origin/main --profile c++23-dev --budget-check --strict-hygiene` | Single default package/profile (`rust-dev`), warm `target-contracts` + `cargo contracts ci --base origin/main --profile rust-dev --budget-check` |
| Nightly schedule (`cron`) and release tags (`workflow_dispatch`) | Multi-profile matrix (`c++23-dev`, `c++23-debug`, `c++23-release`, `c++26-dev`, `c++26-debug`, `c++26-release`) + `contracts gate --all-profiles` | Full target set under `--profile rust-release` and `cargo contracts gate --all-profiles` |
| Shared semantics / proof backend / toolchain upgrade | Full host checks, nightly Miri/driver checks, and container proof suite (`contract-checks.yml`) | All three jobs required before merge |

Before expanding the required PR proof lane to additional profiles, packages, or
full Rattle/Bazel MIR targets:

1. Re-run `cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- measure-downstream --repo <PATH> --proof-scope source-contracts`
   (and `--cache-report <JSON>` when measuring warm cache hits) against the
   proposed expanded selection.
2. Record the new selected scope, remaining unexamined profiles, extraction
   time, proof wall time, and peak RAM in this document (or the target repo's
   CI budget doc).
3. Verify the cold wall time and peak RAM stay within the runner's
   `timeout-minutes`, host resource preflight (`xtask proof-resources host`),
   and `[budgets]` limits (`max_cold_elapsed_ms`, `max_warm_elapsed_ms`,
   `max_peak_memory_kib`) in `contracts.toml`.

## Repository CI Structure

Within `dkropachev/cpp-contracts`, [`.github/workflows/contract-checks.yml`](../.github/workflows/contract-checks.yml)
runs three parallel jobs with Cargo/target caching and PR concurrency cancellation:

- `host-checks`: workflow/toolchain policy verification, formatting (`contracts-scylla`),
  workspace Clippy (`-D warnings`), workspace unit/integration tests (including
  `contracts-macros` and lifetime regressions), `cargo-contracts` smoke checks,
  `contracts-cli exec matrix --eval-only`, and `examples/downstream-rust`.
- `nightly-driver-and-miri`: pinned `nightly-2026-08-20` with `rustc-dev` and Miri
  across the concurrency/collections/boundaries/exits fixtures, pinned
  `cpp-contracts-rustc-driver` build, live `contracts-frontend-rust` +
  `contracts-scylla` tests, and native Scylla inventory repeatability.
- `container-proof-suite`: pulls the pinned accepted toolchain image once (in
  parallel with building `cpp-contracts-rustc-driver`), then runs all
  container-backed dual-kernel proof tests and `contracts-cli` verification,
  mutation, IR/x86/concurrency, and executable matrix suites in a single
  hardened network-isolated container invocation.

### Production C++ method checks

Use the [projection plan](cli.md#including-a-linked-method-in-the-six-profile-gate)
with actual optimized CMake builds and the offline Bazel downloads in the
pinned image. Retain the plan, source revision, build inputs and checked
projects with the replay bundles. The conditional claim covers a particular
symbol under the recorded premises. Keep checking coverage, unresolved
targets, equivalence and cache budgets independently.
