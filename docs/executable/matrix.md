# M2 Executable Coverage Matrix (`#210`)

Use `contracts exec matrix --spec clean.json --incremental-spec incremental.json`
with `schema_version` set to `2`, `scope` set to `preservation` and
`repo_kind` set to `generic` for any project supplying the five x86-64
stages. Declare the exact roots and profiles. Give each cell a distinct
identity and supply a separate incremental run. The CLI's built-in
`--repo generic`, `seastar` and `rust-driver` examples are synthetic controls.

The evaluator checks the supplied evidence records. It cannot establish
the truth of a producer's receipt flags on its own. Replay the underlying
stage proofs against the actual inputs before constructing those records.
The matrix theorem concerns their composition.

The Scylla driver adapter uses a separate `compiled-pilot` scope. It checks
source anchors, the pilot source binding, exported LLVM functions, decoded
object code and a linked self-check. A successful result is conditional and
covers only those pilot checks. The scope is bound into the replay digest and
report. The preservation command rejects pilot input.

| Stage | Evidence required for a successful stage |
| --- | --- |
| Source sidecar | `checked-source-sidecar` |
| Source verification | `checked-source-verification` |
| LLVM IR | `checked-llvm-ir-correspondence` |
| x86-64 | `checked-x86-64-preservation` |
| Concurrency lowering | `checked-concurrency-lowering` |

Conditional stages need explicit premises or declared conditional boundaries.
Clean and incremental evidence must match on matrix identity, profile,
feature sets, cells, stage inputs, progress premises, dependency digests,
symbol and relocation counts, boundary assumptions and exclusions.

## Package Architecture

- **`contracts-exec::matrix`** (`rust/crates/contracts-exec/src/matrix/`):
  Defines `ExecutableMatrixSpec`, `MatrixCell`, `DeclaredConfiguration`,
  `PublicRootRequirement`, `LinkedDependencySpec`, `StageEvidence`,
  `StageEvidenceChain`, `EquivalenceJustification`, `BoundaryEntry`,
  `ExcludedExtension`, `ProgressMetadata`, signed stage receipt builders, and
  Rust Cargo feature-partition equivalence justifications (`contracts-frontend-rust`).
  Implements fail-closed per-stage cryptographic validation (including live `#201`
  LLVM IR preservation validation), per-cell evaluation,
  equivalence-class validation, clean vs content-addressed incremental replay,
  semantic equivalence verification, exact
  `(public_root, configuration_id, stage)` failure attribution, and real measured
  time/memory/cache telemetry.
- [`ExecutableMatrix.antt`](../../rust/crates/contracts-exec/antt/matrix/ExecutableMatrix.antt):
  Constructive, axiom-free AnTT specification (0 axioms, 0 holes) formalizing
  5-stage continuity, configuration/profile/feature binding, dependency digest
  pinning, reachability & symbol/relocation completeness, equivalence soundness,
  clean-vs-incremental equivalence, `#219` boundary honesty (including matrix-level
  weakened-boundary rejection), and progress/safety separation, together with
  6 universal meta-theorems.
- **Dual-kernel proof replay (`contracts exec matrix`)**:
  Generates matrix-bound AnTT proof obligations directly from evaluated matrix
  digests and facts, replays them
  through both AnTT kernels (`antt` + `antt-core`), binds
  `ExecutableMatrixReceipt`, and validates receipts fail-closed.

## Cross-Language Coverage Matrices

### C++/Seastar (`repo_kind="seastar"`)

- **Build profiles (all 6 Linux `x86_64-unknown-linux-gnu` profiles):**
  `c++23-dev`, `c++23-debug`, `c++23-release`, `c++26-dev`, `c++26-debug`, `c++26-release`.
- **TLS providers:** `openssl` (`libssl.so.3`) and `gnutls` (`libgnutls.so.30`).
- **Public roots:** TLS handshake, RPC protocol/framing, HTTP/JSON handlers,
  metrics collection/export, and async teardown (`seastar::gate::close`).
- **Linked dependencies:** `libseastar.a`, `liburing.so.2`, and the selected TLS
  shared library, each pinned by `(abi_digest_sha256, symbol_table_sha256, content_sha256)`.
- **Trust boundaries (`#219`):** External C TLS libraries (OpenSSL/GnuTLS) and
  Linux kernel `io_uring`/syscall boundaries remain explicitly cataloged per cell
  and at the matrix level.

### Rust Driver (`repo_kind="rust-driver"`)

- **Build profiles:** `dev` and `release` (reusing `contracts-frontend-rust` profile definitions).
- **TLS providers:** `openssl-010` (`openssl-sys-0.9`) and `rustls-023` (`rustls-0.23`).
- **Stable Cargo feature combinations & generated code:** `chrono-04`, `time-03`,
  `num-bigint-03`, `num-bigint-04`, `secrecy-08`, `secrecy-10`, `metrics`,
  generated proc-macro user-type implementations (`macros`, `is_generated_impl=True`),
  and async session teardown.
- **Justified equivalence classes (`#185`):** feature-partition equivalence
  justifications reuse `contracts-frontend-rust` feature closures and aliases so equivalent Cargo feature
  spellings map to a verified representative cell only with cryptographic proof of
  closure equality, identical artifact digest, identical dependency digests,
  matching compiler/profile, and full member symbol coverage.

## Continuous 5-Stage Proof Chain

Every matrix cell carries 5 strictly separated stages:

1. `source` (`checked-source-verification`): M1 source-level verification bound to
   `m1_coverage_gate_digest` (`#189`) and `annotation_status == "ready"`.
2. `llvm_ir` (`checked-llvm-ir-correspondence`): `#201` LLVM IR refinement receipt
   cryptographically validated via `validate_preservation_evidence`.
3. `target_x86_64` (`checked-x86-64-preservation`): `#203` Linux x86-64 machine-code
   preservation receipt + unresolved relocation inventory.
4. `concurrency_lowering` (`checked-concurrency-lowering`): `#205` x86-64 TSO memory
   ordering, coroutine lowering, and single-destruction receipt with explicit
   `progress.discharged_by_safety == False` and explicit progress premises.
5. `linkage_and_loading` (`checked-elf-linkage-and-loading`): `#18`/`#209` SysV x86-64
   ELF linkage, symbol resolution, relocation resolution, and pinned dependency digests.

Non-proof substitutes (`compilation-only`, `hash-only`, `differential-run-only`,
`disassembly-only`, `object-hash-only`, `unverified-link`) are unconditionally rejected.

Continuous cryptographic handoffs are enforced across every adjacent pair:

```text
source.output == llvm_ir.input
llvm_ir.output == target_x86_64.input
target_x86_64.output == concurrency_lowering.input
concurrency_lowering.output == linkage_and_loading.input
linkage_and_loading.output == cell.artifact_digest_sha256
```

Every stage is additionally bound to the cell's exact
`(public_root, configuration_id, profile_id, feature_set)` tuple so swapping
`dev` <-> `release` or `openssl` <-> `gnutls` evidence fails closed with exact
`(public_root, configuration_id, stage)` attribution.

## Trust Boundaries, Progress Separation, and Excluded Extensions

- **Annotation readiness vs proof outcomes:** `annotation_status="pending"` blocks a
  complete verdict (`incomplete`) even if all stage proofs pass.
- **Safety vs progress:** `progress.discharged_by_safety` MUST always be `false`;
  setting it `true` fails closed (`progress-safety-conflation`) in both Rust and AnTT.
- **`#219` trust boundaries:** Any cell touching a `#219` compiler/FFI/kernel boundary
  or carrying active assumptions/progress premises can reach at most `conditional`,
  and the matrix can reach at most `complete-conditional` — never `complete-proved`.
  Dropping, weakening (`enforced=False`), or promoting a boundary fails closed.
- **Separate `excluded_extensions` ledger:** Architecture extensions (e.g.,
  `aarch64-unknown-linux-gnu`, `x86_64-apple-darwin`) and unstable Cargo features
  (e.g., `unstable-cloud`, `unstable-host-listener`) are tracked explicitly with
  status `unexamined` or `unsupported` and are never silently omitted or promoted to
  `proved`.

## Clean vs Incremental Replay & Telemetry

- `evaluate_matrix_clean` evaluates every cell from scratch.
- `evaluate_matrix_incremental` reuses a content-addressed `MatrixCellCache` keyed by
  each cell's full input digest (including all linked dependency digests, stage
  receipts, root symbol requirements, boundary registry digest, and M1 gate digest).
- Changing any linked dependency digest automatically invalidates the affected cell's
  cache key, forces selective re-verification, and fails closed on `dependency-drift`.
- `compare_clean_and_incremental` verifies exact semantic fingerprint equality
  between clean and incremental replay; corrupted or diverging cache entries fail
  closed (`incremental-divergence`).
- `MatrixTelemetry` records measured `verification_time_ms`, `peak_memory_kib`,
  `traced_peak_memory_kib`, `cache_hits`, `cache_misses`, `reverified_cells`,
  `runtime_overhead_ns`, and optional `within_overhead_budget`.

## Dual-Kernel AnTT Verification

All matrix completeness and continuity obligations are replayed inside pinned
container image `7702c5d1fda9` (`--network none --userns=keep-id`) through:

1. `antt check src` (requiring exit `0` and `0 with holes`)
2. `antt-core --kernel both --allow-native-ext nat --show ...`
   (requiring exit `0`, `kernel: new`, `kernel: proved`, `axioms: none`,
    terminal `passed`, and every generated theorem + universal meta-theorem verified;
    ZERO `--allow-axioms`, ZERO `--allow-holes`).

### Running Verification Tests

```bash
contracts exec matrix --repo seastar --json
contracts exec matrix --repo rust-driver --json
cargo test --manifest-path rust/Cargo.toml --locked -p contracts-exec
```
