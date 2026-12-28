# Incremental Verification, Affected-Contract Selection, and Evidence Reuse

This document describes the conservative affected-contract selection and
immutable checked-evidence reuse mechanism (`cpp_contracts.incremental`, #49).

## Versioned Proof Input Key (`pik:v1:<sha256>`)

Every verification unit receives a versioned proof input key binding all inputs
that its theorem relies on:

- `key_version` (`1`), `proof_scope` (`full` or `source-contracts`),
  `language`, `schema_version`, and `semantics`.
- Selected profile ID and complete profile configuration (target triple,
  optimization level, overflow-checking mode, features, compiler flags).
- Target canonical ID, qualified name, parameter names/types, result type,
  extraction/closure status, and language-specific `source_receipt`.
- Per-unit `source_fingerprint`, `contract_fingerprint`, `ir_fingerprint`,
  `dependency_fingerprint`, `compiler_fingerprint`, and `frontend_fingerprint`.
- Frontend implementation identity, toolchain lock, proof-tool binary/revision
  identity, shared verifier/semantic-model identity, explicit external
  assumptions, and transitive `dependency_evidence` binding each callee's full
  `proof_input_key` (with deterministic cycle back-edge handling).

Any change to source, contract, build profile/features, semantic models,
compiler identity, checker identity, or transitive callee evidence changes the
key.

Selection computes each unit's base key with empty dependency evidence.
For a unit without dependencies, this is also its full key, so selection
computes it once per profile per run. Callers still bind evidence for each
dependency, using the ancestor's base key for cycle back-edges.

## Conservative Affected-Contract Selection

`select_affected_contracts` compares the current extracted bundle against the
previous `index.json` snapshot:

1. **Global invalidation (broaden to full profile)**: triggered whenever no
   valid previous index exists (missing, corrupt, wrong schema/kind, or
   symlinked), or when shared semantics, compiler identity, toolchain, proof
   tools, verifier identity, or profile configuration/features change, or when
   the dependency graph is incomplete (e.g., unresolved call or incomplete
   extraction).
2. **Directly changed units**: units newly added or whose own source, contract,
   IR, assumptions, or base key changed.
3. **Transitive affected callers**: computed across the union of the previous
   and current reverse call graphs so added or removed edges never miss an
   affected caller. Transitive callers also receive updated `proof_input_key`s
   through their `dependency_evidence`, preventing stale cache hits.
4. **Modular summary reuse gate**: by default (`allow_modular_summary_reuse=False`),
   every affected caller is conservatively reproved across a callee body
   change. Narrower reuse is permitted ONLY when an explicit
   `checked_call_composition=True` theorem receipt attests that the caller
   depends solely on the callee's checked summary, the callee's contract and
   assumptions are unchanged, and the callee's new proof has outcome `proved`.

## Immutable Checked-Evidence Store

Evidence is stored outside ordinary build artifact directories (separate from
Cargo `target/`, C++ `build/`, and run output directories):

- Layout: `<evidence-store>/v1/<proof_input_key_hex>.json`.
- Writes are atomic (`tempfile` + `fsync` + `os.replace`) and happen ONLY after
  final input freshness re-extraction and tool/verifier identity re-checks pass.
- Scope separation is fail-closed:
  - `proof_scope="full"` stores and reuses ONLY passing outcomes (`proved` or
    `conditional`) with both checked `source_contract` and checked
    `ir_to_rattle_mir` receipts.
  - `proof_scope="source-contracts"` stores ONLY checked `source_contract`
    receipts with `outcome="unproved"`, can NEVER satisfy a `full` lookup, and
    never produces a `proved` report verdict.
- Every record is sealed with `record_sha256` and bound to `proof_input_key`,
  `theorem_digest`, and `proof_scope`.
- On lookup, missing, symlinked (entry, version directory, or root), corrupt,
  tampered, stale, wrong-scope, wrong-theorem, or non-passing entries fail
  closed as a cache miss and cannot produce a successful verdict.

## CLI Usage (C++ and Rust)

Both `verify` (C++ scalar path) and `verify-rust` (Rust path, also exposed via
`cargo contracts verify`) accept:

- `--evidence-store <DIR>`: immutable checked-evidence directory separate from
  `--output-directory` and build `--target-dir`.
- `--previous-index <RUN_DIR/index.json>`: previous run's `index.json` for
  conservative affected-contract selection (requires `--evidence-store`).
- `--max-workers <1..16>`: bounded concurrent prover jobs (default `2`).

Incremental runs retain `shared-input.json`, `index.json`, and
`verification.json` in the run directory; `python3 -m cpp_contracts.cli report --run <DIR>`
summarizes cache hits, misses, stored records, worker count, and wall-time
metrics without promoting historical records to fresh proofs.

### Rust example

```bash
# Cold run
python3 -m cpp_contracts.cli verify-rust \
  --manifest-path Cargo.toml --package downstream_rust_example --profile dev \
  --toolchain-lock environment/toolchain.lock.json \
  --rattle-root /opt/rattle/rattle --antt /usr/local/bin/antt \
  --antt-core /usr/local/bin/antt-core --bazel /usr/local/bin/bazel \
  --evidence-store /var/cache/cpp-contracts-evidence --max-workers 2 \
  --output-directory build/contracts-run-1

# Incremental follow-up after an edit
python3 -m cpp_contracts.cli verify-rust \
  --manifest-path Cargo.toml --package downstream_rust_example --profile dev \
  --toolchain-lock environment/toolchain.lock.json \
  --rattle-root /opt/rattle/rattle --antt /usr/local/bin/antt \
  --antt-core /usr/local/bin/antt-core --bazel /usr/local/bin/bazel \
  --evidence-store /var/cache/cpp-contracts-evidence \
  --previous-index build/contracts-run-1/index.json --max-workers 2 \
  --output-directory build/contracts-run-2
```

### C++ example

```bash
python3 -m cpp_contracts.cli verify \
  --source-root . --compilation-database build/compile_commands.json \
  --profiles environment/profiles.json --toolchain-lock environment/toolchain.lock.json \
  --profile c++23-dev --include-prefix src \
  --rattle-root /opt/rattle/rattle --antt /usr/local/bin/antt \
  --antt-core /usr/local/bin/antt-core --bazel /usr/local/bin/bazel \
  --evidence-store /var/cache/cpp-contracts-evidence \
  --previous-index build/contracts-run-1/index.json --max-workers 2 \
  --output-directory build/contracts-run-2
```

## Bounded Concurrency, Metrics, and Measured Fixture Comparison

`verify_incremental` bounds concurrent prover jobs via `max_workers` (`1..16`)
and records `selection_coverage`, per-profile selection details, cache
hits/misses/stored counts and miss reasons, `extraction_wall_seconds`,
`proof_wall_seconds`, `total_wall_seconds`, and `peak_rss_kib` in `report.json`
under `incremental`.

### Measured Comparison on `examples/downstream-rust`

Measured inside the pinned toolchain container (`antt` + `antt-core --kernel both`,
`proof_scope="source-contracts"`, Rust `nightly-2026-08-20` extractor with warm
Cargo dependency cache on `examples/downstream-rust`, which contains `min_u32`,
`wrap_add_u32`, and `checked_inc_u32`):

| Scenario | Workers | Units | Selected | Cache Hits | Reproved (Misses) | Extraction (s) | Proof (s) | Total (s) | Peak RSS (KiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Cold full run (3 fns) | 1 | 3 | 3 | 0 | 3 | 0.1263 | 1.1390 | 4.0149 | 440,392 |
| Cold full run (3 fns) | 2 | 3 | 3 | 0 | 3 | 0.1314 | 0.7620 | 3.4403 | 440,392 |
| Small edit (`checked_inc_u32` only, incremental) | 2 | 3 | 1 | 2 | 1 | 0.1483 | 0.4299 | 3.1682 | 440,392 |
| Add 2nd module (`src/extra.rs::wrap_sub_u32`, incremental) | 2 | 4 | 1 | 3 | 1 | 0.1380 | 0.4301 | 3.1028 | 440,392 |
| Fresh full run (4 fns, no cache) | 2 | 4 | 4 | 0 | 4 | 0.1317 | 0.8127 | 3.4708 | 440,392 |

Key observations:

- **Proof work reduction**: editing `checked_inc_u32` reuses `min_u32` and
  `wrap_add_u32` (`2/3` proofs avoided, **-43.6%** proof wall time vs. 2-worker
  cold run and **-62.3%** vs. 1-worker cold run). Adding a new module
  (`src/extra.rs`) reuses all 3 unchanged functions (`3/4` proofs avoided,
  **-47.1%** proof wall time vs. fresh 4-function full run).
- **Bounded concurrency**: increasing `max_workers` from `1` to `2` reduced
  cold 3-function proof wall time from `1.1390s` to `0.7620s` (**-33.1%**) while
  keeping memory bounded (`peak_rss_kib = 440,392 KiB`, cumulative across the
  Python verifier, `rustc_driver` extraction, and AnTT child processes).
- **Freshness overhead vs. full MIR scale**: `total_wall_seconds` includes the
  mandatory before/after freshness re-extraction and proof-tool identity checks
  (~2.5s fixed cost). In `proof_scope="full"` where each Rattle/Bazel MIR build
  dominates per-function proof latency, avoiding 67%–75% of proof invocations
  yields proportionally larger end-to-end savings while keeping selection and
  evidence identical to a fresh run.

## Checking cold and warm evidence

Use [workspace replay](rust-replay.md) for grouped Rust exit laws and
conditional nested progress. For the incremental CLI, compare
`replay-bundle.json` against a run with no prior index and a fresh evidence
store. Pass the fresh extraction separately to check source correspondence.

```sh
python3 -m cpp_contracts replay --bundle build/warm \
    --compare-bundle build/cold --fresh-input build/cold/shared-input.json \
    --evidence-store build/evidence
```

An equivalent comparison may still report incomplete verification. For
example, `--source-components` checks the contract using both kernels and
leaves the executable unproved. A checked contract with this grade skips
counterexample search. If a changed header violates the contract, replay
checks that the recorded input matches the counterexample verdict and that
both elaboration and kernel log digests are present. The source-freshness
shard runs `tests.test_cpp_replay` against a real header, including a cache
hit, a single-header mutation, a clean refutation at the same input and
rejection of substituted witness data.

### Standalone header measurement

For [issue #186](https://github.com/dkropachev/cpp-contracts/issues/186),
a disposable checkout of the [Seastar networking source](https://github.com/dkropachev/seastar/tree/79babcfa4d9c171f5633d8f4959318d1f4e6d94a)
provided `include/seastar/net/byteorder.hh`. The probe included only that
header. Its compilation database used `clang++ -std=c++23 -Iinclude -c
build/probe.cc -o build/probe.o`. Select the header with `--include-prefix`,
use `--parse-excluded-translation-units` for the build-directory probe and
pass each of the six profiles in `environment/profiles.json` via `--profile`.
Generate fresh standalone bindings for this scope. Select the two existing
unsigned-byte `hton` and `ntoh` identity laws, leaving the other 29 rows
pending in this test selection. Run `verify --source-components` with one
worker in the pinned image, a single CPU and the evidence store. Use the
preceding index for the warm and edited runs.

| Run | Wall seconds | Python peak KiB | Largest child KiB |
| --- | ---: | ---: | ---: |
| Cold | 42.36 | 181,208 | 160,180 |
| Warm after touching the header | 45.24 | 184,976 | 163,152 |
| Edited header | 43.24 | 184,016 | 161,240 |
| Edited header, independent build without a prior index | 56.06 | 186,876 | 163,764 |

The edit changed the unsigned-byte `ntoh` body from `{ return x; }` to
`{return (x);}` and refreshed the matching bindings. Across the six
standalone profiles both kernels checked 12 source components on each run.
Incomplete dependency graphs forced all 12 checks even on a warm run.
All 186 profile-target rows agreed for each matching pair. Comparing
pre-edit and post-edit source failed. The other header operations,
whole-library configurations, progress and executable correspondence
remain unproved. Wall time includes extraction, checks and reporting.
Linux peak RSS values refer to the process and its largest child separately.
