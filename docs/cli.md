# Native Rust `contracts`, `cargo-contracts`, and `xtask` CLI Reference

All contract inventory, sidecar authoring, boundary auditing, dual-kernel AnTT verification, mutation testing, incremental replay, complete-coverage gating, M2 executable assurance, and CI/toolchain automation run natively in Rust via three binaries:

- **`contracts`** (`rust/crates/contracts-cli`) — primary unified CLI for C++ and Rust repositories.
- **`cargo contracts`** (`rust/cargo-contracts`) — native Cargo subcommand forwarding identically to `contracts-cli` (strips Cargo's injected `contracts` token).
- **`xtask`** (`rust/xtask`) — native CI orchestration, Linux proof-resource preflight, accepted-toolchain verification/publication, and downstream CI telemetry.

---

## Non-Negotiable Verification Integrity Invariants

1. **Annotation readiness is strictly separate from proof outcomes.**
   - Annotation readiness uses only `ready` and `pending`.
   - Proof outcomes use only `proved`, `conditional`, `violated`, `unproved`, `unsupported`, `tool-error` (and `unexamined` for unselected profiles/dimensions).
   - No command ever promotes `ready` annotations, inventory extraction, or passing unit tests into `proved`.
2. **Safety proofs NEVER discharge progress.**
   - Every report and boundary policy enforces `progress.discharged_by_safety = false`; liveness/progress requires explicit fairness, scheduler, wakeup, timer, memory, and I/O premises.
3. **Dual-kernel, axiom-free checking.**
   - `[toolchain].antt_kernel` must strictly be `"both"` (`antt` + `antt-core`).
   - `[toolchain].allow_axioms = false` and `[toolchain].allow_holes = false` are mandatory; `--allow-axioms` and `--allow-holes` are rejected fail-closed everywhere.
4. **Fail-closed filesystem safety.**
   - All reads, writes, config discovery, and container bind-mounts reject symlinks, `..` path traversal, NUL bytes, and non-regular files. JSON/TOML/SARIF outputs are written atomically via synced sibling temp files.

---

The coverage gate reads profiles from the project configuration. A missing
profile list is an error for every project.

## Protocol checks

Run `contracts protocol examples/protocol/request.json` to check a finite model
on the host. The [protocol guide](verification/protocol.md) explains progress,
resource draining, fault coverage, deadlines and observation checks. This
command emits a JSON model report on stdout. To run models alongside normal
checks, use `contracts check --protocol <path>` once per model in the same
invocation. To compare compiled C++ or Rust transitions with a model, use
`contracts protocol examples/protocol/drain-build.json --build` or
`contracts check --protocol-build examples/protocol/drain-build.json`.
These options invoke local compilers on the manifest's source files.

## Exit Codes

Every `contracts`, `cargo contracts`, and `xtask` command adheres strictly to these exit codes:

| Exit Code | Enum Variant | Meaning |
| --- | --- | --- |
| `0` | `Pass` | Requested check, validation, proof suite, or gate passed cleanly. |
| `1` | `GateFailed` | Completed check did not meet its gate: policy/hygiene violation, pending targets (with `--fail-on-pending`), boundary regression, budget breach, resource threshold unmet, or non-proved/violated proof verdict. |
| `2` | `ToolOrIntegrityError` | Invalid arguments or `contracts.toml`, symlink/path-traversal rejection, forbidden flag (`--allow-axioms` / `--allow-holes`), missing/tampered `terminal_seal`, missing/mismatched toolchain binary, or I/O error. |
| `130` | `Interrupted` | Process interrupted (`SIGINT`). |

---

## Global Flags (`contracts` / `cargo contracts`)

| Flag | Default | Description |
| --- | --- | --- |
| `--config <PATH>` | upward discovery | Explicit path to `contracts.toml` (otherwise discovered upward from `--root`/CWD, rejecting symlinks). |
| `--root <DIR>` | current directory | Repository root directory. |
| `--contracts-dir <DIR>` | none | External contract overlay directory (`contracts.toml`, `cpp-project.toml`, `boundaries.toml`, and `*.contracts.hpp` sidecars) for verifying an unmodified, read-only upstream repository at `--root`. |
| `--output <DIR>` | command-specific | Output directory for run artifacts or generated files. |
| `--format <FMT>` | `human` | Output format: `human`, `table`, `json`, `markdown`, or `sarif`. |
| `--container <MODE>` | `auto` | Toolchain container delegation policy: `auto`, `always`, or `never`. |
| `-v`, `--verbose` | `0` | Increase diagnostic verbosity (repeatable: `-v`, `-vv`). |
| `-q`, `--quiet` | `false` | Suppress non-essential output. |

### Container Delegation (`--container auto|always|never`)

- **`auto` (default)**: Pure-Rust host commands (`init`, `boundaries`, `report`, `doctor`, `backlog`, `lint`, `scaffold`, `bundle`, `replay`, `ci`, `gate`) run natively on the host without containers. Toolchain-dependent commands run natively when already inside a container (`CPP_CONTRACTS_IN_CONTAINER=1`, `/.dockerenv`, or `/run/.containerenv`) or when matching host `clang++`/`antt`/`antt-core` binaries are present; otherwise they delegate safely via `podman` or `docker` using `--rm --network none` (`--userns=keep-id` on Podman, never mounting `/`, passing `--container never` inside the container).
- **`always`**: Delegates execution to `[toolchain].image` (unless already inside a container); fails closed (`exit 2`) if no runtime or valid immutable image is available.
- **`never`**: Always runs natively on the host without invoking `podman` or `docker`.

### Output Formats (`--format`)

| Format | Description |
| --- | --- |
| `human` | Compiler-style human-readable diagnostics and concise summaries. |
| `table` | Aligned ASCII/Markdown summary tables suitable for terminal inspection. |
| `json` | Canonical pretty-printed JSON with deterministic sorted keys (`contracts_schema::to_pretty_canonical_json_string`). |
| `markdown` | GitHub-flavored Markdown reports suitable for PR comments and job summaries. |
| `sarif` | SARIF v2.1.0 JSON for GitHub Code Scanning and IDE annotation ingestion. |

---

## `contracts` / `cargo contracts` Subcommands

### `init` — Bootstrap Repository Manifest & Workflows

```bash
contracts init --lang <cpp|rust> [--build <cmake|cargo>] [--name <NAME>] [--force]
```

Generates `contracts.toml`, `contracts/boundaries.toml`, and a starter `.github/workflows/contracts.yml`. Refuses to overwrite existing files unless `--force` is passed, and always refuses symlinks.

| Flag | Description |
| --- | --- |
| `--lang <cpp\|rust>` | Required project language. |
| `--build <cmake\|cargo>` | Build system (defaults to `cmake` for `cpp`, `cargo` for `rust`). |
| `--name <NAME>` | Project name (defaults to repository directory basename). |
| `--force` | Overwrite existing generated regular files (still rejects symlinks). |

---

### `doctor` — Environment & Container Plan Diagnostics

```bash
contracts doctor [--check-container]
```

Validates `contracts.toml`, probes host binaries (`clang++`, `clang-query`, `rustc`, `cargo`, `antt`, `antt-core`, `podman`, `docker`), and with `--check-container` previews the exact hardened container argv plan.

---

### `boundaries` — Trust & Impossibility Boundary Registry & Runtime TCB Audit (`#211`–`#219`, `#600`)

```bash
contracts boundaries validate  [--registry <PATH>] [--no-path-check]
contracts boundaries audit     [--registry <PATH>] --report <PATH> [--no-path-check]
contracts boundaries diff      --base <PATH> --head <PATH> [--no-path-check]
contracts boundaries audit-tcb --manifest <PATH> [--attestation <PATH>]... [--dependency-receipt <PATH>]... \
                               [--verify-live-files] [--output <PATH>] [--json]
```

| Subcommand | Purpose & Fail-Closed Guarantees |
| --- | --- |
| `validate` | Strictly parses canonical `boundaries.toml` with `deny_unknown_fields`, checks category/assumption/verdict/`boundary_class` (`unverified-tcb` vs `specification-premise`) vocabularies and inline `[[external_attestations]]`, rejects `proved` on cataloged boundaries, requires `progress_policy.discharged_by_safety == false`, and verifies every source path exists as a regular non-symlink file (unless `--no-path-check`). |
| `audit` | Audits a verification report JSON against `boundaries.toml`; fails closed (`exit 1`) if any boundary entry claims `proved`, lacks required explicit assumptions, or violates `progress_policy`. Supports `human`, `json`, `markdown`, and `sarif`. |
| `diff` | Compares base and head `boundaries.toml` registries; fails closed (`exit 1`) on any dropped entry, downgraded `boundary_class` (`unverified-tcb` -> `specification-premise`), hollowed source/pattern/assumption, loosened allowed/forbidden verdict, or weakened `progress_policy`. |
| `audit-tcb` | Generates and seals an `AuditedTcbManifest` JSON from `deployment-manifest.toml`, partitioning every linked `.so` and `.a` into `composed-verified`, `external-attested`, or `pinned-tcb`, optionally verifying live on-disk ELF/archive SHA-256 digests (`--verify-live-files`). |

---

### `features` — Feature Interference Matrix, Build Planning & User Shrinking (`#185`, `#339`)

```bash
contracts features analyze [--profile <dev|release>] [--package <PKG>]... [--exclude <FEAT>]... [--no-cargo-probe]
contracts features certify --profile <NAME> [--max-requests <N>] [--expected <FILE>]
contracts features reconcile --profile <NAME> --report <SHARD>... --replay \
  [--target-dir <DIR>] [--rust-limits <PATH>] [--require-complete]
contracts features plan    [--profile <dev|release>] [--strategy <STRATEGY>] [--package <PKG>]... [--exclude <FEAT>]...
contracts features shrink  --coverage <PATH> [--profile <dev|release>] [--consumer-manifest <CARGO_TOML>] \
                           [--feature <FEAT>]... [--no-default-features] [--unpinned] \
                           [--entrypoint <SYM>]... [--crate <CRATE>]...
```

| Subcommand | Purpose & Fail-Closed Guarantees |
| --- | --- |
| `analyze` | Builds the 5-edge Feature Interference Matrix (pre-expansion AST `cfg`-support, out-of-line `#[cfg(test)] mod` resolution, item-scope & trait-coherence edges, live Cargo `--unit-graph` transitive unification & baseline-dep mutations, and conservative `build.rs`/env checks). Eliminates provably dead/forwarding axes and decomposes active axes into connected components (`proof_status = "unproved"`). |
| `certify` | [Compile a feature partition](rust-features.md#certify-a-compiled-partition) and replay the source obligations of every examined request. Compare each witness with `--expected`. Unexamined and conditional requests block completeness. |
| `reconcile` | Recompute one declared profile’s live plan and recheck its complete set of Cargo shards. Supply `--report` once per shard in increasing order and use the original Cargo target directory. |
| `plan` | Derives the representative build plan and component-state coverage accounting from `contracts.toml` `[features]` (and `[usage]` when pinned). Enforces `max_component_size` and `max_builds_per_profile` fail-closed. |
| `shrink` | Intersects a consumer's pinned feature set (or consumer `Cargo.toml`) and API entrypoints against the live coverage `DependencyGraph` and FIM, shrinking feature configs, reachable definitions, monomorphized instances, and boundary edges to the user's exact slice. Fails closed if any entrypoint matches zero definitions. |

---

### `inventory` — Multi-Profile C++ / Rust Function Inventory

```bash
contracts inventory [--all-profiles | --profile <ID>] \
  [--compilation-database <PATH>] [--durable] [--jobs <N>] \
  [--libclang <PATH>] [--driver <PATH>] [--driver-sha256 <HEX>] \
  [--workspace-coverage <PATH> [--rust-identities]] [--format <human|json>]
```

Extracts durable, cryptographically sealed inventories using parallel `libclang.so` parsing (C++) or pinned `cpp-contracts-rustc-driver` + Cargo feature partitioning (Rust).

| Flag | Description |
| --- | --- |
| `--all-profiles` | Inventory every profile declared in `contracts.toml` (conflicts with `--profile`). |
| `--profile <ID>` | Inventory one named profile; unselected profiles remain explicitly `unexamined`. |
| `--compilation-database <PATH>` | Explicit `compile_commands.json` path (alias: `--compile-commands`). |
| `--durable` | Write gzip-compressed per-TU chunk store with `manifest.json` and SHA-256 verification. |
| `--jobs <N>` | Parallel worker threads (`0` = auto). |
| `--libclang <PATH>` | Explicit pinned `libclang.so` path (overrides `LIBCLANG_LIBRARY`). |
| `--driver <PATH>` | Explicit pinned `cpp-contracts-rustc-driver` binary (Rust projects). |
| `--driver-sha256 <HEX>` | Expected 64-hex SHA-256 digest of the pinned rustc driver binary. |
| `--workspace-coverage <PATH>` | Emit a sealed 2-profile Rust `WorkspaceCoverageReport` JSON consumable by `contracts gate --rust-coverage` and `contracts features shrink --coverage`. |
| `--rust-identities` | Write the workspace coverage file and print the compiler IDs from that extraction to stdout as JSON. Each Cargo profile maps IDs to source files, compiler units, qualified names and definition kinds. The inventory fingerprint binds the listing to the build. Inventory alone leaves proof status unproved. |

---

### `scaffold` — Non-Destructive Sidecar Stub Generation

```bash
contracts scaffold --from-inventory <PATH> [--check] [--format <human|table|json|markdown>]
```

Creates missing `*.contracts.hpp` sidecars and appends new `//@ status pending` target stubs while preserving existing `//@ status ready` blocks byte-exact and never modifying upstream C++ source/header files. With `--check`, performs a dry run and exits `1` if scaffolding is out of date.

---

### `infer-specs` — Source-Linked Functional Spec Synthesis (`#540`)

```bash
contracts infer-specs [--write] [--exclude <PATH>]... [PATHS...] [--format <human|table|json>]
```

Synthesizes source-linked concrete functional clauses for opaque sidecar blocks and tags every synthesized block with `//@ provenance inferred` so mechanically inferred specs never masquerade as independent specifications (`independent`, `rfc`, `bug-regression`). Runs as a dry-run preview by default; pass `--write` to persist upgraded sidecars atomically to disk.

---

### `backlog` — Annotation Readiness Reporting

```bash
contracts backlog [PATHS...] [--pending] [--by-subsystem] [--fail-on-pending] [--format <human|table|json|markdown>]
```

Reports `ready` vs `pending` annotation readiness counts (always reporting `proved = 0` and `proof_status = "unproved"` so readiness is never conflated with proof status).

---

### `lint` — Sidecar Parser, Soundness & Hygiene Linter

```bash
contracts lint [PATHS...] [--strict-hygiene] [--fail-on-pending] [--boundaries <PATH>] [--format <human|table|json|markdown|sarif>]
```

Validates sidecar syntax, `//@ status` allowlist (`ready`/`pending` only; `//@ status proved` fails closed), `//@ provenance` allowlist (`inferred`, `independent`, `rfc`, `bug-regression`), `//@ ensures_on_throw` hygiene (forbidding `result`), `//@ bind` JSON integrity, `owner.file` / `owner.line` normalization, cross-file `#229` profile disjointness, anti-boilerplate rules, and boundary marker hygiene.

When you select files, `lint`, `check` and `ci` also read type predicates
from sidecars under the configured source roots. A method defined in an
implementation file can use its owner's declarations from a header.
Only the selected files contribute diagnostics and readiness counts.
A malformed file outside the selection supplies no declarations. Missing
predicates and incorrect argument counts still fail at the call site.
Filesystem integrity errors still stop the scan.

---

### `check` — Fast Developer Frontend Check

```bash
contracts check [PATHS...] [--changed-since <GIT_REF>] [--profile <ID>] \
  [--strict-hygiene] [--fail-on-pending] \
  [--compilation-database <PATH>] [--libclang <PATH>] \
  [--trusted-baseline <GIT_SHA:PATH>] [--session-dir <DIR>] \
  [--format <human|json|markdown|sarif>]
```

Combines `contracts-sidecar` linting, transitive `#include` closure resolution, `contracts-boundaries` validation, optional `--trusted-baseline` zero-regression coverage verification, optional sealed `--session-dir` verification, and optional live `libclang` parse verification without full proof dispatch.

---

### `verify` — Dual-Kernel Source-Linked Verification

```bash
contracts verify [--suite <NAME>] [--spec <PATH>] [--boundaries <PATH>] \
  [--profile <ID>] [--target <FILTER>] [--require-closed-calls] [--require-specializations] [--require-memory] [--require-progress] \
  [--manifest-path <PATH>] [--cargo-check] [--package <NAME>] [--driver-bin <PATH>] \
  [--include-proc-macros] [--bins] [--examples] [--benches] [--all-targets] \
  [--cfg <LIST>] [--features <LIST>] [--no-default-features] \
  [--feature-plan] [--shard <K/N>] [--verify-dep <LIST>] \
  [--target-dir <DIR>] [--cache-dir <DIR>] [--cache-trace <PATH>] [--no-cache] \
  [--budget-report <PATH>] [--enforce-budget] \
  [--json] [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>]
```

Runs source-linked verification through BOTH `antt` and `antt-core` (dual-kernel agreement required, zero axioms, zero holes), enforces `#219` boundary non-promotion, and seals receipts with `progress.discharged_by_safety = false`.

When `--manifest-path <Cargo.toml>` is supplied, `contracts verify` invokes the pinned `cpp-contracts-rustc-driver` (`nightly-2026-08-20`) with a fresh extraction nonce on the selected Cargo package(s), lowers every inline `#[contract(...)]` scalar function to `SharedVerificationUnit` + `Scalar.antt` + Rattle `.rt`, refutes broken contracts with concrete counterexamples (`violated`), discharges supported functions through dual-kernel AnTT, and honestly leaves unannotated definitions `pending`/`unproved` and unsupported MIR bodies `unsupported`.

For source verification alone, add `--cargo-check` to use `cargo check --locked`
with the selected Cargo profile. The wrapper still extracts fresh typed MIR for
each selected target. This skips final code generation and linking for ordinary
targets, so it can miss errors that only appear during monomorphization or linking.
Build scripts and required proc macros still compile. The sealed suite name ends
in `:cargo-check`. Compiler-derived target IDs can change between modes.
Leave the flag off when build success is part of the check. Inventory, workspace
coverage and executable verification continue to use full builds.

To check call and destruction obligations across workspace crates, run a
full build without a target filter.

```sh
contracts verify --manifest-path Cargo.toml --all-targets --require-closed-calls \
  --output build/calls.json --json
```

This gate fails if any selected body still delegates a call, closure or drop
to an unresolved dependency. Inspect `rust_builds[].delegations[].sites`
for each compiler edge and `verdicts[].active_boundaries` for outstanding
obligations. Explicit external boundaries remain conditional. Use
`--require-progress` as well to check the separate progress obligations.
See [Rust call and drop proofs](verification-metrics.md#rust-call-and-drop-proofs).

Rust MIR verification caches only annotated definitions. It derives each unannotated
verdict directly from the fresh extraction and counts it as a cache miss in
`--budget-report`, including on warm runs.

Every run extracts the selected targets again. Cargo checks compatible
examples or benchmarks in one invocation and the verifier requires a separate
fresh compiler receipt for each one. It can check proofs from one extraction
while Cargo produces the next. The final receipt follows the original plan order.

Each scalar unit must match the new extraction before lookup. The key omits
the per-run receipt digest and binds the exact compiler definition, source,
contract, lowered body, MIR, features, cfgs and profile. An unrelated edit can
change rustc's crate-wide provider hash. For resolved local edges, the key
uses the complete transitive set of compiler definitions and their contents.
It keeps external provider hashes and every provider identity used by a ranked
termination proof. It also binds the verifier and driver,
compiler version, AnTT binaries and libraries, lint settings and boundary registry.

Before accepting a cache hit, the verifier lowers the current target again,
matches every regenerated proof project to its dual-kernel receipt and checks
the complete verdict, including boundaries, diagnostics and progress. It
recomputes failed classifications and validates the current call and drop
edges before workspace closure. Cached proofs cannot approve a requirement.
The expectations gate checks
the trusted integration baseline and independent review separately on each run.
Changes to reviewed inputs or a dismissed review invalidate acceptance.

To compare runs, use a new cache directory and the same Cargo target directory,
toolchain, lockfile, profile and machine for every pass. Run once with
`--no-cache`, then with the empty cache, then with the populated cache.
Keep each JSON receipt and compare it with the independent clean result for
the same source. After editing a function or a transitive callee, repeat the
comparison against a clean extraction of the edited revision. Compare
`--cache-trace` rows by target ID to see which keys changed. Each trace carries
the verification receipt digest, a hit flag and a key for each lookup.
A null key means verification bypassed the cache and counted a miss.

`--budget-report` measures the incremental pass from manifest verification
through receipt sealing. It includes extraction, proof checks and closure.
`--enforce-budget` exits with status 1 on a budget breach and retains the
verification receipt and budget report. Use the scorecard's `--rust-cache-report`
to evaluate the cold and warm thresholds from independent live replays.
A budget pass grants no additional proof or coverage credit.

With `--feature-plan`, verification plans feature requests separately for each Cargo profile.
It projects features onto each Cargo target
and compares builds by target, package features, Cargo profile, default feature
mode, cfgs and Rust flags.

Use `--feature-plan --shard K/N` with the same inputs on all N workers, numbered
from 1. The planner starts with N round-robin partitions. It deduplicates
binaries, examples and benchmarks across partitions. It deduplicates libraries
within each partition so a caller and its library callees still have fresh MIR
in the same cell for call graph analysis. It schedules whole cells on workers,
assigning the largest groups first, balancing variants of each target
and then total builds. Use at most as many workers as there are nonempty groups.
Each planned request includes the declared profile features. For targets with
Cargo `required-features`, the verifier resolves defaults and forwarded features
through Cargo’s unit graph. The final N requests of each profile also enable
any missing required features. Changing N can therefore
change the extra variants checked for these targets.

For each declared profile, first generate all shards, including `--shard 1/1`
for a single worker. For example, with two workers, use the following commands.

```sh
for k in 1 2; do
  contracts verify --manifest-path Cargo.toml --profile rust-dev --feature-plan \
    --cargo-check --check-error-sources --shard "$k/2" --target-dir "$PWD/build/cargo" \
    --json --output "build/shard-$k.json"
done
contracts features reconcile --profile rust-dev --replay \
  --report build/shard-1.json --report build/shard-2.json \
  --target-dir "$PWD/build/cargo" --format json
```

Reconciliation checks the live request indices, profile, Cargo targets, required
features, plan fingerprint and shard membership. It re-extracts the selected
builds and replays their proofs before reporting per-request coverage.
Each enabled projection identifies the original shard, physical build,
request, compiler digest and definition-set digest. A null projection
identifies a disabled target. `supplemented` identifies an extra build
with missing required features enabled. `unplanned_raw_requests` counts
raw requests that the plan left out. Equivalence remains unproved.

A changed target counts as a miss even when its fresh lowering emits a
previously checked AnTT project. For such projects, the verifier can reuse a
successful dual-kernel check across runs. It compares every generated file,
the project manifest and mount paths, packaged and installed libraries,
requested theorems, native extensions, project name and tool identities.
It checks the receipt seal and both kernels' results before reuse. The
`project_hits` count in `--cache-trace` records project lookups served from
disk separately from target decisions. Projects with additional mounts
run independently. Keep the toolchain and standard libraries fixed throughout
the run. Use `--no-cache` to bypass both disk caches and in-run deduplication.

| Flag | Default | Description |
| --- | --- | --- |
| `--suite <NAME>` | `all` | Verification suite (`all`, `verification`, `lifetime`, `async`, `preservation`, or domain name). |
| `--spec <PATH>` | none | Custom JSON verification target specification. |
| `--boundaries <PATH>` | config | `#219` `boundaries.toml` registry to enforce. |
| `--profile <ID>` | `default` | Profile label recorded in sealed receipts (`rust-dev`/`dev` -> Cargo `dev`, `rust-release`/`release` -> Cargo `release`). |
| `--target <FILTER>` | none | Filter targets by ID or substring. |
| `--manifest-path <PATH>` | none | Cargo manifest path for real source-linked Rust MIR extraction and verification. |
| `--package <NAME>` | all lib pkgs | Cargo package selector when `--manifest-path` is given. |
| `--require-specializations` | `false` | Verify [compiled instances and dispatch](rust-dispatch.md) with inline contracts. Requires a Cargo manifest and excludes `--cargo-check`, `--spec`, `--target`, `--library-inventory`, `--verify-dep` and `--dependency-group`. |
| `--require-memory` | `false` | Require [Rust memory proofs](rust-memory.md) on compiled Cargo builds. Excludes `--cargo-check`, `--spec`, `--target`, `--library-inventory`, `--verify-dep` and `--dependency-group`. |
| `--require-closed-calls` | `false` | Fail on open call or destruction obligations. Requires a Cargo manifest and excludes `--target`, `--spec` and `--cargo-check`. |
| `--cargo-check` | `false` | Use Cargo check for source MIR extraction. Requires `--manifest-path` and conflicts with `--spec`. |
| `--driver-bin <PATH>` | env/PATH | Explicit path to pinned `cpp-contracts-rustc-driver` binary (overrides `CPP_CONTRACTS_DRIVER_BIN` / `PATH`). |
| `--include-proc-macros` | `false` | Include `proc-macro` crates when verifying all library packages in a Cargo workspace. |
| `--bins`, `--examples`, `--benches`, `--all-targets` | `false` | Include `[[bin]]`, `[[example]]`, `[[bench]]`, or all Cargo target kinds during Rust verification. |
| `--cfg <LIST>` | none | Comma-separated custom `--cfg` flags forwarded to `rustc` during extraction. |
| `--features <LIST>` / `--no-default-features` | none / `false` | Comma-separated Cargo features to enable / disable default Cargo features during Rust verification. |
| `--feature-plan` / `--shard <K/N>` | `false` / none | Execute across the selected FIM feature plan from `contracts.toml`, optionally sharded deterministically as 1-indexed `K/N`. |
| `--verify-dep <LIST>` | none | Comma-separated pure-Rust dependency crates to extract & verify from the offline Cargo graph. |
| `--target-dir <DIR>` / `--cache-dir <DIR>` / `--no-cache` | none / `false` | Shared Cargo target directory, content-addressed Rust MIR proof cache, or disable verdict and project caches and in-run AnTT deduplication. |
| `--dependency-group <NAME>` | none | Use the parent, profile, features and dependency set from `[rust_dependencies.<NAME>]`. |
| `--cache-trace <PATH>` | none | Write per-target cache keys and decisions to JSON. Requires a cached Rust manifest verification. |
| `--budget-report <PATH>` | none | Write incremental telemetry and checks against `contracts.toml` to JSON. |
| `--enforce-budget` | `false` | Fail the command if any incremental check fails. Requires `--budget-report` and a cached Rust manifest verification. |
| `--json` | `false` | Shorthand for `--format json`. |
| `--antt-bin`, `--antt-core-bin`, `--antt-root` | env/PATH | Explicit binary/stdlib overrides (`ANTT_BIN`, `ANTT_CORE_BIN`, `ANTT_ROOT`). |

---

### `mutate` — Adversarial Contract Mutation Testing

```bash
contracts mutate [--suite <NAME>] [--target <FILTER>] [--seed <U64>] [--json] \
  [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>]
```

Injects adversarial contract/specification mutants and requires checked counterexamples/refusals from both AnTT kernels (negative control proving the verifier fails closed on broken contracts).

---

### `bundle` & `replay` — Two-Phase Replay & Compositional FFI Proof Bundles

```bash
contracts bundle export  --run <RUN_DIR> --out <OUT_DIR> [--abi-exports] [--library <PATH>]... [--abi-spec <PATH>] [--format <human|json>]
contracts bundle import  --bundle <BUNDLE_PATH> [--verify-library <PATH>]... [--expected-symbol <SYM:SIG>]... [--expected-bundle-sha256 <SHA>] [--out <RECEIPT_JSON>] [--format <human|json>]
contracts bundle inspect <BUNDLE_PATH> [--format <human|json>]
contracts replay         <BUNDLE_PATH> [--verify-against-source <DIR>] [--strict] [--format <human|json>]
```

- **`bundle export`**: Packages a cryptographically sealed run directory (`run.json` + verified `terminal_seal`) into a self-contained two-phase replay bundle pinning every source file, sidecar, transitive `#include` header, boundary registry, and toolchain digest. With `--abi-exports` and optional `--library <PATH>` (`.a`/`.so`/`.o`), exports verified public C/C++ ABI symbols (`abi_exports`) with pre/post contracts, dual-kernel AnTT receipt digests, residual boundary IDs, and pinned ELF/archive SHA-256 digests (`library_artifacts`).
- **`bundle import`**: Validates a compositional FFI proof bundle fail-closed (`validate_compositional_bundle`), rejecting tampered bundle digests, missing/invalid AnTT receipts, unverified exported verdicts (`unproved`/`unsupported`/`violated`/`tool-error`), 1-byte ELF/archive tampering when `--verify-library` is supplied, C/C++ ABI signature drift against `--expected-symbol <SYM:SIG>`, and silent dropping of `residual_boundary_ids`. Emits a cryptographically sealed `DependencyImportReceipt` JSON (`--out`) where any residual boundary caps `unconditional_proved = false`.
- **Downstream C++ integration (`contracts/cpp-project.toml`)**: Declare verified external C/C++ dependencies under `[[verified_dependencies]]` (`name`, `bundle_path`, `bundle_sha256`, optional `library_path` + `library_elf_sha256`). Matched `extern` declarations upgrade from `assumed-boundary` to composed-verified (`proved` if zero residual boundaries and pure, `conditional` otherwise) while propagating all residual boundaries into `contracts gate` and `contracts scorecard`.
- **`bundle inspect`**: Verifies and summarizes an exported bundle directory or `bundle.json` (including ABI export and pinned library counts).
- **`replay`**: Performs Phase 1 fail-closed integrity replay (SHA-256 verification of all pinned files, stage separation, `#219` boundary non-promotion, `progress.discharged_by_safety == false`, embedded compositional metadata validation, and optional live source-tree comparison via `--verify-against-source`).

---

### `ci` — Bounded PR Incremental Verification Lane

```bash
contracts ci [--base <GIT_REF>] [--head <GIT_REF>] [--profile <ID>] \
  [--sarif <PATH>] [--budget-check] [--strict-hygiene] [--fail-on-pending] \
  [--no-path-check] [--format <human|markdown|json|sarif>]
```

Runs the bounded PR incremental verification loop: `git diff` -> conservative transitive `#include` and intra-header widening -> sidecar hygiene lint -> `#219` boundary diff -> content-addressed incremental cache & telemetry budget checks -> atomic SARIF v2.1.0 output.

---

### `gate` — Whole-Library Complete-Coverage Release Gate

```bash
contracts gate [--all-profiles] \
  [--clean-reference <BUNDLE>] [--incremental <BUNDLE>] \
  [--profile-reports <PATH>] [--rust-coverage <PATH>] \
  [--boundary-registry <PATH>] [--boundary-report <PATH>] \
  [--no-path-check] [--budget-check] \
  [--format <human|table|markdown|json|sarif>]
```

Enforces whole-library release readiness across ALL declared profiles:
- `pending == 0`, `unobserved_source_files == []`, `unexamined_profiles == []`, zero omitted live C++ sidecar targets or live Rust workspace definitions.
- For Rust repositories (without C++ sidecars), `--rust-coverage <PATH>` supplies a validated compiler-extracted `WorkspaceCoverageReport`; every in-scope Rust definition is reconciled per profile, synthetic target IDs absent from the live inventory are rejected (`unknown-target-not-in-live-inventory`), and repositories containing live `.rs` files without a coverage inventory fail closed (`missing-live-rust-inventory`).
- Distinct slot-consistent per-profile `configuration_fingerprint`s (rejects self-certification collisions with `exit 2`).
- Consistent `source_revision` across all profiles (`exit 2` on conflict).
- `#219` boundary non-promotion, anti-hollowing, and `progress.discharged_by_safety == false`.
- Positive replay-bundle outcomes across **all** repositories (C++ and Rust) require both a valid `antt_receipt_sha256` and a valid `antt_lib_sha256` (`missing-antt-proof-input` otherwise). The 22 built-in canonical `VerificationDomain` fixtures are rejected from coverage even when relabeled (`domain-fixture-as-proof`).
- Seastar additionally requires all six Linux x86-64 profiles and both a clean reference and an incremental full proof bundle. The gate checks the bundled files against the live checkout and rejects cache hits in the clean reference. Explicit profile reports must match the replayed identities, outcomes, assumptions and progress records. Running without proof inputs shows the inventory gaps and returns exit 1.

---

### `report` — Sealed Run Directory & Combined Report Renderer

```bash
contracts report [--run <RUN_DIR>] [--combine <JSON>...] \
  [--require-completed] [--require-success] \
  [--format <human|table|markdown|json|sarif>]
```

Validates `run.json`'s `terminal_seal` and every artifact's SHA-256 digest fail-closed (or combines and validates one or more schema-1 report JSON files with `--combine`, exiting `2` on unsealed, `interrupted`, `tool-error`, symlinked, or tampered runs) and renders the report in the requested format.

---

### `cpp vc-benchmark`

Run the generic C++ benchmark with Clang, AnTT and both kernels available.
The command emits a JSON report and returns success only when all original
cases have verified counterexamples and all fixes pass both kernels.

```bash
contracts --container never cpp vc-benchmark > benchmark.json
contracts scorecard --verify verify-summary.json --vc-benchmark benchmark.json
```

The scorecard importer checks the fingerprint, case identities, fixed-case
receipt metadata and totals. It requires Clang to re-extract the standard
programs and reproduce every credited refutation, including its failing path.
It does not rerun the fixed-case kernels during import.
The fingerprint detects stale data. It cannot authenticate a producer.
Generate the report in the trusted CI job that consumes it. These rates
measure the generic test suite and confer no production proof credit.

To test the automatic mutation engine, run the separate controls twice
with the same toolchain. Save the first command's output unchanged.

```bash
contracts --container never cpp vc-benchmark --mutations > controls.json
contracts --container never cpp vc-benchmark --mutations --replay controls.json
```

The verifier builds five isolated C++ projects and discovers edits from each
live definition. The controls cover detected and surviving edits, equivalent
unreachable code, an invalid edit, an unsupported return type change, a
compiler timeout and a changed header. Replay repeats extraction and compares
the entire output byte for byte. These controls contribute no credit to the
paired benchmark rate or to a target's mutation score.

### `expectations`

```sh
contracts expectations discover --test-source tests/check.cpp --compilation-database build/compile_commands.json
contracts expectations inventory
contracts expectations validate
contracts expectations approvals
contracts expectations prove
contracts expectations mutate --all-profiles
contracts expectations verify
```

Use `inventory --review-pr <NUMBER>` from the target PR head for a read-only
GitHub review snapshot. Run with `--container never` where Git and an
authenticated `gh` are available. The snapshot grants no approval credit.
Use `--all-profiles` to require at least one expectation for every configured
profile. With `--rust-coverage`, each expectation must cover every profile.
Use `--format table` for inspection. Save the default JSON unchanged and use
`--replay <JSON>` with the same scope to recompute and compare the entire
assessment. See [Behavioral expectations](expectations.md) for the manifest,
review policy, supported proof fragment and exit codes.

### `scorecard` — 6-Axis Verification Coverage Scorecard

```bash
contracts scorecard --verify <PATH>... [--matrix <PATH>]... \
  [--dep-verify <PATH>]... [--rust-target-dir <DIR>] \
  [--rust-cache-report <PATH>] [--require-rust-budgets] [--require-rust-complete] \
  [--require-rust-specializations] [--require-rust-memory] [--rust-limits <PATH>] [--compact-rust-baseline] \
  [--vc-benchmark <PATH>] \
  [--baseline <PATH>] [--fail-on-regression] [--no-sidecar-scan] \
  [--project <NAME>] [--lang <cpp|rust>] [--output <PATH>] \
  [--format <markdown|json|table|human>]
```

Builds a sealed `VerificationScorecard` (`kind = "verification-coverage-scorecard"`) across all 6 axes (Breadth, Depth L0–L4 including `independent_spec_ratio`, `l2_provenance`, `l3_structural_ast_audits`, `l3_semantic_vc_proved`, and `unlowered_clause_count`, Liveness/Progress, Trust/Closure, and Integrity/Budgets including `vc_bug_refutation_rate` via `--vc-benchmark`, and Specification Adequacy) from C++ (`cpp-full-verification-report.json`, `gate.json`) or native Rust (`contracts-verification-report`, plus repeatable `--matrix` `exec rust` receipts). Fails closed on any `discharged_by_safety == true`, non-zero axioms/holes, forged benchmark rates, discharged targets with `unlowered_clause_count > 0`, or `unconditional_proved == true` under active `unverified-tcb` boundaries. With `--baseline <PATH> --fail-on-regression`, exits `1` if any coverage, unlowered-clause, `vc_bug_refutation_rate`, progress, closure, replay, or budget regression is detected.

#### Rust inventory replay

Run inside the proof image with `CPP_CONTRACTS_DRIVER_BIN` set to the pinned
compiler wrapper. For a workspace declaring `rust-dev` and `rust-release`,
generate one native report per profile and preserve the same Cargo build root.

```sh
mkdir -p build
for profile in rust-dev rust-release; do
  contracts verify --manifest-path Cargo.toml --profile "$profile" --all-targets \
    --check-error-sources --target-dir "$PWD/build/cargo" --json \
    --output "build/$profile.json"
done
contracts scorecard --verify build/rust-release.json --verify build/rust-dev.json \
  --rust-target-dir "$PWD/build/cargo" --rust-cache-report build/cache-replay.json \
  --format json --output build/scorecard.json
```

The verifier applies the declared Cargo profile, features, cfgs and Rust flags.
It enumerates workspace libraries, proc macros, binaries, examples and benchmarks
from Cargo metadata and checks the configured target triple. Every build retains
its package, crate, target, compiler digest, rustc definition IDs, annotations,
call and drop identities, and codegen symbols paired with their DefPathHash.
Use `--cargo-check` for source-only verification. Metadata-only jobs have no
codegen instance inventory. Dropping the instance inventory of any compiled
baseline target is a regression, even when all source proofs still pass.
Neither kind of inventory proves executable preservation.

The scorecard always replays native Rust reports against the current checkout.
It requires every configured profile exactly once. Report order and the order
of target rows do not matter. A changed compiler digest, missing or duplicated
definition, substituted instance, extra build or changed verdict fails before
aggregation, even when the report has been resealed. The diagnostic identifies
the profile and affected build or target. The scorecard uses the fresh compiler
annotations for specification counts. Submit pure-Rust dependency receipts
separately with `--dep-verify`. Each parent must match the build of its
declared dependency group, including features and build mode. The verifier
checks the imported crate’s hash against the providers rustc loaded in
that parent. A dependency counts
as verified only when every imported variant has unconditional proofs.
Conditional and outstanding obligations appear in the residuals.

`--require-rust-specializations` requires a complete [specialization
inventory](rust-dispatch.md) with unconditional proofs in every build.
It requires `--rust-target-dir`. Dependency groups are replayed separately. Any submitted
specialization evidence is always recompiled and compared. The complete gate
also requires a nonempty set of fully proved specializations per workspace build.

`--require-rust-memory` requires unconditional [memory proofs](rust-memory.md)
for every workspace build. It requires `--rust-target-dir`. Dependency
groups are replayed separately. Submitted memory evidence always undergoes
live replay. The complete gate also requires nonempty, unconditional memory
proofs for each workspace build.

`--rust-cache-report` measures a fresh proof cache and then reuses it with new
compiler extractions. Both runs must yield the same inventory and proof results.
It requires `--rust-target-dir` and excludes imported `--budget` reports.
The CLI checks the Rust baseline before starting compiler replay. An older
aggregate scorecard without profile records cannot serve as a Rust baseline.
Regenerate the comparison data at the trusted integration revision.

`--compact-rust-baseline` emits comparison-only JSON retaining the per-build
totals and target digest. Both this option and `--require-rust-complete`
require successful workspace source proofs even when the manifest omits
`[rust_checks]`.
Configuring that table also enforces source proofs on ordinary scorecards.

Without the table, ordinary scorecards retain unproved and unsupported
targets as outstanding obligations. Independent checks such as memory and
specialization can still pass. A source or progress violation always fails
the gate with code 1. If either checker reports a tool error, replay exits
with code 2 and leaves both the scorecard and cache report destinations
untouched.

Keep `--rust-cache-report` and `--output` separate from each other and
from every input file supplied to the scorecard. The CLI checks these
paths before replay, including equivalent relative and absolute paths,
and hard links on Unix. Symlinks and parent traversal are rejected.

Independent human approval of a requirement must
come from the trusted integration baseline. A source receipt cannot approve
its own premises, establish unconditional progress or certify a release.

Declare the parent, profile, features and dependency packages in
[`[rust_dependencies.<group>]`](contracts-toml.md). Move the selections
from CI into these groups before using `scorecard --dep-verify`.
Generate each report with `verify --dependency-group`. That option owns
the Cargo selection and rejects additional selection flags.

```sh
contracts --root "$PWD" --output transport.json verify --manifest-path Cargo.toml \
  --dependency-group transport --target-dir build/cargo-target --json
contracts --root "$PWD" scorecard --verify dev.json --verify release.json \
  --dep-verify transport.json --rust-target-dir build/cargo-target --format json
```

Every live Rust scorecard replay requires exactly one `--dep-verify <report>`
per declared group, in any order. Supplying a report triggers replay. The
manifest determines what to rebuild even if a report has been removed or
replaced with another valid receipt. The verifier rebuilds each group from
the offline Cargo graph after the measured workspace passes. It compares
the parent, compiler digests, providers, ordered target IDs and verdicts
against the sealed report. Only explicitly extracted dependencies count.
For example, a benchmark with its own crate name remains a parent build.
Missing dependencies or duplicate reports fail the check. Conditional
dependency coverage retains its premises and cannot discharge a workspace
call by name.

If a replayed dependency group fails verification, the command exits with
code 1 and writes neither a scorecard nor a compact baseline. A tool error,
duplicate report, invalid seal or mismatch with a fresh build takes precedence
and exits with code 2. Neither case overwrites an existing scorecard.

With `--format json`, read the single diagnostic object on stderr.
`reasons` includes earlier workspace and policy failures even when aggregation
stops. Each entry in `dependency_failures` identifies the matched group,
parent package, profile and receipt digest. For each failed target it also
includes the compiler target ID, qualified name, source file, proof status,
reason and verifier diagnostic. Only reports that match fresh compiler
evidence supply these entries. The separate `--rust-cache-report` can
retain valid timing measurements even when proof obligations fail.

For a panic-free contract that fails through a call or drop, inspect
`unwind_path` on the source verdict or matched dependency failure. Its
`path` starts at the caller and follows compiler-resolved edges. Each
entry gives the target ID, definition and provider hashes, name and
source location. A report shows one path when several are possible.

The final entry explains where verification stopped. A `cleanup-only`
result leaves panic freedom unproved. An `external-may-panic` result
identifies a function with a potentially panicking external call.
`unresolved-transitive` means a dependency already carries an unwind
obligation whose origin cannot be resolved in this inventory. The
diagnostic does not establish that execution reaches a panic. Check
`counterexamples` separately. Replay checks the reported path against
the fresh build before publishing it in `dependency_failures`.

The report marks a separately compiled dependency with `compiled_only`.
Its targets and proof obligations stay in the receipt. The CLI verifies
those targets in isolation and excludes them from parent call resolution
and import counts. A conditional proof keeps its residual premise. A
change to the declared relationship requires new live evidence.

If the manifest declares [`rust_artifacts`](contracts-toml.md), supply one
`--matrix` report per package to every live replay. Adding a Rust matrix
also requests source replay. The CLI rejects omitted, repeated and
undeclared packages or profiles and rebuilds even a package that reports
zero semantic claims. See [artifact replay](rust-lowering.md) for the
comparison and the distinction between direct object and linked proofs.

The `--rust-cache-report` JSON binds both measurements and their checks to each
profile's receipt digest. The scorecard uses these measurements and records
`integrity.replay_equivalent`. This option conflicts with imported `--budget`
files. Add `--require-rust-budgets` to exit with code 1 after writing the
reports if any profile fails a clean or warm budget check. The diagnostics
identify the profile, observed value and limit. Without this flag, the
report records breaches for inspection. These measurements cover an
unchanged checkout. Measuring the effect of edits requires a separate
incremental run.

Pass `--rust-limits limits.json` to require live replay and evaluate absolute
limits per profile. Combine this option with `--baseline` and
`--fail-on-regression` to require both checks. A limit failure exits with
code 1. Invalid input or a replay mismatch exits with code 2.

```json
[
  {"dimension":"safety", "min_coverage_percent":100, "max_errors":0},
  {"dimension":"functional", "min_unconditional_percent":90},
  {"dimension":"functional", "per_build":true, "max_outstanding":0},
  {"dimension":"progress", "max_outstanding":0, "max_conditional":0, "max_assumptions":0},
  {"dimension":"specification_adequacy", "max_outstanding":0},
  {"dimension":"executable_preservation", "max_outstanding":0}
]
```

Each dimension may appear once per scope. The default scope checks each
configured profile independently. Use `"per_build":true` for a separate
check on each compiler invocation in each profile. A missing, zero or
inconsistent denominator fails the check. Counts use the complete inventory
from live replay, including unannotated targets.

| Limit | Measurement for the selected dimension |
| --- | --- |
| `min_coverage_percent` | Proved plus conditional as a fraction of all targets |
| `min_unconditional_percent` | Proved without premises as a fraction of all targets |
| `max_outstanding` | Targets without a discharged proof |
| `max_conditional` | Targets proved under premises |
| `max_assumptions` | Total boundary and scheduling premises, counted at every use |
| `max_errors` | Outstanding results marked violated, unsupported or tool-error |

Percentages use integer thresholds from 0 to 100 and exact fractions.
All bounds include equality. A conditional proof may carry several premises.
Allowing a premise grants no approval. Full release verification still
requires independent review of accepted requirements against the trusted
integration baseline, feature equivalence and executable evidence.

To enforce timing as well, configure `max_cold_elapsed_ms` and
`max_warm_elapsed_ms` under `[budgets]` in `contracts.toml` and request
fresh measurements.

```sh
contracts --root "$PWD" scorecard --verify dev.json --verify release.json \
  --rust-target-dir build/cargo-target --rust-limits limits.json \
  --rust-cache-report cache.json --require-rust-budgets \
  --baseline baseline.json --fail-on-regression --format json
```

With `--rust-limits`, the JSON report contains the sealed `scorecard`,
one `limit_checks` entry per threshold and scope, any live `budget_checks`
by profile and the optional baseline `comparison`. A percentage check gives
the exact `actual` numerator, its `denominator` and the `required` percentage.
A ceiling check gives the observed and required counts. A failed proof check
identifies an affected compiler target in `example_target` when available.
The wrapper can serve as a comparison baseline. Regenerate earlier Rust
baselines from the trusted integration revision to include the new counters.

Add `--rust-limits limits.json` to `features reconcile --replay` to enforce
the same absolute thresholds as the workspace scorecard. Every planned
request must pass independently. Per-build limits apply once to each
physical invocation and include its compiler digest in `limit_checks`.
Each entry in `projections` sums the target counts and proof dimensions
of its original compiler invocations,
including those reused from other requests or shards. Dependency proofs
stay within their original physical build groups. This does not establish
equivalence for feature combinations outside the plan.
The command writes the full JSON report
before exiting with code 1 on a breach. Each entry in `limit_failures`
identifies the profile, shard, request, dimension and failed comparison.
An empty array means all requested checks passed. The field is null when
no limits or complete checks were requested and there were no policy failures.

### Rust release checks

`--require-rust-complete` on `scorecard` requires
`--rust-cache-report`, `--baseline` and `--fail-on-regression`. It enforces
the measured budgets and requires all five dimensions, concrete
specifications, dependency closure, trust checks, whole-project coverage,
complete specialization and memory evidence, and executable correspondence. Source proofs alone leave independent
adequacy and linked executable preservation open.

Also run `features reconcile --replay --require-complete` for every
configured profile and `expectations verify --all-profiles --rust-coverage`
against the joint library inventory. Feature replay checks every retained
cell and rejects unreviewed unsafe assumptions and unproved equivalence.
The current planner reports equivalence as unproved. The independent
expectation check requires a trusted integration baseline outside the
checkout. Use `gate --rust-coverage ... --rust-library-proofs ...` for
the whole-library gate. Require each command to succeed.

For JSON output, `scorecard`, `features reconcile` and `expectations` keep
their reports on stdout and emit diagnostics on stderr as a JSON object
with `command`, `exit_code` and `reasons`. Policy failures exit 1. An invalid
input or replay mismatch exits 2. A report containing blockers can be the
only output of a failed gate.

### Generic replacements for the checks tracked in #309

The following tests live under `rust/crates/contracts-cli/tests`. The
pinned proof job runs the compiler-backed tests offline with the matching
nightly extractor and both kernels. Each run creates its own consumer
workspace. No external receipt is required.

| Check | Command and input | Regression |
| --- | --- | --- |
| Profile selection, source and dependency inventory | `verify --manifest-path`, `--dependency-group`, then `scorecard` with all reports | `features_cli.rs` checks a benchmark, missing, duplicate and substituted dependency reports. |
| Build projections and shard coverage | `features reconcile --replay --rust-limits` with ordered raw shards | `features_cli.rs` checks a repeated shard, a resealed compiler substitution and per-request counts after reuse. |
| Compiler annotations and progress | `[rust_checks]` and `scorecard --rust-limits` | `features_cli.rs` checks missing concrete postconditions and protocol claims. |
| Cache equality, budgets and release readiness | `scorecard --rust-cache-report --require-rust-budgets` and `--require-rust-complete` | `features_cli.rs` checks clean and warm equality, a budget overrun and an incomplete baseline. |
| Artifact identities | `exec rust` and `scorecard --matrix` with `[rust_artifacts]` | `rust_boolean.sh` checks omitted, duplicate, corrupted and stale receipts and a missed object floor. `changes_to_optimized_mir_invalidate_the_correspondence` checks altered LLVM, instructions and optimized MIR. |
| Derive expansion | `verify-macros --verify-expanded-mir` with `[proc_macros]` | `verify_macros_tests.rs` exercises probe generation and broken derives. |
| Conditional compilation controls | `mutate --rust-group` with [`rust_mutations`](contracts-toml.md) and `--replay` | `rust_boolean.sh` checks a concrete counterexample, a broken baseline, a wrong obligation and a changed report. |
| Requirements, mutations, approval and library closure | `inventory --workspace-coverage`, `expectations mutate --all-profiles --replay`, `expectations verify` and `gate` | `rust_boolean.sh` checks changed behavior, altered controls, missing approval and uncovered declarations. |

Rust Boolean expectations generate single-row behavioral changes from
live compiler evidence for the supported Boolean and integer-order
predicates. Use [`rust_checks.expectations`](contracts-toml.md) to require
specific IDs, integer rank parameters, zero comparisons and distinct row
counts in every profile. The check in `rust_boolean.sh` changes each
requirement independently. These controls do not recompile arbitrary source edits. Mutation
campaigns for generated conversion methods, stateful protocols and
general recursive callees remain outside that scope. Runtime tests
and benchmarks remain separate checks and cannot grant proof credit.

---

### `kernel-abi` — Linux Kernel ABI Contract, Seccomp Export & Live Conformance (`#595`, `#602`)

```bash
contracts kernel-abi validate       --contract <PATH> [--format <human|json|markdown>]
contracts kernel-abi export-seccomp --contract <PATH> [--output <PATH>] [--default-action <errno|kill-process>] [--format <human|json>]
contracts kernel-abi check          --contract <PATH> [--output <PATH>] [--allow-sandbox-skip] [--format <human|json|markdown>]
contracts kernel-abi audit          --contract <PATH> [--boundaries <PATH>] [--evidence <PATH>] [--no-path-check] [--output <PATH>] [--format <human|json>]
contracts kernel-abi validate-slice --contract <PATH> --static-report <PATH> --live-receipt <PATH> \
                                    [--source-root <DIR>] [--expected-revision <40-HEX>] \
                                    [--expected-kernel-release <REL>] [--output <PATH>] [--format <human|json|markdown>]
```

| Subcommand | Purpose & Fail-Closed Guarantees |
| --- | --- |
| `validate` | Strictly validates `contracts/kernel-abi.toml` (`schema_version = 1`, `kind = "kernel-abi-contract"`), canonical Linux syscall numbers, fail-closed `seccomp_default_action`, and async-ring (`io_uring`/`linux_aio`) invariants. |
| `export-seccomp` | Emits a canonical Docker/OCI fail-closed seccomp JSON allowlist cryptographically bound to `kernel-abi.toml`. |
| `check` | Runs zero-dependency live Linux/AWS host kernel conformance probes directly via raw syscalls (`contracts --container never kernel-abi check ...`) and writes a SHA-256-sealed `KernelConformanceReceipt`. `--allow-sandbox-skip` records `EPERM`/`ENOSYS` probes honestly as `unavailable-in-sandbox` without forging `passed`. |
| `audit` | Audits caller-side async-ring buffer pinning, O_DIRECT alignment, error handling, and boundary coverage into a sealed `AsyncBufferLifetimeAuditReport`. |
| `validate-slice` | Binds Mode A static verification (`cpp-full-verification-report.json` or replay bundle) + Mode B live `KernelConformanceReceipt` + consumer `kernel-abi.toml` into a sealed `ThirdPartyKernelSliceReceipt`. |

---

### `exec` — M2 Executable Assurance Pipelines (`#18`, `#201`–`#210`, `#597`, `#598`, `#600`)

```bash
contracts exec ir     [--pilot <NAME>] [--lang <cpp|rust>] [--profile <ID>] [--source <PATH>] [--function <NAME>] [--json] [--compiler-bin <PATH>] [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>]
contracts exec x86    [--pilot <NAME>] [--lang <cpp|rust>] [--profile <ID>] [--object <PATH>] [--function <NAME>] [--asm-abi <context-switch|barrier|atomic|bitop>] [--json] [--compiler-bin <PATH>] [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>]
contracts exec conc   [--pilot <NAME>] [--lang <cpp|rust>] [--profile <ID>] [--source <PATH>] [--function <NAME>] [--include-dir <DIR>]... [--flag <FLAG>]... [--json] [--compiler-bin <PATH>] [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>]
contracts exec pilot  --name <NAME> [--profile <ID>] [--json] [--clang-bin <PATH>] [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>]
contracts exec verify --receipt <PATH> [--pilot <NAME>] [--expected-profile <ID>] [--json]
contracts exec matrix [--spec <PATH>] [--incremental-spec <PATH>] [--repo <generic|cpp|rust>] [--profile <ID>] [--eval-only] [--json] [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>]
contracts exec rust   --manifest-path <PATH> --package <NAME> [--profiles <LIST>] [--features <LIST>] [--no-default-features] [--driver-bin <PATH>] [--eval-only | --check-mir [--expected-mir <PATH>]] [--antt-bin <PATH>] [--antt-core-bin <PATH>] [--antt-root <PATH>] [--json]
contracts exec ebpf   --object <PATH> [--program <SECTION>] [--allowed-helper <ID>]... [--output <PATH>] [--json]
```

| Subcommand | Pipeline Stage |
| --- | --- |
| `exec ir` | LLVM IR extraction, `DataLayout` & symbolic correspondence, and dual-kernel `LlvmCorrespondence.antt` replay. |
| `exec x86` | x86-64 ELF64 `ET_REL` object decoding, System V ABI symbolic refinement, optional `--asm-abi` inline assembly / context-switch ABI verification (`context-switch`, `barrier`, `atomic`, `bitop`), and dual-kernel `TargetX86_64.antt` replay. |
| `exec conc` | TSO memory-ordering, coroutine/RAII drop, HALO escape analysis, real Clang `-O2`/`-O3` pre-split vs. post-split coroutine lowering (`--source`), and dual-kernel `ConcurrencyLowering.antt` replay. |
| `exec pilot` | Declarative 4-stage axiom-clean pilot execution from `[exec.pilots.<name>]` in `contracts.toml`, emitting a sealed `PilotEvidenceReceipt`. |
| `exec verify` | Re-verifies a sealed `PilotEvidenceReceipt` against live on-disk inputs across all **10 invalidation axes** (header, sidecar, harness, models, profile, compiler/flags, LLVM IR, ELF64 object, kernel digests, receipt seal). |
| `exec matrix` | Evaluates the 5-stage executable coverage matrix (with optional clean-vs-incremental equivalence) and replays `ExecutableMatrix.antt` across both kernels (or schema-only with `--eval-only`). |
| `exec rust --check-mir` | [Source and optimized MIR correspondence](rust-lowering.md) for the selected Cargo library, including generic instances, open obligations and dual-kernel replay. |
| `exec rust` | Rust M2 artifact accounting and [per-function lowering proofs](rust-lowering.md) for supported integer operations. Per-profile claims bind the compiler settings, source, MIR and observed artifacts. All end-to-end obligations stay open pending linked code validation. |
| `exec ebpf` | Standalone fail-closed eBPF ELF64 (`EM_BPF = 247`) verifier checking bounded packet/context/stack accesses, bounded forward CFG / loop termination, deny-by-default BPF helper allowlists (`--allowed-helper`), and safe `EXIT` reachability, emitting a sealed `EbpfVerificationWitness`. |

---

### `cpp` — Generic C++ Full Verification, Binary Deployment Gate, Generated Sources, Pilots & Matrix

```bash
contracts --root /path/to/repo cpp prepare       <scoped|projections> --output <DIR> [--projection-plan <PATH>] [--cmake-build-dir <DIR> | --compile-commands <PATH>] [--workers <N>] [--source-revision <40-HEX>] [--allow-dirty] [--json]
contracts --root /path/to/repo cpp verify        --output <DIR> [--workers <N>] [--cmake-build-dir <DIR> | --compile-commands <PATH>] [--projection-plan <PATH>] [--reuse-projections-sha256 <HEX>] [--reuse-scoped-sha256 <HEX>] [--source-revision <40-HEX>] [--allow-dirty] [--json]
contracts --root /path/to/repo cpp verify-binary --binary <PATH> --manifest <PATH> [--scoped-evidence <PATH>] [--kernel-receipt <PATH>] [--output <PATH>] [--json]
contracts --root /path/to/repo cpp generated     --cmake-build-dir <DIR> [--profile <ID>] [--cache-dir <DIR>] [--json]
contracts --root /path/to/repo cpp matrix        --output <DIR> [--clang <PATH>] [--include-dir <DIR>...] [--no-link-pie] [--json]
contracts --root /path/to/repo cpp pilot anchors --name <NAME> [--json]
contracts --root /path/to/repo cpp pilot run     --name <NAME> [--profile <ID>] --output <DIR> [--clang <PATH>] [--include-dir <DIR>...] [--no-link-pie] [--json]
contracts --root /path/to/repo cpp pilot verify  --receipt <PATH> --workspace <DIR> --name <NAME> --profile <ID> [--include-dir <DIR>...] [--no-link-pie] [--json]
contracts --root /path/to/repo cpp align-values  --profile <ID> --output <DIR> [--json]
contracts --root /path/to/repo cpp gate-methods  --profile <ID> [--replay <JSON>] [--json]
contracts --root /path/to/repo cpp decisions     --profile <ID>
contracts --root /path/to/repo cpp getter-backend --profile <ID> --target <ID> --output <DIR> --bazel-root <DIR>
contracts --root /path/to/repo cpp suite         [--area <NAME>] [--json]
contracts --root /path/to/repo cpp coverage      [--headers-file <PATH>] [--json]
contracts --root /path/to/repo cpp verify-assets [--stage-dir <DIR>] [--json]
```

| Subcommand | Purpose |
| --- | --- |
| `cpp prepare` | Builds a fresh scoped or production snapshot for a later verification. It makes no release decision. |
| `cpp verify` | Runs complete multi-profile C++/C source verification, incremental replay equivalence, and coverage gate (supports `--cmake-build-dir`, direct `--compile-commands`, and out-of-tree `--contracts-dir`). |
| `cpp verify-binary` | Verifies a linked ELF64 executable (`ET_EXEC` or `ET_DYN` PIE) against `deployment-manifest.toml`, pinned `.so`/`.a` digests, WS-2 `KernelConformanceReceipt`, and `uninstantiated-template-unit == 0`, emitting a sealed `BinaryDeploymentCertificate`. |
| `cpp generated` | Directly verifies declared `[[generated_sources]]` (e.g. Ragel/protoc C++ outputs) with dual-SHA binding and FSM bounds/termination audits. |
| `cpp matrix` | Runs configured C++ pilot matrix builds across declared profiles and reports preservation proofs and gaps. |
| `cpp pilot` | Inspects header/sidecar anchors, runs 4-stage axiom-clean C++ executable pilots using models and harnesses declared in `<repo>/contracts/cpp-project.toml`, and re-verifies sealed receipts across all 10 invalidation axes. |
| `cpp align-values` | Checks the return bits of configured unsigned alignment specializations across pilot builds. |
| `cpp gate-methods` | Checks reviewed gate accounting, ownership, finalization and finite drain theorems in both AnTT kernels. |
| `cpp suite` | Validates configured core-suite sidecars, anchors, boundaries, and `progress.discharged_by_safety = false` invariant. |
| `cpp coverage` | Audits declared C++ profiles and known unlisted headers natively. |
| `cpp verify-assets` | Verifies repository `.antt`/`.rt` constructive purity, SHA-256 manifests, harnesses, and fixtures (optionally staging them to `--stage-dir`). |

#### Whole-library reports

`cpp verify --output <DIR>` runs the domain controls separately and
includes the configured gate method reports. The second pass repeats unchanged
inputs against the populated cache. The gate applies the configured
`min_warm_cache_hit_rate` and records the result under `budget.summary.warm_cache_hit_rate`.
Measuring reuse after an edit requires a separate run.
Unproved full-scope targets remain
outside the proof cache. `cpp matrix --output <DIR>` reports the
configured pilot builds and their missing preservation proofs. Both commands return
exit 1 when coverage is incomplete. Matrix schema 5 includes an
`align_return_bits` report on each alignment cell. Its profile and pilot
receipt digest identify the exact IR and object checked in that cell.
Each gate cell instead includes `gate_observation`. Its proof binds the
source methods to the five observer fields and the final count and flag.
The accepted LLVM and x86-64 patterns cover the inlined release body and
the out-of-line development and debug bodies. In the latter case the
checker verifies each direct call against the intended helper, including
the two optional accessors. Both pilots use the same checker for the
linked executable mappings. Instruction interpretation, normal entry
and loader behavior remain assumptions. Whole-program preservation is
still unproved.

The incremental pass reloads the 12 saved pilot receipts in reverse
order. For each one it checks the digest from the clean pass, rebuilds
the expected configuration and validates the live inputs and artifacts
again. It then reconstructs the cells and reloads the boundary policy.
`replayed_receipts` records the digests in replay order.
`clean_equals_incremental` covers these pilot cells. Reuse of their
artifacts establishes neither reproducible compilation nor full-program
preservation. The generic `exec matrix` command without a spec uses sample inputs.

#### Preparing independent snapshots

A CI run can prepare the scoped source evidence and production projections
in parallel. Use isolated directories on separate workers. Mount the
same read-only source and compilation inputs at the same absolute paths.
Use the identical verifier binary, toolchain, project flags and source
revision for both workers and the final verification.

```sh
# Source worker
contracts --root /source --container never cpp prepare scoped \
  --cmake-build-dir /build --output /out/verify --json

# Production worker
contracts --root /source --container never cpp prepare projections \
  --cmake-build-dir /build --projection-plan /plan.json --output /out/verify --json
```

Only the production worker takes a projection plan. Neither worker accepts
reuse flags. A successful worker emits a `cpp-preparation` receipt with
`stage`, `source_revision`, `snapshot_sha256`, `elapsed_ms` and
`peak_memory_kib`. Configured memory limits apply separately to each worker.
Check the stage and revision before retaining each digest independently of
the archive, for example in the producing job's outputs.

Transfer `scoped-evidence.json` from the source worker. Transfer
`production-evidence.json` and every retained project directory from the
production worker. Restore their original paths and check both archive
digests. A preparation receipt alone cannot satisfy the coverage gate.

```sh
contracts --root /source --container never cpp verify \
  --cmake-build-dir /build --projection-plan /plan.json --output /out/verify \
  --reuse-scoped-sha256 "$SCOPED_PIN" --reuse-projections-sha256 "$PROJECTIONS_PIN" --json
```

The final command rechecks live inputs and retained evidence, runs both
target passes, reconciles their bundles and evaluates the release gate.
Only a complete verification can establish release eligibility. Keep the
worker measurements alongside the final report because its preparation
times measure restoration and rechecking.

#### Reusing scoped evidence across processes

A fresh run writes `scoped-evidence.json` under the output directory.
Retain the report's
`scoped_snapshot_sha256` separately in a trusted location. A second process
can use the same directory and the digest from that trusted run.

```sh
contracts --root /source --container never cpp verify --output /out/verify \
  --reuse-scoped-sha256 "$TRUSTED_DIGEST" --json
```

Never obtain the digest from the cache being checked. Possession of a
matching digest establishes identity with a prior run. The caller still
has to trust how that run was produced. Omit the option to repeat the
initial extraction and kernel checks. A pin mismatch or stale input fails
the request. The adapter checks the verifier, source files, sidecars,
configuration, tools and profile flags, then reprocesses every probe before
using its results. Both passes still evaluate all targets. The warm pass
rechecks the probes independently.

`restored_scoped_targets` counts checks loaded from the prior invocation.
`scoped_preparation_ms` measures extraction or restoration before the two
target passes. Neither measure contributes to the full proof hit rate.

#### Checking one-shot callback dispatch

Use `contracts --root /source --container never callbacks --profile demo`
for a standalone header check. Use repeated `--define NAME=VALUE` arguments
when the header needs configuration. The project supplies one pair of
active sidecar IDs in `contracts/callbacks.json`.

```json
{
  "caller": "replace with the loop method ID",
  "callee": "replace with the nested registration method ID",
  "detach": "remove",
  "guard": "delivered",
  "callback": "listener"
}
```

The checker follows the direct member call on the front element of the
same list tested for emptiness. It verifies argument forwarding and checks
the entire callee. The callee must detach, exchange a Boolean guard with
true, and invoke its callable only on the first delivery. There may be no
further receiver access. Both kernels check the two guard values, their
transfer through the call and a reentrant delivery.

The model stops at transfer to the callback. It assumes standard exchange,
list and detach semantics, a live registration, and no replacement or
interfering mutation. Reentry requires a still-live registration. A callback
may destroy that registration. The caller claim starts at the loop guard.
No claim covers loop termination, arbitrary callback effects, or the full
function contracts. The six-profile adapter records these scoped results
in `callback_reports` and rechecks the rule and header inputs on reuse.

#### Using generated parser headers

For a checkout with six configured CMake builds, pass
`--cmake-build-dir /build` to `cpp verify`. Each
`/build/<profile>` must contain `compile_commands.json` and the generated
HTTP parser and metrics Protobuf headers. Generate them without compiling the full library.

```sh
for profile in c++{23,26}-{debug,dev,release}; do
  ninja -C "/build/$profile" \
    gen/src/proto/metrics2.pb.h \
    gen/include/seastar/http/{request_parser,response_parser,chunk_parsers}.hh
done
```

The regular semantic checks use each profile's compilation database for
matching source files. A standalone header without a matching command can
receive a structural audit only. For generated headers, the verifier selects the
command for the declared `translation_unit_anchor`. For generated
implementation files, it selects the command for the generated source.
When a database exists, missing or ambiguous commands prevent generated
verification. Standalone `cpp generated` uses the declared profile flags
when the build has no database. Replay checks the database digest and
the effective compiler arguments. The report counts structural AST audits
and semantic proofs separately.

The generated headers allow the member and deleted declaration probes to include the
HTTP, Prometheus and WebSocket headers and implementation files that depend on generated files.
They still use the verifier's declared profile flags. The report binds
the database digest and checks the preprocessed inputs and resolved
dependencies of each batch. The build here supplies parser headers. Use
`contracts projection` for checks against a production translation unit.

For private headers that require prior declarations, the C++ frontend
can check a header through an owning translation unit. The Seastar adapter
selects `src/core/file.cc` for `src/core/syscall_result.hh` and
`src/net/native-stack.cc` for `src/net/native-stack-impl.hh`. Both files
must appear in the compiler's dependencies. Replay reconstructs the
include from the adapter, checks the exact set of target files, and
recomputes each digest. This covers the selected include context only.

#### Deleted C++ declarations

The verifier checks declarations in public headers, private headers and
implementation files. Source text only selects candidates. Clang must
identify an explicit deletion at the bound file, line, column and offset.
Defaulted members and implicit deletions do not qualify.

In `deleted_declaration_reports` and `source_tu_reports`, inspect
`contract_excludes_call` alongside the compiler evidence. This flag requires
exactly four clauses, with `requires false`, `ensures false`, `throws false`
and `modifies nothing`. A false postcondition by itself still allows calls.
Only the compiler observation establishes the C++ restriction. These rows
stay in the full inventory with declaration evidence and no executable
proof or full cache hit.

#### Automatic member equations

Each profile in `member_reports` records one batched header probe, its
dependency digest, the selected Clang definitions, and a dual-kernel
receipt. The generic extractor handles direct scalar reads, Boolean
negation and conjunctions or disjunctions of initialized Boolean fields,
same-width unsigned arithmetic, scalar constructor initializers and
simple destructor calls. Short-circuit operands must be total and free
of effects. For a virtual call or template this covers only the selected
definition. Other overrides and instantiations need separate evidence. It requires an unambiguous source location
and a matching sidecar equation. Unknown expressions produce no evidence.

A primary class template or a direct nested class can return a fixed
scalar field in a const method. The verifier checks the field identity,
receiver, declared type and load in the primary definition. Reading a
const scalar by value keeps the declared qualifier in the receipt.
Only the loaded value drops that qualifier. Volatile reads remain
unsupported. A virtual override can supply this evidence only for its own body. Establishing
which implementation a call dispatches to is a separate obligation.

A class template can expose a concrete unsigned field from a nested
record. For a read such as `state.count` or a comparison such as
`state.begin == state.end`, the extractor binds `state` to its field
declaration and looks up each unsigned member in that nested record.
A dependent base can hide a different field. Clang omits explicit base
qualifiers in some JSON dumps, so the extractor requires adjacent tokens
around the dot. Macros, spacing around the dot and unresolved types
can leave these accesses unproved.

For a setter that assigns a record parameter to a field, Clang must
identify the exact defaulted copy assignment in the same AST stream.
The assignment and destructor must be trivial. A user-defined
`noexcept` operator can change the value being copied. An unknown
operator or a missing record definition leaves the equation unproved.

The proof covers the selected equation in this include context. For
destructors it checks when the cleanup call occurs. The report names the
callee and assumes it releases the resource. Fields must be live and
initialized for reads. Constructor writes require distinct fields with
enough storage. Unsigned arithmetic wraps at its declared width. The
`member-equation` counter records these partial results separately from
full-contract cache hits and executable preservation.

For a pure, non-template getter that reads one scalar field, the verifier
also checks the full set of source clauses. The unrestricted case requires
exactly `requires true`, `ensures result == self.FIELD`, `throws false`
and `modifies nothing`. The kernel checks normal return and the complete final
state. Only control, return and exception metadata may change. The
`source-contract` count overlaps `member-equation` and applies to the
selected definition under the recorded assumptions. Other translation
units and production executable preservation remain separate obligations.

The verifier can also expand a function-local model that names the
direct field equation. A getter can state both of these postconditions.

```cpp
//@ model returns_limit(self, result) -> bool = result == self.limit
//@ requires true
//@ ensures returns_limit(self, result)
//@ ensures result == self.limit
//@ throws false
//@ modifies nothing
```

For a Boolean result the model may instead read
`//@ model active(self) -> bool = self.enabled`, with
`ensures result == active(self)` and `ensures result == self.enabled`.
The verifier requires the exact same receiver, field and result. It
checks the pure getter and its caller requirements after expansion.
A template also needs the matching primary definition. The
`field_model` record binds the definition and its use to the postcondition
proved by the existing field theorem. A declaration without a body,
an extra condition or a call on other arguments needs separate evidence.

For a pure const getter that subtracts two unsigned fields, the verifier
can also check `requires self.used <= self.total` with
`ensures result == self.total - self.used`. The result and subtraction
must have the same LP64 word width. The equation holds modulo that
width for all inputs. The ordering premise excludes underflow. The
report and replay evidence retain the caller's precondition for every
complete member contract with a nontrivial entry condition.

Header and translation-unit probes record pure virtual methods separately
in `evidence.pure_virtual_declarations` in each profile's `member_reports`
and `source_tu_reports`. Replay checks the source and dependencies even
for a private header that contributed only a declaration. For a
non-template method it checks the declaration location, exact Clang type,
qualified name, abstract record and Clang's virtual and pure flags.
When the written type differs from the bound signature, a second probe
uses the pinned libclang library to resolve aliases. The compiler must
reproduce the same inventory ID, source location, qualified name, written
type and canonical signature. Each input read by libclang must match a
measured compiler dependency or the generated probe itself. The driver
can also track files checked for existence. Replay retains that larger
set and checks the library digest. The `declaration.canonicalization`
record contains the written type, compiler USR and library digest.

Call operators, reference-qualified methods and methods with an ABI tag
also require the canonical cursor. For a primary class template or a
class nested directly inside it, the probe checks the enclosing template
identity and constraints. Its declaration records the primary context
in place of a concrete symbol. A specialization cannot supply that
evidence.

Clang can mark a project file as a system header when a generated
system header includes it. The canonical type lookup can visit that
file if it owns a selected declaration, the project scope includes it
and the dependency hashes match. Ordinary inventory still skips system
headers. A pure virtual method can explicitly override a base method.
The override attribute does not supply an implementation.

The declaration has no body at that location. These compiler observations
count only toward declaration evidence. Each reachable override and any
out-of-line definition used by a qualified call still require source and
executable proofs. The method's contract remains unproved.

A const getter in a primary class template can also establish its source
contract when Clang resolves the entire operation before substitution.
The header probe requires a direct load of one fixed scalar field, optionally
compared with literal zero using built-in `==` or `!=`. It matches the
field declaration in the primary record, the receiver, the result type
and all contract clauses. A named Boolean requirement on `self` remains a
caller obligation. The report records the type, field and operation under
`primary_read`.

A parameterless primary method can also return a fixed pointer field
by value on a const or non-const receiver. The JSON AST must show
only a direct load. A matching libclang cursor must confirm the
canonical pointer result, method identity, template context and source
location. This proves the returned pointer value for the selected body.
It leaves the pointee lifetime and virtual dispatch to the caller.
Dependent results and pointer conversions need separate proofs.

A primary class template can return an lvalue reference to a direct
field, including a field with an alias such as `using buffer = chunk<T>`.
Clang must bind the returned expression to that field without a copy,
temporary or conversion. The result must match the field spelling and
receiver qualification. A matching libclang cursor confirms the canonical
reference signature. The check excludes bitfields, mutable fields and
references to a bare type parameter. The caller must satisfy every named
requirement and keep the receiver and field alive while using the reference.

For `return *ptr;`, the primary definition must use built-in dereference
on a direct raw pointer member. A matching method cursor must confirm the
canonical reference type. The contract must end its entry requirements
with `self.ptr != nullptr` and specify `result == *self.ptr`. The caller
must also establish that the pointer designates a live, initialized,
nonvolatile object, prevent interference and maintain its lifetime
throughout use. These obligations also apply when the pointee depends on
a template argument. Overloaded dereference and pointer arithmetic need
separate proofs.

For example, `size_t size() const { return count; }` can qualify when
`count` is a `size_t` member independent of the template argument. A
dependent conversion or an overloaded comparison cannot qualify. An
observed specialization alone provides no evidence for the primary
definition. Specializations, overrides and generated code still need
separate checks.

A parameterless Boolean method in a primary class or a directly
nested class can qualify when it returns a Boolean literal or negates
one ordinary Boolean field of the receiver. The `primary_boolean`
record binds the expression, receiver and contract. For negation, Clang
must resolve the exact field in that record. The verifier rejects
dependent conversions, bitfields and volatile reads. The contract
must match the expression and every caller requirement. A method in a
specialization or an inlined caller needs separate evidence.

A const Boolean method can test a raw pointer field for null, including
in an explicit `operator bool`. The verifier checks the declaration,
receiver and access even when the pointee depends on a template argument.
For a dependent comparison, one operand must be the raw pointer field
and the other must be `nullptr`. Neither can select a user-defined
operator. The `primary_boolean.pointer_test` record reports the field
type, mutability and Clang expression kind. The caller supplies a stable,
initialized pointer value with null represented by zero. No pointee
access follows from this check.

For an empty, parameterless `void` method in the primary class or a
directly nested class, the probe records `primary_empty`. Clang must
show an empty compound statement in that definition. The frame proof
preserves the receiver or named fields declared directly in its record.
For a nested record defined outside the class, both the previous
declaration and the parent context must match the original record
in the same Clang invocation. A required state predicate may be
repeated as a postcondition under the same entry assumption. An empty
virtual override qualifies for its own definition, including when marked
`final`. Callers must establish the dispatch target. Specializations and
executable preservation still need their own evidence.

For an empty method with `ensures self == old(self)`, a guarded contract
can list Boolean entry predicates on `self` or without arguments. Each
must match a distinct declaration in order. The method must take no
explicit arguments, modify nothing and throw no exceptions. A repeated
receiver predicate must match the first requirement and depend only on
the unchanged modeled state. A nullary condition such as scheduler
availability is an entry assumption and cannot be inferred on exit.

A non-template constructor can establish the whole source contract when
Clang identifies every field and an explicit, independent initializer for
each one. The rule covers scalar parameters of the same type, Boolean
literals, integer zero and direct addresses of lvalue reference parameters.
The receiver must have no base classes or virtual dispatch. The body must
be empty. An unused default member initializer is harmless. A selected
default initializer, an untracked field, a call or a narrowing conversion
leaves the check partial.

The contract must require `true`, throw `false`, and specify every
initialized field exactly once. Use a conjunction or separate `ensures`
clauses. Either specify `modifies self` once or give one `modifies` clause
per field in any order. The checker rejects duplicate fields and mixed
whole-object and per-field permissions. For example, a constructor
that sets `count(n)` and `owner(&item)` can use
`ensures self.count == n && self.owner == &item`. The report records
the field types under `complete_constructor`. Stored addresses preserve
identity. The lifetime of a referenced object remains a caller obligation.
Executable preservation requires a separate check.

A non-template `void` setter can also satisfy the complete source
contract. It must assign a single field from its only scalar or pointer
parameter, or assign a Boolean literal without parameters. It must
specify that exact assignment in `ensures`, name only that field in
`modifies`, and declare `throws false`. The equation checks the entire
frame after the write. Extra writes, extra clauses, a broader frame
or a method returning a reference leave this check partial.

For these setters and for pure zero-argument getters of a field, a copied
value, an lvalue reference to a direct field or a scalar constant, a single
`requires ready(self)` may replace `requires true`. A reference getter
must return the named field itself. The equation covers the field in
the live receiver's frame. It gives no guarantee about later uses of
the reference. The predicate name can vary. The contract must declare
that exact predicate with `//@ antt ready(self) -> bool`. The equation
holds for all input frames under the recorded premises. The report records
`caller_precondition` and the evidence retains the caller's obligation
to establish it. This check grants no proof of the predicate and no
credit for callers or executable preservation.

#### Checking a production nullable field getter

`contracts projection` checks one pure, const C++ method that returns an
unsigned bitfield from a nonempty `std::unique_ptr` and an enum constant
when it is empty. Build the actual CMake target with Clang and keep the
object, unstripped executable and compilation database together. Run from
the same build environment with the original source and build paths.

```sh
contracts --root /source --container never projection --profile c++23-dev \
  --database /build/compile_commands.json --image /build/tests/unit/websocket_test \
  --spec /source/contracts/opcode-projection.json
```

The JSON rule supplies `target_id`, `relation` (the sidecar predicate on
`self, result`), `pointer`, `pointee` (qualified record name), `field`,
`width` and `absent` (the numeric enum value). Review that interpretation
independently of the code. The checker binds both branches to the same
declarations in the live AST. The two kernels check the final state for all
pointer-presence and field values. Separate checks compare the lowered
access with the record layout, LLVM control flow and complete x86-64
instructions. A fresh compilation must reproduce the build object byte
for byte. The function must match its file-backed executable mapping.

This recognizes a narrow optimized Linux x86-64 form for two-byte records
and the libstdc++ pointer layout. Other instruction forms, including debug
sanitizer paths, fail closed. The conditional result covers that symbol
in that image under the reported assumptions. It gives no full proof
cache credit. Other callers, other builds and startup remain separate.

#### Checking scalar field reads and writes together

The same command accepts a JSON object with a `methods` array. Each entry
contains a `target_id` from the sidecar and a `field` such as `count`. Select
1 to 128 distinct methods on one class in one translation unit.
The verifier determines the operation from the signature and checks the body.

A getter must be pure, take no arguments and return the named field directly.
The four contract clauses must require `true`, ensure `result == self.count`
for that field, throw `false` and modify `nothing`.

A read may instead require a named Boolean predicate of the receiver.
For `//@ antt owned(self) -> bool` and `//@ requires owned(self)`, include
`"guard": "owned"` in that method's JSON entry. The name, signature and
entire precondition must match. The verifier proves the read for every
initialized field value and records the predicate as a caller obligation.
Satisfiability and compliance by individual callers remain separate.
A setter cannot use this option.

An out-of-line setter must return `void` and assign its only by-value
parameter directly to the field. For `count = x`, the four clauses must
require `true`, ensure `self.count == x`, throw `false` and modify only
`self.count`. The proof covers the complete frame with slot 4 updated.
The receiver must be live, writable and exclusively accessible. Extra
statements fail even when the optimizer removes them.

Both forms require an exact type match with the field, an 8-, 16-, 32-
or 64-bit integer or a Boolean stored as 0 or 1. The field must be
naturally aligned. Its offset can be zero. The normalized input holds
the low bits of the field or argument, including for signed values. An inline method
must be visible in the selected translation unit and retained as a symbol.
The verdict covers this symbol only. Each inlined copy in a caller needs
separate evidence. The verifier checks the exact
optimized LLVM load or store, Boolean conversion when applicable, object
instructions and linked symbol bytes. A mismatch rejects the group. Each element of
`projections` has its own source proof and conditional symbol result.

#### Reading a record or pointer field

For a getter that returns a field by value, set `value_type` to the
qualified C++ result type. Use one space before a pointer star.
The same `guard` option applies. Record copies require an out-of-line
const getter. A pointer load can also use a non-const receiver or an
in-class definition. For a header definition, set `translation_unit`
beside `methods` to the source that emits the symbol. For a virtual
method, the caller must establish that dispatch reaches this body.

```json
{
  "methods": [
    {
      "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
      "field": "address",
      "value_type": "demo::address"
    },
    {
      "target_id": "clang:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
      "field": "filter",
      "value_type": "demo::filter *"
    }
  ]
}
```

Clang checks the getter's resolved type against the same preprocessed
translation unit. This requires a publicly callable getter and a named
type visible at the end of that unit. Each record must be standard layout,
trivially copyable, trivially constructible from a const reference and
trivially destructible, with a unique object representation. The layout
must contain a single unsigned 32- or 64-bit integer, optionally wrapped
in more single-field records, at offset zero without padding. The getter
must copy the field directly. Equality means the unsigned word is identical.
The proof makes no claim about a user-defined comparison operator.

A pointer read returns the initialized 64-bit address. The caller remains
responsible for provenance, lifetime and any use of the pointee. Both
forms require the exact aligned load and return in LLVM, the object and
the linked symbol. A conversion, extra computation or write fails the check.

#### Checking a Boolean getter after inlining

Use the same `contracts projection` command with an `inline_site` rule.
Supply the line and column of the call in the translation unit and the
exact linker names of the callers you want checked. A coroutine can
produce several callers for one source position.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "translation_unit": "src/feature.cc",
  "field": "enabled",
  "inline_site": {"line": 42, "column": 18, "callers": ["inspect"]}
}
```

This rule accepts a direct, pure Boolean field getter defined in its class.
The getter can disappear as a standalone symbol. Clang must emit a byte
load from a positive field offset in each named caller. The optimized LLVM
load and the x86-64 instruction must both identify the bound field read
and the selected call. The instruction must zero-extend to EAX using a
base register and displacement. The verifier rejects ambiguous matches.

The original object must match a fresh build. The verifier also builds
with `-gline-tables-only` and rejects differences in caller bytes or
relocations before using `llvm-symbolizer`. It checks instruction boundaries
with `llvm-objdump` in the object and image. It compares the entire caller
outside supported relocation operands, allowing a register-preserving TLS
load relaxation. The selected instruction must be relocation-free and
identical in the executable mapping. The report records both tool identities.

Each address theorem instantiates the field slot from the decoded register
and offset. The caller must reach the instruction with that register pointing
at the live receiver and the field holding a stable canonical Boolean byte.
This check assumes the compiler locations and the interpretation of the
instructions. It leaves control flow, relocation values, dispatch, other
copies and subsequent uses of the result open.

The result has `kind: inline-field-read`, `site_outcome: conditional` and
`symbol_outcome: unproved`. Keep these reports separate from the production
projection plan. The verifier rejects site results as whole-symbol evidence
in both fresh and restored builds.

#### Checking a conditional call after inlining

If the optimizer folds the getter into a comparison, add a
`fallthrough_call` to `inline_site`. In this example, `choose` calls
`selected` on the same receiver when the getter returns true.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "translation_unit": "src/feature.cc",
  "field": "enabled",
  "inline_site": {
    "line": 13,
    "column": 10,
    "callers": ["choose"],
    "fallthrough_call": {"when": true, "symbol": "selected"}
  }
}
```

The optimized LLVM byte load must feed a Boolean truncation and a direct
conditional branch. The selected successor must start with a call or
invoke of the named function. The sole argument is the receiver pointer,
optionally preceded by a hidden result pointer. The caller and callee
must be defined in the selected object.

The branch and comparison may carry only the caller location in the line
tables. The LLVM read and truncation must still carry the nested getter
location. The machine code must compare the field with 0 or 1, then
immediately use JE or JNE to skip a direct call. The verifier checks the
jump boundary, the receiver register through straight-line setup, the call
relocation and its linked destination. The address and decision theorems
cover each selected copy and both canonical field values.

The result has `kind: inline-field-branch`. Like the load check, it requires
a live receiver at the selected instruction. It assumes a valid stack and
the System V calling convention. It establishes which edge reaches this
call instruction. The callee body, later control flow, other copies and
whole-symbol coverage remain open.

#### Checking a constant pointer return

Use `pointer_return` to check a complete zero-argument method that
returns `nullptr` or a single string literal. For example, a method
whose body is `return "waiting";` can use this rule.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "pointer_return": {"literal": "waiting"}
}
```

For `return nullptr;` use `"pointer_return": "null"`. If the definition
is in a header, also specify `translation_unit` with the path of the
source file that emits the method. The contract must be pure, require
`true`, modify nothing, forbid exceptions and ensure `result != nullptr`
for a literal or `result == nullptr` for a null return.

The checker matches the Clang return expression, optimized LLVM body,
build object and complete linked function. A null return must clear EAX
and return. A string return must load EAX with a nonzero address and
return. The latter requires a fixed-address executable, a single
absolute 32-bit relocation and the same immutable bytes, including the
terminating zero, in the object and the read-only linked mapping.
The literal must match Clang's quoted spelling and contain at most
4,096 bytes with no embedded zero.

The source theorem checks pointer presence. The production bridge checks
the zero-extended return address and its nullness. Rattle checks the
numeric result. The claim assumes entry into the selected implementation
under the System V ABI with unchanged code and data. It leaves virtual
dispatch, inline copies and subsequent uses of the pointer open.

#### Checking a conditional string selection

Use `string_choice` when an inlined Boolean getter selects a pointer to
one of two distinct string literals. For example, this rule describes
`return p->active() ? "enabled" : "disabled"` in `choose`.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "translation_unit": "src/feature.cc",
  "field": "flag",
  "inline_site": {
    "line": 10,
    "column": 13,
    "callers": ["choose"],
    "string_choice": {
      "expression_column": 10,
      "when_true": "enabled",
      "when_false": "disabled"
    }
  }
}
```

Use the column of the getter name for `column` and the start of the
conditional expression for `expression_column`. Both are one-based and
on the same line. Choose one operation per site. A `fallthrough_call`
cannot accompany a `string_choice`.

The verifier checks the optimized LLVM load, Boolean conversion, pointer
selection and both constant arrays. It accepts fixed-address x86-64
executables where two immediate pointer loads surround a field comparison
and a register CMOVE or CMOVNE selects the result. Both relocations must
refer to immutable object strings. Each mapped range must be read-only
and contain the expected UTF-8 bytes followed by a zero. Empty strings
are valid. Embedded zeros and strings longer than 4096 bytes are rejected.

The `inline-string-choice` result assumes execution reaches the first
pointer load with a live receiver, a stable Boolean field and unchanged
mapped data and code. Both kernels check the result address for each
field value in each caller. The claim ends at the conditional move.
It leaves subsequent uses of the pointer and whole-function behavior open.

#### Checking a compound condition

Use `and_pointer_or` for a condition of the form
`if (active() && (p || alt))`. Here the getter reads `flag` and the second
Boolean field `alt` belongs to the same object. The following example
checks a member function `demo::view::run(void*)` on x86-64.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "translation_unit": "include/view.cc",
  "field": "flag",
  "inline_site": {
    "line": 12,
    "column": 7,
    "callers": ["_ZN4demo4view3runEPv"],
    "and_pointer_or": {
      "or_field": "alt",
      "and_column": 16,
      "pointer_column": 20,
      "or_column": 22,
      "when_true": [13, 5],
      "when_false": [15, 7]
    }
  }
}
```

Give one-based columns for the getter, `&&`, the pointer expression and
`||` on the same line. Each exit specifies a line and column in the
caller. Both false paths must reach the specified false location. The
true paths must converge at one instruction. A single register address
calculation without a source line may precede the true location.

The checker binds the two fields to Clang declarations and offsets,
checks the optimized LLVM branches and verifies the comparisons, pointer
test and three forward jumps in the object and executable. Both kernels
check the field addresses and all eight decisions for canonical Boolean
inputs. The `inline-pointer-guard` result assumes a live receiver, stable
fields, unchanged code and a register that represents the source pointer
at the first comparison. It leaves the origin of that pointer and the
behavior of successor blocks open. It contributes no whole-symbol proof.

#### Checking a Boolean return or a method defined in a header

For a pure method defined inside a class, select a single Boolean literal
with the JSON rule below. Replace the example ID with the ID in the sidecar.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "constant": true,
  "translation_unit": "src/feature.cc"
}
```

The method must take no arguments. The body must consist of a single
`return true;` or `return false;` matching the rule. The contract must ensure
`result == true` or `result == false` as selected, throw `false` and modify
`nothing`. Use `requires true` for an unrestricted method. For one or more
receiver preconditions, supply their names in order, for example
`"guards": ["owned", "ready"]`. Declare each as a Boolean predicate on
`self` and write a separate `requires` clause for each in the same order.
The verifier records every condition as a caller obligation. Repeating
a condition or omitting one from the rule fails the check.
A return that becomes constant only
after optimization fails the source check. The checker binds the receiver
and method to the full Itanium symbol and checks the LLVM Boolean return,
the System V return in AL and the complete object and linked bodies.
The two kernels check the resulting frame for arbitrary inputs. Rattle
checks a separate function that returns the selected byte.

For either a literal rule or a `methods` group, set `translation_unit` to
the repository-relative source file whose compile command emitted the
symbol. Omit it when the method is defined in that source file. If the
definition is in a header, the compile command must include that header
in its dependency list. The verifier binds both file digests and checks
the include closure again on replay. Direct reads can use a const field.

For virtual functions this check covers entry to the named implementation.
The caller still needs to establish which override runs. Adjustment thunks,
devirtualized calls and copies inlined into callers require separate checks.

A scalar read can also select an in-class implementation in an anonymous
namespace. Its definition must be in the producing translation unit.
The verifier matches the complete local method name and checks internal
LLVM linkage. It requires a local function in both the object and linked
image, with a unique matching file marker in the linked symbol table.
Duplicate local names, missing file markers and duplicate file basenames
leave the implementation unproved. The result relies on the file marker
accurately identifying the translation unit.

For a class defined inside a function, set `"function_local": true` next
to the `methods` array. Use a qualified selector such as
`demo::make::view::count() const` for a getter on the local class
`view` in `demo::make()`. Clang may report only `view` in the layout
and receiver type. The verifier requires the full Itanium symbol for
the enclosing function, record and getter as well as the file checks
above. This rule covers direct scalar reads in a named local class
inside an ordinary zero-argument function. It excludes writes, record
copies, overloads with arguments and ambiguous class layouts.

#### Checking a widened integer in an embedded struct

For a const in-class getter that returns an embedded `unsigned int`
as `unsigned long` or `unsigned long long`, give the two field names
in the scalar rule, for example `"field": "options.limit"`. The exact
postcondition is `result == self.options.limit`. A named receiver
requirement uses the same `guard` field as a direct read.

The verifier checks the two member expressions and the implicit
conversion. It adds the offsets from the two Clang layouts and checks
the bounds and alignment at both levels. The optimized LLVM function
must zero-extend the loaded 32 bits. The linked x86-64 function must
load the same word into EAX, which clears the upper half of RAX, and
return. This rule requires a live receiver and an initialized subobject.
It excludes unions, bitfields, volatile reads and signed conversions.

#### Checking a reference to a direct field

For a method such as `const info& selected() const { return second; }`,
name the direct subobject and the translation unit that emits the method.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "reference": "second",
  "translation_unit": "src/view.cc"
}
```

The pure definition must have no parameters, ensure
`result == self.second`, throw `false` and modify `nothing`. It must
require `true` or carry the exact named predicate supplied through
`"guard": "ready"` for a requirement such as `ready(self)`. The caller
must establish that predicate. Here equality
means the returned reference identifies the same subobject. The verifier
does not invoke a user-defined equality operator. It checks the field
declaration, its size and alignment, and the byte displacement within
the receiver. It rejects conversions, reference members, temporaries and
loads of the field value.

For an out-of-line const method returning `const void *`, use
`"reference": "first"` together with `"union_address": true` when the
body returns `&first` from a direct anonymous union. The postcondition
must be `result == &self.first`. The verifier checks the built-in
address operation, the implicit conversion to `const void *`, both
field declarations and the layout of the union within the receiver.
The selected member must start at offset zero within the union. The
LLVM body and linked instructions must return the computed address
without reading the storage. The caller must supply live aligned
storage and a receiver for which forming this address is valid. Any
later read needs a separate proof of lifetime and active membership.

The sanitized Debug rule covers an unpacked receiver aligned to four
bytes with an initial integer of at most four bytes followed by union
storage represented by a 32-bit integer or an array of these integers.
It matches the typed LLVM field calculation, the complete receiver
check, both spill slots, the handler relocation and the four-byte
addition. The caller must provide a valid return address and 24 private
writable stack bytes below it. Only a valid receiver takes the path that
skips the sanitizer call.

A const reference getter defined on a class inside a zero-argument
function can use `"function_local": true` in the reference rule. The
same symbol and file requirements as for local scalar getters apply.
The method must return a direct subobject at a positive displacement.
The verifier checks the internal linkage, exact address calculation and
identity of the linked file. The guard and local class options apply
only to method receivers.

For a namespace function such as
`const info& select(const view& item) noexcept { return item.second; }`,
supply the parameter name as well.

```json
{
  "target_id": "clang:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
  "reference": "second",
  "parameter": "item"
}
```

This form requires exactly one named lvalue reference to a record and
the postcondition `result == item.second`. The result and argument must
agree on const qualification. Each overload needs its own target ID.
The verifier checks the argument declaration, the direct field expression,
the full linker name and the field type in the receiver layout. The first
System V argument supplies the receiver address. The caller must keep the
argument and its selected field alive while using the returned reference.

The source theorem puts the field address in the return slot while
preserving the modeled frame. The bridge relates it to the receiver
address plus the layout displacement. LLVM must return the matching
pointer. The complete x86-64 body must copy RDI to RAX at offset zero
or compute the address with LEA, then return. Rattle checks the same
addition on 64-bit words. The receiver and subobject must be live,
aligned and contained in a non-wrapping address range. Callers remain
responsible for dispatch and the lifetime of the returned reference.

#### Checking an unsigned constant return

For a parameterless namespace function, in-class static `constexpr`
method or in-class instance method, specify the literal and the
translation unit that emitted it. Static methods and namespace
`constexpr` functions require a Debug build. Ordinary namespace
functions and instance methods can also use an optimized build.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "unsigned_constant": 17,
  "translation_unit": "src/wire.cc"
}
```

The supported literal is an `int` from 0 through 255 converted to
`unsigned short`, `unsigned int`, `unsigned long` or `unsigned long long`.
The postcondition must be exactly `result == 17` for this example, with
`pure`, `requires true`, `throws false` and `modifies nothing`. The verifier
checks the cast and result type, the LLVM integer width, and every byte
of the selected object and linked function. A write to AX determines the
16-bit result. A write to EAX also clears the high 32 bits of RAX.

For an instance method, add the fully qualified `receiver` to the
specification. When the method has named preconditions, replace
`requires true` with their declarations and requirements and list the
names in order in `guards`. For example, a method of `wire::channel`
with `requires ready(self)` uses `"receiver": "wire::channel"` and
`"guards": ["ready"]`. Each requirement stays a caller obligation.
The proof covers entry to that exact implementation. The caller
must establish the dispatch target and a live aligned receiver.

Rattle checks the byte value shared by the source and the machine result.
In Debug both kernels check that stack operations restore the saved
frame pointer and preserve the return address. Static and namespace
functions require eight bytes of private stack below the entry stack
pointer. For a Debug instance method, the verifier checks the receiver
spills and the sanitizer branch. The receiver premise requires 40 bytes
of private stack and eight-byte alignment of the receiver. The proof
covers the path that skips the sanitizer handler. The supported
optimized functions have no frame. For example, `xor eax, eax` followed
by `ret` returns zero with all 64 bits of RAX cleared. The verifier
checks the exact instructions for the selected entry and requires a
stable return address in both cases. Inlined copies and other instruction
sequences need separate checks.

#### Checking an empty implementation

For an in-class `void` method with no arguments and an empty body,
list the direct fields its contract preserves.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "preserves": ["first", "second"],
  "translation_unit": "src/feature.cc"
}
```

The method must require `true`, throw `false`, modify `nothing` and ensure
`self.first == old(self.first) && self.second == old(self.second)` in the
listed order. Each name must bind to a distinct direct field. Its model
value must be initialized and stable during the call. The verifier requires
an empty source body, a single LLVM return and exactly one x86-64 `ret` in
the object and linked image. Redundant writes eliminated by optimization
fail the source check.

The kernels check that the entire frame and each arbitrary slot are unchanged.
Rattle checks identity on a normalized word of that frame. The proof assumes
a valid call and return to this implementation. It does not establish which
override a caller selects or whether a scheduler runs the callback.

For an empty method that preserves a required state predicate, list the
exact caller conditions in sidecar order.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "preserves": ["count"],
  "entry_conditions": ["valid(self)", "external()"]
}
```

Declare each condition as a Boolean predicate in the target block. The
first takes `self` and must also be the first postcondition. Any additional
conditions take no arguments and remain caller obligations. The second
postcondition must preserve the listed fields. The method may permit
writes to `self` and an optional reference parameter. The checker requires
an empty body and verifies that the selected implementation writes neither.

The executable check covers in-class parameterless methods and supported
out-of-line methods with zero parameters or one mutable record reference.
It checks the complete mangled symbol and the LLVM argument attributes
against the record layouts. Both kernels check that any observation of the
modeled frame is unchanged. The invariant must depend only on that stable
state. Its truth at entry, argument lifetimes and dispatch remain assumptions.

For a namespace function or an in-class static method with an empty
body, use `preserves_arguments`. List every parameter in declaration
order. An unnamed parameter at position zero is `arg0`.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "preserves_arguments": ["arg0", "to"],
  "translation_unit": "src/queue.cc"
}
```

For example, `static void move(item*, item* to) {}` must ensure
`arg0 == old(arg0) && to == old(to)`, require `true`, throw `false`
and modify `nothing`. The verifier accepts up to six pointers or lvalue
references to named records with simple qualified names. It matches
the full Itanium symbol, the selected Clang definition, LLVM parameters
and the complete return instruction in both binaries. Pass-by-value
objects, templates and unknown calling conventions stay unproved.

In Debug mode, the supported Clang build uses `-g` with address, undefined
behavior and vptr sanitizers enabled. The checker accepts an empty static
method with one or two unnamed record pointers, or an empty free function
with one named record reference. It checks every LLVM instruction and
requires the exact x86-64 prologue, argument stores, frame restoration and
return. Any runtime call or access through an argument fails the check.

The caller supplies a valid return slot and 24 bytes of writable private
stack below the entry stack pointer, disjoint from caller-visible storage.
The proof checks recovery of the saved frame pointer and the original
return address. Private stack contents may change. For compressed DWARF
relocations, the ELF reader validates the zlib stream and bounds each
patch against the actual uncompressed length.

The frame models the parameter values and live referents at entry.
Preservation assumes stable values and reflexive equality. Callers must
establish valid arguments, lifetimes and entry into this implementation.
The check excludes argument evaluation, other definitions selected by
different flags and inlined copies.

#### Checking a sanitized field load in Debug

A `methods` array can select inline getters that return unsigned
64-bit fields from an eight-byte-aligned record of 64-bit words.
Choose a translation unit that emits each getter. Each method needs
a separate source contract. The checker compares the declared layout,
LLVM field index and byte offset, including the special case at offset
zero. Nonzero offsets must fit a positive signed byte.

The caller provides a live aligned receiver, initialized field, valid
return address and 40 bytes of private writable stack. The field address
must fit without wrapping. The AddressSanitizer shadow byte at
`(address >> 3) + 0x7fff8000` must be readable and remain zero.
Inspect `backend.shadow_guard` for the diagnostic descriptor and both
handler addresses. The verifier checks both branches, the saved field
address, load and return. The proof covers the path that skips both
handlers. It assumes the shadow mapping and excludes invalid accesses.

#### Checking a call to a C network conversion in Debug

For an unsigned 16-bit or 32-bit inline wrapper, supply the matching
`byte_reverse` decision and a separate projection specification.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "translation_unit": "src/socket.cc",
  "byte_reverse": 16,
  "callee": "htons"
}
```

Use `htons` or `ntohs` for 16 bits and `htonl` or `ntohl` for 32.
The wrapper must forward its only argument and return the result
unchanged. The verifier checks the Clang declaration reference, LLVM
call, object relocation, linked call and PLT jump. The dynamic relocation
must name the same undefined global function. Inspect `backend.import`
for the jump stub and slot. These checks assume the loader has resolved
the slot to the specified standard C function without interposition.

The bridge checks the private stack slots and every output byte index.
Rattle checks the normalized index calculation. The C implementation,
loader behavior and caller-supplied stack remain premises. Optimized
helpers with inlined shifts require separate executable evidence.

#### Checking a sanitized receiver in Debug

For a Boolean literal, an inline null pointer return, a short string
literal or an empty method, the checker recognizes one Clang UBSan
receiver check. Boolean literals support both equality and the equivalent
`result` or `!result` postcondition. For a parameterless inline method,
list all fields in `preserves` in clause order. A method with an entry
invariant may also take one record reference when defined out of line.

The LLVM and x86-64 sequences check a nonzero receiver address. The
alignment mask must match the record layout. The usual mask is 7.
A parameterless empty inline method on a 16-byte aligned record uses 15.
The checker verifies the conditional jump, both sanitizer relocations, the
linked writable descriptor mapping and the direct call target
`__ubsan_handle_type_mismatch_v1`. The report records the offsets and
resolved addresses under `backend.receiver_guard`.

For a string, Clang also emits an absolute 64-bit relocation. The checker
matches the LLVM constant, its NUL terminator and ASan padding against
the object section and one read-only mapping in the executable. The rule
accepts strings of at most 31 bytes without embedded NULs. It checks the
full MOVABS immediate and requires it to fit the 32-bit address model.
The proof covers the address and nullness. It assumes the loaded mapping
is stable and leaves dereferences and pointer provenance to callers.

The caller supplies a live receiver aligned as specified by the record
and private writable stack below a valid return address. Check the
premises for the required stack size (24 or 40 bytes). The bridge checks
the branch decision and preservation of the saved base and return address.
The result applies only on the path that skips the call. It makes no claim
about invalid receivers, descriptor contents or sanitizer runtime behavior.

#### Checking a two-field Boolean predicate

Use a truth table to check an in-class method that reads two direct Boolean
fields. For example, `!(self.required && !self.present)` is false only when
`required` is true and `present` is false.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "fields": ["required", "present"],
  "truth_table": [true, true, false, true],
  "translation_unit": "src/feature.cc"
}
```

List the fields in order of first use. List the results for 00, 01, 10
and 11, with the first field on the left. Both fields must hold stable
canonical bytes throughout the call, even when C++ short-circuits a read.
The selected method must be pure, take no arguments and have the exact
Boolean equation in its postcondition. The verifier checks the equation
over an arbitrary frame and proves each of the four cases in both kernels.
It also evaluates the optimized LLVM instructions and the x86-64 return
sequence independently. It accepts two direct loads, Boolean logic and
selection in the supported straight-line forms. Each read must use the
field offset from Clang. The object and linked implementation must agree
byte for byte. The normalized Rattle function returns the table entry for
the two field values. The caller still has to establish the dispatch target.

#### Including a linked method in the six-profile gate

Run the following in the pinned container with the production checkout
mounted read-only. Supply a trusted local plan, a fresh Bazel workspace
and a separate writable Bazel root with its repository downloads available.
Each request identifies one profile and one linked image.

```json
{
  "workspace": "/out/backend/example",
  "bazel_root": "/out/backend/scratch",
  "requests": [{
    "profile": "c++23-dev",
    "spec": "contracts/opcode-projection.json",
    "database": "/build/c++23-dev/compile_commands.json",
    "image": "/build/c++23-dev/tests/unit/websocket_test"
  }]
}
```

```sh
contracts --root /source --container never cpp verify --workers 4 \
  --output /out/verify --projection-plan /out/plan.json --json
```

The `--workers` limit also applies when building production proofs.
One worker runs the backend in plan order in the shared Bazel workspace.
The remaining workers can check independent compilations concurrently.
Use `--workers 1` to run both stages serially. The verifier waits for
outstanding compiler checks on error and saves a snapshot only after
every request passes.

Within one plan, requests can share a rebuilt object, LLVM IR and record
layouts. The compiler, build arguments, compilation database, profile,
source, preprocessed output, dependencies and original object must match.
The verifier retains up to 16 recent compilations within a 512 MiB budget.
Active workers keep their inputs until they finish. No compiler output
from this cache crosses builds.

Each request repeats the preprocessing, AST and linked checks above. For a nullable
getter the verifier proves both branches of the translation to a function
of pointer presence and field value. For scalar methods it proves a
separate translation per method to the identity function on unsigned
64-bit inputs. A read returns that value. A write stores it at the checked
offset and preserves the rest of the frame. The Rattle proof covers the
value mapping. The frame claim relies on the source theorem and the exact
single-store check. One Rattle build checks the mapping for the group.
Its input includes the digest of the ordered source and translation proofs.
Replay checks each method at its own position, including its rule, proof,
retained files and build action. Within one pass, independent rules can
share a preprocessor run when the source root, translation unit, working
directory and ordered compiler options match. Every report must agree
with both the expanded text and dependency hashes. For a batch the verifier
checks the tools, build inputs and headers again before finishing. These
measurements expire at the end of the pass. Snapshot checks and live
replay apply the same worker limit to independent preprocessor runs.
They reject conflicting digests for one invocation before launching it
and compare shared headers across workers before returning. Keep the source, include
search paths and build tree stable throughout verification.
The C++ instruction checks relate the loaded symbol to the same function
under explicit ABI, layout, input and environment assumptions. Rattle
does not compile the C++ executable. Only the composed evidence qualifies
for a conditional verdict on that profile and target.

Inspect `production_projections` for the evidence and retained project
directories. Keep the checked files available throughout both passes.
Omit the plan to skip this step. The ordinary coverage and cache thresholds
apply in either case.

#### Reusing production evidence in another process

Save `projection_snapshot_sha256` separately from the working directory
after reviewing the run. Keep the same checkout, plan, verifier, builds
and generated projects. Pass the trusted digest on the next invocation.

```sh
contracts --root /source --container never cpp verify --workers 4 \
  --output /out/verify --projection-plan /out/plan.json \
  --reuse-projections-sha256 "$TRUSTED_PROJECTION_DIGEST" \
  --reuse-scoped-sha256 "$TRUSTED_SCOPED_DIGEST" --json
```

Either digest may be omitted to repeat its corresponding checks. A stale
pin, modified theorem, changed input or different plan fails the request.
The verifier checks the production snapshot before using any paths or
arguments from it. Never read a digest from an untrusted cache.

`restored_projections` counts the retained builds that passed these checks.
`projection_preparation_ms` includes initial build or restoration time.
The clean pass still starts with an empty proof store. The warm pass only
credits a hit when the stored verdict passes replay and reconciliation.

#### Checking a byte getter through code generation

The optional `getter-backend` command builds a Rattle model and an
isolated C++ probe for a pure unsigned-byte bitfield getter in a
two-byte record. The supported builds are C++23 and C++26 development
and release. Debug builds add sanitizer calls and shadow-memory checks
outside this instruction model. They remain enabled for source checks
and the main pilot matrix. Use the pinned image, a fresh output directory and
a writable Bazel output root. Prime the Bazel repository downloads
before an offline run. The lockfile ships with the verifier. This
separate experiment can use several GiB of build storage. Use the report
from `cpp verify --output /out/verify` on the same checkout.

```sh
target=$(jq -er '[.member_reports["c++23-dev"].evidence.targets[]
  | select(.name == "seastar::experimental::websocket::frame_header::get_fin")
  | .target_id] | if length == 1 then .[0] else error("expected one getter") end' \
  /out/verify/cpp-full-verification-report.json)
contracts --root /source --container never cpp getter-backend \
  --profile c++23-dev \
  --target "$target" \
  --output /out/getter --bazel-root /out/bazel
```

This selects `frame_header::get_fin`. The verifier reconstructs the exact
kernel input from the live member equations. The Rattle function receives
the extracted byte. Its specification requires the same value on return,
and its closed entry uses 1. The build checks the verdict action, retains
the theorem and compares the published binary with the verdict bytes.

The C++ probe calls the actual getter. The checker compares the Clang
layout, LLVM and x86-64 return values for all 65,536 possible inputs and
checks the linked instruction bytes. The probe entry expects an object
reference under the System V ABI. Do not run the PIE as a standalone
program. Inspect `getter.json` for the selected target, input bindings,
action graph, artifact hashes and assumptions. Neither whole-program
preservation nor other callers are covered. This experiment provides
no full-contract cache credit.

#### Checking two-byte record methods

`contracts_exec::bitfield::compile_record_methods` accepts the header,
record and method names, a finite accepted set, and a length calculation.
A flag contributes a fixed number of bytes and two distinguished tag
values can each select an additional size. The generic checker compares
all 65,536 words with the decoded LLVM and machine operations. It also
checks the linked bytes and rejects unsupported operations or branches.

The Seastar adapter selects the WebSocket opcode and header length
methods in the four optimized profiles. Their results are in
`frame_header_method_checks`. These checks apply to the generated
callable probes. Use the production plan for evidence about a particular
CMake executable.

#### Instrumented bitfield checks in the executable matrix

`bitfield_getter_checks` covers seven two-byte record projections in
each profile. Both debug profiles retain AddressSanitizer and undefined
behavior checks. Their PIE includes the compiler runtime. The checker
matches the wrapper call, getter, null check, two shadow reads and
relative calls to the diagnostic functions in the linked image. It
compares the guard conditions for eight offsets and all 256 byte
encodings and checks each field against all 65,536 input words.

The result assumes initialized, addressable storage, accurate sanitizer
metadata and normal System V entry. Runtime initialization and handler
behavior are outside the claim. This checks the getter probe in each
profile. Whole-library preservation still needs independent evidence.

#### Source coverage by subsystem

Source report schema 4 groups the full verdicts in `subsystem_coverage`
by profile and then by subsystem. Both replay bundles must match the
original scan on profile, target ID, source path, sidecar path and digest,
qualified name and readiness. The verifier rejects extra, repeated or
missing rows even if both bundles have the same omission.

```bash
jq '.subsystem_coverage["c++23-dev"].core' cpp-full-verification-report.json
```

Each target appears once in `verdict_counts` and once in `evidence_coverage`.
The latter groups validated scoped facts. Find the same breakdown in
`scoped_obligations.evidence_coverage` and in the generic replay command.

```sh
contracts replay path/to/bundle --strict --format json | jq .evidence_coverage
```

| Group | Meaning |
| --- | --- |
| `no_scoped_evidence` | The row has no scoped receipt. Other checks may exist. |
| `declaration_only` | The compiler checked a declaration restriction. No executable credit follows. |
| `partial` | Narrow checks such as ownership, member equations or progress. |
| `source_only` | The source contract has evidence. Executable preservation is missing. |
| `preservation_only` | Preservation has evidence. The source contract is missing. |
| `source_and_preservation` | Both facts are present. Consult the verdict for the result under the recorded assumptions. |

The individual counts in `scoped_checks` can overlap. Replay checks the
binding of each receipt. A successful replay alone cannot establish a
production proof or turn a conditional verdict into an unconditional one.

#### Deleted exception overload

The source report includes `deleted_overload_checks`. In each profile
the pinned compiler must accept `return_exception_ptr(p)` and diagnose the
call to `return_exception(p)` as deleted at the reviewed declaration for
`std::exception_ptr p`. A changed binding or an unrelated diagnostic fails
the check. The review covers the header, the selected contract block,
the sidecar preamble and all type declarations. Editing an unrelated
target leaves this review intact. Both replay bundles still bind the
complete sidecar digest, so any edit invalidates stale evidence.

This overload has no executable body. Its false precondition would make
any postcondition vacuous. The check establishes the call restriction only.
It leaves all target rows in the inventory, gives no executable credit and
makes no progress claim. Even callable functions can require progress
premises. For example, a callback that never returns can prevent a gate
from draining.

#### Alignment return values

The generic pilot receipt (schema 2) checks artifact integrity, HALO and
progress policy. A valid receipt leaves `executable_outcome` unproved.
The following additional check runs in the accepted toolchain image.

```bash
set -eu
export ANTT_BIN=/usr/local/bin/antt ANTT_CORE_BIN=/usr/local/bin/antt-core
for profile in c++{23,26}-{dev,debug,release}; do
  contracts --root /source --container never cpp align-values \
    --profile "$profile" --output "/out/$profile" --json > "/out/align-$profile.json"
done
```

The checker matches the reviewed header and harness, complete LLVM definitions
and relocation-free x86-64 object bodies for the two unsigned 64-bit helpers.
In dev and debug it checks the template bodies. In release it checks the
inlined wrappers. When linking is enabled, `evidence.linked_image` records
the digest and both symbol locations. Each body must also match the bytes
at its file offset in a single executable, read-only segment. With
`--no-link-pie` in the matrix this field is null. The file check leaves
loading, symbol interposition and call routing open. The trusted translation maps these instruction sequences
to unsigned arithmetic. Both AnTT kernels check the mask and wrapping-add
identities for every return bit, including when alignment is zero. This is
correspondence to the C++ expression. It does not establish alignment bounds,
pointer behavior, stack safety, loading or general template correctness.
The pilot optimization levels are independent of the Seastar CMake builds.

#### Gate accounting and finite drain

Run inside the accepted toolchain image with the Seastar checkout at `/source` and a writable output directory at `/out`.

```bash
set -eu
export ANTT_BIN=/usr/local/bin/antt ANTT_CORE_BIN=/usr/local/bin/antt-core
for profile in c++{23,26}-{dev,debug,release}; do
  contracts --root /source --container never cpp gate-methods \
    --profile "$profile" --json > "/out/$profile.json"
  contracts --root /source --container never cpp gate-methods \
    --profile "$profile" --replay "/out/$profile.json"
done
```

The checker uses the reviewed `gate.hh`, `future.hh` and adjacent sidecars from Seastar
`cf526c151ff71c1bd3d4cdc623c03359ca00ce62`. It compiles an isolated include
with the CMake header probe's target, language, macros and mode flags.
The restricted Clang translation recognizes reads, the entry branch,
unsigned count updates, the close assertion and the promise call sites.
The lifetime interpreter checks the generated program against the method
theorems through `drain_all` in `GateMethods.antt`. Unknown operations and
changes to the reviewed header or selected contracts stop the check.
The report binds the programs, dependency digest, profile, tool identities,
contracts and assumptions to the AnTT input. Replay regenerates the report
from the checkout and compares every field.

The holder translation matches the selected Clang trees against reviewed
operations in the pinned headers. It checks the returned, released and
acquired resource identities for null, equal and distinct gates, including
self-assignment. It assumes that debug hooks preserve ownership. A closed
gate prevents new admission but permits copying an existing holder.

The finalizer checks distinguish returning the original result from
calling the nested-exception handler. The [resource protocol](verification/protocol.md)
tracks registration ownership across success, failure and cancellation
reported as a failed future. Dispatch, eventual callback settlement and
the behavior of the external primitives are explicit premises. Abrupt
process termination remains outside this model.

The result is conditional on exclusive owner-shard access, the documented
capacity and balanced-release preconditions, and the optional and promise
operations listed in the report. After close with `n` registrations, exactly
`n` matching releases make the drain handle ready. Eventual release, the
underlying promise implementation, other callers, other translation units
and compiled machine code remain outside this result. These receipts cannot
satisfy the whole-library gate on their own.

---

## `xtask` CI & Toolchain Automation Reference

Run from the repository root via `cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- <SUBCOMMAND>`:

### `xtask ci <source|proof|rust|all>`

```bash
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  ci <source|proof|rust|all> \
  [--root <DIR>] [--output <DIR>] \
  [--proof-selection <bounded|cli-positive|closed-calls|cli-violation|source-freshness|codegen|tool-freshness|preservation-exceptional>] \
  [--image <REF@sha256:...>] [--container-runtime <auto|docker|podman>] \
  [--require-real-tools] [--offline] [--dry-run]
```

Orchestrates native Rust host and pinned-container CI lanes and writes a deterministic canonical JSON report to `<output>/ci-report.json` (default: `build/ci/<lane>/ci-report.json`). Rejects mutable image tags, symlinks, path traversal, and any `--allow-axioms`/`--allow-holes` flags fail-closed.

### `xtask proof-resources <host|container> --output <PATH>`

```bash
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  proof-resources <host|container> --output <PATH> [--disk-path <ABS_DIR>] [--min-disk-gib <N>]
```

Inspects Linux `/proc/meminfo`, `/proc/sys/kernel/osrelease`, CPU affinity (`sched_getaffinity`), unified cgroup v2 (`memory.max`, `memory.current`, `memory.peak`, `memory.events`, `cpu.max`), and container storage free space (`statvfs` on Docker `DockerRootDir` or Podman `Store.GraphRoot`).
- Thresholds: `>= 2` effective CPUs; `host` requires `>= 13 GiB` available memory (12 GiB proof + 1 GiB reserve) and `>= 50 GiB` free storage; `container` requires an explicit cgroup `memory.max >= 12 GiB`.
- Exits `0` on pass, `1` on unmet threshold, `2` on symlink/traversal/probe error.

### `xtask toolchain <check|publish|identity|publish-worker|publish-guard|publish-selftest>`

```bash
# Verify lockfile, immutable @sha256 image digest, workflow policy, and optional container/local tool probes
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain check \
  [--lock <PATH>] [--image <REF@sha256:...>] [--manifest-digest <sha256:...>] \
  [--expected-config <sha256:...>] [--revision <40-HEX>] \
  [--strict-accepted] [--probe-local | --probe-container] \
  [--check-workflows <DIR>] [--output <PATH>]

# Plan (--dry-run) or execute (--push) toolchain image build/publication (requires PACKAGE_TOKEN on --push)
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain publish (--dry-run | --push) \
  [--lock <PATH>] [--dockerfile <PATH>] [--destination <REPO>] [--username <USER>] \
  [--revision <40-HEX>] [--archive <TAR_PATH>] [--update-lock <PATH>] [--output <PATH>]

# Print deterministic lockfile + Dockerfile build digest identity
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  toolchain identity [--lock <PATH>] [--dockerfile <PATH>]

# Isolated publication container entrypoints (invoked inside environment/publication/Dockerfile)
/publication/xtask toolchain publish-worker
/publication/xtask toolchain publish-guard [--state <PATH>]
/publication/xtask toolchain publish-selftest
```

### `xtask measure-downstream`

```bash
cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
  measure-downstream --repo <DIR> \
  [--lang <auto|cpp|rust>] [--iterations <N>] \
  [--proof-scope <none|source-contracts|full>] [--contracts-bin <PATH>] \
  [--cache-report <PATH>] [--output <PATH>] [--dry-run]
```

Measures cold and warm downstream C++ or Rust build/test wall-clock latency, per-process Linux `wait4` peak RSS (`ru_maxrss` in KiB), and incremental cache hit/miss telemetry, writing a canonical JSON report atomically.

---

## Related Documents

- [Quickstarts (`v0.1.0`)](quickstart.md)
- [Frozen `v0.1.0` Schema Inventory](schemas-v0.1.md)
- [`contracts.toml` & `boundaries.toml` Manifest Reference](contracts-toml.md)
- [Verification Coverage Metrics](verification-metrics.md)
- [End-to-End User Flows](user-flows.md)

### Checking finite decision tables

Use `contracts decisions --profile NAME` in a C++ project with headers
under `include/`. The probe takes the dialect from `contracts.toml` and
accepts repeated `--define NAME=VALUE` arguments. Run it in the proof image
with Clang and both AnTT kernels available. For Seastar, use
`contracts cpp decisions --profile c++23-dev` for the pinned compiler,
kernel identities and build flags.

A two-part field name such as `read.op` selects the common first field
of the variants of an anonymous union. Clang must report standard layout
for the union and every variant. All variants need the same first field
name and octet type. The checker rejects bit-fields, explicit alignment,
packing and `[[no_unique_address]]` on that field. The caller must
establish that one variant is active and its first field is initialized.

For an inline integer byte reversal, add a rule such as
`{"target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "byte_reverse": 32}`.
The width can be 16, 32 or 64. The input and result must have the same
signed or unsigned type on x86-64 Linux LP64. A pure function with input
`x` requires `true`, modifies nothing and throws no exceptions. Declare
`endian_swap_32_bijection(x, result) -> bool` and use the corresponding
predicate as the sole postcondition. Replace 32 with the selected width.

The source probe follows Clang declaration identities through inline
wrappers. It checks disjoint whole-byte masks and shifts in internal
helpers. A recognized Clang byte-swap intrinsic or a C networking
declaration has an explicit semantics premise. Check `check.path` and
`binding.premises` for the actual boundary. A signed conversion must
preserve the same-width bit pattern. The kernels check each output
byte for arbitrary input bytes and prove that a second application
restores each byte. These rules supply source evidence only and reject
`--check-lowering`.

For an inline specialization that counts leading or trailing zeros,
add a rule of this form to the same array.

```json
{
  "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "zero_count": "leading",
  "argument": "long"
}
```

The argument can be `long`, `long long` or either unsigned type.
The function must be pure, take its argument by value, return
`unsigned long` and be `noexcept`. For an argument named `x` use
`requires x > 0`, `throws false`, `modifies nothing` and
`ensures 0 <= result && result < 63`. Use 64 for unsigned inputs.
The rule requires the x86-64 Linux LP64 target.

Clang must resolve the exact specialization, parameter and builtin.
For positive inputs, the highest set bit determines the leading count
and the lowest set bit determines the trailing count. Both kernels
check each possible position, including subtraction of the sign bit
for signed leading counts. The proof assumes Clang's builtin semantics.
It excludes zero and negative arguments and provides source evidence
only. A rule file with zero counts rejects `--check-lowering`.

For a production Debug build, pass a single rule to `projection --spec`.
Add `"translation_unit": "src/example.cc"` to identify the compilation
database entry that emits the specialization. This path checks the
sanitized x86-64-v3 LLVM definition, relocatable object, linked symbol
and sanitizer calls. It requires the positive argument in RDI, a valid
return address, 40 bytes of private stack and the specified LZCNT and
TZCNT semantics. The bridge checks each set-bit position and the stack
accesses. Rattle checks the return calculation on the corresponding
bit index. The proof covers entry at this symbol. Calls that inline it
and paths that invoke a sanitizer handler remain outside its scope.

To extend a standalone decision to an optimized probe, add
`--check-lowering`. This selects `-O2 -fvisibility=hidden` and requires
a two-byte record, a one-to-seven-bit field, and a supported mask and
unsigned comparison. The verifier checks all neighboring bit patterns,
the LLVM signedness promises, the complete x86-64 function and its linked
PIE mapping. Inspect `linked_probe` for the machine and LLVM predicates
and the source receipt digest. Unsupported instruction shapes fail the
request. An isolated probe earns no production cache credit.

Put an independently reviewed table in `contracts/decisions.json`. For
example, replace the target ID below with the binding of a pure method
whose three-bit tag must be odd.

```json
[
  {
    "authority": "Example wire format, section 1",
    "target_id": "clang:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "field": "tag",
    "bits": 3,
    "accepted": [1, 3, 5, 7]
  }
]
```

Use sorted distinct values within the field width. A reviewer must check
the table against the external specification. Deriving the table from
the implementation would let a shared mistake escape detection.

The current fragment accepts an inline Boolean method on a class in a
named namespace. Its single return expression may read an unsigned byte
or a one-to-eight-bit field of that type. Supported operations include
comparisons, Boolean combinations, conditional expressions, small
nonnegative integer and enum constants, and low-bit masks. The method
must be pure, modify nothing and never throw.

For every field value, both kernels check the result against the table,
the precondition, acceptance of the required result and rejection of its
opposite. Exit 1 reports disagreements in `check.counterexamples`, with
the implementation and both admissible result flags. Invalid bindings,
unsupported code and kernel errors exit 2. Exit 0 is conditional on the
selected definition and live, stable storage.

Seastar verification report version 6 includes `decision_reports` when
the table is present. A disagreement stops verification. The warm pass
rechecks table bytes and preprocessing. The finite decision and source
contract counters overlap. Executable preservation remains separate.
