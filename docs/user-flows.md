# Native Rust `contracts` CLI User Flows

The `contracts` binary (and `cargo contracts`, linked directly to `contracts-cli` with zero Python dependency) provides a single uniform CLI for both C++ and Rust contract verification.

## Exit Codes

| Code | Meaning |
| --- | --- |
| `0` | Pass — validation, audit, diff, or verification succeeded cleanly |
| `1` | Gate failed — policy violation, boundary regression, or verification failure |
| `2` | Tool or integrity error — invalid config, symlink rejection, missing/tampered `terminal_seal`, or unimplemented future-wave command |
| `130` | Interrupted (`SIGINT`) |

## Global Flags

- `--config <PATH>` — Explicit `contracts.toml` path (otherwise discovered upward from `--root`/CWD, refusing symlinks).
- `--root <DIR>` — Repository root directory (defaults to CWD).
- `--output <DIR>` — Output directory override.
- `--format human|table|json|markdown|sarif` — Output format (default: `human`).
- `--container auto|always|never` — Toolchain container delegation mode (default: `auto`).
- `-v` / `--verbose`, `-q` / `--quiet` — Diagnostic verbosity controls.

## Container Delegation (`--container auto|always|never`)

- **`auto` (default)**: Pure-Rust host commands (`init`, `boundaries`, `report`, `doctor`, `backlog`, `lint`, `scaffold`, `bundle`, `replay`, `ci`, `gate`) run natively without containers. Toolchain-dependent commands run natively when already inside a container or when host `clang++`/`antt`/`antt-core` match, and otherwise delegate safely via `podman`/`docker` (`--rm --network none`, `--userns=keep-id` on Podman, never mounting `/`).
- **`always`**: Delegates to the pinned `[toolchain].image` (unless already inside a container); fails closed if no runtime/image is available.
- **`never`**: Always executes natively on the host without invoking `podman` or `docker`.

## User Flows

### 1. Day-0 Rollout (Wave 1 + Waves 2–3)

Initialize a C++ or Rust repository with declarative `contracts.toml`, `contracts/boundaries.toml`, and `.github/workflows/contracts.yml`:

```bash
# C++ repository (CMake)
contracts init --lang cpp --build cmake --name my_cpp_lib

# Rust repository (Cargo)
cargo contracts init --lang rust --build cargo --name my_rust_crate
```

`contracts init` refuses to overwrite existing files unless `--force` is passed, and always refuses symlinks.

### 2. Diagnostics (`contracts doctor`)

Inspect `contracts.toml`, probe host tools (`clang++`, `clang-query`, `rustc`, `cargo`, `antt`, `antt-core`, `podman`, `docker`), and inspect the resolved container execution plan:

```bash
contracts doctor
contracts doctor --check-container
contracts --format json doctor --check-container
```

### 3. Trust & Impossibility Boundaries (`#211`–`#219`)

Validate `contracts/boundaries.toml` (or Seastar's legacy `impossible-and-trusted.json`), audit verification reports, diff base/head registries for weakening/hollowing regressions, or convert legacy JSON into TOML:

```bash
# Validate boundary registry schema, invariants, and on-disk regular non-symlink paths
contracts boundaries validate
contracts boundaries validate --registry contracts/boundaries/impossible-and-trusted.json

# Audit a verification report JSON against the boundary registry (human/json/markdown/sarif)
contracts boundaries audit --report build/contracts/report.json --format sarif

# Fail-closed diff rejecting dropped entries, hollowed sources/patterns/assumptions,
# loosened allowed/forbidden verdicts, or weakened progress_policy
contracts boundaries diff --base base/boundaries.toml --head head/boundaries.toml

# Convert legacy JSON boundary registry into canonical boundaries.toml
contracts boundaries convert \
  --input contracts/boundaries/impossible-and-trusted.json \
  --output contracts/boundaries.toml
```

Verification integrity enforced by `contracts boundaries`:
- Annotation readiness (`ready`/`pending`) is strictly disjoint from proof verdicts (`proved`, `conditional`, `violated`, `unproved`, `unsupported`, `tool-error`, `unexamined`).
- Cataloged non-provable boundaries can NEVER claim unconditional `proved`.
- Safety proofs NEVER discharge progress (`progress.discharged_by_safety` MUST be `false`).
- Unknown/weakening flags (`enforced = false`, `weakened = true`, `active = false`, `required = false`, `waived = true`) fail closed immediately.

### 4. Sealed Run Reporting (`contracts report`)

Render a cryptographically sealed run directory (`build/contracts/runs/<timestamp>-<shortid>/`) in `table`, `markdown`, `json`, or `sarif` (v2.1.0):

```bash
contracts report --run build/contracts/runs/20261228T080000Z-a1b2c3d4 --format table
contracts report --run build/contracts/runs/20261228T080000Z-a1b2c3d4 --format markdown
contracts report --run build/contracts/runs/20261228T080000Z-a1b2c3d4 --format json
contracts report --run build/contracts/runs/20261228T080000Z-a1b2c3d4 --format sarif
```

`contracts report` verifies `run.json`'s `terminal_seal` and every artifact's SHA-256 digest fail-closed: unsealed (`running`), `interrupted`, `tool-error`, symlinked, or tampered runs exit with code `2`.

### 5. Native C++ Sidecar Backlog, Hygiene Linting & Scaffolding (Wave 2, `#293`)

All C++ sidecar operations run natively in Rust (`contracts-sidecar`, parallelized with `rayon`) without Python or containers:

```bash
# Annotation readiness backlog (strictly separated from proof status: proved=0, proof_status=unproved)
contracts backlog --by-subsystem
contracts backlog --pending --fail-on-pending --format json

# Full sidecar parser, soundness, anti-boilerplate, and boundary hygiene linter
contracts lint
contracts lint include/seastar/core/gate.hh.contracts.hpp --strict-hygiene --fail-on-pending --format sarif

# Non-destructive scaffolding from a schema-1 inventory JSON (preserves existing ready blocks byte-exact)
contracts scaffold --from-inventory build/contracts/inventory.json --check
contracts scaffold --from-inventory build/contracts/inventory.json
```

Fail-closed guarantees enforced by `contracts-sidecar`:
- Rejects `//@ status proved` or any unknown annotation status (only `ready` and `pending` are valid).
- Rejects orphan `//@ status` / `//@ bind` outside `//@ target` blocks (including on `//@ type` blocks), missing/malformed `//@ bind` JSON, non-normalized or mismatched `owner.file`, non-positive `owner.line`, and overlapping duplicate target IDs (while supporting `#229` disjoint profile-scoped blocks).
- Rejects symlinked directories, symlinked sidecars, symlinked adjacent sources, and orphan sidecars lacking an adjacent regular source file (exit `2`).
- Never modifies upstream `.hh`/`.cc` files during scaffolding.

### 6. Two-Phase Replay Bundles, Bounded PR CI & Complete-Coverage Gate (Wave 5, `#296`)

Incremental proof caching, self-contained two-phase replay bundles, bounded PR CI, and the whole-library complete-coverage gate run natively in Rust (`contracts-incremental` + `contracts-gate`):

```bash
# Export and inspect a self-contained two-phase replay bundle from a sealed run
contracts bundle export --run build/contracts/runs/<run-id> --out build/contracts/bundle --format json
contracts bundle inspect build/contracts/bundle --format json

# Phase 1 replay verification (verifies bundle SHA-256, pinned files, stage separation,
# #219 boundary non-promotion, progress.discharged_by_safety=false, and optional live source tree)
contracts replay build/contracts/bundle --verify-against-source . --strict --format json

# Bounded PR CI lane: git diff -> transitive #include widening -> sidecar hygiene ->
# #219 boundary diff -> incremental cache & telemetry budget check + SARIF v2.1.0 output
contracts ci --base origin/main --sarif build/contracts/ci.sarif --budget-check --format markdown

# Complete-coverage CI gate across all declared profiles with clean-vs-incremental Phase 2 equivalence
contracts gate \
  --all-profiles \
  --profile-reports build/contracts/profile-reports.json \
  --clean-reference build/contracts/clean-bundle \
  --incremental build/contracts/incremental-bundle \
  --format table
```

Fail-closed guarantees enforced by `contracts-incremental` and `contracts-gate`:
- **Incremental cache (`CacheStore`)**: content-addressed by `(profile_id, target_id, strategy, source_sha256, sidecar_sha256, transitive_headers_sha256, dependency_fingerprint, boundary_registry_sha256, toolchain_digest)`; recomputes `record_sha256` on every lookup and fails closed on tampered entries, cross-profile swaps, stale digests, or symlinks, while restoring `generated_inputs` identically on warm hits.
- **Conservative widening**: folds every transitively included selected header's `(source_sha256, sidecar_sha256)` AND every repo-contained non-selected transitive `#include` header's `(relpath, sha256)` into `dependency_fingerprint`, computes dependencies per active `#229` profile, enforces cross-file `(target_id, profile)` disjointness, and widens intra-header class method edits to callers, combinators (e.g. `with_gate`), lambdas, nested classes, and derived classes.
- **Complete-coverage gate**: requires `pending == 0`, `unobserved_source_files == []`, `unexamined_profiles == []`, zero omitted live sidecar targets (`unchecked-covered-target`), distinct slot-consistent per-profile `configuration_fingerprint`s (exit `2` on self-certification collisions), consistent `source_revision` across profiles (exit `2` on conflicts), `#219` boundary non-promotion and anti-hollowing, `progress.discharged_by_safety == false`, and clean-vs-incremental Phase 2 equivalence.

### 7. Planned Commands Across Epic `#291` Waves 3, 4 & 6

Planned commands for subsequent waves are wired into `contracts --help` and exit `2` with their target wave/issue until their wave lands:

| Command | Wave | Tracking Issue |
| --- | --- | --- |
| `inventory`, `check` | Wave 3 | `dkropachev/cpp-contracts#294` |
| `verify`, `mutate` | Wave 4 | `dkropachev/cpp-contracts#295` |
| `exec` (`ir`, `x86`, `conc`, `pilot`, `verify`, `matrix`) | Wave 6 | `dkropachev/cpp-contracts#297` |

## Related Documents

- [`contracts.toml` Configuration Reference](contracts-toml.md)
