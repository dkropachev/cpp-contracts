# Native Rust `contracts` CLI User Flows

The `contracts` binary and `cargo contracts` share the Rust CLI for C++ and Rust verification. The [Scylla driver jobs](rust-scylla.md) use native job selection and receipt validation. Their proof-generation stages still use the pinned verifier’s Python engines.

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

- **`auto` (default)**: Pure-Rust host commands (`init`, `boundaries`, `report`, `doctor`, `backlog`, `lint`, `scaffold`) run natively without containers. Toolchain-dependent commands run natively when already inside a container or when host `clang++`/`antt`/`antt-core` match, and otherwise delegate safely via `podman`/`docker` (`--rm --network none`, `--userns=keep-id` on Podman, never mounting `/`).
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

### 6. Native C++ & Rust Frontend Inventory & Fast Developer Check (Wave 3, `#294`)

#### Multi-Profile Inventory (`contracts inventory`)

Extract durable, cryptographically sealed C++ (`libclang.so` parallel `rayon` extraction) or Rust (`cpp-contracts-rustc-driver` + `#185` Cargo feature partitioning) inventories:

```bash
# C++ multi-profile durable inventory (writes sealed run.json, compressed per-TU chunks,
# inventory.json, and scaffold-compatible initial-backlog.json)
contracts inventory --all-profiles --durable --jobs 4 --format json

# Single-profile inventory (explicitly reports unselected profiles as `unexamined`
# and any unincluded in-scope headers under `unobserved_source_files`)
contracts inventory --profile c++23-dev --compilation-database build/dev/compile_commands.json

# Rust crate inventory (enumerates #185 feature space/partition and optionally invokes pinned rustc_driver)
cargo contracts inventory --profile dev --format json
```

Verification integrity enforced by `contracts inventory`:
- Unselected profiles remain explicitly `unexamined`; unincluded in-scope source/header files are explicitly reported in `unobserved_source_files`.
- Clang error/fatal diagnostics fail closed (`status=unsupported`) and expose zero partial functions.
- Multi-profile durable stores (`CombinedDurableInventory`) verify SHA-256 on every gzip-compressed TU chunk and support `#229` disjoint profile-scoped variants.
- Sealed `AnnotationSession` (`bootstrap`, `check`, `seal`, `validate_session_receipt`) requires `0` diagnostics, `0` unobserved files, and `0` unexamined profiles, rejecting any mid-run source/sidecar/inventory mutation.
- Extraction and feature partitioning NEVER forge proof verdicts (`proof_status=unproved`).

#### Developer Fast Path (`contracts check`)

Run fast frontend verification combining `contracts-sidecar` parsing + hygiene linting, transitive `#include` closure, `contracts-boundaries` validation, and (when a compilation database + `libclang.so` are available) live `libclang` parse checks:

```bash
# Check changed files since origin/main with strict hygiene & SARIF output
contracts check --changed-since origin/main --strict-hygiene --fail-on-pending --format sarif

# Check explicit paths with human compiler-style diagnostics
contracts check include/seastar/core/gate.hh --strict-hygiene --format human
```

### 7. Planned Commands Across Epic `#291` Waves 4–6

Planned commands for subsequent waves are wired into `contracts --help` and exit `2` with their target wave/issue until their wave lands:

| Command | Wave | Tracking Issue |
| --- | --- | --- |
| `verify`, `mutate` | Wave 4 | `dkropachev/cpp-contracts#295` |
| `bundle`, `replay`, `ci`, `gate` | Wave 5 | `dkropachev/cpp-contracts#296` |
| `exec` (`ir`, `x86`, `conc`, `pilot`, `verify`, `matrix`) | Wave 6 | `dkropachev/cpp-contracts#297` |

## Related Documents

- [`contracts.toml` Configuration Reference](contracts-toml.md)
