# Downstream Rust CI Example

This fixture demonstrates adopting `cpp-contracts` in a stable Rust crate while
keeping ordinary builds and unit tests independent of nightly compilers, Clang,
and proof tools.

## Layout

- [`Cargo.toml`](Cargo.toml) — depends **only** on `cpp-contracts-macros` (zero runtime dependencies).
- [`src/lib.rs`](src/lib.rs) — scalar functions with `#[contract(...)]` annotations and ordinary unit tests.
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml) — copyable CI workflow with separate ordinary stable, bounded PR, and nightly wider lanes.

## Ordinary Stable Build and Unit Tests (No Proof Tools)

```sh
cargo +stable test
```

`cpp-contracts-macros` emits inert `#[doc = "cpp-contracts:v1:..."]` metadata
only, adding zero runtime checks and requiring no nightly toolchain, Clang, or
proof container.

## Bounded PR Verification vs. Wider Suite

- **Pull requests**: `bounded-contract-verification` verifies explicit package
  `downstream_rust_example` under `--profile dev` (`rust-dev`). The unselected
  `rust-release` profile stays explicitly recorded as `unexamined` in PR reports
  (optional `--checked-target PROFILE=QUALIFIED_NAME` flags can further narrow
  diagnostic runs while leaving unchecked targets visibly `unproved`).
- **Warm caches vs. evidence store**: `target-contracts` caches nightly Cargo
  compilation artifacts separately from the immutable `.cache/contracts-evidence`
  checked-evidence store (`--evidence-store`).
- **Nightly / release**: `wider-nightly-verification` verifies `--profile release`
  across the full target set on `schedule` or `workflow_dispatch`.
- **Evidence retention**: `build/contracts-pr` (or `build/contracts-nightly`) is
  uploaded with `if: always()` so checker failures and proof receipts stay visible.
