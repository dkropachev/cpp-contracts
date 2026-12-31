# `cpp-contracts` `v0.1.0` Release Checklist

Step-by-step release procedure for cutting the first formal release (`v0.1.0`) of `dkropachev/cpp-contracts`.

> [!IMPORTANT]
> **Hold the `v0.1.0` git tag and GitHub Release** until all active pre-release workstreams (including the active Rust verification session) are merged into `main` and CI is green. Do **not** cut or push a `v0.1.0` tag prematurely.

---

## 1. Pre-Release Readiness Gate

- [ ] Confirm all planned `v0.1.0` PRs (C++, Rust, M2, kernel ABI, compositional FFI, deployment gates, and docs) are merged into `main`.
- [ ] Confirm `git status` is clean on `main` and `HEAD` matches `origin/main`.
- [ ] Verify repository boundary rule (`AGENTS.md`): zero target-repository-specific `.antt` models, harnesses, selector tables, or fixtures exist inside `dkropachev/cpp-contracts`.
- [ ] Confirm all `v0.1.0` schemas in [`docs/schemas-v0.1.md`](schemas-v0.1.md) match the code in `rust/crates/`.

---

## 2. Freeze Workspace Versions & Lockfile

All publishable workspace crates and standalone packages must be pinned to `0.1.0` with a locked dependency graph:

- [ ] Verify `version = "0.1.0"` across:
  - [`rust/Cargo.toml`](../rust/Cargo.toml) (`[workspace.package]`)
  - [`rust/cargo-contracts/Cargo.toml`](../rust/cargo-contracts/Cargo.toml)
  - [`rust/contracts-macros/Cargo.toml`](../rust/contracts-macros/Cargo.toml)
  - [`rust/driver/Cargo.toml`](../rust/driver/Cargo.toml)
- [ ] Confirm `rust/Cargo.lock` is up to date and builds cleanly with `--locked`:
  ```bash
  cargo check --manifest-path rust/Cargo.toml --workspace --all-targets --locked
  ```

---

## 3. Pin & Tag the Accepted Toolchain Container Image

All CI workflows, `contracts.toml` templates, and `environment/toolchain.lock.json` MUST continue referencing the **immutable `@sha256:...` digest** for reproducibility and fail-closed verification. In addition, publish the human-readable release tag `ghcr.io/dkropachev/cpp-contracts-toolchain:v0.1.0` pointing to that exact accepted manifest digest.

- [ ] Record the accepted manifest digest from `environment/toolchain.lock.json` and `contracts.toml` defaults (currently `sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e`).
- [ ] Verify the accepted toolchain image, lockfile, and workflow policies via `xtask`:
  ```bash
  cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- \
    toolchain check \
    --strict-accepted \
    --check-workflows .github/workflows
  ```
- [ ] Tag the exact accepted manifest digest as `ghcr.io/dkropachev/cpp-contracts-toolchain:v0.1.0` without rebuilding layers (using `oras` / `skopeo` / `docker buildx imagetools create`):
  ```bash
  ACCEPTED_DIGEST="sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
  docker buildx imagetools create \
    --tag ghcr.io/dkropachev/cpp-contracts-toolchain:v0.1.0 \
    "ghcr.io/dkropachev/cpp-contracts-toolchain@${ACCEPTED_DIGEST}"
  ```
- [ ] Confirm `ghcr.io/dkropachev/cpp-contracts-toolchain:v0.1.0` resolves to the exact `$ACCEPTED_DIGEST` via `docker buildx imagetools inspect ghcr.io/dkropachev/cpp-contracts-toolchain:v0.1.0`.

---

## 4. Run Full CI, Clippy, & Replay Equivalence Gates

Run every host and pinned-container verification gate against the exact release commit:

- [ ] **Host unit tests & strict Clippy**:
  ```bash
  cargo clippy --manifest-path rust/Cargo.toml --workspace --all-targets --locked -- -D warnings
  cargo test --manifest-path rust/Cargo.toml --workspace --locked
  cargo test --manifest-path rust/Cargo.toml -p xtask --locked
  ```
- [ ] **Pinned nightly `cpp-contracts-rustc-driver` build check**:
  ```bash
  cargo +nightly-2026-08-20 check --manifest-path rust/driver/Cargo.toml --locked
  ```
- [ ] **`xtask` native CI lanes** (source, proof, and rust):
  ```bash
  cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- ci source --output build/ci/source
  cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- ci proof  --output build/ci/proof --require-real-tools
  cargo run --manifest-path rust/Cargo.toml -p xtask --locked -- ci rust   --output build/ci/rust  --require-real-tools
  ```
- [ ] **GitHub Actions CI**: Confirm `.github/workflows/contract-checks.yml` is 100% green on `main` at the release commit.
- [ ] **Clean-vs-incremental replay equivalence**: Confirm `equivalence.equivalent == true` with `0/0` dual-kernel axioms/holes and `progress.discharged_by_safety == false` on reference C++ and Rust verification runs.

---

## 5. Finalize `CHANGELOG.md`, Tag `v0.1.0`, & Publish GitHub Release

- [ ] In [`CHANGELOG.md`](../CHANGELOG.md), replace `## [0.1.0] - Unreleased (Release Candidate)` with `## [0.1.0] - YYYY-MM-DD`, add a fresh `## [Unreleased]` heading above it, and merge via PR.
- [ ] Create and push the annotated `v0.1.0` tag on the finalized `main` commit:
  ```bash
  git fetch origin main
  git checkout main && git pull --ff-only origin main
  git tag -a v0.1.0 -m "cpp-contracts v0.1.0"
  git push origin v0.1.0
  ```
- [ ] Create the GitHub Release from tag `v0.1.0` using the `CHANGELOG.md` `0.1.0` section as release notes, noting the pinned toolchain image digest (`ghcr.io/dkropachev/cpp-contracts-toolchain:v0.1.0` / `@sha256:...`):
  ```bash
  gh release create v0.1.0 \
    --repo dkropachev/cpp-contracts \
    --title "cpp-contracts v0.1.0" \
    --notes-file /tmp/v0.1.0-release-notes.md
  ```

---

## 6. Post-Release Policy Update & Install Smoke Check

- [ ] **Update `AGENTS.md` backward-compatibility policy**: Replace the `# Before the first formal release` waiver in [`AGENTS.md`](../AGENTS.md) with the post-`v0.1.0` compatibility policy:
  - Preserve backward compatibility for all `schema_version = 1` manifests and sealed receipt formats frozen in [`docs/schemas-v0.1.md`](schemas-v0.1.md) across `v0.1.x` patch releases.
  - Require explicit `schema_version` bumps and migration notes for any breaking schema or CLI change in `v0.2.0+`.
  - Keep `# Repository boundary: generic verifier only` and `# Source-linked evidence only` unchanged.
- [ ] **End-to-end install smoke check** against tag `v0.1.0`:
  ```bash
  cargo +stable install --locked --git https://github.com/dkropachev/cpp-contracts.git --tag v0.1.0 contracts-cli cargo-contracts
  contracts --version
  cargo contracts --version
  ```
- [ ] Update downstream pilot repositories' `contracts/verifier.rev` / `Cargo.toml` pins to `v0.1.0` in separate downstream PRs.
