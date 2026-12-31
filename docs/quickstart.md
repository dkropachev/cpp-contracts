# `cpp-contracts` Quickstarts (`v0.1.0`)

Four copy-pasteable end-to-end workflows for C++, unmodified 3rd-party C / Linux kernel codebases, Rust workspaces, and production AWS AMI / ELF64 deployment gates.

All commands enforce the core verification invariants fail-closed:
- Dual-kernel axiom-free checking (`antt` + `antt-core`, `0/0` axioms/holes),
- Annotation readiness (`ready`/`pending`) strictly separate from proof verdicts (`proved`, `conditional`, `non-callable`, `interface-contract`, `assumed-boundary`, `unproved`, `unsupported`, `violated`, `tool-error`, `unexamined`),
- Safety never discharges progress (`progress.discharged_by_safety == false`).

See [`docs/packaging.md`](packaging.md) for installing `contracts`, `cargo-contracts`, `cpp-contracts-macros`, and `cpp-contracts-rustc-driver`, [`docs/cli.md`](cli.md) for every flag, and [`docs/schemas-v0.1.md`](schemas-v0.1.md) for the frozen `v0.1.0` schemas.

---

## 1. C++ Project (CMake + Sidecars + 6-Axis Scorecard)

Bootstrap a C++23/26 repository, extract a durable inventory, scaffold non-destructive adjacent `*.contracts.hpp` sidecars, run full multi-profile verification, and render the 6-axis scorecard.

```bash
# 1. Initialize contracts.toml, contracts/boundaries.toml, and starter CI workflow
contracts --root /path/to/my-cpp-repo init \
  --lang cpp --build cmake --name my_cpp_lib

# 2. Verify host/container toolchain setup and boundary registry
contracts --root /path/to/my-cpp-repo doctor --check-container
contracts --root /path/to/my-cpp-repo boundaries validate

# 3. Extract multi-profile libclang inventory from compile_commands.json
contracts --root /path/to/my-cpp-repo inventory \
  --all-profiles --durable \
  --output /path/to/my-cpp-repo/build/contracts/inventory

# 4. Scaffold adjacent *.contracts.hpp sidecars (never modifies upstream C++ sources)
contracts --root /path/to/my-cpp-repo scaffold \
  --from-inventory /path/to/my-cpp-repo/build/contracts/inventory/inventory.json

# 5. Fast developer loop: lint sidecars, check hygiene/boundaries, inspect readiness backlog
contracts --root /path/to/my-cpp-repo lint --strict-hygiene
contracts --root /path/to/my-cpp-repo backlog --by-subsystem
contracts --root /path/to/my-cpp-repo check --strict-hygiene

# 6. Run full multi-profile C++ verification, incremental replay equivalence, and coverage gate
#    (expects <cmake-build-dir>/<profile>/compile_commands.json for each declared profile)
contracts --root /path/to/my-cpp-repo cpp verify \
  --cmake-build-dir /path/to/my-cpp-repo/build \
  --output /tmp/my-cpp-verify \
  --workers 4 \
  --json > /tmp/my-cpp-verify/verify-summary.json

# 7. Render the 6-axis verification coverage scorecard (Breadth, Depth L0–L4, Progress, Trust, Integrity, Specification Adequacy)
contracts --root /path/to/my-cpp-repo scorecard \
  --verify /tmp/my-cpp-verify/verify-summary.json \
  --format markdown \
  --output /tmp/my-cpp-verify/scorecard.md
```

> **Generated C++ sources (Ragel / `protoc`):** Declare `[[generated_sources]]` in `contracts/cpp-project.toml` and verify them directly with dual-SHA binding and FSM bounds/termination audits via:
> ```bash
> contracts --root /path/to/my-cpp-repo cpp generated \
>   --cmake-build-dir /path/to/my-cpp-repo/build --json
> ```

---

## 2. Unmodified 3rd-Party C / Linux Kernel Project (Out-of-Tree Overlay + Compositional FFI Bundles)

Verify an unmodified, read-only C99/C11/GNU-C upstream checkout (such as a C library or a Linux kernel subsystem slice) without writing a single file inside the upstream repository, then export and import a compositional FFI proof bundle.

```bash
# Layout:
#   /src/upstream-c-repo        — clean, read-only upstream git checkout (zero modifications)
#   /overlay/my-c-contracts     — external overlay holding contracts.toml, cpp-project.toml,
#                                 boundaries.toml, and mirrored *.contracts.hpp sidecars
#   /build/compile_commands.json — Kbuild / Make / CMake compilation database

# 1. Run full verification against the read-only upstream checkout using --contracts-dir
contracts \
  --root /src/upstream-c-repo \
  --contracts-dir /overlay/my-c-contracts \
  cpp verify \
  --compile-commands /build/compile_commands.json \
  --output /tmp/upstream-verify \
  --workers 4 \
  --json > /tmp/upstream-verify/cpp-full-verification-report.json

# 2. Export a self-contained compositional FFI proof bundle pinning ABI symbols and compiled library ELF SHA-256
contracts bundle export \
  --run /tmp/upstream-verify/run \
  --out /tmp/upstream-bundle \
  --abi-exports \
  --library /build/libupstream.a \
  --format json

# 3. Inspect and replay the bundle fail-closed against the live source tree
contracts bundle inspect /tmp/upstream-bundle --format json
contracts replay /tmp/upstream-bundle \
  --verify-against-source /src/upstream-c-repo \
  --strict --format json

# 4. In a downstream C++ consumer repository, import and verify the bundle + exact library ELF + ABI signatures
contracts bundle import \
  --bundle /tmp/upstream-bundle \
  --verify-library /build/libupstream.a \
  --expected-symbol "ring_submit:int(void*, unsigned long)" \
  --out /path/to/consumer/contracts/imports/upstream-receipt.json \
  --format json
```

When verifying a **Linux kernel subsystem slice** (e.g. `io_uring`), bind Mode A (static source verification above) + Mode B (live host kernel conformance receipt from Quickstart 4) + the consumer's `kernel-abi.toml` into a sealed `ThirdPartyKernelSliceReceipt`:

```bash
contracts \
  --contracts-dir /overlay/my-kernel-contracts \
  kernel-abi validate-slice \
  --contract /path/to/consumer/contracts/kernel-abi.toml \
  --static-report /tmp/upstream-verify/cpp-full-verification-report.json \
  --live-receipt /tmp/deploy-gate/kernel-conformance.json \
  --source-root /src/linux \
  --output /tmp/deploy-gate/kernel-slice-receipt.json \
  --format markdown
```

---

## 3. Rust Workspace (MIR Extraction + Feature Plan + M2 Executable Assurance + Scorecard)

Verify a Cargo workspace using inline `#[cpp_contracts_macros::contract(...)]` annotations, the pinned `cpp-contracts-rustc-driver` (`nightly-2026-08-20`), FIM-planned feature builds, M2 LLVM/ELF64/x86-64 executable assurance, and the 6-axis scorecard.

```bash
# 1. Initialize declarative manifests in the Rust workspace
cargo contracts --root /path/to/my-rust-ws init \
  --lang rust --build cargo --name my_rust_crate
cargo contracts --root /path/to/my-rust-ws boundaries validate

# 2. Analyze the Feature Interference Matrix (FIM) and inspect the minimal sound build plan
cargo contracts --root /path/to/my-rust-ws features analyze --profile dev
cargo contracts --root /path/to/my-rust-ws features plan --profile dev

# 3. Extract compiler-backed 2-profile WorkspaceCoverageReport for complete-coverage gating
cargo contracts --root /path/to/my-rust-ws inventory \
  --all-profiles \
  --workspace-coverage /tmp/rust-verify/workspace-coverage.json

# 4. Run source-linked Rust MIR verification across the FIM feature plan (dev + release)
cargo contracts --root /path/to/my-rust-ws verify \
  --manifest-path /path/to/my-rust-ws/Cargo.toml \
  --feature-plan \
  --target-dir /tmp/rust-verify/target \
  --cache-dir /tmp/rust-verify/mir-cache \
  --budget-report /tmp/rust-verify/budget.json \
  --json > /tmp/rust-verify/verify-summary.json

# 5. Run Rust M2 executable assurance (LLVM IR, ELF64, x86-64, and #341 accounting across dev & release)
cargo contracts --root /path/to/my-rust-ws exec rust \
  --manifest-path /path/to/my-rust-ws/Cargo.toml \
  --package my_rust_crate \
  --profiles rust-dev,rust-release \
  --json > /tmp/rust-verify/exec-rust.json

# 6. Render the unified 6-axis scorecard combining source MIR verification + M2 executable receipts
cargo contracts --root /path/to/my-rust-ws scorecard \
  --verify /tmp/rust-verify/verify-summary.json \
  --matrix /tmp/rust-verify/exec-rust.json \
  --format markdown \
  --output /tmp/rust-verify/scorecard.md
```

> **Sharded CI across `N` workers:** Run `contracts verify --manifest-path Cargo.toml --feature-plan --shard K/N ...` for `K = 1..=N` with identical flags, then combine receipts via `contracts report --combine shard1.json shard2.json ... --require-success --format json`.

---

## 4. AWS AMI / Production Deployment Gate (Kernel ABI + Seccomp + ELF64 Link + TCB Audit + eBPF)

Run standalone production deployment verification directly on the target Linux host or AWS EC2 AMI (zero runtime dependency on Clang or AnTT for `kernel-abi`, `verify-binary`, `audit-tcb`, and `ebpf`):

```bash
mkdir -p /tmp/deploy-gate

# 1. Validate formal Linux Kernel ABI contract and probe the LIVE host/AWS kernel
contracts --container never kernel-abi validate \
  --contract contracts/kernel-abi.toml

contracts --container never kernel-abi check \
  --contract contracts/kernel-abi.toml \
  --output /tmp/deploy-gate/kernel-conformance.json \
  --format markdown

# 2. Export a canonical fail-closed Docker/OCI seccomp JSON allowlist bound to kernel-abi.toml
contracts --container never kernel-abi export-seccomp \
  --contract contracts/kernel-abi.toml \
  --default-action errno \
  --output /tmp/deploy-gate/seccomp.json

# 3. Verify the linked production ELF64 executable against deployment-manifest.toml,
#    pinned .so/.a SHA-256 digests, WS-2 kernel receipt, and uninstantiated-template-unit == 0
contracts --container never cpp verify-binary \
  --binary /opt/app/bin/my_service \
  --manifest contracts/deployment-manifest.toml \
  --scoped-evidence /tmp/my-cpp-verify/scoped-evidence.json \
  --kernel-receipt /tmp/deploy-gate/kernel-conformance.json \
  --output /tmp/deploy-gate/binary-deployment-cert.json \
  --json

# 4. Classify every linked .so/.a into composed-verified, external-attested, or pinned-tcb
#    and seal an AuditedTcbManifest with live on-disk ELF SHA-256 verification
contracts --container never boundaries audit-tcb \
  --manifest contracts/deployment-manifest.toml \
  --attestation contracts/attestations/aws-lc.toml \
  --dependency-receipt contracts/imports/upstream-receipt.json \
  --verify-live-files \
  --output /tmp/deploy-gate/audited-tcb-manifest.json \
  --json

# 5. Verify any production eBPF ELF64 (EM_BPF=247) program fail-closed with a deny-by-default helper allowlist
contracts --container never exec ebpf \
  --object /opt/app/bpf/xdp_filter.o \
  --program xdp \
  --allowed-helper 1 \
  --allowed-helper 2 \
  --output /tmp/deploy-gate/ebpf-witness.json \
  --json
```

> **Container sandboxes:** If running `kernel-abi check` inside an unprivileged CI container where `io_uring` or `linux_aio` syscalls return `EPERM`/`ENOSYS`, pass `--allow-sandbox-skip`. Skipped probes are honestly recorded as `unavailable-in-sandbox` and are never promoted to `passed`.

---

## Related Documents

- [CLI Reference](cli.md)
- [Frozen `v0.1.0` Schema Inventory](schemas-v0.1.md)
- [`contracts.toml` & `boundaries.toml` Manifest Reference](contracts-toml.md)
- [Verification Coverage Metrics](verification-metrics.md)
- [Downstream CI Adoption](downstream-ci.md)
