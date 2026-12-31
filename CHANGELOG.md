# Changelog

All notable changes to `cpp-contracts` are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html)
starting with `v0.1.0`.

---

## [0.1.0] - Unreleased (Release Candidate)

First formal release candidate of `cpp-contracts`: a 100% native-Rust, strictly generic and repository-agnostic formal contract verification suite for C++, C, and Rust.

### Added

#### Core Architecture & Soundness Guarantees
- **100% native Rust workspace** (`rust/Cargo.toml`) with zero Python code or runtime dependency: unified `contracts` CLI (`contracts-cli`), `cargo contracts` Cargo subcommand (`cargo-contracts`), zero-dependency stable Rust annotation macro crate (`cpp-contracts-macros`), pinned nightly MIR extractor (`cpp-contracts-rustc-driver`), generic C++ orchestrator (`contracts-cpp`), and native CI/toolchain automation (`xtask`).
- **Dual-kernel axiom-free AnTT verification (`contracts-antt`)**: requires both `antt` and `antt-core` (`antt_kernel = "both"`) with `allow_axioms = false` and `allow_holes = false` (`0/0` axioms/holes); any weakening flag or toggle fails closed (`exit 2`).
- **Single-meaning declaration verdict taxonomy** (`#580`): strictly separates annotation readiness (`ready`/`pending`) from proof verdicts (`proved`, `conditional`, `non-callable`, `interface-contract`, `assumed-boundary`, `unproved`, `unsupported`, `violated`, `tool-error`, `unexamined`) while keeping `Kind::Declaration` disjoint from executable L1/L3/L4 proof counts.
- **Boundary classification (`unverified-tcb` vs `specification-premise`) & per-target `Proved` reporting (`#604`, WS-0)**: separates unverified external code/toolchains from irreducible domain/liveness premises, forbids downgrading `unverified-tcb` to `specification-premise` in `boundaries validate` and `boundaries diff`, reports per-target `proved_pure_targets` vs `conditional_tcb_targets`, and enforces `unconditional_proved = false` whenever any `unverified-tcb` boundary or external assumption remains.
- **Standard 5-axis verification coverage scorecard (`contracts scorecard`, `#533`, `#535`, `#613`)**: reports Breadth, Depth (Proof Pyramid L0–L4 including anti-vanity L2 concrete spec richness), 3-Tier Liveness & Progress (`progress.discharged_by_safety == false`), Trust & Closure Surface, and Integrity/CI Budgets across both C++ and native Rust `VerificationReceipt` + `exec rust` M2 reports, with signed baseline regression comparison (`--baseline --fail-on-regression`).

#### C++, C, and Rust Frontends & Proof Engines
- **Strictly generic C++ orchestrator (`contracts-cpp`, `#591`, U-7)**: replaced legacy target-specific `contracts-seastar` with declarative `contracts/cpp-project.toml`-driven C++ verification (`contracts cpp {verify, verify-binary, generated, matrix, pilot, suite, coverage, verify-assets, align-values, gate-methods, decisions, getter-backend}`).
- **C++ / C99 / C11 / GNU-C frontend (`contracts-frontend-cpp`, `#583`, `#586`, `#590`, `#608`, `#615`)**: durable multi-profile `libclang` inventory, cross-TU bodyless declaration linking, CTAD/unimplemented declaration handling, non-destructive `*.contracts.hpp` sidecar scaffolding/linting/spec inference (`contracts infer-specs`), and pure-C / GNU-C dialect extraction.
- **Out-of-tree contract overlays (`--contracts-dir`) & direct `--compile-commands` (`#602`, `#615`, WS-8)**: verify unmodified, read-only upstream C/C++ repositories (including Linux kernel slices) with external `contracts.toml`, `cpp-project.toml`, `boundaries.toml`, and mirrored sidecars, plus `contracts kernel-abi validate-slice` binding Mode A static proofs + Mode B live conformance + consumer `kernel-abi.toml` into a sealed `ThirdPartyKernelSliceReceipt`.
- **Direct verification of build-generated C++ & FSM bounds/termination audits (`contracts cpp generated`, `#607`, WS-1)**: resolves `[[generated_sources]]` (e.g. Ragel/protoc outputs), binds BOTH `generator_input_sha256` and `generated_output_sha256`, and discharges L1/L3/L4 + finite-state-machine bounds/termination obligations through dual-kernel AnTT.
- **Rust MIR frontend & verification (`contracts-frontend-rust`, `cpp-contracts-rustc-driver`, `#534`, `#536`, `#588`, `#592`, `#603`, `#612`)**: inline `#[contract(...)]` extraction across all Cargo target kinds (`lib`, `proc-macro`, `bin`, `example`, `bench`), 7 `rust_mir::functional` families, source-linked MIR loop-rank & coroutine progress verification, safe-Rust dependency verification (`--verify-dep`), 5-edge Feature Interference Matrix (`contracts features {analyze, plan, shrink}`), deterministic `--feature-plan --shard K/N` worker balancing, SVH-normalized `RustMirProofCache`, and in-run AnTT check deduplication.
- **3-Tier Liveness/Progress & 3-Tier Audited Interprocedural Closure (`#584`, `#587`)**: AST/MIR-checked decreases/quiescence, Tier 0 acyclic sync termination, Tier 1 async/coroutine fair resumption, Tier 2 fair Büchi protocols with 100% omission-refutation lassos and unified C++/Rust C-3 concurrent-sync progress premises, plus strictly disjoint `closed_acyclic`, `closed_well_founded`, and `closed_concurrent_protocol` closure tiers.

#### M2 Executable Assurance, Kernel ABI, Compositional FFI & Production Deployment Gates
- **M2 Executable Assurance (`contracts-exec`, `contracts exec`)**:
  - LLVM IR correspondence (`exec ir`), x86-64 ELF64 `ET_REL` decoding & System V ABI refinement (`exec x86`), per-symbol DWARF/ELF64 M2 binding (`#585`), streaming M2 TU artifacts (`#590`), and Rust M2 assurance (`exec rust`).
  - **x86-64 inline assembly & context-switch ABI verifier (`exec x86 --asm-abi`, `#597`, `#606`, WS-4)**: verifies System V AMD64 context-switch callee-saved GPR preservation, stack alignment, red zone, barriers, lock-prefixed atomics, and hardware bitops.
  - **Optimized `-O2`/`-O3` M2 & LLVM coro-split / HALO validator (`exec conc --source`, `#598`, `#610`, WS-5)**: validates pre-split vs post-split coroutine lowering, HALO elision, and ELF64 frame correspondence under optimizing profiles.
  - **eBPF ELF64 verifier (`exec ebpf`, `#600`, `#611`, WS-7)**: parses raw `EM_BPF = 247` ELF64 objects fail-closed, verifying bounded packet/context/stack accesses, bounded forward CFG / finite loop termination, deny-by-default BPF helper allowlists, and safe `EXIT` reachability, emitting a sealed `EbpfVerificationWitness`.
- **Formal Linux Kernel ABI, Seccomp & Live Conformance (`contracts kernel-abi`, `#595`, `#605`, WS-2)**: validates `contracts/kernel-abi.toml`, exports canonical fail-closed Docker/OCI seccomp JSON profiles (`export-seccomp`), audits caller-side async-ring buffer lifetimes (`audit`), and runs zero-dependency live Linux/AWS host kernel conformance probes (`check`) emitting sealed `KernelConformanceReceipt` JSON.
- **Compositional cross-repository FFI proof bundles (`contracts bundle {export, import, inspect}`, `#596`, `#608`, WS-3)**: exports verified public C/C++ `abi_exports` and pinned `library_artifacts` ELF SHA-256 digests, imports and validates them fail-closed into sealed `DependencyImportReceipt` JSON, and composes `[[verified_dependencies]]` in downstream `contracts/cpp-project.toml`.
- **Whole-binary ELF64 link verification & AWS AMI deployment pinning (`contracts cpp verify-binary`, `#599`, `#609`, WS-6)**: inspects linked `ET_EXEC`/`ET_DYN` PIE ELF64 binaries directly from raw bytes (W^X, non-exec stack, `DT_NEEDED`, `.comment`/`.debug_str`, pinned `.so`/`.a` SHA-256s, WS-2 kernel receipt, `uninstantiated-template-unit == 0`) against `contracts/deployment-manifest.toml`, emitting a sealed `BinaryDeploymentCertificate`.
- **External formal proof attestations & audited runtime TCB manifest (`contracts boundaries audit-tcb`, `#600`, `#611`, WS-7)**: validates `ExternalProofAttestation` records (`saw`, `coq`, `kani`, `cbmc`, `isabelle`, `lean`, `verus`, `antt`) and partitions every linked `.so`/`.a` into `composed-verified`, `external-attested`, or `pinned-tcb`, emitting a sealed `AuditedTcbManifest`.

#### Documentation & Release Readiness
- Added end-to-end quickstarts ([`docs/quickstart.md`](docs/quickstart.md)), frozen `v0.1.0` schema inventory ([`docs/schemas-v0.1.md`](docs/schemas-v0.1.md)), and `v0.1.0` release procedure ([`docs/release-checklist.md`](docs/release-checklist.md)).
- Audited and synchronized [`README.md`](README.md), [`docs/cli.md`](docs/cli.md), [`docs/contracts-toml.md`](docs/contracts-toml.md), and [`docs/verification-metrics.md`](docs/verification-metrics.md) against the `v0.1.0` codebase.

### Rust MIR verification

The nightly driver tracks return constructors separately for paths that write
through a mutable receiver or buffer. A successful write no longer hides a
preserving error branch at a shared return. Buffer rollback remains conservative
when a path writes and then restores the original length. An arbitrary truncate
or clear cannot establish that the entry length was restored.

The driver also checks nonzero slice sizes at each call, reports potentially
panicking duration scaling, and uses available optimized child MIR if rustc has
consumed the earlier body. Missing child evidence still fails verification.
