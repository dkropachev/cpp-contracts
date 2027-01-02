# `cpp-contracts` `v0.1.0` Canonical Schema Inventory

This document is the canonical frozen schema specification for `cpp-contracts` `v0.1.0`. Every TOML manifest and sealed JSON receipt listed below is verified directly against the Rust data models in `rust/crates/`.

## Global Fail-Closed Rules (All Schemas)

1. **Strict deserialization**: Declarative manifests and sealed receipts use `#[serde(deny_unknown_fields)]` — unknown keys, typos, or weakening toggles (`enforced = false`, `waived = true`, `allow_axioms = true`, etc.) fail closed at parse time with exit code `2`.
2. **Filesystem safety**: All paths are validated against symlinks, `..` traversal, NUL bytes, and non-regular files. Relative paths inside manifests must be normalized relative POSIX paths.
3. **Canonical SHA-256 digests**: All digests are lowercase 64-hex SHA-256 strings computed over raw file bytes or sorted-key canonical JSON (`contracts_schema::canonical_json_sha256`).
4. **Honest soundness invariants**:
   - `allow_axioms` and `allow_holes` MUST be `false` (`0/0` dual-kernel axioms/holes across `antt` and `antt-core`).
   - `progress.discharged_by_safety` MUST be `false`.
   - `unconditional_proved` MUST be `false` whenever any `unverified-tcb` boundary, `assumed-boundary` target, external assumption, external attestation, or pinned runtime/kernel TCB library exists.

---

## 1. Project & C++ Verification Manifests

### 1.1 `contracts.toml` (`contracts_schema::ContractsConfig`)

- **Format**: TOML (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1` (no `kind` field)
- **Source**: `rust/crates/contracts-schema/src/config.rs`

| Section / Field | Type | Required | Fail-Closed Invariants |
| --- | --- | --- | --- |
| `schema_version` | `u32` | Yes | Must strictly be `1`. |
| `[project]` | table | Yes | `name` non-empty; `language` in `{"cpp", "rust"}`; `source_roots` non-empty normalized relpaths; optional `upstream_readonly` (non-empty) and `exclude_prefixes` (normalized relpaths). |
| `[toolchain]` | table | Yes | `image` safe non-empty OCI ref (no leading `-`, whitespace, or control chars); `lock_file` normalized relpath; **`antt_kernel == "both"`**; **`allow_axioms == false`**; **`allow_holes == false`**. |
| `[boundaries]` | table | Yes | `registry` normalized relpath; `require_canonical` (`bool`, default `true`). |
| `[profiles.<id>]` | map | Yes (non-empty) | Non-empty profile IDs; optional `std`, `mode`, `compile_commands` (normalized relpath), `target_triple`, `features` (non-empty names), `cargo_profile`, `cfgs` (no whitespace/control chars), `rustflags` (no control chars). |
| `[features]` | table | No | `strategy` in `{"exhaustive", "interference-components", "per-crate-exhaustive", "user-pinned", "t-wise", "explicit"}`; `max_component_size` in `1..=16` (default `6`); `max_builds_per_profile >= 1` (default `64`); `t_wise_strength` in `2..=6` (only valid when `strategy = "t-wise"`); `equivalence_mode` in `{"mir-and-normalized-elf", "strict-byte-hash"}`; `target_kinds` subset of `{"lib", "proc-macro", "bin", "example", "bench"}`; each `mutually_exclusive` group has `>= 2` non-empty names. |
| `[usage]` | table | No | Optional `consumer_name`, `features`, `no_default_features`, `pin_features` (default `true`), `consumer_manifest` (normalized relpath), `entrypoints`, `crates`. |
| `[progress]` | table | No | **`discharged_by_safety == false`** (rejected if `true`); optional `[progress.defaults]` with `async_premises` strictly limited to Tier 1 `{"runnable_eventually_polled", "wake_eventually_delivered"}` and optional non-empty `boundary_id`. |
| `[budgets]` | table | No | `max_cold_elapsed_ms >= 1`, `max_warm_elapsed_ms >= 1`, `max_peak_memory_kib >= 1`, `min_warm_cache_hit_rate` and `max_incremental_reverified_ratio` finite in `[0.0, 1.0]`. |
| `[exec.pilots.<name>]` | map | No | `header`, `sidecar`, `harness`, `models_dir` normalized relpaths; `profiles` non-empty and every profile MUST exist in `[profiles]`. |

### 1.2 `contracts/cpp-project.toml` (`contracts_cpp::CppProjectConfig`)

- **Format**: TOML (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1` (default `1`, no `kind` field). Loaded from `<contracts_root>/contracts/cpp-project.toml` or `<contracts_root>/cpp-project.toml` under `--contracts-dir`.
- **Source**: `rust/crates/contracts-cpp/src/project.rs`, `rust/crates/contracts-schema/src/compositional.rs`

| Section / Field | Type | Required | Fail-Closed Invariants |
| --- | --- | --- | --- |
| `schema_version` | `u32` | Default `1` | Must strictly be `1`. |
| `[assets]` | table | Default | `antt_dir`, `antt_manifest`, `harnesses_dir`, `fixtures_dir`, `protocols_file`, plus SHA-256-pinned `harnesses`, `fixtures`, `fixture_metadata` (`{ name, sha256 }`). |
| `[boundaries]` | table | Default | `compiler_boundary_id` (default `"compiler/unchecked-codegen"`), `codegen_representation`, `require_canonical_registry`. |
| `[coverage]` | table | Default | `declared_profiles`, `unlisted_headers`, `scope_exclude_prefixes`. |
| `[profile_flags]` | table | Default | `common_file`, `common`, `mode_files`, `mode_flags`, `std_flag_prefix` (default `"-std=c++"`). |
| `[probes]` | table | Default | `primary_namespace_filter`, `extra_namespace_filters`, `generated_dependent_headers`, `generated_dependent_sources`, `header_redirects`, `private_header_owners`, `tracepoint_header_owners`, `generated_build_dirs`, `source_preambles`. |
| `[[subsystems]]`, `[suite]`, `[[core_areas]]`, `[[pilots]]`, `[matrix]`, `[reviewed_checks]` | tables/arrays | Default | Declarative target-repo configuration keeping `contracts-cpp` strictly generic. |
| `[[generated_sources]]` | array | Default `[]` | Each entry requires `generator` (e.g. `"ragel"`, `"protoc"`), `generator_input` (repo-relative path), `generated_path` (build-dir-relative under `<cmake-build-dir>/<profile>/`), `sidecar_path` (repo-relative under `contracts/`), and optional `translation_unit_anchor`. Fails closed if any input, generated file, sidecar, or TU anchor is missing, symlinked, or escapes containment; cryptographically binds BOTH `generator_input_sha256` and `generated_output_sha256` into `dual_binding_sha256`. |
| `[[verified_dependencies]]` | array | Default `[]` | Each entry (`VerifiedDependencySpec`) requires unique non-empty `name`, normalized relpath `bundle_path`, valid 64-hex `bundle_sha256`, and optional `library_path` + `library_elf_sha256` (must be specified together or both omitted; no `..` traversal; valid 64-hex digest). Duplicate `name` fails closed. |

---

## 2. Trust Boundaries & External Proof Attestations

### 2.1 `contracts/boundaries.toml` (`contracts_boundaries::BoundaryRegistry`)

- **Format**: TOML or JSON (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`; `kind` in `{"boundary-registry", "seastar-boundary-registry"}`
- **Source**: `rust/crates/contracts-boundaries/src/model.rs`, `validate.rs`, `diff.rs`

| Field | Type | Required | Fail-Closed Invariants |
| --- | --- | --- | --- |
| `schema_version` | `u32` | Yes | Must be `1`. |
| `kind` | `string` | Yes | `"boundary-registry"` (generic) or `"seastar-boundary-registry"` (canonical Seastar). |
| `repository` | `string` | Yes | Non-empty repository identifier. |
| `[scope]` | table | Yes | Non-empty `policy_statement`; optional `branch` and `declared_profiles`. |
| `[verdict_vocabulary]` | table | Optional (required for Seastar) | `all`, `allowed_for_boundaries`, `unconditionally_forbidden_for_boundaries == ["proved"]`, `annotation_readiness_separate == ["ready", "pending"]`. |
| `[[categories]]` | array | Yes (non-empty) | Unique IDs from the permitted category allowlist (`impossibility`, `ffi`, `syscall_and_kernel`, `compiler_and_toolchain`, `callback_and_policy`, `generated_and_unexamined`, or the 5 ordered Seastar canonical categories). |
| `[[entries]]` | array | Yes (non-empty) | Unique `id`; `boundary_kind` in `{"external-trusted-component", "impossible-unconditional-guarantee", "unverified-toolchain", "generated-code-boundary", "unexamined-configuration-dimension"}`; optional `boundary_class` in `{"unverified-tcb", "specification-premise"}`; non-empty `sources` (`scope` in `{"whole-file", "symbol-scoped"}`), `target_patterns`, `rationale`, `strongest_achievable_guarantee`, `required_assumptions` (from 11 allowed categories), `allowed_verdicts` (**NEVER `"proved"`**), `forbidden_verdicts` (**MUST contain `"proved"`**), `progress_policy` (**`discharged_by_safety == false`**, **`requires_separate_progress_premises == true`**). |
| `[[external_attestations]]` | array | Default `[]` | Optional inline `ExternalProofAttestation` records (schema below). |

**`unverified-tcb` vs `specification-premise` Rules:**
- Only `boundary_kind = "impossible-unconditional-guarantee"` may classify as `specification-premise` (and defaults to it when `boundary_class` is omitted).
- All external/toolchain/generated/unexamined boundary kinds default to `unverified-tcb` and **cannot be downgraded** to `specification-premise` (rejected by both `boundaries validate` and `boundaries diff`).
- Any active `unverified-tcb` entry forces whole-repo `unconditional_proved = false` and caps any matching target at `conditional` (never `proved`).
- `boundaries diff` fails closed on dropped entries/categories, changed `boundary_kind`, downgraded `boundary_class`, hollowed `sources`/`target_patterns`/`required_assumptions`, loosened `allowed_verdicts`/`forbidden_verdicts`, or weakened `progress_policy`.

### 2.2 `ExternalProofAttestation` (`[[external_attestations]]` / `contracts/attestations/*.toml`)

- **Format**: TOML or JSON (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1` (default), `kind = "external-proof-attestation"` (default)
- **Source**: `rust/crates/contracts-boundaries/src/attestation.rs`

| Field | Type | Required | Fail-Closed Invariants |
| --- | --- | --- | --- |
| `schema_version` / `kind` | `u32` / `string` | Default `1` / `"external-proof-attestation"` | Exact match required. |
| `id`, `library_name`, `soname`, `upstream_revision`, `proof_artifact_uri` | `string` | Yes | Must all be non-empty. |
| `library_elf_sha256`, `proof_receipt_sha256` | `string` | Yes | Valid lowercase 64-hex SHA-256 digests. |
| `prover_system` | enum | Yes | One of `saw`, `coq`, `kani`, `cbmc`, `isabelle`, `lean`, `verus`, `antt`. |
| `verified_symbols` | `AttestedAbiSymbol[]` | Yes (non-empty) | Each entry requires non-empty `symbol_name`, `signature`, non-empty `guaranteed_properties`, and optional `caller_preconditions`. |
| `residual_assumptions` | `string[]` | Default `[]` | Honestly preserves hardware, prover TCB, and build assumptions. |
| `unconditional_proved` | `bool` | Default `false` | **MUST strictly be `false`**; setting `true` fails closed unconditionally. |

---

## 3. Linux Kernel ABI, Live Conformance & 3rd-Party Kernel Slices

### 3.1 `contracts/kernel-abi.toml` (`contracts_boundaries::kernel_abi::KernelAbiContract`)

- **Format**: TOML (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`, `kind = "kernel-abi-contract"`
- **Source**: `rust/crates/contracts-boundaries/src/kernel_abi/model.rs`, `validate.rs`

| Field | Type | Required | Fail-Closed Invariants |
| --- | --- | --- | --- |
| `schema_version` / `kind` | `u32` / `string` | Yes | Strictly `1` and `"kernel-abi-contract"`. |
| `repository` | `string` | No | Optional repository identifier. |
| `target_os` | `string` | Yes | Must be `"linux"`. |
| `target_arch` | `string` | Yes | Must be `"x86_64"` or `"aarch64"`. |
| `supported_arches` | `string[]` | Default `[]` | Unique entries from `{"x86_64", "aarch64"}`. |
| `seccomp_default_action` | `string` | No | When set, MUST be fail-closed: `SCMP_ACT_ERRNO`, `SCMP_ACT_KILL_PROCESS`, or `SCMP_ACT_KILL` (**NEVER `SCMP_ACT_ALLOW`**). |
| `seccomp_errno_ret` | `u32` | No | Optional errno returned by `SCMP_ACT_ERRNO`. |
| `[[syscalls]]` | `SyscallSpec[]` | Yes (non-empty) | Unique `^[a-z][a-z0-9_]*$` `name`; optional `nr_x86_64`/`nr_aarch64` (`<= 1023`, verified against canonical Linux syscall numbers, no duplicate numbers per arch); non-empty `preconditions`, `postconditions`, and known Linux `allowed_errnos`; optional `probe` (`eventfd2`, `timerfd`, `epoll`, `socketpair_nonblock`, `mmap_lifecycle`, `pread_pwrite`, `io_uring`, `linux_aio`, `futex`, `clock_gettime`) and `source_refs` (normalized relpaths). |
| `[[async_rings]]` | `AsyncRingSpec[]` | Default `[]` | `kind` in `{"io_uring", "linux_aio"}`; opcodes prefixed with `IORING_OP_` or `IOCB_CMD_`; requires minimum syscalls (`io_uring_setup`+`io_uring_enter` or `io_setup`+`io_submit`+`io_getevents`+`io_destroy`) to be declared in `[[syscalls]]`; boolean safety flags (`requires_buffer_pinned_until_completion`, `cq_overflow_no_silent_drop`, `cancel_posts_deterministic_cqe`), optional `requires_o_direct_alignment`, `allowed_completion_errnos`. |

### 3.2 `KernelConformanceReceipt`

- **Format**: Canonical JSON
- **Version / Kind**: `schema_version = 1`, `kind = "kernel-conformance-receipt"`
- **Source**: `rust/crates/contracts-boundaries/src/kernel_abi/model.rs`, `conformance.rs`
- **Required fields**: `schema_version`, `kind`, `contract_sha256`, `kernel_release`, `kernel_version`, `arch`, `kernel_identity_sha256`, `allow_sandbox_skip`, `probes` (`ProbeResult[]` with `status` in `{"passed", "failed", "unavailable-in-sandbox"}`), `abi_checks` (`AbiCheckResult[]`), `passed`, `fingerprint` (optional `kernel_build_id`, `host_metadata`).
- **Fail-closed invariants**:
  - `fingerprint` is the canonical JSON SHA-256 over all receipt fields (excluding `fingerprint`); any 1-byte tamper fails `verify_conformance_receipt_fingerprint`.
  - `passed` is `true` only when all `abi_checks` pass and every probe is `passed` (or `unavailable-in-sandbox` strictly when `allow_sandbox_skip == true` — skipped probes never forge `passed`).
  - Zero runtime dependency on Clang or AnTT.

### 3.3 `ThirdPartyKernelSliceReceipt`

- **Format**: Canonical JSON
- **Version / Kind**: `schema_version = 1`, `kind = "third-party-kernel-slice-receipt"`
- **Source**: `rust/crates/contracts-boundaries/src/kernel_abi/slice.rs`
- **Required fields**: `schema_version`, `kind`, `project_name`, `consumer_contract_sha256`, `static_report_kind`, `static_report_sha256`, `static_report_fingerprint`, `upstream_git_revision` (40-hex), `upstream_dirty`, `source_file_sha256s`, `sidecar_sha256s`, `verified_target_count`, `proved_pure_targets`, `conditional_tcb_targets`, `dual_kernel_axioms_count`, `dual_kernel_holes_count`, `unverified_tcb_boundaries`, `specification_premises`, `residual_tcb_boundary_ids`, `live_receipt_sha256`, `live_receipt_fingerprint`, `kernel_release`, `kernel_version`, `kernel_arch`, `kernel_identity_sha256`, `live_probes_passed`, `live_probes_total`, `overall_verdict`, `unconditional_proved`, `progress_discharged_by_safety`, `passed`, `violations`, `fingerprint` (optional `consumer_repository`, `compile_commands_sha256`, `contracts_dir_sha256`, `kernel_build_id`).
- **Fail-closed invariants**:
  - Re-verifies `KernelConformanceReceipt` fingerprint, `contract_sha256 == consumer_contract_sha256`, and `live_receipt.passed == true`.
  - Scans Mode A static report recursively to reject any `allow_axioms_used == true`, `allow_holes_used == true`, or `dual_kernel_passed == false`.
  - Rejects dirty upstream checkouts (`upstream_dirty == true`), revision/kernel-release mismatches, unproved targets, and live on-disk source/sidecar SHA-256 drift when `--source-root` or `--contracts-dir` is provided.
  - Enforces `progress_discharged_by_safety == false` and seals the full receipt with `fingerprint`.

---

## 4. Whole-Binary Deployment & Runtime TCB Manifests

### 4.1 `contracts/deployment-manifest.toml` (`contracts_boundaries::deployment::DeploymentManifest`)

- **Format**: TOML (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`, `kind = "deployment-manifest"`
- **Source**: `rust/crates/contracts-boundaries/src/deployment/model.rs`, `validate.rs`

| Field | Type | Required | Fail-Closed Invariants |
| --- | --- | --- | --- |
| `schema_version` / `kind` | `u32` / `string` | Yes | Strictly `1` and `"deployment-manifest"`. |
| `repository` | `string` | No | Optional repository identifier. |
| `target_arch` | `string` | Yes | `"x86_64"` or `"aarch64"`. |
| `[compiler]` | `CompilerPin` | Yes | Non-empty `name` and `version`. |
| `build_profile` | `string` | Yes | Non-empty build profile label. |
| `build_flags` | `string[]` | Yes | Must not contain flags contradicting `target_arch` (e.g., `--target=aarch64` on `x86_64`). |
| `[platform]` | `DeploymentPlatform` | Yes | Non-empty `os_name` and `kernel_release`; optional `aws_ami_id` matching `^ami-[0-9a-f]{8,17}$`, `kernel_build_id` (`<16..128 hex>` or `sha256:<64-hex>`), `kernel_conformance_receipt`, and `kernel_conformance_receipt_sha256` (64-hex). |
| `[[linked_libraries]]` | `PinnedDynamicLibrary[]` | Default `[]` | Each entry requires `soname`, `path`, 64-hex `elf_sha256`, `trust_status` in `{"composed-verified", "external-attested", "pinned-tcb"}`, optional `pinned_symbols` and `caller_abi_contracts`. |
| `[[static_archives]]` | `PinnedStaticArchive[]` | Default `[]` | Each entry requires `name`, `path`, 64-hex `archive_sha256`, `trust_status`, optional `pinned_symbols` and `caller_abi_contracts`. |
| `eliminated_unexamined_boundaries` | `string[]` | Default `[]` | Strictly restricted to `{"unexamined/architectures-and-compilers", "unexamined/optional-build-modes-and-features"}`. |
| `[[external_attestations]]`, `external_attestation_files`, `dependency_import_receipts` | arrays | Default `[]` | Every `external-attested` linked library/archive MUST resolve to a validated `ExternalProofAttestation` with an exact `library_elf_sha256` match. |

### 4.2 `BinaryDeploymentCertificate`

- **Format**: Canonical JSON
- **Version / Kind**: `schema_version = 1`, `kind = "binary-deployment-certificate"`
- **Source**: `rust/crates/contracts-exec/src/deployment.rs`
- **Required fields**: `schema_version`, `kind`, `passed`, `unconditional_proved`, `progress_discharged_by_safety`, `manifest_sha256`, `target_arch`, `compiler`, `build_profile`, `build_flags`, `build_flags_sha256`, `platform`, `binary` (`AuditedBinarySummary`: SHA-256, ELF type/machine, PIE, `entry_in_executable_segment`, `has_nonexec_stack`, `has_gnu_relro`, `has_wx_segment`, `dt_needed`, relocations, `.comment`, DWARF info), `can_link_passed`, `linked_libraries` (`AuditedDynamicLibrary[]`), `scoped_evidence_checked`, `linked_target_count`, `direct_elf_symbol_count`, `inlined_dwarf_subprogram_count`, `uninstantiated_template_unit_count`, `eliminated_unexamined_boundaries`, `remaining_tcb_boundaries`, `certificate_fingerprint` (optional `static_archives`, `kernel_conformance`, `scoped_evidence_sha256`, `violations`).
- **Fail-closed invariants**:
  - Parses raw ELF64 bytes directly (zero shell-out to `readelf`/`ldd`/`objdump`), checking W^X hygiene, non-executable `PT_GNU_STACK`, `PT_DYNAMIC` ↔ `.dynamic` consistency, exact binary & `.so`/`.a` SHA-256 pins, compiler `.comment`/`.debug_str` flags, and WS-2 `KernelConformanceReceipt` digest/fingerprint.
  - Enforces **`uninstantiated_template_unit_count == 0`** across scoped M2 bindings.
  - Enforces `progress_discharged_by_safety == false`, keeps `unconditional_proved == false` whenever any residual TCB boundary remains, and seals the certificate with `certificate_fingerprint`.

### 4.3 `AuditedTcbManifest` (Runtime TCB Manifest)

- **Format**: Canonical JSON (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`, `kind = "audited-runtime-tcb-manifest"`
- **Source**: `rust/crates/contracts-boundaries/src/tcb_manifest.rs`
- **Required fields**: `schema_version`, `kind`, `target_arch`, `build_profile`, `deployment_manifest_sha256`, `platform`, `unconditional_proved`, `counts` (`TcbManifestCounts`: `total_linked_binaries`, `composed_verified_count`, `external_attested_count`, `pinned_tcb_count`, `residual_tcb_count`), `composed_verified` (`ComposedVerifiedTcbEntry[]`), `external_attested` (`ExternalAttestedTcbEntry[]`), `pinned_tcb` (`PinnedTcbEntry[]`), `residual_platform_tcb`, `manifest_fingerprint` (optional `repository`).
- **Fail-closed invariants**:
  - Partitions **every** linked `.so` and `.a` from `deployment-manifest.toml` into exactly one of three mutually exclusive buckets (`composed_verified_count + external_attested_count + pinned_tcb_count == total_linked_binaries`):
    1. `composed-verified`: backed by a sealed WS-3 `DependencyImportReceipt` + exact ELF/archive SHA-256,
    2. `external-attested`: backed by a validated WS-7 `ExternalProofAttestation` + exact ELF/archive SHA-256,
    3. `pinned-tcb`: minimal residual runtime/system library pinned by exact ELF SHA-256.
  - With `--verify-live-files`, checks ELF/archive magic (`\x7fELF` or `!<arch>\n`) and exact on-disk SHA-256 for every entry.
  - `unconditional_proved` is ALWAYS `false` for real OS deployments; sealed by `manifest_fingerprint`.

---

## 5. Two-Phase Replay & Compositional FFI Proof Bundles

### 5.1 `BundleManifest` (`bundle.json`)

- **Format**: Canonical JSON (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`, `kind = "contracts-replay-bundle"`
- **Source**: `rust/crates/contracts-incremental/src/bundle.rs`, `rust/crates/contracts-schema/src/compositional.rs`
- **Required fields**: `schema_version`, `kind`, `created_at`, `proof_scope`, `strategy`, `toolchain` (`ToolchainIdentity`: `image`, `lock_file`, `lock_sha256`, `antt_kernel == "both"`, `allow_axioms == false`, `allow_holes == false`, `toolkit_digest`), `boundary_registry_path`, `boundary_registry_sha256`, `boundary_entry_count`, `profiles` (`BTreeMap<String, BundledProfileConfig>`), `files` (`BTreeMap<String, BundledFileRecord>`), `targets` (`BundledTargetVerdict[]`), `overall_verdict`, `progress` (`ProgressRecord`), `bundle_sha256` (optional `source_revision`, `source_dirty`, `project_manifest_path`, `project_manifest_sha256`, `telemetry`, `abi_exports`, `library_artifacts`).
- **Compositional FFI extensions**:
  - `abi_exports` (`ExportedAbiSymbol[]`): `symbol_name`, `linkage` (`"C"` or `"C++"`), canonicalizable `signature`, `verdict` (strictly `proved` or `conditional` only — unverified/non-implemented verdicts fail closed), `requires`, `ensures`, `source_file` (normalized relpath), `source_sha256`, `antt_receipt_sha256`, `residual_boundary_ids` (MUST be empty when `verdict == "proved"`).
  - `library_artifacts` (`PinnedLibraryArtifact[]`): `name`, `path` (no `..` traversal), 64-hex `elf_sha256`, `arch`.
- **Fail-closed invariants**:
  - Every pinned file's SHA-256 and every target's `target_sha256` (computed excluding ephemeral `cache_hit`) are re-verified on inspect/replay.
  - `bundle_sha256` seals the entire manifest via streaming canonical JSON hashing.
  - Rejects symlinks, cross-profile swaps, stage conflation, `progress.discharged_by_safety == true`, and `#219` boundary promotion.

### 5.2 `DependencyImportReceipt`

- **Format**: Canonical JSON (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`, `kind = "contracts-dependency-import-receipt"`
- **Source**: `rust/crates/contracts-schema/src/compositional.rs`
- **Required fields**: `schema_version`, `kind`, `bundle_path`, `bundle_sha256`, `imported_at`, `overall_verdict`, `unconditional_proved`, `progress`, `verified_symbols` (`ImportedAbiSymbol[]`), `verified_libraries` (`VerifiedLibraryReceipt[]`), `residual_boundary_ids`, `receipt_sha256`.
- **Fail-closed invariants**:
  - Rejects tampered `bundle_sha256` or `receipt_sha256`, missing/invalid `antt_receipt_sha256`, non-importable exported verdicts, 1-byte library ELF/archive tampering under `--verify-library`, C/C++ ABI signature drift against `--expected-symbol <SYM:SIG>`, and any silent dropping of `residual_boundary_ids`.
  - Any non-empty `residual_boundary_ids` or `conditional` symbol caps `overall_verdict = "conditional"` and `unconditional_proved = false`.

---

## 6. 6-Axis Verification Scorecard & eBPF Witness

### 6.1 `VerificationScorecard` (`contracts scorecard`)

- **Format**: Canonical JSON (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`, `kind = "verification-coverage-scorecard"`
- **Source**: `rust/crates/contracts-gate/src/scorecard.rs`
- **Required fields**:
  - Header: `schema_version`, `kind`, `project_name`, `language`, optional `source_revision`, `fingerprint`.
  - `breadth` (`BreadthMetrics`): `total_targets`, `implemented_definitions`, `checked_targets`, `missing_targets`, `inventory_coverage_pct`, `definition_coverage_pct`, `declared_profiles`, `examined_profiles`, `unexamined_profiles`.
  - `depth` (`DepthMetrics`): `l0_declaration_only`, `l1_exits`, `l1_ownership`, `l1_source_safety`, optional `l2_spec_richness`, `l2_concrete_implementable_pct`, `l2_provenance` (`SpecProvenanceSummary`: `inferred`, `independent`, `rfc`, `bug_regression`, `unspecified`), and `independent_spec_ratio`, `l3_source_contracts`, `l3_structural_ast_audits`, `l3_semantic_vc_proved`, `unlowered_clause_count`, `l3_member_equations`, `l3_finite_decisions`, `l4_source_and_preservation`, `l4_preservation_only`, `l4_production_projections`, `l4_matrix_pilots`, `l4_matrix_replayed_receipts`, optional `l4_matrix_extra_checks`.
  - `progress` (`ProgressMetrics`): `discharged_by_safety`, `tier0_and_tier1_progress_facts`, optional `tier0_per_profile_min`/`tier1_per_profile_min`, `tier2_protocols`, `tier2_omission_lassos`, `tier2_antt_theorems`.
  - `trust` (`TrustMetrics`): `allow_axioms_used`, `allow_holes_used`, optional `closure_closed_acyclic_min`/`closure_closed_well_founded_min`/`closure_closed_concurrent_protocol_min`/`closure_ratio_pct`, `boundary_entry_count`, `unverified_tcb_boundaries`, `specification_premises`, `boundary_violation_count`, `imported_verified_dependencies`, optional `residual_dependency_boundaries`, `proved_pure_targets`, `conditional_tcb_targets`, `unconditional_proved`, `overall_verdict`, `whole_project_complete`.
  - Rust source reports populate `rust_profiles` by profile name. Each entry contains `receipt_sha256`, `target_count`, `targets_sha256`, `specifications`, `builds`, `counts` and `targets`. Each compiler digest in `builds` identifies its Cargo invocation, `target_count`, dimension counts and a `source` summary with the proved and conditional target counts, L1 breakdown and `tier2_protocols`. Each compiler target ID in `targets` identifies its `compiler_sha256`, `qualified_name`, `source_file`, primary `domain`, `specification` and `dimensions`. A nonblank verifier message appears once as the target's optional `diagnostic` string. Compact comparison baselines omit `targets` and retain their digest.
  - Each Rust target also records `delegations`. Its `sites` list keeps the caller, basic block, cleanup flag, normal successor and unwind action. Tail calls remain open with a null normal successor and `unwind` set to `caller`. Resolved edges include the callee definition and provider. A `shim` digest binds the instantiated type and MIR to its outgoing sites. `arguments_sha256` binds the compiler's call arguments where available. The profile's `dependencies` counts interaction sites, cleanup sites, closure invocations and shims separately. Workspace proof counts use individual call and destructor sites.
  - Both `dimensions` and `counts` have `safety`, `functional`, `progress`, `specification_adequacy` and `executable_preservation` entries. Each obligation records `applicable`, `status`, `assumptions` (boundary or scheduling), and `proofs` keyed by receipt SHA-256 with the checked theorems. Outstanding obligations require a nonblank `reason` string. Proved and conditional obligations omit it. The aggregate records `proved`, `conditional`, `outstanding`, `assumptions` (premise occurrences) and `errors` (violated, unsupported or tool-error outcomes among the outstanding obligations). See [Rust target scorecards](verification-metrics.md#rust-target-scorecards).
  - `adequacy` (`Adequacy`) records `candidates`, `accepted`, `approvals`, `stale_approvals`, `independent_evidence`, `satisfiable`, `non_vacuous`, `implication_proved`, `required_mutations`, `detected_mutations`, `source_proved`, `executable_proved`, `conflicts` and `unsupported`. See [verification metrics](verification-metrics.md) for their interpretation.
  - `integrity` (`IntegrityMetrics`): optional `replay_equivalent`, `warm_cache_hit_rate`, `cold_elapsed_ms`, `warm_elapsed_ms`, `cold_peak_memory_kib`, `warm_peak_memory_kib`, `all_timing_and_memory_budgets_passed`, `vc_bug_refutation_rate`, `vc_benchmark_cases_refuted`, `vc_benchmark_cases_total`, and `vc_refutation_summary` (`VcRefutationSummary`: `suite_name`, `total`, `buggy_refuted`, `fixed_verified`, `vc_bug_refutation_rate`, `fixed_pass_rate`, `dual_kernel_verified_cases`, optional `report_fingerprint`).
- With `--rust-limits`, the CLI wraps the sealed `scorecard` with `limit_checks`, optional live `budget_checks` by profile and optional `comparison`. Each proof check contains `scope`, `dimension`, `metric`, `actual`, `denominator`, `required`, `passed` and optionally `example_target`. For percentages, `actual` is the numerator. An unavailable measurement has `actual: null` and fails the check.
- **Fail-closed invariants**:
  - Scans every input verify, matrix, and `--vc-benchmark` JSON tree recursively; rejects the entire scorecard if any `discharged_by_safety == true`, `progress_discharged_by_safety == true`, `allow_axioms_used == true`, or `allow_holes_used == true` appears anywhere.
  - Validates `--vc-benchmark` (`vc-refutation-benchmark-report`) totals, case counts, `buggy_model_verified == true` for every claimed refutation, and exact `buggy_refuted / total` / `fixed_verified / total` ratios; rejects forged or inconsistent benchmark summaries fail-closed.
  - Keeps `l0_declaration_only` strictly disjoint from executable L1/L3/L4 counts.
  - Rejects `unconditional_proved == true` whenever `unverified_tcb_boundaries > 0`.
  - Supports both C++ (`cpp-full-verification-report` / `coverage-gate-report`) and native Rust (`contracts-verification-report` + `exec rust` M2 receipts).

### 6.2 `VcBenchmarkReport` (`vc-refutation-benchmark-report`)

- **Format**: Canonical JSON (`#[serde(deny_unknown_fields)]`)
- **Version / Kind**: `schema_version = 1`, `kind = "vc-refutation-benchmark-report"`
- **Source**: `rust/crates/contracts-verify/src/vc/benchmark.rs`
- **Required fields**: `schema_version`, `kind`, `suite_name`, `total`, `buggy_refuted`, `fixed_verified`, `vc_bug_refutation_rate`, `fixed_pass_rate`, `dual_kernel_verified_cases`, `allow_axioms_used` (`false`), `allow_holes_used` (`false`), `progress_discharged_by_safety` (`false`), `cases` (`VcBenchmarkCaseOutcome[]` with `id`, `family`, `engine`, `spec_provenance`, `buggy_symbol`, `fixed_symbol`, `buggy_status`, `buggy_refuted`, `buggy_model_verified`, `buggy_counterexamples`, `buggy_lasso_present`, `fixed_status`, `fixed_verified`, `fixed_theorem_strength`, `fixed_progress_discharged_by_safety`, `fixed_antt_receipt_sha256`, `fixed_antt_axioms_none_count`, `fixed_antt_theorem_count`, `fixed_antt_dual_kernel_passed`, optional `diagnostic`), `fingerprint`.
- **Fail-closed invariants**:
  - Every `buggy_refuted == true` case MUST carry concrete counterexamples verified by `eval_vc_under_model == ModelEvalOutcome::ViolatesGoal` (`buggy_model_verified == true`) and non-empty failing CFG paths.
  - Every `fixed_verified == true` case MUST verify with `TheoremStrength::SemanticVcProved` and `0/0` dual-kernel AnTT (`fixed_antt_axioms_none_count == fixed_antt_theorem_count`, `fixed_antt_dual_kernel_passed == true`), and liveness fixtures enforce `fixed_progress_discharged_by_safety == Some(false)`.
  - Sealed with canonical SHA-256 `fingerprint` and consumable directly by `contracts scorecard --vc-benchmark <path>`.

### 6.3 `EbpfVerificationWitness` (`contracts exec ebpf`)

- **Format**: Canonical JSON
- **Version / Kind**: `schema_version = 1`, `kind = "ebpf-verification-witness"`
- **Source**: `rust/crates/contracts-exec/src/ebpf.rs`
- **Required fields**: `schema_version`, `kind`, `passed`, `object_path`, `object_sha256`, `program_section`, `program_symbols`, `bytecode_size`, `instruction_count`, `bytecode_sha256`, `allowed_helpers`, `invoked_helpers`, `packet_access_count`, `max_verified_packet_offset`, `stack_access_count`, `bounded_loop_count`, `exit_instruction_count`, `explored_states`, `witness_fingerprint` (optional `violations`).
- **Fail-closed invariants**:
  - Parses raw little-endian ELF64 relocatable objects (`ET_REL`, `EM_BPF = 247`) directly without external tools.
  - Enforces bounded packet/context (`<= 256B`) and stack (`<= 512B`) accesses, bounded forward CFG / finite loop termination (`DEFAULT_MAX_LOOP_ITERATIONS = 64`, `DEFAULT_MAX_EXPLORED_STATES = 8192`), deny-by-default BPF helper allowlist (`--allowed-helper`), zero unresolved external call relocations, and safe `EXIT` reachability with initialized `R0`.
  - Cryptographically binds both `object_sha256` and `bytecode_sha256` into `witness_fingerprint`.

---

## Related Documents

- [`contracts.toml` & `boundaries.toml` Manifest Reference](contracts-toml.md)
- [Quickstarts](quickstart.md)
- [CLI Reference](cli.md)
- [Verification Coverage Metrics](verification-metrics.md)
- [Bug-Slip Limits & Closed-Loop Refutation Workflow](bug-slip-limits.md)
- [`v0.1.0` Release Checklist](release-checklist.md)
