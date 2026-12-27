"""Comprehensive positive and fail-closed negative control tests for M2 executable coverage matrix (#210).

Exercises BOTH repositories (C++/Seastar all 6 Linux x86-64 profiles + Rust driver dev/release
with #185 feature-partition equivalence classes), live #201 LLVM IR dual-kernel receipts, clean
and incremental replay with telemetry, and real dual-kernel AnTT (`antt-core --kernel both`)
verification with ZERO axioms and ZERO holes.
"""

from __future__ import annotations

import copy
from dataclasses import replace
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from cpp_contracts.executable.llvm_ir import (
    DEFAULT_TOOLCHAIN_IMAGE,
    X86_64_LINUX_DATALAYOUT,
    X86_64_LINUX_TRIPLE,
    BuildProfile,
    attach_dual_kernel_replay,
    check_correspondence,
    generate_antt_obligations,
    parse_llvm_ir,
    scalar_convert_add_spec,
    verify_antt_obligations,
)
from cpp_contracts.executable.matrix import (
    COVERED_TARGET_TRIPLE,
    RUST_DRIVER_PROFILES,
    SEASTAR_PROFILES,
    BoundaryEntry,
    DeclaredConfiguration,
    ExcludedExtension,
    ExecutableMatrixSpec,
    LinkedDependencySpec,
    MatrixCell,
    MatrixCellCache,
    MatrixProofError,
    ProgressMetadata,
    PublicRootRequirement,
    StageEvidence,
    StageEvidenceChain,
    build_rust_feature_equivalence_justifications,
    compare_clean_and_incremental,
    compute_matrix_receipt_fingerprint,
    evaluate_matrix_clean,
    evaluate_matrix_incremental,
    generate_executable_matrix_obligations,
    make_concurrency_lowering_stage_evidence,
    make_equivalence_justification,
    make_linkage_loading_stage_evidence,
    make_llvm_ir_stage_evidence_from_201,
    make_rust_driver_profile,
    make_seastar_profile,
    make_source_stage_evidence,
    make_target_x86_64_stage_evidence,
    validate_executable_matrix_evidence,
    verify_executable_matrix_proof,
)
from cpp_contracts.shared.schema import canonical_digest


def _detect_antt_mode() -> tuple[bool, str | None]:
    if shutil.which("antt") and shutil.which("antt-core"):
        return True, None
    if shutil.which("podman"):
        probe = subprocess.run(
            ["podman", "image", "exists", DEFAULT_TOOLCHAIN_IMAGE],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if probe.returncode == 0:
            return True, DEFAULT_TOOLCHAIN_IMAGE
    return False, None


ANTT_AVAILABLE, CONTAINER_IMAGE = _detect_antt_mode()


SAMPLE_SCALAR_IR = f"""\
source_filename = "matrix_unit.ll"
target datalayout = "{X86_64_LINUX_DATALAYOUT}"
target triple = "{X86_64_LINUX_TRIPLE}"

define noundef range(i64 0, 4294967296) i64 @scalar_convert_add(i32 noundef %a, i32 noundef %b) unnamed_addr #0 {{
start:
  %_3 = add i32 %b, %a
  %_0 = zext i32 %_3 to i64
  ret i64 %_0
}}
"""


def _h(label: str) -> str:
    return canonical_digest(label)


def _dep(
    name: str,
    version: str,
    *,
    salt: str = "v1",
    is_external_ffi: bool = False,
    boundary_id: str | None = None,
) -> LinkedDependencySpec:
    return LinkedDependencySpec(
        name=name,
        version=version,
        abi_digest_sha256=_h(f"{name}:{version}:abi:{salt}"),
        symbol_table_sha256=_h(f"{name}:{version}:sym:{salt}"),
        content_sha256=_h(f"{name}:{version}:content:{salt}"),
        is_external_ffi=is_external_ffi,
        boundary_id=boundary_id,
    )


def _build_live_201_evidence(
    *,
    language: str,
    profile_id: str,
    opt_level: int,
    tmp_root: Path,
) -> dict:
    """Produce a genuine #201 LLVM IR correspondence evidence payload verified by both AnTT kernels."""
    compiler = "clang++" if language == "cpp" else "rustc"
    profile = BuildProfile(
        profile_id=profile_id,
        language=language,
        opt_level=opt_level,
        overflow_checks=(language == "rust" and opt_level == 0),
        compiler_name=compiler,
    )
    base_profile_id = "release" if opt_level >= 2 else "dev"
    base_spec = scalar_convert_add_spec(
        language,
        base_profile_id,
        source_correspondence_status="proved",
    )
    spec = replace(base_spec, profile=profile)
    mod = parse_llvm_ir(SAMPLE_SCALAR_IR)
    res = check_correspondence(spec, mod)
    assert res.llvm_refinement == "proved", f"unexpected #201 refinement failure: {res.violations}"
    proj_dir = tmp_root / f"llvm201_{language}_{profile_id.replace('+', 'p')}"
    gen = generate_antt_obligations(res, spec, proj_dir)
    receipt = verify_antt_obligations(gen, container_image=CONTAINER_IMAGE)
    assert receipt.status == "proved", f"#201 dual-kernel replay failed: {receipt.reason}\n{receipt.elaboration_log}"
    return attach_dual_kernel_replay(res, receipt, spec, mod)


def _build_cell_with_live_201(
    *,
    repo_kind: str,
    root_req: PublicRootRequirement,
    cfg: DeclaredConfiguration,
    llvm_201_evidence: dict,
    deps: tuple[LinkedDependencySpec, ...],
    m1_gate_digest: str,
    boundary_entries: tuple[BoundaryEntry, ...] = (),
    progress_premises: tuple[str, ...] = (),
    extra_assumptions: tuple[str, ...] = (),
    unresolved_relocs: tuple[str, ...] = ("R_X86_64_PLT32:allocator_malloc",),
    omit_symbols: tuple[str, ...] = (),
    claimed_outcome: str | None = None,
    annotation_status: str = "ready",
    artifact_salt: str = "",
) -> MatrixCell:
    fs = tuple(sorted(cfg.feature_set))
    src_in = _h(f"src:{repo_kind}:{root_req.public_root}:{cfg.configuration_id}:{artifact_salt}")
    mir_out = _h(f"mir:{repo_kind}:{root_req.public_root}:{cfg.configuration_id}:{artifact_salt}")
    llvm_out = llvm_201_evidence["extracted_facts"]["llvm_module_raw_sha256"]
    obj_out = _h(f"obj:{repo_kind}:{root_req.public_root}:{cfg.configuration_id}:{artifact_salt}")
    conc_out = _h(f"conc:{repo_kind}:{root_req.public_root}:{cfg.configuration_id}:{artifact_salt}")
    elf_out = _h(f"elf:{repo_kind}:{root_req.public_root}:{cfg.configuration_id}:{artifact_salt}")

    req_syms = root_req.required_symbols_for_features(fs)
    resolved_syms = tuple(s for s in req_syms if s not in set(omit_symbols))
    dep_map = {d.name: d.digest() for d in sorted(deps, key=lambda x: x.name)}

    stage_outcome = "conditional" if (boundary_entries or extra_assumptions or progress_premises) else "proved"
    prog = ProgressMetadata(
        outcome="conditional" if progress_premises else "unproved",
        discharged_by_safety=False,
        premises=progress_premises,
    )

    s_src = make_source_stage_evidence(
        public_root=root_req.public_root,
        configuration_id=cfg.configuration_id,
        profile_id=cfg.profile_axis.profile_id,
        feature_set=fs,
        source_input_sha256=src_in,
        verified_mir_sha256=mir_out,
        m1_coverage_gate_digest=m1_gate_digest,
        outcome="proved",
        annotation_status=annotation_status,
        assumptions=extra_assumptions,
    )
    s_llvm = make_llvm_ir_stage_evidence_from_201(
        copy.deepcopy(llvm_201_evidence),
        public_root=root_req.public_root,
        configuration_id=cfg.configuration_id,
        profile_id=cfg.profile_axis.profile_id,
        feature_set=fs,
        input_artifact_sha256=mir_out,
    )
    s_x86 = make_target_x86_64_stage_evidence(
        public_root=root_req.public_root,
        configuration_id=cfg.configuration_id,
        profile_id=cfg.profile_axis.profile_id,
        feature_set=fs,
        llvm_ir_input_sha256=llvm_out,
        object_elf_sha256=obj_out,
        outcome="proved",
        unresolved_relocations=unresolved_relocs,
    )
    s_conc = make_concurrency_lowering_stage_evidence(
        public_root=root_req.public_root,
        configuration_id=cfg.configuration_id,
        profile_id=cfg.profile_axis.profile_id,
        feature_set=fs,
        object_input_sha256=obj_out,
        lowered_object_sha256=conc_out,
        outcome=stage_outcome,
        progress=prog,
    )
    s_link = make_linkage_loading_stage_evidence(
        public_root=root_req.public_root,
        configuration_id=cfg.configuration_id,
        profile_id=cfg.profile_axis.profile_id,
        feature_set=fs,
        lowered_object_input_sha256=conc_out,
        final_elf_artifact_sha256=elf_out,
        linked_dependency_digests=dep_map,
        resolved_symbols=resolved_syms,
        resolved_relocations=unresolved_relocs,
        outcome=stage_outcome,
    )
    return MatrixCell(
        repo_kind=repo_kind,
        public_root=root_req.public_root,
        configuration_id=cfg.configuration_id,
        profile_axis=cfg.profile_axis,
        feature_set=fs,
        equivalence_class_id=cfg.equivalence_class_id,
        artifact_digest_sha256=elf_out,
        linked_dependencies=deps,
        stage_evidence=StageEvidenceChain(
            source=s_src,
            llvm_ir=s_llvm,
            target_x86_64=s_x86,
            concurrency_lowering=s_conc,
            linkage_and_loading=s_link,
        ),
        boundary_entries=boundary_entries,
        claimed_outcome=claimed_outcome,
        is_generated_impl=root_req.is_generated_impl,
    )


class TestExecutableCoverageMatrix(unittest.TestCase):
    """End-to-end positive and fail-closed negative control tests for #210."""

    _tmp_dir_obj: tempfile.TemporaryDirectory
    _tmp_root: Path
    _llvm201_cache: dict[tuple[str, str], dict]

    @classmethod
    def setUpClass(cls) -> None:
        if not ANTT_AVAILABLE:
            raise RuntimeError("AnTT dual-kernel toolchain not available (run inside 7702c5d1fda9)")
        cls._tmp_dir_obj = tempfile.TemporaryDirectory(prefix="cpp_contracts_matrix_test_")
        cls._tmp_root = Path(cls._tmp_dir_obj.name)
        cls._llvm201_cache = {}
        # Generate live #201 dual-kernel receipts for all 6 Seastar profiles + 2 Rust profiles!
        for pid in SEASTAR_PROFILES:
            opt = 0 if "debug" in pid else (1 if "dev" in pid else 2)
            cls._llvm201_cache[("cpp", pid)] = _build_live_201_evidence(
                language="cpp",
                profile_id=pid,
                opt_level=opt,
                tmp_root=cls._tmp_root,
            )
        for pid in RUST_DRIVER_PROFILES:
            opt = 0 if pid == "dev" else 2
            cls._llvm201_cache[("rust", pid)] = _build_live_201_evidence(
                language="rust",
                profile_id=pid,
                opt_level=opt,
                tmp_root=cls._tmp_root,
            )

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp_dir_obj.cleanup()

    # ------------------------------------------------------------------
    # Representative complete matrix builders (Seastar & Rust driver)
    # ------------------------------------------------------------------

    def _build_seastar_matrix(self) -> ExecutableMatrixSpec:
        m1_gate = _h("seastar:m1-coverage-gate:v1")
        b_openssl = BoundaryEntry(
            boundary_id="seastar-219-openssl-ffi",
            kind="external-trusted-component",
            component="openssl-libssl3",
            verdict="conditional",
            assumptions=("libssl.so.3 preserves TLS 1.3 handshake state machine and memory safety",),
            rationale="External C cryptography library (#219)",
        )
        b_gnutls = BoundaryEntry(
            boundary_id="seastar-219-gnutls-ffi",
            kind="external-trusted-component",
            component="gnutls-libgnutls30",
            verdict="conditional",
            assumptions=("libgnutls.so.30 preserves TLS record framing and memory safety",),
            rationale="External C cryptography library (#219)",
        )
        b_kernel = BoundaryEntry(
            boundary_id="seastar-219-kernel-io-uring",
            kind="impossible-unconditional-guarantee",
            component="linux-kernel-io_uring",
            verdict="conditional",
            assumptions=("Linux kernel io_uring completion ring delivers valid CQEs without corrupting shard memory",),
            rationale="Kernel syscall boundary (#219)",
        )

        roots = (
            PublicRootRequirement(
                public_root="seastar::tls::session::handshake",
                category="tls",
                required_symbols=("seastar_tls_handshake_entry",),
                feature_symbols={
                    "openssl": ("seastar_tls_openssl_handshake",),
                    "gnutls": ("seastar_tls_gnutls_handshake",),
                },
            ),
            PublicRootRequirement(
                public_root="seastar::rpc::protocol::make_client",
                category="rpc",
                required_symbols=("seastar_rpc_make_client", "seastar_rpc_serialize_frame"),
            ),
            PublicRootRequirement(
                public_root="seastar::http::httpd::handle_request",
                category="http",
                required_symbols=("seastar_http_handle_request", "seastar_json_encode_reply"),
            ),
            PublicRootRequirement(
                public_root="seastar::metrics::metric_groups::collect",
                category="metrics",
                required_symbols=("seastar_metrics_collect",),
                feature_symbols={"metrics": ("seastar_metrics_prometheus_export",)},
            ),
            PublicRootRequirement(
                public_root="seastar::gate::close",
                category="async-teardown",
                required_symbols=("seastar_gate_close_async", "seastar_gate_drop_holder"),
                requires_boundary_ids=("seastar-219-kernel-io-uring",),
            ),
        )

        # All 6 Linux x86-64 Seastar profiles (c++23/c++26 x dev/debug/release),
        # exercising BOTH openssl and gnutls providers!
        configs: list[DeclaredConfiguration] = []
        for idx, pid in enumerate(SEASTAR_PROFILES):
            tls_prov = "openssl" if idx % 2 == 0 else "gnutls"
            profile_axis = make_seastar_profile(pid)
            configs.append(
                DeclaredConfiguration(
                    configuration_id=f"{pid}+{tls_prov}+metrics",
                    profile_axis=profile_axis,
                    feature_set=(tls_prov, "metrics", "http", "json", "rpc"),
                    tls_provider=tls_prov,
                    equivalence_class_id=f"eq-{pid}-{tls_prov}",
                    is_representative=True,
                )
            )
        # Also add the complementary TLS provider for c++23-release so both TLS providers are tested on the same profile.
        configs.append(
            DeclaredConfiguration(
                configuration_id="c++23-release+gnutls+metrics",
                profile_axis=make_seastar_profile("c++23-release"),
                feature_set=("gnutls", "metrics", "http", "json", "rpc"),
                tls_provider="gnutls",
                equivalence_class_id="eq-c++23-release-gnutls",
                is_representative=True,
            )
        )

        cells: list[MatrixCell] = []
        for cfg in configs:
            tls_boundary = b_openssl if cfg.tls_provider == "openssl" else b_gnutls
            tls_dep = (
                _dep("libssl.so.3", "3.2.2", is_external_ffi=True, boundary_id=b_openssl.boundary_id)
                if cfg.tls_provider == "openssl"
                else _dep("libgnutls.so.30", "3.8.5", is_external_ffi=True, boundary_id=b_gnutls.boundary_id)
            )
            base_deps = (
                _dep("libseastar.a", "2026.1"),
                _dep("liburing.so.2", "2.6", is_external_ffi=True, boundary_id=b_kernel.boundary_id),
            )
            llvm_ev = self._llvm201_cache[("cpp", cfg.profile_axis.profile_id)]
            for r in roots:
                if r.category == "tls":
                    deps = base_deps + (tls_dep,)
                    b_entries = (b_kernel, tls_boundary)
                else:
                    deps = base_deps
                    b_entries = (b_kernel,)
                premises = (
                    ("seastar-reactor-fair-poll", "linux-io-uring-cqe-delivery")
                    if r.category in {"async-teardown", "tls", "rpc"}
                    else ()
                )
                cells.append(
                    _build_cell_with_live_201(
                        repo_kind="seastar",
                        root_req=r,
                        cfg=cfg,
                        llvm_201_evidence=llvm_ev,
                        deps=deps,
                        m1_gate_digest=m1_gate,
                        boundary_entries=b_entries,
                        progress_premises=premises,
                    )
                )

        excluded = (
            ExcludedExtension(
                extension_id="seastar-arch-aarch64",
                category="architecture-extension",
                dimension="aarch64-unknown-linux-gnu",
                status="unexamined",
                reason="M2 scope covers x86_64-unknown-linux-gnu only",
            ),
            ExcludedExtension(
                extension_id="seastar-os-darwin",
                category="architecture-extension",
                dimension="x86_64-apple-darwin",
                status="unsupported",
                reason="Seastar Linux io_uring/epoll backend only",
            ),
        )
        return ExecutableMatrixSpec(
            matrix_id="seastar-m2-complete-x86-64",
            repo_kind="seastar",
            m1_coverage_gate_digest=m1_gate,
            declared_configurations=tuple(configs),
            public_roots=roots,
            cells=tuple(cells),
            boundary_registry=(b_openssl, b_gnutls, b_kernel),
            excluded_extensions=excluded,
            runtime_overhead_budget_ns=50_000_000,
        )

    def _build_rust_driver_matrix(self) -> ExecutableMatrixSpec:
        m1_gate = _h("scylla-rust-driver:m1-coverage-gate:v1")
        partition_receipt = _h("scylla-rust-driver:feature-partition-185:v1")

        # Minimal valid #185 feature space (same schema used by cpp_contracts/verification/feature_partition.py!)
        # Here `scylla/default` implies `scylla/macros`, so requesting `--no-default-features --features scylla/macros,...`
        # and requesting default features + `...` share the exact same closure (justified equivalence class!).
        feature_space = {
            "target": COVERED_TARGET_TRIPLE,
            "packages": ["scylla"],
            "package_ids": {"scylla-pkg": "scylla"},
            "unstable": ["unstable-cloud", "unstable-host-listener"],
            "axes": [
                "scylla/default",
                "scylla/macros",
                "scylla/openssl-010",
                "scylla/rustls-023",
                "scylla/metrics",
                "scylla/chrono-04",
                "scylla/num-bigint-03",
                "scylla/secrecy-08",
            ],
            "external_axes": [
                "scylla/openssl-010",
                "scylla/rustls-023",
            ],
            "implications": {
                "scylla/default": ["scylla/default", "scylla/macros"],
                "scylla/macros": ["scylla/macros"],
                "scylla/openssl-010": ["scylla/openssl-010"],
                "scylla/rustls-023": ["scylla/rustls-023"],
                "scylla/metrics": ["scylla/metrics"],
                "scylla/chrono-04": ["scylla/chrono-04"],
                "scylla/num-bigint-03": ["scylla/num-bigint-03"],
                "scylla/secrecy-08": ["scylla/secrecy-08"],
            },
            "default_switch": [False, True],
            # Component {default, macros} has 8 raw / 3 distinct closures;
            # 6 independent singleton axes multiply by 2^6 = 64 -> 512 raw, 192 distinct.
            "requests": 512,
            "candidate_classes": 192,
        }

        b_openssl = BoundaryEntry(
            boundary_id="driver-219-openssl-010-ffi",
            kind="external-trusted-component",
            component="openssl-sys-0.9",
            verdict="conditional",
            assumptions=("OpenSSL C FFI respects Rust slice provenance and TLS state invariants",),
            rationale="External C TLS FFI (#219)",
        )
        b_tokio = BoundaryEntry(
            boundary_id="driver-219-tokio-kernel-epoll",
            kind="impossible-unconditional-guarantee",
            component="tokio-mio-epoll",
            verdict="conditional",
            assumptions=("Tokio runtime polls woken futures fairly under kernel epoll readiness",),
            rationale="OS kernel scheduler & socket readiness (#219)",
        )

        roots = (
            PublicRootRequirement(
                public_root="scylla::client::session::Session::query_unpaged",
                category="tls",
                required_symbols=("scylla_session_query_unpaged",),
                feature_symbols={
                    "openssl-010": ("scylla_tls_openssl010_connect",),
                    "rustls-023": ("scylla_tls_rustls023_connect",),
                },
            ),
            PublicRootRequirement(
                public_root="scylla::serialize::row::SerializeRow::serialize",
                category="serialization",
                required_symbols=("scylla_serialize_row_core",),
                feature_symbols={
                    "chrono-04": ("scylla_ser_chrono04_timestamp",),
                    "time-03": ("scylla_ser_time03_timestamp",),
                    "num-bigint-03": ("scylla_ser_bigint03_varint",),
                    "num-bigint-04": ("scylla_ser_bigint04_varint",),
                    "secrecy-08": ("scylla_ser_secrecy08_secret",),
                    "secrecy-10": ("scylla_ser_secrecy10_secret",),
                    "macros": ("scylla_derive_serialize_user_type",),
                },
                is_generated_impl=True,
            ),
            PublicRootRequirement(
                public_root="scylla::observability::metrics::Metrics::snapshot",
                category="metrics",
                required_symbols=("scylla_metrics_core_snapshot",),
                feature_symbols={"metrics": ("scylla_metrics_record_query",)},
            ),
            PublicRootRequirement(
                public_root="scylla::client::session::Session::drop_teardown",
                category="async-teardown",
                required_symbols=("scylla_session_async_drop_teardown",),
                requires_boundary_ids=("driver-219-tokio-kernel-epoll",),
            ),
        )

        dev_axis = make_rust_driver_profile("dev")
        rel_axis = make_rust_driver_profile("release")

        cfg_dev_openssl = DeclaredConfiguration(
            configuration_id="dev+openssl-010+metrics+ser-v1",
            profile_axis=dev_axis,
            feature_set=("chrono-04", "default", "macros", "metrics", "num-bigint-03", "openssl-010", "secrecy-08"),
            tls_provider="openssl-010",
            equivalence_class_id="eq-dev-openssl-default",
            is_representative=True,
        )
        # Equivalent Cargo request in the SAME #185 feature-partition equivalence class as cfg_dev_openssl
        # (`--features scylla/default,scylla/macros,...` has the exact same closure as `default=True`!)
        cfg_dev_openssl_alias = DeclaredConfiguration(
            configuration_id="dev+openssl-010+metrics+ser-v1+explicit-macros-alias",
            profile_axis=dev_axis,
            feature_set=("chrono-04", "default", "macros", "metrics", "num-bigint-03", "openssl-010", "secrecy-08"),
            tls_provider="openssl-010",
            equivalence_class_id="eq-dev-openssl-default",
            is_representative=False,
            representative_configuration_id=cfg_dev_openssl.configuration_id,
        )
        cfg_rel_rustls = DeclaredConfiguration(
            configuration_id="release+rustls-023+metrics+ser-v2",
            profile_axis=rel_axis,
            feature_set=("macros", "metrics", "num-bigint-04", "rustls-023", "secrecy-10", "time-03"),
            tls_provider="rustls-023",
            equivalence_class_id="eq-release-rustls",
            is_representative=True,
        )

        rep_configs = (cfg_dev_openssl, cfg_rel_rustls)
        all_configs = (cfg_dev_openssl, cfg_dev_openssl_alias, cfg_rel_rustls)

        cells: list[MatrixCell] = []
        justifications = []

        for cfg in rep_configs:
            llvm_ev = self._llvm201_cache[("rust", cfg.profile_axis.profile_id)]
            base_deps = (
                _dep("scylla-cql-1.0", "1.0.0"),
                _dep("tokio-1.43", "1.43.0", is_external_ffi=True, boundary_id=b_tokio.boundary_id),
            )
            tls_dep = (
                _dep("openssl-sys-0.9", "0.9.104", is_external_ffi=True, boundary_id=b_openssl.boundary_id)
                if cfg.tls_provider == "openssl-010"
                else _dep("rustls-0.23", "0.23.20")
            )
            for r in roots:
                deps = base_deps + (tls_dep,) if r.category == "tls" else base_deps
                b_entries = (b_tokio, b_openssl) if (r.category == "tls" and cfg.tls_provider == "openssl-010") else (b_tokio,)
                premises = (
                    ("tokio-scheduler-fairness", "epoll-wakeup-delivery")
                    if r.category in {"async-teardown", "tls"}
                    else ()
                )
                cell = _build_cell_with_live_201(
                    repo_kind="rust-driver",
                    root_req=r,
                    cfg=cfg,
                    llvm_201_evidence=llvm_ev,
                    deps=deps,
                    m1_gate_digest=m1_gate,
                    boundary_entries=b_entries,
                    progress_premises=premises,
                )
                cells.append(cell)

                # Build #185 feature-partition EquivalenceJustification for the alias config!
                if cfg.configuration_id == cfg_dev_openssl.configuration_id:
                    justs = build_rust_feature_equivalence_justifications(
                        feature_space=feature_space,
                        representative_cell=cell,
                        representative_defaults=True,
                        representative_raw_features=(
                            "scylla/openssl-010",
                            "scylla/metrics",
                            "scylla/chrono-04",
                            "scylla/num-bigint-03",
                            "scylla/secrecy-08",
                        ),
                        member_configs=(
                            (
                                cfg_dev_openssl_alias.configuration_id,
                                False,
                                (
                                    "scylla/default",
                                    "scylla/macros",
                                    "scylla/openssl-010",
                                    "scylla/metrics",
                                    "scylla/chrono-04",
                                    "scylla/num-bigint-03",
                                    "scylla/secrecy-08",
                                ),
                            ),
                        ),
                        root_requirement=r,
                        partition_receipt_sha256=partition_receipt,
                    )
                    justifications.extend(justs)

        excluded = (
            ExcludedExtension(
                extension_id="driver-arch-aarch64",
                category="architecture-extension",
                dimension="aarch64-unknown-linux-gnu",
                status="unexamined",
                reason="Architecture extension tracked separately from Linux x86-64 M2 scope",
            ),
            ExcludedExtension(
                extension_id="driver-unstable-cloud",
                category="unstable-feature-extension",
                dimension="scylla/unstable-cloud",
                status="unexamined",
                reason="Unstable Cargo feature excluded from stable M2 matrix",
            ),
            ExcludedExtension(
                extension_id="driver-unstable-host-listener",
                category="unstable-feature-extension",
                dimension="scylla/unstable-host-listener",
                status="unexamined",
                reason="Unstable Cargo feature excluded from stable M2 matrix",
            ),
        )
        return ExecutableMatrixSpec(
            matrix_id="scylla-rust-driver-m2-complete-x86-64",
            repo_kind="rust-driver",
            m1_coverage_gate_digest=m1_gate,
            declared_configurations=all_configs,
            public_roots=roots,
            cells=tuple(cells),
            equivalence_justifications=tuple(justifications),
            boundary_registry=(b_openssl, b_tokio),
            excluded_extensions=excluded,
            feature_partition_digest=partition_receipt,
            runtime_overhead_budget_ns=50_000_000,
        )

    def _build_pure_proved_matrix(self) -> ExecutableMatrixSpec:
        """Pure boundary-free synchronous matrix eligible for unconditional complete-proved."""
        m1_gate = _h("pure:m1-coverage-gate:v1")
        cfg = DeclaredConfiguration(
            configuration_id="release+pure",
            profile_axis=make_rust_driver_profile("release"),
            feature_set=(),
            tls_provider="none",
            equivalence_class_id="eq-pure",
            is_representative=True,
        )
        root = PublicRootRequirement(
            public_root="scylla::frame::scalar::convert_add",
            category="serialization",
            required_symbols=("scalar_convert_add",),
        )
        cell = _build_cell_with_live_201(
            repo_kind="rust-driver",
            root_req=root,
            cfg=cfg,
            llvm_201_evidence=self._llvm201_cache[("rust", "release")],
            deps=(_dep("scylla-cql-1.0", "1.0.0"),),
            m1_gate_digest=m1_gate,
            boundary_entries=(),
            progress_premises=(),
        )
        return ExecutableMatrixSpec(
            matrix_id="pure-sync-complete-proved",
            repo_kind="rust-driver",
            m1_coverage_gate_digest=m1_gate,
            declared_configurations=(cfg,),
            public_roots=(root,),
            cells=(cell,),
        )

    def _probe_antt(
        self,
        spec: ExecutableMatrixSpec,
        clean_report,
        name: str,
        *,
        incremental_report=None,
        allow_violated_probe: bool = False,
        claimed_verdict_override: str | None = None,
    ):
        proj_dir = self._tmp_root / f"antt_{name}"
        if proj_dir.exists():
            shutil.rmtree(proj_dir)
        gen = generate_executable_matrix_obligations(
            spec,
            clean_report,
            proj_dir,
            incremental_report=incremental_report,
            package=f"m_{name}",
            allow_violated_probe=allow_violated_probe,
            claimed_verdict_override=claimed_verdict_override,
        )
        receipt = verify_executable_matrix_proof(gen, container_image=CONTAINER_IMAGE)
        return gen, receipt

    # ------------------------------------------------------------------
    # Positive end-to-end tests (Seastar, Rust driver, pure proved)
    # ------------------------------------------------------------------

    def test_seastar_complete_matrix_clean_incremental_and_dual_kernel(self):
        spec = self._build_seastar_matrix()
        cache = MatrixCellCache()

        clean = evaluate_matrix_clean(spec, populate_cache=cache)
        self.assertEqual(clean.overall_verdict, "complete-conditional")
        self.assertEqual(clean.failures, ())
        self.assertTrue(clean.all_roots_covered)
        self.assertTrue(clean.all_handoffs_ok)
        self.assertTrue(clean.all_configs_bound_ok)
        self.assertTrue(clean.all_deps_pinned_ok)
        self.assertTrue(clean.all_symbols_complete_ok)
        self.assertTrue(clean.all_boundaries_honest_ok)
        self.assertTrue(clean.all_progress_separated_ok)
        self.assertTrue(clean.all_stage_evidence_ok)
        # All 6 Seastar profiles + complementary TLS config = 7 configs * 5 roots = 35 cells.
        self.assertEqual(clean.covered_cells_count, 35)
        self.assertEqual(clean.boundary_count, 3)
        self.assertEqual(clean.telemetry.cache_hits, 0)
        self.assertEqual(clean.telemetry.cache_misses, 35)
        self.assertEqual(clean.telemetry.reverified_cells, 35)
        self.assertGreater(clean.telemetry.verification_time_ms, 0.0)
        self.assertGreater(clean.telemetry.peak_memory_kib, 0)
        self.assertGreater(clean.telemetry.runtime_overhead_ns, 0)
        self.assertTrue(clean.telemetry.within_overhead_budget)

        # Incremental replay with warm cache must match clean replay semantically with 100% cache hits!
        incr = evaluate_matrix_incremental(spec, cache, clean_reference=clean)
        self.assertTrue(incr.incremental_matches_clean)
        self.assertEqual(incr.overall_verdict, "complete-conditional")
        self.assertEqual(incr.semantic_fingerprint(), clean.semantic_fingerprint())
        self.assertEqual(incr.telemetry.cache_hits, 35)
        self.assertEqual(incr.telemetry.cache_misses, 0)
        self.assertEqual(incr.telemetry.reverified_cells, 0)

        # Real dual-kernel AnTT replay (ZERO axioms, ZERO holes).
        gen, receipt = self._probe_antt(spec, clean, "seastar_pos", incremental_report=incr)
        self.assertEqual(receipt.status, "proved", f"{receipt.reason}\n{receipt.elaboration_log}\n{receipt.kernel_log}")
        self.assertEqual(receipt.overall_verdict, "complete-conditional")
        self.assertTrue(receipt.axioms_none)
        self.assertTrue(receipt.holes_zero)
        self.assertEqual(receipt.elaboration_exit_code, 0)
        self.assertEqual(receipt.kernel_exit_code, 0)
        self.assertIn("kernel: new", receipt.kernel_log)
        self.assertIn("kernel: proved", receipt.kernel_log)
        self.assertIn("axioms: none", receipt.kernel_log)

        ok, msg = validate_executable_matrix_evidence(
            receipt.to_dict(),
            expected_matrix_fingerprint=spec.matrix_fingerprint(),
            expected_report=clean,
            project_dir=gen.project_dir,
        )
        self.assertTrue(ok, msg)

    def test_rust_driver_complete_matrix_with_185_equivalence_and_dual_kernel(self):
        spec = self._build_rust_driver_matrix()
        cache = MatrixCellCache()

        clean = evaluate_matrix_clean(spec, populate_cache=cache)
        self.assertEqual(clean.overall_verdict, "complete-conditional")
        self.assertEqual(clean.failures, ())
        self.assertTrue(clean.all_roots_covered)
        self.assertTrue(clean.equiv_classes_justified)
        # 2 representative configs * 4 roots = 8 evaluated cells + 1 alias config * 4 roots = 4 justified equivs = 12 pairs.
        self.assertEqual(clean.required_pairs_count, 12)
        self.assertEqual(clean.covered_cells_count, 8)
        self.assertEqual(clean.covered_equivs_count, 4)
        self.assertEqual(clean.missing_pairs_count, 0)
        self.assertEqual(len(clean.excluded_extensions), 3)

        # Persist and reload cache from disk, then run incremental replay.
        cache_path = self._tmp_root / "rust_cache.json"
        cache.save(cache_path)
        reloaded = MatrixCellCache.load(cache_path)
        incr = evaluate_matrix_incremental(spec, reloaded, clean_reference=clean)
        self.assertTrue(incr.incremental_matches_clean)
        self.assertEqual(incr.telemetry.cache_hits, 8)
        self.assertEqual(incr.telemetry.reverified_cells, 0)

        gen, receipt = self._probe_antt(spec, clean, "rust_pos", incremental_report=incr)
        self.assertEqual(receipt.status, "proved", f"{receipt.reason}\n{receipt.elaboration_log}\n{receipt.kernel_log}")
        self.assertEqual(receipt.overall_verdict, "complete-conditional")
        self.assertTrue(receipt.axioms_none)
        self.assertTrue(receipt.holes_zero)

        ok, msg = validate_executable_matrix_evidence(
            receipt.to_dict(),
            expected_matrix_fingerprint=spec.matrix_fingerprint(),
            expected_report=clean,
            project_dir=gen.project_dir,
        )
        self.assertTrue(ok, msg)

    def test_pure_boundary_free_matrix_achieves_complete_proved(self):
        spec = self._build_pure_proved_matrix()
        clean = evaluate_matrix_clean(spec)
        self.assertEqual(clean.overall_verdict, "complete-proved")
        self.assertEqual(clean.boundary_count, 0)
        self.assertEqual(clean.assumptions, ())
        self.assertEqual(clean.progress_premises, ())

        gen, receipt = self._probe_antt(spec, clean, "pure_proved")
        self.assertEqual(receipt.status, "proved", receipt.reason)
        self.assertEqual(receipt.overall_verdict, "complete-proved")
        ok, msg = validate_executable_matrix_evidence(
            receipt.to_dict(),
            expected_matrix_fingerprint=spec.matrix_fingerprint(),
            expected_report=clean,
            project_dir=gen.project_dir,
        )
        self.assertTrue(ok, msg)

    # ------------------------------------------------------------------
    # Fail-closed negative controls (Python evaluator AND real AnTT!)
    # ------------------------------------------------------------------

    def test_negative_omit_feature_only_symbol_fails_closed(self):
        # Test across BOTH Rust driver (`metrics`, `rustls-023`) AND Seastar (`gnutls`)!
        rust_spec = self._build_rust_driver_matrix()
        mutated_cells = []
        target_root = "scylla::observability::metrics::Metrics::snapshot"
        target_cfg = "release+rustls-023+metrics+ser-v2"
        for cell in rust_spec.cells:
            if cell.public_root == target_root and cell.configuration_id == target_cfg:
                # Re-sign linkage stage with feature-only symbol `scylla_metrics_record_query` omitted.
                link = cell.stage_evidence.linkage_and_loading
                stripped_syms = tuple(s for s in link.resolved_symbols if s != "scylla_metrics_record_query")
                new_link = make_linkage_loading_stage_evidence(
                    public_root=link.public_root,
                    configuration_id=link.configuration_id,
                    profile_id=link.profile_id,
                    feature_set=link.feature_set,
                    lowered_object_input_sha256=link.input_artifact_sha256,
                    final_elf_artifact_sha256=link.output_artifact_sha256,
                    linked_dependency_digests=link.dependency_digests,
                    resolved_symbols=stripped_syms,
                    resolved_relocations=tuple(link.payload["resolved_relocations"]),
                    outcome=link.outcome,
                )
                cell = replace(cell, stage_evidence=replace(cell.stage_evidence, linkage_and_loading=new_link))
            mutated_cells.append(cell)
        bad_spec = replace(rust_spec, cells=tuple(mutated_cells))

        rep = evaluate_matrix_clean(bad_spec)
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertFalse(rep.all_symbols_complete_ok)
        sym_fails = [f for f in rep.failures if f.code == "missing-feature-symbol"]
        self.assertEqual(len(sym_fails), 1)
        self.assertEqual(sym_fails[0].public_root, target_root)
        self.assertEqual(sym_fails[0].configuration_id, target_cfg)
        self.assertEqual(sym_fails[0].stage, "linkage_and_loading")
        self.assertIn("scylla_metrics_record_query", sym_fails[0].message)

        # Positive obligation generation must refuse non-complete matrix by default.
        with self.assertRaises(MatrixProofError):
            generate_executable_matrix_obligations(bad_spec, rep, self._tmp_root / "refuse_sym")

        # Real AnTT negative control probe: kernels must REJECT all_roots_covered!
        _, receipt = self._probe_antt(bad_spec, rep, "neg_omit_sym", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("all_roots_covered", receipt.elaboration_log)

        # Also verify Rust driver `rustls-023` feature-only symbol omission fails closed with exact attribution!
        r_cells = []
        r_root = "scylla::client::session::Session::query_unpaged"
        r_cfg = "release+rustls-023+metrics+ser-v2"
        for cell in rust_spec.cells:
            if cell.public_root == r_root and cell.configuration_id == r_cfg:
                link = cell.stage_evidence.linkage_and_loading
                stripped_syms = tuple(s for s in link.resolved_symbols if s != "scylla_tls_rustls023_connect")
                new_link = make_linkage_loading_stage_evidence(
                    public_root=link.public_root,
                    configuration_id=link.configuration_id,
                    profile_id=link.profile_id,
                    feature_set=link.feature_set,
                    lowered_object_input_sha256=link.input_artifact_sha256,
                    final_elf_artifact_sha256=link.output_artifact_sha256,
                    linked_dependency_digests=link.dependency_digests,
                    resolved_symbols=stripped_syms,
                    resolved_relocations=tuple(link.payload["resolved_relocations"]),
                    outcome=link.outcome,
                )
                cell = replace(cell, stage_evidence=replace(cell.stage_evidence, linkage_and_loading=new_link))
            r_cells.append(cell)
        r_rep = evaluate_matrix_clean(replace(rust_spec, cells=tuple(r_cells)))
        self.assertEqual(r_rep.overall_verdict, "violated")
        r_fails = [f for f in r_rep.failures if f.code == "missing-feature-symbol"]
        self.assertEqual(len(r_fails), 1)
        self.assertEqual((r_fails[0].public_root, r_fails[0].configuration_id, r_fails[0].stage), (r_root, r_cfg, "linkage_and_loading"))
        self.assertIn("scylla_tls_rustls023_connect", r_fails[0].message)

        # Also verify Seastar `gnutls` feature-only symbol omission fails closed with exact attribution!
        seastar_spec = self._build_seastar_matrix()
        s_cells = []
        s_root = "seastar::tls::session::handshake"
        s_cfg = "c++23-release+gnutls+metrics"
        for cell in seastar_spec.cells:
            if cell.public_root == s_root and cell.configuration_id == s_cfg:
                link = cell.stage_evidence.linkage_and_loading
                stripped_syms = tuple(s for s in link.resolved_symbols if s != "seastar_tls_gnutls_handshake")
                new_link = make_linkage_loading_stage_evidence(
                    public_root=link.public_root,
                    configuration_id=link.configuration_id,
                    profile_id=link.profile_id,
                    feature_set=link.feature_set,
                    lowered_object_input_sha256=link.input_artifact_sha256,
                    final_elf_artifact_sha256=link.output_artifact_sha256,
                    linked_dependency_digests=link.dependency_digests,
                    resolved_symbols=stripped_syms,
                    resolved_relocations=tuple(link.payload["resolved_relocations"]),
                    outcome=link.outcome,
                )
                cell = replace(cell, stage_evidence=replace(cell.stage_evidence, linkage_and_loading=new_link))
            s_cells.append(cell)
        bad_seastar = replace(seastar_spec, cells=tuple(s_cells))
        s_rep = evaluate_matrix_clean(bad_seastar)
        self.assertEqual(s_rep.overall_verdict, "violated")
        s_fails = [f for f in s_rep.failures if f.code == "missing-feature-symbol"]
        self.assertEqual(len(s_fails), 1)
        self.assertEqual((s_fails[0].public_root, s_fails[0].configuration_id, s_fails[0].stage), (s_root, s_cfg, "linkage_and_loading"))

    def test_negative_missing_reachable_root_fails_closed(self):
        spec = self._build_rust_driver_matrix()
        dropped = spec.cells[0]
        bad_spec = replace(spec, cells=spec.cells[1:])

        rep = evaluate_matrix_clean(bad_spec)
        self.assertIn(rep.overall_verdict, {"incomplete", "violated"})
        self.assertFalse(rep.all_roots_covered)
        missing = [f for f in rep.failures if f.code == "missing-reachable-path"]
        self.assertEqual(len(missing), 1)
        self.assertEqual((missing[0].public_root, missing[0].configuration_id), (dropped.public_root, dropped.configuration_id))

        _, receipt = self._probe_antt(bad_spec, rep, "neg_missing_root", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("all_roots_covered", receipt.elaboration_log)

    def test_negative_dependency_drift_fails_closed_and_invalidates_incremental_cache(self):
        spec = self._build_rust_driver_matrix()
        cache = MatrixCellCache()
        clean_ok = evaluate_matrix_clean(spec, populate_cache=cache)
        self.assertEqual(clean_ok.overall_verdict, "complete-conditional")

        # Mutate ONE cell's declared linked dependency (e.g. openssl-sys bumped) without updating linkage_and_loading!
        mutated_cells = []
        target_cid = None
        for cell in spec.cells:
            if cell.public_root == "scylla::client::session::Session::query_unpaged" and "openssl-010" in cell.feature_set:
                target_cid = cell.cell_id
                new_deps = tuple(
                    _dep(d.name, d.version, salt="v2-security-bump", is_external_ffi=d.is_external_ffi, boundary_id=d.boundary_id)
                    if d.name == "openssl-sys-0.9"
                    else d
                    for d in cell.linked_dependencies
                )
                cell = replace(cell, linked_dependencies=new_deps)
            mutated_cells.append(cell)
        drifted_spec = replace(spec, cells=tuple(mutated_cells))

        # Incremental replay MUST invalidate ONLY the drifted cell (cache_hits == total - 1, reverified == 1)!
        incr_drifted = evaluate_matrix_incremental(drifted_spec, cache)
        self.assertEqual(incr_drifted.overall_verdict, "violated")
        self.assertFalse(incr_drifted.all_deps_pinned_ok)
        self.assertEqual(incr_drifted.telemetry.reverified_cells, 1)
        self.assertEqual(incr_drifted.telemetry.cache_hits, len(drifted_spec.cells) - 1)
        drift_fails = [f for f in incr_drifted.failures if f.code == "dependency-drift"]
        self.assertEqual(len(drift_fails), 1)
        self.assertEqual(drift_fails[0].cell_id, target_cid)
        self.assertEqual(drift_fails[0].stage, "linkage_and_loading")

        # Real AnTT negative control probe: dep_digests_ok MUST fail!
        clean_drifted = evaluate_matrix_clean(drifted_spec)
        _, receipt = self._probe_antt(drifted_spec, clean_drifted, "neg_dep_drift", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("dep_digests_ok", receipt.elaboration_log)

    def test_negative_profile_and_tls_swap_fails_closed(self):
        # 1. Swap `dev` <-> `release` stage evidence in Rust driver!
        spec = self._build_rust_driver_matrix()
        dev_cell = next(c for c in spec.cells if c.profile_axis.profile_id == "dev")
        rel_cell = next(
            c for c in spec.cells
            if c.profile_axis.profile_id == "release" and c.public_root == dev_cell.public_root
        )
        swapped_cells = tuple(
            replace(c, stage_evidence=replace(c.stage_evidence, llvm_ir=rel_cell.stage_evidence.llvm_ir))
            if c.cell_id == dev_cell.cell_id
            else c
            for c in spec.cells
        )
        swapped_spec = replace(spec, cells=swapped_cells)
        rep = evaluate_matrix_clean(swapped_spec)
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertFalse(rep.all_configs_bound_ok)
        swap_fails = [f for f in rep.failures if f.code == "profile-swap" and f.stage == "llvm_ir"]
        self.assertTrue(swap_fails)
        self.assertEqual(swap_fails[0].cell_id, dev_cell.cell_id)

        _, receipt = self._probe_antt(swapped_spec, rep, "neg_profile_swap", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("config_binding_ok", receipt.elaboration_log)

        # 2. Swap `openssl` <-> `gnutls` evidence on the same Seastar profile (`c++23-release`)!
        s_spec = self._build_seastar_matrix()
        ossl_cell = next(
            c for c in s_spec.cells
            if c.configuration_id == "c++23-release+openssl+metrics" and c.public_root == "seastar::tls::session::handshake"
        )
        gnut_cell = next(
            c for c in s_spec.cells
            if c.configuration_id == "c++23-release+gnutls+metrics" and c.public_root == "seastar::tls::session::handshake"
        )
        s_swapped = replace(
            s_spec,
            cells=tuple(
                replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=gnut_cell.stage_evidence.target_x86_64))
                if c.cell_id == ossl_cell.cell_id
                else c
                for c in s_spec.cells
            ),
        )
        s_rep = evaluate_matrix_clean(s_swapped)
        self.assertEqual(s_rep.overall_verdict, "violated")
        self.assertTrue(any(f.code == "profile-swap" and f.stage == "target_x86_64" for f in s_rep.failures))

    def test_negative_broken_stage_handoff_fails_closed(self):
        spec = self._build_pure_proved_matrix()
        c = spec.cells[0]
        x86 = c.stage_evidence.target_x86_64
        stale_in = _h("stale-llvm-ir-from-previous-build")
        bad_x86 = make_target_x86_64_stage_evidence(
            public_root=x86.public_root,
            configuration_id=x86.configuration_id,
            profile_id=x86.profile_id,
            feature_set=x86.feature_set,
            llvm_ir_input_sha256=stale_in,
            object_elf_sha256=x86.output_artifact_sha256,
            outcome="proved",
            unresolved_relocations=x86.unresolved_relocations,
        )
        bad_spec = replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=bad_x86)),))
        rep = evaluate_matrix_clean(bad_spec)
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertFalse(rep.all_handoffs_ok)
        h_fails = [f for f in rep.failures if f.code == "stage-handoff-broken"]
        self.assertEqual(len(h_fails), 1)
        self.assertEqual(h_fails[0].stage, "target_x86_64")

        _, receipt = self._probe_antt(bad_spec, rep, "neg_handoff", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("handoff_chain_ok", receipt.elaboration_log)

    def test_negative_unjustified_equivalence_class_fails_closed(self):
        spec = self._build_rust_driver_matrix()
        j0 = spec.equivalence_justifications[0]
        # Mutate equivalent member's artifact digest so it no longer matches representative!
        bad_j = make_equivalence_justification(
            equivalence_class_id=j0.equivalence_class_id,
            representative_cell_id=j0.representative_cell_id,
            public_root=j0.public_root,
            member_configuration_id=j0.member_configuration_id,
            member_profile_id=j0.member_profile_id,
            member_feature_set=j0.member_feature_set,
            member_artifact_digest_sha256=_h("different-lowered-artifact-bytes"),
            member_dependency_digests=j0.member_dependency_digests,
            member_required_symbols=j0.member_required_symbols,
            compiler_id=j0.compiler_id,
            partition_receipt_sha256=j0.partition_receipt_sha256,
            partition_projection_digest=j0.partition_projection_digest,
        )
        bad_spec = replace(spec, equivalence_justifications=(bad_j,) + spec.equivalence_justifications[1:])
        rep = evaluate_matrix_clean(bad_spec)
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertFalse(rep.equiv_classes_justified)
        eq_fails = [f for f in rep.failures if f.code == "equivalence-unjustified"]
        self.assertEqual(len(eq_fails), 1)
        self.assertEqual((eq_fails[0].public_root, eq_fails[0].configuration_id, eq_fails[0].stage), (j0.public_root, j0.member_configuration_id, "equivalence"))

        _, receipt = self._probe_antt(bad_spec, rep, "neg_equiv", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("equiv_classes_justified", receipt.elaboration_log)

    def test_negative_tampered_and_diverging_incremental_cache_fails_closed(self):
        spec = self._build_pure_proved_matrix()
        cache = MatrixCellCache()
        clean = evaluate_matrix_clean(spec, populate_cache=cache)
        self.assertEqual(clean.overall_verdict, "complete-proved")

        # 1. Corrupt cache entry without recomputing entry_sha256 -> integrity failure!
        tampered_dict = copy.deepcopy(cache.to_dict())
        key = next(iter(tampered_dict["entries"]))
        tampered_dict["entries"][key]["semantic"]["cell_outcome"] = "unproved"
        tampered_cache = MatrixCellCache.from_dict(tampered_dict)
        incr_corrupt = evaluate_matrix_incremental(spec, tampered_cache, strict_cache_integrity=True)
        self.assertEqual(incr_corrupt.overall_verdict, "violated")
        self.assertTrue(any(f.code == "incremental-divergence" and f.stage == "cache" for f in incr_corrupt.failures))

        # 2. Coherently forged stale cache entry (re-signed entry_sha256 with wrong outcome) ->
        #    caught by compare_clean_and_incremental AND rejected by AnTT incremental_equiv_clean!
        forged_dict = copy.deepcopy(cache.to_dict())
        forged_sem = forged_dict["entries"][key]["semantic"]
        forged_sem["cell_outcome"] = "conditional"
        forged_dict["entries"][key]["entry_sha256"] = canonical_digest({
            "cell_input_digest": key,
            "semantic": forged_sem,
        })
        forged_cache = MatrixCellCache.from_dict(forged_dict)
        incr_stale = evaluate_matrix_incremental(spec, forged_cache, clean_reference=clean)
        self.assertFalse(incr_stale.incremental_matches_clean)
        self.assertEqual(incr_stale.overall_verdict, "violated")
        matches, divs = compare_clean_and_incremental(clean, incr_stale)
        self.assertFalse(matches)
        self.assertTrue(any(d.code == "incremental-divergence" for d in divs))

        _, receipt = self._probe_antt(
            spec,
            clean,
            "neg_incr_div",
            incremental_report=incr_stale,
            allow_violated_probe=True,
        )
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("incremental_equiv_clean", receipt.elaboration_log)

    def test_negative_boundary_promotion_to_proved_fails_closed(self):
        spec = self._build_rust_driver_matrix()
        # 1. Cell-level promotion: claim 'proved' on a cell touching a #219 boundary!
        target_cell = spec.cells[0]
        self.assertTrue(len(target_cell.boundary_entries) > 0)
        promoted_spec = replace(
            spec,
            cells=(replace(target_cell, claimed_outcome="proved"),) + spec.cells[1:],
        )
        rep = evaluate_matrix_clean(promoted_spec)
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertFalse(rep.all_boundaries_honest_ok)
        self.assertTrue(any(f.code == "boundary-promotion" for f in rep.failures))

        _, receipt = self._probe_antt(promoted_spec, rep, "neg_boundary_cell", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("no_boundary_promoted_to_unconditional_proved", receipt.elaboration_log)

        # 2. Matrix-level promotion: try to prove `complete-proved` on a matrix with #219 boundaries!
        clean_ok = evaluate_matrix_clean(spec)
        self.assertEqual(clean_ok.overall_verdict, "complete-conditional")
        _, receipt2 = self._probe_antt(
            spec,
            clean_ok,
            "neg_boundary_matrix",
            allow_violated_probe=True,
            claimed_verdict_override="complete-proved",
        )
        self.assertEqual(receipt2.status, "unproved")
        self.assertIn("no_boundary_promoted_to_unconditional_proved", receipt2.elaboration_log)

    def test_negative_progress_discharged_by_safety_fails_closed(self):
        spec = self._build_pure_proved_matrix()
        c = spec.cells[0]
        conc = c.stage_evidence.concurrency_lowering
        bad_conc = make_concurrency_lowering_stage_evidence(
            public_root=conc.public_root,
            configuration_id=conc.configuration_id,
            profile_id=conc.profile_id,
            feature_set=conc.feature_set,
            object_input_sha256=conc.input_artifact_sha256,
            lowered_object_sha256=conc.output_artifact_sha256,
            outcome="proved",
            progress=ProgressMetadata(outcome="proved", discharged_by_safety=True, premises=()),
        )
        bad_spec = replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, concurrency_lowering=bad_conc)),))
        rep = evaluate_matrix_clean(bad_spec)
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertFalse(rep.all_progress_separated_ok)
        self.assertTrue(any(f.code == "progress-safety-conflation" and f.stage == "concurrency_lowering" for f in rep.failures))

        _, receipt = self._probe_antt(bad_spec, rep, "neg_progress_safety", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("progress_not_discharged_by_safety", receipt.elaboration_log)

    def test_negative_disassembly_hash_and_compilation_only_rejected(self):
        spec = self._build_pure_proved_matrix()
        c = spec.cells[0]
        x86 = c.stage_evidence.target_x86_64
        for bad_kind in ("compilation-only", "hash-only", "differential-run-only", "disassembly-only"):
            fake_x86 = replace(x86, evidence_kind=bad_kind)
            bad_spec = replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=fake_x86)),))
            rep = evaluate_matrix_clean(bad_spec)
            self.assertEqual(rep.overall_verdict, "violated")
            self.assertFalse(rep.all_stage_evidence_ok)
            self.assertTrue(any(f.code == "stage-evidence-invalid" and f.stage == "target_x86_64" for f in rep.failures))
        # Verify real AnTT rejects disassembly-only via stages_sound_ok!
        fake_x86 = replace(x86, evidence_kind="disassembly-only")
        bad_spec = replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=fake_x86)),))
        rep = evaluate_matrix_clean(bad_spec)
        _, receipt = self._probe_antt(bad_spec, rep, "neg_disasm", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("stages_sound_ok", receipt.elaboration_log)

    def test_negative_pending_annotation_and_unresolved_relocation_fail_closed(self):
        # 1. Pending annotation blocks complete verdict (annotation readiness != proof outcome).
        spec = self._build_pure_proved_matrix()
        c = spec.cells[0]
        src = c.stage_evidence.source
        pending_src = make_source_stage_evidence(
            public_root=src.public_root,
            configuration_id=src.configuration_id,
            profile_id=src.profile_id,
            feature_set=src.feature_set,
            source_input_sha256=src.input_artifact_sha256,
            verified_mir_sha256=src.output_artifact_sha256,
            m1_coverage_gate_digest=spec.m1_coverage_gate_digest,
            outcome="proved",
            annotation_status="pending",
        )
        pending_spec = replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, source=pending_src)),))
        rep_p = evaluate_matrix_clean(pending_spec)
        self.assertEqual(rep_p.overall_verdict, "incomplete")
        self.assertTrue(any(f.code == "annotation-pending" and f.stage == "source" for f in rep_p.failures))

        # 2. Unresolved relocation from target_x86_64 not resolved in linkage_and_loading -> violated!
        x86 = c.stage_evidence.target_x86_64
        unres_x86 = make_target_x86_64_stage_evidence(
            public_root=x86.public_root,
            configuration_id=x86.configuration_id,
            profile_id=x86.profile_id,
            feature_set=x86.feature_set,
            llvm_ir_input_sha256=x86.input_artifact_sha256,
            object_elf_sha256=x86.output_artifact_sha256,
            outcome="proved",
            unresolved_relocations=("R_X86_64_PLT32:allocator_malloc", "R_X86_64_PC32:unresolved_symbol"),
        )
        unres_spec = replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=unres_x86)),))
        rep_u = evaluate_matrix_clean(unres_spec)
        self.assertEqual(rep_u.overall_verdict, "violated")
        self.assertTrue(any(f.code == "unresolved-relocation" and f.stage == "linkage_and_loading" for f in rep_u.failures))

    def test_negative_forged_tampered_and_cross_matrix_receipt_rejected(self):
        spec = self._build_pure_proved_matrix()
        clean = evaluate_matrix_clean(spec)
        gen, receipt = self._probe_antt(spec, clean, "receipt_val")
        self.assertEqual(receipt.status, "proved")
        valid_dict = receipt.to_dict()

        ok, msg = validate_executable_matrix_evidence(
            valid_dict,
            expected_matrix_fingerprint=spec.matrix_fingerprint(),
            expected_report=clean,
            project_dir=gen.project_dir,
        )
        self.assertTrue(ok, msg)

        # 1. Tamper field without re-signing -> fingerprint mismatch.
        t1 = copy.deepcopy(valid_dict)
        t1["matrix_id"] = "other-matrix"
        self.assertFalse(validate_executable_matrix_evidence(t1)[0])

        # 2. Forge re-signed receipt with axioms_none=False -> rejected.
        t2 = copy.deepcopy(valid_dict)
        t2["axioms_none"] = False
        t2["receipt_fingerprint"] = compute_matrix_receipt_fingerprint(t2)
        self.assertFalse(validate_executable_matrix_evidence(t2)[0])

        # 3. Forge re-signed receipt with missing required theorem -> rejected.
        t3 = copy.deepcopy(valid_dict)
        t3["theorems_verified"] = [t for t in t3["theorems_verified"] if not t.endswith(".handoff_chain_ok")]
        t3["receipt_fingerprint"] = compute_matrix_receipt_fingerprint(t3)
        self.assertFalse(validate_executable_matrix_evidence(t3)[0])

        # 4. Forge re-signed receipt promoting boundary to complete-proved -> rejected.
        t4 = copy.deepcopy(valid_dict)
        t4["boundary_count"] = 1
        t4["active_boundary_ids"] = ["seastar-219-openssl-ffi"]
        t4["overall_verdict"] = "complete-proved"
        t4["receipt_fingerprint"] = compute_matrix_receipt_fingerprint(t4)
        self.assertFalse(validate_executable_matrix_evidence(t4)[0])

        # 5. Cross-matrix replay (different expected_matrix_fingerprint) -> rejected.
        self.assertFalse(
            validate_executable_matrix_evidence(
                valid_dict,
                expected_matrix_fingerprint=_h("different-matrix"),
            )[0]
        )

        # 6. Forge re-signed receipt with holes_zero=False -> rejected.
        t5 = copy.deepcopy(valid_dict)
        t5["holes_zero"] = False
        t5["receipt_fingerprint"] = compute_matrix_receipt_fingerprint(t5)
        self.assertFalse(validate_executable_matrix_evidence(t5)[0])

        # 7. Forge re-signed receipt with single-kernel mode -> rejected.
        t6 = copy.deepcopy(valid_dict)
        t6["kernel_mode"] = "proved"
        t6["receipt_fingerprint"] = compute_matrix_receipt_fingerprint(t6)
        self.assertFalse(validate_executable_matrix_evidence(t6)[0])

        # 8. Forge re-signed receipt with clean != incremental semantic fingerprint -> rejected.
        t7 = copy.deepcopy(valid_dict)
        t7["incremental_semantic_fingerprint"] = _h("diverged-incremental-semantic")
        t7["receipt_fingerprint"] = compute_matrix_receipt_fingerprint(t7)
        self.assertFalse(validate_executable_matrix_evidence(t7)[0])

        # 9. On-disk tampering of generated Lib.antt -> rejected!
        lib_file = gen.project_dir / "src" / "Lib.antt"
        lib_file.write_text(lib_file.read_text(encoding="utf-8") + "\n-- tampered\n", encoding="utf-8")
        self.assertFalse(
            validate_executable_matrix_evidence(valid_dict, project_dir=gen.project_dir)[0]
        )

    def test_negative_unjustified_equivalence_dep_and_symbol_mismatch(self):
        spec = self._build_rust_driver_matrix()
        j0 = spec.equivalence_justifications[0]

        # 1. Changed linked dependency digest on equivalent member -> fails closed!
        changed_deps = dict(j0.member_dependency_digests)
        first_dep = next(iter(changed_deps))
        changed_deps[first_dep] = _h("mutated-member-dependency")
        bad_dep_j = make_equivalence_justification(
            equivalence_class_id=j0.equivalence_class_id,
            representative_cell_id=j0.representative_cell_id,
            public_root=j0.public_root,
            member_configuration_id=j0.member_configuration_id,
            member_profile_id=j0.member_profile_id,
            member_feature_set=j0.member_feature_set,
            member_artifact_digest_sha256=j0.member_artifact_digest_sha256,
            member_dependency_digests=changed_deps,
            member_required_symbols=j0.member_required_symbols,
            compiler_id=j0.compiler_id,
            partition_receipt_sha256=j0.partition_receipt_sha256,
            partition_projection_digest=j0.partition_projection_digest,
        )
        rep1 = evaluate_matrix_clean(replace(spec, equivalence_justifications=(bad_dep_j,) + spec.equivalence_justifications[1:]))
        self.assertEqual(rep1.overall_verdict, "violated")
        self.assertFalse(rep1.equiv_classes_justified)
        self.assertTrue(any(f.code == "equivalence-unjustified" and "dependency" in f.message for f in rep1.failures))

        # 2. Equivalent member requires an extra feature-only symbol absent in representative -> fails closed!
        bad_sym_j = make_equivalence_justification(
            equivalence_class_id=j0.equivalence_class_id,
            representative_cell_id=j0.representative_cell_id,
            public_root=j0.public_root,
            member_configuration_id=j0.member_configuration_id,
            member_profile_id=j0.member_profile_id,
            member_feature_set=j0.member_feature_set,
            member_artifact_digest_sha256=j0.member_artifact_digest_sha256,
            member_dependency_digests=j0.member_dependency_digests,
            member_required_symbols=j0.member_required_symbols + ("scylla_only_in_member_symbol",),
            compiler_id=j0.compiler_id,
            partition_receipt_sha256=j0.partition_receipt_sha256,
            partition_projection_digest=j0.partition_projection_digest,
        )
        rep2 = evaluate_matrix_clean(replace(spec, equivalence_justifications=(bad_sym_j,) + spec.equivalence_justifications[1:]))
        self.assertEqual(rep2.overall_verdict, "violated")
        self.assertFalse(rep2.equiv_classes_justified)
        self.assertTrue(any(f.code == "equivalence-unjustified" and "scylla_only_in_member_symbol" in f.message for f in rep2.failures))

    def test_negative_excluded_extension_and_non_x86_64_rejected(self):
        spec = self._build_rust_driver_matrix()
        # 1. Promote an excluded architecture extension (`aarch64`) to 'proved' -> fails closed in Python AND AnTT!
        bad_ext = replace(spec.excluded_extensions[0], status="proved")
        bad_spec = replace(spec, excluded_extensions=(bad_ext,) + spec.excluded_extensions[1:])
        rep = evaluate_matrix_clean(bad_spec)
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertEqual(rep.promoted_extensions_count, 1)
        self.assertTrue(any(f.code == "excluded-extension-promoted" for f in rep.failures))
        _, receipt = self._probe_antt(bad_spec, rep, "neg_ext_promoted", allow_violated_probe=True)
        self.assertEqual(receipt.status, "unproved")
        self.assertIn("no_boundary_promoted_to_unconditional_proved", receipt.elaboration_log)

        # 2. Sneak an aarch64 cell directly into covered cells -> fails closed!
        pure = self._build_pure_proved_matrix()
        aarch64_axis = make_rust_driver_profile("release", target_triple="aarch64-unknown-linux-gnu")
        aarch64_cfg = replace(pure.declared_configurations[0], profile_axis=aarch64_axis)
        aarch64_cell = replace(pure.cells[0], profile_axis=aarch64_axis)
        aarch64_spec = replace(pure, declared_configurations=(aarch64_cfg,), cells=(aarch64_cell,))
        rep_arm = evaluate_matrix_clean(aarch64_spec)
        self.assertEqual(rep_arm.overall_verdict, "violated")
        self.assertTrue(any(f.code == "excluded-extension-promoted" for f in rep_arm.failures))

    def test_negative_weakened_or_dropped_boundary_fails_closed(self):
        spec = self._build_seastar_matrix()
        # 1. Drop required #219 boundary from a cell touching seastar::gate::close -> fails closed!
        mutated = []
        for cell in spec.cells:
            if cell.public_root == "seastar::gate::close":
                cell = replace(cell, boundary_entries=())
                mutated.append(cell)
                break
            mutated.append(cell)
        mutated.extend(spec.cells[len(mutated):])
        rep = evaluate_matrix_clean(replace(spec, cells=tuple(mutated)))
        self.assertEqual(rep.overall_verdict, "violated")
        self.assertFalse(rep.all_boundaries_honest_ok)
        self.assertTrue(any(f.code == "boundary-promotion" and "silently dropped" in f.message for f in rep.failures))

        # 2. Weaken a matrix-level #219 boundary (`enforced=False`) -> fails closed in Python AND real AnTT!
        weak_b = replace(spec.boundary_registry[0], enforced=False)
        weak_spec = replace(spec, boundary_registry=(weak_b,) + spec.boundary_registry[1:])
        rep2 = evaluate_matrix_clean(weak_spec)
        self.assertEqual(rep2.overall_verdict, "violated")
        self.assertFalse(rep2.all_boundaries_honest_ok)
        self.assertGreater(rep2.weakened_boundaries_count, 0)
        self.assertTrue(any(f.code == "boundary-promotion" for f in rep2.failures))
        # Even if claiming 'complete-conditional', AnTT MUST reject weakened matrix boundary!
        _, receipt_weak = self._probe_antt(
            weak_spec,
            rep2,
            "neg_weak_matrix_boundary",
            allow_violated_probe=True,
            claimed_verdict_override="complete-conditional",
        )
        self.assertEqual(receipt_weak.status, "unproved")
        self.assertIn("no_boundary_promoted_to_unconditional_proved", receipt_weak.elaboration_log)

    # ------------------------------------------------------------------
    # Adversarial regression tests for Review Cycle 1 findings (1..7)
    # ------------------------------------------------------------------

    def test_negative_declared_config_mutation_invalidates_incremental_cache(self):
        # Finding 1: mutating spec.declared_configurations[0].feature_set must invalidate cache!
        spec = self._build_pure_proved_matrix()
        cache = MatrixCellCache()
        clean_ok = evaluate_matrix_clean(spec, populate_cache=cache)
        self.assertEqual(clean_ok.overall_verdict, "complete-proved")

        mutated_cfg = replace(spec.declared_configurations[0], feature_set=("metrics",))
        mutated_spec = replace(spec, declared_configurations=(mutated_cfg,))

        clean_bad = evaluate_matrix_clean(mutated_spec)
        incr_bad = evaluate_matrix_incremental(mutated_spec, cache, clean_reference=clean_bad)
        self.assertEqual(clean_bad.overall_verdict, "violated")
        self.assertEqual(incr_bad.overall_verdict, "violated")
        self.assertTrue(incr_bad.incremental_matches_clean)
        self.assertEqual(incr_bad.telemetry.cache_hits, 0)
        self.assertEqual(incr_bad.telemetry.reverified_cells, 1)

        # Also changing spec.repo_kind must invalidate cache and fail closed!
        repo_mut = replace(spec, repo_kind="seastar")
        clean_repo = evaluate_matrix_clean(repo_mut)
        incr_repo = evaluate_matrix_incremental(repo_mut, cache, clean_reference=clean_repo)
        self.assertEqual(clean_repo.overall_verdict, "violated")
        self.assertEqual(incr_repo.overall_verdict, "violated")
        self.assertTrue(incr_repo.incremental_matches_clean)
        self.assertEqual(incr_repo.telemetry.cache_hits, 0)

    def test_negative_stage_wrapper_stripping_and_payload_mismatches_fail_closed(self):
        # Finding 2: stripping signed assumptions/progress/relocations/outcome, wrong llvm_ir language,
        # non-empty linkage unresolved_relocations, and pending annotation on non-source stages.
        spec = self._build_pure_proved_matrix()
        c = spec.cells[0]

        # 2a. Stripping signed assumptions from wrapper -> fails closed!
        src = c.stage_evidence.source
        signed_with_assump = make_source_stage_evidence(
            public_root=src.public_root,
            configuration_id=src.configuration_id,
            profile_id=src.profile_id,
            feature_set=src.feature_set,
            source_input_sha256=src.input_artifact_sha256,
            verified_mir_sha256=src.output_artifact_sha256,
            m1_coverage_gate_digest=spec.m1_coverage_gate_digest,
            outcome="conditional",
            assumptions=("external-assumption-must-not-be-stripped",),
        )
        stripped_assump = replace(signed_with_assump, assumptions=())
        rep_a = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, source=stripped_assump)),))
        )
        self.assertEqual(rep_a.overall_verdict, "violated")
        self.assertTrue(any(f.code == "stage-evidence-invalid" and "assumptions" in f.message for f in rep_a.failures))

        # 2b. Re-wrapping a signed 'conditional' target_x86_64 receipt as outcome='proved' -> fails closed!
        x86 = c.stage_evidence.target_x86_64
        signed_cond_x86 = make_target_x86_64_stage_evidence(
            public_root=x86.public_root,
            configuration_id=x86.configuration_id,
            profile_id=x86.profile_id,
            feature_set=x86.feature_set,
            llvm_ir_input_sha256=x86.input_artifact_sha256,
            object_elf_sha256=x86.output_artifact_sha256,
            outcome="conditional",
            unresolved_relocations=x86.unresolved_relocations,
        )
        rewrapped_x86 = replace(signed_cond_x86, outcome="proved")
        rep_o = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=rewrapped_x86)),))
        )
        self.assertEqual(rep_o.overall_verdict, "violated")
        self.assertTrue(any(f.code == "stage-evidence-invalid" and "wrapper outcome" in f.message for f in rep_o.failures))

        # 2c. Stripping unresolved_relocations wrapper on target_x86_64 relative to signed relocation_inventory -> fails closed!
        stripped_reloc_x86 = replace(x86, unresolved_relocations=())
        rep_r = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=stripped_reloc_x86)),))
        )
        self.assertEqual(rep_r.overall_verdict, "violated")
        self.assertTrue(any(f.code == "stage-evidence-invalid" and "relocation_inventory" in f.message for f in rep_r.failures))

        # 2d. Non-empty unresolved_relocations on linkage_and_loading -> fails closed!
        link = c.stage_evidence.linkage_and_loading
        bad_link_reloc = replace(link, unresolved_relocations=("R_X86_64_PC32:leftover",))
        rep_lr = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, linkage_and_loading=bad_link_reloc)),))
        )
        self.assertEqual(rep_lr.overall_verdict, "violated")
        self.assertTrue(any(f.code == "unresolved-relocation" and f.stage == "linkage_and_loading" for f in rep_lr.failures))

        # 2e. Stripping/mutating progress wrapper vs signed concurrency_lowering payload -> fails closed!
        conc = c.stage_evidence.concurrency_lowering
        signed_conc_cond = make_concurrency_lowering_stage_evidence(
            public_root=conc.public_root,
            configuration_id=conc.configuration_id,
            profile_id=conc.profile_id,
            feature_set=conc.feature_set,
            object_input_sha256=conc.input_artifact_sha256,
            lowered_object_sha256=conc.output_artifact_sha256,
            outcome="proved",
            progress=ProgressMetadata(outcome="conditional", discharged_by_safety=False, premises=("fair-scheduler",)),
        )
        # First verify conditional progress prevents unconditional complete-proved!
        rep_cp = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, concurrency_lowering=signed_conc_cond)),))
        )
        self.assertEqual(rep_cp.overall_verdict, "complete-conditional")

        # Mutating wrapper progress to empty premises disagrees with signed payload -> fails closed!
        stripped_prog = replace(
            signed_conc_cond,
            progress=ProgressMetadata(outcome="unproved", discharged_by_safety=False, premises=()),
        )
        rep_sp = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, concurrency_lowering=stripped_prog)),))
        )
        self.assertEqual(rep_sp.overall_verdict, "violated")
        self.assertTrue(any(f.code == "progress-safety-conflation" for f in rep_sp.failures))

        # 2f. progress.outcome in {'violated', 'unsupported', 'tool-error'} and 'conditional' without premises -> fail closed!
        for bad_prog, expected_verdict in (
            (ProgressMetadata(outcome="violated", discharged_by_safety=False, premises=()), "violated"),
            (ProgressMetadata(outcome="unsupported", discharged_by_safety=False, premises=()), "unsupported"),
            (ProgressMetadata(outcome="tool-error", discharged_by_safety=False, premises=()), "tool-error"),
            (ProgressMetadata(outcome="conditional", discharged_by_safety=False, premises=()), "violated"),
        ):
            bad_c = make_concurrency_lowering_stage_evidence(
                public_root=conc.public_root,
                configuration_id=conc.configuration_id,
                profile_id=conc.profile_id,
                feature_set=conc.feature_set,
                object_input_sha256=conc.input_artifact_sha256,
                lowered_object_sha256=conc.output_artifact_sha256,
                outcome="proved",
                progress=bad_prog,
            )
            rep_bp = evaluate_matrix_clean(
                replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, concurrency_lowering=bad_c)),))
            )
            self.assertEqual(rep_bp.overall_verdict, expected_verdict, f"failed for progress={bad_prog}")

        # 2g. Non-source stage annotation_status='pending' blocks completeness!
        pending_x86 = replace(x86, annotation_status="pending")
        rep_px = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, target_x86_64=pending_x86)),))
        )
        self.assertEqual(rep_px.overall_verdict, "incomplete")
        self.assertTrue(any(f.code == "annotation-pending" and f.stage == "target_x86_64" for f in rep_px.failures))

        # 2h. Wrong llvm_ir language (cpp receipt attached to rust-driver cell) -> fails closed!
        cpp_201 = _build_live_201_evidence(
            language="cpp",
            profile_id="release",
            opt_level=2,
            tmp_root=self._tmp_root,
        )
        wrong_lang_llvm = make_llvm_ir_stage_evidence_from_201(
            cpp_201,
            public_root=c.public_root,
            configuration_id=c.configuration_id,
            profile_id=c.profile_axis.profile_id,
            feature_set=c.feature_set,
            input_artifact_sha256=c.stage_evidence.source.output_artifact_sha256,
        )
        rep_lang = evaluate_matrix_clean(
            replace(spec, cells=(replace(c, stage_evidence=replace(c.stage_evidence, llvm_ir=wrong_lang_llvm)),))
        )
        self.assertEqual(rep_lang.overall_verdict, "violated")
        self.assertTrue(any(f.code == "profile-swap" and f.stage == "llvm_ir" and "language" in f.message for f in rep_lang.failures))

    def test_negative_equivalence_class_architecture_features_tls_and_partition_gaps(self):
        # Finding 3: non-x86-64 member, mismatched feature_set, tls_provider, non-rep target, missing/mismatched partition digest.
        spec = self._build_rust_driver_matrix()
        alias_cfg = next(c for c in spec.declared_configurations if not c.is_representative)
        other_cfgs = tuple(c for c in spec.declared_configurations if c.configuration_id != alias_cfg.configuration_id)

        # 3a. Equivalent member targets aarch64 -> fails closed!
        arm_alias = replace(alias_cfg, profile_axis=replace(alias_cfg.profile_axis, target_triple="aarch64-unknown-linux-gnu"))
        rep_arm = evaluate_matrix_clean(replace(spec, declared_configurations=other_cfgs + (arm_alias,)))
        self.assertEqual(rep_arm.overall_verdict, "violated")
        self.assertTrue(any(f.code == "excluded-extension-promoted" and f.stage == "equivalence" for f in rep_arm.failures))

        # 3b. Equivalent member differs in opt_level -> fails closed!
        opt_alias = replace(alias_cfg, profile_axis=replace(alias_cfg.profile_axis, opt_level="Aggressive"))
        rep_opt = evaluate_matrix_clean(replace(spec, declared_configurations=other_cfgs + (opt_alias,)))
        self.assertEqual(rep_opt.overall_verdict, "violated")
        self.assertTrue(any(f.code == "equivalence-unjustified" and "profile_axis" in f.message for f in rep_opt.failures))

        # 3c. Equivalent member has different tls_provider -> fails closed!
        tls_alias = replace(alias_cfg, tls_provider="rustls-023")
        rep_tls = evaluate_matrix_clean(replace(spec, declared_configurations=other_cfgs + (tls_alias,)))
        self.assertEqual(rep_tls.overall_verdict, "violated")
        self.assertTrue(any(f.code == "equivalence-unjustified" and "tls_provider" in f.message for f in rep_tls.failures))

        # 3d. Justification member_feature_set disagrees with declared member_cfg.feature_set -> fails closed!
        j0 = spec.equivalence_justifications[0]
        bad_fs_j = make_equivalence_justification(
            equivalence_class_id=j0.equivalence_class_id,
            representative_cell_id=j0.representative_cell_id,
            public_root=j0.public_root,
            member_configuration_id=j0.member_configuration_id,
            member_profile_id=j0.member_profile_id,
            member_feature_set=("default", "macros", "openssl-010"),
            member_artifact_digest_sha256=j0.member_artifact_digest_sha256,
            member_dependency_digests=j0.member_dependency_digests,
            member_required_symbols=j0.member_required_symbols,
            compiler_id=j0.compiler_id,
            partition_receipt_sha256=j0.partition_receipt_sha256,
            partition_projection_digest=j0.partition_projection_digest,
        )
        rep_fs = evaluate_matrix_clean(replace(spec, equivalence_justifications=(bad_fs_j,) + spec.equivalence_justifications[1:]))
        self.assertEqual(rep_fs.overall_verdict, "violated")
        self.assertTrue(any(f.code == "equivalence-unjustified" and "member_feature_set" in f.message for f in rep_fs.failures))

        # 3e. representative_configuration_id points to non-representative config -> fails closed!
        self_rep_alias = replace(alias_cfg, representative_configuration_id=alias_cfg.configuration_id)
        rep_nonrep = evaluate_matrix_clean(replace(spec, declared_configurations=other_cfgs + (self_rep_alias,)))
        self.assertEqual(rep_nonrep.overall_verdict, "violated")
        self.assertTrue(any(f.code == "equivalence-unjustified" and "is_representative=True" in f.message for f in rep_nonrep.failures))

        # 3f. Missing or mismatched spec.feature_partition_digest -> fails closed!
        rep_nopart = evaluate_matrix_clean(replace(spec, feature_partition_digest=None))
        self.assertEqual(rep_nopart.overall_verdict, "violated")
        self.assertTrue(any(f.code == "equivalence-unjustified" and "feature_partition_digest" in f.message for f in rep_nopart.failures))

        rep_wrongpart = evaluate_matrix_clean(replace(spec, feature_partition_digest=_h("other-partition-receipt")))
        self.assertEqual(rep_wrongpart.overall_verdict, "violated")
        self.assertTrue(any(f.code == "equivalence-unjustified" and "mismatched feature-partition" in f.message for f in rep_wrongpart.failures))

    def test_negative_duplicate_ids_fail_closed_across_all_collections(self):
        # Finding 4: duplicate IDs must NEVER silently overwrite earlier entries!
        rust_spec = self._build_rust_driver_matrix()

        # 4a. Duplicate declared_configurations
        rep_cfg = evaluate_matrix_clean(
            replace(rust_spec, declared_configurations=rust_spec.declared_configurations + (rust_spec.declared_configurations[0],))
        )
        self.assertEqual(rep_cfg.overall_verdict, "violated")
        self.assertTrue(any("duplicate configuration_id" in f.message for f in rep_cfg.failures))

        # 4b. Duplicate public_roots
        rep_root = evaluate_matrix_clean(
            replace(rust_spec, public_roots=rust_spec.public_roots + (rust_spec.public_roots[0],))
        )
        self.assertEqual(rep_root.overall_verdict, "violated")
        self.assertTrue(any("duplicate public_root" in f.message for f in rep_root.failures))

        # 4c. Duplicate boundary_registry
        rep_breg = evaluate_matrix_clean(
            replace(rust_spec, boundary_registry=rust_spec.boundary_registry + (rust_spec.boundary_registry[0],))
        )
        self.assertEqual(rep_breg.overall_verdict, "violated")
        self.assertTrue(any(f.code == "boundary-promotion" and "duplicate boundary_id" in f.message for f in rep_breg.failures))

        # 4d. Duplicate equivalence_justifications
        rep_eq = evaluate_matrix_clean(
            replace(rust_spec, equivalence_justifications=rust_spec.equivalence_justifications + (rust_spec.equivalence_justifications[0],))
        )
        self.assertEqual(rep_eq.overall_verdict, "violated")
        self.assertTrue(any(f.code == "equivalence-unjustified" and "duplicate EquivalenceJustification" in f.message for f in rep_eq.failures))

        # 4e. Duplicate required_in_configs
        cid0 = rust_spec.declared_configurations[0].configuration_id
        dup_req_root = replace(rust_spec.public_roots[0], required_in_configs=(cid0, cid0))
        rep_req = evaluate_matrix_clean(
            replace(rust_spec, public_roots=(dup_req_root,) + rust_spec.public_roots[1:])
        )
        self.assertEqual(rep_req.overall_verdict, "violated")
        self.assertTrue(any("duplicate configuration_id" in f.message and "required_in_configs" in f.message for f in rep_req.failures))

        # 4f. Duplicate cell.linked_dependencies
        c0 = rust_spec.cells[0]
        dup_dep_cell = replace(c0, linked_dependencies=c0.linked_dependencies + (c0.linked_dependencies[0],))
        rep_dep = evaluate_matrix_clean(replace(rust_spec, cells=(dup_dep_cell,) + rust_spec.cells[1:]))
        self.assertEqual(rep_dep.overall_verdict, "violated")
        self.assertTrue(any(f.code == "dependency-drift" and "duplicate linked_dependencies" in f.message for f in rep_dep.failures))

        # 4g. Duplicate cell.boundary_entries
        dup_cb_cell = replace(c0, boundary_entries=c0.boundary_entries + (c0.boundary_entries[0],))
        rep_cb = evaluate_matrix_clean(replace(rust_spec, cells=(dup_cb_cell,) + rust_spec.cells[1:]))
        self.assertEqual(rep_cb.overall_verdict, "violated")
        self.assertTrue(any(f.code == "boundary-promotion" and "duplicate boundary_id" in f.message for f in rep_cb.failures))

    def test_negative_hardened_matrix_receipt_validator_rejects_forgeries(self):
        # Finding 5: forged ExecutableMatrix.antt hash, bool-as-int, bogus theorem prefixes,
        # path traversal in input_hashes, empty matrix_id, non-None reason, malformed excluded_extensions.
        spec = self._build_pure_proved_matrix()
        clean = evaluate_matrix_clean(spec)
        _, receipt = self._probe_antt(spec, clean, "hardened_val")
        self.assertEqual(receipt.status, "proved")
        base = receipt.to_dict()

        def resign(d: dict) -> dict:
            d = copy.deepcopy(d)
            d["receipt_fingerprint"] = compute_matrix_receipt_fingerprint(d)
            return d

        # 5a. Forged src/ExecutableMatrix.antt hash (weakened rule module) -> rejected!
        t_rules = copy.deepcopy(base)
        t_rules["input_hashes"]["src/ExecutableMatrix.antt"] = _h("weakened-antt-rules")
        self.assertFalse(validate_executable_matrix_evidence(resign(t_rules))[0])

        # 5b. bool-as-int bypass attempts (schema_version=True, exit codes=False) -> rejected!
        for field_name, bad_val in (
            ("schema_version", True),
            ("elaboration_exit_code", False),
            ("kernel_exit_code", False),
        ):
            t_bool = copy.deepcopy(base)
            t_bool[field_name] = bad_val
            self.assertFalse(validate_executable_matrix_evidence(resign(t_bool))[0], f"failed to reject {field_name}={bad_val}")

        # 5c. Empty package prefix ".handoff_chain_ok", mixed prefixes, and extra bogus theorem -> rejected!
        t_empty_pkg = copy.deepcopy(base)
        t_empty_pkg["theorems_verified"] = [t.split(".", 1)[1] if "." in t else t for t in t_empty_pkg["theorems_verified"]]
        t_empty_pkg["theorems_verified"] = ["." + t for t in t_empty_pkg["theorems_verified"]]
        self.assertFalse(validate_executable_matrix_evidence(resign(t_empty_pkg))[0])

        t_mixed_pkg = copy.deepcopy(base)
        t_mixed_pkg["theorems_verified"][-1] = "other_pkg." + t_mixed_pkg["theorems_verified"][-1].split(".", 1)[1]
        self.assertFalse(validate_executable_matrix_evidence(resign(t_mixed_pkg))[0])

        t_extra_thm = copy.deepcopy(base)
        t_extra_thm["theorems_verified"].append("m_hardened_val.bogus_extra_theorem")
        self.assertFalse(validate_executable_matrix_evidence(resign(t_extra_thm))[0])

        # 5d. Extra / path-traversal key in input_hashes -> rejected!
        t_trav = copy.deepcopy(base)
        t_trav["input_hashes"]["../etc/passwd"] = _h("traversal")
        self.assertFalse(validate_executable_matrix_evidence(resign(t_trav))[0])

        # 5e. Empty matrix_id, non-None reason when proved, duplicate assumptions, malformed excluded_extensions -> rejected!
        t_mid = copy.deepcopy(base)
        t_mid["matrix_id"] = "   "
        self.assertFalse(validate_executable_matrix_evidence(resign(t_mid))[0])

        t_reason = copy.deepcopy(base)
        t_reason["reason"] = "unexpected warning"
        self.assertFalse(validate_executable_matrix_evidence(resign(t_reason))[0])

        t_dup_assump = copy.deepcopy(base)
        t_dup_assump["overall_verdict"] = "complete-conditional"
        t_dup_assump["assumptions"] = ["a1", "a1"]
        self.assertFalse(validate_executable_matrix_evidence(resign(t_dup_assump))[0])

        t_bad_ext = copy.deepcopy(base)
        t_bad_ext["excluded_extensions"] = [{"status": "unexamined"}]
        self.assertFalse(validate_executable_matrix_evidence(resign(t_bad_ext))[0])


if __name__ == "__main__":
    unittest.main()
