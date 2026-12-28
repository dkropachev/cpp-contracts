//! Native Rust Seastar C++ pilot crate (`contracts-seastar`).
//!
//! Owns Seastar's embedded `.antt` models (`library`), C++ executable-pilot
//! harnesses & core-suite fixtures (`harnesses`), data-driven `align` and
//! `gate` executable pilot runners (`pilot`), declarative 7-area core-suite
//! alignment & 6-axis invalidation (`suite`), 6-profile & 5 unlisted-header
//! coverage policy (`coverage`), and `clap::Args` subcommand tree (`cli`).

pub mod cli;
pub mod coverage;
pub mod error;
pub mod harnesses;
pub mod library;
pub mod matrix;
pub mod pilot;
pub mod suite;
pub mod verify;

pub use coverage::{
    audit_seastar_coverage_policy, check_seastar_coverage_against_baseline,
    combine_seastar_profile_matrix, seastar_known_unlisted_header_set, seastar_scope_filter,
    SeastarCoveragePolicyReport, UnlistedHeaderSidecarStatus, SEASTAR_DECLARED_PROFILES,
    SEASTAR_UNLISTED_HEADERS,
};
pub use error::SeastarError;
pub use harnesses::{
    find_core_fixture, find_fixture_metadata, find_harness, stage_all_harnesses,
    stage_core_suite_fixtures, stage_harness, verify_embedded_harnesses_and_fixtures,
    EmbeddedAssetCategory, EmbeddedCppAsset, StagedCppAssets, SEASTAR_CORE_FIXTURES,
    SEASTAR_FIXTURE_METADATA, SEASTAR_HARNESSES,
};
pub use library::{
    all_seastar_models, embedded_seastar_manifest_sha256, find_seastar_model,
    load_embedded_seastar_manifest, stage_seastar_models, verify_embedded_seastar_manifest,
    EmbeddedSeastarModel, SeastarModelKind, SeastarModelManifest, SeastarModelManifestEntry,
    StagedSeastarModels, EMBEDDED_ANTT_COUNT, EMBEDDED_MODEL_TOTAL,
    EMBEDDED_SEASTAR_MANIFEST_JSON, EMBEDDED_SEASTAR_MODELS, SEASTAR_MANIFEST_KIND,
    SEASTAR_MANIFEST_SCHEMA_VERSION,
};
pub use matrix::{
    run_seastar_executable_matrix, SeastarExecutableMatrixResult, SeastarMatrixPilotSummary,
};
pub use pilot::{
    assert_pilot_receipt_honesty, build_seastar_pilot_config, pilot_spec,
    prepare_seastar_pilot_workspace, run_seastar_pilot, verify_pilot_source_anchors,
    verify_seastar_pilot_receipt, PilotAnchorReport, PilotMethodAnchor, PreparedPilotWorkspace,
    SeastarPilotKind, SeastarPilotRunResult, SeastarPilotSpec, VerifiedPilotAnchor,
    ALIGN_PILOT_SPEC, ALIGN_READY_ANCHORS, CLANG_CODEGEN_REPRESENTATION,
    CLANG_COMPILER_BOUNDARY_ID, GATE_PILOT_SPEC, GATE_READY_ANCHORS, PILOT_PROFILES,
};
pub use suite::{
    assess_seastar_async_target, build_seastar_core_suite_spec, check_seastar_suite_reusability,
    inspect_seastar_core_suite, resolve_seastar_core_area, run_seastar_core_suite,
    AreaSidecarSpec, CoreAnchorRecord, CoreAreaAlignmentRecord, CoreSidecarRecord,
    RetainedAnchorSpec, SeastarCoreAreaSpec, SeastarCoreSuiteAlignmentReport,
    CLEANUP_EXTERNAL_ASSUMPTIONS, CORE_ASYNC_AREAS, DEFER_HEADER_RELPATH, SEASTAR_CORE_AREAS,
};
pub use verify::{
    classify_seastar_source_domain, run_seastar_full_verification, SeastarFullVerificationReport,
    SeastarVerifyOptions, VerifiedDomainReceiptSummary, SEASTAR_VERIFIED_DOMAINS,
};
