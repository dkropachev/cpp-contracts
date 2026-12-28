//! Seastar declarative 7-area core-suite & subsystem boundary/sidecar alignment runner.
//!
//! Built on:
//! - `contracts_verify::suite::{CORE_SEASTAR_AREAS, Suite, Case, SuiteRunner,
//!   validate_core_seastar_suite, compute_invalidated_cases}`
//! - `contracts_verify::cpp_engines::asynchronous`
//! - `contracts_sidecar`
//! - `contracts_boundaries`
//!
//! Enforces fail-closed sidecar binding, non-promotion of annotation readiness
//! to proof verdicts, `progress.discharged_by_safety == false`, and 6-axis
//! provenance invalidation (`source`, `contracts`, `dependencies`, `model`,
//! `profile`, `toolchain`).

use contracts_boundaries::load_registry;
use contracts_schema::{
    canonical_json_sha256, is_valid_sha256_hex, load_config, read_regular_to_string,
    reject_symlink_ancestors, sha256_bytes, sha256_file, strict_contained_path, AnnotationStatus,
    ProgressRecord, ProofStatus,
};
use contracts_sidecar::parse_sidecar_str;
use contracts_verify::cpp_engines::asynchronous::{
    assess_async_entry, inspect_async_sidecar, AsyncEntryAssessment, AsyncTraceSupplement,
    DependencyPropagationReport, ShardModel,
};
use contracts_verify::engine::{AnTTExecutor, VerificationEngine};
use contracts_verify::model::{AsyncProgressSpec, VerificationTarget};
use contracts_verify::suite::{
    compute_invalidated_cases, validate_core_seastar_suite, Case, CaseExpectedOutcome,
    CaseProvenance, InvalidationAxis, InvalidationDiff, Suite, SuiteLanguage, SuiteRunReport,
    SuiteRunner, CORE_SEASTAR_AREAS,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::error::SeastarError;
use crate::harnesses::find_core_fixture;

/// Async-focused subset of the 7 core Seastar semantic areas.
pub const CORE_ASYNC_AREAS: &[&str] = &[
    "cancellation",
    "future-completion",
    "coroutine-lifetimes",
    "shard-ownership",
];

/// Canonical external assumptions for the reviewed `deferred.cc` cleanup component.
pub const CLEANUP_EXTERNAL_ASSUMPTIONS: &[&str] = &[
    "standard-scalar-allocation-v1",
    "cxx-scalar-exception-unwinding-v1",
    "clang-ca7933-builtin-move-998-v1",
];

/// Expected live SHA-256 of Seastar's `include/seastar/util/defer.hh` for reviewed cleanup anchors.
pub const DEFER_HEADER_RELPATH: &str = "include/seastar/util/defer.hh";

/// Retained canonical function anchor checked inside a core-suite area sidecar.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RetainedAnchorSpec {
    pub name: &'static str,
    pub canonical_id: &'static str,
    pub file: &'static str,
    pub line: u64,
}

/// Sidecar-to-source binding pair checked inside a core-suite area.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AreaSidecarSpec {
    pub sidecar_relpath: &'static str,
    pub source_relpath: &'static str,
    pub min_ready_count: usize,
    pub embedded_fixture_sidecar: Option<&'static str>,
}

/// Declarative specification for one of Seastar's 7 core semantic areas.
#[derive(Debug, Clone, Copy)]
pub struct SeastarCoreAreaSpec {
    pub short_name: &'static str,
    pub canonical_area: &'static str,
    pub headers: &'static [&'static str],
    pub sidecars: &'static [AreaSidecarSpec],
    pub retained_anchors: &'static [RetainedAnchorSpec],
}

/// All 7 Seastar core semantic areas matching `contracts_verify::suite::CORE_SEASTAR_AREAS`.
pub static SEASTAR_CORE_AREAS: &[SeastarCoreAreaSpec] = &[
    SeastarCoreAreaSpec {
        short_name: "gate",
        canonical_area: "gate-closure-accounting",
        headers: &["include/seastar/core/gate.hh"],
        sidecars: &[AreaSidecarSpec {
            sidecar_relpath: "include/seastar/core/gate.hh.contracts.hpp",
            source_relpath: "include/seastar/core/gate.hh",
            min_ready_count: 41,
            embedded_fixture_sidecar: None,
        }],
        retained_anchors: &[
            RetainedAnchorSpec {
                name: "seastar::gate::try_enter",
                canonical_id: "clang:989d9d58beefed38aa787af815a3dbcc04ce59db39ff482cc3f393deb434a788",
                file: "include/seastar/core/gate.hh",
                line: 112,
            },
            RetainedAnchorSpec {
                name: "seastar::gate::leave",
                canonical_id: "clang:ab22cffd462290eefdb2bbc5562b4332a768366e6141eef7b9cb34f73715a613",
                file: "include/seastar/core/gate.hh",
                line: 132,
            },
            RetainedAnchorSpec {
                name: "seastar::gate::close",
                canonical_id: "clang:0c2bf804e4dfa655e2d00f3f759908a5b5bdb183b5513bc5ea6e9868770a678c",
                file: "include/seastar/core/gate.hh",
                line: 157,
            },
            RetainedAnchorSpec {
                name: "seastar::gate::get_count",
                canonical_id: "clang:4118c42a62f6b7b6770e93bb1aa9005103604b0ac9bda0dec176b12738d39dce",
                file: "include/seastar/core/gate.hh",
                line: 167,
            },
            RetainedAnchorSpec {
                name: "seastar::gate::is_closed",
                canonical_id: "clang:d3bc74e12cf5b8288fdbd11929f7cd94fc671a5b5a15c111c76b1bcc671952d2",
                file: "include/seastar/core/gate.hh",
                line: 172,
            },
        ],
    },
    SeastarCoreAreaSpec {
        short_name: "semaphore",
        canonical_area: "semaphore-accounting",
        headers: &[
            "include/seastar/core/semaphore.hh",
            "src/core/semaphore.cc",
            "include/seastar/core/condition-variable.hh",
            "src/core/condition-variable.cc",
        ],
        sidecars: &[
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/core/semaphore.hh.contracts.hpp",
                source_relpath: "include/seastar/core/semaphore.hh",
                min_ready_count: 64,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "src/core/semaphore.cc.contracts.hpp",
                source_relpath: "src/core/semaphore.cc",
                min_ready_count: 15,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/core/condition-variable.hh.contracts.hpp",
                source_relpath: "include/seastar/core/condition-variable.hh",
                min_ready_count: 39,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "src/core/condition-variable.cc.contracts.hpp",
                source_relpath: "src/core/condition-variable.cc",
                min_ready_count: 11,
                embedded_fixture_sidecar: None,
            },
        ],
        retained_anchors: &[
            RetainedAnchorSpec {
                name: "seastar::basic_semaphore::wake_waiters",
                canonical_id: "clang:0dfc276e5a429faa84e1076f8fbc22a18d798023cc2f19c0831c4f3f20875098",
                file: "include/seastar/core/semaphore.hh",
                line: 239,
            },
            RetainedAnchorSpec {
                name: "seastar::basic_semaphore::signal",
                canonical_id: "clang:d62cb8d0f8ac52255eacfa424f4a197a635ca8553a60e724086110dcef0f57b5",
                file: "include/seastar/core/semaphore.hh",
                line: 420,
            },
            RetainedAnchorSpec {
                name: "seastar::basic_semaphore::try_wait",
                canonical_id: "clang:b1ecd659aa0034862bba9cf55b92d55906870fbbbf7e0729fe69ef7b615d1800",
                file: "include/seastar/core/semaphore.hh",
                line: 453,
            },
            RetainedAnchorSpec {
                name: "seastar::condition_variable::wait",
                canonical_id: "clang:cfaf5c1eb7082b42644412486254119035bff6cced69247758c0ac9abcf286f8",
                file: "include/seastar/core/condition-variable.hh",
                line: 212,
            },
            RetainedAnchorSpec {
                name: "seastar::condition_variable::signal",
                canonical_id: "clang:522aa1d1f216495f09521749c83e9684e9708a46d1b45e3dd8a95cb7c3988440",
                file: "src/core/condition-variable.cc",
                line: 70,
            },
            RetainedAnchorSpec {
                name: "seastar::condition_variable::broadcast",
                canonical_id: "clang:137c43297c16413b164267628d1570fa0e87436e54ea439a68aa066953b6cc48",
                file: "src/core/condition-variable.cc",
                line: 77,
            },
            RetainedAnchorSpec {
                name: "seastar::condition_variable::broken",
                canonical_id: "clang:bd0c1f9cb91ae2cb9464f022906ff3c89f2906374aab55a7e5dd87a7dc58320d",
                file: "src/core/condition-variable.cc",
                line: 97,
            },
        ],
    },
    SeastarCoreAreaSpec {
        short_name: "cancellation",
        canonical_area: "cancellation",
        headers: &["include/seastar/core/abort_source.hh"],
        sidecars: &[AreaSidecarSpec {
            sidecar_relpath: "include/seastar/core/abort_source.hh.contracts.hpp",
            source_relpath: "include/seastar/core/abort_source.hh",
            min_ready_count: 22,
            embedded_fixture_sidecar: None,
        }],
        retained_anchors: &[
            RetainedAnchorSpec {
                name: "seastar::abort_source::subscription::on_abort",
                canonical_id: "clang:d9af9b536989c5b6a27b2aa7af1d45e2640a0affe8e09ed7f0fdcfb660e29421",
                file: "include/seastar/core/abort_source.hh",
                line: 90,
            },
            RetainedAnchorSpec {
                name: "seastar::abort_source::do_request_abort",
                canonical_id: "clang:afdbb1d10c60d28ec7a7b35ef65cdf240331f4093e29d79114c297038baa8cbd",
                file: "include/seastar/core/abort_source.hh",
                line: 127,
            },
        ],
    },
    SeastarCoreAreaSpec {
        short_name: "future_completion",
        canonical_area: "future-completion",
        headers: &[
            "include/seastar/core/future.hh",
            "src/core/future.cc",
            "include/seastar/core/when_all.hh",
        ],
        sidecars: &[
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/core/future.hh.contracts.hpp",
                source_relpath: "include/seastar/core/future.hh",
                min_ready_count: 237,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "src/core/future.cc.contracts.hpp",
                source_relpath: "src/core/future.cc",
                min_ready_count: 27,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/core/when_all.hh.contracts.hpp",
                source_relpath: "include/seastar/core/when_all.hh",
                min_ready_count: 48,
                embedded_fixture_sidecar: None,
            },
        ],
        retained_anchors: &[
            RetainedAnchorSpec {
                name: "seastar::future_state::set",
                canonical_id: "clang:ea3680c4de7fb2f151f2b903946a2e9f451cced1ba7fb52c04d5074d959b6fdd",
                file: "include/seastar/core/future.hh",
                line: 698,
            },
            RetainedAnchorSpec {
                name: "seastar::future::available",
                canonical_id: "clang:50b7132e6cdc1fc0ff9ae7f018faa11513fceac8f86d9c95f1e8bd713c6f737d",
                file: "include/seastar/core/future.hh",
                line: 1631,
            },
            RetainedAnchorSpec {
                name: "seastar::future::failed",
                canonical_id: "clang:f5dc7fafa9008b62351041d2191edf75059769ef991848a6fbad946ecae670fb",
                file: "include/seastar/core/future.hh",
                line: 1639,
            },
            RetainedAnchorSpec {
                name: "seastar::promise::get_future",
                canonical_id: "clang:21dcfc0f9afcdf304f48efb5182f84274a7abde5a2c0bfdc373dfe2c90bf9712",
                file: "include/seastar/core/future.hh",
                line: 2191,
            },
            RetainedAnchorSpec {
                name: "seastar::internal::promise_base::clear_on_broken",
                canonical_id: "clang:983d051c352c36dd48aef3d2f893dda9ab947c7b56bb7ec2e230000aa3f24d3b",
                file: "src/core/future.cc",
                line: 83,
            },
            RetainedAnchorSpec {
                name: "seastar::when_all",
                canonical_id: "clang:f3ef85b34d5ade804b389b67cc83c40375c5d453d25dde80c8d5281f488df208",
                file: "include/seastar/core/when_all.hh",
                line: 248,
            },
        ],
    },
    SeastarCoreAreaSpec {
        short_name: "cleanup",
        canonical_area: "cleanup",
        headers: &["include/seastar/util/defer.hh"],
        sidecars: &[
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/util/defer.hh.contracts.hpp",
                source_relpath: "include/seastar/util/defer.hh",
                min_ready_count: 7,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "contracts/core-suite/fixtures/deferred.cc.contracts.hpp",
                source_relpath: "contracts/core-suite/fixtures/deferred.cc",
                min_ready_count: 4,
                embedded_fixture_sidecar: Some("deferred.cc.contracts.hpp"),
            },
        ],
        retained_anchors: &[
            RetainedAnchorSpec {
                name: "seastar::deferred_action::~deferred_action",
                canonical_id: "clang:9782a75e02be675da586095df02f736e70579ad7e837a06a7088171b7f7377b8",
                file: "include/seastar/util/defer.hh",
                line: 60,
            },
            RetainedAnchorSpec {
                name: "seastar::deferred_action::cancel",
                canonical_id: "clang:652c68a68fd5f5877c0a6b5343a18165d1370901bd0bcb9dd2421a524774b951",
                file: "include/seastar/util/defer.hh",
                line: 61,
            },
            RetainedAnchorSpec {
                name: "seastar::defer",
                canonical_id: "clang:7de2d6bef1d6b42e705f3c4db11d5d08697ecbe385a0200e3537bd6be48fff7c",
                file: "include/seastar/util/defer.hh",
                line: 68,
            },
            RetainedAnchorSpec {
                name: "cleanup_normal",
                canonical_id: "clang:b2383e509da2b448291dafa443c8dbf118bf56d0a13e97db837f454555a45bd3",
                file: "contracts/core-suite/fixtures/deferred.cc",
                line: 13,
            },
            RetainedAnchorSpec {
                name: "cleanup_cancel",
                canonical_id: "clang:054c1b38e09dae9740d3b39b90cc8b1b4d8b9908456a30254e96d6f7ae5ded13",
                file: "contracts/core-suite/fixtures/deferred.cc",
                line: 19,
            },
            RetainedAnchorSpec {
                name: "cleanup_move",
                canonical_id: "clang:a1a06cf51285d635b223e3870d260aae033ff6b90a1f050ec50f46cf5c98c810",
                file: "contracts/core-suite/fixtures/deferred.cc",
                line: 28,
            },
            RetainedAnchorSpec {
                name: "cleanup_exception",
                canonical_id: "clang:6aa8ee12c2c06921ec0726ca54e11224e81bb5895ab7c80e44e00ba080c6798e",
                file: "contracts/core-suite/fixtures/deferred.cc",
                line: 37,
            },
        ],
    },
    SeastarCoreAreaSpec {
        short_name: "coroutine_lifetimes",
        canonical_area: "coroutine-lifetimes",
        headers: &[
            "include/seastar/core/coroutine.hh",
            "include/seastar/coroutine/all.hh",
            "include/seastar/coroutine/as_future.hh",
            "include/seastar/coroutine/exception.hh",
            "include/seastar/coroutine/generator.hh",
            "include/seastar/coroutine/switch_to.hh",
        ],
        sidecars: &[
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/core/coroutine.hh.contracts.hpp",
                source_relpath: "include/seastar/core/coroutine.hh",
                min_ready_count: 50,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/coroutine/all.hh.contracts.hpp",
                source_relpath: "include/seastar/coroutine/all.hh",
                min_ready_count: 13,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/coroutine/as_future.hh.contracts.hpp",
                source_relpath: "include/seastar/coroutine/as_future.hh",
                min_ready_count: 8,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/coroutine/exception.hh.contracts.hpp",
                source_relpath: "include/seastar/coroutine/exception.hh",
                min_ready_count: 12,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/coroutine/generator.hh.contracts.hpp",
                source_relpath: "include/seastar/coroutine/generator.hh",
                min_ready_count: 76,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/coroutine/switch_to.hh.contracts.hpp",
                source_relpath: "include/seastar/coroutine/switch_to.hh",
                min_ready_count: 8,
                embedded_fixture_sidecar: None,
            },
        ],
        retained_anchors: &[
            RetainedAnchorSpec {
                name: "seastar::internal::coroutine_traits_base::promise_type::unhandled_exception",
                canonical_id: "clang:2b42b8166d8172ef683e5c1bf403df632fa10a6902f74dc5637baea09e445118",
                file: "include/seastar/core/coroutine.hh",
                line: 129,
            },
            RetainedAnchorSpec {
                name: "seastar::internal::awaiter::await_suspend",
                canonical_id: "clang:4db8eaa3e2de0b61344251f648b508df020b91e787ffb137dd259325ef2a4be2",
                file: "include/seastar/core/coroutine.hh",
                line: 209,
            },
            RetainedAnchorSpec {
                name: "seastar::internal::awaiter::await_ready",
                canonical_id: "clang:0e177011b1b865116c195e5fc1e633c10e488ea0420a6b879c99809a819fe978",
                file: "include/seastar/core/coroutine.hh",
                line: 232,
            },
            RetainedAnchorSpec {
                name: "seastar::internal::awaiter::await_resume",
                canonical_id: "clang:56cededccb7f0327ab1f92d7ad327ab47941b184743c10dc84b92cd97898101e",
                file: "include/seastar/core/coroutine.hh",
                line: 246,
            },
            RetainedAnchorSpec {
                name: "seastar::coroutine::all::awaiter::await_suspend",
                canonical_id: "clang:3b086f950de22a2da9f305242f4fa6e6d53a0a33fe8cb0ddb45d31b69dec24c8",
                file: "include/seastar/coroutine/all.hh",
                line: 165,
            },
            RetainedAnchorSpec {
                name: "seastar::coroutine::switch_to::await_suspend",
                canonical_id: "clang:36938ac3c49f7f21ac449b0acc10be31d32f55448199f6db462a92c1c7f78112",
                file: "include/seastar/coroutine/switch_to.hh",
                line: 73,
            },
        ],
    },
    SeastarCoreAreaSpec {
        short_name: "shard_ownership",
        canonical_area: "shard-ownership",
        headers: &[
            "include/seastar/core/sharded.hh",
            "include/seastar/core/smp.hh",
        ],
        sidecars: &[
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/core/sharded.hh.contracts.hpp",
                source_relpath: "include/seastar/core/sharded.hh",
                min_ready_count: 123,
                embedded_fixture_sidecar: None,
            },
            AreaSidecarSpec {
                sidecar_relpath: "include/seastar/core/smp.hh.contracts.hpp",
                source_relpath: "include/seastar/core/smp.hh",
                min_ready_count: 50,
                embedded_fixture_sidecar: None,
            },
        ],
        retained_anchors: &[
            RetainedAnchorSpec {
                name: "seastar::sharded::stop",
                canonical_id: "clang:c71e26bdb135c9293110c726c7c05d3a1d3cfa426515746542b3ee89476a04c1",
                file: "include/seastar/core/sharded.hh",
                line: 721,
            },
            RetainedAnchorSpec {
                name: "seastar::sharded::local",
                canonical_id: "clang:cba193f8975cd97151bd0f0e3b58eeb5c01359cfa57e22cd08a054b37c918203",
                file: "include/seastar/core/sharded.hh",
                line: 894,
            },
            RetainedAnchorSpec {
                name: "seastar::smp::submit_to",
                canonical_id: "clang:be369427d6de1cb214e7395626372073c7318d07dde4d5d59d649f4fcbd9c384",
                file: "include/seastar/core/smp.hh",
                line: 450,
            },
        ],
    },
];

/// Digest summary of one verified core-suite sidecar.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreSidecarRecord {
    pub file: String,
    pub linked_source: String,
    pub embedded: bool,
    pub sha256: String,
    pub proof_status: ProofStatus,
    pub target_count: usize,
    pub ready_count: usize,
    pub pending_count: usize,
}

/// Verified retained anchor entry inside a core-suite alignment report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreAnchorRecord {
    pub name: String,
    pub canonical_id: String,
    pub file: String,
    pub line: u64,
}

/// Alignment summary for one of Seastar's 7 core semantic areas.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreAreaAlignmentRecord {
    pub short_name: String,
    pub canonical_area: String,
    pub is_async_area: bool,
    pub headers: BTreeMap<String, String>,
    pub sidecars: Vec<CoreSidecarRecord>,
    pub retained_anchors: Vec<CoreAnchorRecord>,
    pub status: ProofStatus,
    pub mir_status: ProofStatus,
}

/// Sealed 7-area Seastar core-suite alignment report.
///
/// Strictly enforces:
/// - `status == ProofStatus::Unproved` (annotation readiness is never proof)
/// - `full_suite_acceptance == false`
/// - `progress.discharged_by_safety == false`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SeastarCoreSuiteAlignmentReport {
    pub schema_version: u32,
    pub kind: String,
    pub status: ProofStatus,
    pub full_suite_acceptance: bool,
    pub boundary_registry_sha256: String,
    pub boundary_entry_count: usize,
    pub required_areas: Vec<String>,
    pub async_areas: Vec<String>,
    pub invalidation_axes: Vec<InvalidationAxis>,
    pub areas: BTreeMap<String, CoreAreaAlignmentRecord>,
    pub progress: ProgressRecord,
    pub limits: Vec<String>,
    pub fingerprint: String,
}

/// Resolve a short alias (`"gate"`, `"semaphore"`, etc.) or canonical area name
/// to one of the 7 `CORE_SEASTAR_AREAS`.
pub fn resolve_seastar_core_area(name: &str) -> Result<&'static str, SeastarError> {
    for area in SEASTAR_CORE_AREAS {
        if area.short_name == name || area.canonical_area == name {
            return Ok(area.canonical_area);
        }
    }
    Err(SeastarError::Suite(format!(
        "unknown Seastar core semantic area `{name}`"
    )))
}

/// Inspect and verify all 7 Seastar core semantic areas against real headers,
/// adjacent sidecars, embedded core-suite cleanup fixture sidecar, and
/// `contracts/boundaries.toml`.
pub fn inspect_seastar_core_suite(
    seastar_root: &Path,
) -> Result<SeastarCoreSuiteAlignmentReport, SeastarError> {
    reject_symlink_ancestors(seastar_root, None)?;

    let cfg = load_config(&strict_contained_path(seastar_root, "contracts.toml")?)?;
    let boundary_path = strict_contained_path(seastar_root, &cfg.boundaries.registry)?;
    let boundary_registry_sha256 = sha256_file(&boundary_path)?;
    let (registry, _) = load_registry(&boundary_path, seastar_root, false)?;

    let mut areas = BTreeMap::new();
    let mut resolved_order = Vec::with_capacity(SEASTAR_CORE_AREAS.len());

    for area in SEASTAR_CORE_AREAS {
        if !CORE_SEASTAR_AREAS.contains(&area.canonical_area) {
            return Err(SeastarError::Suite(format!(
                "area `{}` is not in CORE_SEASTAR_AREAS",
                area.canonical_area
            )));
        }
        resolved_order.push(area.canonical_area);

        let mut headers = BTreeMap::new();
        for rel in area.headers {
            let p = strict_contained_path(seastar_root, rel)?;
            headers.insert((*rel).to_string(), sha256_file(&p)?);
        }

        let mut sidecars = Vec::with_capacity(area.sidecars.len());
        let mut bound_by_id: BTreeMap<String, (String, u64)> = BTreeMap::new();

        for sc in area.sidecars {
            let (text, sha, embedded) = if let Some(fixture_name) = sc.embedded_fixture_sidecar {
                let asset = find_core_fixture(fixture_name).ok_or_else(|| {
                    SeastarError::Suite(format!(
                        "missing embedded core-suite fixture sidecar `{fixture_name}`"
                    ))
                })?;
                (
                    asset.content.to_string(),
                    sha256_bytes(asset.content.as_bytes()),
                    true,
                )
            } else {
                let sc_path = strict_contained_path(seastar_root, sc.sidecar_relpath)?;
                let _src_path = strict_contained_path(seastar_root, sc.source_relpath)?;
                let async_binding = inspect_async_sidecar(&sc_path)?;
                if async_binding.proof_status != ProofStatus::Unproved {
                    return Err(SeastarError::Suite(format!(
                        "sidecar `{}` cannot assert proved status",
                        sc.sidecar_relpath
                    )));
                }
                let raw = read_regular_to_string(&sc_path)?;
                (raw, async_binding.sidecar_sha256, false)
            };

            let parsed = parse_sidecar_str(sc.sidecar_relpath, &text, Some(sc.source_relpath))?;
            let ready_count = parsed
                .target_blocks
                .iter()
                .filter(|t| t.status == AnnotationStatus::Ready)
                .count();
            let pending_count = parsed.target_blocks.len() - ready_count;
            if ready_count < sc.min_ready_count {
                return Err(SeastarError::Suite(format!(
                    "sidecar `{}` lost ready contracts: observed {ready_count} < {}",
                    sc.sidecar_relpath, sc.min_ready_count
                )));
            }
            for target in &parsed.target_blocks {
                bound_by_id.insert(
                    target.bind.id.clone(),
                    (target.bind.owner.file.clone(), target.bind.owner.line as u64),
                );
            }
            sidecars.push(CoreSidecarRecord {
                file: sc.sidecar_relpath.to_string(),
                linked_source: sc.source_relpath.to_string(),
                embedded,
                sha256: sha,
                proof_status: ProofStatus::Unproved,
                target_count: parsed.target_blocks.len(),
                ready_count,
                pending_count,
            });
        }

        let mut retained_anchors = Vec::with_capacity(area.retained_anchors.len());
        for anchor in area.retained_anchors {
            if !anchor
                .canonical_id
                .strip_prefix("clang:")
                .is_some_and(is_valid_sha256_hex)
            {
                return Err(SeastarError::Suite(format!(
                    "non-canonical anchor ID `{}` for `{}`",
                    anchor.canonical_id, anchor.name
                )));
            }
            let (obs_file, obs_line) = bound_by_id.get(anchor.canonical_id).ok_or_else(|| {
                SeastarError::Suite(format!(
                    "area `{}` sidecars missing retained canonical anchor `{}` ({})",
                    area.canonical_area, anchor.name, anchor.canonical_id
                ))
            })?;
            if obs_file != anchor.file || *obs_line != anchor.line {
                return Err(SeastarError::Suite(format!(
                    "retained anchor `{}` drifted: expected {}:{}, observed {obs_file}:{obs_line}",
                    anchor.name, anchor.file, anchor.line
                )));
            }
            retained_anchors.push(CoreAnchorRecord {
                name: anchor.name.to_string(),
                canonical_id: anchor.canonical_id.to_string(),
                file: anchor.file.to_string(),
                line: anchor.line,
            });
        }

        areas.insert(
            area.canonical_area.to_string(),
            CoreAreaAlignmentRecord {
                short_name: area.short_name.to_string(),
                canonical_area: area.canonical_area.to_string(),
                is_async_area: CORE_ASYNC_AREAS.contains(&area.canonical_area),
                headers,
                sidecars,
                retained_anchors,
                status: ProofStatus::Unproved,
                mir_status: ProofStatus::Unproved,
            },
        );
    }

    if resolved_order.as_slice() != CORE_SEASTAR_AREAS {
        return Err(SeastarError::Suite(
            "Seastar core-suite area coverage does not match CORE_SEASTAR_AREAS".to_string(),
        ));
    }

    let progress = ProgressRecord {
        outcome: ProofStatus::Unproved,
        discharged_by_safety: false,
        premises: vec![
            "progress obligations require explicit scheduling/fairness premises and separate proofs"
                .to_string(),
        ],
    };
    progress.validate()?;

    let mut report = SeastarCoreSuiteAlignmentReport {
        schema_version: 1,
        kind: "seastar-core-suite-alignment".to_string(),
        status: ProofStatus::Unproved,
        full_suite_acceptance: false,
        boundary_registry_sha256,
        boundary_entry_count: registry.entries.len(),
        required_areas: CORE_SEASTAR_AREAS.iter().map(|s| (*s).to_string()).collect(),
        async_areas: CORE_ASYNC_AREAS.iter().map(|s| (*s).to_string()).collect(),
        invalidation_axes: InvalidationAxis::ALL.to_vec(),
        areas,
        progress,
        limits: vec![
            "anchor and sidecar alignment verifies source/contract bindings across all 7 areas; it proves neither source nor MIR".to_string(),
            "annotation readiness (status=ready) is never promoted to proof verdicts".to_string(),
            "progress stays strictly separate from safety (discharged_by_safety=false)".to_string(),
        ],
        fingerprint: String::new(),
    };
    report.fingerprint = canonical_json_sha256(&report)?;
    Ok(report)
}

/// Build a canonical declarative `contracts_verify::suite::Suite` covering all 7
/// `CORE_SEASTAR_AREAS` with both positive (conditional) and negative (violated)
/// regression cases, validated fail-closed by `validate_core_seastar_suite`.
pub fn build_seastar_core_suite_spec(profile_id: &str) -> Result<Suite, SeastarError> {
    let mut cases = Vec::with_capacity(SEASTAR_CORE_AREAS.len() * 2);

    for area in SEASTAR_CORE_AREAS {
        let primary_anchor = area.retained_anchors.first().ok_or_else(|| {
            SeastarError::Suite(format!(
                "area `{}` has no retained anchor",
                area.canonical_area
            ))
        })?;
        cases.push(Case {
            name: format!("{}-positive", area.short_name),
            target_id: primary_anchor.canonical_id.to_string(),
            profile_id: profile_id.to_string(),
            areas: vec![area.canonical_area.to_string()],
            expected_outcome: CaseExpectedOutcome::Conditional,
            external_assumptions: vec![format!("seastar-boundary:{}", area.canonical_area)],
            expected_failed_obligation: None,
        });

        let neg_id = format!(
            "clang:{}",
            sha256_bytes(format!("seastar-negative:{}:{profile_id}", area.canonical_area).as_bytes())
        );
        cases.push(Case {
            name: format!("{}-negative", area.short_name),
            target_id: neg_id,
            profile_id: profile_id.to_string(),
            areas: vec![area.canonical_area.to_string()],
            expected_outcome: CaseExpectedOutcome::Violated,
            external_assumptions: Vec::new(),
            expected_failed_obligation: Some(format!("{}:invariant", area.canonical_area)),
        });
    }

    let suite = Suite {
        name: "seastar-core-suite".to_string(),
        language: SuiteLanguage::Cpp,
        required_areas: CORE_SEASTAR_AREAS.iter().map(|s| (*s).to_string()).collect(),
        cases,
        progress_premises: vec![
            "fair-shard-reactor-scheduling-premise".to_string(),
            "eventual-holder-and-permit-release-premise".to_string(),
        ],
        scheduling_premises: Vec::new(),
        require_negative_per_area: true,
    };
    validate_core_seastar_suite(&suite)?;
    Ok(suite)
}

/// Execute a validated 7-area Seastar core `Suite` via `SuiteRunner` and enforce
/// strict safety/progress separation.
pub fn run_seastar_core_suite<E: AnTTExecutor>(
    suite: &Suite,
    engine: &VerificationEngine<E>,
    targets: &BTreeMap<(String, String), VerificationTarget>,
    provenances: &BTreeMap<(String, String), CaseProvenance>,
) -> Result<SuiteRunReport, SeastarError> {
    validate_core_seastar_suite(suite)?;
    let report = SuiteRunner::run(suite, engine, targets, provenances)?;
    if report.progress.discharged_by_safety || report.progress.outcome != ProofStatus::Unproved {
        return Err(SeastarError::Suite(
            "suite report violated progress.discharged_by_safety == false".to_string(),
        ));
    }
    Ok(report)
}

/// Check 6-axis provenance invalidation (`source`, `contracts`, `dependencies`,
/// `model`, `profile`, `toolchain`) between two `SuiteRunReport`s, refusing stale reuse.
pub fn check_seastar_suite_reusability(
    previous: &SuiteRunReport,
    current: &SuiteRunReport,
) -> Result<InvalidationDiff, SeastarError> {
    for (label, report) in [("previous", previous), ("current", current)] {
        if report.progress.discharged_by_safety {
            return Err(SeastarError::Suite(format!(
                "{label} suite report must keep progress.discharged_by_safety == false"
            )));
        }
    }
    let diff = compute_invalidated_cases(previous, current)?;
    let valid_axes: BTreeSet<InvalidationAxis> = InvalidationAxis::ALL.iter().copied().collect();
    for axis in &diff.invalidated_axes {
        if !valid_axes.contains(axis) {
            return Err(SeastarError::Suite(format!(
                "unexpected invalidation axis `{}`",
                axis.as_str()
            )));
        }
    }
    Ok(diff)
}

/// Wrapper around `contracts_verify::cpp_engines::asynchronous::assess_async_entry`
/// enforcing Seastar's strict safety/progress separation and non-promotion rules.
#[allow(clippy::too_many_arguments)]
pub fn assess_seastar_async_target(
    profile: &str,
    target_id: &str,
    candidate_safety_status: ProofStatus,
    shard_model: Option<&ShardModel>,
    dependency_propagation: DependencyPropagationReport,
    trace_supplement: Option<&AsyncTraceSupplement>,
    progress_spec: Option<&AsyncProgressSpec>,
    checked_progress_proof: bool,
) -> Result<AsyncEntryAssessment, SeastarError> {
    let assessment = assess_async_entry(
        profile,
        target_id,
        candidate_safety_status,
        shard_model,
        dependency_propagation,
        trace_supplement,
        progress_spec,
        checked_progress_proof,
    )?;
    if assessment.progress.discharged_by_safety {
        return Err(SeastarError::Suite(
            "async assessment violated progress.discharged_by_safety == false".to_string(),
        ));
    }
    Ok(assessment)
}
