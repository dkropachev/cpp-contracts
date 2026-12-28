//! Fail-closed dual-kernel AnTT runner, constructive `seplogic` subset isolator,
//! `.oantt` binary/header/axiom inspector, and SHA-256 pinned `.antt` library
//! packager for `dkropachev/cpp-contracts`.

pub mod auditor;
pub mod constructive;
pub mod error;
pub mod library;
pub mod oantt;
pub mod parser;
pub mod runner;

pub use auditor::{
    audit_antt_source, derive_constructive_iprod, derive_constructive_opt,
    derive_constructive_pos_share, derive_constructive_seplogic_module,
    require_constructive_source, stage_constructive_directory, stage_verified_constructive_file,
    upstream_seplogic_relpath, AuditDiagnostic, AuditViolationKind, StagedConstructiveFile,
    UPSTREAM_AXIOM_MODULES,
};
pub use constructive::{
    build_constructive_seplogic_overlay, materialize_constructive_closure,
    ConstructiveModuleRecord, ConstructiveOverlayReceipt,
};
pub use error::AnTTError;
pub use library::{
    all_packaged_libraries, embedded_manifest_sha256, find_library, load_embedded_manifest,
    stage_packaged_library, verify_embedded_manifest, LibraryManifest, LibraryManifestEntry,
    PackagedLibrary, EMBEDDED_MANIFEST_JSON, PACKAGED_LIBRARIES,
};
pub use oantt::{
    inspect_clean_oantt_file, inspect_oantt_cache_dir, inspect_oantt_file, is_safe_module_name,
    parse_oantt_bytes, CacheInspection, OanttInfo, MIN_OANTT_FORMAT_VERSION, OANTT_BODY_MAGIC,
};
pub use parser::{
    parse_antt_check_output, parse_antt_core_output, validate_no_forbidden_flags,
    AnTTCheckSummary, AnTTCoreSummary, ModuleCheckLine, FORBIDDEN_ANTT_FLAGS,
};
pub use runner::{
    AnTTProjectInput, AnTTReceipt, AnTTRunner, AnTTToolIdentity, AnTTToolchain, DualKernelVerdict,
    OanttReceiptEntry, ANTT_RECEIPT_KIND, ANTT_RECEIPT_SCHEMA_VERSION,
};
