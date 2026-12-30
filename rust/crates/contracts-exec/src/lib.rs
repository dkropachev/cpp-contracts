//! Native Rust M2 executable assurance engine (`contracts-exec`, Issue #297).
//!
//! Provides five fail-closed, axiom-clean verification modules:
//!   1. `llvm_ir` (`#201`) — LLVM 22 DataLayout, IR parser, clang++/rustc extraction,
//!      path-complete symbolic CFG with typed `SymMemSlot`, and `LlvmCorrespondence.antt` replay.
//!   2. `target_x86_64` (`#203`) — raw ELF64 `ET_REL` parser, checked x86-64 byte decoder
//!      with CPU feature gating, System V AMD64 ABI symbolic executor, and `TargetX86_64.antt` replay.
//!   3. `concurrency_lowering` (`#205`) — x86-64 TSO memory-ordering verification,
//!      coroutine/RAII 5-exit single-drop modeling, HALO taint-escape analysis, and
//!      `ConcurrencyLowering.antt` replay.
//!   4. `pilot` (`#18`, `#209`) — declarative 4-stage axiom-clean pilot runner and
//!      10-axis fail-closed invalidation verifier.
//!   5. `matrix` (`#210`) — complete 5-stage executable coverage matrix evaluator across
//!      C++ and Rust profiles with clean-vs-incremental equivalence and `ExecutableMatrix.antt` replay.

pub mod bitfield;
pub mod concurrency_lowering;
pub mod coro_lowering;
pub mod cpp_m2;
pub mod declaration;
pub mod deployment;
pub mod ebpf;
pub mod error;
pub mod library;
pub mod linked;
pub mod llvm_ir;
pub mod matrix;
pub mod optional;
pub mod scalar_projection;
pub mod pilot;
pub mod rust_m2;
pub mod target_x86_64;

pub use error::ExecError;
pub use library::{
    all_packaged_exec_libraries, embedded_exec_manifest_sha256, find_exec_library,
    load_embedded_exec_manifest, stage_packaged_exec_library, verify_embedded_exec_manifest,
    ExecLibraryManifest, ExecLibraryManifestEntry, PackagedExecLibrary,
    EMBEDDED_EXEC_MANIFEST_JSON, PACKAGED_EXEC_LIBRARIES,
};
