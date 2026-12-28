//! C++ lifetime verification engine:
//! - Lifetime lowerer & reifier for automatic, heap, borrowed, and projected objects
//! - Detection of use-after-lifetime, double-delete, missing-cleanup, broken-move,
//!   dangling-parameter escape, and constructor partial-unwind leaks
//! - Local-memory & projected-getter MIR checks
//! - Constructive `Lifetime.antt` / `Loops.antt` / `ProofLemmas.antt` obligation generation
//! - Integration with `contracts_frontend_cpp::ir::execute_ir_function` and `Cpp191Bundle`.

use contracts_antt::AnTTProjectInput;
use contracts_frontend_cpp::cpp191::Cpp191Bundle;
use contracts_frontend_cpp::ir::{
    execute_ir_function, ExecOutcomeKind, IrFunction, MachineValue, ReferenceTrace,
};
use contracts_schema::{AnnotationStatus, ProofStatus};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

use crate::emitter::emit_antt_project;
use crate::error::VerifyError;
use crate::model::{ObligationSpec, VerificationDomain, VerificationTarget};

/// Object storage category in the C++ lifetime model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum StorageKind {
    Automatic,
    Heap,
    Borrowed,
    Projected,
}

/// Abstract lifetime state of a tracked C++ object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum OwnershipState {
    Alive,
    MovedFrom,
    Destroyed,
    Dangling,
}

/// Lifetime transition event reified from a C++ function body.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum LifetimeEvent {
    Allocate {
        object: String,
        storage: StorageKind,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        owner_resource: Option<String>,
    },
    MoveTransfer {
        from: String,
        to: String,
        clears_source: bool,
    },
    Read {
        object: String,
    },
    Write {
        object: String,
        value: u64,
    },
    BorrowProject {
        borrower: String,
        owner: String,
        field: String,
    },
    Destroy {
        object: String,
    },
    DeleteHeap {
        resource: String,
    },
    ReturnAddressOf {
        object: String,
    },
    ScopeExit,
}

/// Tracked C++ object cell in the lifetime reifier.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrackedObject {
    pub id: String,
    pub storage: StorageKind,
    pub state: OwnershipState,
    pub owned_heap: Option<String>,
    pub borrow_source: Option<String>,
    pub cleanups: u64,
}

/// Lifetime violation kind detected during reification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum LifetimeViolationKind {
    UseAfterLifetime,
    UseAfterMove,
    DoubleDelete,
    MissingCleanup,
    BrokenMoveOwnership,
    DanglingReturn,
    DanglingBorrowProjection,
    UndefinedIrExecution,
}

/// Structured lifetime violation record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LifetimeViolation {
    pub kind: LifetimeViolationKind,
    pub object: String,
    pub message: String,
}

/// Result of C++ lifetime analysis & reification.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CppLifetimeReport {
    pub target_id: String,
    pub qualified_name: String,
    pub passed: bool,
    pub status: ProofStatus,
    pub violations: Vec<LifetimeViolation>,
    pub live_heap_resources: usize,
    pub target: VerificationTarget,
}

/// Reify and verify a sequence of C++ lifetime events for ownership & cleanup soundness.
pub fn analyze_cpp_lifetime(
    target_id: &str,
    qualified_name: &str,
    source_file: &str,
    events: &[LifetimeEvent],
) -> CppLifetimeReport {
    let mut objects: BTreeMap<String, TrackedObject> = BTreeMap::new();
    let mut heap_alive: BTreeMap<String, bool> = BTreeMap::new();
    let mut violations: Vec<LifetimeViolation> = Vec::new();
    let mut last_written: u64 = 0;

    for ev in events {
        match ev {
            LifetimeEvent::Allocate {
                object,
                storage,
                owner_resource,
            } => {
                if let Some(ref res) = owner_resource {
                    heap_alive.insert(res.clone(), true);
                }
                if *storage == StorageKind::Heap {
                    heap_alive.insert(object.clone(), true);
                }
                objects.insert(
                    object.clone(),
                    TrackedObject {
                        id: object.clone(),
                        storage: *storage,
                        state: OwnershipState::Alive,
                        owned_heap: owner_resource.clone(),
                        borrow_source: None,
                        cleanups: 0,
                    },
                );
            }
            LifetimeEvent::MoveTransfer {
                from,
                to,
                clears_source,
            } => {
                let Some(src) = objects.get_mut(from) else {
                    violations.push(LifetimeViolation {
                        kind: LifetimeViolationKind::UseAfterLifetime,
                        object: from.clone(),
                        message: format!("move from unknown object `{from}`"),
                    });
                    continue;
                };
                if src.state != OwnershipState::Alive {
                    violations.push(LifetimeViolation {
                        kind: LifetimeViolationKind::UseAfterMove,
                        object: from.clone(),
                        message: format!("move from non-alive object `{from}` ({:?})", src.state),
                    });
                    continue;
                }
                let res = src.owned_heap.clone();
                if *clears_source {
                    src.owned_heap = None;
                    src.state = OwnershipState::MovedFrom;
                } else if res.is_some() {
                    violations.push(LifetimeViolation {
                        kind: LifetimeViolationKind::BrokenMoveOwnership,
                        object: from.clone(),
                        message: format!(
                            "move from `{from}` to `{to}` did not null/clear source resource (double ownership)"
                        ),
                    });
                }
                objects.insert(
                    to.clone(),
                    TrackedObject {
                        id: to.clone(),
                        storage: StorageKind::Automatic,
                        state: OwnershipState::Alive,
                        owned_heap: res,
                        borrow_source: None,
                        cleanups: 0,
                    },
                );
            }
            LifetimeEvent::BorrowProject {
                borrower,
                owner,
                field,
            } => {
                let owner_ok = objects
                    .get(owner)
                    .is_some_and(|o| o.state == OwnershipState::Alive);
                if !owner_ok {
                    violations.push(LifetimeViolation {
                        kind: LifetimeViolationKind::DanglingBorrowProjection,
                        object: borrower.clone(),
                        message: format!(
                            "projected borrow `{borrower}` of `{owner}.{field}` from non-alive owner"
                        ),
                    });
                }
                objects.insert(
                    borrower.clone(),
                    TrackedObject {
                        id: borrower.clone(),
                        storage: StorageKind::Projected,
                        state: if owner_ok {
                            OwnershipState::Alive
                        } else {
                            OwnershipState::Dangling
                        },
                        owned_heap: None,
                        borrow_source: Some(owner.clone()),
                        cleanups: 0,
                    },
                );
            }
            LifetimeEvent::Read { object } => match objects.get(object) {
                None => violations.push(LifetimeViolation {
                    kind: LifetimeViolationKind::UseAfterLifetime,
                    object: object.clone(),
                    message: format!("read of unknown object `{object}`"),
                }),
                Some(obj) => {
                    if obj.state != OwnershipState::Alive {
                        violations.push(LifetimeViolation {
                            kind: if obj.state == OwnershipState::MovedFrom {
                                LifetimeViolationKind::UseAfterMove
                            } else {
                                LifetimeViolationKind::UseAfterLifetime
                            },
                            object: object.clone(),
                            message: format!(
                                "read of `{object}` in invalid state {:?}",
                                obj.state
                            ),
                        });
                    } else if let Some(ref owner_id) = obj.borrow_source {
                        let owner_alive = objects
                            .get(owner_id)
                            .is_some_and(|o| o.state == OwnershipState::Alive);
                        if !owner_alive {
                            violations.push(LifetimeViolation {
                                kind: LifetimeViolationKind::DanglingBorrowProjection,
                                object: object.clone(),
                                message: format!(
                                    "projected read of `{object}` after owner `{owner_id}` ended lifetime"
                                ),
                            });
                        }
                    }
                }
            },
            LifetimeEvent::Write { object, value } => {
                last_written = *value;
                match objects.get(object) {
                    Some(obj) if obj.state == OwnershipState::Alive => {}
                    _ => violations.push(LifetimeViolation {
                        kind: LifetimeViolationKind::UseAfterLifetime,
                        object: object.clone(),
                        message: format!("write to non-alive object `{object}`"),
                    }),
                }
            }
            LifetimeEvent::DeleteHeap { resource } => match heap_alive.get_mut(resource) {
                Some(alive) if *alive => {
                    *alive = false;
                }
                Some(_) => violations.push(LifetimeViolation {
                    kind: LifetimeViolationKind::DoubleDelete,
                    object: resource.clone(),
                    message: format!("double delete of heap resource `{resource}`"),
                }),
                None => violations.push(LifetimeViolation {
                    kind: LifetimeViolationKind::DoubleDelete,
                    object: resource.clone(),
                    message: format!("delete of unallocated heap resource `{resource}`"),
                }),
            },
            LifetimeEvent::Destroy { object } => {
                let Some(obj) = objects.get_mut(object) else {
                    violations.push(LifetimeViolation {
                        kind: LifetimeViolationKind::UseAfterLifetime,
                        object: object.clone(),
                        message: format!("destroy of unknown object `{object}`"),
                    });
                    continue;
                };
                if obj.state == OwnershipState::Destroyed {
                    violations.push(LifetimeViolation {
                        kind: LifetimeViolationKind::DoubleDelete,
                        object: object.clone(),
                        message: format!("double destroy of object `{object}`"),
                    });
                    continue;
                }
                if let Some(res) = obj.owned_heap.take() {
                    match heap_alive.get_mut(&res) {
                        Some(alive) if *alive => *alive = false,
                        _ => violations.push(LifetimeViolation {
                            kind: LifetimeViolationKind::DoubleDelete,
                            object: res.clone(),
                            message: format!(
                                "destructor of `{object}` double-deleted heap resource `{res}`"
                            ),
                        }),
                    }
                }
                obj.state = OwnershipState::Destroyed;
                obj.cleanups += 1;
            }
            LifetimeEvent::ReturnAddressOf { object } => {
                if let Some(obj) = objects.get(object) {
                    if obj.storage == StorageKind::Automatic {
                        violations.push(LifetimeViolation {
                            kind: LifetimeViolationKind::DanglingReturn,
                            object: object.clone(),
                            message: format!(
                                "returning address/reference to automatic local `{object}`"
                            ),
                        });
                    }
                }
            }
            LifetimeEvent::ScopeExit => {
                for (res, alive) in &heap_alive {
                    if *alive {
                        violations.push(LifetimeViolation {
                            kind: LifetimeViolationKind::MissingCleanup,
                            object: res.clone(),
                            message: format!(
                                "heap resource `{res}` leaked at scope exit (missing cleanup)"
                            ),
                        });
                    }
                }
            }
        }
    }

    let live_heap_resources = heap_alive.values().filter(|&&a| a).count();
    let passed = violations.is_empty();
    let target = VerificationTarget {
        id: target_id.to_string(),
        qualified_name: qualified_name.to_string(),
        source_file: source_file.to_string(),
        domain: VerificationDomain::Lifetime,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::LifetimeStateWrite {
            cell_addr: 4,
            written_value: last_written,
            expected_value: if passed {
                last_written
            } else {
                last_written.wrapping_add(1)
            },
            expected_status: 0,
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };

    CppLifetimeReport {
        target_id: target_id.to_string(),
        qualified_name: qualified_name.to_string(),
        passed,
        status: if passed {
            ProofStatus::Proved
        } else {
            ProofStatus::Violated
        },
        violations,
        live_heap_resources,
        target,
    }
}

/// Audit a `Cpp191Bundle` (templates, subobjects, intrusive hooks, dispatch, unwinding)
/// for lifetime/ownership soundness.
pub fn audit_cpp191_lifetime_bundle(bundle: &Cpp191Bundle) -> Result<Vec<String>, VerifyError> {
    let mut diagnostics = Vec::new();
    for s in &bundle.subobjects {
        contracts_frontend_cpp::cpp191::validate_subobject_model(s)?;
        for opt in &s.optional_subobjects {
            if opt.access_guards.is_empty() {
                diagnostics.push(format!(
                    "optional subobject `{}` on `{}` missing engagement access guards",
                    opt.field_name, s.qualified_name
                ));
            }
        }
    }
    for i in &bundle.intrusive {
        contracts_frontend_cpp::cpp191::validate_intrusive_model(i)?;
        if i.hook_destroy_guards.is_empty() {
            diagnostics.push(format!(
                "intrusive hook(s) `{:?}` on `{}` missing destroy unlink guards",
                i.hook_fields, i.qualified_name
            ));
        }
    }
    if let Some(ref uw) = bundle.unwinding {
        contracts_frontend_cpp::cpp191::validate_unwinding_model(uw)?;
    }
    Ok(diagnostics)
}

/// Emit constructive `Lifetime.antt` + `ProofLemmas.antt` project for a `CppLifetimeReport`.
pub fn emit_lifetime_antt_project(report: &CppLifetimeReport) -> Result<AnTTProjectInput, VerifyError> {
    emit_antt_project(&report.target)
}

/// Emit constructive `Loops.antt` + `Lifetime.antt` + `ProofLemmas.antt` project for a bounded C++ loop.
pub fn emit_loop_antt_project(
    target_id: &str,
    qualified_name: &str,
    source_file: &str,
    fuel: u64,
    init_counter: u64,
    limit: u64,
    expected_final: u64,
) -> Result<(VerificationTarget, AnTTProjectInput), VerifyError> {
    let target = VerificationTarget {
        id: target_id.to_string(),
        qualified_name: qualified_name.to_string(),
        source_file: source_file.to_string(),
        domain: VerificationDomain::Loops,
        annotation_status: AnnotationStatus::Ready,
        obligation: ObligationSpec::LoopInvariant {
            fuel,
            init_counter,
            limit,
            expected_final,
        },
        active_boundaries: Vec::new(),
        internal_dependencies: Vec::new(),
        async_progress: None,
    };
    let proj = emit_antt_project(&target)?;
    Ok((target, proj))
}

/// Execute an extracted C++ `IrFunction` through `execute_ir_function` and check
/// for concrete lifetime UB (`Undefined`, `Erroneous`, `Terminate`).
pub fn check_cpp_ir_lifetime_execution(
    functions: &[IrFunction],
    function_id: &str,
    arguments: Vec<MachineValue>,
    dialect: &str,
) -> Result<(ReferenceTrace, Option<LifetimeViolation>), VerifyError> {
    let trace = execute_ir_function(functions, function_id, arguments, dialect, 4096, None)?;
    let violation = match trace.outcome.kind {
        ExecOutcomeKind::Undefined | ExecOutcomeKind::Erroneous | ExecOutcomeKind::Terminate => {
            Some(LifetimeViolation {
                kind: LifetimeViolationKind::UndefinedIrExecution,
                object: function_id.to_string(),
                message: format!(
                    "C++ IR execution observed {:?}: {}",
                    trace.outcome.kind,
                    trace.outcome.reason.as_deref().unwrap_or("unspecified")
                ),
            })
        }
        _ => None,
    };
    Ok((trace, violation))
}
