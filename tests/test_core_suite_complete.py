"""Comprehensive end-to-end tests for GitHub Issue #12:
Deliver core Seastar proof suite.

Exercises all acceptance criteria with zero unittest.skip* decorators:
1. Canonical C++ identity (clang:<64-hex>), clean Git source_revision/source_dirty,
   and exact source_location (file, line, column) + source-located obligations.
2. Checked source-linked proofs & C++23 compiled differential traces (with ASan/UBSan)
   covering all 7 core Seastar semantic areas:
   - gate-closure-accounting (gate)
   - semaphore-accounting (semaphore)
   - cancellation
   - future-completion
   - cleanup
   - coroutine-lifetimes
   - shard-ownership
3. Negative counterevidence regression per semantic area (rejecting incorrect
   fixtures, verifying designated obligation failure, refusing proved).
4. Transitive incomplete/unsupported dependency propagation & zero-axiom audit,
   keeping unrelated library backlog and incomplete dependencies visible.
5. 6-axis cache/evidence invalidation (source, contract, dependencies, models,
   profile, toolchain) returning exact invalidated_axes and refusing stale reuse.
6. Strict separation between library annotation backlog (pending/ready), safety
   proof outcomes (proved/conditional/violated/unproved/unsupported/tool-error),
   and progress obligations (discharged_by_safety=False, explicit premises).
7. Strict build-directory-only artifact placement (no tracked source pollution).
"""

import copy
from dataclasses import replace
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.asynchronous.progress import PREMISE_CATEGORIES, ProgressSpecification
from cpp_contracts.asynchronous.shards import ShardAccessViolation, ShardModel
from cpp_contracts.asynchronous.traces import (
    CompiledTraceObservation,
    parse_structured_trace_output,
    supplemental_trace_evidence,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.suites import (
    CORE_ASYNC_AREAS,
    CORE_SEASTAR_AREAS,
    CORE_SEASTAR_AREA_ALIASES,
    DEFAULT_CORE_SCHEDULING_PREMISES,
    INVALIDATION_AXES,
    PROGRESS_OBLIGATIONS,
    SAFETY_OUTCOMES,
    Case,
    Suite,
    SuiteError,
    assess_core_seastar_async_areas,
    assert_build_directory_path,
    assert_no_stale_reuse,
    build_core_seastar_suite,
    check_evidence_reusability,
    collect_git_provenance,
    compile_core_suite_driver,
    inspect_core_suite_sidecars,
    invalidated_cases,
    resolve_core_area,
    run_core_suite_differential_traces,
    run_suite,
    validate_core_seastar_suite,
    validate_suite_provenance,
)
from cpp_contracts.suites.runner import _select


FIXTURES_DIR = Path(__file__).parent / "fixtures" / "core_suite"
PROFILE_ID = "c++23-seastar-core"


def _cid(name):
    return "clang:" + digest({"core_suite_canonical_target": name})


def _hex(seed):
    return digest({"core_suite_hex": seed})


def _find_function_location(source_file, symbol_name):
    """Locate the exact 1-based line and column of a C++23 fixture definition."""
    path = FIXTURES_DIR / source_file
    for lineno, line in enumerate(path.read_text().splitlines(), start=1):
        marker = f"ScenarioResult {symbol_name}("
        col = line.find(marker)
        if col != -1:
            return {
                "file": f"tests/fixtures/core_suite/{source_file}",
                "line": lineno,
                "column": col + 1,
            }
        int_marker = f"int {symbol_name}("
        col = line.find(int_marker)
        if col != -1:
            return {
                "file": f"tests/fixtures/core_suite/{source_file}",
                "line": lineno,
                "column": col + 1,
            }
    raise AssertionError(f"could not locate {symbol_name} in {source_file}")


# Complete catalog of all 35 C++23 scenarios across all 7 core Seastar semantic areas.
CORE_SCENARIO_SPECS = (
    # 1. Gate closure & open-entry capacity accounting
    {
        "scenario": "gate_enter_leave_close_balanced",
        "area": "gate-closure-accounting",
        "source_file": "gate.cc",
        "expected_outcome": "proved",
        "arguments": (3,),
        "trace_outcome": {"kind": "normal", "value": 3},
        "required_events": {"gate_entered", "gate_close_requested", "gate_left", "gate_close_completed"},
        "obligation_id": "gate-balanced-open-count-close",
    },
    {
        "scenario": "gate_try_enter_after_close_rejected",
        "area": "gate-closure-accounting",
        "source_file": "gate.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 0},
        "required_events": {"gate_close_requested", "gate_enter_rejected_closed"},
        "obligation_id": "gate-closed-rejects-entry",
    },
    {
        "scenario": "gate_capacity_boundary_checked",
        "area": "gate-closure-accounting",
        "source_file": "gate.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 1},
        "required_events": {"gate_enter_rejected_capacity", "gate_left"},
        "obligation_id": "gate-size-max-capacity-guard",
    },
    {
        "scenario": "gate_negative_leave_underflow",
        "area": "gate-closure-accounting",
        "source_file": "gate.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 101},
        "required_events": {"gate_underflow_violation"},
        "obligation_id": "gate-open-count-nonnegative",
    },
    {
        "scenario": "gate_negative_enter_after_close_unchecked",
        "area": "gate-closure-accounting",
        "source_file": "gate.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 102},
        "required_events": {"gate_closed_entry_violation"},
        "obligation_id": "gate-closed-no-entry",
    },
    {
        "scenario": "gate_negative_capacity_overflow",
        "area": "gate-closure-accounting",
        "source_file": "gate.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 103},
        "required_events": {"gate_capacity_overflow_violation"},
        "obligation_id": "gate-capacity-no-overflow",
    },
    # 2. Semaphore accounting
    {
        "scenario": "semaphore_signal_consume_fifo_balanced",
        "area": "semaphore-accounting",
        "source_file": "semaphore.cc",
        "expected_outcome": "proved",
        "arguments": (2,),
        "trace_outcome": {"kind": "normal", "value": 12},
        "required_events": {"semaphore_try_wait_acquired", "semaphore_waiter_queued", "semaphore_waiter_woken_fifo"},
        "obligation_id": "semaphore-fifo-unit-conservation",
    },
    {
        "scenario": "semaphore_broken_rejects_waiters",
        "area": "semaphore-accounting",
        "source_file": "semaphore.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 2},
        "required_events": {"semaphore_waiter_failed_broken", "semaphore_marked_broken", "semaphore_try_wait_rejected"},
        "obligation_id": "semaphore-broken-fails-waiters",
    },
    {
        "scenario": "semaphore_consume_negative_counter_tracked",
        "area": "semaphore-accounting",
        "source_file": "semaphore.cc",
        "expected_outcome": "proved",
        "arguments": (4,),
        "trace_outcome": {"kind": "normal", "value": 1},
        "required_events": {"semaphore_consumed", "semaphore_signaled", "semaphore_try_wait_acquired"},
        "obligation_id": "semaphore-signed-counter-accounting",
    },
    {
        "scenario": "semaphore_negative_over_release_corrupts_fifo",
        "area": "semaphore-accounting",
        "source_file": "semaphore.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 201},
        "required_events": {"semaphore_fifo_violation"},
        "obligation_id": "semaphore-fifo-and-unit-conservation",
    },
    {
        "scenario": "semaphore_negative_wait_on_broken_succeeds",
        "area": "semaphore-accounting",
        "source_file": "semaphore.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 202},
        "required_events": {"semaphore_broken_monotonicity_violation"},
        "obligation_id": "semaphore-broken-monotone",
    },
    # 3. Cancellation
    {
        "scenario": "cancellation_subscribe_and_idempotent_abort",
        "area": "cancellation",
        "source_file": "cancellation.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 1},
        "required_events": {"abort_subscribed", "abort_triggered", "abort_callback_invoked", "abort_repeated_noop"},
        "obligation_id": "cancellation-idempotent-abort",
    },
    {
        "scenario": "cancellation_move_and_unlink_safe",
        "area": "cancellation",
        "source_file": "cancellation.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 0},
        "required_events": {"abort_subscription_moved", "abort_subscription_unlinked", "abort_triggered"},
        "obligation_id": "cancellation-move-unlink-safety",
    },
    {
        "scenario": "cancellation_reentrant_callback_safe",
        "area": "cancellation",
        "source_file": "cancellation.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 1},
        "required_events": {"abort_reentrant_sibling_unlinked", "abort_repeated_noop", "abort_callback_invoked"},
        "obligation_id": "cancellation-reentrant-callback-safety",
    },
    {
        "scenario": "cancellation_negative_double_fire_on_repeated_abort",
        "area": "cancellation",
        "source_file": "cancellation.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 301},
        "required_events": {"cancellation_double_fire_violation"},
        "obligation_id": "cancellation-at-most-once",
    },
    {
        "scenario": "cancellation_negative_dangling_subscription_not_unlinked",
        "area": "cancellation",
        "source_file": "cancellation.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 302},
        "required_events": {"cancellation_dangling_subscription_violation"},
        "obligation_id": "cancellation-subscription-unlink",
    },
    # 4. Future completion
    {
        "scenario": "future_promise_value_and_move",
        "area": "future-completion",
        "source_file": "future_completion.cc",
        "expected_outcome": "proved",
        "arguments": (15,),
        "trace_outcome": {"kind": "normal", "value": 25},
        "required_events": {"promise_moved", "future_moved", "promise_value_set", "future_value_consumed"},
        "obligation_id": "future-value-transfer-once",
    },
    {
        "scenario": "future_promise_exception_propagation",
        "area": "future-completion",
        "source_file": "future_completion.cc",
        "expected_outcome": "proved",
        "arguments": (77,),
        "trace_outcome": {"kind": "exception", "value": 77},
        "required_events": {"promise_moved", "promise_exception_set", "future_exception_observed"},
        "obligation_id": "future-exception-propagation",
    },
    {
        "scenario": "future_broken_promise_on_detach",
        "area": "future-completion",
        "source_file": "future_completion.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 400},
        "required_events": {"promise_broken_on_detach", "future_observed_broken_promise"},
        "obligation_id": "future-broken-promise-detach",
    },
    {
        "scenario": "future_negative_double_set_value",
        "area": "future-completion",
        "source_file": "future_completion.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 401},
        "required_events": {"future_single_completion_violation"},
        "obligation_id": "future-single-completion",
    },
    {
        "scenario": "future_negative_detached_promise_leaks_state",
        "area": "future-completion",
        "source_file": "future_completion.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 402},
        "required_events": {"future_broken_promise_omitted_violation"},
        "obligation_id": "future-broken-promise-completion",
    },
    # 5. Normal & exceptional cleanup
    {
        "scenario": "cleanup_defer_normal_and_lifo",
        "area": "cleanup",
        "source_file": "cleanup.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 21},
        "required_events": {"deferred_action_ran"},
        "obligation_id": "cleanup-lifo-normal-exit",
    },
    {
        "scenario": "cleanup_defer_cancel_and_move",
        "area": "cleanup",
        "source_file": "cleanup.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 1},
        "required_events": {"deferred_action_moved", "deferred_action_cancelled", "deferred_action_moved_ran"},
        "obligation_id": "cleanup-move-cancel-discipline",
    },
    {
        "scenario": "cleanup_defer_exception_unwind",
        "area": "cleanup",
        "source_file": "cleanup.cc",
        "expected_outcome": "proved",
        "arguments": (55,),
        "trace_outcome": {"kind": "exception", "value": 55},
        "required_events": {"deferred_action_unwind"},
        "obligation_id": "cleanup-exceptional-unwind",
    },
    {
        "scenario": "cleanup_negative_double_run_after_move",
        "area": "cleanup",
        "source_file": "cleanup.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 501},
        "required_events": {"cleanup_double_release_violation"},
        "obligation_id": "cleanup-at-most-once-on-move",
    },
    {
        "scenario": "cleanup_negative_unwind_resource_leak",
        "area": "cleanup",
        "source_file": "cleanup.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 502},
        "required_events": {"cleanup_unwind_leak_violation"},
        "obligation_id": "cleanup-exceptional-release",
    },
    # 6. Coroutine lifetimes
    {
        "scenario": "coro_ready_await_no_suspend",
        "area": "coroutine-lifetimes",
        "source_file": "coroutine_lifetimes.cc",
        "expected_outcome": "proved",
        "arguments": (10,),
        "trace_outcome": {"kind": "normal", "value": 17},
        "required_events": {"coro_frame_local_constructed", "coro_ready_await_no_suspend", "coro_frame_destroyed"},
        "obligation_id": "coro-ready-await-cleanup",
    },
    {
        "scenario": "coro_suspending_await_and_resume",
        "area": "coroutine-lifetimes",
        "source_file": "coroutine_lifetimes.cc",
        "expected_outcome": "proved",
        "arguments": (6,),
        "trace_outcome": {"kind": "normal", "value": 19},
        "required_events": {"coro_suspended", "coro_resumed", "coro_awaiter_destroyed", "coro_frame_destroyed"},
        "obligation_id": "coro-suspending-resume-cleanup",
    },
    {
        "scenario": "coro_suspended_frame_destruction_cleanup",
        "area": "coroutine-lifetimes",
        "source_file": "coroutine_lifetimes.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 1},
        "required_events": {"coro_suspended", "coro_awaiter_destroyed", "coro_frame_local_destroyed", "coro_frame_destroyed"},
        "obligation_id": "coro-suspended-destroy-unwind",
    },
    {
        "scenario": "coro_negative_resume_after_destroy",
        "area": "coroutine-lifetimes",
        "source_file": "coroutine_lifetimes.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 601},
        "required_events": {"coro_resume_after_destroy_violation"},
        "obligation_id": "coro-no-use-after-destroy",
    },
    {
        "scenario": "coro_negative_leaked_suspended_frame",
        "area": "coroutine-lifetimes",
        "source_file": "coroutine_lifetimes.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 602},
        "required_events": {"coro_suspended_frame_leak_violation"},
        "obligation_id": "coro-suspended-frame-cleanup",
    },
    # 7. Shard ownership
    {
        "scenario": "shard_foreign_ptr_transfer_and_destroy_on",
        "area": "shard-ownership",
        "source_file": "shard_ownership.cc",
        "expected_outcome": "proved",
        "arguments": (1,),
        "trace_outcome": {"kind": "normal", "value": 42},
        "required_events": {
            "shard_payload_allocated",
            "foreign_ptr_transferred",
            "foreign_ptr_destroy_on_dispatched",
            "shard_payload_destroyed",
        },
        "obligation_id": "shard-foreign-ptr-destroy-on-owner",
    },
    {
        "scenario": "shard_owner_access_valid",
        "area": "shard-ownership",
        "source_file": "shard_ownership.cc",
        "expected_outcome": "proved",
        "arguments": (),
        "trace_outcome": {"kind": "normal", "value": 77},
        "required_events": {"shard_payload_allocated", "shard_owner_deref_ok", "shard_payload_destroyed"},
        "obligation_id": "shard-owner-affinity-checked",
    },
    {
        "scenario": "shard_negative_cross_shard_destroy_misuse",
        "area": "shard-ownership",
        "source_file": "shard_ownership.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 701},
        "required_events": {"foreign_ptr_direct_cross_shard_destroy_violation"},
        "obligation_id": "shard-destroy-on-owner",
        "shard_error_kind": "wrong-resource-shard",
    },
    {
        "scenario": "shard_negative_cross_shard_deref_misuse",
        "area": "shard-ownership",
        "source_file": "shard_ownership.cc",
        "expected_outcome": "violated",
        "arguments": (),
        "trace_outcome": {"kind": "exception", "value": 702},
        "required_events": {"shard_cross_deref_violation"},
        "obligation_id": "shard-owner-affinity",
        "shard_error_kind": "wrong-shard-access",
    },
)


def _init_clean_git_fixture_repo(directory):
    """Copy tests/fixtures/core_suite into a clean Git repo so provenance uses real git HEAD."""
    repo = Path(directory)
    fixtures_dst = repo / "tests/fixtures/core_suite"
    shutil.copytree(FIXTURES_DIR, fixtures_dst)
    (repo / ".gitignore").write_text("build/\n")
    for cmd in (
        ["git", "-C", str(repo), "init", "-q"],
        ["git", "-C", str(repo), "config", "user.email", "suite-test@example.invalid"],
        ["git", "-C", str(repo), "config", "user.name", "Core Suite Test"],
        ["git", "-C", str(repo), "add", "."],
        ["git", "-C", str(repo), "commit", "-q", "-m", "Initial core Seastar fixtures"],
    ):
        proc = subprocess.run(cmd, text=True, capture_output=True)
        if proc.returncode != 0:
            raise RuntimeError(f"git command failed {cmd}: {proc.stderr}")
    return repo


def _make_verified_record(
    spec,
    *,
    profile_id=PROFILE_ID,
    revision,
    dirty=False,
    annotation="ready",
    outcome=None,
    dependencies=(),
    closure_status="extracted",
    extraction_status="extracted",
    models=None,
    toolchain=None,
    assumptions=(),
    violated_obligation=None,
):
    target_id = _cid(spec["scenario"])
    loc = _find_function_location(spec["source_file"], spec["scenario"])
    effective_outcome = spec["expected_outcome"] if outcome is None else outcome
    src_fp = _hex((target_id, "source"))
    dep_fp = _hex((target_id, "dependencies"))
    ir_fp = _hex((target_id, "ir"))
    contract_fp = _hex((target_id, "contract"))
    prof_fp = _hex((profile_id, "profile"))
    models_payload = (
        {"seastar_core_model": "v1", "area": spec["area"]}
        if models is None
        else models
    )
    toolchain_payload = (
        {"clang_version": "21.1.8", "std": "c++23"}
        if toolchain is None
        else toolchain
    )
    binding_data = {
        "source_revision": revision,
        "source_dirty": dirty,
        "target_id": target_id,
        "profile_id": profile_id,
        "source_fingerprint": src_fp,
        "dependency_fingerprint": dep_fp,
        "ir_fingerprint": ir_fp,
        "models": models_payload,
        "contract_fingerprint": contract_fp,
        "profile_input_fingerprint": prof_fp,
        "toolchain": toolchain_payload,
        "tools": {"repository_revision": revision},
        "extractor": {"component": "cpp_contracts.ir", "fingerprint": _hex("extractor-v1")},
        "backend": {"component": "cpp_contracts.verification", "fingerprint": _hex("backend-v1")},
        "strategy": {"name": "seastar-core", "fingerprint": _hex("strategy-v1")},
        "type_contracts": [{"name": spec["area"], "version": 1}],
        "external_assumptions": list(assumptions),
    }
    binding = {**binding_data, "fingerprint": digest(binding_data)}

    obligation_id = spec["obligation_id"]
    obligations = [
        {
            "id": obligation_id,
            "kind": "source-correspondence",
            "status": "unproved",
            "source": dict(loc),
        }
    ]
    if annotation != "ready" or effective_outcome in {"unsupported", "tool-error"}:
        checks = {}
        counterevidence = None
    elif effective_outcome == "violated":
        reported_ob = obligation_id if violated_obligation is None else violated_obligation
        checks = {
            "source_contract": {"status": "unproved"},
            f"kernel:{reported_ob}": {"status": "unproved"},
            "ir_to_rattle_mir": {"status": "checked"},
            "backend_action_graph": {"status": "checked"},
        }
        counterevidence = {
            "status": "checked",
            "arguments": list(spec.get("arguments", (0,))) or [0],
            "violated_obligation": reported_ob,
            "checks": {
                "elaboration": {"status": "checked"},
                "kernels": {"status": "checked"},
            },
        }
    else:
        checks = {
            "source_contract": {"status": "checked"},
            "source_contract_kernel": {"status": "checked"},
            f"kernel:{obligation_id}": {"status": "checked"},
            "ir_to_rattle_mir": {"status": "checked"},
            "backend_action_graph": {"status": "checked"},
        }
        counterevidence = None

    fn = {
        "target_id": target_id,
        "qualified_name": f"core_suite::{spec['scenario']}",
        "checks": checks,
        "binding": binding,
        "annotation_status": annotation,
        "outcome": effective_outcome,
        "source": dict(loc),
    }
    if counterevidence is not None:
        fn["counterevidence"] = counterevidence

    defn = {
        "id": target_id,
        "qualified_name": f"core_suite::{spec['scenario']}",
        "source_fingerprint": src_fp,
        "dependency_fingerprint": dep_fp,
        "ir_fingerprint": ir_fp,
        "dependencies": list(dependencies),
        "closure_status": closure_status,
        "extraction_status": extraction_status,
        "obligations": obligations,
        "assumptions": list(assumptions),
    }
    contract = {
        "profile_id": profile_id,
        "target_id": target_id,
        "status": annotation,
        "contract_fingerprint": contract_fp,
        "source_fingerprint": src_fp,
        "dependency_fingerprint": dep_fp,
    }
    return fn, defn, contract


def _build_full_bundle(
    revision,
    *,
    dirty=False,
    include_backlog_and_unsupported=True,
    supporting=None,
    override_fn=None,
):
    items = []
    cases = []
    for spec in CORE_SCENARIO_SPECS:
        kwargs = dict(revision=revision, dirty=dirty)
        if override_fn is not None:
            override_fn(spec, kwargs)
        items.append(_make_verified_record(spec, **kwargs))
        cases.append(
            Case(
                name=spec["scenario"],
                target_id=_cid(spec["scenario"]),
                profile_id=PROFILE_ID,
                areas=(spec["area"],),
                expected_outcome=spec["expected_outcome"],
                expected_failed_obligation=(
                    spec["obligation_id"] if spec["expected_outcome"] == "violated" else None
                ),
            )
        )

    extra_supporting = list(supporting or [])
    if include_backlog_and_unsupported:
        # Pending library backlog function (not ready for verification yet)
        pending_spec = {
            "scenario": "pending_library_backlog_helper",
            "area": "cleanup",
            "source_file": "incomplete_dependency.cc",
            "expected_outcome": "unproved",
            "obligation_id": "backlog-pending-obligation",
        }
        items.append(
            _make_verified_record(
                pending_spec,
                revision=revision,
                dirty=dirty,
                annotation="pending",
                outcome="unproved",
            )
        )
        # Unsupported external runtime hook & caller propagating unsupported dependency
        unsupported_hook_id = _cid("unsupported_reactor_epoll_wait")
        unsupported_hook_spec = {
            "scenario": "unsupported_reactor_epoll_wait",
            "area": "cancellation",
            "source_file": "incomplete_dependency.cc",
            "expected_outcome": "unsupported",
            "obligation_id": "unsupported-epoll-hook",
        }
        items.append(
            _make_verified_record(
                unsupported_hook_spec,
                revision=revision,
                dirty=dirty,
                annotation="ready",
                outcome="unsupported",
                closure_status="unsupported",
                extraction_status="unsupported",
            )
        )
        caller_spec = {
            "scenario": "caller_of_unsupported_runtime",
            "area": "cancellation",
            "source_file": "incomplete_dependency.cc",
            "expected_outcome": "unsupported",
            "obligation_id": "caller-unsupported-propagation",
        }
        items.append(
            _make_verified_record(
                caller_spec,
                revision=revision,
                dirty=dirty,
                annotation="ready",
                outcome="unsupported",
                closure_status="unsupported",
                extraction_status="extracted",
                dependencies=[
                    {
                        "target": unsupported_hook_id,
                        "kind": "internal",
                        "status": "unsupported",
                        "used_as_axiom": False,
                    }
                ],
            )
        )

    functions = [fn for fn, _, _ in items]
    definitions = [defn for _, defn, _ in items]
    contract_rows = [contract for _, _, contract in items]

    ir_profile = {
        "id": PROFILE_ID,
        "status": "extracted",
        "functions": definitions,
        "supporting_definitions": extra_supporting,
    }
    ir = {
        "kind": "verification-ir",
        "schema_version": 1,
        "source_revision": revision,
        "toolchain": {"clang_version": "21.1.8", "std": "c++23"},
        "implementation": {"component": "cpp_contracts.ir", "fingerprint": _hex("extractor-v1")},
        "profiles": [
            ir_profile,
            {"id": "c++26-seastar-backlog", "status": "unexamined", "reason": "backlog profile", "functions": []},
        ],
    }
    contracts = {
        "kind": "contract-lint",
        "schema_version": 1,
        "status": "passed",
        "profiles": [
            {"id": PROFILE_ID, "status": "inventoried"},
            {"id": "c++26-seastar-backlog", "status": "unexamined"},
        ],
        "contracts": contract_rows,
        "types": [],
    }
    verification = {
        "schema_version": 1,
        "kind": "checked-verification",
        "proof_scope": "full",
        "inputs_fingerprint": digest({"ir": ir, "contracts": contracts}),
        "profiles": [
            {"id": PROFILE_ID, "status": "checked", "reason": None, "functions": functions},
            {"id": "c++26-seastar-backlog", "status": "unexamined", "reason": "backlog profile", "functions": []},
        ],
        "trusted_components": ["core-seastar-suite-verifier"],
        "external_assumptions": sorted(
            {a for fn in functions for a in fn["binding"]["external_assumptions"]}
        ),
    }
    suite = build_core_seastar_suite(cases)
    return suite, verification, ir, contracts


class CoreSeastarProofSuiteCompleteTests(unittest.TestCase):
    """Full end-to-end verification of GitHub Issue #12 acceptance criteria."""

    @classmethod
    def setUpClass(cls):
        cls.clangxx = shutil.which("clang++")
        if not cls.clangxx:
            raise RuntimeError("clang++ is required to run CoreSeastarProofSuiteCompleteTests")
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmpdir.cleanup)
        cls.repo_root = _init_clean_git_fixture_repo(Path(cls.tmpdir.name) / "repo")
        cls.git_prov = collect_git_provenance(cls.repo_root)
        cls.revision = cls.git_prov["source_revision"]
        assert cls.git_prov["source_dirty"] is False

        cls.build_dir = cls.repo_root / "build/trace-driver"
        cls.driver_bin = compile_core_suite_driver(
            cls.repo_root / "tests/fixtures/core_suite",
            cls.build_dir / "core_suite_driver",
            source_root=cls.repo_root,
            compiler=cls.clangxx,
            std="c++23",
            sanitize=False,
        )
        cls.sanitized_bin = compile_core_suite_driver(
            cls.repo_root / "tests/fixtures/core_suite",
            cls.build_dir / "core_suite_driver_asan_ubsan",
            source_root=cls.repo_root,
            compiler=cls.clangxx,
            std="c++23",
            sanitize=True,
        )

    def _run_all_traces(self, *, executable=None, sanitizer_clean=True):
        scenarios = {
            spec["scenario"]: {
                "function_id": _cid(spec["scenario"]),
                "expected_outcome": spec["trace_outcome"],
                "arguments": spec.get("arguments", ()),
            }
            for spec in CORE_SCENARIO_SPECS
        }
        return run_core_suite_differential_traces(
            executable or self.sanitized_bin,
            scenarios,
            profile_id=PROFILE_ID,
            source_artifact=_hex("core-suite-source-artifact"),
            source_revision=self.revision,
            sanitizer_clean=sanitizer_clean,
        )

    def test_01_sidecar_catalog_and_area_aliases_cover_all_seven_core_areas(self):
        catalog = inspect_core_suite_sidecars(self.repo_root / "tests/fixtures/core_suite")
        self.assertEqual(catalog["kind"], "core-suite-sidecar-catalog")
        self.assertEqual(catalog["proof_status"], "unproved")
        self.assertEqual(catalog["sidecar_count"], 8)
        self.assertEqual(catalog["target_count"], len(CORE_SCENARIO_SPECS) + 3)

        # Verify short & snake-case aliases resolve to all 7 canonical areas.
        alias_inputs = (
            "gate",
            "semaphore",
            "cancellation",
            "future_completion",
            "cleanup",
            "coroutine_lifetimes",
            "shard_ownership",
        )
        resolved = tuple(resolve_core_area(alias) for alias in alias_inputs)
        self.assertEqual(resolved, CORE_SEASTAR_AREAS)
        for alias in CORE_SEASTAR_AREA_ALIASES:
            self.assertIn(resolve_core_area(alias), CORE_SEASTAR_AREAS)
        with self.assertRaises(SuiteError):
            resolve_core_area("nonexistent-area")

    def test_02_compiled_cpp23_and_asan_ubsan_differential_traces_all_seven_areas(self):
        # Run --all on both plain and ASan+UBSan binaries and inspect every record.
        for label, binary in (("plain", self.driver_bin), ("asan+ubsan", self.sanitized_bin)):
            with self.subTest(binary=label):
                proc = subprocess.run([str(binary), "--all"], text=True, capture_output=True, timeout=30)
                self.assertEqual(proc.returncode, 0, msg=proc.stderr)
                records = parse_structured_trace_output(proc.stdout)
                self.assertEqual(len(records), len(CORE_SCENARIO_SPECS))
                by_name = {rec["scenario"]: rec for rec in records}
                for spec in CORE_SCENARIO_SPECS:
                    rec = by_name[spec["scenario"]]
                    self.assertEqual(rec["outcome"], spec["trace_outcome"], msg=spec["scenario"])
                    self.assertEqual(rec["live_resources"], 0, msg=spec["scenario"])
                    event_kinds = {ev["kind"] for ev in rec["events"]}
                    self.assertTrue(
                        spec["required_events"] <= event_kinds,
                        msg=f"{spec['scenario']} missing events {spec['required_events'] - event_kinds}",
                    )

        # Build formal supplemental trace artifact from ASan+UBSan run.
        trace = self._run_all_traces(executable=self.sanitized_bin, sanitizer_clean=True)
        self.assertEqual(trace["observation_count"], len(CORE_SCENARIO_SPECS))
        self.assertEqual(trace["mismatch_count"], 0)
        self.assertTrue(trace["all_matched"])
        self.assertIs(trace["certifies_correspondence"], False)
        self.assertEqual(trace["proof_status"], "unproved")

    def test_03_end_to_end_core_seastar_suite_run_with_async_assessment_and_traces(self):
        suite, verification, ir, contracts = _build_full_bundle(self.revision)
        self.assertTrue(validate_core_seastar_suite(suite))
        trace = self._run_all_traces(executable=self.sanitized_bin, sanitizer_clean=True)
        sidecar_catalog = inspect_core_suite_sidecars(self.repo_root / "tests/fixtures/core_suite")

        # Build real ShardModel violations for the two negative shard-ownership scenarios.
        destroy_model = ShardModel()
        destroy_model.allocate_resource("payload_destroy", owner_shard=0)
        with self.assertRaises(ShardAccessViolation):
            destroy_model.release_resource(active_shard=1, resource_id="payload_destroy")

        deref_model = ShardModel()
        deref_model.allocate_resource("payload_deref", owner_shard=0)
        with self.assertRaises(ShardAccessViolation):
            deref_model.access_resource(active_shard=1, resource_id="payload_deref")

        # Assess all async/coroutine/shard entries via cpp_contracts.asynchronous.assessment.
        progress_spec = ProgressSpecification(
            obligation="eventual-completion",
            premises=DEFAULT_CORE_SCHEDULING_PREMISES,
        )
        async_specs = []
        for spec in CORE_SCENARIO_SPECS:
            if spec["area"] not in CORE_ASYNC_AREAS:
                continue
            entry = {
                "function_id": _cid(spec["scenario"]),
                "progress_spec": progress_spec,
                "candidate_safety_status": spec["expected_outcome"],
                "mir_correspondence_status": "checked",
            }
            if spec["expected_outcome"] == "violated":
                entry["counterevidence"] = {
                    "status": "checked",
                    "arguments": [0],
                    "violated_obligation": spec["obligation_id"],
                }
            if spec["scenario"] == "shard_negative_cross_shard_destroy_misuse":
                entry["shard_model"] = destroy_model
                entry["shard_error_kind"] = "wrong-resource-shard"
            elif spec["scenario"] == "shard_negative_cross_shard_deref_misuse":
                entry["shard_model"] = deref_model
                entry["shard_error_kind"] = "wrong-shard-access"
            async_specs.append(entry)

        async_assessment = assess_core_seastar_async_areas(
            ir["profiles"][0],
            async_specs,
            source_revision=self.revision,
            source_artifact=_hex("core-suite-source-artifact"),
            trace_supplement=trace,
            sidecars=sidecar_catalog["sidecars"],
        )
        self.assertEqual(async_assessment["summary"]["shard_violation_entries"], 2)
        self.assertIs(async_assessment["summary"]["any_progress_inferred_from_safety"], False)

        output_dir = self.repo_root / "build/core-suite-e2e-run"

        def mock_verify(*args, **kwargs):
            verif_dir = Path(args[4])
            verif_dir.mkdir(parents=True, exist_ok=True)
            (verif_dir / "input-ir.json").write_text(json.dumps(ir))
            (verif_dir / "input-contracts.json").write_text(json.dumps(contracts))
            (verif_dir / "report.json").write_text(json.dumps(verification))
            return verification

        with patch("cpp_contracts.suites.runner.verify", side_effect=mock_verify) as mock_driver:
            report = run_suite(
                suite,
                self.repo_root,
                self.repo_root / "compile_commands.json",
                self.repo_root / "profiles.json",
                self.repo_root / "toolchain.lock",
                output_dir,
                tools=None,
                differential_traces=[trace],
                async_assessment=async_assessment,
            )
            mock_driver.assert_called_once()

        self.assertEqual(report["status"], "passed")
        self.assertTrue(validate_suite_provenance(report))
        self.assertTrue(report["core_seastar_coverage"]["complete"])
        self.assertEqual(report["core_seastar_coverage"]["covered_areas"], list(CORE_SEASTAR_AREAS))
        self.assertEqual(report["core_seastar_coverage"]["missing_positive_areas"], [])
        self.assertEqual(report["core_seastar_coverage"]["missing_negative_areas"], [])

        # Every case binds canonical ID, clean Git revision, exact file/line/column, and obligations.
        for entry in report["cases"]:
            self.assertEqual(entry["status"], "passed", msg=entry.get("reason"))
            self.assertRegex(entry["case"]["target_id"], r"^clang:[0-9a-f]{64}$")
            self.assertEqual(entry["provenance"]["source_revision"], self.revision)
            self.assertIs(entry["provenance"]["source_dirty"], False)
            loc = entry["source_location"]
            self.assertIn("file", loc)
            self.assertGreaterEqual(loc["line"], 1)
            self.assertGreaterEqual(loc["column"], 1)
            self.assertTrue(entry["source_obligations"])
            self.assertEqual(entry["source_obligations"][0]["source"]["column"], loc["column"])

        # Negative regression summary covers all 7 areas and all designated obligations.
        neg_summary = report["negative_regression_summary"]
        expected_neg_count = sum(1 for s in CORE_SCENARIO_SPECS if s["expected_outcome"] == "violated")
        self.assertEqual(neg_summary["total"], expected_neg_count)
        self.assertEqual(neg_summary["passed"], expected_neg_count)
        self.assertEqual(neg_summary["designated_obligations_checked"], expected_neg_count)
        self.assertEqual(neg_summary["areas_covered"], sorted(CORE_SEASTAR_AREAS))

        # Differential traces stay supplemental and cover both positive and negative cases.
        dt = report["differential_traces"]
        self.assertEqual(dt["status"], "matched")
        self.assertIs(dt["certifies_correspondence"], False)
        self.assertEqual(dt["proof_status"], "unproved")
        self.assertEqual(dt["observation_count"], len(CORE_SCENARIO_SPECS))
        self.assertEqual(dt["negative_observation_count"], expected_neg_count)
        self.assertEqual(dt["positive_observation_count"], len(CORE_SCENARIO_SPECS) - expected_neg_count)
        self.assertEqual(dt["sanitizer_clean_count"], len(CORE_SCENARIO_SPECS))
        self.assertEqual(dt["observed_areas"], sorted(CORE_SEASTAR_AREAS))

        # Async assessment binding is recorded cleanly.
        self.assertEqual(report["async_assessment"]["status"], "validated")
        self.assertEqual(report["async_assessment"]["shard_violation_entries"], 2)
        self.assertIs(report["async_assessment"]["any_progress_discharged_by_safety"], False)

        # Backlog, safety outcomes, and progress remain strictly separated.
        self.assertEqual(report["backlog_summary"]["pending_count"], 1)
        self.assertEqual(report["backlog_summary"]["unsupported_count"], 2)
        self.assertEqual(report["backlog_summary"]["whole_library_status"], "incomplete")
        self.assertEqual(len(report["annotation_backlog"]), 1)
        self.assertEqual(len(report["incomplete_dependencies"]), 2)
        self.assertEqual(set(report["safety_summary"]["outcomes"]), set(SAFETY_OUTCOMES))
        self.assertEqual(report["safety_summary"]["outcomes"]["proved"], len(CORE_SCENARIO_SPECS) - expected_neg_count)
        self.assertEqual(report["safety_summary"]["outcomes"]["violated"], expected_neg_count)
        self.assertEqual(report["safety_summary"]["outcomes"]["unsupported"], 2)
        self.assertEqual(report["safety_summary"]["outcomes"]["unproved"], 1)

        progress = report["progress"]
        self.assertEqual(progress["status"], "unproved")
        self.assertIs(progress["discharged_by_safety"], False)
        self.assertIs(progress["discharged_by_safety_suite"], False)
        self.assertIs(progress["inferred_from_safety"], False)
        self.assertEqual(progress["obligations"], list(PROGRESS_OBLIGATIONS))
        self.assertEqual(progress["covered_premise_categories"], sorted(PREMISE_CATEGORIES))
        self.assertEqual(progress["missing_premise_categories"], [])

        # Artifacts live strictly inside build/ and never pollute tracked source directories.
        self.assertTrue(report["artifact_root"].startswith("build/"))
        self.assertTrue((output_dir / "report.json").is_file())
        self.assertTrue((output_dir / "suite.json").is_file())
        git_after = collect_git_provenance(self.repo_root)
        self.assertIs(git_after["source_dirty"], False)

    def test_04_negative_regression_rejects_proved_wrong_obligation_and_shard_misuse(self):
        suite, verification, ir, contracts = _build_full_bundle(self.revision)

        # 1. Negative fixture falsely claiming proved must fail the suite.
        proved_neg = copy.deepcopy(verification)
        neg_target = _cid("gate_negative_leave_underflow")
        for fn in proved_neg["profiles"][0]["functions"]:
            if fn["target_id"] == neg_target:
                fn["outcome"] = "proved"
                fn["checks"] = {
                    "source_contract": {"status": "checked"},
                    "source_contract_kernel": {"status": "checked"},
                    "ir_to_rattle_mir": {"status": "checked"},
                    "backend_action_graph": {"status": "checked"},
                }
                fn.pop("counterevidence", None)
        res_proved_neg = _select(suite, proved_neg, ir, contracts=contracts)
        self.assertEqual(res_proved_neg["status"], "incomplete")
        neg_row = next(c for c in res_proved_neg["cases"] if c["case"]["name"] == "gate_negative_leave_underflow")
        self.assertEqual(neg_row["status"], "incomplete")

        # 2. Negative fixture failing at the WRONG obligation is rejected.
        wrong_ob_verif = copy.deepcopy(verification)
        wrong_ob_ir = copy.deepcopy(ir)
        for defn in wrong_ob_ir["profiles"][0]["functions"]:
            if defn["id"] == neg_target:
                defn["obligations"].append({
                    "id": "some-other-obligation",
                    "kind": "other-check",
                    "status": "unproved",
                    "source": defn["obligations"][0]["source"],
                })
        for fn in wrong_ob_verif["profiles"][0]["functions"]:
            if fn["target_id"] == neg_target:
                fn["counterevidence"]["violated_obligation"] = "some-other-obligation"
                fn["checks"] = {
                    "source_contract": {"status": "unproved"},
                    "kernel:some-other-obligation": {"status": "unproved"},
                    "ir_to_rattle_mir": {"status": "checked"},
                    "backend_action_graph": {"status": "checked"},
                }
        wrong_ob_verif["inputs_fingerprint"] = digest({"ir": wrong_ob_ir, "contracts": contracts})
        res_wrong_ob = _select(suite, wrong_ob_verif, wrong_ob_ir, contracts=contracts)
        self.assertEqual(res_wrong_ob["status"], "incomplete")
        wrong_row = next(c for c in res_wrong_ob["cases"] if c["case"]["name"] == "gate_negative_leave_underflow")
        self.assertEqual(wrong_row["status"], "incomplete")
        self.assertIn("instead of designated obligation", wrong_row["reason"])

        # 3. Positive case declaring expected_failed_obligation fails Suite.validate().
        bad_pos_case = replace(suite.cases[0], expected_failed_obligation="some-ob")
        with self.assertRaises(SuiteError):
            replace(suite, cases=(bad_pos_case, *suite.cases[1:])).validate()

        # 4. Async shard violation on a positive shard case refuses proved!
        shard_pos_id = _cid("shard_owner_access_valid")
        shard_bad_model = ShardModel()
        shard_bad_model.allocate_resource("r0", owner_shard=0)
        with self.assertRaises(ShardAccessViolation):
            shard_bad_model.access_resource(active_shard=1, resource_id="r0")
        bad_async = assess_core_seastar_async_areas(
            ir["profiles"][0],
            [
                {
                    "function_id": shard_pos_id,
                    "shard_model": shard_bad_model,
                    "candidate_safety_status": "proved",
                    "mir_correspondence_status": "checked",
                }
            ],
            source_revision=self.revision,
            source_artifact=_hex("core-suite-source-artifact"),
        )
        res_shard = _select(suite, verification, ir, contracts=contracts, async_assessment=bad_async)
        self.assertEqual(res_shard["status"], "incomplete")
        shard_row = next(c for c in res_shard["cases"] if c["case"]["name"] == "shard_owner_access_valid")
        self.assertEqual(shard_row["status"], "incomplete")
        self.assertIn("shard audit", shard_row["reason"])

        # 5. Trace supplement attempting to certify MIR correspondence is rejected.
        trace_cert = copy.deepcopy(verification)
        trace_cert["profiles"][0]["functions"][0]["checks"]["ir_to_rattle_mir"] = {
            "status": "checked",
            "source": "compiled-trace-supplement",
        }
        trace = self._run_all_traces()
        with self.assertRaises(SuiteError):
            _select(suite, trace_cert, ir, contracts=contracts, differential_traces=[trace])

        # 6. Dirty Git working tree cannot pass.
        dirty_suite, dirty_verif, dirty_ir, dirty_contracts = _build_full_bundle(self.revision, dirty=True)
        dirty_report = _select(dirty_suite, dirty_verif, dirty_ir, contracts=dirty_contracts)
        self.assertEqual(dirty_report["status"], "incomplete")
        self.assertIn("dirty working tree", dirty_report["cases"][0]["reason"])

    def test_05_transitive_incomplete_unsupported_and_axiom_dependency_propagation(self):
        mid_id = _cid("transitive-mid-helper")
        leaf_id = _cid("transitive-leaf-helper")

        for mode in ("transitive-unsupported", "transitive-incomplete", "transitive-axiom"):
            with self.subTest(mode=mode):
                def _override(spec, kwargs):
                    if spec["scenario"] == "cleanup_defer_normal_and_lifo":
                        kwargs["dependencies"] = [
                            {"target": mid_id, "status": "extracted", "used_as_axiom": False}
                        ]

                supporting = [
                    {
                        "id": mid_id,
                        "extraction_status": "extracted",
                        "closure_status": "extracted",
                        "dependencies": [
                            {
                                "target": leaf_id,
                                "status": (
                                    "unsupported"
                                    if mode == "transitive-unsupported"
                                    else ("incomplete" if mode == "transitive-incomplete" else "extracted")
                                ),
                                "used_as_axiom": mode == "transitive-axiom",
                            }
                        ],
                    },
                    {
                        "id": leaf_id,
                        "extraction_status": "unsupported" if mode == "transitive-unsupported" else "extracted",
                        "closure_status": (
                            "unsupported"
                            if mode == "transitive-unsupported"
                            else ("incomplete" if mode == "transitive-incomplete" else "extracted")
                        ),
                        "dependencies": [],
                    },
                ]
                suite, verif, ir, contracts = _build_full_bundle(
                    self.revision,
                    supporting=supporting,
                    override_fn=_override,
                )
                report = _select(suite, verif, ir, contracts=contracts)
                self.assertEqual(report["status"], "incomplete")
                target_case = next(c for c in report["cases"] if c["case"]["name"] == "cleanup_defer_normal_and_lifo")
                self.assertEqual(target_case["status"], "incomplete")
                self.assertFalse(target_case["dependency_audit"]["complete"])
                if mode == "transitive-axiom":
                    self.assertTrue(target_case["dependency_audit"]["axioms_present"])
                    self.assertIn(leaf_id, target_case["dependency_audit"]["axiom_targets"])
                elif mode == "transitive-unsupported":
                    self.assertIn(leaf_id, target_case["dependency_audit"]["unsupported"])
                else:
                    self.assertIn(leaf_id, target_case["dependency_audit"]["incomplete"])
                # Must remain visibly listed in report["incomplete_dependencies"] too!
                dep_ids = {item["target_id"] for item in report["incomplete_dependencies"]}
                self.assertIn(_cid("cleanup_defer_normal_and_lifo"), dep_ids)

    def test_06_six_axis_invalidation_and_stale_reuse_refusal(self):
        suite, verif, ir, contracts = _build_full_bundle(self.revision)
        base = _select(suite, verif, ir, contracts=contracts)
        base["suite_fingerprint"] = digest(base["suite"])
        base["suite_implementation"] = {"runner.py": _hex("impl-v1")}
        self.assertTrue(validate_suite_provenance(base))

        # Identical report permits reuse across all cases.
        same = assert_no_stale_reuse(base, copy.deepcopy(base))
        self.assertTrue(same["all_valid"])
        self.assertEqual(same["invalidated_axes"], [])
        self.assertFalse(same["stale_reuse_refused"])

        # Test every single one of the 6 invalidation axes individually.
        axis_mutations = (
            ("source", "source_fingerprint", "source_changed"),
            ("contract", "contract_fingerprint", "contract_changed"),
            ("dependencies", "dependency_fingerprint", "dependencies_changed"),
            ("models", "models_fingerprint", "models_changed"),
            ("profile", "profile_input_fingerprint", "profile_changed"),
            ("toolchain", "toolchain_fingerprint", "toolchain_changed"),
        )
        self.assertEqual(tuple(axis for axis, _, _ in axis_mutations), INVALIDATION_AXES)

        affected_name = base["cases"][0]["case"]["name"]
        unaffected_name = base["cases"][1]["case"]["name"]

        for expected_axis, field, expected_reason in axis_mutations:
            with self.subTest(axis=expected_axis, field=field):
                mutated = copy.deepcopy(base)
                prov = mutated["cases"][0]["provenance"]
                prov[field] = _hex(f"mutated-{expected_axis}")
                prov["case_provenance_fingerprint"] = digest(
                    {k: v for k, v in prov.items() if k != "case_provenance_fingerprint"}
                )
                diff = invalidated_cases(base, mutated)
                self.assertFalse(diff["all_valid"])
                self.assertTrue(diff["stale_reuse_refused"])
                self.assertEqual(diff["invalidated_axes"], [expected_axis])
                self.assertEqual(diff["case_invalidated_axes"], {affected_name: [expected_axis]})
                self.assertEqual(diff["invalidated_cases"], {affected_name: [expected_reason]})
                self.assertIn(unaffected_name, diff["reusable_cases"])
                self.assertNotIn(affected_name, diff["reusable_cases"])

                reuse_info = check_evidence_reusability(base, mutated, case_name=affected_name)
                self.assertFalse(reuse_info["reusable"])
                self.assertTrue(reuse_info["stale_reuse_refused"])

                # Suite-level and affected-case stale reuse MUST raise SuiteError.
                with self.assertRaisesRegex(SuiteError, expected_axis):
                    assert_no_stale_reuse(base, mutated)
                with self.assertRaises(SuiteError):
                    assert_no_stale_reuse(base, mutated, case_name=affected_name)
                # Unaffected case remains reusable when queried individually.
                assert_no_stale_reuse(base, mutated, case_name=unaffected_name)

        # Multi-axis simultaneous invalidation reports all changed axes in canonical order.
        multi = copy.deepcopy(base)
        prov0 = multi["cases"][0]["provenance"]
        prov0["source_fingerprint"] = _hex("multi-src")
        prov0["models_fingerprint"] = _hex("multi-models")
        prov0["toolchain_fingerprint"] = _hex("multi-toolchain")
        prov0["case_provenance_fingerprint"] = digest(
            {k: v for k, v in prov0.items() if k != "case_provenance_fingerprint"}
        )
        multi_diff = invalidated_cases(base, multi)
        self.assertEqual(multi_diff["invalidated_axes"], ["source", "models", "toolchain"])

    def test_07_progress_separation_and_leakage_rejection(self):
        suite, verif, ir, contracts = _build_full_bundle(self.revision)
        report = _select(suite, verif, ir, contracts=contracts)

        # Progress premises cannot leak into case external_assumptions.
        leaked_stmt = DEFAULT_CORE_SCHEDULING_PREMISES[0].statement
        bad_case = replace(
            suite.cases[0],
            expected_outcome="conditional",
            external_assumptions=(leaked_stmt,),
        )
        with self.assertRaisesRegex(SuiteError, "progress premises cannot leak"):
            replace(suite, cases=(bad_case, *suite.cases[1:])).validate()

        # Tampering progress flags fails provenance validation fail-closed.
        for key, value in (
            ("discharged_by_safety", True),
            ("discharged_by_safety_suite", True),
            ("inferred_from_safety", True),
            ("status", "proved"),
        ):
            with self.subTest(key=key, value=value):
                tampered = copy.deepcopy(report)
                tampered["progress"][key] = value
                with self.assertRaises(SuiteError):
                    validate_suite_provenance(tampered)

    def test_08_differential_trace_discrepancy_and_sanitizer_failure_surfaced(self):
        suite, verif, ir, contracts = _build_full_bundle(self.revision)
        pos_id = _cid("gate_enter_leave_close_balanced")
        bad_obs = CompiledTraceObservation(
            profile_id=PROFILE_ID,
            function_id=pos_id,
            qualified_name="core_suite::gate_enter_leave_close_balanced(unsigned int)",
            arguments=(3,),
            compiled_outcome={"kind": "normal", "value": 999},
            reference_outcome={"kind": "normal", "value": 3},
            sanitizer_clean=False,
        )
        bad_trace = supplemental_trace_evidence(
            [bad_obs],
            source_artifact=_hex("bad-trace-src"),
            source_revision=self.revision,
        )
        report = _select(suite, verif, ir, contracts=contracts, differential_traces=[bad_trace])
        dt = report["differential_traces"]
        self.assertEqual(dt["status"], "sanitizer-failure")
        self.assertEqual(dt["mismatch_count"], 1)
        self.assertEqual(dt["sanitizer_failure_count"], 1)
        self.assertIs(dt["certifies_correspondence"], False)
        self.assertEqual(dt["proof_status"], "unproved")

    def test_09_build_directory_only_artifacts_enforced(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "workspace"
            root.mkdir()
            (root / "src").mkdir()
            (root / "build").mkdir()
            outside = Path(tmp) / "outside"
            outside.mkdir()
            (root / "build/escape_link").symlink_to(outside)

            # Reject outputs outside build/, at build/ itself, or escaping via symlink.
            for bad_path in (
                root / "src/generated_driver",
                root / "build",
                outside / "report",
                root / "build/escape_link/driver",
            ):
                with self.subTest(bad_path=str(bad_path)), self.assertRaises(SuiteError):
                    assert_build_directory_path(root, bad_path, error_cls=SuiteError)

            # compile_core_suite_driver also enforces build-directory-only output.
            with self.assertRaises(SuiteError):
                compile_core_suite_driver(
                    FIXTURES_DIR,
                    root / "src/polluting_binary",
                    source_root=root,
                    compiler=self.clangxx,
                )

            # Valid path inside <root>/build/ succeeds.
            resolved = assert_build_directory_path(
                root, root / "build/core-suite/run1", require_fresh=True, error_cls=SuiteError
            )
            self.assertTrue(resolved.is_relative_to((root / "build").resolve()))


if __name__ == "__main__":
    unittest.main()
