"""Core Seastar proof suite orchestration, sidecar inspection, and trace integration.

Provides cohesive helpers connecting the 7 core Seastar semantic areas
(gate closure/accounting, semaphore accounting, cancellation, future completion,
cleanup, coroutine lifetimes, shard ownership) to:
- canonical C++ identities & exact source locations,
- adjacent ``.contracts.hpp`` sidecars (strictly ``proof_status="unproved"``),
- C++23 compiled differential trace drivers (strictly build-directory-only and
  non-certifying),
- ``cpp_contracts.asynchronous.assessment`` for async/coroutine/shard areas, and
- 6-axis cache/evidence invalidation refusal.
"""

from pathlib import Path

from cpp_contracts.asynchronous.assessment import assess_async_suite, inspect_async_sidecar
from cpp_contracts.asynchronous.progress import SchedulingPremise
from cpp_contracts.asynchronous.traces import (
    compile_async_fixture,
    run_compiled_trace_driver,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

from .provenance import (
    INVALIDATION_AXES,
    assert_build_directory_path,
    assert_no_stale_reuse,
    collect_git_provenance,
    invalidated_cases,
)
from .runner import (
    CORE_SEASTAR_AREAS,
    Suite,
    SuiteError,
    validate_core_seastar_suite,
)

CORE_SEASTAR_AREA_ALIASES = {
    "gate": "gate-closure-accounting",
    "gate-closure-accounting": "gate-closure-accounting",
    "gate_closure_accounting": "gate-closure-accounting",
    "semaphore": "semaphore-accounting",
    "semaphore-accounting": "semaphore-accounting",
    "semaphore_accounting": "semaphore-accounting",
    "cancellation": "cancellation",
    "future_completion": "future-completion",
    "future-completion": "future-completion",
    "cleanup": "cleanup",
    "coroutine_lifetimes": "coroutine-lifetimes",
    "coroutine-lifetimes": "coroutine-lifetimes",
    "shard_ownership": "shard-ownership",
    "shard-ownership": "shard-ownership",
}

CORE_ASYNC_AREAS = (
    "cancellation",
    "future-completion",
    "coroutine-lifetimes",
    "shard-ownership",
)

CORE_SUITE_DRIVER_SOURCES = (
    "gate.cc",
    "semaphore.cc",
    "cancellation.cc",
    "future_completion.cc",
    "cleanup.cc",
    "coroutine_lifetimes.cc",
    "shard_ownership.cc",
    "trace_driver.cc",
)

DEFAULT_CORE_SCHEDULING_PREMISES = (
    SchedulingPremise(
        category="fairness",
        statement="Seastar reactor task queue polls ready continuations without indefinite starvation",
        scope="core-suite",
    ),
    SchedulingPremise(
        category="message_delivery",
        statement="Cross-shard SMP queues deliver enqueued foreign_ptr destroy_on messages reliably",
        scope="core-suite",
    ),
    SchedulingPremise(
        category="producer_completion",
        statement="External promise/semaphore producers eventually fulfill, signal, or break handles",
        scope="core-suite",
    ),
    SchedulingPremise(
        category="cancellation_policy",
        statement="Abort callbacks terminate in finite steps without re-arming unbounded work",
        scope="core-suite",
    ),
)


def resolve_core_area(name):
    """Resolve short or underscore semantic area names to canonical CORE_SEASTAR_AREAS."""
    if type(name) is not str or name not in CORE_SEASTAR_AREA_ALIASES:
        raise SuiteError(f"unknown core Seastar semantic area: {name!r}")
    return CORE_SEASTAR_AREA_ALIASES[name]


def build_core_seastar_suite(
    cases,
    *,
    name="core-seastar-proof-suite",
    progress_premises=(),
    scheduling_premises=DEFAULT_CORE_SCHEDULING_PREMISES,
):
    """Build and validate a Suite covering all 7 core Seastar areas (positive + negative)."""
    suite = Suite(
        name=name,
        required_areas=CORE_SEASTAR_AREAS,
        cases=tuple(cases),
        progress_premises=tuple(progress_premises),
        require_negative_per_area=True,
        scheduling_premises=tuple(scheduling_premises),
    )
    validate_core_seastar_suite(suite)
    return suite


def inspect_core_suite_sidecars(fixture_dir):
    """Inspect and fingerprint all adjacent ``*.cc.contracts.hpp`` sidecars in ``fixture_dir``."""
    directory = Path(fixture_dir).resolve(strict=True)
    sidecar_paths = sorted(directory.glob("*.cc.contracts.hpp"))
    if not sidecar_paths:
        raise SuiteError(f"no .cc.contracts.hpp sidecars found in {directory}")
    bindings = []
    for sidecar in sidecar_paths:
        source_name = sidecar.name[: -len(".contracts.hpp")]
        source_path = directory / source_name
        try:
            binding = inspect_async_sidecar(sidecar, source_path=source_path)
        except IRError as error:
            raise SuiteError(f"invalid sidecar {sidecar.name}: {error}") from error
        if binding.get("proof_status") != "unproved":
            raise SuiteError(f"sidecar {sidecar.name} cannot claim proved status")
        bindings.append(binding)
    payload = {
        "kind": "core-suite-sidecar-catalog",
        "schema_version": 1,
        "proof_status": "unproved",
        "sidecar_count": len(bindings),
        "target_count": sum(item["target_count"] for item in bindings),
        "sidecars": bindings,
    }
    return {**payload, "fingerprint": digest(payload)}


def compile_core_suite_driver(
    fixture_dir,
    output_binary,
    *,
    source_root=None,
    sources=CORE_SUITE_DRIVER_SOURCES,
    compiler=None,
    std="c++23",
    sanitize=False,
    extra_flags=("-Wall", "-Wextra", "-Werror"),
    timeout=90,
):
    """Compile the C++23 core Seastar differential trace driver strictly inside build/."""
    directory = Path(fixture_dir).resolve(strict=True)
    target_path = Path(output_binary)
    if source_root is not None:
        target_path = assert_build_directory_path(
            source_root, target_path, require_fresh=False, error_cls=SuiteError
        )
    source_paths = [directory / name for name in sources]
    missing = [str(p) for p in source_paths if not p.is_file()]
    if missing:
        raise SuiteError("missing core suite C++23 fixture source(s): " + ", ".join(missing))
    try:
        return compile_async_fixture(
            source_paths,
            target_path,
            compiler=compiler,
            std=std,
            sanitize=sanitize,
            extra_flags=extra_flags,
            timeout=timeout,
        )
    except IRError as error:
        raise SuiteError(str(error)) from error


def run_core_suite_differential_traces(
    executable,
    scenarios,
    *,
    profile_id,
    source_artifact,
    source_revision,
    sanitizer_clean=None,
    timeout=30,
):
    """Execute the compiled C++23 core suite driver and return a supplemental trace artifact."""
    try:
        return run_compiled_trace_driver(
            executable,
            scenarios,
            profile_id=profile_id,
            source_artifact=source_artifact,
            source_revision=source_revision,
            sanitizer_clean=sanitizer_clean,
            timeout=timeout,
        )
    except IRError as error:
        raise SuiteError(str(error)) from error


def assess_core_seastar_async_areas(
    profile,
    entries,
    *,
    source_revision,
    source_artifact,
    coroutine_evidence=(),
    trace_supplement=None,
    sidecars=(),
):
    """Assess async/coroutine/shard entries via ``cpp_contracts.asynchronous.assessment``."""
    try:
        return assess_async_suite(
            profile,
            entries,
            source_revision=source_revision,
            source_artifact=source_artifact,
            coroutine_evidence=coroutine_evidence,
            trace_supplement=trace_supplement,
            sidecars=sidecars,
        )
    except IRError as error:
        raise SuiteError(str(error)) from error


def check_evidence_reusability(previous_report, current_report, *, case_name=None):
    """Inspect 6-axis invalidation status and enforce stale-reuse refusal."""
    diff = invalidated_cases(previous_report, current_report, error_cls=SuiteError)
    reusable = diff["all_valid"] if case_name is None else (case_name in diff["reusable_cases"])
    return {
        "reusable": reusable,
        "invalidated_axes": diff["invalidated_axes"],
        "case_invalidated_axes": diff["case_invalidated_axes"],
        "reusable_cases": diff["reusable_cases"],
        "invalidated_cases": diff["invalidated_cases"],
        "suite_invalidations": diff["suite_invalidations"],
        "stale_reuse_refused": not reusable,
    }


__all__ = [
    "CORE_ASYNC_AREAS",
    "CORE_SEASTAR_AREA_ALIASES",
    "CORE_SUITE_DRIVER_SOURCES",
    "DEFAULT_CORE_SCHEDULING_PREMISES",
    "INVALIDATION_AXES",
    "assess_core_seastar_async_areas",
    "assert_build_directory_path",
    "assert_no_stale_reuse",
    "build_core_seastar_suite",
    "check_evidence_reusability",
    "collect_git_provenance",
    "compile_core_suite_driver",
    "inspect_core_suite_sidecars",
    "resolve_core_area",
    "run_core_suite_differential_traces",
]
