"""Source-linked asynchronous development evidence; no proof verdicts."""

import base64
import hashlib
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.schema import IRError

from .assessment import (
    assess_async_entry,
    assess_async_suite,
    assess_profile_entry,
    inspect_async_sidecar,
    validate_async_assessment,
)
from .capture import coroutine_body, snapshot
from .dependencies import classify_closure_propagation, propagate_async_statuses
from .frames import frame_plan
from .progress import (
    ProgressSpecification,
    SchedulingPremise,
    progress_report,
    validate_safety_progress_separation,
)
from .shards import (
    ShardAccessViolation,
    ShardModel,
    audit_shard_violations,
    enforce_shard_transfer_soundness,
)
from .traces import (
    CompiledTraceObservation,
    SUPPLEMENTAL_TRACE_ROLE,
    compile_async_fixture,
    enforce_supplement_cannot_certify,
    parse_structured_trace_output,
    run_compiled_trace_driver,
    supplemental_trace_evidence,
    validate_trace_supplement,
)


def implementation_identity():
    from cpp_contracts.lifetime.schema import implementation_identity as lifetime_identity
    lifetime = lifetime_identity()
    modules = [{"module": "cpp_contracts.asynchronous." + path.stem,
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
               for path in sorted(Path(__file__).parent.glob("*")) if path.suffix in {".py", ".antt"}]
    docs = Path(__file__).resolve().parents[2] / "docs/asynchronous"
    specification = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in sorted(docs.glob("*.md"))}
    if not specification:
        specification = {"state": "not-packaged"}
    result = {"extractor": "cpp_contracts.asynchronous", "lifetime": lifetime,
              "modules": modules, "specification": specification}
    result["fingerprint"] = digest(result)
    return result


def extension(captures=None):
    from cpp_contracts.lifetime import schema
    from cpp_contracts.lifetime.lower import LifetimeLowerer

    class CapturingLowerer(LifetimeLowerer):
        def lower(self, cursor):
            body = coroutine_body(self.clang, cursor)
            if body is not None:
                if captures is not None:
                    evidence = snapshot(self.clang, self.tu, self.source, self.entry, cursor, body,
                                        getattr(self, "source_context", None))
                    captures[evidence["fingerprint"]] = evidence
                self.fail(body, "actual coroutine AST requires checked suspension/resumption/frame cleanup semantics")
            return super().lower(cursor)

    class Extension:
        Lowerer = CapturingLowerer
        defer_source_context = True
        # Ordinary runtime bodies use exactly the lifetime dialect. No new
        # scheduler or promise intrinsic is introduced by this adapter.
        semantics = schema.SEMANTICS
        schema_version = schema.SCHEMA_VERSION
        implementation_identity = staticmethod(implementation_identity)
        validate = staticmethod(schema.validate)

    return Extension


def current_implementation(*, selected_definitions=()):
    from cpp_contracts.ir import current_implementation as core_implementation
    return core_implementation(extension=extension(), selected_definitions=selected_definitions)


def extract_async(*arguments, **options):
    from cpp_contracts.ir import extract_ir
    captures = {}
    ir = extract_ir(*arguments, extension=extension(captures), **options)
    result = {"kind": "async-source-development", "schema_version": 1,
              "proof_status": "unproved", "ir": ir,
              "coroutine_evidence": sorted(captures.values(), key=lambda item: item["fingerprint"])}
    result["fingerprint"] = digest(result)
    # extract_ir returns the exact report validated by our lifetime extension.
    _validate_envelope(result)
    return _validate_evidence(result)


def validate(analysis):
    """Validate a plain JSON artifact and return it unchanged."""
    from cpp_contracts.lifetime.schema import validate as lifetime_validate
    _validate_envelope(analysis)
    lifetime_validate(analysis["ir"])
    return _validate_evidence(analysis)


def _require_plain_data(value, completed):
    # Repeated reads during hashing, schema validation and dispatch must agree.
    kind = type(value)
    if kind is str or kind is int or kind is bool or kind is float or value is None:
        return
    if kind is not dict and kind is not list:
        raise IRError("async artifact requires plain JSON data")

    # A second visit is safe only after the first traversal has finished.
    identity = id(value)
    if identity in completed:
        if not completed[identity]:
            raise IRError("cyclic async artifact")
        return
    completed[identity] = False
    if kind is dict:
        for key, child in value.items():
            if type(key) is not str:
                raise IRError("async artifact requires plain string keys")
            _require_plain_data(child, completed)
    else:
        for child in value:
            _require_plain_data(child, completed)
    completed[identity] = True


_ENVELOPE_TYPES = {
    "kind": str, "schema_version": int, "proof_status": str,
    "ir": dict, "coroutine_evidence": list, "fingerprint": str,
}


def _validate_envelope(analysis):
    # Check the root too. A shallow copy would still share the IR with
    # a mapping whose finalizer could mutate it when the mapping is released.
    if (type(analysis) is not dict or any(type(key) is not str for key in analysis)
            or analysis.keys() != _ENVELOPE_TYPES.keys()
            or any(type(analysis[key]) is not kind for key, kind in _ENVELOPE_TYPES.items())):
        raise IRError("async artifact requires plain JSON fields of the expected types")
    if (analysis["kind"] != "async-source-development"
            or analysis["schema_version"] != 1 or analysis["proof_status"] != "unproved"):
        raise IRError("invalid async source development artifact")
    try:
        _require_plain_data(analysis, {})
        fingerprint = digest({key: value for key, value in analysis.items() if key != "fingerprint"})
    except RecursionError as error:
        raise IRError("async artifact is nested too deeply") from error
    if fingerprint != analysis["fingerprint"]:
        raise IRError("async source development artifact changed")


def _validate_evidence(analysis):
    if analysis["ir"]["implementation"] != current_implementation(selected_definitions=tuple(analysis["ir"].get("selected_definitions", []))):
        raise IRError("async/lifetime/core implementation changed; re-extract")
    functions = {(function["id"], function["source_fingerprint"], function["dependency_fingerprint"])
                 for profile in analysis["ir"]["profiles"] for function in profile["functions"]}
    contexts = {(profile["id"], function["id"], function["source_fingerprint"], function["dependency_fingerprint"]): function["observing_contexts"]
                for profile in analysis["ir"]["profiles"] for function in profile["functions"]}
    for evidence in analysis["coroutine_evidence"]:
        if (not isinstance(evidence, dict) or evidence.get("status") != "unsupported"
                or (evidence.get("function"), evidence.get("source_fingerprint"), evidence.get("dependency_fingerprint")) not in functions
                or digest({key: value for key, value in evidence.items() if key != "fingerprint"}) != evidence.get("fingerprint")):
            raise IRError("coroutine evidence is not bound to current source extraction")
        try:
            if frame_plan(evidence) != evidence["frame_plan"]:
                raise IRError("coroutine operation map differs from the actual captured AST")
            if (not isinstance(evidence["callees"], list)
                    or len({item["id"] for item in evidence["callees"]}) != len(evidence["callees"])):
                raise IRError("invalid canonical coroutine callee closure")
            for item in evidence["callees"]:
                if item["status"] not in {"definition-captured", "definition-unavailable"}:
                    raise IRError("unknown coroutine callee state")
                if ("ast" in item) != (item["status"] == "definition-captured"):
                    raise IRError("coroutine callee body state differs")
            buffer = base64.b64decode(evidence["source_buffer"]["bytes_base64"], validate=True)
            if hashlib.sha256(buffer).hexdigest() != evidence["source_buffer"]["sha256"]:
                raise IRError("coroutine source buffer changed")
            context = evidence["compilation_context"]
            if context["status"] == "captured":
                if (set(context) != {"status", "profile_id", "context", "translation_unit", "working_directory", "arguments", "dependencies",
                                            "native_roles", "toolchain", "profile_input_fingerprint", "source_revision", "source_dirty"}
                                    | ({"selected_definitions"} if analysis["ir"].get("selected_definitions") else set())
                        or any(not isinstance(context[key], str) or not context[key] for key in ("profile_id", "context", "translation_unit", "working_directory"))
                        or not isinstance(context["arguments"], list) or any(not isinstance(arg, str) for arg in context["arguments"])
                        or not isinstance(context["dependencies"], list) or not isinstance(context["native_roles"], dict)):
                    raise IRError("invalid active compilation context")
                observing = next((profile for profile in analysis["ir"]["profiles"]
                                  if profile["id"] == context["profile_id"]), None)
                if (observing is None or context["profile_input_fingerprint"] != observing["input_fingerprint"]
                        or context["toolchain"] != analysis["ir"]["toolchain"]
                        or context["source_revision"] != analysis["ir"]["source_revision"]
                        or type(context["source_dirty"]) is not bool
                        or context["source_dirty"] != analysis["ir"]["source_dirty"]
                        or context.get("selected_definitions", []) != analysis["ir"].get("selected_definitions", [])
                        or context["context"] != context["translation_unit"] + "#" + digest(context["arguments"])[:16]
                        or [arg for arg in context["arguments"] if arg.startswith("-working-directory=")]
                            != ["-working-directory=" + context["working_directory"]]):
                    raise IRError("coroutine active context differs from its current source/profile/toolchain binding")
                key = (context["profile_id"], evidence["function"], evidence["source_fingerprint"], evidence["dependency_fingerprint"])
                if context["context"] not in contexts.get(key, ()):
                    raise IRError("coroutine AST is not associated with its exact observing profile/context")
                if {"path": evidence["source_buffer"]["path"], "sha256": evidence["source_buffer"]["sha256"]} not in context["dependencies"]:
                    raise IRError("coroutine source bytes differ from the active parsed dependency snapshot")
                for source_buffer in evidence["callee_source_buffers"]:
                    contents = base64.b64decode(source_buffer["bytes_base64"], validate=True)
                    if (hashlib.sha256(contents).hexdigest() != source_buffer["sha256"]
                            or {"path": source_buffer["path"], "sha256": source_buffer["sha256"]} not in context["dependencies"]):
                        raise IRError("coroutine callee bytes differ from the active parsed dependency snapshot")
            elif context["status"] != "active-context-not-exposed-by-shared-lowerer":
                raise IRError("unknown coroutine context evidence state")
        except IRError:
            raise
        except (KeyError, TypeError, ValueError) as error:
            raise IRError("invalid coroutine parsed source buffer") from error
    return analysis


def inspect_entry(analysis, profile_id, function_id, *, progress_assumptions=(), progress_spec=None):
    """Report distinct outstanding safety/progress work for a canonical entry.

    User-declared scheduling assumptions and structured progress specifications
    are reported, never discharged or used to upgrade safety. Incomplete and
    unsupported transitive dependencies propagate strictly to the caller.
    """
    analysis = validate(analysis)
    profile = next((item for item in analysis["ir"]["profiles"] if item["id"] == profile_id), None)
    if profile is None or profile["status"] != "extracted":
        raise IRError("profile was not extracted")
    function = next((item for item in profile["functions"] if item["id"] == function_id), None)
    if function is None:
        raise IRError("unknown canonical function identity")
    propagation = classify_closure_propagation(
        profile, function_id, coroutine_evidence=analysis["coroutine_evidence"]
    )
    effective_closure = propagation["effective_closure_status"]
    status = "unproved" if effective_closure == "extracted" else effective_closure
    report = {
        "kind": "async-entry-development",
        "function": function_id,
        "profile": profile_id,
        "source_revision": analysis["ir"]["source_revision"],
        "ir_fingerprint": function["ir_fingerprint"],
        "source_artifact": analysis["fingerprint"],
        "safety": {
            "status": status,
            "obligations": function["obligations"],
            "external_assumptions": function["assumptions"],
            "dependencies": function["dependencies"],
        },
        "dependency_propagation": propagation,
        "progress": progress_report(
            status,
            progress_spec=progress_spec,
            scheduling_assumptions=progress_assumptions,
        ),
    }
    return validate_safety_progress_separation(report)


def execute(analysis, profile_id, function_id, arguments, **options):
    """A bounded reference trace, explicitly unproved, with no progress claim."""
    from cpp_contracts.lifetime.execute import execute_with_machine
    analysis = validate(analysis)
    ir = analysis["ir"]

    def require_validated_ir(report):
        if report is not ir:
            raise IRError("execution report differs from the validated async IR")
        return report

    selection = tuple(ir.get("selected_definitions", []))
    result = execute_with_machine(ir, profile_id, function_id, arguments,
        validator=require_validated_ir,
        implementation=lambda: current_implementation(selected_definitions=selection), **options)
    result["progress"] = progress_report("unproved", scheduling_assumptions=())
    result["source_artifact"] = analysis["fingerprint"]
    validate_safety_progress_separation(result)
    return result


__all__ = [
    "CompiledTraceObservation",
    "ProgressSpecification",
    "SUPPLEMENTAL_TRACE_ROLE",
    "SchedulingPremise",
    "ShardAccessViolation",
    "ShardModel",
    "assess_async_entry",
    "assess_async_suite",
    "assess_profile_entry",
    "audit_shard_violations",
    "classify_closure_propagation",
    "compile_async_fixture",
    "current_implementation",
    "enforce_shard_transfer_soundness",
    "enforce_supplement_cannot_certify",
    "execute",
    "extension",
    "extract_async",
    "inspect_async_sidecar",
    "inspect_entry",
    "parse_structured_trace_output",
    "progress_report",
    "propagate_async_statuses",
    "run_compiled_trace_driver",
    "supplemental_trace_evidence",
    "validate",
    "validate_async_assessment",
    "validate_safety_progress_separation",
    "validate_trace_supplement",
]
