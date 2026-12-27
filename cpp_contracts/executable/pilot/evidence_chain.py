"""End-to-end pilot evidence-chain composition, validation, and invalidation checks.

Connects actual retained source-contract + AST-model preservation components,
backend/codegen & compilation-certificate artifacts (#16), ABI/link/runtime
composition reports (#17), and exact ELF executable bytes into one verifiable
provenance chain.

This module never fabricates a proof witness or promotes a source, MIR, or
conditional component result into an executable-level ``proved`` verdict.
"""

from dataclasses import asdict
from pathlib import Path

from cpp_contracts.executable.codegen.actions import BackendError, _FORBIDDEN_VERDICT_FLAGS, sha256
from cpp_contracts.executable.codegen.bridge import (
    ALLOWED_BRIDGE_OUTCOMES,
    BRIDGE_KIND,
    BRIDGE_SCHEMA_VERSION,
    CONDITIONAL_ASSUMPTIONS,
    SUPPORTED_TRANSFORMATIONS,
    TRUSTED_BACKEND_COMPONENTS,
    UNSUPPORTED_TRANSFORMATIONS,
    require_current_bridge,
)
from cpp_contracts.executable.codegen.check import require_current_artifacts
from cpp_contracts.executable.codegen.certificate import require_current_certificate
from cpp_contracts.executable.composition import (
    CompositionError,
    REQUIRED_BOUNDARY_CATEGORIES,
    inspect_elf_boundaries,
    revalidate,
    revalidate_boundary_report,
    revalidate_composed,
    revalidate_interface_composition,
    revalidate_literal_composition,
    revalidate_selected,
)
from cpp_contracts.executable.composition.boundaries import REPORT_KIND as BOUNDARY_REPORT_KIND
from cpp_contracts.executable.composition.capture import (
    _digest as _composition_digest,
    _encoded as _composition_encoded,
)
from cpp_contracts.executable.composition.elf import ELFError
from cpp_contracts.inventory.extract import digest
from cpp_contracts.preservation.check import propagate_to_claim, verify_preservation_summary
from cpp_contracts.verification import VerificationError

from .check import (
    JOIN_FIELDS,
    SHARED_STAGE_BINDING_FIELDS,
    Target,
    VALID_EXECUTABLE_OUTCOMES,
    VALID_SOURCE_OUTCOMES,
    _source_tools_agree,
    _verify_binding_fingerprint,
    conditional_boundaries,
    implementation_identity,
    progress_status,
    source_evidence_from_components,
    unsupported_boundaries,
)


_ALLOWED_CHAIN_OUTCOMES = frozenset({"unproved", "unsupported", "tool-error"})
_COMPOSITION_KINDS = frozenset({
    "composition-input-assessment",
    "selected-conditional-ABI-composition",
    "selected-literal-composition-goals",
    "selected-native-interface-preparation",
    BOUNDARY_REPORT_KIND,
})
SEASTAR_PILOT_CHAIN_KIND = "seastar-pilot-evidence-chain"
SEASTAR_PILOT_SCHEMA_VERSION = 1
SEASTAR_PILOT_INVALIDATION_AXES = (
    "source",
    "contract",
    "dependencies",
    "models",
    "toolchain",
    "profile",
    "optimization_flags",
    "build_link_inputs",
    "runtime_abi",
    "executable_bytes",
)


def _require_target(target):
    if type(target) is not Target:
        raise VerificationError("evidence chain requires an explicit immutable Target")
    target.__post_init__()
    return target


def _inspect_live_elf(path):
    raw = Path(path)
    if raw.is_symlink():
        raise VerificationError("executable artifact must not redirect through a symlink")
    if not raw.is_file():
        raise VerificationError("executable artifact is missing or not a regular file: " + str(raw))
    data = raw.read_bytes()
    if len(data) < 4 or data[:4] != b"\x7fELF":
        raise VerificationError("executable artifact does not begin with ELF magic bytes")
    return {"file": str(raw.resolve(strict=True)), "sha256": sha256(raw), "size": len(data)}


def _check_shared_binding(reference, candidate, label):
    if not isinstance(candidate, dict):
        raise VerificationError(label + " is missing its source_binding")
    if "fingerprint" in candidate:
        _verify_binding_fingerprint(candidate, label)
    for field in SHARED_STAGE_BINDING_FIELDS:
        if reference.get(field) != candidate.get(field):
            raise VerificationError(f"{label} disagrees with pilot source binding on {field}")


def _validate_components_stage(components_report, target, *, require_clean_revision):
    if (not isinstance(components_report, dict)
            or components_report.get("kind") != "pilot-component-assessment"
            or components_report.get("schema_version") != 1):
        raise VerificationError("evidence chain requires a schema_version 1 pilot-component-assessment")
    if components_report.get("outcome") not in {"unproved", "tool-error"}:
        raise VerificationError("pilot component report cannot assert a proved or invalid outcome")
    if components_report.get("executable") is not None:
        raise VerificationError("pilot component report must not claim an executable artifact")
    progress = components_report.get("progress")
    if (not isinstance(progress, dict) or progress.get("outcome") != "unproved"
            or progress.get("discharged_by_safety") is not False):
        raise VerificationError("pilot component report must keep progress unproved and separate from safety")
    profiles = components_report.get("profiles")
    if not isinstance(profiles, list) or not profiles:
        raise VerificationError("pilot component report lacks profile status list")
    matching_profiles = [p for p in profiles if isinstance(p, dict) and p.get("id") == target.profile_id]
    if len(matching_profiles) != 1 or matching_profiles[0].get("status") == "unexamined":
        raise VerificationError("selected pilot profile was not examined in component report")
    matches = [
        item for item in components_report.get("targets", [])
        if isinstance(item, dict)
        and (item.get("profile_id"), item.get("target_id"), item.get("role"))
        == (target.profile_id, target.target_id, target.role)
    ]
    if len(matches) != 1:
        raise VerificationError("selected canonical pilot target/role is missing or duplicated in component report")
    entry = matches[0]
    if entry.get("executable_outcome") != "unproved":
        raise VerificationError("pilot component target cannot assert a proved executable outcome")
    binding = entry.get("binding")
    _verify_binding_fingerprint(binding, "pilot-component")
    for field in JOIN_FIELDS:
        if field not in binding:
            raise VerificationError("pilot component binding missing required field: " + field)
    if (type(binding.get("source_dirty")) is not bool
            or not isinstance(binding.get("source_revision"), str) or not binding["source_revision"].strip()):
        raise VerificationError("pilot component binding lacks canonical source revision metadata")
    if require_clean_revision and binding["source_dirty"]:
        raise VerificationError("dirty source tree cannot satisfy a clean pilot evidence chain")
    outcomes = entry.get("component_outcomes")
    if not isinstance(outcomes, dict) or set(outcomes) != {"source", "preservation"}:
        raise VerificationError("pilot component target lacks source/preservation outcomes")
    has_tool_error = (components_report["outcome"] == "tool-error"
                      or "tool-error" in outcomes.values())
    has_unsupported = "unsupported" in outcomes.values()
    unexamined_profiles = [p["id"] for p in profiles if isinstance(p, dict) and p.get("status") == "unexamined"]
    return {
        "entry": entry,
        "binding": binding,
        "outcomes": dict(outcomes),
        "has_tool_error": has_tool_error,
        "has_unsupported": has_unsupported,
        "unexamined_profiles": unexamined_profiles,
        "trusted_components": list(components_report.get("trusted_components", ())),
        "trusted_bridges": list(components_report.get("trusted_bridges", ())),
        "external_assumptions": list(components_report.get("external_assumptions", ())),
        "obligation_locations": list(entry.get("obligation_locations", ())),
        "inputs_fingerprint": components_report.get("source_inputs_fingerprint"),
    }


def _validate_codegen_stage(codegen_report, target, source_binding):
    if not isinstance(codegen_report, dict):
        raise VerificationError("codegen report must be a JSON object")
    try:
        require_current_artifacts(codegen_report)
    except (BackendError, OSError, ValueError, KeyError, TypeError) as error:
        raise VerificationError("codegen artifacts failed #16 validation: " + str(error)) from error
    configurations = codegen_report.get("configurations")
    if not isinstance(configurations, list) or not configurations:
        raise VerificationError("codegen report lacks backend preset configurations")
    presets = {}
    executable_artifacts = {}
    mir_artifacts = {}
    backend_fingerprints = {}
    has_tool_error = codegen_report.get("outcome") == "tool-error"
    has_unsupported = False
    for configuration in configurations:
        preset = configuration["preset"]
        if preset in presets:
            raise VerificationError("duplicate backend preset in codegen report: " + preset)
        tools = configuration.get("tools")
        if tools is not None and not _source_tools_agree(source_binding.get("tools"), tools):
            raise VerificationError(f"codegen {preset} AnTT checker identity disagrees with source components")
        matching_profiles = [p for p in configuration.get("profiles", []) if p.get("id") == target.profile_id]
        if len(matching_profiles) != 1 or matching_profiles[0].get("status") == "unexamined":
            raise VerificationError(f"codegen {preset} did not examine selected profile {target.profile_id}")
        matching_funcs = [f for f in matching_profiles[0].get("functions", []) if f.get("target_id") == target.target_id]
        if len(matching_funcs) != 1:
            raise VerificationError(f"codegen {preset} is missing or duplicates target {target.target_id}")
        func = matching_funcs[0]
        if func.get("outcome") not in {"unproved", "unsupported", "tool-error"}:
            raise VerificationError(f"codegen {preset} function cannot assert a proved executable outcome")
        _check_shared_binding(source_binding, func.get("source_binding"), f"codegen-{preset}")
        if func.get("source_outcome") == "unsupported" or func.get("outcome") == "unsupported":
            has_unsupported = True
        if func.get("source_outcome") == "tool-error" or func.get("outcome") == "tool-error":
            has_tool_error = True
        backend = func.get("backend") or {}
        if isinstance(backend, dict) and backend.get("outcome") == "tool-error":
            has_tool_error = True
        artifacts = backend.get("artifacts") if isinstance(backend, dict) else None
        checked_elf = None
        verified_mir = None
        if isinstance(artifacts, dict) and "checked" in artifacts:
            live = _inspect_live_elf(artifacts["checked"]["file"])
            if live["sha256"] != artifacts["checked"]["sha256"] or live["size"] != artifacts["checked"]["size"]:
                raise VerificationError(f"codegen {preset} checked ELF changed on disk")
            checked_elf = live
            executable_artifacts[preset] = live
        if isinstance(artifacts, dict) and "verified_mir" in artifacts:
            mir_item = artifacts["verified_mir"]
            verified_mir = {"file": mir_item["file"], "sha256": mir_item["sha256"]}
            mir_artifacts[preset] = verified_mir
        backend_fingerprints[preset] = digest({
            "preset": preset,
            "tools": tools,
            "action": backend.get("action") if isinstance(backend, dict) else None,
            "compiler": backend.get("compiler") if isinstance(backend, dict) else None,
            "backend_inputs": backend.get("backend_inputs") if isinstance(backend, dict) else None,
            "entry": codegen_report.get("entry"),
        })
        presets[preset] = {
            "preset": preset,
            "source_outcome": func.get("source_outcome"),
            "outcome": func.get("outcome"),
            "checked_elf": checked_elf,
            "verified_mir": verified_mir,
            "has_program_check": bool(isinstance(backend, dict) and backend.get("program") is not None),
            "has_observation": bool(isinstance(backend, dict) and backend.get("observation") is not None),
            "backend_notes": backend.get("backend_notes") if isinstance(backend, dict) else None,
        }
    return {
        "presets": presets,
        "executable_artifacts": executable_artifacts,
        "mir_artifacts": mir_artifacts,
        "backend_fingerprints": backend_fingerprints,
        "implementation": codegen_report.get("implementation"),
        "trusted_components": list(codegen_report.get("trusted_components", ())),
        "backend_assumptions": list(codegen_report.get("backend_assumptions", ())),
        "has_tool_error": has_tool_error,
        "has_unsupported": has_unsupported,
    }


def _validate_certificate_stage(certificate_report, codegen_info):
    if not isinstance(certificate_report, dict):
        raise VerificationError("certificate report must be a JSON object")
    try:
        require_current_certificate(certificate_report)
    except (BackendError, OSError, ValueError, KeyError, TypeError) as error:
        raise VerificationError("compilation certificate failed #16 validation: " + str(error)) from error
    elf_item = certificate_report["artifacts"]["elf"]
    mir_item = certificate_report["artifacts"]["mir"]
    live_elf = _inspect_live_elf(elf_item["file"])
    if live_elf["sha256"] != elf_item["sha256"] or live_elf["size"] != elf_item["bytes"]:
        raise VerificationError("certificate ELF bytes changed on disk")
    if codegen_info is not None and codegen_info["executable_artifacts"]:
        matched_presets = [
            preset for preset, info in codegen_info["executable_artifacts"].items()
            if info["sha256"] == live_elf["sha256"]
        ]
        if not matched_presets:
            raise VerificationError("compilation certificate ELF does not match any codegen checked executable")
        for preset in matched_presets:
            mir_info = codegen_info["mir_artifacts"].get(preset)
            if mir_info is not None and mir_info["sha256"] != mir_item["sha256"]:
                raise VerificationError(f"compilation certificate MIR differs from codegen {preset} verified_mir")
    checks = certificate_report.get("checks", {})
    has_tool_error = any(c.get("status") == "tool-error" for c in checks.values() if isinstance(c, dict))
    return {
        "elf": live_elf,
        "mir": {"file": mir_item["file"], "sha256": mir_item["sha256"], "bytes": mir_item["bytes"]},
        "model_inputs_fingerprint": digest(certificate_report.get("model_inputs", {})),
        "tools_fingerprint": digest(certificate_report.get("tools")) if "tools" in certificate_report else None,
        "checks": {name: {"status": c.get("status"), "exit_code": c.get("exit_code")}
                   for name, c in checks.items() if isinstance(c, dict)},
        "has_tool_error": has_tool_error,
    }


def _validate_composition_stage(composition_report, composition_revalidation, target, source_binding):
    if not isinstance(composition_report, dict):
        raise VerificationError("composition report must be a JSON object")
    kind = composition_report.get("kind")
    if kind not in _COMPOSITION_KINDS or composition_report.get("schema_version") != 1:
        raise VerificationError("unsupported composition report kind or schema version")
    allowed_outcomes = (
        {"conditional", "unproved", "unsupported"}
        if kind == BOUNDARY_REPORT_KIND
        else {"unproved", "unsupported"}
        if kind == "composition-input-assessment"
        else {"unproved"}
    )
    if composition_report.get("outcome") not in allowed_outcomes:
        raise VerificationError("composition report cannot assert a proved or invalid outcome")
    if composition_revalidation is not None:
        if not isinstance(composition_revalidation, dict):
            raise VerificationError("composition_revalidation must be a mapping of revalidator keyword arguments")
        try:
            if kind == BOUNDARY_REPORT_KIND:
                result = revalidate_boundary_report(composition_report, **composition_revalidation)
            elif kind == "composition-input-assessment":
                result = revalidate(composition_report, **composition_revalidation)
            elif kind == "selected-conditional-ABI-composition":
                if "components" in composition_report:
                    result = revalidate_composed(composition_report, **composition_revalidation)
                else:
                    result = revalidate_selected(composition_report, **composition_revalidation)
            elif kind == "selected-literal-composition-goals":
                result = revalidate_literal_composition(composition_report, **composition_revalidation)
            else:
                result = revalidate_interface_composition(composition_report, **composition_revalidation)
        except (CompositionError, TypeError, ValueError, KeyError, OSError) as error:
            raise VerificationError("composition revalidation failed: " + str(error)) from error
        if not result.get("current"):
            raise VerificationError("composition inputs failed #17 revalidation: " + str(result.get("reason")))

    executable_artifact = None
    abi_value = None
    models_value = None
    external_models_value = None
    link_inputs_value = None
    extra_unsupported = []
    extra_conditional = []
    implementation = None

    if kind == BOUNDARY_REPORT_KIND:
        manifest = composition_report.get("manifest")
        if not isinstance(manifest, dict) or composition_report.get("unconditional_proved") is not False:
            raise VerificationError("ABI/linking boundary report lacks manifest or violates unconditional_proved=False")
        abi_value = manifest.get("abi_configuration")
        models_value = manifest.get("external_models")
        external_models_value = manifest.get("external_models")
        link_inputs_value = {
            "link_inputs": manifest.get("link_inputs"),
            "runtime_identities": manifest.get("runtime_identities"),
        }
        implementation = composition_report.get("implementation")
        if composition_report.get("outcome") == "unsupported":
            extra_unsupported = list(composition_report.get("blocking_reasons") or (
                "ABI/linking boundary assessment reported unsupported outcome",
            ))
        extra_conditional = [
            f"{cat}: {entry.get('treatment')}"
            for cat, entry in sorted((composition_report.get("boundaries") or {}).items())
            if isinstance(entry, dict) and entry.get("status") == "conditional"
        ]
        elf_obs = composition_report.get("elf_observations")
        if isinstance(elf_obs, dict) and isinstance(elf_obs.get("file"), dict):
            exe = elf_obs["file"]
            live = _inspect_live_elf(exe.get("resolved_path") or exe.get("path"))
            if live["sha256"] != exe.get("sha256") or live["size"] != exe.get("size"):
                raise VerificationError("ABI/linking boundary executable changed on disk")
            executable_artifact = live
    elif kind == "composition-input-assessment":
        snap = composition_report.get("inputs")
        if not isinstance(snap, dict):
            raise VerificationError("composition input assessment lacks inputs")
        abi_value = snap.get("abi_configuration")
        models_value = snap.get("rattle_models")
        external_models_value = snap.get("external_models")
        link_inputs_value = snap.get("ordered_link_inputs")
        implementation = composition_report.get("implementation")
        extra_unsupported = list(composition_report.get("unsupported", ()))
        if composition_report.get("outcome") == "unsupported" and not extra_unsupported:
            extra_unsupported = ["composition input assessment reported unsupported outcome"]
        if snap.get("executable") is not None:
            exe = snap["executable"]
            live = _inspect_live_elf(exe["path"])
            if live["sha256"] != exe["sha256"] or live["size"] != exe["size"]:
                raise VerificationError("composition input assessment executable changed on disk")
            executable_artifact = live
    elif kind in {"selected-conditional-ABI-composition", "selected-literal-composition-goals"}:
        inputs = composition_report.get("inputs")
        if not isinstance(inputs, dict):
            raise VerificationError(kind + " lacks inputs")
        _check_shared_binding(source_binding, inputs.get("source_binding"), kind)
        if kind == "selected-conditional-ABI-composition" and "components" in composition_report:
            comp_binding = composition_report["components"].get("source_operand", {}).get("source_binding")
            _check_shared_binding(source_binding, comp_binding, kind + ".source_operand")
            if comp_binding != inputs.get("source_binding"):
                raise VerificationError("composition source_operand binding differs from inputs source_binding")
        abi_value = inputs.get("abi")
        models_value = {"rattle_models": inputs.get("rattle_models"), "owned_model": inputs.get("owned_model")}
        external_models_value = inputs.get("external_models")
        link_inputs_value = inputs.get("ordered_actual_MIR_link_inputs")
        implementation = inputs.get("implementation")
        extra_conditional = list(composition_report.get("conditional_edges", ()))
        calls_artifact = (inputs.get("artifacts") or {}).get("calls")
        if isinstance(calls_artifact, dict) and "path" in calls_artifact:
            live = _inspect_live_elf(calls_artifact["path"])
            if live["sha256"] != calls_artifact["sha256"] or live["size"] != calls_artifact["size"]:
                raise VerificationError(kind + " executable changed on disk")
            executable_artifact = live
    else:  # selected-native-interface-preparation
        inputs = composition_report.get("inputs")
        selected = inputs.get("selected") if isinstance(inputs, dict) else None
        historical = inputs.get("historical_source_component") if isinstance(inputs, dict) else None
        if not isinstance(selected, dict) or not isinstance(historical, dict):
            raise VerificationError("interface composition report lacks selected or historical source inputs")
        _check_shared_binding(source_binding, selected.get("source_binding"), kind + ".selected")
        _check_shared_binding(source_binding, historical.get("source_binding"), kind + ".historical")
        if selected.get("source_binding") != historical.get("source_binding"):
            raise VerificationError("interface composition selected and historical bindings disagree")
        abi_value = selected.get("abi")
        models_value = {"rattle_models": selected.get("rattle_models"), "owned_model": selected.get("owned_model")}
        external_models_value = selected.get("external_models")
        link_inputs_value = {
            "ordered_actual_MIR_link_inputs": selected.get("ordered_actual_MIR_link_inputs"),
            "ordered_object_files": inputs.get("ordered_object_files"),
            "runtime_inputs": inputs.get("runtime_inputs"),
        }
        implementation = inputs.get("implementation")
        calls_artifact = (selected.get("artifacts") or {}).get("calls")
        if isinstance(calls_artifact, dict) and "path" in calls_artifact:
            live = _inspect_live_elf(calls_artifact["path"])
            if live["sha256"] != calls_artifact["sha256"] or live["size"] != calls_artifact["size"]:
                raise VerificationError(kind + " executable changed on disk")
            executable_artifact = live

    return {
        "kind": kind,
        "executable": executable_artifact,
        "abi_fingerprint": digest(abi_value),
        "models_fingerprint": digest(models_value),
        "external_models_fingerprint": digest(external_models_value),
        "link_inputs_fingerprint": digest(link_inputs_value),
        "implementation": implementation,
        "revalidated": composition_revalidation is not None,
        "extra_unsupported": extra_unsupported,
        "extra_conditional": extra_conditional,
        "has_unsupported": bool(extra_unsupported),
    }


def compose_evidence_chain(
    *,
    target,
    components_report,
    codegen_report=None,
    certificate_report=None,
    composition_report=None,
    composition_revalidation=None,
    executable_path=None,
    require_clean_revision=False,
):
    """Compose and cross-check all available pilot evidence stages without promotion.

    Every cross-stage source, contract, profile, dependency, IR, toolchain,
    model, ABI, link-input, and ELF digest boundary is verified. Any mismatch
    or mutation raises ``VerificationError``. The resulting executable outcome
    is never promoted to ``proved`` while required preservation edges remain open.
    """
    target = _require_target(target)
    impl = implementation_identity()
    comp = _validate_components_stage(components_report, target, require_clean_revision=require_clean_revision)
    source_binding = comp["binding"]

    codegen_info = (_validate_codegen_stage(codegen_report, target, source_binding)
                    if codegen_report is not None else None)
    cert_info = (_validate_certificate_stage(certificate_report, codegen_info)
                 if certificate_report is not None else None)
    composition_info = (_validate_composition_stage(composition_report, composition_revalidation,
                                                    target, source_binding)
                        if composition_report is not None else None)

    executable_digests = {}
    if codegen_info is not None:
        for preset, info in sorted(codegen_info["executable_artifacts"].items()):
            executable_digests["codegen:" + preset] = info
    if cert_info is not None:
        executable_digests["certificate"] = cert_info["elf"]
    if composition_info is not None and composition_info["executable"] is not None:
        comp_elf = composition_info["executable"]
        if codegen_info is not None and codegen_info["executable_artifacts"]:
            codegen_hashes = {info["sha256"] for info in codegen_info["executable_artifacts"].values()}
            if comp_elf["sha256"] not in codegen_hashes:
                raise VerificationError("composition executable digest disagrees with codegen checked executable")
        if cert_info is not None and comp_elf["sha256"] != cert_info["elf"]["sha256"]:
            raise VerificationError("composition executable digest disagrees with compilation certificate ELF")
        executable_digests["composition"] = comp_elf

    live_executable = None
    if executable_path is not None:
        live_executable = _inspect_live_elf(executable_path)
        for stage_label, bound in executable_digests.items():
            if bound["sha256"] != live_executable["sha256"] or bound["size"] != live_executable["size"]:
                raise VerificationError(
                    f"live executable bytes differ from {stage_label} artifact digest"
                )
        executable_digests["published"] = live_executable

    has_tool_error = (
        comp["has_tool_error"]
        or (codegen_info is not None and codegen_info["has_tool_error"])
        or (cert_info is not None and cert_info["has_tool_error"])
    )
    has_unsupported = (
        comp["has_unsupported"]
        or (codegen_info is not None and codegen_info["has_unsupported"])
        or (composition_info is not None and composition_info["has_unsupported"])
    )
    outcome = "tool-error" if has_tool_error else "unsupported" if has_unsupported else "unproved"

    pending_edges = [
        "IR-to-Rattle-MIR checked semantic correspondence",
        "checked whole-program dev and O3 literal Compiles/IsBuiltFrom build witnesses",
        "checked ordered Objects/CanLink/IsLinked and runtime/loader composition",
        "checked main/process observation connected to the source contract",
    ]
    if target.role == "stateful-pilot":
        pending_edges.append("stateful gate representation relation, lifetime/ownership, and source-linked contract proof")

    edges = {
        "source_contract": {
            "present": True,
            "status": comp["outcomes"]["source"],
            "scope": "source-level contract check only; not executable preservation",
        },
        "ast_model_to_ir": {
            "present": True,
            "status": comp["outcomes"]["preservation"],
            "scope": "restricted AST-model to verification-IR check only",
        },
        "ir_to_rattle_mir": {
            "present": codegen_info is not None,
            "status": "unproved",
            "scope": "checked source-to-compiler-MIR composition remains open",
        },
        "backend_codegen": {
            "present": codegen_info is not None,
            "status": ("missing" if codegen_info is None
                       else "tool-error" if codegen_info["has_tool_error"]
                       else "unsupported" if codegen_info["has_unsupported"]
                       else "unproved"),
            "presets": sorted(codegen_info["presets"]) if codegen_info is not None else [],
        },
        "compilation_certificate": {
            "present": cert_info is not None,
            "status": ("missing" if cert_info is None
                       else "tool-error" if cert_info["has_tool_error"]
                       else "unproved"),
            "checks": cert_info["checks"] if cert_info is not None else {},
        },
        "abi_link_runtime": {
            "present": composition_info is not None,
            "status": ("missing" if composition_info is None
                       else "unsupported" if composition_info["has_unsupported"]
                       else "conditional-unproved"),
            "kind": composition_info["kind"] if composition_info is not None else None,
            "revalidated": composition_info["revalidated"] if composition_info is not None else False,
        },
        "process_observation": {
            "present": bool(codegen_info is not None
                            and any(p["has_observation"] for p in codegen_info["presets"].values())),
            "status": "unproved",
            "scope": "end-to-end entry/process observation theorem remains open",
        },
    }

    extra_unsupported = {}
    if composition_info is not None and composition_info["extra_unsupported"]:
        extra_unsupported["composition_unsupported"] = composition_info["extra_unsupported"]
    extra_conditional = {}
    if composition_info is not None and composition_info["extra_conditional"]:
        extra_conditional["composition_conditional_edges"] = composition_info["extra_conditional"]

    limitations = [
        "evidence-chain composition validates provenance and freshness across stages; it never fabricates missing proofs",
        "no assurance claim concerns a normal Clang-built Seastar executable",
    ]
    if comp["unexamined_profiles"]:
        limitations.append("unexamined declared profiles remain open: " + ", ".join(comp["unexamined_profiles"]))
    if source_binding["source_dirty"]:
        limitations.append("dirty source tree recorded in source_binding")
    if target.role == "stateful-pilot":
        limitations.append("scalar integration probe or scalar composition cannot satisfy stateful gate acceptance")
    if codegen_info is None:
        limitations.append("backend/codegen stage not supplied")
    if composition_info is None:
        limitations.append("ABI/link/runtime composition stage not supplied")
    elif not composition_info["revalidated"]:
        limitations.append("composition stage was bound by retained structure without live #17 revalidation inputs")

    trusted_components = list(dict.fromkeys([
        *comp["trusted_components"],
        *(codegen_info["trusted_components"] if codegen_info is not None else ()),
    ]))
    external_assumptions = sorted(set(comp["external_assumptions"]) | set(
        codegen_info["backend_assumptions"] if codegen_info is not None else ()
    ))

    model_fingerprints = {
        "certificate_models": cert_info["model_inputs_fingerprint"] if cert_info is not None else None,
        "composition_models": composition_info["models_fingerprint"] if composition_info is not None else None,
        "composition_external_models": (composition_info["external_models_fingerprint"]
                                        if composition_info is not None else None),
    }

    provenance_envelope = {
        "target_id": target.target_id,
        "profile_id": target.profile_id,
        "role": target.role,
        "source_revision": source_binding["source_revision"],
        "source_dirty": source_binding["source_dirty"],
        "source_fingerprint": source_binding["source_fingerprint"],
        "dependency_fingerprint": source_binding["dependency_fingerprint"],
        "ir_fingerprint": source_binding["ir_fingerprint"],
        "contract_fingerprint": source_binding["contract_fingerprint"],
        "type_contracts_fingerprint": digest(source_binding["type_contracts"]),
        "profile_input_fingerprint": source_binding["profile_input_fingerprint"],
        "profile_definitions_fingerprint": digest(source_binding["profile_definitions"]),
        "toolchain_fingerprint": digest(source_binding["toolchain"]),
        "tools_fingerprint": digest({
            "source_tools": source_binding.get("tools"),
            "certificate_tools": cert_info["tools_fingerprint"] if cert_info is not None else None,
        }),
        "extractor_fingerprint": digest(source_binding["extractor"]),
        "backend_fingerprints": {
            "source_backend": digest(source_binding["backend"]),
            **(codegen_info["backend_fingerprints"] if codegen_info is not None else {}),
        },
        "model_fingerprints": model_fingerprints,
        "abi_fingerprint": composition_info["abi_fingerprint"] if composition_info is not None else None,
        "link_inputs_fingerprint": (composition_info["link_inputs_fingerprint"]
                                    if composition_info is not None else None),
        "executable_digests": {key: {"sha256": item["sha256"], "size": item["size"]}
                               for key, item in sorted(executable_digests.items())},
        "external_assumptions": external_assumptions,
        "implementation_fingerprint": impl["fingerprint"],
        "stages_present": {
            "components": True,
            "codegen": codegen_info is not None,
            "certificate": cert_info is not None,
            "composition": composition_info is not None,
            "published_executable": live_executable is not None,
        },
    }

    payload = {
        "schema_version": 1,
        "kind": "pilot-evidence-chain",
        "outcome": outcome,
        "target": asdict(target),
        "edges": edges,
        "executable_artifacts": executable_digests if executable_digests else None,
        "unexamined_profiles": comp["unexamined_profiles"],
        "pending_edges": pending_edges,
        "trusted_components": trusted_components,
        "trusted_bridges": comp["trusted_bridges"],
        "external_assumptions": external_assumptions,
        "unsupported_boundaries": unsupported_boundaries(extra=extra_unsupported),
        "conditional_boundaries": conditional_boundaries(extra=extra_conditional),
        "limitations": limitations,
        "obligation_locations": comp["obligation_locations"],
        "progress": progress_status(),
        "provenance": provenance_envelope,
    }
    return {**payload, "chain_fingerprint": digest(payload)}


def _validate_chain_structure(chain):
    if (not isinstance(chain, dict) or chain.get("kind") != "pilot-evidence-chain"
            or chain.get("schema_version") != 1):
        raise VerificationError("expected a schema_version 1 pilot-evidence-chain report")
    if chain.get("outcome") not in _ALLOWED_CHAIN_OUTCOMES:
        raise VerificationError("pilot evidence chain cannot assert a proved or invalid outcome")
    progress = chain.get("progress")
    if (not isinstance(progress, dict) or progress.get("outcome") != "unproved"
            or progress.get("discharged_by_safety") is not False):
        raise VerificationError("pilot evidence chain must keep progress unproved and separate from safety")
    pending = chain.get("pending_edges")
    if not isinstance(pending, list) or not pending:
        raise VerificationError("pilot evidence chain must retain open pending_edges")
    expected_fp = digest({key: value for key, value in chain.items() if key != "chain_fingerprint"})
    if chain.get("chain_fingerprint") != expected_fp:
        raise VerificationError("pilot evidence chain fingerprint mismatch")
    if not isinstance(chain.get("provenance"), dict):
        raise VerificationError("pilot evidence chain lacks provenance envelope")


def validate_evidence_chain(
    chain,
    *,
    target,
    components_report=None,
    codegen_report=None,
    certificate_report=None,
    composition_report=None,
    composition_revalidation=None,
    executable_path=None,
    require_clean_revision=False,
):
    """Re-verify an evidence chain against structural invariants, live binary bytes, and stage inputs."""
    target = _require_target(target)
    _validate_chain_structure(chain)
    if chain.get("target") != asdict(target):
        raise VerificationError("pilot evidence chain target or role differs from requested selection")
    if chain["provenance"].get("implementation_fingerprint") != implementation_identity()["fingerprint"]:
        raise VerificationError("pilot implementation changed since evidence chain was composed")
    if require_clean_revision and chain["provenance"].get("source_dirty") is not False:
        raise VerificationError("dirty source tree cannot satisfy a clean pilot evidence chain")

    bound_executables = chain.get("executable_artifacts") or {}
    for stage_label, item in bound_executables.items():
        live = _inspect_live_elf(item["file"])
        if live["sha256"] != item["sha256"] or live["size"] != item["size"]:
            raise VerificationError(f"retained {stage_label} executable bytes changed on disk")
    if executable_path is not None:
        live = _inspect_live_elf(executable_path)
        if not bound_executables:
            raise VerificationError("evidence chain has no bound executable artifact for live binary verification")
        for stage_label, item in bound_executables.items():
            if live["sha256"] != item["sha256"] or live["size"] != item["size"]:
                raise VerificationError(f"live executable differs from bound {stage_label} artifact")

    if components_report is not None:
        recomputed = compose_evidence_chain(
            target=target,
            components_report=components_report,
            codegen_report=codegen_report,
            certificate_report=certificate_report,
            composition_report=composition_report,
            composition_revalidation=composition_revalidation,
            executable_path=executable_path,
            require_clean_revision=require_clean_revision,
        )
        if recomputed["chain_fingerprint"] != chain["chain_fingerprint"]:
            raise VerificationError("pilot evidence chain differs from current stage inputs")
    elif any(item is not None for item in (codegen_report, certificate_report, composition_report, composition_revalidation)):
        raise VerificationError("revalidating downstream stages requires components_report")
    return True


_CHAIN_INVALIDATION_AXES = (
    ("source_revision", "source_revision_changed"),
    ("source_dirty", "source_dirty_changed"),
    ("source_fingerprint", "source_changed"),
    ("contract_fingerprint", "contract_changed"),
    ("type_contracts_fingerprint", "type_contracts_changed"),
    ("dependency_fingerprint", "dependencies_changed"),
    ("ir_fingerprint", "ir_changed"),
    ("profile_input_fingerprint", "profile_changed"),
    ("profile_definitions_fingerprint", "profile_definitions_changed"),
    ("toolchain_fingerprint", "toolchain_changed"),
    ("tools_fingerprint", "tools_changed"),
    ("extractor_fingerprint", "extractor_changed"),
    ("backend_fingerprints", "backend_flags_or_preset_changed"),
    ("model_fingerprints", "models_changed"),
    ("abi_fingerprint", "abi_changed"),
    ("link_inputs_fingerprint", "link_inputs_changed"),
    ("executable_digests", "executable_bytes_changed"),
    ("external_assumptions", "external_assumptions_changed"),
    ("implementation_fingerprint", "implementation_changed"),
    ("stages_present", "stage_presence_changed"),
)


def invalidated_chain_reasons(previous_chain, current_chain):
    """Compare two validated pilot evidence chains and attribute every invalidation cause."""
    _validate_chain_structure(previous_chain)
    _validate_chain_structure(current_chain)
    prev_prov = previous_chain["provenance"]
    curr_prov = current_chain["provenance"]
    reasons = []
    if previous_chain["target"] != current_chain["target"]:
        reasons.append("target_or_role_changed")
    for field, reason in _CHAIN_INVALIDATION_AXES:
        if prev_prov.get(field) != curr_prov.get(field):
            reasons.append(reason)
    if not reasons and previous_chain["chain_fingerprint"] != current_chain["chain_fingerprint"]:
        reasons.append("chain_metadata_changed")
    return {
        "valid": not reasons,
        "reasons": sorted(set(reasons)),
        "previous_chain_fingerprint": previous_chain["chain_fingerprint"],
        "current_chain_fingerprint": current_chain["chain_fingerprint"],
    }


revalidate_evidence_chain = validate_evidence_chain


def _is_nonempty_str(value):
    return type(value) is str and bool(value.strip())


def _is_sha256_hex(value):
    return type(value) is str and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def _check_live_regular_file(path, expected_sha256, expected_size, label):
    raw = Path(path)
    if raw.is_symlink():
        raise VerificationError(f"{label} must not redirect through a symlink")
    if not raw.is_file():
        raise VerificationError(f"{label} is missing or not a regular file: {raw}")
    actual_sha = sha256(raw)
    actual_size = raw.stat().st_size
    if actual_sha != expected_sha256 or (expected_size is not None and actual_size != expected_size):
        raise VerificationError(f"{label} changed on disk")
    return {"file": str(raw.resolve(strict=True)), "sha256": actual_sha, "size": actual_size}


def _inspect_live_elf_with_boundaries(path):
    live = _inspect_live_elf(path)
    data = Path(live["file"]).read_bytes()
    if sha256(live["file"]) != live["sha256"] or len(data) != live["size"]:
        raise VerificationError("executable artifact changed during ELF boundary inspection")
    try:
        obs = inspect_elf_boundaries(data)
    except (ELFError, UnicodeError) as exc:
        obs = {
            "kind": "elf-boundary-observations",
            "error": str(exc),
            "sha256": live["sha256"],
            "size": live["size"],
            "machine_code_or_loader_correspondence": "unproved",
        }
    return live, obs


def _validate_stage1_source(source_evidence, target, *, require_clean_revision):
    if isinstance(source_evidence, dict) and source_evidence.get("kind") == "pilot-component-assessment":
        source_evidence = source_evidence_from_components(source_evidence, target)
    if not isinstance(source_evidence, dict):
        raise VerificationError("stage 1 source_evidence must be a dictionary")
    for field in (
        "source_revision",
        "target_id",
        "source_fingerprint",
        "dependency_fingerprint",
        "contract_fingerprint",
        "ir_fingerprint",
        "profile_id",
        "profile_input_fingerprint",
    ):
        if not _is_nonempty_str(source_evidence.get(field)):
            raise VerificationError(f"stage 1 source_evidence lacks nonempty string field: {field}")
    if type(source_evidence.get("source_dirty")) is not bool:
        raise VerificationError("stage 1 source_evidence requires boolean source_dirty")
    if require_clean_revision and source_evidence["source_dirty"]:
        raise VerificationError("dirty source tree cannot satisfy a clean Seastar pilot evidence chain")
    if source_evidence["target_id"] != target.target_id:
        raise VerificationError("stage 1 source_evidence target_id disagrees with selected target")
    if source_evidence["profile_id"] != target.profile_id:
        raise VerificationError("stage 1 source_evidence profile_id disagrees with selected target")
    source_location = source_evidence.get("source_location")
    if not isinstance(source_location, dict) or not source_location:
        raise VerificationError("stage 1 source_evidence requires a nonempty source_location mapping")
    toolchain = source_evidence.get("toolchain")
    if not isinstance(toolchain, dict) or not toolchain:
        raise VerificationError("stage 1 source_evidence requires a nonempty toolchain mapping")
    source_outcome = source_evidence.get("source_outcome")
    if source_outcome not in VALID_SOURCE_OUTCOMES:
        raise VerificationError("stage 1 source_evidence has invalid source_outcome: " + repr(source_outcome))

    dependencies = list(source_evidence.get("dependencies") or ())
    if any(not _is_nonempty_str(dep) for dep in dependencies):
        raise VerificationError("stage 1 source_evidence dependencies must be nonempty strings")
    obligation_locations = list(source_evidence.get("obligation_locations") or ())
    if not obligation_locations:
        obligation_locations = [{"kind": "source-target", "source": dict(source_location)}]
    return {
        "source_revision": source_evidence["source_revision"],
        "source_dirty": source_evidence["source_dirty"],
        "target_id": source_evidence["target_id"],
        "profile_id": source_evidence["profile_id"],
        "source_location": dict(source_location),
        "source_fingerprint": source_evidence["source_fingerprint"],
        "dependency_fingerprint": source_evidence["dependency_fingerprint"],
        "contract_fingerprint": source_evidence["contract_fingerprint"],
        "ir_fingerprint": source_evidence["ir_fingerprint"],
        "profile_input_fingerprint": source_evidence["profile_input_fingerprint"],
        "toolchain": dict(toolchain),
        "source_outcome": source_outcome,
        "contract": source_evidence.get("contract"),
        "type_contracts": list(source_evidence.get("type_contracts") or ()),
        "profile_definitions": source_evidence.get("profile_definitions"),
        "extractor": source_evidence.get("extractor"),
        "tools": source_evidence.get("tools"),
        "dependencies": sorted(set(dependencies)),
        "trusted_components": list(source_evidence.get("trusted_components") or ()),
        "external_assumptions": list(source_evidence.get("external_assumptions") or ()),
        "obligation_locations": obligation_locations,
        "unexamined_profiles": list(source_evidence.get("unexamined_profiles") or ()),
        "reason": source_evidence.get("reason"),
    }


def _validate_stage2_preservation(preservation_summary, stage1, target):
    verify_preservation_summary(preservation_summary)
    compiler_inputs = preservation_summary.get("compiler_inputs") or {}
    profiles = compiler_inputs.get("profiles") or []
    profiles_by_id = {p["id"]: p for p in profiles if isinstance(p, dict) and "id" in p}
    if target.profile_id not in profiles_by_id:
        raise VerificationError("stage 2 preservation_summary lacks selected profile: " + target.profile_id)
    pres_profile = profiles_by_id[target.profile_id]
    if (pres_profile.get("input_fingerprint") is not None
            and pres_profile["input_fingerprint"] != stage1["profile_input_fingerprint"]):
        raise VerificationError("stage 2 preservation_summary disagrees with stage 1 on profile_input_fingerprint")
    if (compiler_inputs.get("toolchain") is not None
            and compiler_inputs["toolchain"] != stage1["toolchain"]):
        raise VerificationError("stage 2 preservation_summary disagrees with stage 1 on toolchain")

    matches = [
        fn for fn in preservation_summary.get("functions", ())
        if isinstance(fn, dict)
        and fn.get("profile_id") == target.profile_id
        and fn.get("target_id") == target.target_id
    ]
    if len(matches) != 1:
        raise VerificationError("stage 2 preservation_summary lacks unique entry for target and profile")
    fn_entry = matches[0]
    for field in ("source_fingerprint", "dependency_fingerprint", "ir_fingerprint", "contract_fingerprint"):
        if fn_entry.get(field) is not None and fn_entry[field] != stage1[field]:
            raise VerificationError(f"stage 2 preservation_summary disagrees with stage 1 on {field}")

    incoming_claim = {
        "target_id": target.target_id,
        "profile_id": target.profile_id,
        "outcome": stage1["source_outcome"],
        "assumptions": list(stage1["external_assumptions"]),
        "dependencies": list(stage1["dependencies"]),
    }
    propagated = propagate_to_claim(
        preservation_summary,
        incoming_claim,
        target_id=target.target_id,
        profile_id=target.profile_id,
    )
    unexamined = [
        p["id"] for p in profiles
        if isinstance(p, dict) and p.get("status") != "extracted" and p.get("id") != target.profile_id
    ]
    return {
        "summary_fingerprint": preservation_summary["fingerprint"],
        "inputs_fingerprint": preservation_summary["inputs_fingerprint"],
        "semantics": preservation_summary["semantics"],
        "implementation_fingerprint": preservation_summary["implementation_fingerprint"],
        "tools": preservation_summary["tools"],
        "outcome": preservation_summary["outcome"],
        "function_outcome": fn_entry["outcome"],
        "propagated_outcome": propagated["outcome"],
        "propagation_fingerprint": propagated["propagation_fingerprint"],
        "ast_observations_fingerprint": fn_entry.get("ast_observations_fingerprint"),
        "compiler_flags_by_context": dict(fn_entry.get("compiler_flags_by_context") or {}),
        "profile_compiler_flags": dict(pres_profile.get("compiler_flags") or {}),
        "construct_coverage": preservation_summary["construct_coverage"],
        "unsupported_constructs": list(propagated["unsupported_constructs"]),
        "assumptions": list(propagated["assumptions"]),
        "trusted_bridges": list(propagated["trusted_bridges"]),
        "required_pending": list(propagated["required_pending"]),
        "source_location": fn_entry.get("source_location"),
        "unexamined_profiles": unexamined,
    }


def _validate_stage3_codegen_bridge(
    codegen_bridge,
    codegen_bridge_revalidation,
    stage1,
    stage2,
    target,
    selected_preset,
):
    if (not isinstance(codegen_bridge, dict)
            or codegen_bridge.get("kind") != BRIDGE_KIND
            or codegen_bridge.get("schema_version") != BRIDGE_SCHEMA_VERSION):
        raise VerificationError("stage 3 requires a schema_version 1 preservation-to-codegen-bridge report")
    if codegen_bridge.get("outcome") not in ALLOWED_BRIDGE_OUTCOMES:
        raise VerificationError("stage 3 codegen_bridge cannot claim a proved or invalid outcome")
    expected_fp = digest({k: v for k, v in codegen_bridge.items() if k != "bridge_fingerprint"})
    if codegen_bridge.get("bridge_fingerprint") != expected_fp:
        raise VerificationError("stage 3 codegen_bridge fingerprint mismatch")

    revalidated = False
    if codegen_bridge_revalidation is not None:
        if not isinstance(codegen_bridge_revalidation, dict):
            raise VerificationError("codegen_bridge_revalidation must be a mapping of revalidator arguments")
        try:
            require_current_bridge(codegen_bridge, **codegen_bridge_revalidation)
        except (BackendError, OSError, ValueError, KeyError, TypeError) as error:
            raise VerificationError("stage 3 codegen_bridge failed #16 revalidation: " + str(error)) from error
        revalidated = True

    if codegen_bridge.get("target_id") != target.target_id:
        raise VerificationError("stage 3 codegen_bridge target_id disagrees with selected target")
    if codegen_bridge.get("profile_id") != target.profile_id:
        raise VerificationError("stage 3 codegen_bridge profile_id disagrees with selected target")

    bridge_pres = codegen_bridge.get("preservation")
    if not isinstance(bridge_pres, dict):
        raise VerificationError("stage 3 codegen_bridge lacks preservation provenance")
    for field in (
        "source_revision",
        "source_dirty",
        "source_fingerprint",
        "contract_fingerprint",
        "ir_fingerprint",
        "profile_input_fingerprint",
    ):
        if bridge_pres.get(field) != stage1[field]:
            raise VerificationError(f"stage 3 codegen_bridge disagrees with stage 1 on {field}")
    bridge_axes = codegen_bridge.get("axes")
    if not isinstance(bridge_axes, dict):
        raise VerificationError("stage 3 codegen_bridge lacks axes map")
    dep_axis = bridge_axes.get("preservation.dependency_fingerprint")
    if dep_axis is not None and dep_axis != stage1["dependency_fingerprint"]:
        raise VerificationError("stage 3 codegen_bridge disagrees with stage 1 on dependency_fingerprint")

    if stage2 is not None:
        if bridge_pres.get("inputs_fingerprint") != stage2["inputs_fingerprint"]:
            raise VerificationError("stage 3 codegen_bridge disagrees with stage 2 on inputs_fingerprint")
        if bridge_pres.get("semantics") != stage2["semantics"]:
            raise VerificationError("stage 3 codegen_bridge disagrees with stage 2 on semantics")
        if (stage2["ast_observations_fingerprint"] is not None
                and bridge_pres.get("ast_observations") != stage2["ast_observations_fingerprint"]):
            raise VerificationError("stage 3 codegen_bridge disagrees with stage 2 on ast_observations")

    presets = codegen_bridge.get("presets")
    if not isinstance(presets, dict) or not presets:
        raise VerificationError("stage 3 codegen_bridge lacks presets")
    if not set(presets) <= {"dev", "o3"}:
        raise VerificationError("stage 3 codegen_bridge contains unsupported optimization preset")
    if selected_preset is not None and selected_preset not in presets:
        raise VerificationError(f"stage 3 codegen_bridge does not contain selected_preset '{selected_preset}'")

    executable_artifacts = {}
    mir_digests = {}
    theorem_digests = {}
    compiler_versions = {}
    opt_flags_map = {}
    backend_policy_map = {}
    backend_inputs_map = {}
    generated_inputs_map = {}
    tool_binaries_map = {}
    cert_models_map = {}
    constructive_isolation_map = {}
    preset_summaries = {}
    has_tool_error = codegen_bridge["outcome"] == "tool-error"
    unsupported_observed = list(codegen_bridge.get("unsupported_observed") or ())
    has_unsupported = codegen_bridge["outcome"] == "unsupported" or bool(unsupported_observed)

    for preset_name, pinfo in sorted(presets.items()):
        if not isinstance(pinfo, dict) or pinfo.get("outcome") not in ALLOWED_BRIDGE_OUTCOMES:
            raise VerificationError(f"stage 3 codegen_bridge preset '{preset_name}' has invalid or promoted outcome")
        if pinfo["outcome"] == "tool-error":
            has_tool_error = True
        if pinfo["outcome"] == "unsupported":
            has_unsupported = True

        opt_policy = pinfo.get("optimization_policy")
        if isinstance(opt_policy, dict):
            if (opt_policy.get("preset") != preset_name
                    or opt_policy.get("whole_program") is not (preset_name == "o3")
                    or opt_policy.get("fallback") is not False):
                raise VerificationError(f"stage 3 preset '{preset_name}' violates pinned optimization_policy")
            backend_policy_map[preset_name] = opt_policy

        opt_flags = pinfo.get("optimization_flags")
        if isinstance(opt_flags, dict):
            if opt_flags.get("preset") != preset_name or opt_flags.get("fallback") is not False:
                raise VerificationError(f"stage 3 preset '{preset_name}' violates pinned optimization_flags")
            for flag in opt_flags.get("flags", ()):
                if (flag in _FORBIDDEN_VERDICT_FLAGS
                        or any(flag.startswith(bad + "=") for bad in _FORBIDDEN_VERDICT_FLAGS)
                        or (flag.startswith("-O") and flag != "-O3")):
                    raise VerificationError(f"stage 3 preset '{preset_name}' contains forbidden flag: {flag}")
            opt_flags_map[preset_name] = opt_flags

        checked_elf = pinfo.get("checked_elf")
        live_elf = None
        if checked_elf is not None:
            if not isinstance(checked_elf, dict) or not _is_nonempty_str(checked_elf.get("file")):
                raise VerificationError(f"stage 3 preset '{preset_name}' checked_elf is malformed")
            live_elf = _inspect_live_elf(checked_elf["file"])
            if live_elf["sha256"] != checked_elf.get("sha256") or live_elf["size"] != checked_elf.get("size"):
                raise VerificationError(f"stage 3 preset '{preset_name}' checked ELF bytes changed on disk")
            executable_artifacts[preset_name] = live_elf

        verified_mir = pinfo.get("verified_mir")
        if isinstance(verified_mir, dict) and verified_mir.get("sha256"):
            mir_digests[preset_name] = verified_mir["sha256"]
        if pinfo.get("theorem_sha256"):
            theorem_digests[preset_name] = pinfo["theorem_sha256"]
        compiler_versions[preset_name] = {
            "compiler_version": pinfo.get("compiler_version"),
            "tool_versions": pinfo.get("tool_versions"),
        }

        p_axes = pinfo.get("axes") if isinstance(pinfo.get("axes"), dict) else {}
        backend_inputs_map[preset_name] = p_axes.get("backend_inputs")
        generated_inputs_map[preset_name] = p_axes.get("generated_inputs")
        tool_binaries_map[preset_name] = p_axes.get("tool_binaries")

        cert = pinfo.get("certificate")
        if isinstance(cert, dict):
            if live_elf is not None and cert.get("elf_sha256") != live_elf["sha256"]:
                raise VerificationError(f"stage 3 preset '{preset_name}' certificate ELF disagrees with checked_elf")
            if (preset_name in mir_digests
                    and cert.get("mir_sha256") is not None
                    and cert["mir_sha256"] != mir_digests[preset_name]):
                raise VerificationError(f"stage 3 preset '{preset_name}' certificate MIR disagrees with verified_mir")
            if any(c.get("status") == "tool-error" for c in (cert.get("checks") or {}).values() if isinstance(c, dict)):
                has_tool_error = True
            cert_models_map[preset_name] = cert.get("model_inputs_fingerprint")

        notes = pinfo.get("backend_notes")
        if isinstance(notes, dict):
            if notes.get("diagnostic_count", 0) > 0:
                has_unsupported = True
            if notes.get("matches_checked_executable") is False:
                has_unsupported = True

        prog_summary = pinfo.get("program")
        if isinstance(prog_summary, dict):
            if (type(prog_summary.get("kernel_exit")) is not int
                    or prog_summary["kernel_exit"] != 0
                    or prog_summary.get("global_rejection") is not False):
                raise VerificationError(
                    f"stage 3 preset '{preset_name}' Program check failed global axiom guard or exited non-zero"
                )
            iso_fp = prog_summary.get("constructive_isolation_fingerprint")
            if iso_fp is not None:
                if not _is_sha256_hex(iso_fp):
                    raise VerificationError(
                        f"stage 3 preset '{preset_name}' has malformed constructive_isolation_fingerprint"
                    )
                constructive_isolation_map[preset_name] = iso_fp

        preset_summaries[preset_name] = {
            "preset": preset_name,
            "source_outcome": pinfo.get("source_outcome"),
            "outcome": pinfo["outcome"],
            "optimization_flags": opt_flags,
            "compiler_version": pinfo.get("compiler_version"),
            "checked_elf": live_elf,
            "verified_mir_sha256": mir_digests.get(preset_name),
            "theorem_sha256": theorem_digests.get(preset_name),
            "has_certificate": cert is not None,
            "backend_notes": notes,
            "program": prog_summary,
        }

    return {
        "bridge_fingerprint": codegen_bridge["bridge_fingerprint"],
        "outcome": codegen_bridge["outcome"],
        "correspondence_status": codegen_bridge.get("correspondence_status"),
        "presets": preset_summaries,
        "executable_artifacts": executable_artifacts,
        "mir_digests": mir_digests,
        "theorem_digests": theorem_digests,
        "compiler_versions": compiler_versions,
        "optimization_flags": opt_flags_map,
        "backend_policy": backend_policy_map,
        "backend_inputs": backend_inputs_map,
        "generated_inputs": generated_inputs_map,
        "tool_binaries": tool_binaries_map,
        "certificate_models": cert_models_map,
        "constructive_isolation": constructive_isolation_map,
        "supported_transformations": list(codegen_bridge.get("supported_transformations") or SUPPORTED_TRANSFORMATIONS),
        "unsupported_transformations": list(codegen_bridge.get("unsupported_transformations") or UNSUPPORTED_TRANSFORMATIONS),
        "unsupported_observed": unsupported_observed,
        "trusted_backend_components": list(codegen_bridge.get("trusted_backend_components") or TRUSTED_BACKEND_COMPONENTS),
        "conditional_assumptions": list(codegen_bridge.get("conditional_assumptions") or CONDITIONAL_ASSUMPTIONS),
        "required_pending": list(codegen_bridge.get("required_pending") or ()),
        "revalidated": revalidated,
        "has_tool_error": has_tool_error,
        "has_unsupported": has_unsupported,
    }


def _validate_stage4_boundary(boundary_report, boundary_revalidation):
    if (not isinstance(boundary_report, dict)
            or boundary_report.get("kind") != BOUNDARY_REPORT_KIND
            or boundary_report.get("schema_version") != 1):
        raise VerificationError("stage 4 requires a schema_version 1 abi-linking-boundary-assessment report")
    if boundary_report.get("outcome") not in {"conditional", "unproved", "unsupported"}:
        raise VerificationError("stage 4 boundary_report cannot assert a proved or invalid outcome")
    if boundary_report.get("unconditional_proved") is not False:
        raise VerificationError("stage 4 boundary_report must preserve unconditional_proved=False")
    if boundary_report.get("composition_status") not in {"composed", "incomplete", "unsupported"}:
        raise VerificationError("stage 4 boundary_report has invalid composition_status")

    manifest = boundary_report.get("manifest")
    boundaries = boundary_report.get("boundaries")
    call_edges = boundary_report.get("call_edges")
    blocking_reasons = boundary_report.get("blocking_reasons")
    if (not isinstance(manifest, dict) or not isinstance(boundaries, dict)
            or not isinstance(call_edges, list) or not isinstance(blocking_reasons, list)):
        raise VerificationError("stage 4 boundary_report is structurally malformed")

    expected_manifest_fp = _composition_digest(_composition_encoded(manifest))
    if boundary_report.get("manifest_fingerprint") != expected_manifest_fp:
        raise VerificationError("stage 4 boundary_report manifest_fingerprint mismatch")
    core_payload = {
        "manifest": manifest,
        "boundaries": boundaries,
        "call_edges": call_edges,
        "elf_observations": boundary_report.get("elf_observations"),
        "composition_status": boundary_report["composition_status"],
        "outcome": boundary_report["outcome"],
        "applicability": boundary_report.get("applicability"),
        "unconditional_proved": boundary_report["unconditional_proved"],
        "blocking_reasons": blocking_reasons,
    }
    expected_report_fp = _composition_digest(_composition_encoded(core_payload))
    if boundary_report.get("report_fingerprint") != expected_report_fp:
        raise VerificationError("stage 4 boundary_report report_fingerprint mismatch")

    if set(boundaries) != set(REQUIRED_BOUNDARY_CATEGORIES):
        raise VerificationError("stage 4 boundary_report must classify all four required boundary categories")
    for category in REQUIRED_BOUNDARY_CATEGORIES:
        entry = boundaries[category]
        if not isinstance(entry, dict) or entry.get("status") not in {"checked", "conditional", "unsupported"}:
            raise VerificationError(f"stage 4 boundary '{category}' has invalid or promoted status")

    unproved_internals = list(manifest.get("unproved_internal_functions") or ())
    trusted_externals = list(manifest.get("trusted_external_components") or ())
    unproved_names = {item.get("symbol") for item in unproved_internals if isinstance(item, dict)}
    trusted_names = {item.get("symbol") for item in trusted_externals if isinstance(item, dict)}
    if unproved_names & trusted_names:
        raise VerificationError("stage 4 boundary_report promotes unproved internal function into trusted external set")

    revalidated = False
    if boundary_revalidation is not None:
        if not isinstance(boundary_revalidation, dict):
            raise VerificationError("boundary_revalidation must be a mapping of revalidator keyword arguments")
        try:
            reval = revalidate_boundary_report(boundary_report, **boundary_revalidation)
        except (CompositionError, OSError, ValueError, KeyError, TypeError) as error:
            raise VerificationError("stage 4 boundary_report failed #17 revalidation: " + str(error)) from error
        if not reval.get("current"):
            raise VerificationError("stage 4 boundary_report failed #17 revalidation: " + str(reval.get("reason")))
        revalidated = True

    # Verify live file-backed link inputs, external models, and runtimes on disk.
    for item in manifest.get("link_inputs", ()):
        if isinstance(item, dict) and (item.get("resolved_path") or item.get("path")):
            _check_live_regular_file(
                item.get("resolved_path") or item["path"],
                item.get("sha256"),
                item.get("size"),
                f"stage 4 link input '{item.get('name')}'",
            )
    for item in manifest.get("external_models", ()):
        if isinstance(item, dict) and (item.get("resolved_path") or item.get("path")):
            _check_live_regular_file(
                item.get("resolved_path") or item["path"],
                item.get("sha256"),
                item.get("size"),
                f"stage 4 external model '{item.get('name')}'",
            )
    for item in manifest.get("runtime_identities", ()):
        if isinstance(item, dict) and (item.get("resolved_path") or item.get("path")):
            _check_live_regular_file(
                item.get("resolved_path") or item["path"],
                item.get("sha256"),
                item.get("size"),
                f"stage 4 runtime '{item.get('name')}'",
            )

    elf_live = None
    elf_boundaries = None
    elf_obs = boundary_report.get("elf_observations")
    if elf_obs is not None:
        if not isinstance(elf_obs, dict) or not isinstance(elf_obs.get("file"), dict):
            raise VerificationError("stage 4 elf_observations is malformed")
        exe = elf_obs["file"]
        elf_live = _inspect_live_elf(exe.get("resolved_path") or exe.get("path"))
        if elf_live["sha256"] != exe.get("sha256") or elf_live["size"] != exe.get("size"):
            raise VerificationError("stage 4 boundary_report executable ELF bytes changed on disk")
        obs = elf_obs.get("observations")
        if isinstance(obs, dict) and "sha256" in obs and obs["sha256"] != elf_live["sha256"]:
            raise VerificationError("stage 4 ELF observations digest disagrees with live executable")
        elf_boundaries = obs

    return {
        "outcome": boundary_report["outcome"],
        "composition_status": boundary_report["composition_status"],
        "applicability": boundary_report.get("applicability"),
        "manifest_fingerprint": boundary_report["manifest_fingerprint"],
        "report_fingerprint": boundary_report["report_fingerprint"],
        "abi_configuration": manifest.get("abi_configuration"),
        "abi_fingerprint": manifest.get("abi_fingerprint"),
        "sysv_abi_check": manifest.get("sysv_abi_check"),
        "link_inputs": list(manifest.get("link_inputs") or ()),
        "runtime_identities": list(manifest.get("runtime_identities") or ()),
        "external_models": list(manifest.get("external_models") or ()),
        "unresolved_dependencies": list(manifest.get("unresolved_dependencies") or ()),
        "unproved_internal_functions": unproved_internals,
        "trusted_external_components": trusted_externals,
        "boundaries": {cat: dict(boundaries[cat]) for cat in REQUIRED_BOUNDARY_CATEGORIES},
        "call_edges": list(call_edges),
        "blocking_reasons": list(blocking_reasons),
        "elf": elf_live,
        "elf_boundaries": elf_boundaries,
        "revalidated": revalidated,
    }


def compose_seastar_pilot_chain(
    *,
    target,
    source_evidence,
    preservation_summary=None,
    codegen_bridge=None,
    codegen_bridge_revalidation=None,
    boundary_report=None,
    boundary_revalidation=None,
    executable_path=None,
    selected_preset=None,
    require_clean_revision=False,
):
    """Compose all four Seastar pilot verification stages into a checked evidence chain.

    Stages:
      1. Source-level contract verification (``source_evidence``)
      2. Compiler-IR preservation (#15 ``preservation_summary`` via
         ``verify_preservation_summary`` and ``propagate_to_claim``)
      3. Optimization & code generation (#16 ``preservation-to-codegen-bridge``)
      4. ABI, linking & external runtime boundaries (#17 ``abi-linking-boundary-assessment``)

    Strictly enforces cross-stage join invariants, live on-disk ELF SHA-256 and
    magic verification, explicit boundary/progress reporting, and the
    non-promotion invariant (source-level ``proved`` alone never yields an
    executable ``proved`` claim).
    """
    target = _require_target(target)
    if selected_preset is not None and selected_preset not in {"dev", "o3"}:
        raise VerificationError("selected_preset must be 'dev' or 'o3'")
    impl = implementation_identity()

    stage1 = _validate_stage1_source(source_evidence, target, require_clean_revision=require_clean_revision)
    stage2 = (_validate_stage2_preservation(preservation_summary, stage1, target)
              if preservation_summary is not None else None)
    stage3 = (_validate_stage3_codegen_bridge(
                  codegen_bridge, codegen_bridge_revalidation, stage1, stage2, target, selected_preset
              ) if codegen_bridge is not None else None)
    stage4 = (_validate_stage4_boundary(boundary_report, boundary_revalidation)
              if boundary_report is not None else None)

    executable_artifacts = {}
    if stage3 is not None:
        for preset_name, info in sorted(stage3["executable_artifacts"].items()):
            executable_artifacts["codegen:" + preset_name] = info
    if stage4 is not None and stage4["elf"] is not None:
        executable_artifacts["abi_linking"] = stage4["elf"]

    published_elf = None
    published_elf_obs = None
    if executable_path is not None:
        published_elf, published_elf_obs = _inspect_live_elf_with_boundaries(executable_path)
        executable_artifacts["published"] = published_elf

    # Enforce strict cross-stage ELF executable digest agreement.
    if stage4 is not None and stage4["elf"] is not None and published_elf is not None:
        if (stage4["elf"]["sha256"] != published_elf["sha256"]
                or stage4["elf"]["size"] != published_elf["size"]):
            raise VerificationError(
                "executable ELF digest mismatch between published binary and stage 4 ABI/linking report"
            )

    canonical_elf = published_elf or (stage4["elf"] if stage4 is not None else None)
    if stage3 is not None and stage3["executable_artifacts"]:
        cg_elfs = stage3["executable_artifacts"]
        if canonical_elf is not None:
            if selected_preset is not None:
                if selected_preset not in cg_elfs:
                    raise VerificationError(
                        f"stage 3 selected_preset '{selected_preset}' lacks a checked ELF artifact"
                    )
                if (cg_elfs[selected_preset]["sha256"] != canonical_elf["sha256"]
                        or cg_elfs[selected_preset]["size"] != canonical_elf["size"]):
                    raise VerificationError(
                        f"executable ELF digest mismatch between stage 3 '{selected_preset}' and downstream artifact"
                    )
            else:
                matched = [
                    name for name, info in cg_elfs.items()
                    if info["sha256"] == canonical_elf["sha256"] and info["size"] == canonical_elf["size"]
                ]
                if not matched:
                    raise VerificationError(
                        "executable ELF digest mismatch between stage 3 codegen artifacts and downstream executable"
                    )
        else:
            if selected_preset is not None and selected_preset in cg_elfs:
                canonical_elf = cg_elfs[selected_preset]
            elif len({info["sha256"] for info in cg_elfs.values()}) == 1:
                canonical_elf = next(iter(cg_elfs.values()))

    canonical_elf_boundaries = (
        published_elf_obs
        if published_elf_obs is not None
        else (stage4["elf_boundaries"] if stage4 is not None else None)
    )
    if canonical_elf is not None and canonical_elf_boundaries is None:
        _, canonical_elf_boundaries = _inspect_live_elf_with_boundaries(canonical_elf["file"])

    # Compute honest executable_outcome: source-level proved alone can NEVER promote.
    all_four_stages = stage2 is not None and stage3 is not None and stage4 is not None
    has_executable = bool(executable_artifacts)
    has_tool_error = (
        stage1["source_outcome"] == "tool-error"
        or (stage2 is not None and (stage2["outcome"] == "tool-error" or stage2["propagated_outcome"] == "tool-error"))
        or (stage3 is not None and stage3["has_tool_error"])
    )
    has_violated = (
        stage1["source_outcome"] == "violated"
        or (stage2 is not None and stage2["propagated_outcome"] == "violated")
    )
    has_unsupported = (
        stage1["source_outcome"] == "unsupported"
        or (stage2 is not None and (stage2["propagated_outcome"] == "unsupported" or bool(stage2["unsupported_constructs"])))
        or (stage3 is not None and stage3["has_unsupported"])
        or (stage4 is not None and stage4["outcome"] == "unsupported")
        or (isinstance(canonical_elf_boundaries, dict) and "error" in canonical_elf_boundaries)
    )
    has_unproved = (
        not all_four_stages
        or not has_executable
        or stage1["source_outcome"] == "unproved"
        or (stage2 is not None and stage2["propagated_outcome"] == "unproved")
        or (stage3 is not None and stage3["outcome"] == "unproved")
        or (stage4 is not None and (
            stage4["outcome"] == "unproved"
            or bool(stage4["unresolved_dependencies"])
            or bool(stage4["unproved_internal_functions"])
        ))
    )
    if has_tool_error:
        executable_outcome = "tool-error"
    elif has_violated:
        executable_outcome = "violated"
    elif has_unsupported:
        executable_outcome = "unsupported"
    elif has_unproved:
        executable_outcome = "unproved"
    else:
        executable_outcome = "conditional"

    assert executable_outcome in VALID_EXECUTABLE_OUTCOMES

    boundary_statuses = (
        stage4["boundaries"]
        if stage4 is not None
        else {
            cat: {
                "category": cat,
                "status": "unassessed",
                "treatment": "ABI/linking boundary stage not supplied",
                "assumptions": [],
                "reason": "stage 4 ABI/linking boundary assessment missing",
            }
            for cat in REQUIRED_BOUNDARY_CATEGORIES
        }
    )

    extra_unsupported = {}
    if stage2 is not None and stage2["unsupported_constructs"]:
        extra_unsupported["preservation_unsupported_constructs"] = stage2["unsupported_constructs"]
    if stage3 is not None and stage3["unsupported_observed"]:
        extra_unsupported["codegen_unsupported_observed"] = stage3["unsupported_observed"]
    if stage4 is not None:
        stage4_unsup = {
            cat: entry.get("reason") or entry.get("treatment")
            for cat, entry in stage4["boundaries"].items()
            if entry.get("status") == "unsupported"
        }
        if stage4_unsup:
            extra_unsupported["abi_linking_unsupported_boundaries"] = stage4_unsup
        if stage4["outcome"] == "unsupported" and stage4["blocking_reasons"]:
            extra_unsupported["abi_linking_blocking_reasons"] = stage4["blocking_reasons"]

    extra_conditional = {}
    if stage3 is not None and stage3["conditional_assumptions"]:
        extra_conditional["codegen_conditional_assumptions"] = stage3["conditional_assumptions"]
    if stage4 is not None:
        stage4_cond = {
            cat: list(entry.get("assumptions") or ())
            for cat, entry in stage4["boundaries"].items()
            if entry.get("status") == "conditional"
        }
        if stage4_cond:
            extra_conditional["abi_linking_conditional_boundaries"] = stage4_cond

    trusted_components = list(dict.fromkeys([
        *stage1["trusted_components"],
        *(stage2["trusted_bridges"] if stage2 is not None else ()),
        *(stage3["trusted_backend_components"] if stage3 is not None else ()),
        *(
            f"external:{item['symbol']}({item['external_model']})"
            for item in (stage4["trusted_external_components"] if stage4 is not None else ())
            if isinstance(item, dict) and "symbol" in item and "external_model" in item
        ),
    ]))
    external_assumptions = sorted({
        *stage1["external_assumptions"],
        *(stage2["assumptions"] if stage2 is not None else ()),
        *(stage3["conditional_assumptions"] if stage3 is not None else ()),
        *(
            assumption
            for entry in (stage4["boundaries"].values() if stage4 is not None else ())
            for assumption in entry.get("assumptions", ())
        ),
    })

    obligation_locations = list(stage1["obligation_locations"])
    if stage2 is not None:
        if isinstance(stage2["source_location"], dict) and stage2["source_location"]:
            loc = {"kind": "preservation-target", "source": stage2["source_location"]}
            if loc not in obligation_locations:
                obligation_locations.append(loc)
        for item in stage2["unsupported_constructs"]:
            obligation_locations.append({
                "kind": "preservation-unsupported",
                "target_id": item.get("target_id"),
                "reason": item.get("reason"),
                "source": item.get("source_location"),
            })

    unexamined_profiles = sorted({
        *stage1["unexamined_profiles"],
        *(stage2["unexamined_profiles"] if stage2 is not None else ()),
    })

    pending_edges = [
        "IR-to-Rattle-MIR checked semantic correspondence",
        "checked whole-program dev and O3 literal Compiles/IsBuiltFrom build witnesses",
        "checked ordered Objects/CanLink/IsLinked and runtime/loader composition",
        "checked main/process observation connected to the source contract",
    ]
    if stage2 is not None:
        for item in stage2["required_pending"]:
            if item not in pending_edges:
                pending_edges.append(item)
    if stage3 is not None:
        for item in stage3["required_pending"]:
            if item not in pending_edges:
                pending_edges.append(item)
    if target.role == "stateful-pilot":
        edge = "stateful gate representation relation, lifetime/ownership, and source-linked contract proof"
        if edge not in pending_edges:
            pending_edges.append(edge)

    limitations = [
        "source-level proved evidence alone never establishes an executable-level guarantee",
        "evidence-chain composition validates cross-stage provenance and live artifacts without fabricating missing proofs",
        "no assurance claim concerns a normal Clang-built Seastar executable",
    ]
    if stage1["source_dirty"]:
        limitations.append("dirty source tree recorded in stage 1 source_evidence")
    if unexamined_profiles:
        limitations.append("unexamined declared profiles remain open: " + ", ".join(unexamined_profiles))
    if stage2 is None:
        limitations.append("stage 2 compiler-IR preservation (#15) evidence not supplied")
    if stage3 is None:
        limitations.append("stage 3 optimization/code-generation (#16) bridge evidence not supplied")
    if stage4 is None:
        limitations.append("stage 4 ABI/linking/runtime (#17) boundary evidence not supplied")
    if not has_executable:
        limitations.append("no live executable ELF artifact bound to the evidence chain")
    if stage4 is not None and stage4["unproved_internal_functions"]:
        limitations.append("unproved internal functions remain outside the trusted set")
    if stage4 is not None and stage4["unresolved_dependencies"]:
        limitations.append("unresolved external dependencies remain outside the trusted set")

    provenance_envelope = {
        # source axis
        "source_revision": stage1["source_revision"],
        "source_dirty": stage1["source_dirty"],
        "source_fingerprint": stage1["source_fingerprint"],
        "source_location": stage1["source_location"],
        "ast_observations_fingerprint": stage2["ast_observations_fingerprint"] if stage2 is not None else None,
        "preservation_inputs_fingerprint": stage2["inputs_fingerprint"] if stage2 is not None else None,
        # contract axis
        "contract_fingerprint": stage1["contract_fingerprint"],
        "contract_content_fingerprint": digest(stage1["contract"]) if stage1["contract"] is not None else None,
        "type_contracts_fingerprint": digest(stage1["type_contracts"]),
        # dependencies axis
        "dependency_fingerprint": stage1["dependency_fingerprint"],
        "declared_dependencies": stage1["dependencies"],
        "unresolved_dependencies_fingerprint": (
            digest(stage4["unresolved_dependencies"]) if stage4 is not None else None
        ),
        # models axis
        "external_models_fingerprint": digest(stage4["external_models"]) if stage4 is not None else None,
        "certificate_models_fingerprint": (
            digest(stage3["certificate_models"]) if stage3 is not None and stage3["certificate_models"] else None
        ),
        "constructive_isolation_fingerprint": (
            digest(stage3["constructive_isolation"])
            if stage3 is not None and stage3["constructive_isolation"]
            else None
        ),
        "preservation_semantics": stage2["semantics"] if stage2 is not None else None,
        "construct_coverage_fingerprint": (
            digest(stage2["construct_coverage"]) if stage2 is not None else None
        ),
        # toolchain axis
        "toolchain_fingerprint": digest(stage1["toolchain"]),
        "extractor_fingerprint": digest(stage1["extractor"]) if stage1["extractor"] is not None else None,
        "tools_fingerprint": digest({
            "source_tools": stage1["tools"],
            "preservation_tools": stage2["tools"] if stage2 is not None else None,
        }),
        "compiler_versions": stage3["compiler_versions"] if stage3 is not None else None,
        "tool_binaries_fingerprint": (
            digest(stage3["tool_binaries"]) if stage3 is not None else None
        ),
        # profile axis
        "profile_id": stage1["profile_id"],
        "profile_input_fingerprint": stage1["profile_input_fingerprint"],
        "profile_definitions_fingerprint": (
            digest(stage1["profile_definitions"]) if stage1["profile_definitions"] is not None else None
        ),
        # optimization_flags axis
        "presets": sorted(stage3["presets"]) if stage3 is not None else [],
        "optimization_flags_fingerprint": (
            digest(stage3["optimization_flags"]) if stage3 is not None else None
        ),
        "compiler_flags_fingerprint": (
            digest({
                "function": stage2["compiler_flags_by_context"],
                "profile": stage2["profile_compiler_flags"],
            }) if stage2 is not None else None
        ),
        "backend_policy_fingerprint": (
            digest(stage3["backend_policy"]) if stage3 is not None else None
        ),
        # build_link_inputs axis
        "link_inputs_fingerprint": digest(stage4["link_inputs"]) if stage4 is not None else None,
        "backend_inputs_fingerprint": digest(stage3["backend_inputs"]) if stage3 is not None else None,
        "generated_inputs_fingerprint": digest(stage3["generated_inputs"]) if stage3 is not None else None,
        "mir_digests": stage3["mir_digests"] if stage3 is not None else {},
        "theorem_digests": stage3["theorem_digests"] if stage3 is not None else {},
        # runtime_abi axis
        "abi_fingerprint": stage4["abi_fingerprint"] if stage4 is not None else None,
        "sysv_abi_check_fingerprint": (
            digest(stage4["sysv_abi_check"]) if stage4 is not None and stage4["sysv_abi_check"] is not None else None
        ),
        "runtime_identities_fingerprint": (
            digest(stage4["runtime_identities"]) if stage4 is not None else None
        ),
        "boundary_statuses_fingerprint": digest(boundary_statuses),
        "trust_accounting_fingerprint": (
            digest({
                "unproved_internal_functions": stage4["unproved_internal_functions"],
                "trusted_external_components": stage4["trusted_external_components"],
                "call_edges": stage4["call_edges"],
            }) if stage4 is not None else None
        ),
        # executable_bytes axis
        "executable_digests": {
            key: {"sha256": item["sha256"], "size": item["size"]}
            for key, item in sorted(executable_artifacts.items())
        },
        # meta axes
        "implementation_fingerprint": impl["fingerprint"],
        "stages_present": {
            "source": True,
            "preservation": stage2 is not None,
            "codegen": stage3 is not None,
            "abi_linking": stage4 is not None,
            "published_executable": published_elf is not None,
        },
    }

    payload = {
        "schema_version": SEASTAR_PILOT_SCHEMA_VERSION,
        "kind": SEASTAR_PILOT_CHAIN_KIND,
        "executable_outcome": executable_outcome,
        "outcome": executable_outcome,
        "unconditional_proved": False,
        "target": asdict(target),
        "source_outcome": stage1["source_outcome"],
        "selected_preset": selected_preset,
        "stages": {
            "source": {
                "present": True,
                "outcome": stage1["source_outcome"],
                "source_revision": stage1["source_revision"],
                "source_dirty": stage1["source_dirty"],
                "source_location": stage1["source_location"],
                "dependencies": stage1["dependencies"],
            },
            "preservation": (
                {"present": False, "status": "missing"}
                if stage2 is None
                else {
                    "present": True,
                    "status": stage2["propagated_outcome"],
                    "summary_outcome": stage2["outcome"],
                    "function_outcome": stage2["function_outcome"],
                    "summary_fingerprint": stage2["summary_fingerprint"],
                    "inputs_fingerprint": stage2["inputs_fingerprint"],
                    "semantics": stage2["semantics"],
                    "propagation_fingerprint": stage2["propagation_fingerprint"],
                    "unsupported_constructs": stage2["unsupported_constructs"],
                    "construct_coverage": stage2["construct_coverage"],
                }
            ),
            "codegen": (
                {"present": False, "status": "missing"}
                if stage3 is None
                else {
                    "present": True,
                    "status": (
                        "tool-error" if stage3["has_tool_error"]
                        else "unsupported" if stage3["has_unsupported"]
                        else stage3["outcome"]
                    ),
                    "bridge_fingerprint": stage3["bridge_fingerprint"],
                    "correspondence_status": stage3["correspondence_status"],
                    "presets": stage3["presets"],
                    "supported_transformations": stage3["supported_transformations"],
                    "unsupported_transformations": stage3["unsupported_transformations"],
                    "unsupported_observed": stage3["unsupported_observed"],
                    "revalidated": stage3["revalidated"],
                }
            ),
            "abi_linking": (
                {"present": False, "status": "missing"}
                if stage4 is None
                else {
                    "present": True,
                    "status": stage4["outcome"],
                    "composition_status": stage4["composition_status"],
                    "applicability": stage4["applicability"],
                    "manifest_fingerprint": stage4["manifest_fingerprint"],
                    "report_fingerprint": stage4["report_fingerprint"],
                    "abi_configuration": stage4["abi_configuration"],
                    "abi_fingerprint": stage4["abi_fingerprint"],
                    "sysv_abi_check": stage4["sysv_abi_check"],
                    "link_inputs": stage4["link_inputs"],
                    "runtime_identities": stage4["runtime_identities"],
                    "external_models": stage4["external_models"],
                    "unresolved_dependencies": stage4["unresolved_dependencies"],
                    "unproved_internal_functions": stage4["unproved_internal_functions"],
                    "trusted_external_components": stage4["trusted_external_components"],
                    "boundaries": stage4["boundaries"],
                    "blocking_reasons": stage4["blocking_reasons"],
                    "revalidated": stage4["revalidated"],
                }
            ),
        },
        "executable_artifact": (
            {**canonical_elf, "elf_boundaries": canonical_elf_boundaries}
            if canonical_elf is not None
            else None
        ),
        "executable_artifacts": executable_artifacts if executable_artifacts else None,
        "trusted_components": trusted_components,
        "trusted_bridges": stage2["trusted_bridges"] if stage2 is not None else [],
        "external_assumptions": external_assumptions,
        "boundary_statuses": boundary_statuses,
        "unsupported_boundaries": unsupported_boundaries(extra=extra_unsupported),
        "conditional_boundaries": conditional_boundaries(extra=extra_conditional),
        "obligation_locations": obligation_locations,
        "unexamined_profiles": unexamined_profiles,
        "pending_edges": pending_edges,
        "limitations": limitations,
        "progress": progress_status(),
        "provenance": provenance_envelope,
    }
    return {**payload, "chain_fingerprint": digest(payload)}


_SEASTAR_PROVENANCE_AXIS_MAP = (
    # source
    ("source_revision", "source"),
    ("source_dirty", "source"),
    ("source_fingerprint", "source"),
    ("source_location", "source"),
    ("ast_observations_fingerprint", "source"),
    ("preservation_inputs_fingerprint", "source"),
    # contract
    ("contract_fingerprint", "contract"),
    ("contract_content_fingerprint", "contract"),
    ("type_contracts_fingerprint", "contract"),
    # dependencies
    ("dependency_fingerprint", "dependencies"),
    ("declared_dependencies", "dependencies"),
    ("unresolved_dependencies_fingerprint", "dependencies"),
    # models
    ("external_models_fingerprint", "models"),
    ("certificate_models_fingerprint", "models"),
    ("constructive_isolation_fingerprint", "models"),
    ("preservation_semantics", "models"),
    ("construct_coverage_fingerprint", "models"),
    # toolchain
    ("toolchain_fingerprint", "toolchain"),
    ("extractor_fingerprint", "toolchain"),
    ("tools_fingerprint", "toolchain"),
    ("compiler_versions", "toolchain"),
    ("tool_binaries_fingerprint", "toolchain"),
    # profile
    ("profile_id", "profile"),
    ("profile_input_fingerprint", "profile"),
    ("profile_definitions_fingerprint", "profile"),
    # optimization_flags
    ("presets", "optimization_flags"),
    ("optimization_flags_fingerprint", "optimization_flags"),
    ("compiler_flags_fingerprint", "optimization_flags"),
    ("backend_policy_fingerprint", "optimization_flags"),
    # build_link_inputs
    ("link_inputs_fingerprint", "build_link_inputs"),
    ("backend_inputs_fingerprint", "build_link_inputs"),
    ("generated_inputs_fingerprint", "build_link_inputs"),
    ("mir_digests", "build_link_inputs"),
    ("theorem_digests", "build_link_inputs"),
    # runtime_abi
    ("abi_fingerprint", "runtime_abi"),
    ("sysv_abi_check_fingerprint", "runtime_abi"),
    ("runtime_identities_fingerprint", "runtime_abi"),
    ("boundary_statuses_fingerprint", "runtime_abi"),
    ("trust_accounting_fingerprint", "runtime_abi"),
    # executable_bytes
    ("executable_digests", "executable_bytes"),
    # meta
    ("implementation_fingerprint", "implementation"),
    ("stages_present", "stage_presence"),
)

_BOUNDARY_REVAL_AXIS_MAP = {
    "abi_configuration": "runtime_abi",
    "runtime_identity": "runtime_abi",
    "boundaries": "runtime_abi",
    "trust_accounting": "runtime_abi",
    "link_inputs": "build_link_inputs",
    "external_models": "models",
    "executable": "executable_bytes",
    "implementation": "implementation",
    "report_tampering": "chain_tampering",
    "inputs_unavailable": "build_link_inputs",
}


def _diff_partial_stage_inputs(
    prev_prov,
    *,
    source_evidence,
    preservation_summary,
    codegen_bridge,
    boundary_report,
    target,
):
    """Best-effort axis attribution when recomposition fails or partial stages are given."""
    axes = set()
    reasons = []
    if isinstance(source_evidence, dict):
        src = source_evidence
        if src.get("kind") == "pilot-component-assessment":
            try:
                src = source_evidence_from_components(src, target)
            except VerificationError:
                src = {}
        if "source_revision" in src and src["source_revision"] != prev_prov.get("source_revision"):
            axes.add("source")
            reasons.append("source_revision changed")
        if "source_dirty" in src and src["source_dirty"] != prev_prov.get("source_dirty"):
            axes.add("source")
            reasons.append("source_dirty changed")
        if "source_fingerprint" in src and src["source_fingerprint"] != prev_prov.get("source_fingerprint"):
            axes.add("source")
            reasons.append("source_fingerprint changed")
        if "source_location" in src and src["source_location"] != prev_prov.get("source_location"):
            axes.add("source")
            reasons.append("source_location changed")
        if "contract_fingerprint" in src and src["contract_fingerprint"] != prev_prov.get("contract_fingerprint"):
            axes.add("contract")
            reasons.append("contract_fingerprint changed")
        if "contract" in src:
            c_fp = digest(src["contract"]) if src["contract"] is not None else None
            if c_fp != prev_prov.get("contract_content_fingerprint"):
                axes.add("contract")
                reasons.append("contract content changed")
        if "type_contracts" in src and digest(list(src["type_contracts"] or ())) != prev_prov.get("type_contracts_fingerprint"):
            axes.add("contract")
            reasons.append("type_contracts changed")
        if "dependency_fingerprint" in src and src["dependency_fingerprint"] != prev_prov.get("dependency_fingerprint"):
            axes.add("dependencies")
            reasons.append("dependency_fingerprint changed")
        if "dependencies" in src and sorted(set(src["dependencies"] or ())) != prev_prov.get("declared_dependencies"):
            axes.add("dependencies")
            reasons.append("declared dependencies changed")
        if "toolchain" in src and digest(src["toolchain"]) != prev_prov.get("toolchain_fingerprint"):
            axes.add("toolchain")
            reasons.append("toolchain changed")
        if "extractor" in src:
            ext_fp = digest(src["extractor"]) if src["extractor"] is not None else None
            if ext_fp != prev_prov.get("extractor_fingerprint"):
                axes.add("toolchain")
                reasons.append("extractor changed")
        if "profile_id" in src and src["profile_id"] != prev_prov.get("profile_id"):
            axes.add("profile")
            reasons.append("profile_id changed")
        if "profile_input_fingerprint" in src and src["profile_input_fingerprint"] != prev_prov.get("profile_input_fingerprint"):
            axes.add("profile")
            reasons.append("profile_input_fingerprint changed")
        if "profile_definitions" in src:
            pdef_fp = digest(src["profile_definitions"]) if src["profile_definitions"] is not None else None
            if pdef_fp != prev_prov.get("profile_definitions_fingerprint"):
                axes.add("profile")
                reasons.append("profile_definitions changed")

    if isinstance(preservation_summary, dict):
        if preservation_summary.get("inputs_fingerprint") != prev_prov.get("preservation_inputs_fingerprint"):
            axes.add("source")
            reasons.append("preservation inputs_fingerprint changed")
        if preservation_summary.get("semantics") != prev_prov.get("preservation_semantics"):
            axes.add("models")
            reasons.append("preservation semantics changed")
        if (preservation_summary.get("construct_coverage") is not None
                and digest(preservation_summary["construct_coverage"]) != prev_prov.get("construct_coverage_fingerprint")):
            axes.add("models")
            reasons.append("preservation construct_coverage changed")
        for fn in preservation_summary.get("functions", ()):
            if (isinstance(fn, dict)
                    and fn.get("profile_id") == target.profile_id
                    and fn.get("target_id") == target.target_id):
                if fn.get("ast_observations_fingerprint") != prev_prov.get("ast_observations_fingerprint"):
                    axes.add("source")
                    reasons.append("preservation AST observations changed")
                if fn.get("source_fingerprint") is not None and fn["source_fingerprint"] != prev_prov.get("source_fingerprint"):
                    axes.add("source")
                    reasons.append("preservation source_fingerprint changed")
                if fn.get("contract_fingerprint") is not None and fn["contract_fingerprint"] != prev_prov.get("contract_fingerprint"):
                    axes.add("contract")
                    reasons.append("preservation contract_fingerprint changed")
                if fn.get("dependency_fingerprint") is not None and fn["dependency_fingerprint"] != prev_prov.get("dependency_fingerprint"):
                    axes.add("dependencies")
                    reasons.append("preservation dependency_fingerprint changed")

    if isinstance(codegen_bridge, dict) and isinstance(codegen_bridge.get("presets"), dict):
        presets = codegen_bridge["presets"]
        if sorted(presets) != prev_prov.get("presets"):
            axes.add("optimization_flags")
            reasons.append("codegen presets changed")
        opt_flags = {k: v.get("optimization_flags") for k, v in sorted(presets.items())
                     if isinstance(v, dict) and isinstance(v.get("optimization_flags"), dict)}
        if digest(opt_flags) != prev_prov.get("optimization_flags_fingerprint"):
            axes.add("optimization_flags")
            reasons.append("codegen optimization_flags changed")
        pol = {k: v.get("optimization_policy") for k, v in sorted(presets.items())
               if isinstance(v, dict) and isinstance(v.get("optimization_policy"), dict)}
        if digest(pol) != prev_prov.get("backend_policy_fingerprint"):
            axes.add("optimization_flags")
            reasons.append("codegen backend_policy changed")
        cvers = {k: {"compiler_version": v.get("compiler_version"), "tool_versions": v.get("tool_versions")}
                 for k, v in sorted(presets.items()) if isinstance(v, dict)}
        if cvers != prev_prov.get("compiler_versions"):
            axes.add("toolchain")
            reasons.append("codegen compiler/tool versions changed")
        b_inputs = {k: (v.get("axes") or {}).get("backend_inputs") for k, v in sorted(presets.items()) if isinstance(v, dict)}
        if digest(b_inputs) != prev_prov.get("backend_inputs_fingerprint"):
            axes.add("build_link_inputs")
            reasons.append("codegen backend_inputs changed")
        g_inputs = {k: (v.get("axes") or {}).get("generated_inputs") for k, v in sorted(presets.items()) if isinstance(v, dict)}
        if digest(g_inputs) != prev_prov.get("generated_inputs_fingerprint"):
            axes.add("build_link_inputs")
            reasons.append("codegen generated_inputs changed")
        cert_models = {k: v["certificate"].get("model_inputs_fingerprint")
                       for k, v in sorted(presets.items())
                       if isinstance(v, dict) and isinstance(v.get("certificate"), dict)}
        cm_fp = digest(cert_models) if cert_models else None
        if cm_fp != prev_prov.get("certificate_models_fingerprint"):
            axes.add("models")
            reasons.append("codegen certificate models changed")

    if isinstance(boundary_report, dict) and isinstance(boundary_report.get("manifest"), dict):
        manifest = boundary_report["manifest"]
        if manifest.get("abi_fingerprint") != prev_prov.get("abi_fingerprint"):
            axes.add("runtime_abi")
            reasons.append("ABI configuration changed")
        if digest(list(manifest.get("runtime_identities") or ())) != prev_prov.get("runtime_identities_fingerprint"):
            axes.add("runtime_abi")
            reasons.append("runtime identities changed")
        if digest(list(manifest.get("link_inputs") or ())) != prev_prov.get("link_inputs_fingerprint"):
            axes.add("build_link_inputs")
            reasons.append("link inputs changed")
        if digest(list(manifest.get("external_models") or ())) != prev_prov.get("external_models_fingerprint"):
            axes.add("models")
            reasons.append("external models changed")
        if digest(list(manifest.get("unresolved_dependencies") or ())) != prev_prov.get("unresolved_dependencies_fingerprint"):
            axes.add("dependencies")
            reasons.append("unresolved dependencies changed")
        if isinstance(boundary_report.get("boundaries"), dict):
            if digest(boundary_report["boundaries"]) != prev_prov.get("boundary_statuses_fingerprint"):
                axes.add("runtime_abi")
                reasons.append("boundary classifications changed")

    return axes, reasons


def revalidate_seastar_pilot_chain(
    chain,
    *,
    target,
    source_evidence=None,
    preservation_summary=None,
    codegen_bridge=None,
    codegen_bridge_revalidation=None,
    boundary_report=None,
    boundary_revalidation=None,
    executable_path=None,
    selected_preset=None,
    require_clean_revision=False,
):
    """Re-verify a Seastar pilot evidence chain and attribute every invalidated axis.

    Never promotes an outcome to ``proved``. Always verifies structural
    integrity, live on-disk ELF magic and SHA-256 bytes, live Stage 4 link
    inputs / external models / file-backed runtimes, and all supplied stage
    inputs across every invalidation axis.
    """
    target = _require_target(target)
    invalidated_axes = set()
    reasons = []
    previous_fp = chain.get("chain_fingerprint") if isinstance(chain, dict) else None

    if (not isinstance(chain, dict)
            or chain.get("kind") != SEASTAR_PILOT_CHAIN_KIND
            or chain.get("schema_version") != SEASTAR_PILOT_SCHEMA_VERSION):
        return {
            "valid": False,
            "current": False,
            "executable_outcome": "unproved",
            "invalidated_axes": ["chain_tampering"],
            "reasons": ["expected a schema_version 1 seastar-pilot-evidence-chain"],
            "previous_chain_fingerprint": previous_fp,
            "current_chain_fingerprint": None,
        }

    retained_outcome = chain.get("executable_outcome")
    if (retained_outcome not in VALID_EXECUTABLE_OUTCOMES
            or chain.get("outcome") != retained_outcome
            or chain.get("unconditional_proved") is not False):
        invalidated_axes.add("chain_tampering")
        reasons.append("evidence chain has promoted or invalid executable_outcome")
        retained_outcome = "unproved"

    progress = chain.get("progress")
    if (not isinstance(progress, dict)
            or progress.get("outcome") != "unproved"
            or progress.get("discharged_by_safety") is not False):
        invalidated_axes.add("chain_tampering")
        reasons.append("evidence chain must keep progress unproved and separate from safety")

    pending = chain.get("pending_edges")
    if not isinstance(pending, list) or not pending:
        invalidated_axes.add("chain_tampering")
        reasons.append("evidence chain must retain open pending_edges")

    expected_fp = digest({k: v for k, v in chain.items() if k != "chain_fingerprint"})
    if chain.get("chain_fingerprint") != expected_fp:
        invalidated_axes.add("chain_tampering")
        reasons.append("evidence chain fingerprint mismatch")

    prov = chain.get("provenance")
    if not isinstance(prov, dict):
        invalidated_axes.add("chain_tampering")
        reasons.append("evidence chain lacks provenance envelope")
        return {
            "valid": False,
            "current": False,
            "executable_outcome": "unproved",
            "invalidated_axes": sorted(invalidated_axes),
            "reasons": reasons,
            "previous_chain_fingerprint": previous_fp,
            "current_chain_fingerprint": None,
        }

    if chain.get("target") != asdict(target):
        invalidated_axes.add("target")
        reasons.append("evidence chain target or role differs from requested selection")

    if prov.get("implementation_fingerprint") != implementation_identity()["fingerprint"]:
        invalidated_axes.add("implementation")
        reasons.append("pilot implementation changed since evidence chain was composed")

    if require_clean_revision and prov.get("source_dirty") is not False:
        invalidated_axes.add("source")
        reasons.append("dirty source tree cannot satisfy a clean pilot evidence chain")

    # Always check live on-disk ELF bytes for every bound executable artifact.
    bound_executables = chain.get("executable_artifacts") or {}
    for stage_label, item in bound_executables.items():
        if not isinstance(item, dict) or not _is_nonempty_str(item.get("file")):
            invalidated_axes.add("chain_tampering")
            reasons.append(f"malformed bound executable record for {stage_label}")
            continue
        try:
            live = _inspect_live_elf(item["file"])
            if live["sha256"] != item.get("sha256") or live["size"] != item.get("size"):
                invalidated_axes.add("executable_bytes")
                reasons.append(f"bound {stage_label} executable ELF bytes changed on disk")
        except VerificationError as error:
            invalidated_axes.add("executable_bytes")
            reasons.append(f"bound {stage_label} executable invalid on disk: {error}")

    if executable_path is not None:
        try:
            live = _inspect_live_elf(executable_path)
            if not bound_executables:
                if source_evidence is None:
                    invalidated_axes.add("executable_bytes")
                    reasons.append("evidence chain has no bound executable artifact")
            else:
                expected_hashes = {item["sha256"] for item in bound_executables.values() if isinstance(item, dict) and "sha256" in item}
                if "published" in bound_executables:
                    pub = bound_executables["published"]
                    if live["sha256"] != pub.get("sha256") or live["size"] != pub.get("size"):
                        invalidated_axes.add("executable_bytes")
                        reasons.append("live executable bytes differ from published executable digest")
                elif live["sha256"] not in expected_hashes:
                    invalidated_axes.add("executable_bytes")
                    reasons.append("live executable bytes differ from bound executable artifacts")
        except VerificationError as error:
            invalidated_axes.add("executable_bytes")
            reasons.append(f"live executable invalid: {error}")

    # Always check live on-disk Stage 4 link inputs, external models, and file-backed runtimes.
    stages = chain.get("stages") if isinstance(chain.get("stages"), dict) else {}
    abi_stage = stages.get("abi_linking") if isinstance(stages.get("abi_linking"), dict) else {}
    if abi_stage.get("present") is True:
        for item in abi_stage.get("link_inputs", ()):
            if isinstance(item, dict) and (item.get("resolved_path") or item.get("path")):
                try:
                    _check_live_regular_file(
                        item.get("resolved_path") or item["path"],
                        item.get("sha256"),
                        item.get("size"),
                        f"link input '{item.get('name')}'",
                    )
                except VerificationError as error:
                    invalidated_axes.add("build_link_inputs")
                    reasons.append(str(error))
        for item in abi_stage.get("external_models", ()):
            if isinstance(item, dict) and (item.get("resolved_path") or item.get("path")):
                try:
                    _check_live_regular_file(
                        item.get("resolved_path") or item["path"],
                        item.get("sha256"),
                        item.get("size"),
                        f"external model '{item.get('name')}'",
                    )
                except VerificationError as error:
                    invalidated_axes.add("models")
                    reasons.append(str(error))
        for item in abi_stage.get("runtime_identities", ()):
            if isinstance(item, dict) and (item.get("resolved_path") or item.get("path")):
                try:
                    _check_live_regular_file(
                        item.get("resolved_path") or item["path"],
                        item.get("sha256"),
                        item.get("size"),
                        f"runtime '{item.get('name')}'",
                    )
                except VerificationError as error:
                    invalidated_axes.add("runtime_abi")
                    reasons.append(str(error))

    # Stage 4 live #17 revalidation if provided.
    if boundary_report is not None and boundary_revalidation is not None:
        try:
            reval = revalidate_boundary_report(boundary_report, **boundary_revalidation)
            if not reval.get("current"):
                for raw_axis in reval.get("invalidated_axes", ()):
                    invalidated_axes.add(_BOUNDARY_REVAL_AXIS_MAP.get(raw_axis, "runtime_abi"))
                reasons.append("stage 4 #17 revalidation failed: " + str(reval.get("reason")))
        except (CompositionError, OSError, ValueError, KeyError, TypeError) as error:
            invalidated_axes.add("runtime_abi")
            reasons.append("stage 4 #17 revalidation error: " + str(error))

    # Stage 3 live #16 bridge revalidation if provided.
    if codegen_bridge is not None and codegen_bridge_revalidation is not None:
        try:
            require_current_bridge(codegen_bridge, **codegen_bridge_revalidation)
        except (BackendError, OSError, ValueError, KeyError, TypeError) as error:
            msg = str(error)
            reasons.append("stage 3 #16 bridge revalidation failed: " + msg)
            lowered = msg.lower()
            matched_axis = False
            if "elf" in lowered or "executable" in lowered:
                invalidated_axes.add("executable_bytes")
                matched_axis = True
            if "optimization_flags" in lowered or "preset" in lowered or "flag" in lowered or "backend_policy" in lowered:
                invalidated_axes.add("optimization_flags")
                matched_axis = True
            if "compiler" in lowered or "tool" in lowered or "rattle" in lowered:
                invalidated_axes.add("toolchain")
                matched_axis = True
            if "backend_inputs" in lowered or "generated_inputs" in lowered or "mir" in lowered or "theorem" in lowered:
                invalidated_axes.add("build_link_inputs")
                matched_axis = True
            if "model" in lowered or "certificate" in lowered:
                invalidated_axes.add("models")
                matched_axis = True
            if "contract" in lowered:
                invalidated_axes.add("contract")
                matched_axis = True
            if "source" in lowered:
                invalidated_axes.add("source")
                matched_axis = True
            if not matched_axis:
                invalidated_axes.add("build_link_inputs")

    current_fp = previous_fp
    current_outcome = retained_outcome

    if source_evidence is not None:
        effective_preset = selected_preset if selected_preset is not None else chain.get("selected_preset")
        try:
            recomputed = compose_seastar_pilot_chain(
                target=target,
                source_evidence=source_evidence,
                preservation_summary=preservation_summary,
                codegen_bridge=codegen_bridge,
                codegen_bridge_revalidation=codegen_bridge_revalidation,
                boundary_report=boundary_report,
                boundary_revalidation=boundary_revalidation,
                executable_path=executable_path,
                selected_preset=effective_preset,
                require_clean_revision=require_clean_revision,
            )
            current_fp = recomputed["chain_fingerprint"]
            current_outcome = recomputed["executable_outcome"]
            curr_prov = recomputed["provenance"]
            for field, axis in _SEASTAR_PROVENANCE_AXIS_MAP:
                if prov.get(field) != curr_prov.get(field):
                    invalidated_axes.add(axis)
                    reasons.append(f"{field} changed")
            if not invalidated_axes and recomputed["chain_fingerprint"] != chain["chain_fingerprint"]:
                invalidated_axes.add("chain_tampering")
                reasons.append("chain metadata changed")
        except VerificationError as error:
            current_fp = None
            current_outcome = "unproved"
            partial_axes, partial_reasons = _diff_partial_stage_inputs(
                prov,
                source_evidence=source_evidence,
                preservation_summary=preservation_summary,
                codegen_bridge=codegen_bridge,
                boundary_report=boundary_report,
                target=target,
            )
            invalidated_axes.update(partial_axes)
            reasons.extend(partial_reasons)
            err_msg = str(error)
            reasons.append(err_msg)
            if not invalidated_axes:
                if "dirty source tree" in err_msg:
                    invalidated_axes.add("source")
                elif "ELF" in err_msg or "executable" in err_msg:
                    invalidated_axes.add("executable_bytes")
                else:
                    invalidated_axes.add("cross_stage_mismatch")
    elif any(item is not None for item in (preservation_summary, codegen_bridge, boundary_report)):
        partial_axes, partial_reasons = _diff_partial_stage_inputs(
            prov,
            source_evidence=None,
            preservation_summary=preservation_summary,
            codegen_bridge=codegen_bridge,
            boundary_report=boundary_report,
            target=target,
        )
        invalidated_axes.update(partial_axes)
        reasons.extend(partial_reasons)
        if preservation_summary is not None:
            try:
                verify_preservation_summary(preservation_summary)
            except VerificationError as error:
                invalidated_axes.add("chain_tampering")
                reasons.append(str(error))
        if isinstance(codegen_bridge, dict):
            expected_bfp = digest({k: v for k, v in codegen_bridge.items() if k != "bridge_fingerprint"})
            if codegen_bridge.get("bridge_fingerprint") != expected_bfp:
                invalidated_axes.add("chain_tampering")
                reasons.append("stage 3 codegen_bridge fingerprint mismatch")
        if boundary_report is not None:
            try:
                _validate_stage4_boundary(boundary_report, None)
            except VerificationError as error:
                invalidated_axes.add("chain_tampering")
                reasons.append(str(error))

    sorted_axes = sorted(invalidated_axes)
    is_valid = not sorted_axes
    return {
        "valid": is_valid,
        "current": is_valid,
        "executable_outcome": current_outcome,
        "invalidated_axes": sorted_axes,
        "reasons": list(dict.fromkeys(reasons)),
        "previous_chain_fingerprint": previous_fp,
        "current_chain_fingerprint": current_fp,
    }
