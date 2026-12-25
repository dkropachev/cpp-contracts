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

from cpp_contracts.executable.codegen.actions import BackendError, sha256
from cpp_contracts.executable.codegen.check import require_current_artifacts
from cpp_contracts.executable.codegen.certificate import require_current_certificate
from cpp_contracts.executable.composition import (
    CompositionError, revalidate, revalidate_composed,
    revalidate_interface_composition, revalidate_literal_composition, revalidate_selected,
)
from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification import VerificationError

from .check import (
    JOIN_FIELDS, SHARED_STAGE_BINDING_FIELDS, Target,
    _source_tools_agree, _verify_binding_fingerprint,
    conditional_boundaries, implementation_identity, progress_status, unsupported_boundaries,
)


_ALLOWED_CHAIN_OUTCOMES = frozenset({"unproved", "unsupported", "tool-error"})
_COMPOSITION_KINDS = frozenset({
    "composition-input-assessment",
    "selected-conditional-ABI-composition",
    "selected-literal-composition-goals",
    "selected-native-interface-preparation",
})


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
    allowed_outcomes = {"unproved", "unsupported"} if kind == "composition-input-assessment" else {"unproved"}
    if composition_report.get("outcome") not in allowed_outcomes:
        raise VerificationError("composition report cannot assert a proved or invalid outcome")
    if composition_revalidation is not None:
        if not isinstance(composition_revalidation, dict):
            raise VerificationError("composition_revalidation must be a mapping of revalidator keyword arguments")
        try:
            if kind == "composition-input-assessment":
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

    if kind == "composition-input-assessment":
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
