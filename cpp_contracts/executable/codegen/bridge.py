"""Fail-closed preservation-to-codegen bridge, policy, and invalidation checks.

Connects source-to-compiler-IR preservation evidence (#15) with pinned dev/O3
optimization and x86-64/Linux machine-code generation evidence (#16), including
optional literal compilation certificates.

This module never fabricates a proof witness and never promotes incomplete,
conditional, or unsupported codegen evidence to a ``proved`` executable result.
"""

from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.backend import BackendConfig, backend_identity

from .actions import BackendError, _FORBIDDEN_VERDICT_FLAGS, sha256
from .certificate import require_current_certificate


BRIDGE_SCHEMA_VERSION = 1
BRIDGE_KIND = "preservation-to-codegen-bridge"
ALLOWED_BRIDGE_OUTCOMES = frozenset({"unproved", "unsupported", "tool-error"})

SUPPORTED_TRANSFORMATIONS = (
    {
        "id": "dev-preset-proved-whole-program-verdict",
        "preset": "dev",
        "whole_program": False,
        "fallback": False,
        "required_flags": ("--no-fallback",),
        "forbidden_flags": ("-O3", "--whole-program"),
        "description": "Pinned Rattle dev preset with proved whole-program verdict and whole-build fallback disabled",
    },
    {
        "id": "o3-whole-program-proved-verdict",
        "preset": "o3",
        "whole_program": True,
        "fallback": False,
        "required_flags": ("-O3", "--whole-program", "--no-fallback"),
        "forbidden_flags": (),
        "description": "Pinned Rattle O3 whole-program optimization preset with proved verdict and whole-build fallback disabled",
    },
    {
        "id": "verified-mir-and-theorem-layer-projection",
        "description": "Complete verified MIR framing, theorem layer projection, and Program.theorem both-kernel check",
    },
    {
        "id": "x86-64-linux-static-pie-elf64-emission",
        "description": "Page-aligned non-WX ELF64/x86-64 static PIE without interpreter or dynamic relocations",
    },
)

UNSUPPORTED_TRANSFORMATIONS = (
    {
        "id": "whole-build-unproved-fallback",
        "flags": ("--fallback",),
        "reason": "Whole-build fallback to unproved codegen cannot retain checked contract correspondence",
    },
    {
        "id": "unproved-or-axiom-bearing-verdict",
        "flags": ("--unproved", "--unproved-module", "--axiom", "--baseline"),
        "reason": "Unproved, baseline, or axiom-bearing verdict flags break checked soundness",
    },
    {
        "id": "sliced-trial-or-partial-verdict",
        "flags": ("--sliced", "--trial", "--only", "--image", "--mir"),
        "reason": "Sliced, trial, foreign-image, or MIR-only verdicts do not produce a closed checked executable",
    },
    {
        "id": "arbitrary-pass-or-flag-overrides",
        "flags": ("--opt-level", "--passes", "--pass", "-mllvm", "-O0", "-O1", "-O2", "-Os", "-Oz", "-Ofast"),
        "reason": "Arbitrary optimization pass overrides outside pinned dev/o3 presets are rejected",
    },
    {
        "id": "selected-foreign-or-inline-assembly-boundaries",
        "flags": (),
        "reason": "Selected foreign or assembly declarations in theorem layers cannot be discharged as proved scalar codegen",
    },
    {
        "id": "dynamic-elf-interpreter-relocations-or-wx-segments",
        "flags": (),
        "reason": "ELF interpreter (PT_INTERP), relocations (SHT_REL/RELA/RELR), writable+executable mappings, or executable GNU_STACK are unsupported",
    },
    {
        "id": "non-x86-64-linux-targets",
        "flags": (),
        "reason": "Targets outside the pinned x86-64/Linux static PIE backend are unsupported",
    },
)

TRUSTED_BACKEND_COMPONENTS = (
    "Clang/extraction and declared semantics",
    "pinned Rattle driver/frontend/backend implementation",
    "AnTT elaborator/kernels/native nat, list, char and string",
    "pinned x86-64 ISA and Linux syscall machine model (x86-model / X86User)",
    "ELF emitter, Linux kernel loader, and process entry assumptions",
    "Bazel action graph, filesystem publication and digest implementation",
)

BACKEND_ASSUMPTIONS = (
    "dev and o3 presets select pinned compiler policy with whole-build fallback disabled",
    "function-level generator declines remain possible; actual --notes replay diagnostics are retained separately",
    "pinned target is x86-64/Linux; artifact-specific backend refinement remains unproved",
)

CONDITIONAL_ASSUMPTIONS = (
    "dev and o3 presets select pinned compiler policy with whole-build fallback disabled (--no-fallback)",
    "function-level generator declines remain possible under pinned presets; actual --notes replay diagnostics are retained separately",
    "pinned target is x86-64/Linux static PIE (no dynamic interpreter, no relocations, non-executable stack, W^X segments)",
    "observable entry proof assumes explicit loader placement, stack translation, memory replies, and Linux exit_group syscall semantics",
    "artifact-specific build-theorem instantiation (Compiles/IsBuiltFrom) and ABI/link/runtime composition remain conditional on accepted compiler-model provenance",
)

REQUIRED_PENDING = (
    "checked source/AST-to-compiler-MIR composition",
    "inspectable build-theorem instantiation for emitted bytes",
    "nontrivial entry/process claim reaching the selected source target",
    "ABI/link/runtime/process composition",
    "accepted toolchain and dependency integration",
)

SHARED_BINDING_FIELDS = (
    "source_revision",
    "source_dirty",
    "target_id",
    "source_fingerprint",
    "dependency_fingerprint",
    "ir_fingerprint",
    "contract_fingerprint",
    "profile_id",
    "profile_input_fingerprint",
    "profile_definitions",
    "toolchain",
    "extractor",
)


def extract_optimization_flags(action, preset):
    """Extract and validate canonical optimization/policy flags for a pinned preset."""
    if type(preset) is not str or preset not in {"dev", "o3"}:
        raise BackendError("unsupported optimization preset: " + repr(preset))
    if not isinstance(action, dict):
        raise BackendError("verdict action must be a dictionary")
    arguments = action.get("arguments")
    if (not isinstance(arguments, list) or len(arguments) < 4
            or any(not isinstance(word, str) for word in arguments)
            or arguments[1] != "verdict"):
        raise BackendError("verdict action arguments are malformed")
    for word in arguments:
        if (word in _FORBIDDEN_VERDICT_FLAGS
                or any(word.startswith(flag + "=") for flag in _FORBIDDEN_VERDICT_FLAGS)
                or (word.startswith("-O") and word != "-O3")):
            raise BackendError("unsupported or forbidden optimization/verdict flag: " + word)
    for flag, expected in (
        ("-O3", preset == "o3"),
        ("--whole-program", preset == "o3"),
        ("--no-fallback", True),
    ):
        if arguments.count(flag) != int(expected):
            raise BackendError(f"verdict optimization flags do not match preset {preset}: {flag}")
    policy_flags = sorted(flag for flag in ("-O3", "--whole-program", "--no-fallback") if flag in arguments)
    return {
        "preset": preset,
        "whole_program": preset == "o3",
        "fallback": False,
        "passes": "pinned-rattle-" + preset + "-preset",
        "flags": policy_flags,
        "arguments_fingerprint": digest(arguments),
        "target_architecture": "x86_64-linux",
    }


def _verify_binding_fingerprint(binding, label):
    if not isinstance(binding, dict):
        raise BackendError(label + " binding must be a dictionary")
    if "fingerprint" in binding:
        if not isinstance(binding["fingerprint"], str) or not binding["fingerprint"]:
            raise BackendError(label + " binding has malformed fingerprint")
        expected = digest({key: value for key, value in binding.items() if key != "fingerprint"})
        if binding["fingerprint"] != expected:
            raise BackendError(label + " binding fingerprint does not match its fields")


def _is_sha256_hex(value):
    return type(value) is str and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def _check_elf_artifact(artifact, label):
    if not isinstance(artifact, dict) or not isinstance(artifact.get("file"), str) or not isinstance(artifact.get("sha256"), str):
        raise BackendError(label + " ELF artifact record is malformed")
    path = Path(artifact["file"])
    if not path.is_file():
        raise BackendError(label + " ELF artifact is missing: " + str(path))
    data = path.read_bytes()
    if len(data) < 4 or data[:4] != b"\x7fELF":
        raise BackendError(label + " artifact is not an ELF binary")
    actual_sha = sha256(path)
    if actual_sha != artifact["sha256"]:
        raise BackendError(label + " ELF bytes changed on disk")
    expected_size = artifact.get("size", artifact.get("bytes"))
    if expected_size is not None and (type(expected_size) is not int or len(data) != expected_size):
        raise BackendError(label + " ELF byte size differs from retained metadata")
    return {"file": str(path.resolve(strict=True)), "sha256": actual_sha, "size": len(data)}


def _check_tool_agreement(pres_tools, codegen_tools, preset):
    if not isinstance(pres_tools, dict) or not isinstance(codegen_tools, dict):
        raise BackendError("preservation and codegen tool identities are required")
    pres_rev = pres_tools.get("revision")
    cg_rev = codegen_tools.get("repository_revision")
    if not isinstance(pres_rev, str) or not pres_rev or pres_rev != cg_rev:
        raise BackendError(f"codegen {preset} repository revision disagrees with preservation tools")
    if codegen_tools.get("repository_dirty") is True:
        raise BackendError(f"codegen {preset} reports dirty proof tool repository")
    pres_lib = pres_tools.get("library")
    cg_lib = codegen_tools.get("antt_library")
    if not isinstance(pres_lib, dict) or not isinstance(cg_lib, dict) or pres_lib != cg_lib:
        raise BackendError(f"codegen {preset} AnTT library digests disagree with preservation tools")
    pres_bins = pres_tools.get("binaries")
    cg_bins = codegen_tools.get("binaries")
    if not isinstance(pres_bins, dict) or not isinstance(cg_bins, dict):
        raise BackendError(f"codegen {preset} or preservation tools lack binary identities")
    for pres_key, cg_key in (("antt", "antt"), ("antt_core", "antt-core")):
        p_bin = pres_bins.get(pres_key)
        c_bin = cg_bins.get(cg_key)
        if not isinstance(p_bin, dict) or not isinstance(c_bin, dict):
            raise BackendError(f"missing {cg_key} binary identity in preservation or codegen {preset}")
        if p_bin.get("sha256") != c_bin.get("sha256") or p_bin.get("file") != c_bin.get("file"):
            raise BackendError(f"codegen {preset} {cg_key} binary disagrees with preservation tools")
        if sha256(c_bin["file"]) != c_bin["sha256"]:
            raise BackendError(f"retained {cg_key} binary changed on disk")
    rattle_bin = cg_bins.get("rattle")
    if not isinstance(rattle_bin, dict) or not isinstance(rattle_bin.get("file"), str) or not isinstance(rattle_bin.get("sha256"), str):
        raise BackendError(f"codegen {preset} lacks pinned Rattle compiler binary identity")
    if sha256(rattle_bin["file"]) != rattle_bin["sha256"]:
        raise BackendError(f"codegen {preset} pinned Rattle compiler binary changed on disk")
    expected_backend = backend_identity(BackendConfig(preset=preset, whole_program=preset == "o3", fallback=False))
    cg_backend = codegen_tools.get("backend")
    if not isinstance(cg_backend, dict):
        raise BackendError(f"codegen {preset} lacks backend policy identity")
    if (cg_backend.get("preset") != preset
            or cg_backend.get("whole_program") is not (preset == "o3")
            or cg_backend.get("fallback") is not False):
        raise BackendError(f"codegen {preset} backend policy violates pinned preset constraints")
    if "protocol_version" in cg_backend and cg_backend != expected_backend:
        raise BackendError(f"codegen {preset} backend policy identity disagrees with canonical BackendConfig")
    return {
        "repository_revision": cg_rev,
        "rust_toolchain": codegen_tools.get("rust_toolchain"),
        "rattle_sha256": rattle_bin["sha256"],
        "antt_sha256": cg_bins["antt"]["sha256"],
        "antt_core_sha256": cg_bins["antt-core"]["sha256"],
        "bazel_sha256": cg_bins["bazel"]["sha256"] if isinstance(cg_bins.get("bazel"), dict) else None,
        "backend_rules_fingerprint": digest(codegen_tools.get("backend_rules", {})),
        "antt_library_fingerprint": digest(cg_lib),
    }


def _validate_preservation_target(preservation_report, *, profile_id, target_id):
    if (not isinstance(preservation_report, dict)
            or preservation_report.get("kind") != "preservation-development-assessment"
            or preservation_report.get("schema_version") != 1):
        raise BackendError("preservation evidence must be a schema_version 1 preservation-development-assessment")
    if preservation_report.get("outcome") not in {"unproved", "tool-error"}:
        raise BackendError("preservation report cannot claim a proved or invalid outcome")
    profiles = preservation_report.get("profiles")
    if not isinstance(profiles, list) or not profiles:
        raise BackendError("preservation report lacks profiles")
    matched_profiles = [p for p in profiles if isinstance(p, dict) and p.get("id") == profile_id]
    if len(matched_profiles) != 1:
        raise BackendError(f"preservation report lacks unique profile {profile_id}")
    profile = matched_profiles[0]
    if profile.get("status") == "unexamined":
        raise BackendError(f"preservation profile {profile_id} was not examined")
    matched_funcs = [f for f in profile.get("functions", []) if isinstance(f, dict) and f.get("target_id") == target_id]
    if len(matched_funcs) != 1:
        raise BackendError(f"preservation report lacks unique target {target_id} in profile {profile_id}")
    func = matched_funcs[0]
    if func.get("outcome") not in ALLOWED_BRIDGE_OUTCOMES:
        raise BackendError("preservation function cannot claim a proved or invalid outcome")
    binding = func.get("binding")
    if not isinstance(binding, dict) or not isinstance(binding.get("verification"), dict):
        raise BackendError("preservation function lacks verification binding")
    verification = binding["verification"]
    _verify_binding_fingerprint(verification, "preservation")
    for field in SHARED_BINDING_FIELDS:
        if field not in verification:
            raise BackendError("preservation verification binding missing field: " + field)
    if verification["profile_id"] != profile_id or verification["target_id"] != target_id:
        raise BackendError("preservation binding profile/target differs from requested target")
    if not isinstance(binding.get("ast_observations"), str) or not binding["ast_observations"]:
        raise BackendError("preservation binding lacks AST observation digest")
    relations = func.get("relations", [])
    if not isinstance(relations, list):
        raise BackendError("preservation function relations must be a list")
    relation_statuses = []
    for relation in relations:
        if not isinstance(relation, dict) or relation.get("status") not in {"checked", "unproved", "tool-error"}:
            raise BackendError("preservation relation has invalid or promoted status")
        relation_statuses.append({"context": relation.get("context"), "status": relation["status"]})
        if "generated_inputs" in relation and "project" in relation:
            proj = Path(relation["project"])
            if proj.is_symlink() or not proj.is_dir():
                raise BackendError("preservation relation project is missing or indirect")
            for rel_path, expected_hash in relation["generated_inputs"].items():
                file_path = proj / rel_path
                if file_path.is_symlink() or not file_path.is_file() or sha256(file_path) != expected_hash:
                    raise BackendError("preservation relation generated input changed: " + rel_path)
        for check in relation.get("checks", {}).values():
            if not isinstance(check, dict):
                raise BackendError("malformed preservation relation check")
            if "log" in check and "log_sha256" in check and sha256(check["log"]) != check["log_sha256"]:
                raise BackendError("preservation relation log changed")
            if check.get("status") == "checked" and (type(check.get("exit_code")) is not int or check["exit_code"] != 0):
                raise BackendError("preservation relation check status contradicts exit code")
    return {
        "outcome": preservation_report["outcome"],
        "function_outcome": func["outcome"],
        "semantics": preservation_report.get("semantics"),
        "inputs_fingerprint": preservation_report.get("inputs_fingerprint"),
        "ast_observations": binding["ast_observations"],
        "verification_binding": verification,
        "tools": preservation_report.get("tools"),
        "relation_statuses": relation_statuses,
        "trusted_bridges": list(preservation_report.get("trusted_bridges", ())),
        "external_assumptions": list(preservation_report.get("external_assumptions", ())),
    }


def _check_shared_binding(pres_binding, codegen_binding, label):
    _verify_binding_fingerprint(codegen_binding, label)
    for field in SHARED_BINDING_FIELDS:
        if pres_binding.get(field) != codegen_binding.get(field):
            raise BackendError(f"{label} source binding disagrees with preservation on {field}")
    for optional in ("contract", "type_contracts"):
        if optional in pres_binding and optional in codegen_binding:
            if pres_binding[optional] != codegen_binding[optional]:
                raise BackendError(f"{label} source binding disagrees with preservation on {optional}")


def _normalize_certificates(certificates):
    if certificates is None:
        return None, {}
    if not isinstance(certificates, dict):
        raise BackendError("certificates must be a compilation certificate dict or preset-keyed mapping")
    if certificates.get("kind") == "literal-artifact-compilation-certificate":
        require_current_certificate(certificates)
        return certificates, {}
    by_preset = {}
    for preset, cert in certificates.items():
        if preset not in {"dev", "o3"}:
            raise BackendError("unsupported certificate preset key: " + repr(preset))
        require_current_certificate(cert)
        by_preset[preset] = cert
    return None, by_preset


def connect_preservation_to_codegen(
    preservation_report,
    codegen_report,
    *,
    profile_id,
    target_id,
    certificates=None,
    expected_presets=("dev", "o3"),
):
    """Bind source-to-IR preservation evidence to dev/O3 optimization & codegen evidence.

    Checks exact agreement across target ID, profile, source/contract/IR/MIR
    fingerprints, compiler/backend versions, optimization preset/flags, and
    generated ELF digests. Fails closed on any mismatch, tampering, forbidden
    transformation, or promoted ``proved`` outcome.
    """
    from .check import require_current_artifacts

    expected_presets = _validate_bridge_request(codegen_report, profile_id, target_id, expected_presets)
    require_current_artifacts(codegen_report)
    return _build_bridge(preservation_report, codegen_report, profile_id=profile_id, target_id=target_id,
                         certificates=certificates, expected_presets=expected_presets)


def _assessment_bridges(preservation_report, codegen_report, *, antt_root):
    """Stage bridges for one fresh assessment between two artifact checks."""
    from .check import require_current_artifacts

    require_current_artifacts(codegen_report, antt_root=antt_root)
    if not codegen_report["configurations"]:
        return []
    bridges = []
    for profile in codegen_report["configurations"][0]["profiles"]:
        if profile["status"] == "unexamined":
            continue
        for function in profile["functions"]:
            profile_id, target_id = profile["id"], function["target_id"]
            presets = _validate_bridge_request(codegen_report, profile_id, target_id, ("dev", "o3"))
            bridges.append(_build_bridge(preservation_report, codegen_report, profile_id=profile_id,
                                         target_id=target_id, certificates=None, expected_presets=presets))
    if bridges:
        # Derive the pinned AnTT root as a standalone consumer would. Check the
        # staged fingerprints too, without attaching anything on failure.
        require_current_artifacts({**codegen_report, "preservation_bridges": bridges})
    return bridges


def _validate_bridge_request(codegen_report, profile_id, target_id, expected_presets):
    if not isinstance(profile_id, str) or not profile_id:
        raise BackendError("explicit non-empty profile_id is required")
    if not isinstance(target_id, str) or not target_id:
        raise BackendError("explicit non-empty target_id is required")
    expected_presets = tuple(expected_presets)
    if not expected_presets or len(set(expected_presets)) != len(expected_presets) or not set(expected_presets) <= {"dev", "o3"}:
        raise BackendError("expected_presets must be a non-empty unique subset of ('dev', 'o3')")
    if not isinstance(codegen_report, dict):
        raise BackendError("codegen report must be a dictionary")
    return expected_presets


def _build_bridge(preservation_report, codegen_report, *, profile_id, target_id, certificates, expected_presets):
    from .check import implementation_identity

    pres = _validate_preservation_target(preservation_report, profile_id=profile_id, target_id=target_id)
    single_cert, certs_by_preset = _normalize_certificates(certificates)

    source_pres_meta = codegen_report.get("source_preservation")
    ir_file_hashes = set()
    contract_file_hashes = set()
    if isinstance(source_pres_meta, dict):
        if source_pres_meta.get("outcome") not in {"unproved", "tool-error"}:
            raise BackendError("codegen source_preservation metadata cannot claim proved or invalid outcome")
        if source_pres_meta.get("outcome") != pres["outcome"]:
            raise BackendError("codegen source_preservation outcome disagrees with preservation report")
        if ("inputs_fingerprint" in source_pres_meta
                and source_pres_meta["inputs_fingerprint"] != pres["inputs_fingerprint"]):
            raise BackendError("codegen source_preservation inputs_fingerprint disagrees with preservation report")
        if "input_ir_sha256" in source_pres_meta:
            ir_file_hashes.add(source_pres_meta["input_ir_sha256"])
        if "input_contracts_sha256" in source_pres_meta:
            contract_file_hashes.add(source_pres_meta["input_contracts_sha256"])

    configurations = codegen_report.get("configurations")
    if not isinstance(configurations, list) or not configurations:
        raise BackendError("codegen report lacks backend configurations")

    presets = {}
    unsupported_observed = []
    has_tool_error = (pres["outcome"] == "tool-error"
                      or pres["function_outcome"] == "tool-error"
                      or codegen_report.get("outcome") == "tool-error"
                      or any(r["status"] == "tool-error" for r in pres["relation_statuses"]))
    has_unsupported = pres["function_outcome"] == "unsupported"
    if has_unsupported:
        unsupported_observed.append({
            "stage": "preservation",
            "preset": None,
            "reason": "source-to-IR preservation reported unsupported target construct",
        })

    mir_mains = set()
    tool_revisions = set()
    rattle_hashes = set()

    for configuration in configurations:
        preset = configuration.get("preset")
        if preset not in {"dev", "o3"} or preset in presets:
            raise BackendError("invalid or duplicate backend preset in codegen report: " + repr(preset))
        if configuration.get("outcome", "unproved") not in {"unproved", "tool-error"}:
            raise BackendError(f"codegen {preset} configuration cannot claim a proved or invalid outcome")
        if configuration.get("outcome") == "tool-error":
            has_tool_error = True
        tool_versions = _check_tool_agreement(pres["tools"], configuration.get("tools"), preset)
        tool_revisions.add(tool_versions["repository_revision"])
        rattle_hashes.add(tool_versions["rattle_sha256"])

        if "input_ir_sha256" in configuration:
            ir_file_hashes.add(configuration["input_ir_sha256"])
        if "input_contracts_sha256" in configuration:
            contract_file_hashes.add(configuration["input_contracts_sha256"])

        matched_profiles = [p for p in configuration.get("profiles", []) if isinstance(p, dict) and p.get("id") == profile_id]
        if len(matched_profiles) != 1 or matched_profiles[0].get("status") == "unexamined":
            raise BackendError(f"codegen {preset} did not examine selected profile {profile_id}")
        matched_funcs = [f for f in matched_profiles[0].get("functions", []) if isinstance(f, dict) and f.get("target_id") == target_id]
        if len(matched_funcs) != 1:
            raise BackendError(f"codegen {preset} lacks unique target {target_id}")
        func = matched_funcs[0]
        if func.get("outcome") not in ALLOWED_BRIDGE_OUTCOMES:
            raise BackendError(f"codegen {preset} function cannot claim a proved or invalid outcome")
        _check_shared_binding(pres["verification_binding"], func.get("source_binding"), f"codegen-{preset}")

        source_outcome = func.get("source_outcome")
        if source_outcome == "unsupported" or func["outcome"] == "unsupported":
            has_unsupported = True
            unsupported_observed.append({
                "stage": "codegen-source",
                "preset": preset,
                "reason": func.get("reason", "unsupported source/codegen construct"),
            })
        if source_outcome == "tool-error" or func["outcome"] == "tool-error":
            has_tool_error = True

        backend = func.get("backend")
        if source_outcome in {"proved", "conditional"} and not isinstance(backend, dict):
            raise BackendError(f"codegen {preset} proved source function lacks backend capture")

        opt_flags = None
        compiler_version = None
        elf_checked = None
        mir_summary = None
        theorem_sha = None
        program_summary = None
        observation_summary = None
        notes_summary = None
        cert_summary = None

        if isinstance(backend, dict):
            if backend.get("outcome", "unproved") not in ALLOWED_BRIDGE_OUTCOMES:
                raise BackendError(f"codegen {preset} backend record cannot claim a proved or invalid outcome")
            if backend.get("outcome") == "tool-error":
                has_tool_error = True
            if backend.get("outcome") == "unsupported":
                has_unsupported = True
                unsupported_observed.append({
                    "stage": "codegen-backend",
                    "preset": preset,
                    "reason": backend.get("reason", "unsupported backend transformation"),
                })

            if "action" in backend:
                opt_flags = extract_optimization_flags(backend["action"], preset)
                if "optimization_flags" in backend and backend["optimization_flags"] != opt_flags:
                    raise BackendError(f"codegen {preset} retained optimization_flags differ from verdict action")

            if "compiler" in backend:
                if backend["compiler"]["sha256"] != tool_versions["rattle_sha256"]:
                    raise BackendError(f"codegen {preset} verdict compiler disagrees with pinned Rattle binary")
                if sha256(backend["compiler"]["file"]) != backend["compiler"]["sha256"]:
                    raise BackendError(f"codegen {preset} compiler binary changed on disk")

            artifacts = backend.get("artifacts", {})
            if isinstance(artifacts, dict):
                if "checked" in artifacts:
                    elf_checked = _check_elf_artifact(artifacts["checked"], f"codegen-{preset}-checked")
                if "checked.verdict" in artifacts:
                    verdict_elf = _check_elf_artifact(artifacts["checked.verdict"], f"codegen-{preset}-verdict")
                    if elf_checked is not None and verdict_elf["sha256"] != elf_checked["sha256"]:
                        raise BackendError(f"codegen {preset} checked.verdict differs from checked ELF")
                    if elf_checked is None:
                        elf_checked = verdict_elf
                if "noted_executable" in artifacts:
                    _check_elf_artifact(artifacts["noted_executable"], f"codegen-{preset}-noted")
                if "checked.theorem" in artifacts:
                    theorem_sha = artifacts["checked.theorem"]["sha256"]
                if "verified_mir" in artifacts:
                    mir = artifacts["verified_mir"]
                    layer_match = mir.get("layer_match")
                    if not isinstance(layer_match, dict) or not layer_match.get("theorems"):
                        raise BackendError(f"codegen {preset} verified_mir lacks theorem layer match")
                    if layer_match.get("mir_sha256") != mir.get("sha256"):
                        raise BackendError(f"codegen {preset} verified_mir digest disagrees with layer_match")
                    compilers = {t.get("compiler") for t in layer_match["theorems"]}
                    if len(compilers) != 1 or not isinstance(next(iter(compilers)), str) or not next(iter(compilers)):
                        raise BackendError(f"codegen {preset} theorem layers lack unique compiler version")
                    compiler_version = next(iter(compilers))
                    if "compiler_version" in backend and backend["compiler_version"] != compiler_version:
                        raise BackendError(f"codegen {preset} retained compiler_version differs from theorem layers")
                    if theorem_sha is not None and layer_match["theorems"][-1]["sha256"] != theorem_sha:
                        raise BackendError(f"codegen {preset} checked.theorem disagrees with MIR theorem layer")
                    mir_mains.add(mir.get("main"))
                    mir_summary = {
                        "file": mir["file"],
                        "sha256": mir["sha256"],
                        "main": mir["main"],
                        "max_type_depth": mir.get("max_type_depth"),
                        "layer_count": len(layer_match.get("ordered_layers", [])),
                        "theorem_sha256": layer_match["theorems"][-1]["sha256"],
                    }

            if "backend_notes" in backend:
                notes = backend["backend_notes"]
                notes_summary = {
                    "status": notes.get("status"),
                    "diagnostic_count": notes.get("diagnostic_count", 0),
                    "matches_checked_executable": notes.get("matches_checked_executable"),
                    "log_sha256": notes.get("log_sha256"),
                }
                if notes.get("diagnostic_count", 0) > 0:
                    unsupported_observed.append({
                        "stage": "codegen-notes",
                        "preset": preset,
                        "reason": f"backend --notes replay reported {notes['diagnostic_count']} generator diagnostic(s)",
                    })
                if notes.get("matches_checked_executable") is False:
                    unsupported_observed.append({
                        "stage": "codegen-notes",
                        "preset": preset,
                        "reason": "backend --notes replay executable differs from published checked executable",
                    })

            if isinstance(backend.get("program"), dict):
                prog = backend["program"]
                prog_res = prog.get("result")
                if not isinstance(prog_res, dict) or prog_res.get("outcome") != "unproved":
                    raise BackendError(f"codegen {preset} Program check cannot claim a proved or invalid outcome")
                if (type(prog_res.get("kernel_exit")) is not int
                        or prog_res["kernel_exit"] != 0
                        or prog_res.get("global_rejection") is not False):
                    raise BackendError(
                        f"codegen {preset} Program check must exit 0 cleanly without global axiom rejection"
                    )
                iso_fp = None
                if "constructive_isolation" in prog and prog["constructive_isolation"] is not None:
                    isolation = prog["constructive_isolation"]
                    if not isinstance(isolation, dict) or not _is_sha256_hex(isolation.get("isolation_fingerprint")):
                        raise BackendError(
                            f"codegen {preset} Program constructive_isolation lacks a valid 64-hex isolation_fingerprint"
                        )
                    iso_fp = isolation["isolation_fingerprint"]
                program_summary = {
                    "reused_from": prog.get("reused_from"),
                    "kernel_exit": prog_res["kernel_exit"],
                    "global_rejection": prog_res["global_rejection"],
                    "checked_items": prog_res.get("checked_items"),
                    "inputs_fingerprint": digest(prog.get("inputs", {})),
                    "raw_log_sha256": prog_res.get("raw_log_sha256"),
                    "constructive_isolation_fingerprint": iso_fp,
                }

            if isinstance(backend.get("observation"), dict):
                obs = backend["observation"]
                if obs.get("outcome") not in {"unproved", "unsupported"}:
                    raise BackendError(f"codegen {preset} entry observation cannot claim a proved or invalid outcome")
                if obs["outcome"] == "unsupported":
                    has_unsupported = True
                    unsupported_observed.append({
                        "stage": "codegen-observation",
                        "preset": preset,
                        "reason": obs.get("reason", "unsupported entry observation"),
                    })
                elif elf_checked is not None and obs.get("elf_sha256") != elf_checked["sha256"]:
                    raise BackendError(f"codegen {preset} observation ELF digest differs from checked executable")
                observation_summary = {
                    "outcome": obs["outcome"],
                    "elf_sha256": obs.get("elf_sha256"),
                    "model_digest": obs.get("model_digest"),
                    "checks": {name: {"status": c.get("status"), "exit_code": c.get("exit_code")}
                               for name, c in obs.get("checks", {}).items() if isinstance(c, dict)},
                }

            cert = certs_by_preset.get(preset)
            if cert is not None:
                cert_elf = _check_elf_artifact(cert["artifacts"]["elf"], f"certificate-{preset}-elf")
                if elf_checked is None or cert_elf["sha256"] != elf_checked["sha256"]:
                    raise BackendError(f"compilation certificate ELF disagrees with codegen {preset} checked ELF")
                cert_mir = cert["artifacts"]["mir"]
                if mir_summary is not None and cert_mir["sha256"] != mir_summary["sha256"]:
                    raise BackendError(f"compilation certificate MIR disagrees with codegen {preset} verified_mir")
                if "tools" in cert and "antt-core" in cert["tools"].get("binaries", {}):
                    if cert["tools"]["binaries"]["antt-core"]["sha256"] != tool_versions["antt_core_sha256"]:
                        raise BackendError(f"compilation certificate antt-core binary disagrees with codegen {preset}")
                if any(c.get("status") == "tool-error" for c in cert.get("checks", {}).values() if isinstance(c, dict)):
                    has_tool_error = True
                cert_summary = {
                    "outcome": cert["outcome"],
                    "elf_sha256": cert_elf["sha256"],
                    "mir_sha256": cert_mir["sha256"],
                    "model_inputs_fingerprint": digest(cert.get("model_inputs", {})),
                    "checks": {name: {"status": c.get("status"), "exit_code": c.get("exit_code")}
                               for name, c in cert.get("checks", {}).items() if isinstance(c, dict)},
                }

        preset_axes = {
            "optimization_preset": preset,
            "optimization_flags": digest(opt_flags) if opt_flags is not None else None,
            "backend_policy": digest(configuration["tools"]["backend"]),
            "compiler_version": compiler_version,
            "compiler_binary_sha256": tool_versions["rattle_sha256"],
            "tool_binaries": digest(configuration["tools"]["binaries"]),
            "backend_rules": tool_versions["backend_rules_fingerprint"],
            "backend_inputs": digest(backend.get("backend_inputs")) if isinstance(backend, dict) and "backend_inputs" in backend else None,
            "generated_inputs": digest(backend.get("generated_inputs")) if isinstance(backend, dict) and "generated_inputs" in backend else None,
            "mir_digest": mir_summary["sha256"] if mir_summary is not None else None,
            "theorem_digest": theorem_sha,
            "elf_digest": elf_checked["sha256"] if elf_checked is not None else None,
            "program_evidence": digest(program_summary) if program_summary is not None else None,
            "observation_evidence": digest(observation_summary) if observation_summary is not None else None,
            "certificate_evidence": digest(cert_summary) if cert_summary is not None else None,
            "entry_config": digest(codegen_report.get("entry")),
        }

        presets[preset] = {
            "preset": preset,
            "source_outcome": source_outcome,
            "outcome": func["outcome"],
            "optimization_flags": opt_flags,
            "optimization_policy": {**configuration["tools"]["backend"], "target_architecture": "x86_64-linux"},
            "compiler_version": compiler_version,
            "tool_versions": tool_versions,
            "checked_elf": elf_checked,
            "verified_mir": mir_summary,
            "theorem_sha256": theorem_sha,
            "backend_notes": notes_summary,
            "program": program_summary,
            "observation": observation_summary,
            "certificate": cert_summary,
            "axes": preset_axes,
        }

    if not set(expected_presets) <= set(presets):
        missing = sorted(set(expected_presets) - set(presets))
        raise BackendError("codegen report missing expected preset(s): " + ", ".join(missing))
    if len(ir_file_hashes) > 1 or len(contract_file_hashes) > 1:
        raise BackendError("source IR or contract file digests differ across preservation and codegen boundaries")
    if len(tool_revisions) > 1 or len(rattle_hashes) > 1:
        raise BackendError("compiler or proof tool versions differ across codegen presets")
    if len(mir_mains) > 1:
        raise BackendError("verified MIR main entry ID differs across codegen presets")

    if single_cert is not None:
        cert_elf = _check_elf_artifact(single_cert["artifacts"]["elf"], "certificate-elf")
        cert_mir = single_cert["artifacts"]["mir"]
        matched_presets = [
            name for name, info in presets.items()
            if info["checked_elf"] is not None and info["checked_elf"]["sha256"] == cert_elf["sha256"]
        ]
        if not matched_presets:
            raise BackendError("compilation certificate ELF does not match any codegen preset")
        for name in matched_presets:
            info = presets[name]
            if info["verified_mir"] is not None and info["verified_mir"]["sha256"] != cert_mir["sha256"]:
                raise BackendError(f"compilation certificate MIR disagrees with codegen {name} verified_mir")
            if "tools" in single_cert and "antt-core" in single_cert["tools"].get("binaries", {}):
                if single_cert["tools"]["binaries"]["antt-core"]["sha256"] != info["tool_versions"]["antt_core_sha256"]:
                    raise BackendError(f"compilation certificate antt-core binary disagrees with codegen {name}")
            if any(c.get("status") == "tool-error" for c in single_cert.get("checks", {}).values() if isinstance(c, dict)):
                has_tool_error = True
            cert_summary = {
                "outcome": single_cert["outcome"],
                "elf_sha256": cert_elf["sha256"],
                "mir_sha256": cert_mir["sha256"],
                "model_inputs_fingerprint": digest(single_cert.get("model_inputs", {})),
                "checks": {k: {"status": c.get("status"), "exit_code": c.get("exit_code")}
                           for k, c in single_cert.get("checks", {}).items() if isinstance(c, dict)},
            }
            info["certificate"] = cert_summary
            info["axes"]["certificate_evidence"] = digest(cert_summary)

    overall_outcome = "tool-error" if has_tool_error else "unsupported" if has_unsupported else "unproved"
    correspondence_status = "tool-error" if has_tool_error else "unsupported" if has_unsupported else "bound"

    top_axes = {
        "preservation.target_id": target_id,
        "preservation.profile_id": profile_id,
        "preservation.source_fingerprint": pres["verification_binding"]["source_fingerprint"],
        "preservation.dependency_fingerprint": pres["verification_binding"]["dependency_fingerprint"],
        "preservation.contract_fingerprint": pres["verification_binding"]["contract_fingerprint"],
        "preservation.ir_fingerprint": pres["verification_binding"]["ir_fingerprint"],
        "preservation.profile_input_fingerprint": pres["verification_binding"]["profile_input_fingerprint"],
        "preservation.inputs_fingerprint": pres["inputs_fingerprint"],
        "preservation.ast_observations": pres["ast_observations"],
        "preservation.input_ir_sha256": next(iter(ir_file_hashes)) if ir_file_hashes else None,
        "preservation.input_contracts_sha256": next(iter(contract_file_hashes)) if contract_file_hashes else None,
    }
    for preset_name in sorted(presets):
        for axis_name, axis_value in presets[preset_name]["axes"].items():
            top_axes[f"{preset_name}.{axis_name}"] = axis_value

    body = {
        "schema_version": BRIDGE_SCHEMA_VERSION,
        "kind": BRIDGE_KIND,
        "outcome": overall_outcome,
        "correspondence_status": correspondence_status,
        "profile_id": profile_id,
        "target_id": target_id,
        "expected_presets": list(expected_presets),
        "preservation": {
            "outcome": pres["outcome"],
            "function_outcome": pres["function_outcome"],
            "semantics": pres["semantics"],
            "inputs_fingerprint": pres["inputs_fingerprint"],
            "ast_observations": pres["ast_observations"],
            "source_fingerprint": pres["verification_binding"]["source_fingerprint"],
            "contract_fingerprint": pres["verification_binding"]["contract_fingerprint"],
            "ir_fingerprint": pres["verification_binding"]["ir_fingerprint"],
            "profile_input_fingerprint": pres["verification_binding"]["profile_input_fingerprint"],
            "source_revision": pres["verification_binding"]["source_revision"],
            "source_dirty": pres["verification_binding"]["source_dirty"],
            "relations": pres["relation_statuses"],
        },
        "presets": presets,
        "supported_transformations": [dict(item) for item in SUPPORTED_TRANSFORMATIONS],
        "unsupported_transformations": [dict(item) for item in UNSUPPORTED_TRANSFORMATIONS],
        "unsupported_observed": unsupported_observed,
        "trusted_backend_components": list(TRUSTED_BACKEND_COMPONENTS),
        "conditional_assumptions": list(CONDITIONAL_ASSUMPTIONS),
        "required_pending": list(REQUIRED_PENDING),
        "implementation": implementation_identity(),
        "axes": top_axes,
    }
    return {**body, "bridge_fingerprint": digest(body)}


def invalidation_axes(previous_bridge, current_bridge):
    """Return sorted invalidation axes that changed between two bridge reports."""
    if (not isinstance(previous_bridge, dict) or not isinstance(current_bridge, dict)
            or not isinstance(previous_bridge.get("axes"), dict)
            or not isinstance(current_bridge.get("axes"), dict)):
        raise BackendError("invalidation_axes requires two bridge reports with axes maps")
    prev_axes = previous_bridge["axes"]
    curr_axes = current_bridge["axes"]
    changed = [key for key in sorted(set(prev_axes) | set(curr_axes))
               if prev_axes.get(key) != curr_axes.get(key)]
    if previous_bridge.get("implementation") != current_bridge.get("implementation"):
        changed.append("codegen.implementation")
    return sorted(set(changed))


def require_current_bridge(
    bridge_report,
    preservation_report,
    codegen_report,
    *,
    certificates=None,
    expected_presets=None,
):
    """Fail-closed re-verification of a retained preservation-to-codegen bridge."""
    if (not isinstance(bridge_report, dict)
            or bridge_report.get("kind") != BRIDGE_KIND
            or bridge_report.get("schema_version") != BRIDGE_SCHEMA_VERSION):
        raise BackendError("not a schema_version 1 preservation-to-codegen-bridge report")
    if bridge_report.get("outcome") not in ALLOWED_BRIDGE_OUTCOMES:
        raise BackendError("preservation-to-codegen bridge cannot claim a proved or invalid outcome")
    expected_fp = digest({key: value for key, value in bridge_report.items() if key != "bridge_fingerprint"})
    if bridge_report.get("bridge_fingerprint") != expected_fp:
        raise BackendError("preservation-to-codegen bridge fingerprint does not match its fields")
    presets_to_check = expected_presets if expected_presets is not None else tuple(bridge_report.get("expected_presets", ("dev", "o3")))
    recomputed = connect_preservation_to_codegen(
        preservation_report,
        codegen_report,
        profile_id=bridge_report["profile_id"],
        target_id=bridge_report["target_id"],
        certificates=certificates,
        expected_presets=presets_to_check,
    )
    changed = invalidation_axes(bridge_report, recomputed)
    if changed or recomputed["bridge_fingerprint"] != bridge_report["bridge_fingerprint"]:
        detail = ", ".join(changed) if changed else "bridge fingerprint changed"
        raise BackendError("preservation-to-codegen bridge invalidated: " + detail)
    return True
