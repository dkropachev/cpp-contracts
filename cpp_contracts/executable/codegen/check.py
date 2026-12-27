"""Development capture; successful commands never imply executable assurance."""

import json
from dataclasses import replace
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import file_hash, invoke, snapshot
from cpp_contracts.verification.backend import BackendConfig, backend_identity, validate_verdict_action_graph

from .bridge import (
    BACKEND_ASSUMPTIONS, CONDITIONAL_ASSUMPTIONS, REQUIRED_PENDING,
    SUPPORTED_TRANSFORMATIONS, TRUSTED_BACKEND_COMPONENTS, UNSUPPORTED_TRANSFORMATIONS,
    connect_preservation_to_codegen, extract_optimization_flags,
)
from .observation import check_observation, require_current_observation
from .theorem import verdict_mir
from .program import check_program, require_current_program
from .actions import (BackendError, action_graph, input_snapshot,
                      mir_arguments, notes_arguments, sha256, verdict_action)


_NOTES_ATTRIBUTION = "separate --notes replay invocation; diagnostics absent from the original build are not attributed to it"
_MAX_NOTE_LINES = 64


def implementation_identity():
    files = {path.name: sha256(path) for path in sorted(Path(__file__).parent.glob("*.py"))}
    for proof in sorted((Path(__file__).parent / "proofs").glob("*.antt")):
        files["proofs/" + proof.name] = sha256(proof)
    files["../encoding.py"] = sha256(Path(__file__).parents[1] / "encoding.py")
    files["../constructive_logic.py"] = sha256(Path(__file__).parents[1] / "constructive_logic.py")
    files["../../verification/backend.py"] = sha256(Path(__file__).parents[2] / "verification/backend.py")
    files["../../verification/check.py"] = sha256(Path(__file__).parents[2] / "verification/check.py")
    documentation = Path(__file__).resolve().parents[3] / "docs/executable/codegen/README.md"
    files["specification"] = sha256(documentation) if documentation.is_file() else "not-packaged"
    return {"files": files, "fingerprint": digest(files)}


def _notes_summary(notes_check, artifacts):
    log_path = Path(notes_check["log"])
    lines = [line for line in log_path.read_text(errors="replace").splitlines() if line.strip()]
    noted = artifacts.get("noted_executable")
    checked = artifacts.get("checked")
    matches = None
    if noted is not None and checked is not None:
        matches = noted["sha256"] == checked["sha256"]
    return {
        "status": notes_check["status"],
        "log": str(log_path),
        "log_sha256": sha256(log_path),
        "diagnostic_count": len(lines),
        "diagnostics": lines[:_MAX_NOTE_LINES],
        "truncated": len(lines) > _MAX_NOTE_LINES,
        "matches_checked_executable": matches,
        "attribution": _NOTES_ATTRIBUTION,
    }


def _bazel(tools, project):
    return [tools.bazel, "--batch", "--ignore_all_rc_files",
            "--output_user_root=" + str(project / "bazel-output")]


def _execution_root_arguments(tools, project):
    # Bazel 9 rejects its repository contents cache inside the workspace.
    return _bazel(tools, project) + ["info", "--repo_contents_cache=", "execution_root"]


def _collect(project, tools, directory, *, dev=None):
    directory.mkdir()
    before = snapshot(project)
    checks = {}
    checks["execution_root"] = invoke(_execution_root_arguments(tools, project), project,
        directory / "execution-root.log", timeout=tools.timeout)
    if any(value["status"] != "checked" for value in checks.values()):
        return {"outcome": "unproved", "checks": checks, "reason": "backend action capture failed"}
    roots = [Path(line.strip()) for line in (directory / "execution-root.log").read_text().splitlines()
             if line.strip().startswith("/") and Path(line.strip()).is_dir()]
    if len(roots) != 1:
        raise BackendError("Bazel did not identify exactly one execution root")
    root = roots[0].resolve(strict=True)
    graph = project / "rattle-actions.json"
    graph_hash = sha256(graph)
    parsed_graph = action_graph(graph.read_text())
    action = verdict_action(parsed_graph)
    inputs = input_snapshot(root, action)
    executable = (root / action["arguments"][0]).resolve(strict=True)
    compiler = {"file": str(executable), "sha256": sha256(executable)}
    output = directory / "verified.mir"
    checks["verified_mir_capture"] = invoke(mir_arguments(action, output), root,
        directory / "mir.log", timeout=tools.timeout, environment=action["environment"])
    artifacts = {"action_graph": {"file": str(graph), "sha256": graph_hash, "size": graph.stat().st_size}}
    if checks["verified_mir_capture"]["status"] == "checked":
        if not output.is_file() or output.is_symlink() or output.stat().st_size == 0:
            raise BackendError("successful MIR verdict produced no fresh output")
        artifacts["verified_mir"] = {"file": str(output), **verdict_mir(output, root, action)}
    noted = directory / "noted.elf"
    checks["backend_notes_capture"] = invoke(notes_arguments(action, noted), root,
        directory / "backend-notes.log", timeout=tools.timeout, environment=action["environment"])
    if checks["backend_notes_capture"]["status"] == "checked":
        if not noted.is_file() or noted.is_symlink() or noted.stat().st_size == 0:
            raise BackendError("successful noted verdict produced no fresh executable")
        with noted.open("rb") as stream:
            if stream.read(4) != b"\x7fELF":
                raise BackendError("noted verdict output is not ELF")
        artifacts["noted_executable"] = {"file": str(noted), "sha256": sha256(noted), "size": noted.stat().st_size}
    for name in ("checked", "checked.theorem", "checked.verdict"):
        path = project / "bazel-bin" / name
        if not path.is_file() or path.stat().st_size == 0:
            raise BackendError("missing full-verifier artifact: " + name)
        artifacts[name] = {"file": str(path), "sha256": sha256(path), "size": path.stat().st_size}
    with (project / "bazel-bin/checked").open("rb") as stream:
        if stream.read(4) != b"\x7fELF":
            raise BackendError("verdict output is not an ELF artifact")
    if artifacts["checked.verdict"]["sha256"] != artifacts["checked"]["sha256"]:
        raise BackendError("verdict executable differs from published checked executable")
    if ("verified_mir" in artifacts
            and artifacts["verified_mir"]["layer_match"]["theorems"][-1]["sha256"]
            != artifacts["checked.theorem"]["sha256"]):
        raise BackendError("checked.theorem differs from MIR verdict layer match")
    backend_notes = _notes_summary(checks["backend_notes_capture"], artifacts)
    program = None
    if "verified_mir" in artifacts:
        program = check_program(parsed_graph, root, artifacts["verified_mir"], tools, directory, dev=dev)
    if (sha256(graph) != graph_hash or snapshot(project) != before or input_snapshot(root, action) != inputs
            or sha256(executable) != compiler["sha256"]):
        raise BackendError("generated project, compiler or verdict inputs changed")
    return {"outcome": "unproved", "checks": checks, "project": str(project), "generated_inputs": before,
            "execution_root": str(root), "action": action, "compiler": compiler,
            "backend_inputs": inputs, "artifacts": artifacts, "backend_notes": backend_notes,
            "program": program,
            "scope": "verdict/MIR/artifact capture; build-theorem composition remains unproved"}


def assess(source_root, compilation_database, profiles, toolchain_lock, output_directory, tools, *,
           entry=None, share_program_checks=False, **options):
    """Re-extract source through owners' checkers; accept no claimed report.

    Both presets use the concrete shared full-verification driver. AST-model
    checks are retained separately and never promoted to a source/MIR theorem.
    """
    from cpp_contracts.preservation.check import AnTTTools, assess as assess_preservation, require_current_inputs
    from cpp_contracts.verification import ProofTools, verify
    from .entry import EntryConfig, ObservableScalarStrategy

    if type(tools) is not ProofTools or tools.timeout < 1:
        raise BackendError("the concrete full proof driver and positive timeout are required")
    if type(entry) is not EntryConfig:
        raise BackendError("explicit source-domain entry arguments are required")
    strategy = ObservableScalarStrategy(entry)
    if set(options) - {"selected_profiles", "include_prefixes", "exclude_prefixes", "library", "parse_excluded_translation_units"}:
        raise BackendError("unsupported source/codegen option")
    directory = Path(output_directory).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    report = {"schema_version": 1, "kind": "codegen-development-assessment", "outcome": "unproved",
              "implementation": implementation_identity(), "configurations": [],
              "entry": strategy.identity(),
              "source_examination": "not-started; all profiles unexamined",
              "source_inputs": {"source_root": str(Path(source_root).resolve()),
                  "compilation_database": str(Path(compilation_database).resolve()),
                  "profiles": str(Path(profiles).resolve()), "toolchain_lock": str(Path(toolchain_lock).resolve())},
              "supported_transformations": [dict(item) for item in SUPPORTED_TRANSFORMATIONS],
              "unsupported_transformations": [dict(item) for item in UNSUPPORTED_TRANSFORMATIONS],
              "required_pending": list(REQUIRED_PENDING),
              "trusted_components": list(TRUSTED_BACKEND_COMPONENTS),
              "backend_assumptions": list(BACKEND_ASSUMPTIONS),
              "conditional_assumptions": list(CONDITIONAL_ASSUMPTIONS),
              "progress": "no source termination or async completion claim"}
    lock = json.loads(Path(toolchain_lock).read_text())
    try:
        identities = []
        dev_programs = {}
        for preset in ("dev", "o3"):
            selected_tools = replace(tools, backend=BackendConfig(preset=preset, whole_program=preset == "o3", fallback=False))
            identity = selected_tools.identity(lock, proof_scope="full")
            identities.append((selected_tools, identity))
            source_directory = directory / preset
            source = verify(source_root, compilation_database, profiles, toolchain_lock,
                            source_directory, selected_tools, strategy=strategy, **options)
            report["source_examination"] = "see per-configuration profile states"
            configuration = {"preset": preset, "outcome": "unproved",
                             "optimization_policy": {**identity["backend"], "target_architecture": "x86_64-linux"},
                             "source_report": str(source_directory / "report.json"),
                             "source_report_sha256": sha256(source_directory / "report.json"),
                             "input_ir_sha256": sha256(source_directory / "input-ir.json"),
                             "input_contracts_sha256": sha256(source_directory / "input-contracts.json"),
                             "source_inputs_fingerprint": source["inputs_fingerprint"], "tools": identity,
                             "external_assumptions": source["external_assumptions"], "profiles": []}
            report["configurations"].append(configuration)
            for profile in source["profiles"]:
                entry = {"id": profile["id"], "status": profile["status"], "functions": []}
                configuration["profiles"].append(entry)
                for function in profile["functions"]:
                    item = {"target_id": function["target_id"], "source_binding": function["binding"],
                            "outcome": "unproved", "source_outcome": function["outcome"]}
                    entry["functions"].append(item)
                    if function["outcome"] not in {"proved", "conditional"}:
                        item["reason"] = "shared full source verification did not pass"
                        continue
                    project = source_directory / function["binding"]["fingerprint"]
                    capture = directory / (preset + "-" + function["binding"]["fingerprint"])
                    key = (profile["id"], function["target_id"], identity["binaries"]["antt-core"]["sha256"])
                    dev = dev_programs.get(key) if preset == "o3" else None
                    backend = item["backend"] = _collect(project, selected_tools, capture, dev=dev)
                    if share_program_checks and preset == "dev":
                        dev_programs[key] = backend.get("program")
                    if "artifacts" in backend:
                        if backend["generated_inputs"] != function["generated_inputs"]:
                            raise BackendError("source-checked project changed before backend capture")
                        if backend["compiler"]["sha256"] != identity["binaries"]["rattle"]["sha256"]:
                            raise BackendError("verdict compiler differs from pinned Rattle binary")
                        checked = backend["artifacts"]["checked"]
                        if checked["sha256"] != function["checks"]["ir_to_rattle_mir"]["artifacts"]["bazel-bin/checked"]:
                            raise BackendError("executable changed after shared verification")
                        backend["optimization_flags"] = extract_optimization_flags(backend["action"], preset)
                        if "verified_mir" in backend["artifacts"]:
                            theorems = backend["artifacts"]["verified_mir"]["layer_match"]["theorems"]
                            backend["compiler_version"] = theorems[0]["compiler"]
                        backend["artifact_digests"] = {
                            name: item["sha256"] for name, item in sorted(backend["artifacts"].items())
                            if isinstance(item, dict) and "sha256" in item
                        }
                        backend["observation"] = check_observation(
                            project, checked["file"], strategy.entry, selected_tools, capture / "observation")
        ast_tools = AnTTTools(tools.antt_root, tools.antt, tools.antt_core, tools.timeout)
        preservation = assess_preservation(source_root, compilation_database, profiles, toolchain_lock,
                                            directory / "ast-preservation", ast_tools, **options)
        report["source_preservation"] = {
            "file": str(directory / "ast-preservation/report.json"),
            "file_sha256": sha256(directory / "ast-preservation/report.json"),
            "input_ir_sha256": sha256(directory / "ast-preservation/input-ir.json"),
            "input_contracts_sha256": sha256(directory / "ast-preservation/input-contracts.json"),
            "outcome": preservation["outcome"], "inputs_fingerprint": preservation["inputs_fingerprint"]}
        require_current_inputs(preservation, source_root, compilation_database, profiles, toolchain_lock, ast_tools, **options)
        first = json.loads((directory / "dev/input-ir.json").read_text())
        contracts = json.loads((directory / "dev/input-contracts.json").read_text())
        for relative in ("o3", "ast-preservation"):
            if (json.loads((directory / relative / "input-ir.json").read_text()) != first
                    or json.loads((directory / relative / "input-contracts.json").read_text()) != contracts):
                raise BackendError("source/IR/contracts changed between preservation boundaries")
        if any(driver.identity(lock, proof_scope="full") != identity for driver, identity in identities):
            raise BackendError("backend proof tools changed")
        if implementation_identity() != report["implementation"]:
            raise BackendError("codegen implementation changed")
        require_current_artifacts(report, antt_root=tools.antt_root)
        bridges = []
        if report["configurations"]:
            for profile in report["configurations"][0]["profiles"]:
                if profile["status"] == "unexamined":
                    continue
                for function in profile["functions"]:
                    bridges.append(connect_preservation_to_codegen(
                        preservation, report, profile_id=profile["id"], target_id=function["target_id"],
                        expected_presets=("dev", "o3"),
                    ))
        report["preservation_bridges"] = bridges
    except (OSError, ValueError, KeyError, TypeError) as error:
        report.update(outcome="tool-error", reason=type(error).__name__ + ": " + str(error))
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def _derive_pinned_antt_root(tools, explicit_antt_root=None):
    """Derive the pinned ``antt_root`` from verified ``tools`` binaries, never untrusted overlay JSON."""
    derived = None
    if isinstance(tools, dict):
        rattle_bin = (tools.get("binaries") or {}).get("rattle")
        if isinstance(rattle_bin, dict) and isinstance(rattle_bin.get("file"), str):
            rattle_path = Path(rattle_bin["file"])
            if rattle_path.is_file() and not rattle_path.is_symlink():
                resolved_rattle = rattle_path.resolve(strict=True)
                if (len(resolved_rattle.parents) >= 3
                        and resolved_rattle.parent.name == "build"
                        and resolved_rattle.parents[1].name == "rattle"):
                    candidate = resolved_rattle.parents[2] / "antt"
                    if candidate.is_dir() and not candidate.is_symlink():
                        derived = candidate.resolve(strict=True)
    if explicit_antt_root is not None:
        explicit = Path(explicit_antt_root)
        if explicit.is_symlink() or not explicit.is_dir():
            raise BackendError("explicit pinned antt_root is missing or indirect")
        resolved_explicit = explicit.resolve(strict=True)
        if derived is not None and resolved_explicit != derived:
            raise BackendError("explicit antt_root disagrees with pinned Rattle repository antt_root")
        return resolved_explicit
    return derived


def require_current_artifacts(report, *, antt_root=None):
    """Check retained bytes only; never authenticate or certify a JSON report."""
    if report["kind"] != "codegen-development-assessment" or report["outcome"] not in {"unproved", "tool-error"}:
        raise BackendError("not an incomplete development assessment")
    if implementation_identity() != report["implementation"]:
        raise BackendError("codegen implementation changed")
    dev_programs = {}
    seen_presets = set()
    seen_ir_hashes, seen_contract_hashes = set(), set()
    for configuration in report["configurations"]:
        preset = configuration["preset"]
        if preset not in {"dev", "o3"}:
            raise BackendError("unsupported backend preset in report")
        if preset in seen_presets:
            raise BackendError("duplicate backend preset in report: " + preset)
        seen_presets.add(preset)
        if configuration.get("outcome", "unproved") not in {"unproved", "tool-error"}:
            raise BackendError("configuration cannot assert a proved or invalid outcome")
        tools = configuration.get("tools")
        if tools is not None:
            backend_cfg = tools.get("backend", {})
            if (backend_cfg.get("preset") != preset
                    or backend_cfg.get("whole_program") is not (preset == "o3")
                    or backend_cfg.get("fallback") is not False):
                raise BackendError("retained tool backend policy differs from configuration preset")
            if "protocol_version" in backend_cfg:
                expected_cfg = backend_identity(BackendConfig(preset=preset, whole_program=preset == "o3", fallback=False))
                if backend_cfg != expected_cfg:
                    raise BackendError("retained tool backend policy differs from canonical BackendConfig")
            for name, binary in tools.get("binaries", {}).items():
                # Reuse a read buffer within each full antt-core digest, never across checks.
                hash_binary = file_hash if name == "antt-core" else sha256
                if hash_binary(binary["file"]) != binary["sha256"]:
                    raise BackendError("retained proof tool binary changed")
        if "source_report" in configuration and "source_report_sha256" in configuration:
            source_report = Path(configuration["source_report"])
            if sha256(source_report) != configuration["source_report_sha256"]:
                raise BackendError("retained source report changed")
            if "input_ir_sha256" in configuration:
                if sha256(source_report.parent / "input-ir.json") != configuration["input_ir_sha256"]:
                    raise BackendError("retained source input IR changed")
                seen_ir_hashes.add(configuration["input_ir_sha256"])
            if "input_contracts_sha256" in configuration:
                if sha256(source_report.parent / "input-contracts.json") != configuration["input_contracts_sha256"]:
                    raise BackendError("retained source input contracts changed")
                seen_contract_hashes.add(configuration["input_contracts_sha256"])
        for profile in configuration["profiles"]:
            for function in profile["functions"]:
                if function.get("outcome", "unproved") not in {"unproved", "unsupported", "tool-error"}:
                    raise BackendError("function cannot assert a proved or invalid outcome")
                backend = function.get("backend")
                if not backend:
                    continue
                if backend.get("outcome", "unproved") not in {"unproved", "unsupported", "tool-error"}:
                    raise BackendError("backend record cannot assert a proved or invalid outcome")
                if "backend_inputs" not in backend:
                    if any(key in backend for key in ("artifacts", "program", "observation", "action",
                                                      "compiler", "generated_inputs", "backend_notes")):
                        raise BackendError("incomplete backend record missing retained inputs")
                    for check in backend.get("checks", {}).values():
                        if sha256(check["log"]) != check["log_sha256"]:
                            raise BackendError("retained backend log changed")
                    continue
                graph = Path(backend["project"]) / "rattle-actions.json"
                if backend["artifacts"].get("action_graph", {}).get("file") != str(graph):
                    raise BackendError("missing or displaced verdict action graph")
                try:
                    validate_verdict_action_graph(graph, BackendConfig(preset=preset, whole_program=preset == "o3"))
                    parsed_graph = action_graph(graph.read_text())
                    action = verdict_action(parsed_graph)
                except ValueError as error:
                    raise BackendError("retained verdict no longer matches backend preset") from error
                compiler = (Path(backend["execution_root"]) / action["arguments"][0]).resolve(strict=True)
                if action != backend["action"] or str(compiler) != backend["compiler"]["file"]:
                    raise BackendError("retained compiler action differs from the captured graph")
                if (tools is not None and "rattle" in tools.get("binaries", {})
                        and backend["compiler"]["sha256"] != tools["binaries"]["rattle"]["sha256"]):
                    raise BackendError("retained verdict compiler differs from pinned Rattle binary")
                if (snapshot(backend["project"]) != backend["generated_inputs"]
                        or input_snapshot(backend["execution_root"], backend["action"]) != backend["backend_inputs"]
                        or sha256(backend["compiler"]["file"]) != backend["compiler"]["sha256"]):
                    raise BackendError("retained backend input changed")
                for name, artifact in backend["artifacts"].items():
                    if sha256(artifact["file"]) != artifact["sha256"]:
                        raise BackendError("generated executable or MIR bytes changed")
                    if name in {"checked", "checked.verdict", "noted_executable"}:
                        with Path(artifact["file"]).open("rb") as stream:
                            if stream.read(4) != b"\x7fELF":
                                raise BackendError("generated executable artifact is not ELF: " + name)
                if "optimization_flags" in backend:
                    if backend["optimization_flags"] != extract_optimization_flags(action, preset):
                        raise BackendError("retained optimization flags differ from captured verdict action")
                if "artifact_digests" in backend:
                    expected_digests = {
                        name: item["sha256"] for name, item in sorted(backend["artifacts"].items())
                        if isinstance(item, dict) and "sha256" in item
                    }
                    if backend["artifact_digests"] != expected_digests:
                        raise BackendError("retained artifact digest map differs from captured artifacts")
                if ("checked" in backend["artifacts"] and "checked.verdict" in backend["artifacts"]
                        and backend["artifacts"]["checked"]["sha256"] != backend["artifacts"]["checked.verdict"]["sha256"]):
                    raise BackendError("verdict executable differs from published checked executable")
                mir = backend["artifacts"].get("verified_mir")
                capture = backend["checks"].get("verified_mir_capture", {})
                if (capture.get("status") == "checked") != (mir is not None):
                    raise BackendError("MIR artifact and capture disagree")
                if mir is not None:
                    if ("command" in capture
                            and (capture["command"] != mir_arguments(action, mir["file"])
                                 or capture.get("cwd") != backend["execution_root"])):
                        raise BackendError("MIR capture invocation differs from retained verdict action")
                    current = verdict_mir(mir["file"], backend["execution_root"], action)
                    if digest(mir) != digest({"file": mir["file"], **current}):
                        raise BackendError("retained MIR envelope differs from artifact")
                    if ("checked.theorem" in backend["artifacts"]
                            and mir["layer_match"]["theorems"][-1]["sha256"]
                            != backend["artifacts"]["checked.theorem"]["sha256"]):
                        raise BackendError("checked.theorem differs from MIR verdict layer match")
                    if ("compiler_version" in backend
                            and backend["compiler_version"] != mir["layer_match"]["theorems"][0]["compiler"]):
                        raise BackendError("retained compiler version differs from MIR verdict theorem")
                    core = configuration["tools"]["binaries"]["antt-core"]
                    antt_bin = configuration["tools"]["binaries"].get("antt")
                    expected_antt_lib = configuration["tools"].get("antt_library")
                    pinned_antt_root = _derive_pinned_antt_root(configuration["tools"], antt_root)
                    key = (profile["id"], function["target_id"], core["sha256"])
                    dev = dev_programs.get(key) if preset == "o3" else None
                    require_current_program(
                        backend, parsed_graph, core, mir,
                        dev=dev,
                        antt_root=pinned_antt_root,
                        antt_binary=antt_bin,
                        expected_antt_library=expected_antt_lib,
                    )
                    if preset == "dev":
                        dev_programs[key] = backend["program"]
                elif backend.get("program") is not None:
                    raise BackendError("Program check without a MIR capture")
                noted = backend["artifacts"].get("noted_executable")
                notes_capture = backend["checks"].get("backend_notes_capture")
                if notes_capture is not None or noted is not None:
                    if (notes_capture is None or (notes_capture.get("status") == "checked") != (noted is not None)):
                        raise BackendError("noted executable and notes capture disagree")
                    if (noted is not None and "command" in notes_capture
                            and (notes_capture["command"] != notes_arguments(action, noted["file"])
                                 or notes_capture.get("cwd") != backend["execution_root"])):
                        raise BackendError("notes capture invocation differs from retained verdict action")
                if "backend_notes" in backend:
                    if notes_capture is None or backend["backend_notes"] != _notes_summary(notes_capture, backend["artifacts"]):
                        raise BackendError("retained backend notes differ from captured log or executable")
                if "checked" in backend["artifacts"]:
                    observation = backend.get("observation")
                    if not observation:
                        raise BackendError("missing entry observation")
                    require_current_observation(observation, backend, report["entry"]["arguments"])
                for check in backend["checks"].values():
                    if sha256(check["log"]) != check["log_sha256"]:
                        raise BackendError("retained backend log changed")
                    if ("exit_code" in check and check.get("status") == "checked"
                            and (type(check["exit_code"]) is not int or check["exit_code"] != 0)):
                        raise BackendError("retained backend check status contradicts exit code")
    preservation = report.get("source_preservation")
    if isinstance(preservation, dict):
        if "outcome" in preservation and preservation["outcome"] not in {"unproved", "tool-error"}:
            raise BackendError("source preservation metadata cannot assert a proved or invalid outcome")
        if "file" in preservation:
            pres_file = Path(preservation["file"])
            if "file_sha256" in preservation and sha256(pres_file) != preservation["file_sha256"]:
                raise BackendError("retained source preservation report changed")
            if "input_ir_sha256" in preservation:
                if sha256(pres_file.parent / "input-ir.json") != preservation["input_ir_sha256"]:
                    raise BackendError("retained preservation input IR changed")
                seen_ir_hashes.add(preservation["input_ir_sha256"])
            if "input_contracts_sha256" in preservation:
                if sha256(pres_file.parent / "input-contracts.json") != preservation["input_contracts_sha256"]:
                    raise BackendError("retained preservation input contracts changed")
                seen_contract_hashes.add(preservation["input_contracts_sha256"])
    if len(seen_ir_hashes) > 1 or len(seen_contract_hashes) > 1:
        raise BackendError("source/IR/contracts differ across preservation boundaries")
    if "preservation_bridges" in report:
        bridges = report["preservation_bridges"]
        if not isinstance(bridges, list):
            raise BackendError("malformed preservation_bridges table")
        for bridge in bridges:
            if (not isinstance(bridge, dict)
                    or bridge.get("kind") != "preservation-to-codegen-bridge"
                    or bridge.get("outcome") not in {"unproved", "unsupported", "tool-error"}):
                raise BackendError("invalid or promoted preservation-to-codegen bridge entry")
            expected_fp = digest({k: v for k, v in bridge.items() if k != "bridge_fingerprint"})
            if bridge.get("bridge_fingerprint") != expected_fp:
                raise BackendError("tampered preservation-to-codegen bridge fingerprint")
            if bridge.get("implementation") != report["implementation"]:
                raise BackendError("preservation-to-codegen bridge implementation differs")
    return True
