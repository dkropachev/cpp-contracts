"""Development capture; successful commands never imply executable assurance."""

import json
from dataclasses import replace
from pathlib import Path

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import invoke, snapshot
from cpp_contracts.verification.backend import BackendConfig, validate_verdict_action_graph

from .observation import check_observation, require_current_observation
from .theorem import verdict_mir
from .program import check_program, require_current_program
from .actions import (BackendError, action_graph, input_snapshot,
                      mir_arguments, notes_arguments, sha256, verdict_action)


def implementation_identity():
    files = {path.name: sha256(path) for path in sorted(Path(__file__).parent.glob("*.py"))}
    for proof in sorted((Path(__file__).parent / "proofs").glob("*.antt")):
        files["proofs/" + proof.name] = sha256(proof)
    files["../encoding.py"] = sha256(Path(__file__).parents[1] / "encoding.py")
    documentation = Path(__file__).resolve().parents[3] / "docs/executable/codegen/README.md"
    files["specification"] = sha256(documentation) if documentation.is_file() else "not-packaged"
    return {"files": files, "fingerprint": digest(files)}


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
    program = None
    if "verified_mir" in artifacts:
        program = check_program(parsed_graph, root, artifacts["verified_mir"], tools, directory, dev=dev)
    if (sha256(graph) != graph_hash or snapshot(project) != before or input_snapshot(root, action) != inputs
            or sha256(executable) != compiler["sha256"]):
        raise BackendError("generated project, compiler or verdict inputs changed")
    return {"outcome": "unproved", "checks": checks, "project": str(project), "generated_inputs": before,
            "execution_root": str(root), "action": action, "compiler": compiler,
            "backend_inputs": inputs, "artifacts": artifacts, "program": program,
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
              "required_pending": ["checked source/AST-to-compiler-MIR composition",
                  "inspectable build-theorem instantiation for emitted bytes",
                  "nontrivial entry/process claim reaching the selected source target",
                  "ABI/link/runtime/process composition", "accepted toolchain and dependency integration"],
              "trusted_components": ["Clang/extraction and declared semantics", "pinned Rattle driver/frontend/backend implementation",
                  "AnTT elaborator/kernels/native nat, list, char and string", "Bazel action graph, filesystem publication and digest implementation"],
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
            configuration = {"preset": preset, "outcome": "unproved", "source_report": str(source_directory / "report.json"),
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
                        checked = backend["artifacts"]["checked"]
                        if checked["sha256"] != function["checks"]["ir_to_rattle_mir"]["artifacts"]["bazel-bin/checked"]:
                            raise BackendError("executable changed after shared verification")
                        backend["observation"] = check_observation(
                            project, checked["file"], strategy.entry, selected_tools, capture / "observation")
        ast_tools = AnTTTools(tools.antt_root, tools.antt, tools.antt_core, tools.timeout)
        preservation = assess_preservation(source_root, compilation_database, profiles, toolchain_lock,
                                            directory / "ast-preservation", ast_tools, **options)
        report["source_preservation"] = {"file": str(directory / "ast-preservation/report.json"),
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
        require_current_artifacts(report)
    except (OSError, ValueError, KeyError, TypeError) as error:
        report.update(outcome="tool-error", reason=type(error).__name__ + ": " + str(error))
    (directory / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def require_current_artifacts(report):
    """Check retained bytes only; never authenticate or certify a JSON report."""
    if report["kind"] != "codegen-development-assessment" or report["outcome"] not in {"unproved", "tool-error"}:
        raise BackendError("not an incomplete development assessment")
    if implementation_identity() != report["implementation"]:
        raise BackendError("codegen implementation changed")
    dev_programs = {}
    for configuration in report["configurations"]:
        for profile in configuration["profiles"]:
            for function in profile["functions"]:
                backend = function.get("backend")
                if not backend or "backend_inputs" not in backend:
                    continue
                graph = Path(backend["project"]) / "rattle-actions.json"
                if backend["artifacts"].get("action_graph", {}).get("file") != str(graph):
                    raise BackendError("missing or displaced verdict action graph")
                preset = configuration["preset"]
                try:
                    validate_verdict_action_graph(graph, BackendConfig(preset=preset, whole_program=preset == "o3"))
                    action = verdict_action(action_graph(graph.read_text()))
                except ValueError as error:
                    raise BackendError("retained verdict no longer matches backend preset") from error
                compiler = (Path(backend["execution_root"]) / action["arguments"][0]).resolve(strict=True)
                if action != backend["action"] or str(compiler) != backend["compiler"]["file"]:
                    raise BackendError("retained compiler action differs from the captured graph")
                if (snapshot(backend["project"]) != backend["generated_inputs"]
                        or input_snapshot(backend["execution_root"], backend["action"]) != backend["backend_inputs"]
                        or sha256(backend["compiler"]["file"]) != backend["compiler"]["sha256"]):
                    raise BackendError("retained backend input changed")
                for artifact in backend["artifacts"].values():
                    if sha256(artifact["file"]) != artifact["sha256"]:
                        raise BackendError("generated executable or MIR bytes changed")
                mir = backend["artifacts"].get("verified_mir")
                capture = backend["checks"].get("verified_mir_capture", {})
                if (capture.get("status") == "checked") != (mir is not None):
                    raise BackendError("MIR artifact and capture disagree")
                if mir is not None:
                    current = verdict_mir(mir["file"], backend["execution_root"], action)
                    if digest(mir) != digest({"file": mir["file"], **current}):
                        raise BackendError("retained MIR envelope differs from artifact")
                    core = configuration["tools"]["binaries"]["antt-core"]
                    key = (profile["id"], function["target_id"], core["sha256"])
                    dev = dev_programs.get(key) if preset == "o3" else None
                    require_current_program(backend, action_graph(graph.read_text()), core, mir, dev=dev)
                    if preset == "dev":
                        dev_programs[key] = backend["program"]
                elif backend.get("program") is not None:
                    raise BackendError("Program check without a MIR capture")
                if "checked" in backend["artifacts"]:
                    observation = backend.get("observation")
                    if not observation:
                        raise BackendError("missing entry observation")
                    require_current_observation(observation, backend, report["entry"]["arguments"])
                for check in backend["checks"].values():
                    if sha256(check["log"]) != check["log_sha256"]:
                        raise BackendError("retained backend log changed")
    return True
