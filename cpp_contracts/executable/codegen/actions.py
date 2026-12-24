"""Read the actual Bazel verdict action; a graph is not a proof receipt."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path


class BackendError(ValueError):
    pass


def sha256(path):
    result = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(block)
    return result.hexdigest()


def action_graph(text):
    start = text.find("{")
    if start < 0:
        raise BackendError("Bazel did not retain an action graph")
    try:
        graph, _ = json.JSONDecoder().raw_decode(text[start:])
    except json.JSONDecodeError as error:
        raise BackendError("invalid Bazel action graph") from error
    if not isinstance(graph, dict):
        raise BackendError("invalid Bazel action graph object")
    return graph


def verdict_action(graph, *, crate="checked"):
    if crate not in ("checked", "calls"):
        raise BackendError("unsupported closed program target")
    fragments = {str(item["id"]): item for item in graph.get("pathFragments", [])}

    def path(identifier, visiting=()):
        identifier = str(identifier)
        if identifier in visiting or identifier not in fragments:
            raise BackendError("missing or cyclic action artifact path")
        item = fragments[identifier]
        label = item["label"]
        if not isinstance(label, str) or not label or "/" in label or label in {".", ".."}:
            raise BackendError("noncanonical action artifact path")
        parent = item.get("parentId")
        return (path(parent, (*visiting, identifier)) + "/" if parent else "") + label

    artifacts = {str(item["id"]): path(item["pathFragmentId"])
                 for item in graph.get("artifacts", [])}
    targets = {str(item["id"]): item["label"] for item in graph.get("targets", [])}
    candidates = [item for item in graph.get("actions", [])
                  if item.get("mnemonic") == "RattleVerdict"
                  and targets.get(str(item.get("targetId"))) == "//:" + crate
                  and any(artifacts.get(str(identifier), "").endswith("/" + crate + ".verdict")
                          for identifier in item.get("outputIds", []))]
    if len(candidates) != 1:
        raise BackendError("expected exactly one closed verdict action")
    action = candidates[0]
    arguments = action.get("arguments")
    if (not isinstance(arguments, list) or len(arguments) < 4
            or any(not isinstance(word, str) for word in arguments)
            or arguments[1] != "verdict"
            or any(word in arguments for word in ("--unproved", "--unproved-module", "--image", "--axiom", "--trial", "--only", "--sliced"))
            or arguments.count("--output") != 1):
        raise BackendError("action is not the supported unsliced closed verdict")
    sets = {str(item["id"]): item for item in graph.get("depSetOfFiles", [])}
    inputs, visited = set(), set()

    def visit(identifier, visiting=()):
        identifier = str(identifier)
        if identifier in visiting or identifier not in sets:
            raise BackendError("missing or cyclic action input set")
        if identifier in visited:
            return
        item = sets[identifier]
        for artifact in item.get("directArtifactIds", []):
            if str(artifact) not in artifacts:
                raise BackendError("missing verdict input artifact")
            inputs.add(artifacts[str(artifact)])
        for child in item.get("transitiveDepSetIds", []):
            visit(child, (*visiting, identifier))
        visited.add(identifier)

    for identifier in action.get("inputDepSetIds", []):
        visit(identifier)
    if not inputs:
        raise BackendError("verdict action has no retained inputs")
    return {"arguments": arguments, "inputs": sorted(inputs),
            "environment": {item["key"]: item["value"]
                            for item in action.get("environmentVariables", [])}}


def _hash_batch(files):
    return [sha256(file) for file in files]


def _directory_hashes(files):
    # Hash large proof directories in batches to avoid one future per file.
    if len(files) < 128:
        return _hash_batch(files)
    batches = [files[i:i + 32] for i in range(0, len(files), 32)]
    with ThreadPoolExecutor(max_workers=4) as pool:
        return [value for batch in pool.map(_hash_batch, batches) for value in batch]


def input_snapshot(execution_root, action):
    root = Path(execution_root).resolve(strict=True)
    result = {}
    for name in action["inputs"]:
        resolved = (root / name).resolve(strict=True)
        # External-repository symlinks may leave execroot. Retain actual bytes.
        if not resolved.is_dir():
            result[name] = {"resolved": str(resolved), "files": {"": sha256(resolved)}}
            continue
        files = sorted(p for p in resolved.rglob("*") if p.is_file())
        if not files:
            raise BackendError("empty verdict input artifact: " + name)
        result[name] = {"resolved": str(resolved), "files": {
            str(file.relative_to(resolved)): value
            for file, value in zip(files, _directory_hashes(files), strict=True)}}
    return result


def mir_arguments(action, output):
    arguments = list(action["arguments"])
    if "--mir" in arguments:
        raise BackendError("original action already substitutes MIR for executable")
    index = arguments.index("--output") + 1
    if index >= len(arguments):
        raise BackendError("missing verdict output argument")
    arguments[index] = str(Path(output).resolve())
    return arguments + ["--mir"]


def notes_arguments(action, output):
    arguments = mir_arguments(action, output)[:-1]
    return arguments if "--notes" in arguments else arguments + ["--notes"]
