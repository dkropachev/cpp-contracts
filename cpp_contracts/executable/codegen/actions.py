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


_FORBIDDEN_VERDICT_FLAGS = (
    "--unproved", "--unproved-module", "--image", "--axiom",
    "--trial", "--only", "--sliced", "--baseline", "--mir", "--fallback",
    "--opt-level", "--passes", "--pass", "-mllvm",
    "-O0", "-O1", "-O2", "-Os", "-Oz", "-Ofast",
)


def _index_unique(items, key, label):
    if not isinstance(items, list):
        raise BackendError(f"invalid Bazel {label} table")
    table = {}
    for item in items:
        if not isinstance(item, dict) or key not in item:
            raise BackendError(f"malformed Bazel {label} entry")
        identifier = str(item[key])
        if identifier in table:
            raise BackendError(f"duplicate Bazel {label} identifier: {identifier}")
        table[identifier] = item
    return table


def _clean_relative_path(name):
    if not isinstance(name, str) or not name or name.startswith("/"):
        raise BackendError("noncanonical verdict input path")
    parts = name.split("/")
    if any(not part or part in {".", ".."} for part in parts):
        raise BackendError("noncanonical verdict input path")
    return name


def verdict_action(graph, *, crate="checked"):
    if crate not in ("checked", "calls"):
        raise BackendError("unsupported closed program target")
    fragments = _index_unique(graph.get("pathFragments", []), "id", "pathFragment")

    def path(identifier, visiting=()):
        identifier = str(identifier)
        if identifier in visiting or identifier not in fragments:
            raise BackendError("missing or cyclic action artifact path")
        item = fragments[identifier]
        label = item.get("label")
        if not isinstance(label, str) or not label or "/" in label or label in {".", ".."}:
            raise BackendError("noncanonical action artifact path")
        parent = item.get("parentId")
        return (path(parent, (*visiting, identifier)) + "/" if parent else "") + label

    artifact_rows = _index_unique(graph.get("artifacts", []), "id", "artifact")
    artifacts = {identifier: path(item["pathFragmentId"])
                 for identifier, item in artifact_rows.items()
                 if "pathFragmentId" in item}
    if len(artifacts) != len(artifact_rows):
        raise BackendError("malformed Bazel artifact entry")
    target_rows = _index_unique(graph.get("targets", []), "id", "target")
    targets = {identifier: item["label"] for identifier, item in target_rows.items() if "label" in item}
    if len(targets) != len(target_rows):
        raise BackendError("malformed Bazel target entry")
    candidates = [item for item in graph.get("actions", [])
                  if isinstance(item, dict)
                  and item.get("mnemonic") == "RattleVerdict"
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
            or any(word in _FORBIDDEN_VERDICT_FLAGS
                   or any(word.startswith(flag + "=") for flag in (*_FORBIDDEN_VERDICT_FLAGS, "--output"))
                   for word in arguments)
            or arguments.count("--output") != 1):
        raise BackendError("action is not the supported unsliced closed verdict")
    output_index = arguments.index("--output") + 1
    if output_index >= len(arguments) or not arguments[output_index] or arguments[output_index].startswith("-"):
        raise BackendError("missing verdict output argument")
    sets = _index_unique(graph.get("depSetOfFiles", []), "id", "depSetOfFiles")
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
    env_rows = action.get("environmentVariables", [])
    if not isinstance(env_rows, list):
        raise BackendError("invalid verdict environment table")
    environment = {}
    for item in env_rows:
        if (not isinstance(item, dict) or not isinstance(item.get("key"), str)
                or not isinstance(item.get("value"), str)):
            raise BackendError("malformed verdict environment entry")
        if item["key"] in environment:
            raise BackendError("duplicate verdict environment key: " + item["key"])
        environment[item["key"]] = item["value"]
    return {"arguments": arguments, "inputs": sorted(inputs), "environment": environment}


def _walk_input_directory(root_dir):
    entries = []

    def walk(path, parents):
        try:
            resolved = path.resolve(strict=True)
        except (OSError, RuntimeError) as error:
            raise BackendError("dangling or cyclic verdict input path: " + str(path)) from error
        if resolved.is_dir():
            if resolved in parents:
                raise BackendError("cyclic verdict input directory: " + str(path))
            for child in sorted(path.iterdir()):
                walk(child, parents | {resolved})
        elif resolved.is_file():
            entries.append((str(path.relative_to(root_dir)), resolved))
        else:
            raise BackendError("verdict input is not a regular file: " + str(path))

    walk(root_dir, set())
    entries.sort(key=lambda item: item[0])
    hashes = _directory_hashes([resolved for _, resolved in entries])
    return {relative: value for (relative, _), value in zip(entries, hashes, strict=True)}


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
    if not root.is_dir():
        raise BackendError("execution root is not a directory")
    result = {}
    for name in action["inputs"]:
        _clean_relative_path(name)
        try:
            resolved = (root / name).resolve(strict=True)
        except RuntimeError as error:
            raise BackendError("cyclic verdict input path: " + name) from error
        # External-repository symlinks may leave execroot. Retain actual bytes,
        # following nested directory symlinks while rejecting cycles and special files.
        if resolved.is_dir():
            files = _walk_input_directory(resolved)
            if not files:
                raise BackendError("empty verdict input artifact: " + name)
        elif resolved.is_file():
            files = {"": sha256(resolved)}
        else:
            raise BackendError("verdict input is not a regular file: " + name)
        result[name] = {"resolved": str(resolved), "files": files}
    return result


def mir_arguments(action, output):
    arguments = list(action["arguments"])
    if ("--mir" in arguments or any(word.startswith(("--mir=", "--output=")) for word in arguments)
            or arguments.count("--output") != 1):
        raise BackendError("original action already substitutes MIR for executable")
    index = arguments.index("--output") + 1
    if index >= len(arguments):
        raise BackendError("missing verdict output argument")
    arguments[index] = str(Path(output).resolve())
    return arguments + ["--mir"]


def notes_arguments(action, output):
    arguments = mir_arguments(action, output)[:-1]
    return arguments if "--notes" in arguments else arguments + ["--notes"]
