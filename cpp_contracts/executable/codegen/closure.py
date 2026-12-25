"""Derive checker inputs from an actual Bazel producer DAG, without proof claims."""

from .actions import BackendError, _index_unique


def kernel_cache_closure(graph, *, target="//:checked"):
    """Retain every proof-cache output reachable from the selected verdict.

    This is artifact association, not a theorem or a proof-completeness verdict.
    Missing mathematical dependencies, resource failures and axioms must still
    be rejected by the real checker. No files are copied, filtered or checked.
    Paths are relative to the original Bazel execution root.
    """
    fragments = _index_unique(graph.get("pathFragments", []), "id", "pathFragment")

    def path(identifier, visiting=()):
        identifier = str(identifier)
        if identifier not in fragments or identifier in visiting:
            raise BackendError("missing or cyclic artifact path")
        item = fragments[identifier]
        label = item.get("label")
        if not isinstance(label, str) or not label or "/" in label or label in {".", ".."}:
            raise BackendError("noncanonical artifact path")
        parent = item.get("parentId")
        return (path(parent, (*visiting, identifier)) + "/" if parent else "") + label

    artifact_rows = _index_unique(graph.get("artifacts", []), "id", "artifact")
    artifacts = {identifier: path(it["pathFragmentId"])
                 for identifier, it in artifact_rows.items()
                 if "pathFragmentId" in it}
    if len(artifacts) != len(artifact_rows):
        raise BackendError("malformed Bazel artifact entry")
    target_rows = _index_unique(graph.get("targets", []), "id", "target")
    targets = {identifier: it["label"] for identifier, it in target_rows.items() if "label" in it}
    if len(targets) != len(target_rows):
        raise BackendError("malformed Bazel target entry")
    sets = _index_unique(graph.get("depSetOfFiles", []), "id", "depSetOfFiles")
    actions = graph.get("actions", [])
    if not isinstance(actions, list):
        raise BackendError("invalid Bazel action list")
    selected = [index for index, action in enumerate(actions)
                if isinstance(action, dict) and action.get("mnemonic") == "RattleVerdict"
                and targets.get(str(action.get("targetId"))) == target]
    if len(selected) != 1:
        raise BackendError("expected exactly one selected verdict producer")
    root = selected[0]
    arguments = actions[root].get("arguments", [])
    if (not isinstance(arguments, list) or len(arguments) < 2 or arguments[1] != "verdict"
            or any(not isinstance(arg, str) or arg.startswith("--checked-logic=") for arg in arguments)
            or arguments.count("--checked-logic") != 1):
        raise BackendError("verdict must identify its actual checked logic")
    logic_index = arguments.index("--checked-logic") + 1
    if logic_index == len(arguments):
        raise BackendError("missing checked logic path")
    logic = arguments[logic_index]
    producers, path_producers, aliases = {}, {}, []
    for index, action in enumerate(actions):
        if not isinstance(action, dict):
            raise BackendError("malformed Bazel action")
        for identifier in action.get("outputIds", []):
            identifier = str(identifier)
            if identifier not in artifacts:
                raise BackendError("missing artifact or ambiguous producer")
            artifact_path = artifacts[identifier]
            previous = producers.get(identifier)
            if previous is None:
                previous = path_producers.get(artifact_path)
            if previous is not None:
                # Real aquery repeats identical Symlink actions. Retain this
                # association, and reject any differing producer definition,
                # even across distinct artifact identifiers for the same path.
                if actions[previous] != action:
                    raise BackendError("ambiguous artifact producer")
                if previous != index:
                    aliases.append({"artifact": artifact_path, "action_indices": [previous, index]})
            producers[identifier] = index
            path_producers[artifact_path] = index

    def input_ids(identifier, visiting=()):
        identifier = str(identifier)
        if identifier not in sets or identifier in visiting:
            raise BackendError("missing or cyclic input set")
        item = sets[identifier]
        result = {str(it) for it in item.get("directArtifactIds", [])}
        if not result <= artifacts.keys():
            raise BackendError("missing input artifact")
        for child in item.get("transitiveDepSetIds", []):
            result.update(input_ids(child, (*visiting, identifier)))
        return result

    ordered, edges, visited, visiting = [], [], set(), set()

    def visit(index):
        if index in visited:
            return
        if index in visiting:
            raise BackendError("cyclic artifact producer DAG")
        visiting.add(index)
        inputs = set()
        for identifier in actions[index].get("inputDepSetIds", []):
            inputs.update(input_ids(identifier))
        for identifier in sorted(inputs, key=artifacts.__getitem__):
            if identifier in producers:
                parent = producers[identifier]
                edges.append({"consumer_action_index": index, "producer_action_index": parent,
                              "artifact": artifacts[identifier]})
                visit(parent)
        visiting.remove(index)
        visited.add(index)
        ordered.append(index)

    visit(root)
    records, caches = [], []
    for index in ordered:
        action = actions[index]
        outputs = [artifacts[str(it)] for it in action.get("outputIds", [])]
        selected_caches = [name for name in outputs if name.endswith(".cache") or name == logic]
        caches.extend(name for name in selected_caches if name not in caches)
        target_id = str(action.get("targetId"))
        if target_id not in targets or "mnemonic" not in action:
            raise BackendError("missing action target or mnemonic")
        records.append({"index": index, "target": targets[target_id],
                        "mnemonic": action["mnemonic"], "action_key": action.get("actionKey"),
                        "outputs": outputs, "kernel_cache_outputs": selected_caches})
    if logic not in caches:
        raise BackendError("checked logic has no reachable producer")
    return {"kind": "actual-verdict-producer-dag-kernel-inputs", "target": target,
            "selected_root_action_index": root, "actions": records, "edges": edges,
            "identical_producer_aliases": aliases,
            "kernel_inputs": [logic] + [name for name in caches if name != logic]}
