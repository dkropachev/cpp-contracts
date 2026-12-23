"""Derive checker inputs from an actual Bazel producer DAG, without proof claims."""

from .actions import BackendError


def kernel_cache_closure(graph, *, target="//:checked"):
    """Retain every proof-cache output reachable from the selected verdict.

    This is artifact association, not a theorem or a proof-completeness verdict.
    Missing mathematical dependencies, resource failures and axioms must still
    be rejected by the real checker. No files are copied, filtered or checked.
    Paths are relative to the original Bazel execution root.
    """
    fragments = {str(it["id"]): it for it in graph.get("pathFragments", [])}

    def path(identifier, visiting=()):
        identifier = str(identifier)
        if identifier not in fragments or identifier in visiting:
            raise BackendError("missing or cyclic artifact path")
        item = fragments[identifier]
        label = item["label"]
        if not isinstance(label, str) or not label or "/" in label or label in {".", ".."}:
            raise BackendError("noncanonical artifact path")
        parent = item.get("parentId")
        return (path(parent, (*visiting, identifier)) + "/" if parent else "") + label

    artifacts = {str(it["id"]): path(it["pathFragmentId"]) for it in graph.get("artifacts", [])}
    targets = {str(it["id"]): it["label"] for it in graph.get("targets", [])}
    sets = {str(it["id"]): it for it in graph.get("depSetOfFiles", [])}
    actions = graph.get("actions", [])
    selected = [index for index, action in enumerate(actions)
                if action.get("mnemonic") == "RattleVerdict"
                and targets.get(str(action.get("targetId"))) == target]
    if len(selected) != 1:
        raise BackendError("expected exactly one selected verdict producer")
    root = selected[0]
    arguments = actions[root].get("arguments", [])
    if (not isinstance(arguments, list) or len(arguments) < 2 or arguments[1] != "verdict"
            or arguments.count("--checked-logic") != 1):
        raise BackendError("verdict must identify its actual checked logic")
    logic_index = arguments.index("--checked-logic") + 1
    if logic_index == len(arguments):
        raise BackendError("missing checked logic path")
    logic = arguments[logic_index]
    producers, aliases = {}, []
    for index, action in enumerate(actions):
        for identifier in action.get("outputIds", []):
            identifier = str(identifier)
            if identifier not in artifacts:
                raise BackendError("missing artifact or ambiguous producer")
            if identifier in producers:
                previous = producers[identifier]
                # Real aquery repeats identical Symlink actions. Retain this
                # association, and reject any differing producer definition.
                if actions[previous] != action:
                    raise BackendError("ambiguous artifact producer")
                aliases.append({"artifact": artifacts[identifier], "action_indices": [previous, index]})
            producers[identifier] = index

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
        records.append({"index": index, "target": targets[str(action["targetId"])],
                        "mnemonic": action["mnemonic"], "action_key": action.get("actionKey"),
                        "outputs": outputs, "kernel_cache_outputs": selected_caches})
    if logic not in caches:
        raise BackendError("checked logic has no reachable producer")
    return {"kind": "actual-verdict-producer-dag-kernel-inputs", "target": target,
            "selected_root_action_index": root, "actions": records, "edges": edges,
            "identical_producer_aliases": aliases,
            "kernel_inputs": [logic] + [name for name in caches if name != logic]}
