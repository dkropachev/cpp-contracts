"""Count Cargo requests and inspect the resolver's actual library unit graphs."""

from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import os
import subprocess

from .extract import PINNED_NIGHTLY, RustExtractionError, RustToolError, _cargo_metadata, _file_sha256


def _normalize_path(value, prefixes):
    """Replace one directory prefix while preserving the entire relative name."""
    for prefix, token in prefixes:
        if value == prefix or value.startswith(prefix + "/"):
            return token + value[len(prefix):]
    return value


def _normalize_package_id(package_id, root):
    """Cargo path IDs have a source URI followed by a package fragment."""
    source, separator, fragment = package_id.partition("#")
    prefix = "path+" + root.as_uri()
    return _normalize_path(source, [(prefix, "path+<workspace>")]) + separator + fragment


def _implications(packages, axes):
    """Only use unconditional feature forwarding to selected normal dependencies.

    These implications give candidate classes for scheduling. Cargo and the
    compiler must still check the members before any proof grouping.
    """
    paths = {str(Path(p["manifest_path"]).parent): name for name, p in packages.items()}
    edges = {name: {name} for name in axes}
    # Every expression that is not a simple local implication can change
    # the external unit graph. Keep its controlling switch in the probe set.
    external = set()
    for name, package in packages.items():
        local = {d["rename"] or d["name"]: paths[d["path"]] for d in package["dependencies"]
                 if d["kind"] is None and not d["optional"] and not d["target"]
                 and d.get("path") in paths}
        for flag, enables in package["features"].items():
            source = name + "/" + flag
            if source not in edges:
                continue
            for expression in enables:
                dep, sep, feature = expression.partition("/")
                target = (local.get(dep, "") + "/" + feature) if sep else (name + "/" + dep)
                if target in edges:
                    edges[source].add(target)
                else:
                    external.add(source)
    for middle in edges:
        for implied in edges.values():
            if middle in implied:
                implied.update(edges[middle])
    return {axis: sorted(implied) for axis, implied in edges.items()}, sorted(external)


def _branches(implications, remaining):
    # The map is reflexive and transitively closed. Enabling an axis
    # forces its consequences on. Disabling it forces its antecedents off.
    axis = max(sorted(remaining), key=lambda name: len(implications[name]))
    forced = remaining.intersection(implications[axis])
    excluded = {name for name in remaining if axis in implications[name]}
    return remaining - excluded, remaining - forced, forced


def _count(implications):
    @lru_cache(maxsize=4096)
    def count(remaining):
        if not remaining:
            return 1
        off, on, _ = _branches(implications, remaining)
        return count(off) + count(on)

    return count(frozenset(implications))


def _representatives(implications, remaining, enabled):
    if not remaining:
        yield False, tuple(sorted(enabled))
        return
    off, on, forced = _branches(implications, remaining)
    yield from _representatives(implications, off, enabled)
    yield from _representatives(implications, on, enabled | forced)


def feature_space(manifest_path, *, packages, unstable):
    """Describe the exact raw domain. Implication counts grant no proof credit."""
    manifest = Path(manifest_path).resolve(strict=True)
    metadata = _cargo_metadata(manifest, PINNED_NIGHTLY)
    root = Path(metadata["workspace_root"])
    selected = {p["name"]: p for p in metadata["packages"] if p["name"] in packages}
    if not selected or len(selected) != len(packages):
        raise ValueError("select distinct workspace packages")
    declared = {f"{name}/{feature}" for name, p in selected.items() for feature in p["features"]}
    unstable = set(unstable)
    if not unstable <= declared or any(s.endswith("/default") for s in unstable):
        raise ValueError("unknown or default feature in extension list")
    axes = sorted(declared - unstable)
    inputs = {root / "Cargo.toml", root / "Cargo.lock", *[Path(p["manifest_path"]) for p in selected.values()]}
    implications, external = _implications(selected, axes)
    space = {
        "packages": sorted(selected), "axes": axes, "unstable": sorted(unstable),
        "target": "x86_64-unknown-linux-gnu", "extensions": "all other targets and unstable features",
        "inputs": {str(p.relative_to(root)): _file_sha256(p) for p in sorted(inputs)},
        "implications": implications, "external_axes": external, "default_switch": [False, True],
        "package_ids": {_normalize_package_id(p["id"], root): name
                        for name, p in selected.items()},
        "requests": 1 << (len(axes) + 1),
    }
    # Explicit package/default axes represent every effect of the
    # default switch. It doubles raw requests without adding closed sets.
    space["candidate_classes"] = _count(space["implications"])
    return space


def feature_requests(space, *, representatives=False):
    """Yield (defaults enabled, explicitly requested axes) in deterministic order."""
    axes = space["axes"]
    if representatives:
        # Request the entire implied set explicitly, with default expansion off.
        yield from _representatives(space["implications"], frozenset(axes), frozenset())
    else:
        for mask in range(space["requests"]):
            yield bool(mask >> len(axes)), tuple(v for i, v in enumerate(axes) if mask & (1 << i))


def library_command(manifest, target, packages, profile, features, defaults):
    """Use the same library selection when probing and compiling."""
    command = [
        "cargo", "+" + PINNED_NIGHTLY, "build", "--locked", "--lib",
        "--manifest-path", str(manifest), "--target-dir", str(target),
        "--profile", profile, "--message-format=json-render-diagnostics",
    ]
    for package in packages:
        command.extend(["-p", package])
    if not defaults:
        command.append("--no-default-features")
    if features:
        command.extend(["--features", ",".join(features)])
    return command


def probe_features(manifest_path, *, packages, profile, features, defaults):
    """Resolve a candidate without compiling or awarding proofs."""
    manifest = Path(manifest_path).resolve(strict=True)
    root = Path(_cargo_metadata(manifest, PINNED_NIGHTLY)["workspace_root"])
    command = library_command(manifest, root / "build" / ".probe", packages, profile,
                              sorted(set(features)), defaults)
    return resolve_units(command, root, {**os.environ, "CARGO_INCREMENTAL": "0"})


def resolve_units(command, root, env):
    # The pinned nightly supports --unit-graph for the exact build. Unlike
    # workspace-wide metadata it excludes unrelated dev/test dependencies.
    result = subprocess.run([*command, "-Z", "unstable-options", "--unit-graph"], cwd=root,
                            text=True, capture_output=True, env=env)
    if result.returncode:
        raise RustToolError(f"Cargo unit resolution failed: {result.stderr.strip()}")
    graph = json.loads(result.stdout)
    if graph["version"] != 1 or not graph["roots"]:
        raise RustExtractionError("unsupported Cargo unit graph")
    home = Path(os.environ.get("CARGO_HOME", "~/.cargo")).expanduser()
    for unit in graph["units"]:
        unit["pkg_id"] = _normalize_package_id(unit["pkg_id"], root)
        path = unit["target"]["src_path"]
        unit["target"]["src_path"] = _normalize_path(path, ((str(root), "<workspace>"),
                                                           (str(home), "<cargo-home>")))
    _validate_indices(graph)
    return graph


def check_artifacts(graph, artifacts):
    """Reconcile all library, proc macro and build-script compile events."""
    def key(package, crate, kind, features, profile):
        return (package, crate, tuple(kind), tuple(sorted(features)), profile["opt_level"],
                profile["debug_assertions"], profile["overflow_checks"])

    def unit_key(unit):
        return key(unit["pkg_id"], unit["target"]["name"], unit["target"]["kind"],
                   unit["features"], unit["profile"])

    observed = Counter(key(a["package_id"], a["crate"], a["kind"], a["features"], a["profile"])
                       for a in artifacts)
    expected = Counter(unit_key(u) for u in graph["units"] if u["mode"] == "build")
    if expected != observed:
        raise RustExtractionError("resolved units and compiler artifacts differ")
    for index in graph["roots"]:
        if type(index) is not int or not 0 <= index < len(graph["units"]):
            raise RustExtractionError("invalid Cargo root index")
    roots = Counter(unit_key(graph["units"][i]) for i in graph["roots"])
    selected = Counter(key(a["package_id"], a["crate"], a["kind"], a["features"], a["profile"])
                       for a in artifacts if a["selected"])
    if (roots - selected or {key[:3] for key in roots} != {key[:3] for key in selected}
            or len(graph["roots"]) != len({key[:3] for key in selected})):
        raise RustExtractionError("missing or duplicate selected Cargo root")
    _validate_indices(graph)


def _validate_indices(graph):
    if not graph["roots"] or len(graph["roots"]) != len(set(graph["roots"])):
        raise RustExtractionError("missing or duplicate selected Cargo root")
    reached = set()
    pending = graph["roots"][:]
    while pending:
        index = pending.pop()
        if type(index) is not int or not 0 <= index < len(graph["units"]):
            raise RustExtractionError("invalid Cargo dependency index")
        if index not in reached:
            reached.add(index)
            pending.extend(edge["index"] for edge in graph["units"][index]["dependencies"])
    if len(reached) != len(graph["units"]):
        raise RustExtractionError("unreachable Cargo unit")
