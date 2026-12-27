"""Check a partition of Cargo requests. Resolution alone grants no proof credit."""

from collections import Counter
import gzip
import json
import os
from pathlib import Path
import re
import subprocess

from ..rust_frontend.extract import PINNED_NIGHTLY, _cargo_metadata, _toolchain_info
from ..rust_frontend.features import feature_space, library_command, resolve_units
from ..shared.schema import canonical_digest
from .profiles import PROFILES


def _partition_counts(space):
    """Count preimages by union of singleton closures, independently of the branch counter."""
    effects = [frozenset(v) for v in space["implications"].values()]
    defaults = frozenset().union(*(space["implications"][axis] for axis in space["axes"]
                                   if axis.endswith("/default")))
    effects.append(defaults)
    # Process overlapping effects together. Disjoint components multiply,
    # including the two spellings of a default switch with no effect.
    components = []
    for effect in effects:
        members = [effect]
        domain = effect
        for previous, group in components[:]:
            if previous & effect:
                components.remove((previous, group))
                domain |= previous
                members.extend(group)
        components.append((domain, members))

    external = frozenset(space["external_axes"])
    buckets = {frozenset(): (1, 1)}
    for _, members in components:
        closures = Counter({frozenset(): 1})
        for effect in members:
            # Both the off and on contributions must be accumulated. Several
            # different requests can already include every implied feature.
            for flags, count in list(closures.items()):
                closures[flags | effect] += count
        requests, classes = Counter(), Counter()
        for flags, count in closures.items():
            requests[flags & external] += count
            classes[flags & external] += 1
        buckets = {left | right: (raw * requests[right], distinct * classes[right])
                   for left, (raw, distinct) in buckets.items() for right in requests}
    if (sum(raw for raw, _ in buckets.values()) != space["requests"]
            or sum(distinct for _, distinct in buckets.values()) != space["candidate_classes"]):
        raise ValueError("inconsistent Cargo feature partition")
    return buckets


def _projection(graph, space, expected):
    """Strip only selected root feature vectors. They are recovered from the local closure."""
    roots = {}
    for index in graph["roots"]:
        unit = graph["units"][index]
        if unit["platform"] not in (None, space["target"]) or unit["mode"] != "build":
            raise ValueError("unexpected Cargo target or mode")
        if unit["pkg_id"] not in space["package_ids"]:
            raise ValueError("unexpected Cargo package")
        roots[index] = space["package_ids"][unit["pkg_id"]]
    if sorted(roots.values()) != space["packages"]:
        raise ValueError("Cargo resolved different library roots")
    actual = {package + "/" + feature for i, package in roots.items()
              for feature in graph["units"][i]["features"]}
    if actual != expected:
        raise ValueError("Cargo root features differ from the local closure")
    units = list(graph["units"])
    varying = {f.split("/")[0] for f in space["axes"]}
    for i, unit in enumerate(units):
        if i in roots:
            units[i] = dict(unit, features=[])
        elif space["package_ids"].get(unit["pkg_id"]) in varying:
            # A second feature-bearing host copy or a build script may see
            # a different set. This reduction does not model such units.
            raise ValueError("multiple Cargo units for a feature-bearing package")
    return canonical_digest(dict(graph, units=units))


def _closure(space, flags, defaults):
    if type(defaults) is not bool or not set(flags) <= set(space["axes"]):
        raise ValueError("request outside the stable partition")
    return {target for axis in space["axes"]
            if axis in flags or (defaults and axis.endswith("/default"))
            for target in space["implications"][axis]}


def resolve_feature_partition(manifest_path, output, *, packages, unstable):
    """Resolve all dependency switch combinations and check the local forwarding model."""
    manifest = Path(manifest_path).resolve(strict=True)
    root = Path(_cargo_metadata(manifest, PINNED_NIGHTLY)["workspace_root"])
    space = feature_space(manifest, packages=packages, unstable=unstable)
    compiler = _toolchain_info()
    if compiler["version_info"]["host"] != space["target"]:
        raise ValueError("unsupported host for feature partition")
    cargo = subprocess.check_output(["cargo", "+" + PINNED_NIGHTLY, "-vV"], text=True)
    buckets = _partition_counts(space)
    directory = Path(output).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    env = {**os.environ, "CARGO_INCREMENTAL": "0"}
    profiles = {}
    for profile in PROFILES:
        signatures = {}
        rows = []

        def probe(flags, defaults=False):
            command = library_command(manifest, root / "build/.probe", space["packages"],
                                      profile, sorted(flags), defaults)
            graph = resolve_units(command, root, env)
            expected = _closure(space, flags, defaults)
            signature = _projection(graph, space, expected)
            external = frozenset(expected.intersection(space["external_axes"]))
            if signatures.setdefault(external, signature) != signature:
                raise ValueError("dependency projection differs for equivalent Cargo requests")
            digest = canonical_digest(graph)
            with gzip.open(directory / (digest + ".json.gz"), "wt") as stream:
                json.dump(graph, stream)
            rows.append(dict(features=sorted(flags), defaults=defaults, graph=digest,
                             projection=signature))
            return external

        # Every local effect is checked independently against Cargo. No two
        # resolution templates may hide a dependency difference.
        for effects, (requests, classes) in sorted(buckets.items(), key=lambda row: sorted(row[0])):
            if probe(effects) != effects:
                raise ValueError("external feature selection is not closed")
            rows[-1].update(requests=requests, classes=classes)
        probe([], defaults=True)
        for axis in space["axes"]:
            if axis not in space["external_axes"]:
                probe([axis])
        profiles[profile] = dict(probes=rows, dependency_selections=len(buckets),
                                 distinct_projections=len(set(signatures.values())),
                                 resolution_classes=space["candidate_classes"])
    if space != feature_space(manifest, packages=space["packages"], unstable=space["unstable"]):
        raise ValueError("workspace changed during feature resolution")
    report = dict(kind="rust-feature-partition", schema_version=1, space=space, profiles=profiles,
                  compiler=compiler["raw_version"], cargo=cargo,
                  whole_driver="unproved", source_proofs=0, executable_preservation="not-claimed")
    (directory / "partition.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def _read_graph(directory, digest):
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("invalid Cargo graph digest")
    with gzip.open(directory / (digest + ".json.gz"), "rt") as stream:
        graph = json.load(stream)
    if canonical_digest(graph) != digest:
        raise ValueError("retained Cargo graph differs from replay")
    return graph


def projected_units(output, partition, *, profile, features, defaults):
    """Instantiate a resolution template with the requested root feature vectors."""
    space = partition["space"]
    selected = _closure(space, set(features), defaults)
    external = sorted(selected.intersection(space["external_axes"]))
    template, = (probe for probe in partition["profiles"][profile]["probes"]
                 if "requests" in probe and probe["features"] == external)
    graph = _read_graph(Path(output), template["graph"])
    for index in graph["roots"]:
        unit = graph["units"][index]
        prefix = space["package_ids"][unit["pkg_id"]] + "/"
        unit["features"] = sorted(flag[len(prefix):] for flag in selected if flag.startswith(prefix))
    if _projection(graph, space, selected) != template["projection"]:
        raise ValueError("Cargo graph projection differs from the partition")
    return graph


def validate_feature_partition(output, *, replay):
    """Bind all retained unit graphs to an independent Cargo replay."""
    root = Path(output).resolve()
    retained = json.loads((root / "partition.json").read_text())
    if (set(replay["profiles"]) != set(PROFILES) or replay["whole_driver"] != "unproved"
            or replay["source_proofs"] != 0 or canonical_digest(retained) != canonical_digest(replay)):
        raise ValueError("feature partition differs from replay")
    for profile in PROFILES:
        for row in replay["profiles"][profile]["probes"]:
            graph = _read_graph(root, row["graph"])
            if graph != projected_units(root, retained, profile=profile, features=row["features"],
                                        defaults=row["defaults"]):
                raise ValueError("Cargo template differs from the observed graph")


def feature_aliases(space, *, features, defaults):
    """Enumerate exactly the raw requests with a given local feature closure."""
    target = _closure(space, set(features), defaults)
    # Only a member of the target can be requested. Consider larger effects
    # first and discard a branch when its remaining union cannot reach target.
    effects = space["implications"]
    axes = sorted(target, key=lambda axis: (len(effects[axis]), axis))
    available = [set()]
    for axis in axes:
        available.append(available[-1].union(effects[axis]))

    def visit(end, chosen, active):
        if not target <= active | available[end]:
            return
        if not end:
            yield tuple(sorted(chosen))
            return
        axis = axes[end - 1]
        yield from visit(end - 1, chosen, active)
        yield from visit(end - 1, chosen + (axis,), active.union(effects[axis]))

    for switch in space["default_switch"]:
        initial = _closure(space, set(), switch)
        if initial <= target:
            for flags in visit(len(axes), (), initial):
                yield switch, flags
