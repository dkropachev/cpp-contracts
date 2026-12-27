"""Check paired Cargo feature requests and group only replayed, identical claims."""

from collections import Counter
import json
from pathlib import Path

from ..rust_frontend.features import check_artifacts, feature_space, library_command
from ..shared.schema import canonical_digest
from .profiles import PROFILES, validate_profiles, verify_profiles


def _claim_identity(manifest, spec, proof):
    """Ignore only the feature spelling and digests derived from that spelling."""
    profile = manifest["profile"]
    # Stripping arbitrary options could identify different compiler invocations.
    # Cargo places the two selection options at the very end of the command.
    command = profile["command"][:]
    if command[-2:-1] == ["--features"]:
        del command[-2:]
    if command[-1:] == ["--no-default-features"]:
        command.pop()
    shared = dict(manifest)
    domain = dict(shared["unexamined"]["features"])
    del domain["except"]
    shared["unexamined"] = dict(shared["unexamined"], features=domain)
    shared["profile"] = dict(profile, command=command)
    obligations = {k: v for k, v in spec.items() if k != "manifest"}
    binding = {k: v for k, v in proof["binding"].items() if k != "spec"}
    return canonical_digest([shared, obligations, binding, proof["premises"]])


def _check_member(manifest, space, request, shared):
    """The stable domain and workspace inputs apply to every matrix member."""
    profile = manifest["profile"]
    selection = manifest["unexamined"]["features"]["except"]
    path = profile["command"][profile["command"].index("--manifest-path") + 1]
    command = library_command(path, "<target>",
                              [manifest["packages"][k]["package"] for k in sorted(manifest["packages"])],
                              profile["id"], request["features"], request["defaults"])
    if (selection != {"requested": request["features"], "default_switch": request["defaults"]}
            or command != profile["command"]):
        raise ValueError("feature request differs from the observed Cargo command")
    graph = profile["unit_graph"]
    check_artifacts(graph, profile["artifacts"])
    roots = [graph["units"][i] for i in graph["roots"]]
    if sorted(u["pkg_id"] for u in roots) != sorted(space["package_ids"]):
        raise ValueError("selected library roots differ from the feature space")
    primary = {space["package_ids"][u["pkg_id"]] + "/" + flag
               for u in roots for flag in u["features"]}
    effective = set()
    for invocation in manifest["profile"]["invocations"].values():
        if not invocation["crate_hash"]:
            raise ValueError("missing expanded crate hash")
        package = manifest["packages"][invocation["crate_name"]]["package"]
        effective.update(package + "/" + f for f in invocation["features"])
        for path, digest in invocation["inputs"].items():
            if path.startswith("<workspace>/") and shared.setdefault(path, digest) != digest:
                raise ValueError(f"workspace input changed between feature selections: {path}")
    common = {key: manifest[key] for key in ("compiler", "cargo", "source_revision", "source_dirty",
                                             "frontend", "packages", "cargo_inputs")}
    if manifest["cargo_inputs"] != space["inputs"] or shared.setdefault("workspace", common) != common:
        raise ValueError("workspace or toolchain changed between feature selections")
    expected = set(request["features"])
    if request["defaults"]:
        expected.update(f for f in space["axes"] if f.endswith("/default"))
    if not expected <= primary <= effective <= set(space["axes"]):
        raise ValueError("resolved package features outside the stable selection")


def _classify(folder, profile, space, request, shared):
    """Bind the class to the exact manifest and contracts checked by both kernels."""
    manifest = json.loads((folder / "manifest.json").read_text())
    spec = json.loads((folder / "spec.json").read_text())
    proof = json.loads((folder / "report.json").read_text())
    _check_member(manifest, space, request, shared)
    if (spec["profile"] != folder.name or manifest["profile"]["id"] != folder.name
            or set(spec["requested"]) != set(proof["claims"])
            or canonical_digest(manifest) != spec["manifest"]
            or spec["manifest"] != profile["manifest"]
            or canonical_digest(spec) != proof["binding"]["spec"]
            or proof["source_correspondence"] != "replayed"
            or set(proof["kernels"]) != {"new", "proved"}
            or proof["status"] != "checked" or spec["gaps"]):
        raise ValueError("unverified feature member")
    return _claim_identity(manifest, spec, proof)


def _selection(space, defaults, features):
    features = sorted(set(features))
    if type(defaults) is not bool or not set(features) <= set(space["axes"]):
        raise ValueError("request outside the declared stable feature space")
    return dict(defaults=defaults, features=features)


def verify_feature_matrix(manifest_path, toolchain_lock, output, tools, *, packages, unstable,
                          requests, contracts):
    """Run a bounded slice or the raw domain. Every member builds independently."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    space = feature_space(manifest_path, packages=packages, unstable=unstable)
    rows, shared = {}, {}
    for defaults, features in requests:
        request = _selection(space, defaults, features)
        key = canonical_digest(request)
        if key in rows:
            raise ValueError("duplicate feature request")
        folder = root / key
        pair = verify_profiles(manifest_path, toolchain_lock, folder, tools, packages=space["packages"],
                               contracts=contracts, features=request["features"],
                               no_default_features=not defaults)
        row = rows[key] = dict(request=request, pair=pair, classes={})
        for name, profile in pair["profiles"].items():
            if profile["status"] == "checked":
                identity = _classify(folder / name, profile, space, request, shared)
                row["classes"][name] = identity
    if not rows:
        raise ValueError("empty feature matrix")
    if feature_space(manifest_path, packages=space["packages"], unstable=space["unstable"]) != space:
        raise ValueError("workspace changed during feature matrix")
    report = _summarize(space, rows)
    (root / "matrix.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def _summarize(space, rows):
    classes = {p: {r["classes"][p] for r in rows.values() if p in r["classes"]} for p in PROFILES}
    results = {profile: dict(Counter(row["pair"]["profiles"][profile]["status"]
                                    for row in rows.values())) for profile in PROFILES}
    remaining = space["requests"] - len(rows)
    checked = bool(rows) and all(row["pair"]["passed"] and set(row["classes"]) == set(PROFILES)
                                 for row in rows.values())
    return {
        "kind": "rust-feature-matrix", "schema_version": 1,
        "space": space, "members": rows, "unexamined_requests": remaining,
        "outcomes": results, "checked_classes": {p: len(cs) for p, cs in classes.items()},
        "selection_passed": checked, "all_requests_passed": checked and not remaining,
        "whole_driver": "unproved", "executable_preservation": "not-claimed",
    }


def validate_feature_matrix(output, *, replay):
    """Require a fresh matrix result and recheck retained compiler and kernel evidence."""
    root = Path(output).resolve()
    retained = json.loads((root / "matrix.json").read_text())
    if (not replay["selection_passed"] or replay["whole_driver"] != "unproved"
            or canonical_digest(retained) != canonical_digest(replay)):
        raise ValueError("feature matrix differs from successful replay")
    space, rows = retained["space"], retained["members"]
    if canonical_digest(_summarize(space, rows)) != canonical_digest(retained):
        raise ValueError("feature coverage totals differ from the retained members")
    shared = {}
    for key, row in rows.items():
        request = _selection(space, **row["request"])
        if key != canonical_digest(request):
            raise ValueError("feature request differs from its key")
        validate_profiles(root / key, replay=row["pair"])
        for profile in PROFILES:
            member = row["pair"]["profiles"][profile]
            identity = _classify(root / key / profile, member, space, request, shared)
            if identity != row["classes"][profile]:
                raise ValueError("feature class differs from the retained evidence")
