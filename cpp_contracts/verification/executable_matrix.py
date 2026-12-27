"""Join live Cargo inventories to Linux load images. No proof reuse between requests."""

from collections import Counter, defaultdict
import json

from ..rust_frontend import coverage, runtime_link
from ..rust_frontend.static_link import require
from ..shared.schema import canonical_digest
from . import loaded_tag, profiles, replay, transfer
from .check import file_hash


def capture(manifest, space, request, *, prime, predicate, link, cleanup_observers=None):
    """Call link(profile, target) before deleting each private Cargo target."""
    features = request["features"]
    defaults = request["defaults"]
    require(type(defaults) is bool and features == sorted(set(features))
            and set(features) <= set(space["axes"]), "outside stable request space")
    inventory = coverage._inventory(
        manifest, space["packages"], features, not defaults, False, profiles.PROFILES,
        incremental=True, unit_graph=True, prime_incremental=prime,
        scalar_roots=[predicate], link=link, cleanup_observers=cleanup_observers)
    coverage.validate_coverage(inventory)
    require(inventory["source_revision"] and inventory["source_dirty"] is False
            and inventory["cargo_inputs"] == space["inputs"]
            and inventory["unexamined"]["features"]["except"] == dict(default_switch=defaults, requested=features),
            "dirty or different Cargo selection")
    for profile in inventory["profiles"]:
        profiles._check_configuration(profile, inventory["packages"], True)
        replay._current_sources(manifest.parent, dict(inventory, profile=profile))
    return inventory


def bind_entry(folder, build, runtime, proof):
    """Reconcile retained files with the live proof, never a user-supplied success flag."""
    spec = json.loads((folder / "spec.json").read_text())
    require(spec["build"] == build and spec["unit"]["source_receipt"]["profile_name"] == build["profile"],
            "different profile or request")
    require(spec["runtime"] == canonical_digest(runtime)
            == canonical_digest(json.loads((folder.parent / "link.json").read_text()))
            and spec["executable"] == runtime["image"]["sha256"] == proof["executable_sha256"]
            and runtime["image"]["sha256"] == file_hash(folder.parent / "image/session"),
            "different linked executable or dependency")
    require(proof == json.loads((folder / "report.json").read_text()) and proof["passed"] is True
            and proof["binding"]["spec"] == canonical_digest(spec)
            and proof["theorem"] == "loaded.checked_" + canonical_digest(proof["binding"])
            and proof["premises"] == spec["premises"] == loaded_tag.PREMISES
            and proof["entry"] == "conditional" and proof["executable"] == "unproved"
            and all(proof[k] == spec[k] for k in ("definition", "instance", "symbol"))
            and proof["variants"] == spec["source"]["tags"], "missing loaded predicate theorem")
    return transfer.certificate_digest(folder, proof, loaded_tag.PROJECT)


def index(profile, directory, runtime, build, proof, *, required):
    """A text symbol is a candidate placement only. Keep missing, shared and inlined copies open."""
    require(build["inventory"] == canonical_digest(profile) and build["profile"] == profile["id"],
            "different compiler inventory")
    certificate = bind_entry(directory / "proof", build, runtime, proof)
    _, symbols, *_ = runtime_link._table((directory / "image/session").read_bytes())
    instances = {}
    emitted = defaultdict(list)
    for key, item in sorted(profile["instances"].items()):
        require(key == item["unit"] + ":" + canonical_digest(item["symbol"]), "different compiler symbol")
        emitted[item["definition"]].append(key)
        position = symbols.get(item["symbol"])
        checked = key == proof["instance"]
        if checked:
            placement = runtime["placements"]["tag"]
            require(item["definition"] == proof["definition"] and item["symbol"] == proof["symbol"]
                    and position == (placement["address"], placement["length"]), "different linked predicate")
        instances[key] = dict(symbol=item["symbol"], kind=item["kind"], definition=item["definition"],
                              text=position, outcome="conditional" if checked else "unproved")
    roots = {}
    seen = Counter()
    for key in profile["roots"]:
        raw = profile["definitions"].get(key)
        name = raw["name"] if raw else None
        linked = [i for i in emitted[key] if instances[i]["text"]]
        if name in required:
            seen[name] += 1
            require(linked, "missing required symbol for " + name)
        checked = key == proof["definition"]
        if checked:
            require(emitted[key] == linked == [proof["instance"]], "unverified predicate copy")
        roots[key] = dict(name=name, instances=emitted[key], linked=linked,
                          outcome="conditional" if checked else "unsupported" if not raw or raw["lowering_error"]
                          else "unproved", certificate=certificate if checked else None)
    require(seen == Counter(required) and proof["definition"] in roots, "missing required public operation")
    return dict(build=build, image=proof["executable_sha256"], premises=proof["premises"],
                runtime_obligations=runtime["open_obligations"], roots=roots, instances=instances,
                text_symbols=len(symbols), linked_instances=sum(bool(i["text"]) for i in instances.values()),
                outcomes=Counter(r["outcome"] for r in roots.values()), executable="unproved")


def totals(space, requests, cells):
    """Raw Cargo spellings stay distinct. A resolver class or identical body cannot transfer evidence."""
    for request in requests:
        require(request.keys() == {"features", "defaults"} and type(request["defaults"]) is bool
                and request["features"] == sorted(set(request["features"]))
                and set(request["features"]) <= set(space["axes"]), "invalid stable request")
    planned = {(canonical_digest(r), p) for r in requests for p in profiles.PROFILES}
    actual = {(canonical_digest(c["request"]), c["profile"]) for c in cells}
    require(requests and planned == actual and len(actual) == len(cells) == 2 * len(requests)
            and space["requests"] == 1 << (1 + len(space["axes"])), "missing or duplicate executable cell")
    for cell in cells:
        require(cell["build"]["request"] == cell["request"] and cell["build"]["profile"] == cell["profile"]
                and cell["executable"] == "unproved" and cell["runtime_obligations"] == runtime_link.OPEN
                and sum(cell["outcomes"].values()) == cell["roots"] and cell["outcomes"]["conditional"] == 1,
                "unchecked matrix verdict or missing operation")
    total = len(profiles.PROFILES) * space["requests"]
    return dict(stable_cells=total, selected_cells=len(actual), missing_cells=total - len(actual),
                roots=sum(c["roots"] for c in cells), outcomes=sum((Counter(c["outcomes"]) for c in cells), Counter()),
                excluded_targets=space["extensions"], unstable=space["unstable"], transferred=0,
                whole_executable="unproved", complete=False)
