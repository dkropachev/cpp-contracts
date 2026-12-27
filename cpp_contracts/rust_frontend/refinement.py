"""Plan and check Rust async proof obligations. A complete plan proves nothing."""

from copy import deepcopy
from graphlib import TopologicalSorter
import hashlib
from pathlib import Path
import re

from ..shared.schema import canonical_digest, unit_fingerprint
from .extract import PINNED_NIGHTLY


def rust_source(bundle, unit, frame=None):
    """Select an extracted Rust definition, optionally one of its coroutine bodies."""
    profile, = [p for p in bundle["profiles"] if p["id"] == unit["profile_id"]]
    receipt = unit["source_receipt"]
    freshness = unit["freshness"]
    if bundle["kind"] == "rust-function-inventory":
        invocation = bundle["invocation"]
        selected = unit in profile["definitions"] and canonical_digest(receipt) == unit["receipt_sha256"]
    else:
        invocation = bundle["metadata"]
        selected = (bundle["language"] == "rust" and unit in profile["units"]
                    and unit_fingerprint(unit) == unit["unit_fingerprint"])
    if (not selected or profile["status"] != "extracted"
            or profile["input_fingerprint"] != freshness["profile_input_fingerprint"]
            or bundle["frontend"]["implementation_fingerprint"] != freshness["frontend_fingerprint"]):
        raise ValueError("expected an unchanged compiler-selected Rust unit")
    if frame is not None and not any(canonical_digest(frame) == canonical_digest(f) for f in receipt["coroutines"]):
        raise ValueError("coroutine outside the selected definition")
    body = receipt if frame is None else frame
    return deepcopy({
        "compiler": bundle["frontend"]["compiler_identity"],
        "profile_id": profile["id"],
        "profile": {**profile["configuration"], "workspace_sources": invocation["workspace_sources"]},
        "target_id": unit["target_id"], "def_path": body["def_path"], "def_hash": body["def_hash"],
        "body_sha256": canonical_digest({"receipt": body, "mir": freshness["ir_fingerprint"]}),
        "source_sha256": freshness["source_fingerprint"],
        "dependencies_sha256": freshness["dependency_fingerprint"],
        "frontend_sha256": freshness["frontend_fingerprint"],
        "profile_sha256": freshness["profile_input_fingerprint"],
        "source_revision": bundle["source_revision"], "source_dirty": bundle["source_dirty"],
        "unit_sha256": unit["unit_fingerprint"],
    })


def _name(value):
    if type(value) is not str or not value.strip():
        raise ValueError("expected a nonempty name or statement")
    return value


def _digest(value):
    if not re.fullmatch("[0-9a-f]{64}", _name(value)):
        raise ValueError("expected a SHA-256 identity")


def _fields(row, names):
    if type(row) is not dict or row.keys() != set(names):
        raise ValueError(f"expected exactly {sorted(names)}")


def _table(rows, *, empty=False):
    if type(rows) is not dict or not (empty or rows):
        raise ValueError("missing or invalid name table")
    for name in rows:
        _name(name)
    return rows.items()


def _names(values, *, empty=False):
    if type(values) is not list or not (empty or values) or len({_name(v) for v in values}) != len(values):
        raise ValueError("expected distinct names")
    return set(values)


def _check_source(source):
    _fields(source, ("compiler", "profile_id", "profile", "target_id", "def_path", "def_hash",
                     "body_sha256", "source_sha256", "unit_sha256", "dependencies_sha256",
                     "frontend_sha256", "profile_sha256", "source_revision", "source_dirty"))
    if source["source_revision"] is not None:
        _name(source["source_revision"])
    if source["source_dirty"] is not None and type(source["source_dirty"]) is not bool:
        raise ValueError("invalid source dirty flag")
    for key in ("profile_id", "target_id", "def_path", "def_hash"):
        _name(source[key])
    for key in ("body_sha256", "source_sha256", "unit_sha256", "dependencies_sha256",
                "frontend_sha256", "profile_sha256"):
        _digest(source[key])
    compiler, profile = source["compiler"], source["profile"]
    if (compiler["toolchain"] != PINNED_NIGHTLY or compiler["target_triple"] != profile["target_triple"]
            or profile["profile_name"] not in ("dev", "release")):
        raise ValueError("unsupported Rust compiler or profile")
    for key in ("overflow_checks", "debug_assertions", "no_default_features"):
        if type(profile[key]) is not bool:
            raise ValueError("invalid Rust configuration flag")
    if type(profile["pointer_width"]) is not int or profile["pointer_width"] not in (16, 32, 64):
        raise ValueError("invalid pointer width")
    _names(profile["features"], empty=True)
    _name(compiler["rustc"])
    _name(profile["mir_stage"])
    _digest(compiler["driver_sha256"])
    _digest(profile["rustc_args_sha256"])


def _check_system(system, operations=None):
    _fields(system, ("states", "initial", "terminal", "transitions", "fairness"))
    states = _names(system["states"])
    if _name(system["initial"]) not in states:
        raise ValueError("unknown initial state")
    for state, label in _table(system["terminal"], empty=True):
        if state not in states:
            raise ValueError("unknown terminal state")
        _name(label)
    outgoing, used = set(), set()
    for _, edge in _table(system["transitions"], empty=True):
        if operations is None:
            _fields(edge, ("from", "to", "event"))
            _name(edge["event"])
        else:
            _fields(edge, ("from", "to", "event", "operation"))
            if edge["event"] is not None:
                _name(edge["event"])
            used.add(_name(edge["operation"]))
        outgoing.add(_name(edge["from"]))
        if _name(edge["to"]) not in states:
            raise ValueError("unknown transition target")
    if outgoing != states - system["terminal"].keys():
        raise ValueError("expected outgoing transitions exactly at nonterminal states")
    if operations is not None and used != operations.keys():
        raise ValueError("unknown or missing concrete operation")
    for _, edges in _table(system["fairness"], empty=True):
        if not _names(edges, empty=True) <= system["transitions"].keys():
            raise ValueError("unknown fairness edge")
    return states


def _graph(spec):
    """Generate a closed dependency graph from the selected systems and claim policy."""
    nodes = {}

    def add(name, *requires, owner="driver"):
        nodes[name] = {"owner": owner, "requires": sorted(set(requires))}

    for tool in spec["tools"]:
        add("tool:" + tool, owner="tool")
    tools = list(nodes)
    for name, premise in spec["premises"].items():
        add("premise:" + name, owner=premise["owner"])
    for source in spec["sources"]:
        add("source:" + source, *tools)
    add("initial", *("source:" + s for s in spec["sources"]))
    concrete = spec["concrete"]
    steps = []
    for name, edge in concrete["transitions"].items():
        operation = spec["operations"][edge["operation"]]
        prefix = "source:" if operation["owner"] == "driver" else "premise:"
        # Even for an external operation, proving the call-site simulation is driver work.
        add("step:" + name, "initial", prefix + operation["binding"])
        steps.append("step:" + name)
    for state in concrete["terminal"]:
        add("terminal:" + state, "initial")
    add("safety", "initial", *steps, *("terminal:" + s for s in concrete["terminal"]))
    if any(c["kind"] == "progress" for c in spec["claims"].values()):
        add("internal-progress", "safety")
        add("fair-continuation", "safety", *("premise:" + k for k in concrete["fairness"]))
        add("fairness-projection", "fair-continuation", "internal-progress")
    for name, claim in spec["claims"].items():
        add("trigger:" + name, "safety")
        add("model:" + name, *tools, *("premise:" + p for p in claim["allowed_premises"]))
        deps = ["claim:" + lemma for lemma in claim.get("lemmas", [])]
        if claim["kind"] == "progress":
            deps.append("fairness-projection")
        add("claim:" + name, "trigger:" + name, "model:" + name, *deps)
    return nodes


def make_obligations(*, sources, operations, claims, concrete, abstract, abstraction, premises, tools):
    """Construct a versioned JSON plan independent of the caller's policy objects."""
    spec = deepcopy({
        "kind": "rust-async-refinement", "schema_version": 1,
        "sources": sources, "operations": operations, "claims": claims, "premises": premises,
        "tools": tools, "concrete": concrete, "abstract": abstract, "abstraction": abstraction,
    })
    spec["obligations"] = _graph(spec)
    return spec


def _validate(spec, policy):
    _fields(spec, ("schema_version", "kind", "sources", "operations", "claims", "premises",
                   "tools", "concrete", "abstract", "abstraction", "obligations"))
    if (spec["kind"] != "rust-async-refinement" or type(spec["schema_version"]) is not int
            or spec["schema_version"] != 1):
        raise ValueError("unknown refinement schema")
    for field, selected in policy.items():
        if canonical_digest(selected) != canonical_digest(spec[field]):
            raise ValueError(f"{field} differ from independent selection")
    for _, source in _table(spec["sources"]):
        _check_source(source)
    for _, digest in _table(spec["tools"]):
        _digest(digest)
    premises = spec["premises"]
    for _, premise in _table(premises, empty=True):
        _fields(premise, ("owner", "statement"))
        _name(premise["statement"])
        if premise["owner"] not in ("library", "environment"):
            raise ValueError("only external premises are permitted")
    drivers = set()
    for name, op in _table(spec["operations"]):
        _fields(op, ("owner", "binding"))
        binding = _name(op["binding"])
        if op["owner"] == "driver":
            if binding not in spec["sources"] or name in premises:
                raise ValueError("driver operation must bind to source and cannot be assumed")
            drivers.add(name)
        elif binding not in premises or op["owner"] != premises[binding]["owner"]:
            raise ValueError("external operation needs a matching contract or premise")
    if not drivers:
        raise ValueError("missing driver operation")
    concrete = _check_system(spec["concrete"], spec["operations"])
    abstract = _check_system(spec["abstract"])
    _fields(spec["abstraction"], concrete)
    if not all(_name(target) in abstract for target in spec["abstraction"].values()):
        raise ValueError("unknown abstraction target")
    if not spec["concrete"]["fairness"].keys() <= premises.keys():
        raise ValueError("concrete fairness needs external premises")
    for _, claim in _table(spec["claims"]):
        keys = {"kind", "trigger", "outcome", "allowed_premises"}
        _fields(claim, keys | ({"lemmas"} if "lemmas" in claim else set()))
        if claim["kind"] not in ("safety", "progress", "lemma"):
            raise ValueError("unknown claim kind")
        if not (_names(claim["trigger"]) | _names(claim["outcome"])) <= abstract:
            raise ValueError("unknown claim state")
        if not _names(claim["allowed_premises"], empty=True) <= premises.keys():
            raise ValueError("unknown claim premise")
        for lemma in _names(claim.get("lemmas", []), empty=True):
            if spec["claims"][lemma]["kind"] != "lemma":
                raise ValueError("expected supporting lemma")


def _dependencies(spec):
    nodes = spec["obligations"]
    for _, node in _table(nodes, empty=True):
        _fields(node, ("owner", "requires"))
        if not _names(node["requires"], empty=True) <= nodes.keys():
            raise ValueError("unresolved proof dependency")
    order = TopologicalSorter({n: row["requires"] for n, row in nodes.items()}).static_order()
    used = {}
    for name in order:
        row = nodes[name]
        used[name] = set().union(*(used[d] for d in row["requires"]))
        if name.startswith("premise:"):
            used[name].add(name.removeprefix("premise:"))
    if nodes != _graph(spec):
        raise ValueError("missing or changed obligation, owner or dependency")
    for name, claim in spec["claims"].items():
        if used["claim:" + name] != set(claim["allowed_premises"]):
            raise ValueError(f"unapproved premise required by {name}")


def check_obligations(spec, *, sources, operations, claims, premises):
    """Check the graph against independent inputs, without accepting any proof status.

    The caller must also rederive the concrete relation and external semantics
    before a proof can be applied to a selected Rust execution.
    """
    report = {
        "kind": "rust-async-obligations", "schema_version": 1, "status": "unsupported",
        "guarantee_level": "obligations-only", "passed": False, "source_correspondence": "unproved",
    }
    try:
        policy = dict(sources=sources, operations=operations, claims=claims, premises=premises)
        _validate(spec, policy)
        verifier = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        fingerprint = canonical_digest({"verifier": verifier, "spec": spec})
        report.update(status="unproved", verifier=verifier, fingerprint=fingerprint)
        _dependencies(spec)
        nodes = spec["obligations"]
        report.update(
            status="complete",
            open_obligations=sorted(n for n, row in nodes.items() if row["owner"] == "driver"),
            claims={name: {
                **deepcopy(claim), "model_status": "unproved", "source_correspondence": "unproved",
                "fingerprint": canonical_digest({"plan": fingerprint, "claim": name}),
            } for name, claim in spec["claims"].items()},
        )
    except (KeyError, TypeError, ValueError, RecursionError) as exc:
        report["reason"] = str(exc)
    return report
