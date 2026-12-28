"""Instantiate driver specifications on a compiler inventory, never a proof verdict."""

from copy import deepcopy
from driver_paths import HERE, ROOT, native
import argparse
from collections import Counter, defaultdict, deque
import json
from pathlib import Path
import tomllib

import cpp_contracts

from cpp_contracts.rust_frontend.coverage import DependencyGraph, inventory_workspace, validate_coverage
from cpp_contracts.verification import ProofTools
from cpp_contracts.verification.temporal import ModelClaim, verify_safety_model


PACKAGES = {"scylla", "scylla_cql", "scylla_cql_core", "scylla_macros"}
ERRORS = json.loads((HERE / "public_errors.json").read_text())
ROW_ERROR = "scylla::client::pager::NextRowError"

DECLARATIONS = native("public-laws")
PROGRESS = DECLARATIONS["progress"]
STATE = DECLARATIONS["state"]
SELECTORS = DECLARATIONS["selectors"]
TRANSLATION = "scylla::errors::TranslationError"


def errors(row, expected, family):
    """Check error type independently of arm coverage, including async traits."""
    error = row["return_error"]
    result = return_shape(row).removeprefix("async ")
    actual = error["name"] if error else "" if "Result<" in result or result.endswith("::Result") else None
    if actual != expected:
        raise ValueError(f"changed fallibility or error type: {row['name']}")
    if error:
        if error["variants"] != list(ERRORS[actual]):
            raise ValueError(f"unreviewed error variants: {row['name']}")
        return {**error, "variants": list(error["variants"])}
    if row["name"].endswith(" as futures::Stream>::poll_next"):
        return {"name": ROW_ERROR, "variants": list(ERRORS[ROW_ERROR]), "non_exhaustive": True}
    if row["name"].endswith("::translate_address") and "errors::TranslationError" in result:
        return {"name": TRANSLATION, "variants": list(ERRORS[TRANSLATION]), "non_exhaustive": True}
    if family == "ByteIterator":
        name = "scylla_cql_core::frame::frame_errors::LowLevelDeserializationError"
        return {"name": name, "variants": list(ERRORS[name]), "item": True}
    if family in ("RowIterator", "UdtIterator"):
        return {"result_type": "scylla_cql_core::deserialize::DeserializationError", "item": True}
    if actual == "":
        return {"result_type": result}
    return None


def return_shape(row):
    """Read the outer return type without mistaking a callback's arrow for it."""
    sig = row["signature"]
    depth = 1
    for index in range(sig.index("fn(") + 3, len(sig)):
        depth += (sig[index] == "(") - (sig[index] == ")")
        if depth == 0:
            suffix = sig[index + 1:]
            if suffix and not suffix.startswith(" -> "):
                break
            return ("async " if row["async"] else "") + (suffix[4:] if suffix else "()")
    raise ValueError(f"malformed compiler signature: {sig}")


def operation(row):
    name = row["name"]
    kind = row["kind"]
    if name not in SELECTORS:
        raise ValueError(f"missing qualified selector: {name}")
    family, law, error_type, expected_shape = SELECTORS[name]
    mode = "synchronous"
    error = None
    if kind in ("AssocFn", "Fn") and family not in ("constructor", "constant"):
        signature = row["signature"]
        if row["async"] or "Future<Output =" in signature:
            mode = "future"
        if name.endswith(" as futures::Stream>::poll_next"):
            mode = "stream"
        error = errors(row, error_type, family)
        if return_shape(row) != expected_shape:
            raise ValueError(f"changed return shape: {name} expected {expected_shape}")
    elif not ((kind.startswith("Ctor(") and family == "constructor")
              or (kind.startswith(("Const ", "AssocConst ")) and family == "constant")):
        raise ValueError(f"root kind disagrees with contract: {name} ({kind})")
    return {
        "name": name, "kind": kind, "law": family, "unit": row["unit"], "source": row["source"],
        "return_shape": expected_shape, "signature": row.get("signature"), "documentation": row.get("docs"),
        "requires": law["requires"] or "Well-typed inputs satisfying the documented domain and Rust ownership rules.",
        "mode": mode, "success": law["result"], "errors": error,
        "failure": (law["failure"] or "Return the actual failed stage's error with its payload. Preserve the effect frame.") if error else None,
        "frame": "Only the listed effects and ownership transfers in the signature are permitted, including on early exit.",
        **deepcopy(DECLARATIONS["lifecycle"][name][mode]),
    }


def contexts(profile, graph):
    """Find a shortest public witness for each reachable opaque helper.

    These roots have no independent call surface. Each invocation inherits
    the constraints of its actual enclosing operation, even on another path.
    """
    defs = profile["definitions"]
    queue = deque(k for k in profile["roots"] if k in defs and defs[k]["kind"] in ("AssocFn", "Fn"))
    previous = dict.fromkeys(queue)
    while queue:
        key = queue.popleft()
        for edge in sorted(graph.edges.get(key, ())):
            if edge not in previous:
                previous[edge] = key
                queue.append(edge)
    return previous


def profile_specs(profile):
    graph = DependencyGraph(profile)
    previous = contexts(profile, graph)
    defs = profile["definitions"]
    aliases = defaultdict(list)
    for alias in profile["reexports"]:
        aliases[alias["target"]].append(alias)
    specs = {}
    names = Counter()
    for key in profile["roots"]:
        exports = aliases[key]
        if key not in defs:
            if not exports or any(a["kind"] not in {"Struct", "Enum", "Trait", "Mod", "TyAlias"} for a in exports):
                raise ValueError(f"missing callable: {key}")
            entry = {"mode": "alias", "identity": "Same target type, trait or module with no runtime action."}
        elif defs[key]["kind"] == "Closure":
            witness = [key]
            while previous[witness[-1]] is not None:
                witness.append(previous[witness[-1]])
            entry = {"mode": "nested", "name": defs[key]["name"], "source": defs[key]["source"],
                     "unit": defs[key]["unit"], "public_path": witness[::-1],
                     "requires": "Resume only in the creating operation's state and preserve its value, effect and cleanup obligations."}
        else:
            row = defs[key]
            unit = profile["invocations"][row["unit"]]
            name = row["name"]
            names[row["unit"], name] += 1
            # rustc renders both BigInt versions with the same display path.
            # Their DefPathHash keys, and hence instantiated contracts, differ.
            limit = (2 if "num_bigint::BigInt" in name and
                     {"num-bigint-03", "num-bigint-04"} <= set(unit["features"]) else 1)
            if names[row["unit"], name] > limit:
                raise ValueError(f"ambiguous operation: {name}")
            entry = operation(row)
        specs[key] = {"exports": exports, **entry}
    if set(specs) != graph.roots:
        raise ValueError("missing public specifications")
    stream_errors = {r["name"].rsplit("::", 1)[-1] for r in defs.values()
                     if r["name"].startswith(ROW_ERROR + "::") and r["kind"].startswith("Ctor(")}
    if stream_errors != set(ERRORS[ROW_ERROR]):
        raise ValueError("incomplete stream error mapping")
    return {
        "profile": profile["id"],
        "units": {k: {field: invocation[field] for field in ("crate_name", "target_triple", "features")}
                  for k, invocation in profile["invocations"].items()},
        "counts": dict(Counter(s["mode"] for s in specs.values())),
        "roots": specs,
    }


def specification(inventory):
    validate_coverage(inventory)
    if set(inventory["packages"]) != PACKAGES:
        raise ValueError("need all four driver crates")
    return {
        "kind": "driver-public-specification", "inventory": inventory["fingerprint"],
        "revision": inventory["source_revision"], "outside_selection": inventory["unexamined"],
        "progress_premises": PROGRESS, "error_conditions": ERRORS, "implementation": "unproved",
        "profiles": [profile_specs(profile) for profile in inventory["profiles"]],
    }


def check_bindings(spec, inventory):
    """Check each instantiated field against its independent normative rule."""
    for source, instantiated in zip(inventory["profiles"], spec["profiles"], strict=True):
        audit(source, instantiated)
    expected = specification(inventory)
    if spec != expected:
        for profile, wanted in zip(spec["profiles"], expected["profiles"], strict=True):
            if profile["roots"] != wanted["roots"]:
                for key in sorted(set(profile["roots"]) | set(wanted["roots"])):
                    if profile["roots"].get(key) != wanted["roots"].get(key):
                        raise ValueError(f"missing or inconsistent contract: {profile['profile']}/{key}")
        raise ValueError("inventory, scope, profile or proof status changed")


# Independent lower bound on effects. Only known calls and their local
# callable dependencies are inspected. Open trait dispatch and external
# implementations still need the explicit callback premises.
PRIMITIVES = {
    "rng": {"uuid::v4::<impl uuid::Uuid>::new_v4", "rand::rng", "rand::random",
            "rand::Rng::random_range", "rand::Rng::random", "rand::prelude::IteratorRandom::choose",
            "rand::prelude::IndexedRandom::choose", "rand::prelude::SliceRandom::shuffle"},
    "timer": {"tokio::time::sleep", "tokio::time::sleep_until", "tokio::time::timeout",
              "tokio::time::interval", "tokio::time::Interval::tick"},
    "clock": {"std::time::Instant::now", "std::time::SystemTime::now", "tokio::time::Instant::now"},
    "workers": {"tokio::spawn", "tokio_util::task::TaskTracker::spawn",
                "tokio_util::task::TaskTracker::spawn_blocking"},
    "wake": {"std::task::Waker::wake", "std::task::Waker::wake_by_ref",
             "tokio::sync::Notify::notify_one", "tokio::sync::Notify::notify_waiters"},
    "dns": {"tokio::net::lookup_host", "std::net::ToSocketAddrs::to_socket_addrs"},
}


def required_effects(definitions):
    """Propagate finite sets of observed primitives through nested and recursive calls."""
    tags = {symbol: name for name, symbols in PRIMITIVES.items() for symbol in symbols}
    callers = defaultdict(set)
    required = defaultdict(set)
    for key, row in definitions.items():
        for edge in row.get("uses", ()):
            if edge["kind"] not in ("call", "function-item", "nested-body"):
                continue
            target = edge.get("target")
            if target in definitions:
                callers[target].add(key)
            symbol = edge["detail"].partition(" Binder ")[0]
            if symbol in tags:
                required[key].add(tags[symbol])
    queue = deque(required)
    while queue:
        key = queue.popleft()
        for parent in callers[key]:
            if not required[key] <= required[parent]:
                required[parent].update(required[key])
                queue.append(parent)
    return required


def audit(profile, row):
    """Check cross-field obligations without reference to the law generator."""
    roots = set(profile["roots"])
    if set(row["roots"]) != roots:
        raise ValueError("missing or extra public root")
    if row["profile"] != profile["id"]:
        raise ValueError("different compiler profile")
    observed = required_effects(profile["definitions"])
    for key, op in row["roots"].items():
        source = profile["definitions"].get(key)
        if source is None:
            if op["mode"] != "alias" or not op["exports"]:
                raise ValueError("unbound alias")
            continue
        if op["name"] != source["name"] or op["unit"] != source["unit"]:
            raise ValueError("different compiler definition")
        if source["kind"] == "Closure":
            path = op["public_path"]
            if path[0] not in roots or path[-1] != key or len(path) < 2:
                raise ValueError("missing creation context")
            continue
        if source["kind"] in ("Fn", "AssocFn"):
            actual = return_shape(source)
            if op["return_shape"] != actual or actual != SELECTORS[source["name"]][3]:
                raise ValueError(f"changed return shape: {key}")
        if not all(op.get(k) for k in ("requires", "success", "frame", "cancellation", "cleanup")):
            raise ValueError(f"missing guarantee: {key}")
        effects = set(op["effects"])
        if effects != op["transitions"].keys() or not effects <= STATE.keys():
            raise ValueError(f"hidden effect: {key}")
        missing = observed[key] - effects
        if missing:
            raise ValueError(f"unaccounted compiler effects for {op['name']}: {sorted(missing)}")
        required = {"local"} | effects.intersection(PROGRESS)
        if "timer" in effects:
            required.add("clock")
        if effects.intersection({"attempts", "wire"}):
            required.add("transport")
        if op["mode"] in ("future", "stream"):
            required.add("scheduling")
        if not required <= set(op["progress_if"]) <= PROGRESS.keys():
            raise ValueError(f"missing progress assumption: {key}")
        if bool(op["errors"]) != bool(op["failure"]):
            raise ValueError(f"failure with no corresponding outcome: {key}")
        concrete = source.get("return_error")
        if concrete and op["errors"] != concrete:
            raise ValueError(f"error arms differ from Rust: {key}")
        if op["errors"] and "variants" in op["errors"]:
            guards = ERRORS[op["errors"]["name"]]
            if set(op["errors"]["variants"]) != guards.keys() or not all(guards.values()):
                raise ValueError(f"unguarded failure: {key}")
        # No admission implies no request. Issuing a request creates a
        # retirement obligation even when the caller drops the future.
        if op["name"].startswith("scylla::client::") and "attempts" in effects:
            if not {"admission", "wire", "callbacks"} <= effects:
                raise ValueError(f"unaccounted request: {key}")
            if not op["errors"] or "SessionShutDown" not in op["errors"]["variants"]:
                raise ValueError(f"missing closed-session rejection: {key}")
        if op["name"].startswith("scylla::client::") and op["name"].endswith((
                "::query_unpaged", "::query_single_page", "::query_iter", "::batch",
                "::execute_unpaged", "::execute_single_page", "::execute_iter", "::execute_bound_unpaged",
                "::execute_bound_single_page", "::execute_bound_iter", "::use_keyspace", "::get_tracing_info"
        )) and "attempts" in effects and "keyspace" not in effects:
            raise ValueError(f"unaccounted keyspace store: {key}")
        if op["name"].endswith("Session::is_shutdown") and effects:
            raise ValueError("shutdown observation must be read-only")
        if op["name"].endswith("Session::shutdown") and "drain" not in op["progress_if"]:
            raise ValueError("graceful shutdown requires admitted work to finish")


CLAIMS = {
    "stable": "After caller completion every finite suffix preserves the outcome and cannot increase outstanding work.",
    "dropped": "Cancellation can release the caller without removing outstanding attempts.",
    "local_failure": "An immediate failure preserves its payload and incurs no pending retirement.",
    "drain": "Every finite remainder admits a path to zero if each needed retirement is supplied.",
}
MUTANTS = {
    "stable": ("(ended o (suc n)) (ended o n)", "(ended o (suc n)) (ended cancelled n)"),
    "dropped": ("finish cancelled n", "finish cancelled 0"),
    "local_failure": ("finish (failure e) 0", "finish (failure (suc e)) 0"),
    "drain": ("(retire o n) (drain o n)", "(idle o n) (drain o n)"),
}


def prove(output):
    """Prove only the safety model. Do not promote the source binding."""
    tools = ProofTools(Path("/opt/rattle/rattle"), Path("/usr/local/bin/antt"),
                       Path("/usr/local/bin/antt-core"), Path("/usr/local/bin/bazel"))
    lock = Path(cpp_contracts.__file__).resolve().parents[1] / "environment/toolchain.lock.json"
    claims = [ModelClaim(name, conclusion, {"events": "Steps of the PublicApi model."}, {})
              for name, conclusion in CLAIMS.items()]
    model = HERE / "PublicApi.antt"
    positive = verify_safety_model(model, claims, lock, output / "model", tools,
                                   context=(output / "specification.json", Path(__file__)))
    if not positive["passed"]:
        raise RuntimeError("model failed kernel replay")
    for name, (before, after) in MUTANTS.items():
        code = model.read_text()
        if code.count(before) != 1:
            raise ValueError(f"ambiguous model mutation: {name}")
        mutant = output / (name + ".antt")
        mutant.write_text(code.replace(before, after))
        failed = verify_safety_model(mutant, claims, lock, output / name, tools)
        check = failed["elaboration"]
        log = Path(check["log"]).read_text()
        if (check["status"] != "unproved" or not check["exit_code"]
                or not any("TypeMismatch" in line and f"in `{name}`" in line for line in log.splitlines())):
            raise RuntimeError(f"expected a type error for {name}, see {check['log']}")
    print("Model only. Both kernels accepted", list(CLAIMS), "and all altered proofs failed.")


def capture(features, defaults):
    from exit_evidence import CLEANUP_OBSERVERS

    packages = sorted(p.replace("_", "-") for p in PACKAGES)
    inventory = inventory_workspace(ROOT / "Cargo.toml", packages=packages,
                                    features=features, no_default_features=not defaults,
                                    cleanup_observers=CLEANUP_OBSERVERS)
    if inventory["source_dirty"] is not False or not inventory["source_revision"]:
        raise ValueError("capture needs a clean driver commit")
    return inventory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    create = actions.add_parser("capture", help="Build both profiles and instantiate specifications.")
    options = create.add_mutually_exclusive_group()
    options.add_argument("--feature", action="append", default=[], help="crate/feature, repeatable")
    options.add_argument("--all-features", action="store_true")
    create.add_argument("--no-default-features", action="store_true")
    replay = actions.add_parser("replay", help="Check against a clean independent compiler rebuild.")
    proof = actions.add_parser("prove", help="Check the abstract lifecycle in the proof container.")
    for action in (create, replay, proof):
        action.add_argument("output", type=Path)
    args = parser.parse_args()
    output = args.output.resolve()
    coverage = output / "coverage.json"
    path = output / "specification.json"
    if args.action == "capture":
        features = args.feature
        if args.all_features:
            packages = [p.replace("_", "-") for p in PACKAGES]
            features = [p + "/" + f for p in packages
                        for f in tomllib.loads((ROOT / p / "Cargo.toml").read_text()).get("features", {})]
        output.mkdir(parents=True)
        inventory = capture(features, not args.no_default_features)
        spec = specification(inventory)
        coverage.write_text(json.dumps(inventory) + "\n")
        path.write_text(json.dumps(spec, indent=2) + "\n")
    inventory = json.loads(coverage.read_text())
    if args.action == "replay":
        selected = inventory["unexamined"]["features"]["except"]
        validate_coverage(inventory, replay=capture(selected["requested"], selected["default_switch"]))
    spec = json.loads(path.read_text())
    check_bindings(spec, inventory)
    print("Inventory", spec["revision"], "implementation", spec["implementation"])
    for profile in spec["profiles"]:
        print(profile["profile"], len(profile["roots"]), profile["counts"])
    if args.action == "prove":
        prove(output)


if __name__ == "__main__":
    main()
