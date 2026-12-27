"""Rust memory rules on compiler-selected normal paths. See docs/rust-concurrency.md."""

from .effects import trace_effects
from .synchronization import check_mutex_guards, publication_pair

U64 = (1 << 64) - 1
ATOMIC = "std::sync::atomic::Atomic::<u64>::"
ORDER = "std::sync::atomic::Ordering"


def rmw(event, receiver, word, bit):
    """Linearize a one-bit RMW at its immediate predecessor in modification order."""
    if (type(word) is not int or not 0 <= word <= U64 or type(bit) is not int
            or not 0 < bit <= U64 or bit & (bit - 1)):
        raise ValueError("expected a u64 and a one-hot u64 mask")
    if event == ("call", "core", ATOMIC + "fetch_or", receiver, ("u64", bit),
                 ("construct", ORDER, "Acquire")):
        return word, word | bit
    for mask in (("Not", ("u64", bit)), ("u64", U64 ^ bit)):
        if event == ("call", "core", ATOMIC + "fetch_and", receiver, mask,
                     ("construct", ORDER, "Release")):
            return word, word & ~bit
    raise ValueError("unsupported atomic receiver, ordering, operation or mask")


def guarded_paths(graph, *, exclude=None, panic_prefixes=False):
    """Identify guard acquisition, direct borrows and release by event index.

    Only exclude paths independently proved infeasible.
    The caller must still interpret the *entire* event sequence. In particular
    a projection obtained through deref_mut must stay inside the critical section.
    With panic_prefixes, a live guard at a panic boundary has released=None.
    """
    checked = check_mutex_guards(graph, panic_prefixes=panic_prefixes)
    if checked["status"] != "checked":
        raise ValueError(checked["reason"])
    paths = trace_effects(graph, stop_at_backedge=True)["paths"]
    witnesses = {tuple(p["blocks"]): p["guards"] for p in checked["paths"]}
    if exclude is not None:
        paths = [p for p in paths if not exclude(p)]
    for path in paths:
        if not panic_prefixes and not path["returned"] and "backedge" not in path:
            raise ValueError("incomplete guarded path")
        calls = [i for i in path["blocks"] if graph["blocks"][i]["kind"] in ("call", "drop")]
        indices = [i for i, e in enumerate(path["events"]) if e[0] in ("call", "drop")]
        positions = dict(zip(calls, indices, strict=True))
        path["guards"] = [
            {"mutex": g["mutex"], "acquired": positions[g["lock"]] + 1,
             "released": positions[g["release"]] if "release" in g else None,
             "uses": [positions[u] for u in g["uses"]]}
            for g in witnesses[tuple(path["blocks"])]
        ]
    return paths


def publication_orders(register, scan):
    """Enumerate the two SC orders, coherence constraints and mutex handoffs.

    As in publication_pair the left side registers, the right side scans.
    The caller binds the locations and same mutex, checks registration reads
    under lock, and checks the scan locks iff it sees publication.
    """
    pair = publication_pair(register, scan)
    if pair["status"] not in ("conditional", "violated"):
        raise ValueError("unsupported publication order")
    executions = []
    for row in pair["permitted"]:
        if not row["right_observes"]:
            executions.append(dict(row, first_lock=None))
            continue
        executions.append(dict(row, first_lock="register"))
        # When scan releases first, the closing write happens before
        # registration reads the flag. Coherence excludes a stale read.
        if row["left_observes"]:
            executions.append(dict(row, first_lock="scan"))
    return executions


def scan_words(observations, *, quiescent=None):
    """Check a failed scan using returned loads, optionally against a stable snapshot.

    A quiescent snapshot requires all modifications to happen-before the
    corresponding loads. Concurrent reads are deliberately not a snapshot.
    """
    observations = tuple(observations)
    stable = observations if quiescent is None else tuple(quiescent)
    if (not observations or observations != stable
            or any(type(v) is not int or not 0 <= v <= U64 for v in (*observations, *stable))):
        raise ValueError("missing or inconsistent word observations")
    if any(v != U64 for v in observations):
        return "candidate"
    return "observed-full" if quiescent is None else "exhausted"
