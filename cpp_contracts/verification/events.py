"""Check production event traces and the associated wake transfer in both kernels."""

from copy import deepcopy
import inspect
import json
from pathlib import Path

from ..rust_frontend import event_machine, event_memory, event_object, event_paths, frame, refinement
from ..rust_frontend.event_object import require
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import file_hash


MODULES = [Path(__file__).with_name(n + ".antt") for n in ("Events", "Memory")]
OPERATIONS = ("submit poll take check release restore destroy dispose error request capacity "
              "claim slot lock fence observe close scan extract clone replace unlock wake").split()


def _path(events):
    result = "stop"
    for e in reversed(events):
        require(e in OPERATIONS, "unknown event")
        result = f"({e} {result})"
    return result


def _bool(value):
    require(type(value) is bool, "non-Boolean observation")
    return "true" if value else "false"


def _number(value):
    require(type(value) is int and 0 <= value < 256, "invalid event tag")
    return str(value)


def certificate(facts, theorem):
    lines = [
        "pub mod Events", "pub mod Memory",
        "from Prim.Native.Nat use ℕ", "from std.Bool use So, Bool, true, false",
        "from std.Path use ◌≡◌, refl",
        "from events.Memory use Interference, project_bit, unique_claim, reusable, Locks, skipped, "
        "register_first, scan_first, coherence, handoff, resolved, visibility",
        "from events.Events use " + ", ".join(OPERATIONS) +
        ", stop, valid, pending, success, failed, panicked, cancel, live, capture, boxed, spent, "
        "install, register, receive, resolve, duplicate, Attempt, Bounded, Succeeds, progress",
    ]
    goals = {}

    def goal(name, signature, proof="refl"):
        goals[name] = signature
        lines.extend((f"pub {name} : {signature}", f"{name} = {proof}"))

    for operation, law, outcome in (("claim", "unique_claim", "true"), ("clear", "reusable", "false")):
        observed = _bool({"or": True, "and": False}[facts[operation]["operation"]])
        goal(operation + "Projection", f"(old final : Bool) → Interference (project_bit true {observed} old) final "
             f"→ final ≡ {outcome}", law)
    goal("retryProgress", "(run : ℕ → Attempt) → (bound i : ℕ) → Bounded run bound i → Succeeds run i", "progress")
    left, right = (_bool(facts["sc"][side]) for side in ("install", "shutdown"))
    goal("publication", "(first closed : Bool) → (locks : Locks) → "
         f"So (coherence {left} {right} first closed locks) → So (handoff closed locks) → "
         "So (resolved closed locks)", "visibility")
    for i, order in enumerate(facts["orders"]):
        locks = {None: "skipped", "register": "register_first", "scan": "scan_first"}[order["first_lock"]]
        require(order["right_observes"] is (locks != "skipped"), "incorrect lock observation")
        first = _bool({"left": True, "right": False}[order["first_fence"]])
        closed = _bool(order["left_observes"])
        goal(f"permitted{i}", f"So (coherence {left} {right} {first} {closed} {locks})")
        goal(f"handoff{i}", f"So (handoff {closed} {locks})")
        goal(f"resolved{i}", f"So (resolved {closed} {locks})",
             f"publication {first} {closed} {locks} permitted{i} handoff{i}")
    for i, state in enumerate(("capture", "spent", "spent", "boxed", "live", "live")):
        goal(f"cancel{i}", f"So (cancel {state} {_path(facts['cancel'][i])})")
    for i, first in enumerate(("true", "false")):
        for exit_kind in ("pending", "success", "failed", "panicked"):
            record = facts["poll"][i][exit_kind]
            goal(f"poll{i}{exit_kind}", f"So (valid {first} {exit_kind} {_number(facts['resume'])} "
                 f"{_number(record['tag'])} {_path(record['events'])})")
    for i, observed in enumerate(("false", "true")):
        for key, rule in (("register", "register " + observed), ("receive", "receive"), ("install", "install"),
                          ("resolve", "resolve false " + observed), ("shutdown", "resolve true " + observed),
                          ("lateReply", "duplicate false"), ("lateShutdown", "duplicate true")):
            goal(f"slot{i}{key}", f"So ({rule} {_path(facts[key][i]['events'])})")
    return trace.render_certificate(lines, goals, theorem)


def lower_handoff(graph, facts, identities):
    """Split off one finite machine prefix from each observable driver step."""
    inputs = deepcopy(graph)
    inputs["tools"].update(identities)
    concrete = inputs["concrete"]
    states, edges = concrete["states"], concrete["transitions"]
    # The instruction interpreter reports a finite path for each case.
    # Successful resolution observes register under the lock. Wake, delivery
    # and scheduling remain separately observable after that point.
    mapping = {
        "register.register": [facts["register"][0]],
        "register.replace": [facts["register"][1]],
        "register.ready": facts["receive"],
        "poll.pending": [p["pending"] for p in facts["poll"]],
        "frame.cancel": [dict(events=facts["cancel"][4])],
        "resolve.duplicate": facts["lateReply"],
        "shutdown.duplicate": facts["lateShutdown"],
    }
    for role in ("resolve", "shutdown"):
        mapping[role + "." + role] = facts[role]
        mapping[role + ".wake"] = [facts[role][1]]
    used = set()
    for key, edge in list(edges.items()):
        operation = edge["operation"]
        if inputs["operations"][operation]["owner"] != "driver":
            continue
        cases = mapping[operation]
        require(cases and all(row["events"] for row in cases), "empty machine simulation")
        used.add(operation)
        source = edge["from"]
        mid = "internal." + key
        # The prefix has no observable effect. The only exit takes the
        # same public step, preserving both justice sets on that exit.
        states.append(mid)
        inputs["abstraction"][mid] = inputs["abstraction"][source]
        edges[mid] = dict(edge, event=None, to=mid)
        edge["from"] = mid
    require(used == mapping.keys(), "incomplete machine operation mapping")
    inputs["tools"]["machine-cases"] = canonical_digest(mapping)
    return inputs


def _binding(spec, derive, lock, tools):
    from ..executable.target_x86_64 import decoder, elf_obj
    from ..rust_frontend import rlib

    files = [Path(module.__file__) for module in (event_machine, event_memory, event_object, event_paths, frame,
             refinement, trace, transfer, decoder, elf_obj, rlib)]
    files.extend([Path(inspect.getsourcefile(derive)), Path(__file__), *MODULES])
    return dict(spec=canonical_digest(spec), lock=file_hash(lock), tools=transfer._identity(lock, tools),
                implementation={p.name: file_hash(p) for p in files})


def verify_events(derive, lock, output, tools):
    """The trusted adapter must freshly select both Rust and machine paths."""
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    spec = derive()
    binding = _binding(spec, derive, lock, tools)
    theorem = "checked_" + canonical_digest(binding)
    report = dict(kind="rust-object-events", binding=binding, theorem="events." + theorem,
                  kernels={}, premises=spec["premises"], passed=False)
    (root / "spec.json").write_text(json.dumps(spec, indent=2) + "\n")
    transfer.check_certificate(report, root, tools, theorem, certificate(spec["facts"], theorem),
                               project="events", modules=MODULES)

    def handoff():
        return lower_handoff(spec["handoff"], spec["facts"], {"machine": binding["spec"]})

    plan = refinement.make_obligations(**handoff())
    progress = transfer.verify_transfer(plan, lock, root / "progress", tools, derive=handoff)
    require(progress["passed"], "machine progress transfer failed: " + str(progress.get("reason")))
    require(_binding(derive(), derive, lock, tools) == binding, "changed event inputs")
    transfer.check_certificate_freshness(progress, root / "progress")
    transfer.check_certificate_freshness(report, root)
    report.update(passed=True, status="conditional", progress=progress["fingerprint"],
                  fairness=plan["concrete"]["fairness"], handoff_premises=plan["premises"])
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
