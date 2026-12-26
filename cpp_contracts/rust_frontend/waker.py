"""Transfer notification for one live, owned wait at a selected await site."""

import json
from pathlib import Path

from ..verification.check import file_hash
from ..verification.trace import check_concrete_progress
from ..verification.transfer import verify_transfer
from .extract import extract_rust_shared_input
from .refinement import make_obligations
from .waker_paths import check_paths


def _system(states, steps):
    fairness = {
        name: [k for k, e in steps.items() if e["from"] != state or e["to"] != state]
        for name, state in (("delivery", "issued.waiting"), ("scheduler", "runnable.waiting"))
    }
    return dict(states=list(states), initial="poll", terminal={"ready": "ready", "cancelled": "cancelled"},
                transitions=steps, fairness=fairness)


def _protocol():
    """Independent legal observations for a single Pending / Ready handoff.

    Only an issued wake can be delivered. Delivery spends the notification,
    and only the resulting runnable state permits a scheduled repoll.
    """
    allowed = {
        "poll": dict(register="suspending", resolve="direct", shutdown="direct"),
        "suspending": dict(pending="waiting", resolve="invoke.suspending", shutdown="invoke.suspending"),
        "waiting": dict(delay="waiting", cancel="cancelled", spurious="replacing",
                        resolve="invoke.waiting", shutdown="invoke.waiting"),
        "replacing": dict(replace="suspending", resolve="active", shutdown="active"),
        "active": dict(ready="ready", wake="direct"),
        "direct": dict(ready="ready"),
        "invoke.suspending": dict(pending="invoke.waiting", wake="issued.suspending"),
        "invoke.waiting": dict(cancel="cancelled", spurious="active", wake="issued.waiting"),
        "issued.suspending": dict(pending="issued.waiting", deliver="runnable.suspending"),
        "issued.waiting": dict(deliver="runnable.waiting", spurious="direct", cancel="cancelled",
                               delay="issued.waiting", duplicate="issued.waiting"),
        "runnable.suspending": dict(pending="runnable.waiting"),
        "runnable.waiting": dict(cancel="cancelled", delay="runnable.waiting", duplicate="runnable.waiting",
                                 coalesce="runnable.waiting", repoll="direct"),
        "ready": {},
        "cancelled": {},
    }
    return _system(allowed, {
        src + "." + event: {"from": src, "event": event, "to": dst}
        for src, row in allowed.items() for event, dst in row.items()
    })


def _graph(paths):
    # Alpha-rename task identities at each spurious poll. Only equality with
    # the latest Context matters, since the slot saves at most one Waker.
    edges, operations = {}, {}
    terminal = {"ready": "ready", "cancelled": "cancelled"}
    phases = dict(poll="poll", direct="direct", **terminal)
    premises = {
        "mutex": dict(owner="library", statement=(
            "The same unpoisoned mutex grants exclusive access and publishes on handoff.")),
        "acquisition": dict(owner="environment", statement=(
            "A live contender eventually acquires the selected mutex.")),
        "context": dict(owner="library", statement=(
            "Context identifies the polling task. Clone and clone_from preserve the "
            "source task. Library calls and drops terminate normally without reentry.")),
        "executor": dict(owner="environment", statement=(
            "Polls and cancellation are exclusive. The executor may spuriously poll, "
            "change tasks or coalesce notifications, preserving a pending runnable bit.")),
        "delivery": dict(owner="environment", statement=(
            "An invoked wake eventually reaches the live target task or it is already runnable.")),
        "scheduler": dict(owner="environment", statement=(
            "The executor eventually polls a continuously runnable live future. "
            "Workers executing finite synchronous sections get CPU time.")),
    }

    def add(src, event, dst, binding):
        op = binding + "." + event
        owner = premises[binding]["owner"] if binding in premises else "driver"
        operations[op] = dict(owner=owner, binding=binding)
        edges["w" + str(len(edges))] = {
            "from": src, "to": dst, "event": event, "operation": op,
        }

    add("poll", "register", "suspending.current", "register")
    add("direct", "ready", "ready", "register")
    identities = ("current", "previous")
    for identity in identities:
        replacing = "replacing." + identity
        phases[replacing] = "replacing"
        add("waiting.current", "spurious", replacing, "executor")
        saved = identity if paths["obsolete"] else "current"
        add(replacing, "replace", "suspending." + saved, "register")

    for saved in (identities if paths["obsolete"] else ("current",)):
        returning, sleeping = "suspending." + saved, "waiting." + saved
        phases[returning], phases[sleeping] = "suspending", "waiting"
        add(returning, "pending", sleeping, "poll")
        add(sleeping, "delay", sleeping, "executor")
        add(sleeping, "cancel", "cancelled", "frame")

    for source in ("resolve", "shutdown"):
        add("poll", source, "direct", source)
        # If the resolver wins during replacement, the active poll sees
        # Ready even if the old Waker addresses a different task.
        for identity in identities:
            active = source + ".active." + identity
            phases[active] = "active"
            add("replacing." + identity, source, active, source)
            add(active, "ready", "ready", "register")
            add(active, "drop" if source in paths["dropped"] else "wake", "direct", source)

        # Unlock can precede the Pending return. Delivery before that
        # return leaves the task runnable for the next exclusive poll.
        for when in ("suspending", "waiting"):
            invoking = source + "." + when
            phases[invoking] = "invoke." + when
            add(when + ".current", source, invoking, source)
            if when == "suspending":
                add(invoking, "pending", source + ".waiting", "poll")
            else:
                add(invoking, "cancel", "cancelled", "frame")
                add(invoking, "spurious", source + ".active.current", "executor")
            if source in paths["dropped"]:
                add(invoking, "drop", "lost", source)
            else:
                add(invoking, "wake", "issued." + when, source)
        if paths["obsolete"]:
            obsolete = source + ".obsolete"
            phases[obsolete] = "invoke.waiting"
            add("waiting.previous", source, obsolete, source)
            add(obsolete, "drop" if source in paths["dropped"] else "wake", "lost", source)

    if paths["obsolete"] or paths["dropped"]:
        phases["lost"] = "invoke.waiting"
        add("lost", "delay", "lost", "executor")

    if len(paths["dropped"]) < 2:
        for when in ("suspending", "waiting"):
            issued, runnable = "issued." + when, "runnable." + when
            phases[issued], phases[runnable] = issued, runnable
            add(issued, "deliver", runnable, "delivery")
            if when == "suspending":
                add(issued, "pending", "issued.waiting", "poll")
                add(runnable, "pending", "runnable.waiting", "poll")
            else:
                for state in (issued, runnable):
                    add(state, "cancel", "cancelled", "frame")
                    add(state, "delay", state, "executor")
                    for source in ("resolve", "shutdown"):
                        add(state, "duplicate", state, source)
                add(issued, "spurious", "direct", "executor")
                add(runnable, "coalesce", runnable, "executor")
                add(runnable, "repoll", "direct", "scheduler")

    concrete = _system(phases, edges)
    abstract = _protocol()
    unresolved = {"poll", "suspending", "waiting", "replacing"}
    triggers = [s for s in abstract["states"] if s not in unresolved and s not in terminal]
    claims = {"repoll": dict(kind="progress", trigger=triggers, outcome=list(terminal),
                             allowed_premises=list(premises))}
    return dict(concrete=concrete, abstract=abstract, abstraction=phases, operations=operations,
                premises=premises, claims=claims)


def _diagnose(graph):
    full = check_concrete_progress(graph, "repoll")
    if full["status"] != "checked":
        return dict(status=full["status"], counterexample=full)
    omitted = {key: check_concrete_progress(graph, "repoll", omit=[key])
               for key in graph["concrete"]["fairness"]}
    if any(v["status"] != "violated" or not v["cycle"] for v in omitted.values()):
        raise ValueError("missing starvation witness")
    return dict(status="conditional", omitted=omitted)


def check_waker(bundle, *, unit, frame, poll, register, resolve, shutdown, default, tools, binding=None):
    """Return source paths and finite diagnostics. Kernel replay remains separate."""
    try:
        sources, paths = check_paths(bundle, unit, frame, poll, register, resolve, shutdown, default, binding)
        graph = _graph(paths)
        result = _diagnose(graph)
        if (paths["obsolete"] or paths["dropped"]) and result["status"] != "violated":
            raise ValueError("missing counterexample for stale registration or dropped wake")
        adapter = {name: file_hash(Path(__file__).with_name(name)) for name in (
            "waker.py", "waker_paths.py", "frame.py", "memory.py", "effects.py", "synchronization.py")}
        return dict(result, paths=paths, inputs=dict(graph, tools={**tools, **adapter}, sources=sources),
                    scope="One owned wait from its first live poll. Ready or cancellation ends the obligation.")
    except (AttributeError, ValueError, TypeError, KeyError, IndexError) as exc:
        return dict(status="unsupported", reason=str(exc))


def derive_waker(bundle, **selection):
    """Independently derive the selected compiler relation for verify_transfer."""
    report = check_waker(bundle, **selection)
    if report["status"] != "conditional":
        raise ValueError(report.get("reason", "waker handoff violated: " + str(report.get("counterexample"))))
    return report["inputs"]


def verify_waker(manifest, toolchain_lock, output, proof_tools, *, package, definitions, driver_binary=None):
    """Re-extract the direct-slot fragment before and after checking both kernels.

    Indexed clients compose derive_waker with their address-selection proof
    instead. This entry point never accepts caller-provided effects or graphs.
    """
    if definitions.keys() != {"unit", "poll", "register", "resolve", "shutdown", "default"}:
        raise ValueError("expected all waker definitions")

    def derive():
        bundle = extract_rust_shared_input(manifest, package=package, include_uncontracted=True,
                                           driver_binary=driver_binary)
        profile, = bundle["profiles"]
        selected = {}
        for role, name in definitions.items():
            selected[role], = [u for u in profile["units"] if u["source_receipt"]["def_path"] == name]
        frame, = selected["unit"]["source_receipt"]["coroutines"]
        tools = {"driver": bundle["frontend"]["compiler_identity"]["driver_sha256"]}
        return derive_waker(bundle, frame=frame, tools=tools, **selected)

    plan = make_obligations(**derive())
    report = verify_transfer(plan, toolchain_lock, output, proof_tools, derive=derive)
    if report["passed"]:
        report.update(guarantee_level="conditional-source", source_correspondence="checked",
                      scope="One owned slot from first live poll through Ready or cancellation.",
                      omitted=_diagnose(plan)["omitted"])
        (Path(output) / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
