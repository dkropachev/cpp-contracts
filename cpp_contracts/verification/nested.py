"""Check concrete progress and silent ranks before attempting an AnTT transfer."""

from graphlib import CycleError, TopologicalSorter
import inspect
import json
from pathlib import Path
import subprocess

from ..rust_frontend import nested
from ..rust_frontend.extract import RustToolError
from ..rust_frontend.refinement import make_obligations
from ..shared.schema import canonical_digest
from . import trace
from .check import VerificationError, file_hash
from .transfer import verify_transfer


def diagnose(plan):
    """Expose the enabled transitions and both kinds of divergence without assuming a theorem."""
    system = plan["concrete"]
    report = {"enabled": {s: [] for s in system["states"]}}
    silent = TopologicalSorter()
    for state in system["states"]:
        silent.add(state)
    for key, edge in system["transitions"].items():
        report["enabled"][edge["from"]].append(key)
        if edge["event"] is None:
            silent.add(edge["from"], edge["to"])
    try:
        report["silent_rank"] = {s: i for i, s in enumerate(silent.static_order())}
    except CycleError as exc:
        report["silent_cycle"] = exc.args[1]
    progress = trace.check_concrete_progress(plan, "outer")
    report["progress"] = progress
    if progress["status"] != "checked":
        return dict(report, status=progress["status"])
    if "silent_cycle" in report:
        return dict(report, status="unproved", reason="infinite silent execution")
    concrete = trace.Graph.total("c", system)
    abstract = trace.Graph.total("a", plan["abstract"])
    try:
        trace._projection(concrete, abstract, plan)
    except trace.TransferFailure as exc:
        return dict(report, status="unproved", stage=exc.stage, reason=str(exc), witness=exc.witness)
    report["omitted"] = {key: trace.check_concrete_progress(plan, "outer", omit=[key])
                         for key in system["fairness"]}
    return dict(report, status="checked")


def verify_nested(derive, toolchain_lock, output, tools, *, context=()):
    """Rebuild independently via a trusted file-backed source adapter before and after proof."""
    root = Path(output)
    root.mkdir(parents=True, exist_ok=False)
    report = dict(kind="rust-nested-progress", schema_version=1, status="unsupported", passed=False,
                  source_correspondence="unproved", temporal_validity="unproved", rattle_correspondence="not-run")

    def fresh():
        try:
            inputs, dependencies, providers, interference = derive()
        except RustToolError as exc:
            raise VerificationError(str(exc)) from exc
        expected = dict(kind="progress", trigger=[inputs["abstract"]["initial"]],
                        outcome=sorted(inputs["abstract"]["terminal"]),
                        allowed_premises=sorted(inputs["premises"]))
        if inputs["claims"] != {"outer": expected}:
            raise ValueError("expected progress from entry to a terminal under the declared premises")
        if providers.keys() != inputs["concrete"]["fairness"].keys():
            raise ValueError("each justice condition must name a service dependency")
        for name, (task, provider) in providers.items():
            if provider not in dependencies[task] or inputs["premises"][name]["owner"] != "environment":
                raise ValueError("unbound service dependency")
        ranks = nested.wait_ranks(dependencies, interference)
        graph = {"dependencies": dependencies, "providers": providers, "ranks": ranks}
        if interference is not None:
            graph["synchronization"] = interference["graph"]
        if "waits" not in report:
            report["waits"] = graph
        paths = (Path(inspect.getfile(derive)), Path(nested.__file__), Path(__file__), *context)
        inputs["tools"].update({f"adapter{i}": file_hash(path) for i, path in enumerate(paths)})
        inputs["tools"]["dependencies"] = canonical_digest([graph, interference])
        return inputs

    try:
        inputs = fresh()
        spec = make_obligations(**inputs)
        (root / "spec.json").write_text(json.dumps(spec, indent=2) + "\n")
        diagnostic = diagnose(spec)
        report.update(diagnostics=diagnostic, premises=inputs["premises"])
        if diagnostic["status"] != "checked":
            report.update(status=diagnostic["status"])
        else:
            proof = verify_transfer(spec, toolchain_lock, root / "transfer", tools, derive=fresh)
            report["transfer"] = proof
            if proof["passed"] and json.loads((root / "spec.json").read_text()) != spec:
                report.update(status="unproved", reason="outer plan changed during replay")
            elif proof["passed"]:
                report.update(status="conditional", passed=True, temporal_validity="checked",
                              source_correspondence="adapter-replayed")
            else:
                report.update(status=proof["status"], reason=proof["reason"])
    except CycleError as exc:
        report.update(reason="circular progress assumptions", cycle=exc.args[1])
    except (VerificationError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, RecursionError) as exc:
        report.update(reason=str(exc))
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
