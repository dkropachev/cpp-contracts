"""Generate a path certificate and strict order for one extracted wait graph."""

from dataclasses import fields
import json
from pathlib import Path
import subprocess

from ..shared.schema import canonical_digest
from ..verification.check import VerificationError, file_hash
from ..verification.temporal import ModelClaim, verify_safety_model
from .extract import RustToolError
from .interference import analyze_interference
from .inventory import inventory_rust

RULES = Path(__file__).resolve().parents[1] / "verification"
MEMORY = RULES / "Memory.antt"
WAITS = RULES / "Interference.antt"


def _nest(outer, n, term):
    return f"({outer} " * n + term + ")" * n


def _program(path):
    steps = []
    for step in path["steps"]:
        kind = step["kind"]
        if kind in ("lock", "unlock", "access"):
            steps.append((kind, step["resource"]))
        elif kind in ("fetch_or", "fetch_and", "fence"):
            steps.append(({"fetch_or": "acquire", "fetch_and": "release", "fence": "barrier"}[kind],
                          "true" if step["valid"] else "false"))
        else:
            steps.extend(("wait", target) for target in step.get("targets", ()))
    return path["actor"], tuple(steps), path.get("panic_prefix", False)


def _certificate(actor, steps, panic_prefix, names, edges):
    plan, proof, held = [], [], []
    for op, key in steps:
        if op in ("acquire", "release", "barrier"):
            rule = {"acquire": "win", "release": "clear", "barrier": "fence"}[op]
            plan.append(f"({op} {key} ")
            proof.append(f"({rule} refl ")
            continue
        plan.append(f"({op} {names[key]} ")
        if op in ("lock", "wait"):
            rule = "enter" if op == "lock" else "block"
            deps = "done"
            for outer in held:
                deps = f"(more {edges[outer, key]} {deps})"
            proof.append(f"({rule} {edges[actor, key]} {deps} ")
            if op == "lock":
                held.append(key)
        elif op == "unlock":
            held.pop()
            proof.append("(leave ")
        else:
            member = _nest("deeper", list(reversed(held)).index(key), "top")
            proof.append(f"(use_guard {member} ")
    end, rule = ("before_panic", "cut") if panic_prefix else ("stop", "finish")
    return ("".join(plan) + end + ")" * len(plan),
            "".join(proof) + rule + ")" * len(proof))


def generate_model(evidence):
    graph = evidence["graph"]
    ranks = graph["ranks"]
    names = {name: f"r{i}" for i, name in enumerate(sorted(ranks))}
    edges = {(row["source"], row["target"]): f"e{i}" for i, row in enumerate(graph["edges"])}
    declarations = ["pub data Resource : Type 0 where", "  " + " ".join(names.values()) + " : Resource",
                    "", "pub data Need : Resource → Resource → Type 0 where"]
    for (source, target), name in edges.items():
        declarations.append(f"  {name} : Need {names[source]} {names[target]}")
    declarations.extend(["", "abbrev pub rank : Resource → Level"])
    for name, resource in names.items():
        declarations.append(f"rank {resource} = " + _nest("above", ranks[name], "base"))
    declarations.extend(["", "pub increasing : {x y : Resource} → Need x y → Below (rank x) (rank y)"])
    for (source, _), name in edges.items():
        declarations.append(f"increasing {name} = " + _nest("lift", ranks[source], "bottom"))

    # Paths differing only in scalar work have identical obligations.
    programs = dict.fromkeys(_program(path) for path in evidence["paths"])
    body, proof = "end", "complete"
    for actor, steps, panic_prefix in programs:
        plan, checked = _certificate(actor, steps, panic_prefix, names, edges)
        body = f"(program {names[actor]} {plan}\n  {body})"
        proof = f"(checked {checked}\n  {proof})"
    template = WAITS.read_text().replace("-- INSTANCE", "\n".join(declarations))
    return MEMORY.read_text() + "\n" + template + f"\npub paths_safe : Checked\n  {body}\npaths_safe =\n  {proof}\n"


def _serialize(value):
    if isinstance(value, dict):
        return [[_serialize(k), _serialize(v)] for k, v in value.items()]
    if isinstance(value, tuple):
        return [_serialize(x) for x in value]
    return value


def _claims(evidence):
    assumptions = {
        "coverage": "Selected normal paths and service dependencies cover every blocking action.",
        "alias": "Receiver classes and protected stores refer to the same live resources on reentry.",
        "library": "Locks exclude other holders and publish on handoff. Callback and drop summaries hold.",
        "atomic": "Only one-bit RMWs modify a word. The next winner reads the clearing release sequence.",
    }
    claims = [
        ModelClaim("paths_safe", "All projected paths respect guard, wait and ordering requirements.", assumptions, {}),
        ModelClaim("interference", "Different tasks cannot simultaneously own one guarded cell.", assumptions, {}),
        ModelClaim("acyclic", "No nonempty internal wait cycle exists.", assumptions, {}),
    ]
    if evidence["publication"]:
        claims.append(ModelClaim("visibility", "Publication or a matching mutex handoff prevents dual misses.",
                                 dict(assumptions, left="First fence is SC.", right="Second fence is SC.",
                                      coherence="Two coherent one-way publications. The scan locks on discovery."),
                                 {"left": "weak_registration", "right": "weak_scan"}))
    return claims


def _unchanged(model, proof):
    # Model verification checks its inputs before returning. Close the
    # remaining interval while the second compiler invocation runs.
    logs = [model["elaboration"], *model["kernels"].values()]
    return (all(file_hash(p) == digest for p, digest in model["binding"]["files"].items())
            and all(file_hash(proof / p) == digest for p, digest in model["generated"].items())
            and all(file_hash(row["log"]) == row["log_sha256"] for row in logs))


def verify_interference(manifest, policy, toolchain_lock, output, tools, *, context=(), **selection):
    """Re-extract before and after checking, retaining source and model verdicts separately."""
    root = Path(output)
    root.mkdir(parents=True, exist_ok=False)

    def extract():
        evidence = analyze_interference(inventory_rust(manifest, **selection), policy)
        evidence["contract"] = {f.name: _serialize(getattr(policy, f.name)) for f in fields(policy)}
        return evidence

    report = {"kind": "rust-interference", "schema_version": 1, "passed": False, "status": "unsupported",
              "source_correspondence": "unproved", "temporal_validity": "not-claimed",
              "contention": "unbounded", "scheduler_fairness": "unproved"}
    try:
        evidence = extract()
        inputs = root / "evidence.json"
        inputs.write_text(json.dumps(evidence, indent=2) + "\n")
        report.update(evidence=canonical_digest(evidence))
        if evidence["status"] == "violated":
            report.update(status="violated", cycle=evidence["graph"].get("cycle"),
                          weak_edges=evidence["weak_edges"], publication=evidence["publication"])
        else:
            source = root / "Lib.antt"
            source.write_text(generate_model(evidence))
            model = verify_safety_model(
                source, _claims(evidence), toolchain_lock, root / "proof", tools,
                context=(inputs, MEMORY, WAITS, __file__, Path(__file__).with_name("interference.py"),
                         Path(__file__).with_name("memory.py"), *context))
            report["model"] = model
            replay = extract()
            if (canonical_digest(replay) != report["evidence"] or source.read_text() != generate_model(replay)
                    or not _unchanged(model, root / "proof")):
                report.update(status="unproved", reason="source or model changed during replay")
            else:
                failed = any(c["model_status"] == "tool-error" for c in model["claims"])
                status = "conditional" if model["passed"] else "tool-error" if failed else "unproved"
                report.update(status=status, source_correspondence="checked", passed=model["passed"])
    except (RustToolError, VerificationError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (ValueError, KeyError, TypeError, IndexError, RecursionError) as exc:
        report.update(reason=str(exc))
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
