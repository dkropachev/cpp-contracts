"""Prove exit laws or refute one with a concrete kernel-checked execution."""

import json
from pathlib import Path
import subprocess

from ..rust_frontend import exits
from ..rust_frontend.extract import RustToolError
from ..shared import scalar
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash

MODULES = [scalar.SCALAR_ANTT_PATH, *(Path(__file__).with_name(m + ".antt")
                                      for m in ("Collections", "Boundary", "Exits"))]


def _term(node):
    if type(node) is int or node in ("invalid", "abort"):
        return str(node)
    if type(node) is not tuple:
        raise ValueError("unsupported exit expression")
    op, *args = node
    return f"({op} {' '.join(_term(a) for a in args)})"


def _source(spec, theorem, refute):
    lines = [*(f"pub mod {p.stem}" for p in MODULES), scalar.SCALAR_IMPORTS,
             scalar.SCALAR_RULES.replace("from Scalar use", "from exits.Scalar use"),
             "from native.Bits use bit_laws",
             "from exits.Collections use nil",
             "from exits.Exits use Program, decide, acquire, store, release, finish, abort, invalid, accepts"]
    goals = {}

    def prove(name, signature, params="", tactic="grind"):
        goals[name] = signature
        lines.extend([f"pub {name} : {signature}", f"{name} {params} = {tactic}"])

    for i, claim in enumerate(spec["claims"].values()):
        unit = {"contract": claim["contract"], "source_receipt": {}, "parameters": []}
        program = _term(claim["program"])
        lines.append(f"abbrev pub body{i} : Program\nbody{i} = {program}")
        witness = dict(zip(claim["inputs"], map(str, claim["witness"])))
        inhabited = scalar._contract_boolean(unit, "requires", witness, "0")
        prove(f"admitted{i}", f"({inhabited}) ≡ true")
        names = witness if refute else {k: f"p{j}" for j, k in enumerate(witness)}
        env = "0"
        for j, value in reversed(list(enumerate(names.values()))):
            env = f"cond (eqb index {j}) {value} ({env})"
        post = scalar._contract_boolean(unit, "ensures", {**names, "kind": "tag"}, "result")
        if claim["mode"] == "safe":
            post = f"(ltb tag 2) && ({post})"
        goal = f"(unknown : Bool) → accepts unknown body{i} nil (λ index. {env}) (λ tag result. {post})"
        if refute:
            prove(f"counterexample{i}", f"{goal} ≡ false", "unknown")
            continue
        pre = scalar._contract_boolean(unit, "requires", names, "0")
        binders = [f"({p} : ℕ)" for p in names.values()]
        ranges = [f"{p} < {limit}" for p, limit in zip(names.values(), claim["limits"])]
        signature = " → ".join([*binders, *ranges, f"({pre}) ≡ true", f"{goal} ≡ true"])
        params = " ".join([*names.values(), *(f"h{j}" for j in range(len(ranges) + 1)), "unknown"])
        bits = any(t in signature + program for t in ("bit_", "mask", "xor_bits", "union_bits", "arithmetic_right"))
        prove(f"allExits{i}", signature, params, "grind bit_laws" if bits else "grind")
    return trace.render_certificate(lines, goals, theorem)


def _binding(spec, lock, tools, refute):
    files = [Path(__file__), Path(exits.__file__), *MODULES, Path(transfer.__file__),
             Path(trace.__file__), Path(__file__).with_name("check.py")]
    return {
        "spec": canonical_digest(spec), "lock": file_hash(lock), "refute": refute,
        "scalar": scalar.shared_scalar_identity(), "tools": transfer._identity(lock, tools),
        "implementation": {p.parent.name + "/" + p.name: file_hash(p) for p in files},
    }


def verify_exits(manifest_path, toolchain_lock, output, tools, *, expected=None, refute=False, **selection):
    """Replay a universal claim or independently confirm a supplied failing input."""
    def derive():
        return exits.derive_exits(manifest_path, **selection)

    return _verify(derive, toolchain_lock, output, tools, expected, refute)


def _verify(derive, toolchain_lock, output, tools, expected, refute):
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    report = {
        "kind": "rust-exits", "schema_version": 1, "status": "unsupported", "passed": False,
        "source_correspondence": "unproved", "temporal_validity": "not-claimed",
        "rattle_correspondence": "not-run", "kernels": {}, "whole_driver": "unproved",
        "premises": [
            "Pinned rustc and typed MIR lowering, including panic and overflow configuration.",
            "Pinned core arithmetic, Option, Result, panic and drop semantics.",
            "Global allocator reports failure or returns valid storage. Box failure terminates.",
            "Byte containers have exclusive ownership and non-panicking deallocation.",
        ],
    }
    try:
        spec = derive()
        (root / "spec.json").write_text(json.dumps(spec, indent=2) + "\n")
        if not spec["claims"]:
            raise ValueError("no supported exit claims")
        if expected is not None and canonical_digest(expected) != canonical_digest(spec):
            raise trace.TransferFailure("correspondence", "exit plan differs from fresh rustc evidence")
        lock = Path(toolchain_lock)
        binding = _binding(spec, lock, tools, refute)
        fingerprint = canonical_digest(binding)
        theorem = "checked_" + fingerprint
        report.update(fingerprint=fingerprint, binding=binding, theorem="exits." + theorem)
        transfer.check_certificate(report, root, tools, theorem, _source(spec, theorem, refute),
                                   project="exits", modules=MODULES)
        replay = derive()
        if canonical_digest(_binding(replay, lock, tools, refute)) != fingerprint:
            raise trace.TransferFailure("freshness", "source or tools changed")
        transfer.check_certificate_freshness(report, root)
        report.update(status="violated" if refute else "checked", passed=not refute,
                      source_correspondence="replayed", claims={
                          name: {"mode": c["mode"], "witness": c["witness"],
                                 "theorem": "exits." + ("counterexample" if refute else "allExits") + str(i)}
                          for i, (name, c) in enumerate(spec["claims"].items())})
    except trace.TransferFailure as exc:
        report.update(status="unproved", stage=exc.stage, reason=str(exc))
    except (RustToolError, VerificationError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (KeyError, IndexError, TypeError, ValueError, RecursionError) as exc:
        report.update(reason=str(exc))
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
