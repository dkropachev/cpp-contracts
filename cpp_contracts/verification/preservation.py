"""Check Rust source contracts and preservation at the selected rustc MIR stage."""

import json
from pathlib import Path
import subprocess

from ..rust_frontend import preservation
from ..rust_frontend.extract import RustToolError
from ..shared import scalar
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash

MODULES = [scalar.SCALAR_ANTT_PATH, Path(__file__).with_name("Collections.antt"),
           Path(__file__).with_name("Preservation.antt")]


def _term(node):
    if type(node) is int or node == "panicAbort":
        return str(node)
    op, *args = node
    return f"({op} {' '.join(_term(a) for a in args)})"


def _environment(entry, names):
    env = "0"
    for slot, value in zip(entry, names.values(), strict=True):
        env = f"cond (eqb i {slot}) {value} ({env})"
    return f"(λ i. {env})"


def _certificate(spec, theorem):
    lines = [*(f"pub mod {p.stem}" for p in MODULES), scalar.SCALAR_IMPORTS,
             scalar.SCALAR_RULES.replace("from Scalar use", "from preservation.Scalar use"),
             "from native.Bits use bit_laws", "from preservation.Collections use nil",
             "from preservation.Preservation use Program, assign, pair, write, choose, allocate, "
             "destroy, invoke, sourceExit, mirExit, panicAbort, start, execute, refines"]
    goals = {}
    for i, claim in enumerate(spec["claims"].values()):
        names = {key: f"p{j}" for j, key in enumerate(claim["names"])}
        inputs = [f"({p} : ℕ)" for p in names.values()]
        bounds = [f"{p} < {limit}" for p, limit in zip(names.values(), claim["limits"], strict=True)]
        params = [*names.values(), *(f"h{j}" for j in range(len(bounds)))]
        envs = {}
        terms = {}
        for side in ("source", "mir"):
            terms[side] = _term(claim[side])
            envs[side] = _environment(claim[side + "_entry"], names)
            lines.append(f"abbrev pub {side}{i} : Program\n{side}{i} = {terms[side]}")

        def prove(name, signature, args):
            goals[name] = signature
            formulas = signature + "".join(terms.values())
            bits = any(t in formulas for t in ("bit_", "mask", "xor_bits", "union_bits", "arithmetic_right"))
            tactic = "grind bit_laws" if bits else "grind"
            lines.extend([f"pub {name} : {signature}", f"{name} {' '.join(args)} = {tactic}"])

        # Stronger than contract-domain agreement. In particular a bad
        # cleanup edge on an out-of-contract panic cannot escape this check.
        relation = f"refines source{i} mir{i} {envs['source']} {envs['mir']} fail ≡ true"
        prove(f"preserves{i}", " → ".join([*inputs, *bounds, "(fail : ℕ)", relation]), [*params, "fail"])
        unit = {"contract": claim["contract"], "source_receipt": {}, "parameters": []}
        witness = dict(zip(names, map(str, claim["witness"]), strict=True))
        inhabited = scalar._contract_boolean(unit, "requires", witness, "0")
        prove(f"admitted{i}", f"({inhabited}) ≡ true", [])
        pre = scalar._contract_boolean(unit, "requires", names, "0")
        post = scalar._contract_boolean(unit, "ensures", names, "result",
                                        post_state={w["name"]: "cell" for w in claim["writes"]})
        for side in ("source", "mir"):
            goal = (f"execute {side}{i} {envs[side]} nil 1 0 start "
                    f"(λ tag result cell history. eqb tag 0 && ({post})) ≡ true")
            prove(f"{side}Law{i}", " → ".join([*inputs, *bounds, f"({pre}) ≡ true", goal]), [*params, "req"])
    return trace.render_certificate(lines, goals, theorem)


def _binding(spec, lock, tools):
    files = [Path(__file__), Path(preservation.__file__), *MODULES, Path(transfer.__file__),
             Path(trace.__file__), Path(__file__).with_name("check.py")]
    return {
        "spec": canonical_digest(spec), "lock": file_hash(lock),
        "scalar": scalar.shared_scalar_identity(), "tools": transfer._identity(lock, tools),
        "implementation": {p.parent.name + "/" + p.name: file_hash(p) for p in files},
    }


def verify_preservation(manifest_path, toolchain_lock, output, tools, *, expected=None, **selection):
    """Re-extract before and after checking. Caller data cannot replace either tree."""
    def derive():
        return preservation.derive_preservation(manifest_path, **selection)

    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    report = {
        "kind": "rust-source-mir", "schema_version": 1, "status": "unsupported", "passed": False,
        "source_correspondence": "unproved", "temporal_validity": "not-claimed",
        "executable": "not-claimed", "kernels": {}, "mir_stage": preservation.STAGE,
        "premises": [
            "Pinned rustc parsing, expansion, typing, borrow checking and faithful HIR and MIR serialization.",
            "Inline contract decoding, translation to the checked semantics, AnTT and its native arithmetic.",
            "Initialized inputs with valid exclusive borrows. No external writes or concurrent observation.",
            "Pinned core integer and Option methods. Pure non-panicking Box<u8> destruction.",
            "Allocation succeeds or aborts on exhaustion. Return guarantees require sufficient resources.",
        ],
    }
    try:
        spec = derive()
        report["profile"] = spec["profile"]
        (root / "spec.json").write_text(json.dumps(spec, indent=2) + "\n")
        if expected is not None and canonical_digest(expected) != canonical_digest(spec):
            raise trace.TransferFailure("correspondence", "expected inputs differ from current rustc evidence")
        lock = Path(toolchain_lock)
        binding = _binding(spec, lock, tools)
        fingerprint = canonical_digest(binding)
        theorem = "checked_" + fingerprint
        report.update(fingerprint=fingerprint, binding=binding, theorem="preservation." + theorem)
        transfer.check_certificate(report, root, tools, theorem, _certificate(spec, theorem),
                                   project="preservation", modules=MODULES)
        if canonical_digest(_binding(derive(), lock, tools)) != fingerprint:
            raise trace.TransferFailure("freshness", "selection or proof inputs changed")
        transfer.check_certificate_freshness(report, root)
        report.update(status="checked", passed=True, source_correspondence="checked", claims={
            name: {"instance": c["instance"], "location": c["location"],
                   "theorems": [f"preservation.{law}{i}" for law in ("admitted", "sourceLaw", "preserves", "mirLaw")]}
            for i, (name, c) in enumerate(spec["claims"].items())})
    except trace.TransferFailure as exc:
        report.update(status="unproved", stage=exc.stage, reason=str(exc))
    except (RustToolError, VerificationError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (KeyError, IndexError, TypeError, ValueError, RecursionError) as exc:
        report.update(reason=str(exc))
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
