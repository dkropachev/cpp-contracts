"""Check fresh Rust refinement plans with both AnTT kernels."""

import inspect
import json
import subprocess
from pathlib import Path

from ..rust_frontend import refinement
from ..shared.schema import canonical_digest
from . import finite, trace
from .check import ProofTools, VerificationError, file_hash, invoke
from .temporal import RULES


def _identity(lock, tools):
    if type(tools) is not ProofTools or tools.timeout < 1:
        raise VerificationError("transfer requires concrete proof tools")
    try:
        return tools.identity(json.loads(lock.read_text()), proof_scope="source-contracts")
    except (KeyError, TypeError, ValueError) as exc:
        raise VerificationError(f"invalid proof toolchain: {exc}") from exc


def _binding(spec, derive, lock, tools):
    selected = derive()
    plan = refinement.check_obligations(spec, **{k: selected[k] for k in (
        "sources", "operations", "claims", "premises")})
    if plan["status"] != "complete":
        raise trace.TransferFailure("obligations", plan["reason"])
    if canonical_digest(spec) != canonical_digest(refinement.make_obligations(**selected)):
        raise trace.TransferFailure("correspondence", "plan differs from independently derived relation")
    files = [Path(__file__), Path(trace.__file__), Path(finite.__file__),
             Path(__file__).with_name("check.py"), Path(__file__).with_name("Transfer.antt"), RULES]
    adapter = inspect.getsourcefile(derive)
    if not adapter or not Path(adapter).is_file():
        raise ValueError("expected a file-backed transfer adapter")
    return {
        "adapter": file_hash(adapter), "sources": canonical_digest(spec["sources"]),
        "plan": plan["fingerprint"], "lock": file_hash(lock),
        "implementation": {p.name: file_hash(p) for p in files},
        "tools": _identity(lock, tools),
    }


def _snapshot(root):
    return {str(p.relative_to(root)): file_hash(p) for p in
            (root / "antt-project.json", root / "spec.json", *(root / "src").iterdir())}


def check_certificate(report, root, tools, theorem, source, *, project, modules):
    src = root / "src"
    src.mkdir()
    (src / "Lib.antt").write_text(source)
    for module in modules:
        (src / module.name).write_bytes(module.read_bytes())
    (root / "antt-project.json").write_text(json.dumps({
        "name": project, "native-extensions": ["nat"],
        "mounts": {"std": str(tools.antt_root / "lib"), "native": str(tools.antt_root / "lib/native")},
    }) + "\n")
    report["generated"] = _snapshot(root)
    cache = root / "proof-cache"
    cache.mkdir()
    report["elaboration"] = invoke([tools.antt, "check", "src"], root, root / "antt.log",
                                   timeout=tools.timeout, environment={"ANTT_CACHE_DIR": str(cache)})
    if report["elaboration"]["status"] == "tool-error":
        raise VerificationError("AnTT elaborator failed")
    if report["elaboration"]["status"] != "checked":
        raise trace.TransferFailure("elaboration", "AnTT did not elaborate the certificate")
    for kernel in ("new", "proved"):
        log = root / f"{kernel}.log"
        name = f"{project}.{theorem}_{kernel}"
        receipt = invoke([tools.antt_core, "--kernel", kernel, "--allow-native-ext", "nat",
                          "--show", name, cache], root, log, timeout=tools.timeout)
        report["kernels"][kernel] = receipt
        receipt["theorem"] = name
        if receipt["status"] == "tool-error":
            raise VerificationError(f"{kernel} kernel failed")
        if receipt["status"] != "checked":
            raise trace.TransferFailure("kernels", f"{kernel} kernel did not check the certificate")
        check_kernel_log(log, kernel, name, project)


def check_kernel_log(log, kernel, theorem, project):
    """Require the pinned kernel's transcript for the exact certificate."""
    try:
        lines = log.read_text().splitlines()
    except UnicodeDecodeError as exc:
        raise VerificationError(f"invalid {kernel} receipt") from exc
    if (len(lines) < 4 or lines[0] != "kernel: " + kernel
            or lines[-3] != f'"{theorem}" : "{project}.Certificate"'
            or not lines[-2].endswith("axioms: none") or lines[-1] != "passed"):
        raise VerificationError(f"missing or substituted {kernel} receipt")


def certificate_digest(folder, proof, project, *, relocated=False):
    """Check every retained receipt and compare commands independently of the output location."""
    if set(proof["kernels"]) != {"new", "proved"} or proof["generated"] != _snapshot(folder):
        raise ValueError("incomplete certificate")
    receipts = {"antt": proof["elaboration"], **proof["kernels"]}
    # A moved package may name its old directory in argv and cwd. Read
    # files only through the caller-selected package directory.
    cwd = Path(proof["elaboration"]["cwd"]) if relocated else folder
    if not cwd.is_absolute() or cwd.name != folder.name:
        raise ValueError("unexpected certificate location")
    for name, receipt in receipts.items():
        log = folder / f"{name}.log"
        if (receipt["status"] != "checked" or receipt["exit_code"] != 0
                or Path(receipt["log"]) != cwd / log.name or Path(receipt["cwd"]) != cwd
                or receipt["log_sha256"] != file_hash(log)):
            raise ValueError(f"missing or stale {name} receipt")
        if name != "antt":
            theorem = proof["theorem"] + "_" + name
            if receipt["theorem"] != theorem:
                raise ValueError(f"wrong {name} kernel theorem")
            check_kernel_log(log, name, theorem, project)
    stable = {k: v for k, v in proof.items() if k not in ("kernels", "elaboration")}
    stable["commands"] = {k: [arg.replace(str(cwd), "<proof>") for arg in r["command"]]
                          for k, r in receipts.items()}
    return canonical_digest(stable)


def check_certificate_freshness(report, root):
    receipts = [report["elaboration"], *report["kernels"].values()]
    if (report["generated"] != _snapshot(root)
            or any(file_hash(c["log"]) != c["log_sha256"] for c in receipts)):
        raise trace.TransferFailure("freshness", "generated files or proof receipts changed")


def verify_transfer(spec, toolchain_lock, output, tools, *, derive):
    """Prove claims for a finite relation, re-deriving the entire plan twice.

    The caller must supply an independent adapter returning the keyword
    arguments of make_obligations. The generic checker cannot certify that
    arbitrary Python implements compiler semantics. Only a source adapter
    can issue a conditional source verdict for its supported fragment.
    """
    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    report = {
        "kind": "rust-async-transfer", "schema_version": 1, "status": "unsupported",
        "passed": False, "guarantee_level": "relation-only", "source_correspondence": "unproved",
        "rattle_correspondence": "not-run", "kernels": {},
    }
    try:
        lock = Path(toolchain_lock)
        digest = canonical_digest(spec)
        binding = _binding(spec, derive, lock, tools)
        fingerprint = canonical_digest(binding)
        theorem = "checked_" + fingerprint
        report.update(fingerprint=fingerprint, binding=binding, theorem="transfer." + theorem)
        (root / "spec.json").write_text(json.dumps(spec, indent=2) + "\n")
        source = trace.generate_transfer(spec, theorem)
        check_certificate(report, root, tools, theorem, source, project="transfer",
                          modules=[RULES, Path(__file__).with_name("Transfer.antt")])
        if (fingerprint != canonical_digest(_binding(spec, derive, lock, tools))
                or digest != canonical_digest(spec)):
            raise trace.TransferFailure("freshness", "transfer inputs changed")
        check_certificate_freshness(report, root)
        report.update(status="checked", passed=True, claims={
            name: {"theorem": "transfer." + ("conclusion" if row["kind"] == "progress" else "invariant") + str(i),
                   "kind": row["kind"], "premises": row["allowed_premises"]}
            for i, (name, row) in enumerate(sorted(spec["claims"].items()))
        })
    except trace.TransferFailure as exc:
        report.update(status="unproved", stage=exc.stage, reason=str(exc), witness=exc.witness)
    except (VerificationError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (KeyError, TypeError, ValueError, RecursionError) as exc:
        report.update(reason=str(exc))
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
