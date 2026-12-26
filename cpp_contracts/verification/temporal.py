"""Check temporal models separately from source correspondence and safety."""

from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re

from .check import ProofTools, VerificationError, file_hash, invoke
from ..shared.schema import canonical_digest

RULES = Path(__file__).resolve().parents[1] / "asynchronous/Temporal.antt"


@dataclass(frozen=True)
class ProgressClaim:
    theorem: str
    conclusion: str
    premises: dict[str, str]
    countermodels: dict[str, str]

    def validate(self):
        if not self.conclusion.strip() or not self.premises or not self.countermodels:
            raise VerificationError("progress requires a conclusion, explicit premises and negative scenarios")
        if not self.countermodels.keys() <= self.premises.keys():
            raise VerificationError("countermodel must identify the missing premise")
        if any(not k.strip() or not v.strip() for k, v in self.premises.items()):
            raise VerificationError("empty progress premise")
        for name in (self.theorem, *self.countermodels.values()):
            if not re.fullmatch("[a-z][a-z0-9_]*", name):
                raise VerificationError("expected a top-level progress theorem name")


def verify_progress_model(source, claims, toolchain_lock, output, tools, *, context=()):
    """Elaborate a fresh model and recheck each requested theorem with both kernels.

    Context files support change detection. Their hashes cannot prove that the
    protocol faithfully represents source code or that the premises hold.
    """
    if type(tools) is not ProofTools or tools.timeout < 1:
        raise VerificationError("progress verification needs concrete proof tools")
    claims = tuple(claims)
    if not claims or any(type(c) is not ProgressClaim for c in claims):
        raise VerificationError("expected named progress claims")
    for claim in claims:
        claim.validate()
    names = {c.theorem for c in claims}
    negatives = {name for c in claims for name in c.countermodels.values()}
    if len(names) != len(claims) or names & negatives:
        raise VerificationError("positive and negative theorem names must be distinct")

    root = Path(output).resolve()
    root.mkdir(parents=True, exist_ok=False)
    files = [Path(source), RULES, Path(toolchain_lock), Path(__file__), Path(__file__).with_name("check.py")]
    files.extend(Path(p) for p in context)

    def inputs():
        return {
            "files": {str(path): file_hash(path) for path in files},
            "claims": [asdict(c) for c in claims],
            "tools": tools.identity(json.loads(Path(toolchain_lock).read_text()), proof_scope="source-contracts"),
        }

    binding = inputs()
    fingerprint = canonical_digest(binding)
    src = root / "src"
    src.mkdir()
    (src / "Lib.antt").write_bytes(files[0].read_bytes())
    (src / "Temporal.antt").write_bytes(RULES.read_bytes())
    project = root / "antt-project.json"
    project.write_text(json.dumps({
        "name": "progress", "native-extensions": ["nat"],
        "mounts": {"std": str(tools.antt_root / "lib"), "native": str(tools.antt_root / "lib/native")},
    }) + "\n")
    generated = {p: file_hash(p) for p in (project, *src.iterdir())}
    cache = root / "proof-cache"
    cache.mkdir()
    elaboration = invoke([tools.antt, "check", "src"], root, root / "antt.log", timeout=tools.timeout,
                         environment={"ANTT_CACHE_DIR": str(cache)})
    checks = {}
    if elaboration["status"] == "checked":
        for name in sorted(names | negatives):
            theorem = "progress." + name
            log = root / (name + ".log")
            result = invoke([tools.antt_core, "--kernel", "both", "--allow-native-ext", "nat",
                             "--show", theorem, cache], root, log, timeout=tools.timeout)
            if result["status"] == "checked":
                text = log.read_text()
                if f'"{theorem}" :' not in text or "axioms: none" not in text:
                    result.update(status="tool-error", reason="missing named theorem or no-axioms receipt")
            checks[name] = result

    if (canonical_digest(inputs()) != fingerprint
            or generated != {p: file_hash(p) for p in (project, *src.iterdir())}
            or any(file_hash(c["log"]) != c["log_sha256"] for c in [elaboration, *checks.values()])):
        raise VerificationError("temporal model, inputs or receipts changed during verification")

    results = []
    for claim in claims:
        statuses = {elaboration["status"]}
        statuses.update(checks[name]["status"] for name in (claim.theorem, *claim.countermodels.values())
                        if name in checks)
        status = "tool-error" if "tool-error" in statuses else "conditional" if statuses == {"checked"} else "unproved"
        results.append({**asdict(claim), "model_status": status, "source_correspondence": "unproved"})
    report = {
        "kind": "temporal-model", "schema_version": 1, "guarantee_level": "model-only",
        "binding": binding, "fingerprint": fingerprint, "claims": results,
        "generated": {str(p.relative_to(root)): digest for p, digest in generated.items()},
        "elaboration": elaboration, "kernels": checks,
        "passed": all(c["model_status"] == "conditional" for c in results),
    }
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
