"""Check proof terms against literal artifact bytes; never trust a certificate verdict.

This is the consumer of a future backend certificate producer. Preparing a goal,
or successfully compiling the program, supplies no term of that goal's type.
The compiler-model environment and the join to Program.theorem remain separate
obligations. No caller-provided status is an input to this checker.
"""

import json
from pathlib import Path
import re

from cpp_contracts.verification.check import invoke

from .actions import BackendError, sha256
from .transcript import kernel_observations


CERTIFICATE_ROOTS = ["artifact_gate.checked_compiles", "artifact_gate.checked_built"]
_MOUNT_NAME = re.compile(r"(?:Rattle|X86)[A-Za-z0-9_.-]*")


def _byte_definitions(name, data, chunk_size=256):
    """Reify every byte, with bounded literal depth and a balanced append tree."""
    chunks = [data[index:index + chunk_size] for index in range(0, len(data), chunk_size)]
    if not chunks:
        return f"abbrev pub {name} : List ℕ\n{name} = []\n"
    lines, nodes = [], []
    for index, chunk in enumerate(chunks):
        node = f"{name}_part_{index}"
        lines.extend([f"abbrev {node} : List ℕ", node + " = [ " + ", ".join(map(str, chunk)) + " ]"])
        nodes.append(node)
    level = 0
    while len(nodes) > 1:
        following = []
        for index in range(0, len(nodes), 2):
            if index + 1 == len(nodes):
                following.append(nodes[index])
                continue
            node = f"{name}_join_{level}_{index // 2}"
            lines.extend([f"abbrev {node} : List ℕ", f"{node} = {nodes[index]} ++ {nodes[index + 1]}"])
            following.append(node)
        nodes = following
        level += 1
    lines.extend([f"abbrev pub {name} : List ℕ", f"{name} = {nodes[0]}"])
    return "\n".join(lines) + "\n"


_TARGET = """from RattleSpecs.ThisTarget use ThisTarget, targeting
from RattleLanguage.Target use x86_64
instance abbrev artifact_target : ThisTarget
artifact_target = targeting x86_64
"""

_CANDIDATE = """from Rattle.verified.specs.Compiling {0} use Compiles
from artifact_inputs use mir_bytes, elf_bytes
""" + _TARGET + """
pub compiled : Compiles mir_bytes elf_bytes
compiled = (
{expression}
)
"""

# This is the same mathematical implication as the pinned compiler's
# cli/verified/proofs/Guarantee.antt:is_built. The candidate must first inhabit
# Compiles for the literal artifacts; no compiler postcondition is assumed.
_GATE = """from Rattle.verified.specs.Compiling {0} use Compiles
from Rattle.codegen.specs.Program use IsBuiltFrom, code_of
from Rattle.codegen.specs.Lemmas.Closed use correct_is_closed
from Rattle.link.specs.Loading use file_of
from Rattle.linux.specs.Lemmas.Claim use executable_meets_claim
from RattleLinux.SystemCalls use linux_calls
from std.List use map
from artifact_inputs use mir_bytes, elf_bytes
from artifact_candidate use compiled
""" + _TARGET + """
pub checked_compiles : Compiles mir_bytes elf_bytes
checked_compiles = compiled

pub checked_built : IsBuiltFrom checked_compiles.limits checked_compiles.config
    (map code_of checked_compiles.crates) checked_compiles.main elf_bytes
checked_built = record {
  meets = λ _ verified. executable_meets_claim verified (file_of elf_bytes) (
      checked_compiles.is_compiled (
        correct_is_closed checked_compiles.limits linux_calls
          (map code_of checked_compiles.crates) verified.typed verified.loads));
  is_compiled = checked_compiles.is_compiled;
}
"""


def _files(root):
    """Include linked source directories, retaining paths and rejecting cycles."""
    root = Path(root)
    found = {}

    def walk(path, parents):
        resolved = path.resolve(strict=True)
        if path.is_dir():
            if resolved in parents:
                raise BackendError("cyclic certificate/model source directory")
            for child in sorted(path.iterdir()):
                walk(child, parents | {resolved})
        elif path.is_file():
            found[str(path.relative_to(root))] = {"resolved": str(resolved), "sha256": sha256(path)}
        else:
            raise BackendError("certificate/model source is not a regular file")

    walk(root, set())
    return found


def prepare_compilation_certificate(mir, executable, expression, model_mounts, directory, tools):
    """Create a fresh mandatory typed goal, with complete byte literals.

    ``expression`` is untrusted AnTT proof source, never a boolean or a saved
    checker status. ``model_mounts`` names a compiler's mathematical source
    environment; its provenance/adequacy is deliberately not certified here.
    In particular, the accepted bootstrap's language cache alone lacks the
    compiler-generated backend types and cannot satisfy these imports.
    """
    if not isinstance(expression, str) or not expression.strip():
        raise BackendError("a candidate proof expression is required")
    if not isinstance(model_mounts, dict) or not model_mounts:
        raise BackendError("the actual typed compiler-model environment is required")
    mounts = {}
    for name, path in model_mounts.items():
        if not isinstance(name, str) or not _MOUNT_NAME.fullmatch(name):
            raise BackendError("compiler models cannot replace artifact or standard-library modules")
        root = Path(path).resolve(strict=True)
        if not root.is_dir() or not (root / "antt-project.json").is_file():
            raise BackendError("compiler model mount is not an AnTT project")
        mounts[name] = str(root)
    mir, executable = Path(mir).resolve(strict=True), Path(executable).resolve(strict=True)
    if not mir.is_file() or not mir.stat().st_size or not executable.is_file():
        raise BackendError("nonempty actual MIR and executable files are required")
    mir_data, executable_data = mir.read_bytes(), executable.read_bytes()
    if executable_data[:4] != b"\x7fELF":
        raise BackendError("the compilation certificate must bind actual ELF bytes")
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=False)
    mounts.update(std=str(tools.antt_root / "lib"), native=str(tools.antt_root / "lib/native"))
    inputs, candidate, gate = (directory / name for name in ("inputs", "candidate", "gate"))
    for name, project, extra in (("artifact_inputs", inputs, {}),
                                 ("artifact_candidate", candidate, {"artifact_inputs": str(inputs)}),
                                 ("artifact_gate", gate, {"artifact_inputs": str(inputs),
                                                          "artifact_candidate": str(candidate)})):
        (project / "src").mkdir(parents=True)
        (project / "antt-project.json").write_text(json.dumps({"name": name, "mounts": {**mounts, **extra},
            "native-extensions": ["nat", "list", "char", "string"]}, indent=2) + "\n")
    (directory / "input.mir").write_bytes(mir_data)
    (directory / "output.elf").write_bytes(executable_data)
    (inputs / "src/Lib.antt").write_text("from Prim.Native.Nat use ℕ\nfrom std.List use List, [], ◌∷◌, ◌++◌\n\n"
        + _byte_definitions("mir_bytes", mir_data) + "\n" + _byte_definitions("elf_bytes", executable_data))
    (candidate / "src/Lib.antt").write_text(_CANDIDATE.replace("{expression}", expression))
    (gate / "src/Lib.antt").write_text(_GATE)
    plan = {"kind": "literal-artifact-compilation-certificate", "outcome": "unproved", "directory": str(directory),
            "gate": str(gate), "model_mounts": mounts,
            "artifacts": {"mir": {"file": str(mir), "sha256": sha256(mir), "bytes": len(mir_data)},
                          "elf": {"file": str(executable), "sha256": sha256(executable), "bytes": len(executable_data)}},
            "generated_inputs": {name: _files(directory / name) for name in ("inputs", "candidate", "gate")},
            "model_inputs": {name: _files(path) for name, path in mounts.items()},
            "pending": ["actual backend certificate proof witness", "accepted typed compiler-model provenance",
                        "decode/crate/limits/main equality to actual Program.theorem", "source/MIR/process composition"]}
    if sha256(mir) != plan["artifacts"]["mir"]["sha256"] or mir.read_bytes() != mir_data:
        raise BackendError("MIR changed while reifying bytes")
    if sha256(executable) != plan["artifacts"]["elf"]["sha256"] or executable.read_bytes() != executable_data:
        raise BackendError("executable changed while reifying bytes")
    (directory / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")
    return plan


def check_compilation_certificate(mir, executable, expression, model_mounts, directory, tools, lock):
    """Run the real elaborator and BOTH kernels; preserve every actual failure.

    Even a checked candidate is a component under its captured mathematical
    environment. This does not supply the producer, authenticate models, join
    Program.theorem, or prove issue 16. No relaxed axiom/resource flags exist.
    """
    from cpp_contracts.verification import ProofTools

    if type(tools) is not ProofTools or tools.timeout < 1:
        raise BackendError("the concrete proof tools and a positive timeout are required")
    identity = tools.identity(lock, proof_scope="source-contracts")
    plan = prepare_compilation_certificate(mir, executable, expression, model_mounts, directory, tools)
    directory = Path(plan["directory"])
    cache = directory / "fresh-certificate-cache"
    cache.mkdir()
    result = {**plan, "tools": identity, "checks": {}}
    result["checks"]["elaboration"] = invoke([tools.antt, "check", "src"], Path(plan["gate"]),
        directory / "elaboration.log", timeout=tools.timeout, environment={"ANTT_CACHE_DIR": str(cache)})
    if result["checks"]["elaboration"]["status"] == "checked":
        log = directory / "both-kernels.log"
        kernel = invoke([tools.antt_core, "--kernel", "both", "-j", "2",
            "--allow-native-ext", "nat,list,char,string", "--show", CERTIFICATE_ROOTS[0],
            "--show", CERTIFICATE_ROOTS[1], cache], directory,
            log, timeout=tools.timeout)
        if kernel["exit_code"] in (0, 1):
            try:
                parsed = kernel_observations(log.read_bytes(), directories=[str(cache)],
                                             roots=CERTIFICATE_ROOTS, whole_exit=kernel["exit_code"])
            except BackendError as error:
                if kernel["exit_code"] == 0:
                    kernel.update(status="tool-error",
                                  reason="missing kernel phase, statement or axiom-free census: " + str(error))
                else:
                    kernel["observations_error"] = str(error)
            else:
                if parsed["raw_log_sha256"] != kernel["log_sha256"]:
                    raise BackendError("certificate kernel transcript changed")
                kernel["observations"] = parsed
        result["checks"]["both_kernels"] = kernel
    for name in ("inputs", "candidate", "gate"):
        if _files(directory / name) != plan["generated_inputs"][name]:
            raise BackendError("literal artifact goal or candidate changed during checking")
    if any(_files(path) != plan["model_inputs"][name] for name, path in plan["model_mounts"].items()):
        raise BackendError("mathematical compiler model changed during checking")
    if any(sha256(item["file"]) != item["sha256"] for item in plan["artifacts"].values()):
        raise BackendError("MIR or ELF bytes changed during checking")
    if (sha256(directory / "input.mir") != plan["artifacts"]["mir"]["sha256"]
            or sha256(directory / "output.elf") != plan["artifacts"]["elf"]["sha256"]):
        raise BackendError("copied certificate MIR or ELF bytes changed during checking")
    if tools.identity(lock, proof_scope="source-contracts") != identity:
        raise BackendError("proof tools changed during certificate checking")
    (directory / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def require_current_certificate(result):
    """Re-verify retained certificate inputs, artifacts, tools and logs."""
    if (not isinstance(result, dict)
            or result.get("kind") != "literal-artifact-compilation-certificate"
            or result.get("outcome") != "unproved"):
        raise BackendError("not an incomplete compilation certificate result")
    directory = Path(result["directory"])
    for name in ("inputs", "candidate", "gate"):
        if _files(directory / name) != result["generated_inputs"][name]:
            raise BackendError("literal artifact goal or candidate changed")
    if any(_files(path) != result["model_inputs"][name] for name, path in result["model_mounts"].items()):
        raise BackendError("mathematical compiler model changed")
    for key, copy_name in (("mir", "input.mir"), ("elf", "output.elf")):
        item = result["artifacts"][key]
        orig_path = Path(item["file"])
        copy_path = directory / copy_name
        if sha256(orig_path) != item["sha256"] or sha256(copy_path) != item["sha256"]:
            raise BackendError("retained certificate MIR or ELF bytes changed")
        if "bytes" in item and (orig_path.stat().st_size != item["bytes"] or copy_path.stat().st_size != item["bytes"]):
            raise BackendError("retained certificate MIR or ELF size changed")
        if key == "elf":
            for path in (orig_path, copy_path):
                with path.open("rb") as stream:
                    if stream.read(4) != b"\x7fELF":
                        raise BackendError("retained certificate ELF artifact is not ELF")
    if "tools" in result:
        for binary in result["tools"].get("binaries", {}).values():
            if sha256(binary["file"]) != binary["sha256"]:
                raise BackendError("certificate proof tool binary changed")
    cache = directory / "fresh-certificate-cache"
    checks = result.get("checks", {})
    if checks.get("elaboration", {}).get("status") == "checked" and "both_kernels" not in checks:
        raise BackendError("checked certificate elaboration requires both-kernel check")
    expected_kernel_args = [
        "--kernel", "both", "-j", "2", "--allow-native-ext", "nat,list,char,string",
        "--show", CERTIFICATE_ROOTS[0], "--show", CERTIFICATE_ROOTS[1], str(cache),
    ]
    for name, check in checks.items():
        if sha256(check["log"]) != check["log_sha256"]:
            raise BackendError("retained certificate log changed")
        if check.get("status") == "checked" and (type(check.get("exit_code")) is not int or check["exit_code"] != 0):
            raise BackendError("certificate check status contradicts exit code")
        if name == "both_kernels":
            if check.get("cwd") != str(directory) or check.get("command", [])[1:] != expected_kernel_args:
                raise BackendError("certificate kernel command differs")
            if check.get("status") == "checked" or "observations" in check:
                parsed = kernel_observations(Path(check["log"]).read_bytes(), directories=[str(cache)],
                                             roots=CERTIFICATE_ROOTS, whole_exit=check["exit_code"])
                if check.get("observations") != parsed:
                    raise BackendError("retained certificate kernel observations differ from log")
    return True
