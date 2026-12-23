"""Check the source-derived result against a literal scalar main on x86-64.

The symbol selection is untrusted. The kernel checks the ELF parse, instruction
bytes, decoding and MOV semantics. Nothing here proves transfer from _start,
stack safety, return to a caller or a process exit.
"""

import json
from pathlib import Path
import re
import shutil

from cpp_contracts.inventory.extract import digest
from cpp_contracts.verification.check import invoke, snapshot

from .actions import BackendError, sha256
from .elf import _literal_layout, reify_elf
from .entry import EntryConfig


ROOTS = ("source_contract", "entry_precondition", "entry_contract", "parses",
         "executable_range", "decodes_load", "decodes_return", "writes_result")
IMPORTS = """from X86.Base.Bits use Byte, ofNat, toNat
from X86.Base.Size use Size, Size16Up
from X86.Base.Table use get
from X86.Config.Config use CpuModel
from X86.Decode.Encodable use decodeBytes
from X86.Encode.Portable use baseline
from X86.Insn.Instr use dispatch
from X86.Machine.Prog.Prog use ret
from X86.State.Mode use Mode
from X86.State.Regs use Regs
from X86.State.Regs.Gpr use rax
from X86.Syntax.General use Move, Branch
from X86.Syntax.Instr use Instr
from X86.Syntax.Operand use Reg, TwoOperands, RegMemImm
from X86.Init use ◌#◌
from X86User.Abi.Elf use File, File-ofList, Elf, Kind, Segment, Segment-byte, Segment-contains, parse
from X86User.Proofs.Unfold use all as x86_user_unfold
from std.List use List, map, [], ◌∷◌, ◌++◌
from std.Option use none, some
from std.Path use refl
"""


def _goal(project, model, entry):
    """Only the generated source model supplies the immediate. No expected-result parameter."""
    bodies = [s for s in model["symbols"] if s["name"] == "checked::main"]
    if len(bodies) != 1 or bodies[0]["size"] != 6:
        raise BackendError("the observation requires one six-byte checked::main")
    pc = bodies[0]["address"]
    index, = [i for i, segment in enumerate(model["segments"])
              if segment["executable"] and segment["addr"] <= pc
              and pc + 6 <= segment["addr"] + segment["fileSize"]]
    layout, segments = _literal_layout(model, Path(model["file"]).read_bytes())
    code = segments[index]
    if type(entry) is not EntryConfig:
        raise BackendError("an explicit scalar entry is required")
    entry.__post_init__()
    call = "source" + "".join(f" {n}" for n in entry.arguments)
    spec = (project / "specification/src/Lib.antt").read_text()
    public = spec.replace("cpp_contracts_checked.Scalar", "Rattle.checked.specs.Scalar")
    public += f"\nabbrev pub entry_status : ℕ\nentry_status = ({call}) % 256\n"
    if public != (project / "specs/Lib.antt").read_text():
        raise BackendError("entry arguments or source model differ from the Rattle specification")
    if (project / "specification/src/Scalar.antt").read_bytes() != (project / "specs/Scalar.antt").read_bytes():
        raise BackendError("source and Rattle scalar semantics differ")
    source = (project / "antt/src/Lib.antt").read_text()
    load_bytes = ", ".join(f"byte {pc+i}" for i in range(5))
    return IMPORTS + source + "\n" + layout + f"""
abbrev pub executable : File
executable = File-ofList (map (ofNat 8) elf_bytes)

pub parses : parse executable ≡ some expected
unfolding x86_user_unfold
parses = refl

pub executable_range : ({code}.executable ≡ true) × ({code}.writable ≡ false)
  × (Segment-contains {code} {pc} ≡ true) × (Segment-contains {code} {pc+5} ≡ true)
unfolding x86_user_unfold
executable_range = (refl, refl, refl, refl)

abbrev pub status : ℕ
status = ({call}) % 256

abbrev pub load_result : Instr
load_result = Instr.move (Move.mov Size.b32 (TwoOperands.reg (Reg.low rax) (RegMemImm.imm (ofNat 32 status))))

abbrev pub return_to_caller : Instr
return_to_caller = Instr.branch (Branch.ret Size16Up.b64 (0 # 16))

abbrev byte : ℕ → Byte
byte a = Segment-byte {code} executable a

abbrev load : X86.Init.Option Instr
load = decodeBytes (baseline Mode.long64 []) [ {load_bytes} ]

pub decodes_load : load ≡ some load_result
unfolding x86_user_unfold
decodes_load = refl

pub decodes_return : decodeBytes (baseline Mode.long64 []) [ byte {pc+5} ] ≡ some return_to_caller
unfolding x86_user_unfold
decodes_return = refl

pub writes_result : (cpu : CpuModel) (r : Regs)
  → (instruction : Instr) × (load ≡ some instruction)
    × (after : Regs) × (dispatch instruction (record {{ cpu = cpu; start = r }})
        (record r {{ rip = ofNat 64 (toNat r.rip + 5) }}) ≡ ret (tt, after))
    × (toNat (get after.gpr rax) ≡ status)
unfolding x86_user_unfold
writes_result cpu r = (load_result, decodes_load, _, refl, refl)
"""


def _models(root):
    files = {}
    for name in ("x86", "x86-user"):
        base = root / name / "antt"
        for path in [base / "antt-project.json", *sorted(base.rglob("*.antt"))]:
            files[str(path.relative_to(root))] = sha256(path)
    return digest(files)


def _project(directory, project, model_root, library, goal):
    def write(path, value):
        path.write_text(json.dumps({**value, "native-extensions": ["nat"]}) + "\n")

    # Use private project files so checking never writes the x86-model/antt.lib
    # symlink into a pinned checkout. Copy the linked third-party sources too.
    mounts = {"std": str(library), "native": str(library / "native")}
    for name, subdir in (("X86", "x86"), ("X86User", "x86-user")):
        original = model_root / subdir / "antt"
        config = json.loads((original / "antt-project.json").read_text())
        if config["name"] != name or config["src"] != name:
            raise BackendError("unexpected x86 project layout")
        target = directory / name
        shutil.copytree(original / name, target / name)
        write(target / "antt-project.json", {**config, "mounts": mounts})
        mounts[name] = str(target)
    spec = directory / "specification"
    shutil.copytree(project / "specification/src", spec / "src")
    write(spec / "antt-project.json", {"name": "cpp_contracts_checked",
                                       "mounts": {k: mounts[k] for k in ("std", "native")}})
    write(directory / "antt-project.json", {"name": "artifact_entry",
                                            "mounts": {**mounts, "cpp_contracts_checked": str(spec)}})
    (directory / "src").mkdir()
    (directory / "src/Lib.antt").write_text(goal)


def _inputs(directory):
    return {str(path.relative_to(directory)): sha256(path) for path in sorted(directory.rglob("*"))
            if path.is_file() and path.suffix in {".antt", ".json"} and "cache" not in path.relative_to(directory).parts}


def _checked(log):
    lines = log.splitlines()
    if ([line for line in lines if line.startswith("kernel:")] != ["kernel: new", "kernel: proved"]
            or not lines or lines[-1] != "passed"):
        return False
    census = re.compile(r"-- it rests on \d+ other items; items that took an answer from native code: \d+; axioms: none")
    if sum("axioms:" in line for line in lines) != len(ROOTS):
        return False
    for root in ROOTS:
        matches = [i for i, line in enumerate(lines) if line.startswith(f'"artifact_entry.{root}" : ')]
        if len(matches) != 1 or matches[0] + 1 >= len(lines) or not census.fullmatch(lines[matches[0] + 1]):
            return False
    return True


def check_observation(project, executable, entry, tools, directory):
    """Run the literal component on a freshly generated, source-checked project."""
    project, directory = Path(project), Path(directory).resolve()
    before = snapshot(project)
    try:
        model = reify_elf(executable)
        goal = _goal(project, model, entry)
    except BackendError as error:
        return {"outcome": "unsupported", "reason": str(error), "checks": {}}
    directory.mkdir()
    model_root = tools.rattle_root.parent / "x86-model"
    models = _models(model_root)
    _project(directory, project, model_root, tools.antt_root / "lib", goal)
    inputs = _inputs(directory)
    cache = directory / "cache"
    cache.mkdir()
    checks = {"elaboration": invoke([tools.antt, "check", "src"], directory, directory / "antt.log",
                                    timeout=tools.timeout, environment={"ANTT_CACHE_DIR": str(cache)})}
    if checks["elaboration"]["status"] == "checked":
        log = directory / "kernel.log"
        show = [arg for root in ROOTS for arg in ("--show", "artifact_entry." + root)]
        kernel = invoke([tools.antt_core, "--kernel", "both", "--allow-native-ext", "nat", *show, cache],
                        directory, log, timeout=tools.timeout)
        if kernel["status"] == "checked" and not _checked(log.read_text()):
            kernel.update(status="tool-error", reason="missing kernel phase, statement or axiom-free census")
        checks["both_kernels"] = kernel
    if (inputs != _inputs(directory) or snapshot(project) != before
            or sha256(executable) != model["sha256"] or _models(model_root) != models):
        raise BackendError("entry observation inputs changed")
    return {"outcome": "unproved", "scope": "literal main MOV result and RET decode only",
            "model_root": str(model_root), "model_digest": models,
            "directory": str(directory), "source_inputs": digest(before), "inputs": inputs,
            "arguments": list(entry.arguments), "elf_sha256": model["sha256"], "checks": checks,
            "pending": ["selection of checked::main by symbol", "transfer from _start", "RET stack and process semantics"]}


def require_current_observation(value, backend, arguments):
    """Check retained input identity, never historical proof authenticity."""
    model = backend["artifacts"]["checked"]
    try:
        goal = _goal(Path(backend["project"]), reify_elf(model["file"]), EntryConfig(tuple(arguments)))
    except BackendError as error:
        if value == {"outcome": "unsupported", "reason": str(error), "checks": {}}:
            return
        raise
    if value.get("outcome") != "unproved":
        raise BackendError("missing or relabelled entry observation")
    directory = Path(value["directory"])
    if ((directory / "src/Lib.antt").read_text() != goal
            or set(value["checks"]) != ({"elaboration", "both_kernels"}
                                        if value["checks"].get("elaboration", {}).get("status") == "checked"
                                        else {"elaboration"})
            or value["model_digest"] != _models(Path(value["model_root"]))
            or value["source_inputs"] != digest(backend["generated_inputs"])
            or value["arguments"] != list(arguments)
            or value["elf_sha256"] != backend["artifacts"]["checked"]["sha256"]
            or value["inputs"] != _inputs(directory)):
        raise BackendError("literal observation inputs differ from the selected executable and entry")
    for check in value["checks"].values():
        if sha256(check["log"]) != check["log_sha256"]:
            raise BackendError("literal observation checker log changed")
