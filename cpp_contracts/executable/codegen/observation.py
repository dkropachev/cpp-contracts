"""Check the source-derived result against a literal scalar main on x86-64.

The symbol selection is untrusted. The kernel checks the ELF parse, instruction
bytes, relative destination and register transfer to the Linux exit model.
The stack trace uses explicit translation and memory replies. Reaching the
call, general stack safety and process exit remain open.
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
         "executable_range", "decodes_load", "decodes_return", "writes_result",
         "decodes_call", "targets_main", "decodes_exit", "exit_argument", "stack_result")
SCOPE = "literal scalar call, stack return and modeled exit for an isolated root at a selected mapping"
PENDING = ("symbol selection and instruction boundaries", "reachability from _start",
           "loader placement, stack translation and memory replies", "instruction fetch and interference",
           "Linux state at syscall entry, other seccomp policies, scheduling and process progress")
STACK = Path(__file__).parent / "proofs" / "Stack.antt"
IMPORTS = """from X86.Base.Address use Loc, Loc-place, Contents, Contents-write, Contents-read
from X86.Base.Size use Size32Up
from X86.Config.Choice use Choice
from X86.Machine.Memory use Fence, StoreKind
from X86.Machine.Prog use Prog
from X86.Machine.Request use Req, Req-Ans
from X86.State.Regs.Gpr use rsp
from X86.State.Segment use Selector-ofBits, flatCode64, flatData, ring3
from X86.State.Control use SystemFlags-ofBits
from X86.State.Translation use AccessKind, Privilege, Translation
from X86User.Abi.ElfNumbers use USER_CS, USER_DS, X86_EFLAGS_IF
from X86User.Exec.SystemRegs use UserConfig-systemRegs
from X86User.Machine.UserConfig use UserConfig
from X86.Config.Config use Vendor
from X86.State.Regs use HiddenRegs-initial
from X86.State.Mode use Regs-inUserMode
from X86User.Machine.Entry use syscallContext
from X86User.Abi.Limits use ELF_ET_DYN_BASE
from X86User.Linux.Kernel use dispatch as linux_dispatch, syscall as linux_syscall
from X86User.Linux.State use State, KernelTask-new
from X86User.Linux.Monad use M
from X86User.Linux.Interface use interface
from X86User.Machine.KernelProg use KernelProg, KernelReq, KernelExit, ThreadEnd
from X86.State.Regs use UserRegs
from X86User.Linux.Return use syscallReturn
from X86User.Linux.Monad use toWord
from X86User.Machine.KernelProg use bind as kernel_bind
from X86.Base.Bits use Byte, ofNat, toNat
from X86.Base.Size use Size, Size16Up
from X86.Base.Table use get, set
from X86.Config.Config use CpuModel
from X86.Decode.Encodable use decodeBytes
from X86.Encode.Portable use baseline
from X86.Insn.Instr use dispatch
from X86.Insn.General.Branch use relativeTarget
from X86User.Abi.Sysno use Sysno, decode
from X86User.Linux.Exit use exitGroup
from X86User.Linux.Interface use ExitStatus
from X86User.Linux.Mm.Allocator use Allocator
from X86User.Linux.Monad use callNumber
from X86User.Linux.State use Scope
from X86User.Linux.Syscalls use doSyscall
from X86.Machine.Prog.Prog use ret
from X86.State.Mode use Mode
from X86.State.Regs use Regs, eqGpr
from X86.State.Regs.Gpr use rax, rdi
from X86.Syntax.General use Move, Branch, FarInstr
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
    # Both supported runtimes end _start in a direct call, a ten-byte
    # exit sequence and a five-byte jump to the overflow path. Use the
    # fixed position even on negative inputs. The kernel checks the bytes.
    starts = [s for s in model["symbols"] if s["name"] == "_start"]
    if len(starts) != 1 or starts[0]["address"] != model["entry"] or starts[0]["size"] < 20:
        raise BackendError("the observation requires one _start at the ELF entry with a call tail")
    site = model["entry"] + starts[0]["size"] - 20
    segment = model["segments"][index]
    if not segment["addr"] <= site <= segment["addr"] + segment["fileSize"] - 15:
        raise BackendError("call tail and main require the same executable segment")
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
    def window(address, length):
        return ", ".join(f"byte {address+i}" for i in range(length))

    resume = site + 5
    displacement = (pc - resume) % (1 << 64)
    return IMPORTS + source + "\n" + layout + f"""
abbrev pub executable : File
executable = File-ofList (map (ofNat 8) elf_bytes)

pub parses : parse executable ≡ some expected
unfolding x86_user_unfold
parses = refl

pub executable_range : ({code}.executable ≡ true) × ({code}.writable ≡ false)
  × (Segment-contains {code} {pc} ≡ true) × (Segment-contains {code} {pc+5} ≡ true)
  × (Segment-contains {code} {site} ≡ true) × (Segment-contains {code} {site+14} ≡ true)
unfolding x86_user_unfold
executable_range = (refl, refl, refl, refl, refl, refl)

abbrev pub status : ℕ
status = ({call}) % 256

abbrev pub load_result : Instr
load_result = Instr.move (Move.mov Size.b32 (TwoOperands.reg (Reg.low rax) (RegMemImm.imm (ofNat 32 status))))

abbrev pub return_to_caller : Instr
return_to_caller = Instr.branch (Branch.ret Size16Up.b64 (0 # 16))

abbrev byte : ℕ → Byte
byte a = Segment-byte {code} executable a

abbrev load : X86.Init.Option Instr
load = decodeBytes (baseline Mode.long64 []) [ {window(pc, 5)} ]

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

abbrev call_offset : X86.Base.Bits.Bits 64
call_offset = ofNat 64 {displacement}

pub decodes_call :
    decodeBytes (baseline Mode.long64 []) [ {window(site, 5)} ]
    ≡ some (Instr.branch (Branch.call Size16Up.b64 call_offset))
unfolding x86_user_unfold
decodes_call = refl

pub targets_main : (cpu : CpuModel) (r : Regs)
  → (let next : Regs = record r {{ rip = ofNat 64 {resume} }} in
        relativeTarget Size.b64 call_offset (record {{ cpu = cpu; start = r }}) next
        ≡ ret (ofNat 64 {pc}, next))
unfolding x86_user_unfold
targets_main cpu r = refl

abbrev pass_status : Instr
pass_status = Instr.move (Move.mov Size.b64 (TwoOperands.reg (Reg.low rdi) (RegMemImm.reg (Reg.low rax))))

abbrev load_number : Instr
load_number = Instr.move (Move.mov Size.b32 (TwoOperands.reg (Reg.low rax) (RegMemImm.imm (ofNat 32 231))))

pub decodes_exit :
    (decodeBytes (baseline Mode.long64 []) [ {window(resume, 3)} ] ≡ some pass_status)
  × (decodeBytes (baseline Mode.long64 []) [ {window(resume+3, 5)} ] ≡ some load_number)
  × (decodeBytes (baseline Mode.long64 []) [ {window(resume+8, 2)} ] ≡ some (Instr.far FarInstr.syscall))
unfolding x86_user_unfold
decodes_exit = (refl, refl, refl)

-- Model the ABI boundary explicitly. The caller can differ in every
-- register except the result and the assumed return address.
abbrev resumed : Regs → Regs → Regs
resumed caller body = record caller {{ gpr = set caller.gpr rax (get body.gpr rax); rip = ofNat 64 {resume} }}

pub exit_argument : (cpu : CpuModel) (r caller : Regs) (A : Allocator) (scope : Scope) (i : ℕ)
  → (body : Regs) × (dispatch load_result (record {{ cpu = cpu; start = r }})
       (record r {{ rip = ofNat 64 {pc+5} }}) ≡ ret (tt, body))
    × (arg : Regs) × (dispatch pass_status (record {{ cpu = cpu; start = resumed caller body }})
       (record (resumed caller body) {{ rip = ofNat 64 {resume+3} }}) ≡ ret (tt, arg))
    × (sys : Regs) × (dispatch load_number (record {{ cpu = cpu; start = arg }})
       (record arg {{ rip = ofNat 64 {resume+8} }}) ≡ ret (tt, sys))
    × (decode (callNumber sys.user) ≡ some Sysno.exit_group)
    × (doSyscall A scope i sys.user Sysno.exit_group ≡ exitGroup i (ExitStatus.exited (ofNat 8 status)))
unfolding x86_user_unfold
exit_argument cpu r caller A scope i = (_, refl, _, refl, _, refl, refl, refl)

abbrev site_address : ℕ
site_address = {site}

abbrev main_address : ℕ
main_address = {pc}
""" + STACK.read_text()


def _models(root):
    root = Path(root)
    files = {}
    for name in ("x86", "x86-user"):
        base = root / name / "antt"
        project_file = base / "antt-project.json"
        if not project_file.is_file():
            raise BackendError("missing x86 model project file: " + str(project_file))
        files[str(project_file.relative_to(root))] = sha256(project_file)
        for path in sorted(base.rglob("*.antt")):
            if not path.is_file():
                raise BackendError("invalid x86 model source: " + str(path))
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


def _checked(log, roots=ROOTS):
    lines = log.splitlines()
    if (not lines or lines[0] != "kernel: new"
            or [line for line in lines if line.startswith("kernel:")] != ["kernel: new", "kernel: proved"]
            or lines[-1] != "passed"):
        return False
    if any(line.startswith("antt-core:") for line in lines):
        return False
    if any(re.search(r"not checked: [1-9][0-9]* files? with statements alone", line) for line in lines):
        return False
    proved_index = lines.index("kernel: proved")
    census = re.compile(r"-- it rests on \d+ other items; items that took an answer from native code: \d+; axioms: none")
    if (sum("axioms:" in line for line in lines) != len(roots)
            or sum(line.startswith("-- it rests on") for line in lines) != len(roots)):
        return False
    previous = proved_index
    for root in roots:
        prefix = f'"artifact_entry.{root}" : '
        matches = [i for i, line in enumerate(lines) if line.startswith(prefix)]
        if (len(matches) != 1 or matches[0] <= previous or not lines[matches[0]][len(prefix):].strip()
                or matches[0] + 1 >= len(lines) or not census.fullmatch(lines[matches[0] + 1])):
            return False
        previous = matches[0]
    return True


def _fresh_cache(directory):
    cache = directory / "cache"
    cache.mkdir()
    return cache


def check_roots(directory, tools, roots):
    """Elaborate a fresh literal project and require both kernels for each named root."""
    if not roots or len(set(roots)) != len(roots):
        raise BackendError("expected distinct proof roots")
    cache = _fresh_cache(directory)
    checks = {"elaboration": invoke([tools.antt, "check", "src"], directory, directory / "antt.log",
                                    timeout=tools.timeout, environment={"ANTT_CACHE_DIR": str(cache)})}
    if checks["elaboration"]["status"] == "checked":
        log = directory / "kernel.log"
        show = [arg for root in roots for arg in ("--show", "artifact_entry." + root)]
        kernel = invoke([tools.antt_core, "--kernel", "both", "--allow-native-ext", "nat", *show, cache],
                        directory, log, timeout=tools.timeout)
        if kernel["status"] == "checked" and not _checked(log.read_text(), roots):
            kernel.update(status="tool-error", reason="missing kernel phase, statement or axiom-free census")
        checks["both_kernels"] = kernel
    return checks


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
    checks = check_roots(directory, tools, ROOTS)
    if (inputs != _inputs(directory) or snapshot(project) != before
            or sha256(executable) != model["sha256"] or _models(model_root) != models):
        raise BackendError("entry observation inputs changed")
    return {"outcome": "unproved", "scope": SCOPE,
            "model_root": str(model_root), "model_digest": models,
            "directory": str(directory), "source_inputs": digest(before), "inputs": inputs,
            "arguments": list(entry.arguments), "elf_sha256": model["sha256"], "checks": checks,
            "pending": list(PENDING)}


def require_current_observation(value, backend, arguments):
    """Check retained input identity, never historical proof authenticity."""
    model = backend["artifacts"]["checked"]
    try:
        goal = _goal(Path(backend["project"]), reify_elf(model["file"]), EntryConfig(tuple(arguments)))
    except BackendError as error:
        if value == {"outcome": "unsupported", "reason": str(error), "checks": {}}:
            return
        raise
    if (value.get("outcome") != "unproved" or value.get("scope") != SCOPE
            or value.get("pending") != list(PENDING)):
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
    expected_show = [arg for root in ROOTS for arg in ("--show", "artifact_entry." + root)]
    for name, check in value["checks"].items():
        if (not isinstance(check, dict) or "log" not in check or "log_sha256" not in check
                or sha256(check["log"]) != check["log_sha256"]):
            raise BackendError("literal observation checker log changed")
        if check.get("cwd") != str(directory):
            raise BackendError("literal observation checker directory differs")
        command = check.get("command")
        if not isinstance(command, list) or len(command) < 2:
            raise BackendError("literal observation checker command is malformed")
        if name == "elaboration" and command[1:] != ["check", "src"]:
            raise BackendError("literal observation elaboration command differs")
        if name == "both_kernels" and command[1:] != [
                "--kernel", "both", "--allow-native-ext", "nat", *expected_show, str(directory / "cache")]:
            raise BackendError("literal observation kernel command differs")
        if check.get("status") == "checked":
            if type(check.get("exit_code")) is not int or check["exit_code"] != 0:
                raise BackendError("literal observation check status contradicts exit code")
            if name == "both_kernels" and not _checked(Path(check["log"]).read_text(), ROOTS):
                raise BackendError("literal observation kernel log fails root or axiom checks")
