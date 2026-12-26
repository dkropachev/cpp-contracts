"""An x86 path from the startup call through four linked functions to exit_group."""

import json
from pathlib import Path

from cpp_contracts.verification.check import snapshot
from ..codegen.elf import _literal_layout
from ..codegen.observation import _inputs, _models, _project, check_roots
from .baseline import inspect_baseline
from .elf import inspect_elf
from .rto import Refusal


MODEL = Path(__file__).parent / "model/Baseline.antt"
ROOTS = ("source_contract", "entry_precondition", "entry_contract", "parses", "intel_path", "amd_path")


def _path(placement):
    """Propose boundaries and stack events. Every step must match the actual dispatch."""
    memory = "memory"
    stores, runs, proofs = [], [], []
    pc = placement["main_call"]
    functions = {row["role"]: row["address"] for row in placement["functions"]}

    def step(length, requests="[]", count=0):
        nonlocal pc
        i = len(runs)
        before = f"r{i-1}" if i else "(initial h r)"
        runs.append(f"(r{i} : Regs) × Run c {before} {pc} {length} {requests} r{i}")
        trace = "step (" * count + "done" + ")" * count
        proofs.append(f"_, (refl, refl, refl, refl, refl, _, refl, {trace})")
        pc += length

    def write(length, address, value, *, push=False):
        nonlocal memory
        operation = "push" if push else "store"
        step(length, f"({operation} {address} {value})", 4 if push else 2)
        name = f"memory_{len(stores)}"
        stores.append(f"abbrev {name} : Contents → Contents\n"
                      f"{name} memory = update {memory} {address} {value}\n")
        memory = f"({name} memory)"

    def read(address):
        step(4, f"(load {memory} {address})", 2)

    def call(role, stack, parent):
        nonlocal pc
        resume = pc + 5
        write(5, stack - 8, f"(ELF_ET_DYN_BASE + {resume})", push=True)
        pc = functions[role]
        bp = stack - 16
        write(5, bp, parent)
        for length in (5, 4, 3, 6, 3):  # frame, limit check and stack adjustment
            step(length)
        if role == "main":
            step(5)
            call("bridge", bp - 112, bp)
        else:
            step(3)
            step(2)
            write(4, bp - 24, 41)
            if role == "arithmetic":
                step(3)
                step(2)
                write(4, bp - 32, 1)
                read(bp - 24)
                read(bp - 32)
            else:
                read(bp - 24)
                if role == "leaf":
                    step(5)
                call("arithmetic" if role == "leaf" else "leaf", bp - 96, bp)
        step(2)
        result_slot = bp - (40 if role in ("leaf", "arithmetic") else 32)
        write(4, result_slot, "(source 41)")
        read(result_slot)
        if role == "main":
            step(5)
            step(5)
            step(3, "div_flags", 1)
            step(3)
            for slot in (bp - 48, bp - 40):
                write(4, slot, "status")
                read(slot)
        step(4)
        read(bp)
        step(1, f"(pop {memory} {bp+8})", 3)
        pc = resume

    call("main", 0x7fffffffe000, 0)
    back = len(runs) - 1
    step(3)
    step(5)
    step(2)
    context = f"(syscallContext r{back+2} r{back+3})"
    runs.extend([f"(toNat (get r{back}.gpr {reg}) ≡ {value})"
                 for reg, value in (("rax", "status"), ("rbp", "0"), ("rsp", "0x7fffffffe000"))])
    runs.extend([f"(toNat (get r{back+2}.gpr rdi) ≡ status)",
                 f"(Regs-inUserMode r{back+3} ≡ false)",
                 f"(toNat {context}.rip ≡ (ELF_ET_DYN_BASE + {pc}))",
                 f"(decode (callNumber {context}) ≡ some Sysno.exit_group)",
                 f"""((A : Allocator) (scope : Scope) (i : ℕ)
        → linux_dispatch A scope i {context}
          ≡ kernel_bind (toWord (exitGroup i (ExitStatus.exited (ofNat 8 status))))
              (syscallReturn i {context}))""",
                 f"""((A : Allocator) (scope : Scope) (x : State)
        → Ends (isolated x) (linux_syscall A scope 0 {context}))"""])
    proofs.extend(["refl"] * 7 + ["(λ A scope i. refl)", "λ A scope x. read_state (read_state (finished refl))"])
    declarations = "\n".join(stores)
    declarations += "\nabbrev pub PathResult : CpuModel → UserConfig → Regs → Contents → Type 0\n"
    declarations += "PathResult c h r memory =\n    " + "\n    × ".join(runs)
    proof = ",\n    ".join(proofs)
    for vendor in ("intel", "amd"):
        declarations += f"""

pub {vendor}_path : (c : CpuModel) (h : UserConfig) (r : Regs) (memory : Contents)
  → PathResult (record c {{ vendor = Vendor.{vendor} }}) h r memory
unfolding x86_user_unfold
{vendor}_path c h r memory = ({proof})
"""
    return declarations


def _goal(project, data, placement):
    # The baseline has four dynamic pointers. Keep the scalar ELF reader's
    # refusal policy intact and use the placement check's static PIE layout.
    elf = inspect_elf(data)
    loads = [s for s in elf["segments"] if s["type"] == 1]
    segments = [dict(addr=s["virtual_address"], memSize=s["memory_size"], offset=s["offset"],
                     fileSize=s["file_size"], readable=bool(s["flags"] & 4),
                     writable=bool(s["flags"] & 2), executable=bool(s["flags"] & 1)) for s in loads]
    model = dict(sha256=placement["layout"]["sha256"], segments=segments, entry=elf["entry"],
                 phdr=64, phnum=7, alignments=[s["alignment"] for s in loads])
    layout, _ = _literal_layout(model, data)
    source = (project / "antt/src/Lib.antt").read_text()
    site = f"\nabbrev site_address : ℕ\nsite_address = {placement['main_call']}\n"
    imports, body = MODEL.read_text().split("-- Generated declarations")
    return imports + source + layout + site + body + _path(placement)


def check_baseline_trace(project, objects, binary, tools, directory):
    """Replay this baseline against the original generated source model at 41."""
    project = Path(project)
    binary = Path(binary)
    if binary.is_symlink() or not binary.is_file():
        raise Refusal("baseline binary must be a regular non-symlink file")
    directory = Path(directory).resolve()
    models = tools.rattle_root.parent / "x86-model"
    protected = [project.resolve(strict=True), Path(objects).resolve(strict=True), models.resolve(strict=True)]
    if any(directory.is_relative_to(path) or path.is_relative_to(directory) for path in protected):
        raise Refusal("baseline trace directory overlaps input workspace")
    before = snapshot(project)
    result = (project / "result.json").read_bytes()
    if json.loads(result)["generated_inputs"] != before:
        raise Refusal("baseline source model differs from the source assessment")
    data = binary.read_bytes()
    baseline = inspect_baseline(objects, linked=data)
    goal = _goal(project, data, baseline["placement"])
    directory.mkdir()
    identity = _models(models)
    _project(directory, project, models, tools.antt_root / "lib", goal)
    inputs = _inputs(directory)
    checks = check_roots(directory, tools, ROOTS)
    if (binary.is_symlink() or not binary.is_file()
            or before != snapshot(project) or identity != _models(models) or inputs != _inputs(directory)
            or (project / "result.json").read_bytes() != result or goal != _goal(project, data, baseline["placement"])
            or baseline != inspect_baseline(objects, linked=binary.read_bytes())):
        raise Refusal("baseline trace inputs changed")
    return {"outcome": "unproved", "baseline": baseline, "checks": checks,
            "model_digest": identity, "inputs": inputs, "source_inputs": before,
            "pending": ["runtime before the startup call", "loader and stack assumptions",
                        "memory and kernel replies", "compiler and optimized verdict correspondence"]}
