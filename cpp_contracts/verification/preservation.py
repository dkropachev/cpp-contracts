"""Check Rust source contracts and preservation at the selected rustc MIR stage."""

import json
from pathlib import Path
import subprocess

from ..rust_frontend import lowering, preservation
from ..rust_frontend.extract import RustToolError
from ..shared import scalar
from ..shared.schema import canonical_digest
from . import trace, transfer
from .check import VerificationError, file_hash

MODULES = [scalar.SCALAR_ANTT_PATH, Path(__file__).with_name("Collections.antt"),
           Path(__file__).with_name("Preservation.antt")]


def _term(node):
    if type(node) is int or node in ("panicAbort", "invalid"):
        return str(node)
    op, *args = node
    return f"({op} {' '.join(_term(a) for a in args)})"


def _environment(entry, names):
    env = "0"
    for slot, value in zip(entry, names.values(), strict=True):
        env = f"cond (eqb i {slot}) {value} ({env})"
    return f"(λ i. {env})"


def _exchange(lines, prove, link, claim, post):
    # The source context branches on the peer outcome. The decoded startup
    # branches on read(2)'s byte count. Ordered writes to the observer cell
    # denote the request record, the read count and any returned word.
    frames = {k: bytes.fromhex(v) for k, v in link["frames"].items()}
    entry = link["startup"]
    request = int.from_bytes(b"\x01" + frames["request"], "big")
    word = "(parameter 1)"
    success = (f"(invoke 0 {claim['source_entry'][0]} {word} 3 source0 "
               "(write (parameter 3) (sourceExit 0 (literal 0))))")
    machine = (f"(invoke 0 {claim['llvm_entry'][0]} {word} 3 machine0 "
               "(write (parameter 3) (mirExit 0 (literal 0))))")
    lines.extend([
        "abbrev pub loaded : Program",
        f"loaded = write (literal {request}) (write (parameter 2) "
        f"(choose (equal (parameter 2) (literal 0)) (mirExit 0 (literal {entry['cancel']})) "
        f"(choose (equal (parameter 2) (literal {entry['width']})) {machine} "
        f"(mirExit 0 (literal {entry['error']})))))",
    ])
    checks = [f"eqb ({entry['frame']} % 16) 0", f"eqb {entry['count']} {len(frames['request'])}"]
    for ref in link["references"]:
        # RIP after the operand plus its signed displacement. Use the
        # low 32 bits here. The ELF reader also checks signed range.
        checks.append(f"eqb (({ref['place']} + 4 + {ref['encoded']}) % 4294967296) {ref['target']}")
    for index, (count, body) in enumerate((
        (len(frames["prefix"])+8, success),
        (len(frames["error"]), "(sourceExit 0 (literal 1))"),
        (0, "(sourceExit 0 (literal 2))"),
    )):
        env = f"(λ i. cond (eqb i 1) p0 (cond (eqb i 2) {count} 0))"
        lines.extend([f"abbrev pub peer{index} : Program",
                      f"peer{index} = write (literal {request}) (write (literal {count}) {body})"])
        checks.append(f"refines peer{index} loaded {env} {env} 0")
        if index == 0:
            checks.append(f"execute loaded {env} nil 1 0 start "
                          f"(λ tag status result history. eqb tag 0 && eqb status 0 && ({post}))")
    prove("sourceToLoaded", "(p0 : ℕ) → p0 < 18446744073709551616 → (" + " && ".join(checks)
          + ") ≡ true", ["p0", "bound"])


def _certificate(spec, theorem):
    lines = [*(f"pub mod {p.stem}" for p in MODULES), scalar.SCALAR_IMPORTS,
             scalar.SCALAR_RULES.replace("from Scalar use", "from preservation.Scalar use"),
             "from native.Bits use bit_laws", "from preservation.Collections use nil",
             "from preservation.Preservation use Program, assign, pair, write, choose, allocate, fetch, deposit, finalByte, "
             "relocate, vacant, destroy, invalid, spans, invoke, sourceExit, mirExit, panicAbort, start, execute, refines"]
    goals = {}
    for i, claim in enumerate(spec["claims"].values()):
        names = {key: f"p{j}" for j, key in enumerate(claim["names"])}
        inputs = [f"({p} : ℕ)" for p in names.values()]
        bounds = [f"{p} < {limit}" for p, limit in zip(names.values(), claim["limits"], strict=True)]
        params = [*names.values(), *(f"h{j}" for j in range(len(bounds)))]
        sides = ("source", "mir", "optimized") if "codegen_stage" in spec else ("source", "mir")
        envs = {}
        terms = {}
        for side in sides:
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
        if "codegen_stage" in spec:
            layout = " && ".join(f"eqb {actual} {required}" for actual, required in claim["layout_checks"])
            prove(f"layout{i}", f"({layout}) ≡ true", [])
            for first, law in (("mir", "lowers"), ("source", "composes")):
                relation = f"spans {first}{i} optimized{i} {envs[first]} {envs['optimized']} fail ≡ true"
                prove(f"{law}{i}", " → ".join([*inputs, *bounds, "(fail : ℕ)", relation]), [*params, "fail"])
            for j, path in enumerate(claim["fragments"]):
                label = f"region{i}p{j}"
                lines.append(f"abbrev pub {label} : Program\n{label} = {_term(path['program'])}")
                fixed = "constant" in path
                values = {"x": str(path["constant"])} if fixed else names
                dst = _environment(path["entry"], values)
                args, assumptions = ([], []) if fixed else (params, [*inputs, *bounds])
                for first, law in (("mir", "inlined"), ("source", "composedInline")):
                    src = _environment(claim[first + "_entry"], values)
                    relation = f"spans {first}{i} {label} {src} {dst} fail ≡ true"
                    prove(f"{law}{i}p{j}", " → ".join([*assumptions, "(fail : ℕ)", relation]), [*args, "fail"])
        unit = {"contract": claim["contract"], "source_receipt": {}, "parameters": []}
        witness = dict(zip(names, map(str, claim["witness"]), strict=True))
        inhabited = scalar._contract_boolean(unit, "requires", witness, "0")
        prove(f"admitted{i}", f"({inhabited}) ≡ true", [])
        pre = scalar._contract_boolean(unit, "requires", names, "0")
        state = {w["name"]: "cell" for w in claim["writes"]}
        if claim["memory"] == "buffer":
            cap, length, byte, _ = names
            state = {cap: names[cap], length: "cell", byte: f"(finalByte history {names[byte]})"}
        post = scalar._contract_boolean(unit, "ensures", names, "result", post_state=state)
        for side in sides:
            goal = (f"execute {side}{i} {envs[side]} nil 1 0 start "
                    f"(λ tag result cell history. eqb tag 0 && ({post})) ≡ true")
            prove(f"{side}Law{i}", " → ".join([*inputs, *bounds, f"({pre}) ≡ true", goal]), [*params, "req"])
        if "llvm_stage" in spec:
            layout = " && ".join(f"eqb {a} {b}" for a, b in claim["llvm_layout"])
            prove(f"llvmLayout{i}", f"({layout}) ≡ true", [])
            if "llvm" in claim:
                terms["llvm"] = _term(claim["llvm"])
                lines.append(f"abbrev pub llvm{i} : Program\nllvm{i} = {terms['llvm']}")
                env = _environment(claim["llvm_entry"], names)
                goal = f"spans optimized{i} llvm{i} {envs['optimized']} {env} fail ≡ true"
                prove(f"emits{i}", " → ".join([*inputs, *bounds, f"({pre}) ≡ true", "(fail : ℕ)", goal]),
                      [*params, "req", "fail"])
                law = (f"execute llvm{i} {env} nil 1 0 start "
                       f"(λ tag result cell history. eqb tag 0 && ({post})) ≡ true")
                prove(f"llvmLaw{i}", " → ".join([*inputs, *bounds, f"({pre}) ≡ true", law]), [*params, "req"])
                if "machine_stage" in spec:
                    terms["machine"] = _term(claim["machine"])
                    lines.append(f"abbrev pub machine{i} : Program\nmachine{i} = {terms['machine']}")
                    goal = f"refines llvm{i} machine{i} {env} {env} fail ≡ true"
                    prove(f"assembles{i}", " → ".join([*inputs, *bounds, f"({pre}) ≡ true", "(fail : ℕ)", goal]),
                          [*params, "req", "fail"])
                    law = (f"execute machine{i} {env} nil 1 0 start "
                           f"(λ tag result cell history. eqb tag 0 && ({post})) ≡ true")
                    prove(f"machineLaw{i}", " → ".join([*inputs, *bounds, f"({pre}) ≡ true", law]), [*params, "req"])
            for j, region in enumerate(claim["llvm_regions"]):
                suffix = f"{i}r{j}"
                for side in ("lowered", "program"):
                    label = side + suffix
                    terms[side] = _term(region[side])
                    lines.append(f"abbrev pub {label} : Program\n{label} = {terms[side]}")
                helpers = region["auxiliary"]
                args = [f"a{k}" for k in range(len(helpers["limits"]))]
                assumptions = [*(f"({a} : ℕ)" for a in args),
                               *(f"{a} < {limit}" for a, limit in zip(args, helpers["limits"], strict=True))]
                env = _environment(helpers["entry"], dict(enumerate(args)))
                aux = _term(helpers["program"])
                law = (f"execute {aux} {env} nil 1 0 start "
                       f"(λ tag result cell history. eqb tag 0 && ltb result {helpers['limit']}) ≡ true")
                prove("llvmBound" + suffix, " → ".join([*assumptions, law]), [*args, *(a+"h" for a in args)])
                src = _environment(region["lowered_entry"], {"value": "x"})
                dst = _environment(region["entry"], {"value": "x"})
                relation = f"spans lowered{suffix} program{suffix} {src} {dst} fail ≡ true"
                prove("emitsInline" + suffix,
                      f"(x : ℕ) → x < {region['limits'][0]} → (fail : ℕ) → {relation}", ["x", "bound", "fail"])
                if "machine_stage" in spec:
                    terms["machine"] = _term(region["machine"]["program"])
                    lines.append(f"abbrev pub object{suffix} : Program\nobject{suffix} = {terms['machine']}")
                    relation = f"spans program{suffix} object{suffix} {dst} {dst} fail ≡ true"
                    prove("assemblesInline" + suffix,
                          f"(x : ℕ) → x < {region['limits'][0]} → (fail : ℕ) → {relation}", ["x", "bound", "fail"])
        if "linkage" in spec:
            _exchange(lines, prove, spec["linkage"], claim, post)
    return trace.render_certificate(lines, goals, theorem)


def _binding(spec, lock, tools):
    files = [Path(__file__), Path(preservation.__file__), Path(lowering.__file__), *MODULES, Path(transfer.__file__),
             Path(trace.__file__), Path(__file__).with_name("check.py")]
    if "llvm_stage" in spec:
        from ..rust_frontend import llvm, llvm_body, llvm_inline
        from ..executable.llvm_ir import datalayout, parser, source_spec
        files.extend(Path(m.__file__) for m in (llvm, llvm_body, llvm_inline, datalayout, parser, source_spec))
    if "machine_stage" in spec:
        from ..rust_frontend import machine, machine_inline, rlib
        from ..executable.target_x86_64 import decoder, elf_obj, extract, semantics
        files.extend(Path(m.__file__) for m in (machine, machine_inline, rlib, decoder, elf_obj, extract, semantics))
    if "linkage" in spec:
        from ..executable.composition import boundaries, elf
        from ..rust_frontend import static_link
        files.extend(Path(m.__file__) for m in (static_link, boundaries, elf))
    return {
        "spec": canonical_digest(spec), "lock": file_hash(lock),
        "scalar": scalar.shared_scalar_identity(), "tools": transfer._identity(lock, tools),
        "implementation": {p.parent.name + "/" + p.name: file_hash(p) for p in files},
    }


def verify_preservation(manifest_path, toolchain_lock, output, tools, *, expected=None, exchange=None, **selection):
    """Re-extract before and after checking. Caller data cannot replace either tree."""
    def derive(*, build=False):
        spec = preservation.derive_preservation(manifest_path, **selection)
        if exchange is not None:
            from ..rust_frontend import static_link
            static_link.link(spec, selection["target_dir"], root / "image", exchange, build=build)
        return spec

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
    if selection.get("codegen"):
        report.update(kind="rust-source-codegen-mir", codegen_stage=lowering.END, lowering="unproved")
        report["premises"].append(
            "Pinned codegen item selection, typed MIR layouts, inline scope attribution and live-in/live-out mapping.")
    if selection.get("llvm"):
        report.update(kind="rust-source-llvm", llvm="unproved")
        report["premises"].extend([
            "Pinned LLVM IR serialization, well-formed SSA, textual parsing, target ABI and instruction translation.",
            "Valid Rust references, initialized disjoint byte allocations, non-wrapping addresses and sufficient stack.",
            "Inline scope domains and named SSA live-ins/outs identify the selected fragments. Caller context excluded.",
        ])
    if selection.get("machine"):
        report.update(kind="rust-source-object", machine="unproved", linkage="unproved", archives=[])
        selection["archive_log"] = report["archives"]
        report["premises"].extend([
            "Faithful archive and ELF parsing, byte decoding and symbolic execution on baseline Linux x86-64.",
            "System V integer ABI, valid return address, aligned private stack and red zone, CPU forward progress.",
        ])
        if exchange is None:
            report["premises"].append(
                "Relocations resolve to the selected definitions without interposition or instruction changes.")
        if selection.get("inline_sites"):
            report["premises"].append(
                "Reviewed caller instruction boundaries, live registers, private slots and handoffs at inline sites. "
                "No claim for the enclosing code or for execution between separate ranges.")
    try:
        if exchange is not None:
            report.update(kind="rust-static-exchange", executable="unproved")
            if not selection.get("machine") or selection.get("inline_sites") or not selection.get("target_dir"):
                raise ValueError("static exchange requires a standalone machine claim and Cargo target")
            from ..rust_frontend.static_link import RUNTIME
            report["premises"].extend([
                "Faithful static image and syscall translation, including the byte-order and record model.",
                *(RUNTIME[k] for k in ("loader", "stack", "syscalls", "peer")),
            ])
        spec = derive(build=True)
        report["profile"] = spec["profile"]
        if any(c.get("llvm_regions") for c in spec["claims"].values()):
            report["premises"].append(
                "Each caller-supplied SSA operand at an inline interval is initialized, defined and non-poison. "
                "This includes scalar live-ins, extracted shift counts and both unsigned scale inputs. "
                "The bounds proofs start at those inputs and do not establish caller definedness.")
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
        claims = {}
        for i, (name, claim) in enumerate(spec["claims"].items()):
            laws = [f"{law}{i}" for law in ("admitted", "sourceLaw", "preserves", "mirLaw")]
            if "codegen_stage" in spec:
                laws.extend(f"{law}{i}" for law in ("layout", "lowers", "composes", "optimizedLaw"))
                laws.extend(f"{law}{i}p{j}" for j in range(len(claim["fragments"]))
                            for law in ("inlined", "composedInline"))
            if "llvm_stage" in spec:
                laws.append(f"llvmLayout{i}")
                if "llvm" in claim:
                    laws.extend([f"emits{i}", f"llvmLaw{i}"])
                laws.extend(f"{law}{i}r{j}" for j in range(len(claim["llvm_regions"]))
                            for law in ("llvmBound", "emitsInline"))
            if "machine_stage" in spec:
                if "machine" in claim:
                    laws.extend([f"assembles{i}", f"machineLaw{i}"])
                laws.extend(f"assemblesInline{i}r{j}" for j in range(len(claim["llvm_regions"])))
            if "linkage" in spec:
                laws.append("sourceToLoaded")
            claims[name] = {"instance": claim["instance"], "location": claim["location"],
                            "theorems": ["preservation." + law for law in laws]}
        if "codegen_stage" in spec:
            report.update(lowering="checked", transformations=spec["transformations"])
        if "llvm_stage" in spec:
            report.update(llvm="checked", llvm_stage=spec["llvm_stage"])
        if "machine_stage" in spec:
            if len(report["archives"]) != 2:
                raise trace.TransferFailure("freshness", "missing rustc archive receipts")
            report.update(machine="checked", machine_stage=spec["machine_stage"])
        if "linkage" in spec:
            report.update(linkage="checked", executable="conditional", entry="_start",
                          runtime=spec["linkage"]["runtime"])
        report.update(status="checked", passed=True, source_correspondence="checked", claims=claims)
    except trace.TransferFailure as exc:
        report.update(status="unproved", stage=exc.stage, reason=str(exc))
    except (RustToolError, VerificationError, OSError, subprocess.SubprocessError) as exc:
        report.update(status="tool-error", reason=str(exc))
    except (KeyError, IndexError, TypeError, ValueError, RecursionError) as exc:
        report.update(reason=str(exc))
    (root / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report
