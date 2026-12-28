"""Observe the post-pass LLVM output of rustc's selected codegen session."""

from pathlib import Path
import re

from ..executable.llvm_ir import (
    X86_64_LINUX_DATALAYOUT, X86_64_LINUX_TRIPLE, compute_type_layout, parse_llvm_ir, parse_llvm_type,
)

DEFINE = re.compile(r"^define [^\n]*?@([^ (]+)\([^\n]*\{\n.*?^\}", re.M | re.S)


def _owners(ir, names):
    """Find LLVM-inlined owners by the exact rustc symbol in the alias-scope domain.

    LLVM creates these distinct domains on inlining a function with noalias
    parameters. They locate a body, never justify an aliasing assumption.
    """
    result = {}
    for ref, name in re.findall(r'^!(\d+) = distinct !\{!\d+, !"([^"]+)"\}$', ir, re.M):
        if name not in names:
            continue
        ids = re.findall(r'^!(\d+) = distinct !\{!\d+, !' + ref + r', !"', ir, re.M)
        if not ids:
            raise ValueError("missing LLVM inline scope identities")
        labels = [key for key, values in re.findall(r'^!(\d+) = !\{(!\d+(?:, !\d+)*)\}$', ir, re.M)
                  if set(re.findall(r"!(\d+)", values)).intersection(ids)]
        if not labels:
            raise ValueError("empty LLVM inline scope domain")
        result[(name, ref)] = re.compile(r"!(?:alias.scope|noalias) !(?:" + "|".join(labels) + r")\b")
    return result


def observe(raw, target, since):
    """Only fresh files named by rustc, including every ThinLTO partition."""
    selected = [f["preservation"] for f in raw["functions"] if f.get("preservation")]
    if not selected:
        raise ValueError("no LLVM roots")
    paths = selected[0]["llvm_paths"]
    units = selected[0]["partitions"]
    names, symbols = {}, set()
    for trees in selected:
        if trees.pop("llvm_paths") != paths or trees["partitions"] != units or trees["lto"] not in ("off", "thin-local"):
            raise ValueError("inconsistent partitions or unsupported cross-crate LTO")
        symbol = trees["symbol"]
        symbols.add(symbol)
        owners = {s["symbol"] for s in trees.get("sites", [])}
        names[symbol] = owners or {symbol}
        trees["llvm"] = []
        trees["llvm_inventory"] = []
    wanted = set.union(*names.values())
    if len(set(units)) != len(units) or not paths:
        raise ValueError("invalid codegen partition inventory")
    for unit, path in zip(units, paths, strict=True):
        path = Path(path)
        if (not path.resolve().is_relative_to(target) or not path.is_file() or path.is_symlink()
                or path.stat().st_mtime_ns < since):
            raise ValueError(f"missing or stale rustc LLVM output for {unit}")
        ir = path.read_text()
        headers = re.findall(r'^(?:target (?:datalayout|triple)|source_filename) = "[^"]+"$', ir, re.M)
        if (len(headers) != 3 or f'source_filename = "{unit}"' not in headers
                or re.search(r'^module asm', ir, re.M)):
            raise ValueError(f"unsupported LLVM module or wrong unit {unit}")
        scopes = _owners(ir, wanted - symbols) if wanted - symbols else {}
        functions = list(DEFINE.finditer(ir))
        if len(functions) != ir.count("\ndefine "):
            raise ValueError("unsupported LLVM definition syntax")
        remaining = set(scopes)
        for match in functions:
            name, body = match.group(1), match.group()
            tracked = wanted | symbols
            if any(name.strip('"').startswith(s + ".") for s in tracked):
                raise ValueError("unsupported split LLVM function " + name)
            belongs = {name: ["direct"]}
            for (owner, ref), pattern in scopes.items():
                if pattern.search(body):
                    remaining.remove((owner, ref))
                    belongs.setdefault(owner, []).append(ref)
            for trees in selected:
                symbol = trees["symbol"]
                owners = {n: belongs[n] for n in sorted(names[symbol].intersection(belongs))}
                if name == symbol and not trees["units"]:
                    raise ValueError("unexpected standalone LLVM copy")
                if not owners:
                    continue
                trees["llvm_inventory"].extend([unit, name, owner, domain]
                                               for owner, domains in owners.items() for domain in domains)
                attributes = re.findall(r'^attributes #\d+ = .*$', ir, re.M)
                empty = re.findall(r'^!\d+ = !\{\}$', ir, re.M)
                trees["llvm"].append(dict(unit=unit, symbol=name, owners=owners, body=body,
                                          context="\n".join(headers + attributes + empty)))
        if remaining:
            raise ValueError("unresolved LLVM inline domains")
        for name in wanted | symbols:
            if re.search(r'^@' + re.escape(name) + r'(?:\.|\s)', ir, re.M):
                raise ValueError("unsupported LLVM alias or split symbol " + name)


def _geometry(trees, layout):
    checks = [(layout.pointer_width_bits, 64), (layout.pointer_align_bytes, 8)]
    if "referent" in trees:
        for observed, ty in zip([trees["referent"], *trees["fields"]],
                                ["{ { ptr, i64 }, i64 }", "{ ptr, i64 }", "i64"], strict=True):
            data = compute_type_layout(parse_llvm_type(ty), layout)
            checks.extend(zip([observed["size"], observed["align"], *observed["offsets"]],
                              [data.size_bytes, data.abi_align_bytes, *data.field_offsets], strict=True))
    return checks


def add_llvm(spec):
    from .llvm_body import Function
    from .llvm_inline import regions

    profile = spec["profile"]
    if (profile["target_triple"] != X86_64_LINUX_TRIPLE or profile["pointer_width"] != 64
            or spec["transformations"]["target_layout"] != X86_64_LINUX_DATALAYOUT):
        raise ValueError("unsupported target triple or data layout")
    standalone = {}
    for name, claim in spec["claims"].items():
        trees = claim["trees"]
        if trees["abi"] != "Rust" or not trees["llvm"]:
            raise ValueError(f"{name}: unsupported ABI or absent emitted LLVM definition")
        actual = [(e["unit"], e["symbol"], owner, ref) for e in trees["llvm"]
                  for owner, domains in e["owners"].items() for ref in domains]
        if (len(actual) != len(set(actual))
                or sorted(actual) != sorted(tuple(k) for k in trees["llvm_inventory"])):
            raise ValueError("missing or duplicated LLVM symbol or inline domain")
        if (claim["memory"] == "buffer") != ("referent" in trees):
            raise ValueError("missing or unsupported LLVM referent layout")
        for emitted in trees["llvm"]:
            module = parse_llvm_ir(emitted["context"])
            if (module.target_datalayout != X86_64_LINUX_DATALAYOUT or module.target_triple != X86_64_LINUX_TRIPLE
                    or module.source_filename != emitted["unit"]):
                raise ValueError("LLVM module and MIR codegen unit disagree")
        checks = _geometry(trees, module.datalayout)
        if trees["units"]:
            emitted, = trees["llvm"]
            if [emitted["unit"]] != trees["units"] or emitted["symbol"] != trees["symbol"]:
                raise ValueError("LLVM and MIR symbol or partition mismatch")
            module = parse_llvm_ir(emitted["context"] + "\n" + emitted["body"])
            function, = module.functions.values()
            if function.name != trees["symbol"]:
                raise ValueError("wrong LLVM function")
            if function.name in standalone:
                raise ValueError("duplicated LLVM symbol")
            claim.pop("llvm", None)
            standalone[function.name] = (name, Function(function, module, claim, checks))
        else:
            claim["llvm_regions"] = regions(claim)
        claim["llvm_layout"] = sorted(set(checks))
    def leaf(symbol):
        name, target = standalone[symbol]
        claim = target.claim
        graph = claim["trees"]["optimized"]
        if (graph["arguments"] != 1 or graph["types"][:2] != ["u64", "u64"] or claim["memory"]
                or claim["writes"] or claim["contract"]["raw_clauses"]["requires"]
                or any(inst.opcode == "call" for block in target.blocks.values() for inst in block)):
            raise ValueError("expected a selected total unary LLVM leaf")
        if "llvm" not in claim:
            translate(target)
        return sorted(spec["claims"]).index(name), claim["llvm"]

    def translate(target):
        target.leaf = leaf
        body = target.program()
        target.claim.update(llvm=body, llvm_entry=target.entry, llvm_regions=[],
                            llvm_layout=sorted(set(target.checks)))

    for _, target in standalone.values():
        if "llvm" not in target.claim:
            translate(target)
    spec.update(llvm_stage="post-optimization LLVM IR")
