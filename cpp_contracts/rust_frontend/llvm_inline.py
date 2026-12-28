"""Pure SSA intervals originating at inline-only scalar MIR scopes."""

import re

from ..executable.llvm_ir.parser import _parse_instruction
from .llvm_body import constant, guarded, parameter
from .preservation import literal

WORD = 1 << 64
WIDE = 1 << 128


def _uses(lines, name):
    token = re.compile(re.escape(name) + r"(?![a-zA-Z0-9._-])")
    return [s for s in lines if not s.startswith(name + " = ") and token.search(s)]


def _group(lines, begin, count):
    group = [_parse_instruction(line) for line in lines[begin:begin+count]]
    if len(group) != count or any(not i.dest or i.metadata for i in group):
        raise ValueError("unexpected effect or missing instruction inside LLVM inline region")
    return group


def _instruction(inst, op, flags=(), **operands):
    if (inst.opcode != op or inst.flags != flags
            or any(inst.operands.get(k) != v for k, v in operands.items())):
        raise ValueError(f"unsupported LLVM inline instruction: {inst.raw}")
    return inst.operands


def _result(value):
    return ("mirExit", 0, value)


def _fallthrough(site, paths, lines, count):
    block, = site["region"]["blocks"]
    path, = paths
    output, = block["statements"][0]["dest"]
    sink, = block["next"]["dest"]
    if (block["next"]["value"]["operation"] != "Shl"
            or block["previous"]["value"]["cast"] != "i64 as u64"):
        raise ValueError("unsupported LLVM inline boundary")
    # The SSA name comes from the actual rustc local. LLVM suffixes
    # distinguish each further copy. Locate through the live consumer.
    found = []
    for i, line in enumerate(lines):
        if not re.fullmatch(rf"%_{sink}(?:\.i\d*)? = shl i64 %_{output}(?:\.i\d*)?, %\S+", line):
            continue
        op, mask, cast, shift = _group(lines, i-3, 4)
        a = _instruction(op, "xor", type="i64")
        if not a["lhs"].startswith("%") or _uses(lines, op.dest) != [shift.raw]:
            raise ValueError("lost scalar LLVM live-in or additional live-out")
        identity = re.escape(a["lhs"])
        if not (re.search(r"i64 noundef " + identity + r"[,)]", lines[0]) or any(
                re.fullmatch(identity + r" = load i64, ptr %\S+, align 8, !noundef !\d+", s) for s in lines)):
            raise ValueError("unidentified inline scalar live-in")
        m = _instruction(mask, "and", type="i8", rhs="63")
        # The byte is a caller live-in. Bind the actual extracted field,
        # even though validity of the returned aggregate remains a premise.
        if i < 4 or not re.fullmatch(re.escape(m["lhs"]) + r" = extractvalue \{ i16, i8 \} %\S+, 1", lines[i-4]):
            raise ValueError("unsupported shift-count producer")
        _instruction(cast, "zext", ("nneg",), src_type="i8", dst_type="i64", value=mask.dest)
        _instruction(shift, "shl", type="i64", lhs=op.dest, rhs=cast.dest)
        # The intervening shift-count operations are independent of
        # the selected data flow. Check their definedness universally.
        low = ("convert", 64, parameter(1))
        aux = guarded(("less", low, literal(128)), _result(low))
        found.append(dict(
            input=a["lhs"], output=op.dest, consumer=shift.raw, instructions=lines[i-3:i],
            entry=[1], limits=[WORD], lowered=path["program"], lowered_entry=path["entry"],
            program=_result(("xor_bits", parameter(1), literal(constant(a["rhs"], 64)))),
            auxiliary=dict(inputs=[m["lhs"]], entry=[1], limits=[256], program=aux, limit=64),
        ))
    if len(found) != count:
        raise ValueError("missing, duplicated or unsupported inline shift consumer")
    return found


def _scale(group):
    """Prove the producer never reaches the sign bit before icmp samesign."""
    a, b, c, d, e = group
    first = _instruction(a, "zext", src_type="i64", dst_type="i128")
    scale = _instruction(b, "mul", ("nuw", "nsw"), type="i128", lhs=a.dest)
    ratio = _instruction(c, "udiv", type="i32")
    _instruction(d, "zext", ("nneg",), src_type="i32", dst_type="i128", value=c.dest)
    _instruction(e, "add", ("nuw", "nsw"), type="i128", lhs=b.dest, rhs=d.dest)
    if not first["value"].startswith("%") or not ratio["lhs"].startswith("%"):
        raise ValueError("unrecognized wide input producer")
    # Only this unsigned scale/divide family is modeled. All intermediate
    # arithmetic must fit the signed as well as the unsigned result range.
    multiplier = constant(scale["rhs"], 128)
    divisor = constant(ratio["rhs"], 32)
    if (multiplier, divisor) != (1000, 1000000):
        raise ValueError("unsupported LLVM scale or divisor")
    product = ("multiply", WIDE, parameter(1), literal(multiplier))
    quotient = ("divide", parameter(2), literal(divisor))
    total = ("add", WIDE, product, quotient)
    bounded = _result(total)
    for test in (("fits_mul", WIDE // 2, parameter(1), literal(multiplier)),
                 ("less", quotient, literal(1 << 31)),
                 ("fits_add", WIDE // 2, product, quotient)):
        bounded = guarded(test, bounded)
    return dict(inputs=[first["value"], ratio["lhs"]], entry=[1, 2],
                limits=[WORD, 1 << 32], program=bounded, limit=WIDE // 2)


def _handoff(lines, i, output):
    """Follow a live SSA result, possibly through one matching phi edge.

    This binds the concrete consumer and address. The proof ends at the
    store operand and does not execute the caller's store.
    """
    uses = _uses(lines, output)
    if not uses:
        raise ValueError("missing LLVM inline consumer")
    edge, value = None, output
    if " = phi i64 " in uses[0]:
        phi = _parse_instruction(uses[0])
        edge, = [v["block"] for v in phi.operands["incoming"] if v["value"] == output]
        previous = next(s.split(":")[0] for s in reversed(lines[:i]) if re.match(r"^\S+:", s))
        if previous != edge:
            raise ValueError("wrong LLVM field phi predecessor")
        value = phi.dest
    store, = [s for s in _uses(lines, value) if s.startswith(f"store i64 {value}, ptr %")]
    ptr = _instruction(_parse_instruction(store), "store", ptr_type="ptr", align=8)["ptr"]

    def definition(name):
        line, = [s for s in lines if s.startswith(name + " = ")]
        return _parse_instruction(line)

    address = definition(ptr)
    if address.opcode == "phi":
        ptr, = [v["value"] for v in address.operands["incoming"] if v["block"] == edge]
        address = definition(ptr)
    offset = 0
    if address.opcode == "getelementptr":
        a = _instruction(address, "getelementptr", ("inbounds", "nuw"), base_type="i8", ptr_type="ptr")
        index, = a["indices"]
        if index["type"] != "i64":
            raise ValueError("unexpected LLVM field offset")
        ptr, offset = a["ptr"], constant(index["value"], 64)
        address = definition(ptr)
    allocation = _instruction(address, "alloca", align=8)
    return dict(base=ptr, offset=offset, allocation=allocation["type"], store=store, edge=edge)


def _narrow(site, paths, lines, count):
    """The outer select masks poison from speculative trunc nuw."""
    dynamic, bypass = paths
    block, = [b for b in site["region"]["blocks"] if b["kind"] == "switch"]
    incoming = block["incoming"]
    test = incoming["test"]
    op = test["value"]
    local, = block["previous"]["dest"]
    wide, = block["previous"]["value"]["operand"]["copy"]
    if (block["previous"]["value"]["cast"] != "u128 as u64" or op["operation"] != "Gt"
            or op["type"] != "u128" or op["args"][0] != {"copy": [wide]}
            or op["args"][1]["type"] != "u128" or incoming["discr"] != {"move": test["dest"]}
            or incoming["zero"] != dynamic["block"] or incoming["one"] != bypass["block"]
            or dynamic["entry"] != bypass["entry"]):
        raise ValueError("inconsistent optimized MIR narrowing edges")
    x = parameter(1)
    slot, = dynamic["entry"]
    lowered = ("choose", ("less", literal(op["args"][1]["bits"]), x),
               ("assign", slot, literal(bypass["constant"]), bypass["program"]),
               ("assign", slot, ("convert", WORD, x), dynamic["program"]))
    found = []
    for i, line in enumerate(lines):
        if not re.fullmatch(rf"%_{local}\.sroa\.0\.0(?:\.i\d*)+ = select i1 .+", line):
            continue
        group = _group(lines, i-9, 10)
        producer, guard, first, second, choose, out = group[4:]
        if not re.fullmatch(rf"%_{wide}(?:\.i\d*)+", producer.dest):
            continue
        bound = _scale(group[:5])
        outer = _instruction(guard, "icmp", ("samesign",), predicate="ugt", type="i128", lhs=producer.dest)
        trunc, eq = (first, second) if first.opcode == "trunc" else (second, first)
        _instruction(trunc, "trunc", ("nuw",), src_type="i128", value=producer.dest, dst_type="i64")
        inner = _instruction(eq, "icmp", predicate="eq", type="i128", lhs=producer.dest)
        floor = _instruction(choose, "select", type="i64", condition=eq.dest, false_value=trunc.dest)
        joined = _instruction(out, "select", type="i64", condition=guard.dest, false_value=choose.dest)
        for tmp, user in ((trunc, choose), (eq, choose), (choose, out), (guard, out)):
            if _uses(lines, tmp.dest) != [user.raw]:
                raise ValueError("escaping speculative LLVM value or changed inline continuation")
        uses = _uses(lines, out.dest)
        if not uses or not (uses[0].startswith(f"store i64 {out.dest}, ptr %")
                            or re.search(r" = phi i64 \[ .*?" + re.escape(out.dest) + r", %", uses[0])):
            raise ValueError("missing inline output at LLVM consumer")
        limit = constant(outer["rhs"], 128)
        literal_arm = _result(literal(constant(joined["true_value"], 64)))
        true_arm = _result(literal(constant(floor["true_value"], 64)))
        truncated = guarded(("less", x, literal(WORD)), _result(("convert", WORD, x)))
        # icmp samesign and the chosen truncation must be defined. Poison
        # in an unchosen select arm has no observable effect.
        result = ("choose", ("less", literal(limit), x), literal_arm,
                  ("choose", ("equal", x, literal(constant(inner["rhs"], 128))), true_arm, truncated))
        result = guarded(("both", ("less", x, literal(WIDE // 2)),
                          ("less", literal(limit), literal(WIDE // 2))), result)
        found.append(dict(
            input=producer.dest, output=out.dest, consumer=uses[0], handoff=_handoff(lines, i, out.dest),
            instructions=lines[i-9:i+1],
            entry=[1], limits=[bound["limit"]], lowered=lowered, lowered_entry=[1], program=result, auxiliary=bound,
        ))
    if len(found) != count:
        raise ValueError("missing or duplicated LLVM narrowing site")
    return found


def regions(claim):
    trees = claim["trees"]
    if trees["optimized"]["types"][:2] != ["u64", "u64"] or claim["memory"]:
        raise ValueError("unsupported LLVM inline signature")
    result, seen = [], set()
    for i, site in enumerate(trees["sites"]):
        paths = [p for p in claim["fragments"] if p["site"] == i]
        matches = [e for e in trees["llvm"] if site["symbol"] in e["owners"]]
        if not matches:
            raise ValueError("missing emitted inline owner")
        for emitted in matches:
            domains = emitted["owners"][site["symbol"]]
            if emitted["unit"] != site["unit"] or not domains:
                raise ValueError("unsupported inline partition movement")
            lines = [s.strip() for s in emitted["body"].splitlines() if s.strip() and not s.startswith(";")]
            check = _fallthrough if len(paths) == 1 else _narrow
            for record in check(site, paths, lines, len(domains)):
                key = (emitted["unit"], emitted["symbol"], record["output"])
                if key in seen:
                    raise ValueError("ambiguous LLVM inline attribution")
                seen.add(key)
                result.append(dict(unit=key[0], symbol=key[1], site=i, **record))
    if not result:
        raise ValueError("no LLVM inline regions")
    return result
