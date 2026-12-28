"""Translate complete post-optimization LLVM bodies to the preservation semantics."""

from dataclasses import dataclass
import re

from ..executable.llvm_ir import compute_type_layout, parse_llvm_type
from .preservation import BYTE, CAPACITY, INDEX, literal, word


def parameter(i):
    return ("parameter", i)


def _bits(ty):
    if ty not in ("i1", "i8", "i16", "i32", "i64", "i128"):
        raise ValueError(f"unsupported LLVM scalar {ty}")
    return int(ty[1:])


def constant(token, bits):
    if bits == 1 and token in ("true", "false"):
        return int(token == "true")
    if not re.fullmatch(r"-?[0-9]+", token) or not -(1 << (bits-1)) <= int(token) < (1 << bits):
        raise ValueError(f"unknown, poison or out-of-range LLVM operand {token}")
    return int(token) % (1 << bits)


def _range(ty, value, bounds):
    lo, hi = bounds.split(", ")
    if not lo.startswith(ty + " "):
        raise ValueError("unexpected range width")
    lo = constant(lo.split()[1], _bits(ty))
    hi = constant(hi, _bits(ty))
    if hi == lo:
        raise ValueError("empty LLVM range")
    return ("both" if lo < hi else "either",
            ("less_equal", literal(lo), value), ("less", value, literal(hi)))


def guarded(condition, next_):
    return ("choose", condition, next_, "invalid")


@dataclass(frozen=True)
class Pointer:
    allocation: str
    offset: int | tuple = 0


def _attrs(values):
    return " ".join(a.name if a.value is None else
                    f"align {a.value}" if a.name == "align" else f"{a.name}({a.value})" for a in values)


class Function:
    """Typed acyclic SSA. Freeze each read into a fresh local before any write."""

    def __init__(self, function, module, claim, checks):
        self.f = function
        self.module = module
        self.claim = claim
        self.layout = module.datalayout
        self.checks = checks
        self.blocks = {b.label: b.instructions for b in function.blocks}
        self.entry = []
        self.values = {}
        self.allocations = {}
        self.guards = []
        self.result_ranges = []
        self.visited = set()
        self.budget = 4096
        self.serial = 99

    def _abi(self):
        graph, mem = self.claim["trees"]["optimized"], self.claim["memory"]
        sig = graph["types"][:graph["arguments"] + 1]
        out = "i" + str(word(sig[0], 64)["bits"])
        expected = []
        if mem == "buffer":
            self.entry = [CAPACITY, 0, BYTE, 7]
            expected = [("ptr", Pointer("header")), ("i8", parameter(7))]
            self.allocations["header"] = (24, 8)
        elif mem == "slice":
            self.entry = [CAPACITY, BYTE, INDEX]
            expected = [("ptr", Pointer("bytes")), ("i64", parameter(CAPACITY)), ("i64", parameter(INDEX))]
        else:
            for i, arg in enumerate(sig[1:], 7):
                if arg.startswith("&mut "):
                    self.cell = "i" + str(word(arg[5:], 64)["bits"])
                    layout = compute_type_layout(parse_llvm_type(self.cell), self.layout)
                    self.allocations["cell"] = (layout.size_bytes, layout.abi_align_bytes)
                    self.entry.append(0)
                    expected.append(("ptr", Pointer("cell")))
                else:
                    self.entry.append(i)
                    expected.append(("i" + str(word(arg, 64)["bits"]), parameter(i)))
        header = self.f.raw_header
        prefix = re.fullmatch(r"define (?:(?:internal|hidden) )?(.*) unnamed_addr #(\d+)(?: !dbg !\d+)? !guid !\d+ \{", header)
        if (not prefix or self.f.calling_conv != "ccc" or self.f.is_variadic or self.f.personality
                or out != self.f.return_type.format() or self.f.unsupported_types):
            raise ValueError(f"unsupported LLVM calling convention, signature or linkage: {header}")
        actual = []
        for (ty, value), arg in zip(expected, self.f.params, strict=True):
            if arg.ty.format() != ty or arg.name in self.values:
                raise ValueError("LLVM ABI argument type or identity mismatch")
            actual.append(" ".join(filter(None, [ty, _attrs(arg.attrs), arg.name])))
            for attr in arg.attrs:
                if attr.name == "noundef":
                    continue
                if ty == "ptr":
                    size, align = self.allocations.get(value.allocation, (0, 1))
                    if attr.name in ("noalias", "nofree", "nonnull") or (
                            attr.name == "readonly" and value.allocation == "bytes") or (
                            attr.name == "captures" and attr.value == "none"):
                        continue
                    if attr.name == "align":
                        self.checks.append((int(attr.value), align))
                        continue
                    if attr.name == "dereferenceable" and size:
                        self.checks.append((int(attr.value), size))
                        continue
                elif attr.name == "range":
                    self.guards.append(_range(ty, value, attr.value))
                    continue
                raise ValueError(f"unsupported LLVM parameter assumption {attr}")
            self.values[arg.name] = ty, value
        result = " ".join(filter(None, [_attrs(self.f.return_attrs), out]))
        if prefix.group(1) != f"{result} @{self.f.name}({', '.join(actual)})":
            raise ValueError("unaccounted LLVM ABI attribute")
        for attr in self.f.return_attrs:
            if attr.name == "range":
                self.result_ranges.append(attr.value)
            elif attr.name != "noundef" and not (attr.name == "zeroext" and out == "i1"):
                raise ValueError(f"unsupported LLVM return assumption {attr}")
        if self.f.has_return_attr("zeroext") != (out == "i1"):
            raise ValueError("wrong LLVM bool ABI")
        # These are justified by closed finite execution and the memory
        # rules below. A stronger effect summary cannot hide a store.
        safe = {"nonlazybind", "uwtable", "mustprogress", "nofree", "norecurse", "nosync", "nounwind",
                "willreturn", "noinline", '"probe-stack"="inline-asm"', '"target-cpu"="x86-64"'}
        if mem == "buffer":
            safe.add("memory(write, argmem: readwrite, inaccessiblemem: none, target_mem: none)")
        elif mem == "slice":
            safe.add("memory(argmem: read)")
        elif "cell" in self.allocations:
            safe.add("memory(argmem: readwrite)")
        elif not self.allocations:
            safe.add("memory(none)")
        unsupported = set(self.module.attribute_groups["#" + prefix.group(2)]) - safe
        if unsupported:
            raise ValueError(f"unsupported LLVM attributes or memory effects {sorted(unsupported)}")
        return out

    def program(self):
        result = self._abi()
        if len(self.blocks) != len(self.f.blocks):
            raise ValueError("duplicate LLVM basic block")
        body = self._walk(self.f.blocks[0].label, (), self.values, {}, result)
        if self.visited != self.blocks.keys():
            raise ValueError("unaccounted LLVM basic block")
        for guard in self.guards:
            body = guarded(guard, body)
        if self.claim["memory"] == "buffer":
            body = ("assign", INDEX, parameter(0), body)
        return body

    def _pointer(self, base, index, ops):
        if base.offset != 0:
            raise ValueError("nested LLVM pointer arithmetic")
        if base.allocation == "bytes":
            # isize::MAX bounds the source allocation. A live allocation
            # cannot wrap the address space, even for an inbounds nuw GEP.
            ops.append(("check", ("less", index, parameter(CAPACITY))))
            return Pointer("bytes", index)
        size, _ = self.allocations[base.allocation]
        if index[0] != "literal" or not 0 <= index[1] < size:
            raise ValueError("out-of-range LLVM field address")
        return Pointer(base.allocation, index[1])

    def _memory(self, ptr, ty, alignment, stack, ops, store=None):
        kind, offset = ptr.allocation, ptr.offset
        layout = compute_type_layout(parse_llvm_type(ty), self.layout)
        n = layout.size_bytes
        if kind == "bytes":
            if ty != "i8" or offset == 0:
                raise ValueError("invalid LLVM byte access")
            self.checks.append((alignment, 1))
            if store is not None:
                if self.claim["memory"] != "buffer":
                    raise ValueError("store to read-only slice")
                ops.append(("deposit", offset, store))
            else:
                self.serial += 1
                ops.append(("fetch", offset, self.serial))
                return parameter(self.serial)
            return
        size, align = self.allocations[kind]
        if offset + n > size or offset % layout.abi_align_bytes:
            raise ValueError("LLVM field width or offset outside allocation")
        self.checks.append((alignment, min(align, layout.abi_align_bytes)))
        if kind in ("cell", "header"):
            if kind == "header" and store is None:
                if (offset, ty) == (0, "ptr"):
                    return Pointer("bytes")
                if (offset, ty) == (8, "i64"):
                    return parameter(CAPACITY)
            if ((kind == "header" and (offset, ty) != (16, "i64"))
                    or (kind == "cell" and (offset, ty) != (0, self.cell))):
                raise ValueError("invalid LLVM buffer field offset or type")
            if store is None:
                return parameter(0)
            ops.append(("write", store))
            return
        # Private stack bytes cannot escape. Allow complete homogeneous
        # overwrites but never a partial or type-punning access.
        if store is None:
            actual, _, value = stack[ptr]
            if actual != ty:
                raise ValueError("uninitialized or differently typed LLVM stack read")
            return value
        for address, (other, width, _) in stack.items():
            if (kind == address.allocation and offset < address.offset + width and address.offset < offset + n
                    and (address != ptr or ty != other)):
                raise ValueError("overlapping LLVM stack slots")
        stack[ptr] = ty, n, store

    def _walk(self, label, path, values, stack, result):
        self.budget -= 1
        if label in path or self.budget < 0:
            raise ValueError("cyclic LLVM CFG or path budget exceeded")
        self.visited.add(label)
        env, stack = values.copy(), stack.copy()
        ops = []

        def operand(ty, token):
            if token.startswith("%"):
                actual, value = env[token]
                if actual != ty:
                    raise ValueError("LLVM SSA type mismatch")
                return value
            return literal(constant(token, _bits(ty)))

        def bind(ty, value):
            if not inst.dest or inst.dest in env:
                raise ValueError("missing or duplicated LLVM definition")
            if ty != "ptr":
                _bits(ty)
                self.serial += 1
                ops.append(("assign", self.serial, value))
                value = parameter(self.serial)
            env[inst.dest] = ty, value

        def follow(target):
            return self._walk(target, (*path, label), env, stack, result)

        instructions = self.blocks[label]
        if not instructions:
            raise ValueError("empty LLVM basic block")
        for pos, inst in enumerate(instructions):
            op, a, flags = inst.opcode, inst.operands, set(inst.flags)
            if op == "unknown" and re.fullmatch(r"#dbg_declare\(ptr %[^,]+, !\d+, !DIExpression\(\), !\d+\)", inst.raw):
                continue
            if (re.search(r"\b(?:undef|poison|addrspace)\b", inst.raw) or len(flags) != len(inst.flags)):
                raise ValueError("invalid LLVM operand or flag: " + inst.raw)
            for key, ref in inst.metadata:
                if key == "!dbg":
                    continue
                if (op != "load" or key not in ("!nonnull", "!noundef") or self.module.metadata_nodes[ref] != "!{}"
                        or (key == "!nonnull" and a["type"] != "ptr")):
                    raise ValueError("unsupported LLVM metadata " + key)
            if flags and op not in ("add", "getelementptr", "trunc", "call"):
                raise ValueError("unsupported LLVM flags: " + inst.raw)
            if (pos == len(instructions)-1) != (op in ("br", "ret", "unreachable")):
                raise ValueError("malformed or unsupported LLVM terminator: " + inst.raw)
            if op == "alloca":
                ty = a["type"]
                if not re.fullmatch(r"\[(?:1|2|4|8|16) x i8\]", ty) or a["count"] or a["align"] not in (1, 2, 4, 8, 16):
                    raise ValueError("unsupported LLVM stack allocation")
                self.allocations[inst.dest] = compute_type_layout(parse_llvm_type(ty), self.layout).size_bytes, a["align"]
                bind("ptr", Pointer(inst.dest))
            elif op in ("load", "store"):
                if a["ptr_type"] != "ptr" or not isinstance(a["align"], int):
                    raise ValueError("unsupported LLVM memory access")
                ptr = operand("ptr", a["ptr"])
                if op == "store":
                    ty = a["value_type"]
                    self._memory(ptr, ty, a["align"], stack, ops, operand(ty, a["value"]))
                else:
                    ty = a["type"]
                    bind(ty, self._memory(ptr, ty, a["align"], stack, ops))
            elif op == "getelementptr":
                index, = a["indices"]
                if (a["base_type"], a["ptr_type"], index["type"]) != ("i8", "ptr", "i64") or flags not in (
                        {"inbounds"}, {"inbounds", "nuw"}):
                    raise ValueError("unsupported LLVM GEP")
                bind("ptr", self._pointer(operand("ptr", a["ptr"]), operand("i64", index["value"]), ops))
            elif op in ("add", "xor", "icmp"):
                ty = a["type"]
                left, right = (operand(ty, a[k]) for k in ("lhs", "rhs"))
                if op == "icmp":
                    test = {"eq": "equal", "ult": "less", "ule": "less_equal"}.get(a["predicate"])
                    if not test:
                        raise ValueError("unsupported LLVM icmp predicate")
                    bind("i1", (test, left, right))
                elif op == "add":
                    m = 1 << _bits(ty)
                    if flags - {"nuw", "nsw"}:
                        raise ValueError("unsupported LLVM overflow flag")
                    for flag in sorted(flags):
                        ops.append(("check", ("fits_add" if flag == "nuw" else "signed_add_ok", m, left, right)))
                    bind(ty, ("add", m, left, right))
                else:
                    bind(ty, ("xor_bits", left, right))
            elif op in ("trunc", "zext", "sext"):
                src, dst = a["src_type"], a["dst_type"]
                m, n = 1 << _bits(src), 1 << _bits(dst)
                if flags - {"nuw"} or (op == "trunc") != (m > n) or m == n:
                    raise ValueError("invalid LLVM cast or overflow flag")
                x = operand(src, a["value"])
                if flags:
                    ops.append(("check", ("less", x, literal(n))))
                bind(dst, ("extend", m, n, x) if op == "sext" else ("convert", n, x))
            elif op == "phi":
                incoming, = [v["value"] for v in a["incoming"] if v["block"] == path[-1]]
                bind(a["type"], operand(a["type"], incoming))
            elif op == "call":
                if (a["callee"] == "llvm.umax.i64" and flags <= {"tail"} and not a["trailing"]
                        and a["return_type"] == "i64" and all(s.startswith("i64 ") for s in a["args"])):
                    x, y = (operand("i64", s[4:]) for s in a["args"])
                    bind("i64", ("select", ("less", x, y), y, x))
                elif (not flags and not a["is_intrinsic"] and not a["trailing"]
                      and re.fullmatch(r"%[.\w]+ = call i64 @\w+\(i64 %[.\w]+\)(?:, !dbg !\d+)?", inst.raw)):
                    key, program = self.leaf(a["callee"])
                    value, = a["args"]
                    self.serial += 1
                    ops.append(("invoke", key, 7, operand("i64", value[4:]), self.serial, program))
                    bind("i64", parameter(self.serial))
                elif (re.fullmatch(r"_R\w+4core9panicking(?:18panic_bounds_check|11panic_const24panic_const_add_overflow)", a["callee"])
                      and pos == len(instructions)-2 and instructions[-1].opcode == "unreachable"
                      and not a["has_operand_bundles"]):
                    # No panic summary. The certificate must prove this call dead.
                    pass
                else:
                    raise ValueError("unsupported LLVM intrinsic or call: " + inst.raw)
            elif op == "ret":
                if a["type"] != result:
                    raise ValueError("LLVM return type mismatch")
                value = operand(result, a["value"])
                for bounds in self.result_ranges:
                    ops.append(("check", _range(result, value, bounds)))
                body = ("mirExit", 0, value)
            elif op == "unreachable":
                body = "invalid"
            elif op == "br":
                body = (("choose", operand("i1", a["condition"]), follow(a["true_target"]), follow(a["false_target"]))
                        if a["conditional"] else follow(a["target"]))
            else:
                raise ValueError("unsupported LLVM instruction: " + inst.raw)
        for item in reversed(ops):
            body = guarded(item[1], body) if item[0] == "check" else (*item, body)
        return body
