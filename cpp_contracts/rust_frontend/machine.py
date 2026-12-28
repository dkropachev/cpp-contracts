"""Translate the shared x86-64 executor's returning paths to the preservation calculus."""

import hashlib

from ..executable.target_x86_64 import semantics as x86
from ..executable.target_x86_64 import (
    ElfRelocation, X86_64_BASELINE_FEATURES, X86ExecConfig, X86ParamSpec, decode_function_bytes, explore_x86_64_cfg,
)
from .llvm_body import parameter
from .preservation import BUFFER, BYTE, CAPACITY, INDEX, SLICE, literal, word


def _abi(claim):
    graph = claim["trees"]["optimized"]
    sig = graph["types"][:graph["arguments"]+1]
    ret = word(sig[0], 64)["bits"]
    if ret not in (1, 8, 32, 64):
        raise ValueError("unsupported AMD64 return register")
    if sig[1:] == [BUFFER, "u8"]:
        params = [X86ParamSpec("header", 64, True, "always", struct_pointer_fields={0: ("always", None)}),
                  X86ParamSpec("byte", 8)]
        slots = {1: 7}
    elif sig[1:] == [SLICE, "usize"]:
        params = [X86ParamSpec("bytes", 64, True, "always"), X86ParamSpec("capacity", 64), X86ParamSpec("index", 64)]
        slots = {1: CAPACITY, 2: INDEX}
    else:
        params, slots = [], {}
        for i, ty in enumerate(sig[1:]):
            if ty == "&mut u8" and not i:
                params.append(X86ParamSpec("cell", 64, True, "always"))
            else:
                bits = word(ty, 64)["bits"]
                if bits not in (8, 32, 64):
                    raise ValueError("unsupported AMD64 argument register")
                params.append(X86ParamSpec(str(i), bits))
                slots[i] = i + 7
    return tuple(params), max(8, ret), slots


class _Path:
    """Loads and calls read entry state. Only writes may follow these reads."""

    def __init__(self, claim, slots):
        self.memory = claim["memory"]
        self.cell = bool(claim["writes"]) and not self.memory
        self.slots = slots

    def field(self, ld):
        if ld.region != "param:0" or ld.signed:
            raise ValueError("unexpected field base or signedness")
        if self.memory == "buffer" and ld.width_bytes == 8 and ld.offset in (8, 16):
            return parameter(CAPACITY if ld.offset == 8 else INDEX)
        if self.cell and ld.width_bytes == 1 and ld.offset == 0:
            return parameter(10)
        raise ValueError("unexpected field alignment, offset or width")

    def expr(self, x):
        if isinstance(x, x86.XConst):
            return literal(x.value)
        if isinstance(x, x86.XParam):
            if x.index not in self.slots:
                raise ValueError("unexpected AMD64 argument")
            return parameter(self.slots[x.index])
        if isinstance(x, x86.XFieldLoad):
            return self.field(x)
        if isinstance(x, x86.XMemLoad):
            if self.memory == "slice" and x.region == "param:0" and x.width_bytes == 1 and not x.signed:
                return parameter(BYTE)
        if isinstance(x, x86.XCast):
            v = self.expr(x.val)
            if x.op == "sext":
                return ("extend", 1 << x.src_bits, 1 << x.dst_bits, v)
            if x.op in ("zext", "trunc"):
                return ("convert", 1 << min(x.src_bits, x.dst_bits), v)
        if isinstance(x, x86.XBinOp):
            a, b = self.expr(x.lhs), self.expr(x.rhs)
            if x.op == "add":
                return ("add", 1 << x.bits, a, b)
            if x.op in ("xor", "and"):
                return ("xor_bits" if x.op == "xor" else "mask", a, b)
        if isinstance(x, x86.XCond):
            a, b = self.expr(x.lhs), self.expr(x.rhs)
            if x.pred in ("eq", "ne"):
                equal = ("equal", a, b)
                return equal if x.pred == "eq" else ("negate", equal)
            if x.pred in ("ult", "ule"):
                return ("less" if x.pred == "ult" else "less_equal", a, b)
            if x.pred in ("ugt", "uge"):
                return ("less" if x.pred == "ugt" else "less_equal", b, a)
        raise ValueError(f"unsupported machine value or undefined register: {x}")

    def path(self, path, leaf):
        if path.calls:
            call, = path.calls
            if (self.memory or self.cell or path.loads or path.stores or path.conditions
                    or path.return_value != x86.XCallResult(0, call.symbol, call.args)):
                raise ValueError("unsupported effects around a machine call")
            arg, = call.args
            index, program = leaf(call.symbol)
            return ("invoke", index, 7, self.expr(arg), 11, program, ("mirExit", 0, parameter(11)))
        ops = []
        for load in path.loads:
            if isinstance(load, x86.XMemLoad):
                self.expr(load)
                ops.append(("fetch", self.expr(load.offset), BYTE))
            elif self.memory != "buffer" or load != x86.XFieldLoad("param:0", 0, 8):
                self.field(load)
        for store in path.stores:
            if self.memory == "buffer" and store.region == "field_ptr:param:0@0" and store.width_bytes == 1:
                ops.append(("deposit", self.expr(store.offset), self.expr(store.value)))
            elif (store.region == "param:0" and (
                    self.memory == "buffer" and store.width_bytes == 8 and store.offset == x86.XConst(16, 64)
                    or self.cell and store.width_bytes == 1 and store.offset == x86.XConst(0, 64))):
                ops.append(("write", self.expr(store.value)))
            else:
                raise ValueError("unexpected machine store region, offset or width")
        body = ("mirExit", 0, self.expr(path.return_value))
        for op in reversed(ops):
            body = (*op, body)
        return body

    def program(self, summary, leaf):
        # Missing return, including any path to a panic, evaluates to
        # false in AnTT. Disjoint CFG branches make this choice total
        # exactly when every admitted input reaches a checked return.
        body = "invalid"
        for path in summary.return_paths:
            ret = self.path(path, leaf)
            guards = [self.expr(cond) for cond in path.conditions]
            if not guards:
                if len(summary.return_paths) != 1 or summary.dead_panic_paths:
                    raise ValueError("ambiguous machine return")
                body = ret
            else:
                guard = guards[0]
                for g in guards[1:]:
                    guard = ("both", guard, g)
                body = ("choose", guard, ret, body)
        if self.cell:
            body = ("assign", 10, parameter(0), body)
        if self.memory == "buffer":
            body = ("assign", INDEX, parameter(0), body)
        return body


def _object(emitted):
    obj = emitted["object"]
    fn = obj["function"]
    data = bytes.fromhex(obj["text"])
    if (obj["unit"] != emitted["unit"] or obj["cpu"] != "x86-64" or obj["features"] != sorted(X86_64_BASELINE_FEATURES)
            or fn["name"] != emitted["symbol"] or fn["section_name"] != ".text." + fn["name"]
            or fn["size"] != len(data) or fn["bytes_sha256"] != hashlib.sha256(data).hexdigest()
            or fn["file_offset"] < 0 or fn["file_offset"] + len(data) > obj["size"]):
        raise ValueError("wrong machine artifact, target or symbol")
    return data, tuple(ElfRelocation(**r) for r in fn["relocations"])


def _whole(emitted, claim, leaf, callees):
    data, relocations = _object(emitted)
    params, width, slots = _abi(claim)
    decoded = decode_function_bytes(data, relocations=relocations, declared_features=emitted["object"]["features"])
    if decoded.unattached_relocations or decoded.unadvertised_features:
        raise ValueError("unaccounted relocation or target feature")
    for insn in decoded.instructions:
        r = insn.relocation
        if r and not ((insn.mnemonic == "lea" and r.r_type_name == "R_X86_64_PC32" and not r.is_undefined)
                      or insn.mnemonic in ("call", "call_ind")):
            raise ValueError("unsupported relocation on Rust machine instruction")
    cfg = X86ExecConfig(params, width, allowed_external_callees=callees, require_return_coverage=True)
    summary = explore_x86_64_cfg(decoded, cfg)
    if not (summary.acyclic_cfg_proved and summary.callee_saved_all_preserved
            and summary.stack_balanced_all_paths and summary.all_calls_stack_aligned_16):
        raise ValueError("unbalanced or non-terminating AMD64 function")
    body = _Path(claim, slots).program(summary, leaf)
    claim.update(machine=body, machine_abi=dict(
        arguments=list(x86.ABI_ARG_REGS[:len(params)]), result_bits=width,
        required_features=list(decoded.required_features), calls=list(summary.observed_calls),
        max_instructions=summary.max_path_insns, returns=len(summary.return_paths),
        excluded_panics=[name for p in summary.dead_panic_paths for name in p.dead_panic_symbols],
        unresolved=sorted({r.symbol_name for r in relocations if r.is_undefined}),
    ))


def add_machine(spec, inline_sites):
    claims = spec["claims"]
    for claim in claims.values():
        claim.pop("machine", None)
    selected = {c["trees"]["symbol"]: (i, c) for i, c in enumerate(claims.values()) if "llvm" in c}
    if len(selected) != sum("llvm" in c for c in claims.values()):
        raise ValueError("ambiguous machine symbol")

    def leaf(symbol):
        index, claim = selected[symbol]
        graph = claim["trees"]["optimized"]
        if (graph["arguments"] != 1 or graph["types"][:2] != ["u64", "u64"]
                or claim["writes"] or claim["contract"]["raw_clauses"]["requires"]):
            raise ValueError("unsupported machine callee contract")
        if "machine" not in claim:
            emitted, = claim["trees"]["llvm"]
            _whole(emitted, claim, None, ())
        if claim["machine_abi"]["calls"]:
            raise ValueError("machine callee must be a leaf")
        return index, claim["machine"]

    if set(inline_sites or {}) != {name for name, c in claims.items() if c["llvm_regions"]}:
        raise ValueError("expected an explicit register and instruction map for every inline machine root")
    try:
        for name, claim in claims.items():
            if "llvm" in claim:
                if "machine" not in claim:
                    emitted, = claim["trees"]["llvm"]
                    _whole(emitted, claim, leaf, tuple(selected))
            else:
                from .machine_inline import check_regions
                check_regions(claim, inline_sites[name], _object)
    except (x86.X86UnsupportedError, x86.X86ViolationError) as exc:
        raise ValueError(str(exc)) from exc
    spec.update(machine_stage="Linux x86-64 ELF64 relocatable object")
