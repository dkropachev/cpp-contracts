"""Translation rules for bitmap RMWs and Rust's unpoisoned mutex fast path."""

import re

from .event_machine import Address, Value
from .event_object import require

WORD = Address("atomic")
MASK = Value("mask")
GUARD = Address("guard")
MUTEX = Address("mutex")


def unexpected(m, callee, arg):
    raise ValueError(f"unexpected machine call {callee} at {m.ins.offset}")


def rmw(machine, root, operation, ordering):
    """Check a locked retry loop, including the observed previous word on both edges."""
    wrapper = machine(root, rdi=WORD, rsi=MASK)
    orders = []

    def call(m, callee, arg):
        require(callee == "std::sync::atomic::Atomic::<u64>::fetch_" + operation
                and arg("rdi") == WORD and arg("rsi") == MASK, "different RMW arguments")
        orders.append(arg("rdx", 1))
        m.reg("rax", Value("previous"))

    wrapper.run(call)
    require(orders == [ordering] and wrapper.get("rax") == Value("previous"), "changed RMW ordering or result")
    role = "fetch_" + operation

    body = machine(role, rdi=WORD, rsi=MASK, rdx=ordering)
    body.put(WORD, Value("initial"))
    # The selected variant contains one locked compare and a backward jump.
    # The control evaluator must reach both from the actual dispatch.
    dispatch = body.record["jump"]
    low = dispatch[ordering]
    high = min((x for x in dispatch if x > low), default=len(bytes.fromhex(body.record["text"])))
    cas, = [i.offset for i in body.code.values() if low <= i.offset < high and i.mnemonic == "cas"]
    branch, = [i for i in body.code.values() if i.mnemonic == "jmp" and i.operands[0].target < cas < i.offset]
    header = branch.operands[0].target
    require(body.run(unexpected, until=header) == "boundary", "unreachable CAS header")
    # Retain only private spills of the compare value, address and mask.
    # Forget every other register and memory byte at the retry header.
    invariant = {k: b for k, b in body.mem.items() if k.region == "stack" and type(b) is tuple
                 and b[0] in (WORD, MASK, Value("initial"))}
    require(body.get("rsp") == Address("stack") and body.load(WORD) == Value("initial")
            and all(a.region == "stack" or a.region == WORD.region for a in body.mem), "unexpected RMW prelude")
    for success in (False, True):
        step = machine(role)
        step.mem = dict(invariant)
        visited = []

        def atomic(m, i):
            require(i.mnemonic == "cas" and i.offset == cas, "wrong CAS retry site")
            mem, src = i.operands
            prior = Value("initial")
            require(m.addr(mem) == WORD and m.get("rax") == prior
                    and m.read(src) == Value((operation, prior, MASK)), "wrong CAS location, compare or update")
            visited.append(i.offset)
            m.flags = {"e": success, "ne": not success}
            if not success:
                m.reg("rax", Value("retry"))

        if success:
            step.run(unexpected, start=header, atomic=atomic)
            require(step.get("rax") == Value("initial"), "changed CAS result")
        else:
            require(step.run(unexpected, start=header, until=branch.offset, atomic=atomic) == "boundary",
                    "CAS failure bypasses retry")
            step.path.append(branch.offset)
            require(step.get("rsp") == Address("stack") and not branch.relocation
                    and all(step.mem[k] == ((Value("retry"), v[1]) if v[0] == Value("initial") else v)
                            for k, v in invariant.items()), "unstable retry spills")
        require(visited == [cas] and all(k.region == "stack" for k in step.mem), "extra atomic effect")
    return dict(operation=operation, order=ordering, header=header, cas=cas, retry=branch.offset)


def fence(machine, order):
    events = []

    def barrier(m, i):
        require(i.mnemonic == "barrier", "unexpected fence operation")
        events.append(i.offset)

    m = machine("fence", rdi=order)
    m.run(unexpected, atomic=barrier)
    site, = events
    return site


def mutex(machine, contended):
    """The u32 compare-exchange helper can be imported from a dependency."""
    acquired, released = [], []

    def lock(m, callee, arg):
        if re.fullmatch(r"_RINvNtNtCs\w+_4core4sync6atomic23atomic_compare_exchangemECs\w+_\d+\w+", callee):
            require(arg("rdi") == MUTEX and [arg(r, 4) for r in ("rsi", "rdx", "rcx", "r8")] == [0, 1, 2, 0],
                    "wrong mutex compare-exchange")
            m.reg("rax", int(contended))
            acquired.append("try")
        elif re.fullmatch(r"_RNvMNtNtNtNtCs\w+_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended", callee):
            require(arg("rdi") == MUTEX, "different contended mutex")
            acquired.append("wait")
        elif callee == "std::sync::poison::Flag::guard":
            require(arg("rdi") == MUTEX+4, "different poison flag")
            acquired.append("guard")
            m.reg("rax", 0)
            m.reg("rdx", 0)
        elif callee.startswith("std::sync::poison::map_result::<std::sync::poison::Guard, "):
            require(arg("rdi") == GUARD and arg("rcx") == MUTEX, "different guard")
            acquired.append("return")
        else:
            unexpected(m, callee, arg)

    def unlock(m, callee, arg):
        if callee == "std::sync::poison::Flag::done":
            require(arg("rdi") == MUTEX+4 and arg("rsi") == GUARD+8, "wrong poison flag")
            released.append("done")
        elif re.fullmatch(r"_RNvMNtNtNtNtCs\w+_3std3sys4sync5mutex5futexNtB2_5Mutex4wake", callee):
            require(arg("rdi") == MUTEX, "wrong futex receiver")
            released.append("notify")
        else:
            unexpected(m, callee, arg)

    def exchange(m, i):
        mem, src = i.operands
        require(i.mnemonic == "exchange" and m.addr(mem) == MUTEX and m.read(src) == 0,
                "wrong unlock address or value")
        m.write(src, 2 if contended else 1)
        released.append("exchange")

    machine("lock", rdi=GUARD, rsi=MUTEX).run(lock)
    release = machine("unlock", rdi=GUARD)
    release.put(GUARD, MUTEX)
    release.run(unlock, atomic=exchange)
    require(acquired == ["try"] + (["wait"] if contended else []) + ["guard", "return"]
            and released == ["done", "exchange"] + (["notify"] if contended else []), "broken mutex handoff")
    return dict(lock=acquired, unlock=released)
