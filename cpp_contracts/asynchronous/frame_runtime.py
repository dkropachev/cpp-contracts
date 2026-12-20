"""Primitive execution over source-reifier-owned frame allocations.

This generic Code builder is not a source importer or proof verdict. Registration
belongs to the installed coroutine reifier; callbacks must be its actual lowered
source continuation, completed-object destruction and storage-release Code.
"""
from dataclasses import dataclass

from cpp_contracts.lifetime.algebra import Unsupported, both, cell, code, equal, expr, lit, seq, write
from .frame_code import FrameSlots


@dataclass(frozen=True)
class FrameInstance:
    slots: FrameSlots
    address: int
    promise_address: int
    promise_alive: int
    alignment: int
    heap_flag: int
    object_cells: frozenset
    continuation: tuple
    destruction: tuple
    release: tuple

    def __post_init__(self):
        if (type(self.slots) is not FrameSlots or any(type(n) is not int or n < 8 for n in
                (self.address,self.promise_address,self.promise_alive,self.heap_flag))
                or type(self.alignment) is not int or self.alignment < 1
                or self.address == self.promise_address
                or self.slots.storage != self.address + 3
                or self.promise_alive != self.promise_address + 1
                or type(self.object_cells) is not frozenset
                or any(type(n) is not int or n < 8 for n in self.object_cells)
                or not (set(range(self.address,self.address+4)) | set(range(self.promise_address,self.promise_address+4))) <= self.object_cells
                or set(range(self.address,self.address+4)) & set(range(self.promise_address,self.promise_address+4))
                or {self.slots.lifecycle,self.slots.pc,self.heap_flag} & self.object_cells
                or len({self.slots.storage,self.slots.lifecycle,self.slots.pc,self.promise_alive,self.heap_flag}) != 5
                or any(not isinstance(body,tuple) or not body or not isinstance(body[0],str)
                       for body in (self.continuation,self.destruction,self.release))):
            raise Unsupported('frame instance needs distinct source object/control bindings and lowered Code')

    @property
    def reserved_cells(self):
        return self.object_cells | {self.slots.lifecycle,self.slots.pc,self.heap_flag}


class FrameRuntime:
    def __init__(self):
        self.frames = []

    def register(self, frame):
        if type(frame) is not FrameInstance:
            raise Unsupported('only installed source frame instances may be registered')
        if any(frame.reserved_cells & item.reserved_cells
               or frame.slots.node == item.slots.node for item in self.frames):
            raise Unsupported('source frame registration aliases an existing occurrence')
        self.frames.append(frame)

    def result_cell(self, address):
        if type(address) is not int or address < 8:
            raise Unsupported('primitive result requires a reserved source temporary')
        if any(address in item.reserved_cells for item in self.frames):
            raise Unsupported('primitive result aliases a registered frame/object allocation')

    def dispatch(self, operation, arguments, result):
        """Retain actual continuation/cleanup effects; unknown pointers refuse."""
        arity = {'done':1,'resume':1,'destroy':1,'promise':3,'allocation-address':1}
        if operation not in arity or len(arguments) != arity[operation]:
            raise Unsupported('coroutine primitive needs an admitted operation and exact operands')
        self.result_cell(result)
        action = code('require',lit(0))
        for frame in reversed(self.frames):
            slots = frame.slots
            allocated = equal(cell(slots.storage),lit(1))
            pointer = arguments[0]
            if operation == 'promise':
                # The third builtin operand selects promise→frame or frame→promise.
                source_address = expr('select',arguments[2],lit(frame.promise_address),lit(frame.address))
                target_address = expr('select',arguments[2],lit(frame.address),lit(frame.promise_address))
                guard = both(allocated,equal(cell(frame.promise_alive),lit(1)),equal(arguments[1],lit(frame.alignment)))
                matched = seq(code('require',guard),write(result,target_address))
            else:
                source_address = lit(frame.address)
                if operation == 'done':
                    matched = slots.done(result)
                elif operation == 'resume':
                    matched = slots.resume(frame.continuation)
                elif operation == 'destroy':
                    matched = slots.destroy(frame.destruction,frame.release)
                else:
                    matched = seq(code('require',allocated),write(result,
                        expr('select',cell(frame.heap_flag),lit(frame.address),lit(0))))
            action = code('branch',equal(pointer,source_address),matched,action)
        return action

    def current(self, frame, result):
        self.result_cell(result)
        if not any(frame is item for item in self.frames):
            raise Unsupported('current-frame requires the actual active source frame occurrence')
        return seq(code('require',equal(cell(frame.slots.storage),lit(1))),write(result,lit(frame.address)))
