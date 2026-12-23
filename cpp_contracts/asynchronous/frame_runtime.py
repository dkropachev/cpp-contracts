"""Primitive execution over source-reifier-owned frame allocations.

This generic Code builder is not a source importer or proof verdict. Registration
belongs to the installed coroutine reifier; callbacks must be its actual lowered
source continuation, completed-object destruction and storage-release Code.
"""
from dataclasses import dataclass

from cpp_contracts.lifetime.algebra import Unsupported, block, both, cell, code, equal, expr, lit, seq, write
from .frame_code import FrameSlots


@dataclass(frozen=True)
class FrameLayout:
    """An installed compiler's reserved addresses, without executable callbacks."""
    slots: FrameSlots
    address: int
    promise_address: int
    promise_alive: int
    alignment: int
    heap_flag: int
    object_cells: frozenset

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
                or len({self.slots.storage,self.slots.lifecycle,self.slots.pc,self.promise_alive,self.heap_flag}) != 5):
            raise Unsupported('frame layout needs distinct source object/control bindings')

    @property
    def reserved_cells(self):
        return self.object_cells | {self.slots.lifecycle,self.slots.pc,self.heap_flag}

    def allocate_default(self, *, failure, elided, bad_alloc_tag):
        """Default storage operation for a source-validated allocation role.

        The source compiler must authorize the default operator and any allowed
        allocation omission. Choices remain expressions over the full natural
        environment. A fresh occurrence's object/control cells are initialized
        here; parameter/promise construction is separate actual source Code.
        """
        if (any(not isinstance(value,tuple)or not value or not isinstance(value[0],str)
                for value in (failure,elided))
                or type(bad_alloc_tag)is not int or bad_alloc_tag<1):
            raise Unsupported('default frame allocation needs evaluated choices and an exact bad_alloc type tag')
        absent=seq(block(self.address,storage=0),write(self.slots.lifecycle,lit(0)),
            write(self.slots.pc,lit(0)),write(self.heap_flag,lit(0)))
        def obtained(heap):
            return seq(block(self.address,alive=1,initialized=1),write(self.slots.lifecycle,lit(1)),
                write(self.heap_flag,lit(heap)))
        return seq(absent,code('branch',elided,obtained(0),
            code('branch',failure,code('finish',2,lit(0),lit(bad_alloc_tag)),obtained(1))))

    def release_default(self):
        """End the opaque storage identity after actual completed-object cleanup."""
        return seq(write(self.address+1,lit(0)),write(self.address+3,lit(0)))


@dataclass(frozen=True)
class FrameInstance(FrameLayout):
    continuation: tuple
    destruction: tuple
    release: tuple

    def __post_init__(self):
        super().__post_init__()
        if any(not isinstance(body,tuple) or not body or not isinstance(body[0],str)
               for body in (self.continuation,self.destruction,self.release)):
            raise Unsupported('frame instance needs its actual lowered continuation/cleanup/release Code')


class FrameRuntime:
    def __init__(self):
        self.frames = []
        self.reservations = []
        self._link_token = object()

    def _install(self, frame):
        if any(frame.reserved_cells & item.reserved_cells
               or frame.slots.node == item.slots.node for item in self.frames):
            raise Unsupported('source frame registration aliases an existing occurrence')
        self.frames.append(frame)

    def register(self, frame):
        if type(frame) is not FrameInstance:
            raise Unsupported('only installed source frame instances may be registered')
        self._install(frame)

    def reserve(self, layout):
        if type(layout) is not FrameLayout:
            raise Unsupported('frame reservation needs an installed source layout')
        self._install(layout)
        self.reservations.append(layout)

    def complete(self, layout, *, continuation, destruction, release, object_cells=None):
        index=next((index for index,item in enumerate(self.frames)if item is layout),None)
        if index is None or type(layout) is not FrameLayout:
            raise Unsupported('only the exact uncompleted source layout may receive callbacks')
        fields=vars(layout).copy()
        if object_cells is not None:
            if type(object_cells)is not frozenset or not layout.object_cells<=object_cells:
                raise Unsupported('completed frame must retain every reserved source object cell')
            fields['object_cells']=object_cells
        instance=FrameInstance(**fields,continuation=continuation,destruction=destruction,release=release)
        if any(instance.reserved_cells&other.reserved_cells for other in self.frames if other is not layout):
            raise Unsupported('completed persistent frame store aliases another source frame')
        self.frames[index]=instance
        return instance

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
        if any(type(frame) is FrameLayout for frame in self.frames):
            # An internal compiler link, never an algebra operation or runtime
            # stub. resolve() must replace every link before encoding/checking.
            return code('deferred-frame-dispatch',self._link_token,operation,arguments,result)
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
        if not any(frame is item for item in [*self.frames,*self.reservations]):
            raise Unsupported('current-frame requires the actual active source frame occurrence')
        return seq(code('require',equal(cell(frame.slots.storage),lit(1))),write(result,lit(frame.address)))

    def resolve(self, program):
        """Statically close every source callback link, with no fallback body.

        Recursion requires an independent language/induction rule. A cyclic
        callback therefore refuses instead of emitting a finite substitute.
        """
        if any(type(frame) is not FrameInstance for frame in self.frames):
            raise Unsupported('source frame callbacks remain uncompleted')
        def close(value,active):
            if not isinstance(value,tuple):return value
            if value and value[0]=='deferred-frame-dispatch':
                if len(value)!=5 or value[1] is not self._link_token:
                    raise Unsupported('frame callback link belongs to another compiler observation')
                _,_,operation,arguments,result=value
                key=(operation,arguments,result)
                if key in active:
                    raise Unsupported('recursive source frame callback requires an induction rule')
                return close(self.dispatch(operation,arguments,result),active+(key,))
            return tuple(close(part,active)for part in value)
        return close(program,())
