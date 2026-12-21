"""Typed coroutine control builders for the installed shared Code algebra.

These operations are not a complete source-frame lowering. Allocation, selected
source callees, object slots and cleanup stacks must be supplied by that lowering;
no operation substitutes a runtime class name or a contract for a source body.
"""

from dataclasses import dataclass

from cpp_contracts.lifetime.algebra import Unsupported, code

FRAME_OPERATIONS = ('frame_step', 'frame_suspend', 'frame_resume', 'frame_scope_cleanup',
                    'frame_destroy', 'frame_await_suspend_bool', 'frame_await_suspend_void', 'frame_done',
                    'frame_await_suspend_bool_at', 'frame_await_suspend_void_at')


@dataclass(frozen=True)
class FrameSlots:
    """Distinct reserved memory cells with an actual canonical source origin."""
    function: str
    node: str
    storage: int
    lifecycle: int
    pc: int
    final_pc: int

    def __post_init__(self):
        if (not isinstance(self.function, str) or not self.function.startswith('clang:')
                or not isinstance(self.node, str) or not self.node.startswith(self.function + '/')
                or any(type(value) is not int or value < 8 for value in (self.storage, self.lifecycle, self.pc))
                or len({self.storage,self.lifecycle,self.pc}) != 3
                or type(self.final_pc) is not int or self.final_pc < 1):
            raise Unsupported('frame slots require distinct reserved cells and canonical source origin')

    def step(self, current, next_pc, body):
        if any(type(n) is not int or not 0 <= n <= self.final_pc for n in (current,next_pc)):
            raise Unsupported('frame continuation is outside its source program-counter table')
        return code('frame_step',self.lifecycle,self.pc,current,next_pc,body)

    def suspend(self, continuation):
        if type(continuation) is not int or not 0 <= continuation < self.final_pc:
            raise Unsupported('user suspension needs a live nonfinal source continuation')
        return code('frame_suspend',self.lifecycle,self.pc,continuation)

    def resume(self, body):
        return code('frame_resume',self.storage,self.lifecycle,self.pc,self.final_pc,body)

    def scope_cleanup(self, destruction):
        return code('frame_scope_cleanup',self.lifecycle,destruction)

    def destroy(self, completed_objects, release):
        return code('frame_destroy',self.storage,self.lifecycle,completed_objects,release)

    def await_suspend(self, invocation, *, result_cell=None, continuation=None):
        if continuation is not None and (type(continuation) is not int or not 0 <= continuation <= self.final_pc):
            raise Unsupported('await suspension must name its exact source continuation')
        if result_cell is None:
            if continuation is not None:
                return code('frame_await_suspend_void_at',self.lifecycle,self.pc,continuation,invocation)
            return code('frame_await_suspend_void',self.lifecycle,invocation)
        if type(result_cell) is not int or result_cell < 8 or result_cell in {self.storage,self.lifecycle,self.pc}:
            raise Unsupported('await_suspend result needs a distinct reserved Boolean cell')
        if continuation is not None:
            return code('frame_await_suspend_bool_at',self.lifecycle,self.pc,continuation,result_cell,invocation)
        return code('frame_await_suspend_bool',self.lifecycle,result_cell,invocation)

    def done(self, result_cell):
        if type(result_cell) is not int or result_cell < 8 or result_cell in {self.storage,self.lifecycle,self.pc}:
            raise Unsupported('done result needs a distinct reserved Boolean cell')
        return code('frame_done',self.storage,self.lifecycle,result_cell)
