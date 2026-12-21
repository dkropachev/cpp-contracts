"""HOST regressions for actual factory Code emission, not C++/kernel proofs.

The installed candidate normalizer supplies observable closed-state reductions.
Its emitted equations still need both kernels before any proof claim. These
tests use lowered-call doubles and never parse or execute C++ source.
"""
from contextlib import nullcontext
import subprocess
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cpp_contracts.asynchronous.continuation import RetainedObject, SourceContinuation
from cpp_contracts.asynchronous.factory import DevelopmentFactory
from cpp_contracts.asynchronous.frame_code import FrameSlots
from cpp_contracts.asynchronous.frame_runtime import FrameRuntime
from cpp_contracts.asynchronous.stateproof import States, number
from cpp_contracts.lifetime.algebra import Binding, block, cell, code, equal, lit, seq, write


RECORD = {"kind": "record", "id": "record", "fields": []}
SKIP = code("skip")


def candidate_state(program, initial):
    """Reuse the installed proof-candidate reducer; dispatch no checkers."""
    candidate = States(program, [], ())
    state, _ = candidate.run(program, {index: number(value) for index, value in initial.items()})
    return {index: value[1] for index, value in state.items() if value[0] == "number"}


class FactoryControlTests(unittest.TestCase):
    def setUp(self):
        guard = patch.object(subprocess, "Popen", side_effect=AssertionError("HOST test dispatched a tool"))
        guard.start()
        self.addCleanup(guard.stop)

    def compile_cleanup_callbacks(self, *, late_object=False):
        # Real factory/continuation/runtime builders join these lowered groups.
        # The local destructor is allowed to throw; promise/copy cleanups do not.
        def destructor(address, throwing=False):
            return seq(write(address, lit(4)), write(address + 3, lit(0)),
                       code("finish", 2, lit(55), lit(7)) if throwing else SKIP)

        bindings = {name: Binding(address, RECORD) for name, address in
                    (("copy", 20), ("promise", 24), ("local", 28))}
        destructions = {name: destructor(binding.address, name == "local")
                        for name, binding in bindings.items()}
        declarations = {name: {"op": "construct", "id": name + "/construct", "source": {},
                              "variable": {"id": name, "type": RECORD},
                              "cleanup": {"id": name + "/destroy"}}
                        for name in bindings}
        temporaries = iter((16, 17, 18, 19))
        model = SimpleNamespace(call_stack=["clang:factory"], call_sites=[None], context={},
            result_destination=Binding(200, RECORD), result_cleanup_node=None,
            active=[], active_frame=None, temporary_active=[], environment=bindings,
            allocations=[], frame_runtime=FrameRuntime(), functions={},
            fresh=lambda *_: Binding(8, RECORD), temporary=lambda *_: next(temporaries),
            members=lambda *_: [], choice=lambda *_: lit(0), type_tag=lambda *_: 7,
            expression=lambda *_: (SKIP, lit(0)),
            handled_exception=SimpleNamespace(handler=lambda *_: SKIP))

        def statement(node):
            name = node["variable"]["id"]
            model.active.append(destructions[name])
            return block(bindings[name].address, value=2, alive=1, initialized=1)
        model.statement = statement
        boundary = {"body": {name: {"op": "skip"} for name in
                             ("construction", "ready", "suspend", "resume")}}
        node = {"op": "coro-frame", "id": "clang:factory/frame",
            "binding": {"function": "clang:factory", "promise_layout": {"alignment": 1},
                        "fingerprint": "source-binding"},
            "copies": [declarations["copy"]], "promise": declarations["promise"],
            "caller_result": {"initializer": {"op": "record-initializer",
                                               "receiver": {"type": RECORD}}},
            "initial": boundary, "final": boundary,
            "body": {"op": "scope", "statements": []}, "fallthrough": None,
            "exception_handler": {"id": "handler", "source": {}}}
        automatic = []

        def initial(continuation, *_args, **_kwargs):
            continuation.next_pc = 2

        def body(continuation, *_args, **_kwargs):
            continuation.next_pc += 1
            continuation.objects.append(RetainedObject("local", 28, True,
                destructions["local"], {}, "local/construct", "local/destroy"))

        def final(_factory, _source, continuation, auto_destroy):
            if late_object:
                bindings['final-awaiter'] = Binding(32, RECORD)
                continuation.objects.append(RetainedObject('final-awaiter', 32, True,
                    destructor(32), {}, 'final-awaiter/construct', 'final-awaiter/destroy'))
            automatic.append(auto_destroy())
            return SKIP

        factory = DevelopmentFactory(model, node,
            allocation_policy="conservative-storage-overapproximation-v1")
        with patch.object(SourceContinuation, "await_expression", initial), patch.object(
                SourceContinuation, "region", body), patch.object(DevelopmentFactory, "final_await", final):
            factory.compile()
        return model.frame_runtime.frames[0].destruction, automatic[0]

    def test_throwing_body_cleanup_preserves_prefix_cleanup_in_both_factory_paths(self):
        explicit, automatic = self.compile_cleanup_callbacks()
        initial = {8: 0, 9: 1, 11: 1, 16: 2, 17: 1,
                   20: 2, 23: 1, 24: 2, 27: 1, 28: 2, 31: 1}
        for name, program in (("explicit destroy objects", explicit), ("automatic destroy", automatic)):
            with self.subTest(path=name):
                state = candidate_state(program, initial)
                self.assertEqual((state.get(0), state.get(1), state.get(3)), (2, 55, 7))
                for address in (20, 24, 28):
                    self.assertEqual(state.get(address), 4)
                    self.assertEqual(state.get(address + 3, 0), 0)
                if name == "automatic destroy":
                    self.assertEqual(state.get(16), 6)
                    self.assertEqual(state.get(11, 0), 0)

    def test_both_cleanup_paths_include_objects_registered_during_final_await(self):
        explicit, automatic = self.compile_cleanup_callbacks(late_object=True)
        for program in (explicit, automatic):
            state = candidate_state(program, {9: 1, 11: 1, 16: 2,
                20: 2, 23: 1, 24: 2, 27: 1, 28: 2, 31: 1, 32: 2, 35: 1})
            self.assertEqual((state.get(0), state.get(1), state.get(3)), (2, 55, 7))
            for address in (20, 24, 28, 32):
                self.assertEqual(state.get(address), 4)
                self.assertEqual(state.get(address + 3, 0), 0)

    def final_program(self, *, ready, suspended, kind):
        slots = FrameSlots("clang:factory", "clang:factory/frame", 11, 16, 17, 3)
        source = {"op": "full-expression", "body": {"op": "coro-await", "phase": "final",
            "construction": {"variable": {"id": "awaiter"}},
            "ready": {"id": "ready"}, "suspend": {"id": "suspend", "type": {"kind": kind}},
            "resume": {"id": "resume"}}}
        active, temporary = [], []
        model = SimpleNamespace(active=active, temporary_active=temporary)

        def statement(_node):
            model.active.append(SKIP)
            return write(43, lit(1))

        def expression(node):
            if node["id"] == "ready":
                return write(44, lit(1)), lit(ready)
            if node["id"] == "suspend":
                return write(45, lit(1)), lit(suspended)
            # A running-state-sensitive ordinary call makes the missing state
            # write observable, rather than merely inspecting tuple shape.
            return seq(code("assertion", equal(cell(slots.lifecycle), lit(3))),
                       write(46, cell(slots.lifecycle))), lit(0)

        model.statement, model.expression = statement, expression
        model.capture_temporary_objects = lambda: nullcontext(
            SimpleNamespace(matched=lambda *_: []))
        continuation = SimpleNamespace(_object=lambda *_: None)
        factory = object.__new__(DevelopmentFactory)
        factory.model, factory.slots = model, slots
        result = factory.final_await(source, continuation, lambda: write(47, lit(1)))
        self.assertIs(model.active, active)
        self.assertIs(model.temporary_active, temporary)
        return result

    def test_final_ready_false_true_and_void_routes_preserve_executing_state(self):
        for ready, suspended, kind, resumes in ((1, 0, "bool", True), (0, 0, "bool", True),
                                               (0, 1, "bool", False), (0, 0, "void", False)):
            with self.subTest(ready=ready, suspended=suspended, kind=kind):
                state = candidate_state(self.final_program(ready=ready, suspended=suspended, kind=kind),
                                        {11: 1, 16: 3, 17: 3})
                self.assertEqual(state.get(0, 0), 0)
                self.assertEqual(state[16], 3 if resumes else 4)
                self.assertEqual(state.get(46, 0), 3 if resumes else 0)
                self.assertEqual(state.get(47, 0), int(resumes))
                self.assertEqual(state.get(45, 0), int(not ready))


if __name__ == "__main__":
    unittest.main()
