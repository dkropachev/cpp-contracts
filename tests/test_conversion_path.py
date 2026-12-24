"""Real Clang projection of an inherited conversion. No external libraries."""

import copy
import json
import os
from pathlib import Path
import tempfile
import unittest

from cpp_contracts.inventory import SourceContext
from cpp_contracts.inventory.extract import digest
from cpp_contracts.ir.clang import IRClang
from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime import extract_lifetime
from cpp_contracts.lifetime.algebra import Reify, cell, code, expr, lit, seq, write
from cpp_contracts.lifetime.projected_close import lower_close_branches
from cpp_contracts.lifetime.projected_getter import validate_use
from cpp_contracts.lifetime.projected_release import lower_release_prefix
from cpp_contracts.lifetime.rattle import Emit
from cpp_contracts.lifetime.schema import validate_type
from cpp_contracts.lifetime.target import Parser, execute

ENV = Path(os.environ.get("CPP_CONTRACTS_ENVIRONMENT", Path(__file__).parents[1] / "environment"))

CLOSE = """
    Handle close() noexcept {
        do { if (!(!state && "closed")) [[unlikely]] { fail(); } } while (0);
        state = fresh();
        if (!count) { state->signal(); }
        return state->take();
    }
"""
VARIANTS = {
    "repeat": ("while (0)", "while (1)"),
    "other_assert": ("!state &&", "!alternate &&"),
    "other_assign": ("state =", "alternate ="),
    "other_count_test": ("!count", "!other_count"),
    "other_signal": ("state->signal", "alternate->signal"),
    "other_take": ("state->take", "alternate->take"),
    "signal_twice": ("state->signal();", "state->signal(); state->signal();"),
    "other_call": ("signal()", "notify()"),
}

SOURCE = """
struct Flag { unsigned long value; bool live; };
struct Layer : Flag {};
struct Payload : Layer {};
struct Base {
    Payload payload;
    bool active() const noexcept { return payload.live; }
    bool negated() const noexcept { return !payload.live; }
    virtual bool dispatch() const noexcept { return payload.live; }
};
struct Handle { ~Handle(); };
struct Value { void signal() noexcept; void notify() noexcept; Handle take() noexcept; };
struct State : Base {
    explicit operator bool() const noexcept { return this->active(); }
    State& operator=(State&&) noexcept;
    Value* operator->() noexcept;
    ~State();
};
State fresh() noexcept;
void fail() noexcept;
struct Wrong : Base { explicit operator bool() const noexcept { return this->negated(); } };
struct Virtual : Base { explicit operator bool() const noexcept { return this->dispatch(); } };
struct Shared : virtual Base { explicit operator bool() const noexcept { return this->active(); } };
struct Owner {
    virtual ~Owner() {}
    unsigned long count;
    unsigned long other_count;
    unsigned long size() const noexcept { return count; }
    unsigned long wrong_size() const noexcept { return other_count; }
    State alternate;
    bool alternate_read() const noexcept { return bool(alternate); }
    State state;
""" + CLOSE + "".join(CLOSE.replace("close()", name + "()").replace(old, new)
                      for name, (old, new) in VARIANTS.items()) + """
    bool enter() noexcept {
        bool open = !state;
        if (open) { ++count; }
        return open;
    }
    void notify() noexcept;
    void different() noexcept;
    void release() noexcept { --count; if (!count && state) { notify(); } }
    void redirected() noexcept { --count; if (!count && state) { different(); } }
    void other_counter() noexcept { --other_count; if (!count && state) { notify(); } }
    void other_test() noexcept { --count; if (!other_count && state) { notify(); } }
    void other_flag() noexcept { --count; if (!count && alternate) { notify(); } }
    void increment() noexcept { ++count; if (!count && state) { notify(); } }
    void post() noexcept { count--; if (!count && state) { notify(); } }
    void either() noexcept { --count; if (!count || state) { notify(); } }
    void twice() noexcept { --count; if (!count && state) { notify(); notify(); } }
    void otherwise() noexcept { --count; if (!count && state) { notify(); } else { notify(); } }
    bool wrong_result() noexcept {
        bool open = !state;
        if (open) { ++count; }
        return !open;
    }
    bool extra() noexcept {
        bool open = !state;
        if (open) { ++count; ++count; }
        return open;
    }
    bool changed() noexcept {
        bool open = !state;
        if (open) { --count; }
        return open;
    }
    bool inverted() noexcept {
        bool open = !state;
        if (!open) { ++count; }
        return open;
    }
    mutable State mutable_state;
    Wrong wrong;
    Virtual dynamic;
    Shared shared;
    bool read() const noexcept { return bool(state); }
    bool modified() const noexcept { return bool(mutable_state); }
    bool indirect() const noexcept { return bool(wrong); }
    bool virtual_call() const noexcept { return bool(dynamic); }
    bool virtual_base() const noexcept { return bool(shared); }
    bool other(const Owner& x) const noexcept { return bool(x.state); }
    bool effect() const noexcept { ++mutable_state.payload.value; return bool(state); }
    bool flip() const noexcept { return !bool(state); }
};
"""


class ConversionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        cls.root = root
        (root / "src").mkdir()
        (root / "src/unit.cc").write_text(SOURCE)
        db = root / "compile_commands.json"
        db.write_text(json.dumps([dict(directory=str(root), file="src/unit.cc",
                                       arguments=["clang++", "-c", "src/unit.cc"])]))
        cls.ir = extract_lifetime(root, db, ENV / "profiles.json", ENV / "toolchain.lock.json",
                                  include_prefixes=["src"], selected_profiles=["c++23-dev"])
        profile, = [p for p in cls.ir["profiles"] if p["id"] == "c++23-dev"]
        cls.profile = profile["id"]
        cls.functions = {f["qualified_name"]: f for f in profile["functions"]}
        cls.read = cls.functions["Owner::read"]

    def test_capture(self):
        self.assertEqual(self.read["closure_status"], "extracted", self.read["unsupported"])
        record = self.read["parameters"][0]["type"]["referent"]
        capture = record["borrowed_getter"]["conversion"]
        self.assertEqual(record["fields"], [])
        self.assertEqual([e["kind"] for e in capture["path"]], ["field", "base", "field", "base", "base", "field"])
        self.assertEqual(capture["path"][-1]["usr"], "c:@S@Flag@FI@live")
        self.assertEqual(len(capture["definitions"]), 3)

    def test_unsupported(self):
        for name in ("changed", "inverted", "wrong_result", "extra", "modified", "indirect", "virtual_call", "virtual_base", "other", "effect", "flip"):
            with self.subTest(name=name):
                self.assertEqual(self.functions["Owner::" + name]["extraction_status"], "unsupported")

    def test_projection_has_separate_subobject_states(self):
        model = Reify(self.ir, self.profile, self.read["id"])
        target = Emit(self.ir, self.profile, self.read["id"], {})
        self.assertEqual(model.inputs, target.inputs)
        self.assertEqual(model.origins, target.origins)
        self.assertEqual(model.next_address, 36)
        self.assertEqual(model.next_address, target.address)
        self.assertEqual([i["kind"] for i in model.inputs[0:28:4]], ["entry-state"] * 6 + ["entry-value"])
        self.assertEqual(model.inputs[24]["type"]["kind"], "bool")
        self.assertIn("pub fn verified", target.render())
        self.assertFalse(model.entry_analysis["source_acceptance"])
        self.assertIn("nonvirtual-subobject-path", [x["kind"] for x in model.entry_analysis["unresolved_obligations"]])

    def test_path_is_bound_to_method_and_layout(self):
        record = copy.deepcopy(self.read["parameters"][0]["type"]["referent"])
        with self.assertRaises(IRError):
            validate_use(dict(self.read, id="other"), record)
        view = record["borrowed_getter"]
        view["conversion"]["path"][-1]["offset_bits"] += 8
        view["fingerprint"] = digest({k: v for k, v in view.items() if k != "fingerprint"})
        with self.assertRaises(IRError):
            validate_type(record)

    @staticmethod
    def emitted_inputs(target):
        text = target.render()
        start = text.index("\n{\nlet mut m0")
        block = Parser(text[start:text.index("\n}\n\n#[total]", start) + 2].strip()).block()
        inputs = {"cell_index": ("num", 0)}
        for i, item in enumerate(target.inputs):
            if item["type"]["kind"] == "bool" and item["kind"] != "proof-observation-selector":
                inputs[f"p{i}"] = ("bool", True)
            else:
                inputs[f"p{i}"] = ("num", 2 if item["kind"] == "entry-state" else 0)
        return block, inputs

    def test_emitted_body_checks_every_level(self):
        target = Emit(self.ir, self.profile, self.read["id"], {})
        block, inputs = self.emitted_inputs(target)
        for flag in (True, False):
            inputs["p24"] = ("bool", flag)
            result = execute(block, inputs, {})
            self.assertEqual(result["$result"], ("num", 1))
            self.assertEqual(result["m1"], ("num", int(flag)))
            self.assertEqual(result["m32"], result["m1"])
        for i, item in enumerate(target.inputs[:28]):
            if item["kind"] == "entry-value":
                continue
            for bad in ([0, 1, 3, 4] if item["kind"] == "entry-state" else [False]):
                with self.subTest(index=i, value=bad):
                    key = f"p{i}"
                    damaged = {**inputs, key: (inputs[key][0], bad)}
                    self.assertEqual(execute(block, damaged, {})["$result"], ("num", 4))

    def test_increment(self):
        enter = self.functions["Owner::enter"]
        self.assertEqual(enter["closure_status"], "extracted", enter["unsupported"])
        model = Reify(self.ir, self.profile, enter["id"])
        target = Emit(self.ir, self.profile, enter["id"], {})
        self.assertEqual(model.inputs, target.inputs)
        self.assertEqual(model.origins, target.origins)
        self.assertIn("pub fn verified", target.render())
        self.assertEqual(model.next_address, target.address)
        self.assertFalse(model.entry_analysis["source_acceptance"])
        self.assertEqual([item["kind"] for item in model.inputs[:32:4]],
                         ["entry-state", "entry-value", *(["entry-state"] * 5), "entry-value"])
        block, inputs = self.emitted_inputs(target)
        for flag in (True, False):
            for count in (0, 1, 2**64 - 2, 2**64 - 1):
                with self.subTest(flag=flag, count=count):
                    inputs.update(p4=("num", count), p28=("bool", flag))
                    result = execute(block, inputs, {})
                    self.assertEqual(result["$result"], ("num", 1))
                    self.assertEqual(result["m1"], ("num", int(not flag)))
                    self.assertEqual(result["m12"], ("num", (count + int(not flag)) % 2**64))
                    self.assertEqual(result["m36"], ("num", int(flag)))
            for i in (13, 29, 30, 31):
                damaged = {**inputs, f"p{i}": ("bool", False)}
                self.assertEqual(execute(block, damaged, {})["$result"], ("num", 4))
            # Only the taken branch reads the count.
            missing = dict(inputs, p6=("bool", False))
            self.assertEqual(execute(block, missing, {})["$result"], ("num", 1 if flag else 4))

    def test_update_is_bound_to_the_test_and_counter(self):
        enter = self.functions["Owner::enter"]
        for mutation in ("result", "operator", "counter", "projection"):
            changed = copy.deepcopy(enter)
            record = changed["parameters"][0]["type"]["referent"]
            declaration, branch, result = changed["body"]["body"]["statements"]
            assignment = branch["then"]["statements"][0]["expression"]["expression"]
            if mutation == "result":
                result["value"]["place"]["variable"] = "other"
            elif mutation == "operator":
                assignment["value"]["operator"] = "-"
            elif mutation == "counter":
                assignment["place"]["name"] = "other"
            else:
                declaration[0]["initializer"]["operand"]["projection"] = "other"
            with self.subTest(mutation=mutation), self.assertRaises(IRError):
                validate_use(changed, record)

    def observations(self):
        enter = self.functions["Owner::enter"]
        getters = [self.functions["Owner::" + name] for name in ("size", "read", "wrong_size", "alternate_read")]
        contracts = dict(contracts=[dict(target_id=f["id"], profile_id=self.profile, pure=True,
                                         source_fingerprint=f["source_fingerprint"],
                                         dependency_fingerprint=f["dependency_fingerprint"]) for f in getters])
        model = Reify(self.ir, self.profile, enter["id"], contracts)
        target = Emit(self.ir, self.profile, enter["id"], contracts)
        symbol = dict(op="symbol", name="self", type=dict(kind="record",
                      id=enter["parameters"][0]["type"]["referent"]["id"]))

        def call(getter):
            return dict(op="model-call", dependency=getter["id"], type=getter["result_type"],
                        self=symbol, arguments=[])

        return model, target, [call(g) for g in getters]

    def lower(self, name, model, count, flag, *, rule=lower_release_prefix):
        c = IRClang()
        with c.parse(self.root / "src/unit.cc", ["-std=gnu++23"]) as tu:
            self.assertEqual(tu.diagnostics(), [])
            owner = c.children(c.getTranslationUnitCursor(tu.handle))[-1]
            method, = [m for m in c.children(owner) if c.string(c.getCursorSpelling(m)) == name]
            context = SourceContext(str(self.root), ("src",))
            return rule(c, tu, context, method, model, count, flag)

    def test_close_stops_before_each_effect(self):
        model, _, (count, flag, _, _) = self.observations()
        programs, binding = self.lower("close", model, count, flag, rule=lower_close_branches)
        self.assertEqual(self.functions["Owner::close"]["extraction_status"], "unsupported")
        self.assertEqual(binding["target"], self.functions["Owner::close"]["id"])
        self.assertEqual(binding["programs_sha256"], digest(programs))
        self.assertFalse(binding["source_acceptance"])
        effects = binding["effects"]
        self.assertEqual([effects[k]["index"] for k in ("failure", "install", "notify", "result")], [0, 1, 2, 3])
        self.assertEqual(effects["notify"]["callee"], "c:@S@Value@F@signal#")
        self.assertEqual(effects["result"]["callee"], "c:@S@Value@F@take#")

        def stop(i):
            return code("finish", 7, lit(i), lit(0))

        self.assertEqual(programs["before_install"], seq(model.entry_program, model.observe_getter(flag)["guard"],
                         code("branch", cell(36), stop(0), stop(1))))
        self.assertEqual(programs["after_install"], seq(model.entry_program, model.observe_getter(count)["guard"],
                         code("branch", expr("negate", expr("nonzero", cell(12))), stop(2), stop(3))))

    def test_close_rejects_changed_control_or_receiver(self):
        model, _, (count, flag, _, _) = self.observations()
        for name in VARIANTS.keys() - {"other_call"}:
            with self.subTest(name=name), self.assertRaises(IRError):
                self.lower(name, model, count, flag, rule=lower_close_branches)

    def test_close_notification_cannot_reuse_effect_identity(self):
        model, _, (count, flag, _, _) = self.observations()
        before, original = self.lower("close", model, count, flag, rule=lower_close_branches)
        after, changed = self.lower("other_call", model, count, flag, rule=lower_close_branches)
        self.assertEqual(before, after)
        for k in ("callee", "subtree_sha256"):
            self.assertNotEqual(original["effects"]["notify"][k], changed["effects"]["notify"][k])

    def test_release_prefix(self):
        model, _, (count, flag, _, _) = self.observations()
        prefix, binding = self.lower("release", model, count, flag)
        target = self.functions["Owner::release"]
        self.assertEqual(target["extraction_status"], "unsupported")
        self.assertEqual(binding["target"], target["id"])
        self.assertEqual(binding["callee"], "c:@S@Owner@F@notify#")
        self.assertEqual(binding["prefix_sha256"], digest(prefix))
        self.assertFalse(binding["source_acceptance"])
        self.assertEqual(binding["cutoff"], 7)
        # The conversion guard belongs only to the right operand of &&.
        read = model.observe_getter(count)["guard"]
        inspect = seq(model.observe_getter(flag)["guard"],
                      code("branch", cell(36), code("finish", 7, lit(0), lit(0)), code("skip")))
        self.assertEqual(prefix, seq(model.entry_program, read,
            write(12, expr("subtract", 2**64, cell(12), lit(1))), read,
            code("branch", expr("negate", expr("nonzero", cell(12))), inspect, code("skip")),
            code("finish", 1, lit(0), lit(0))))

    def test_release_rejects_other_fields_and_control_flow(self):
        model, _, (count, flag, _, _) = self.observations()
        for name in ("other_counter", "other_test", "other_flag", "increment", "post", "either", "twice", "otherwise"):
            with self.subTest(name=name), self.assertRaises(IRError):
                self.lower(name, model, count, flag)
        with self.assertRaisesRegex(IRError, "getter paths"):
            self.lower("release", model, flag, count)

    def test_release_preserves_unresolved_effect_identity(self):
        model, _, (count, flag, _, _) = self.observations()
        first, original = self.lower("release", model, count, flag)
        second, changed = self.lower("redirected", model, count, flag)
        self.assertEqual(first, second)
        for key in ("target", "callee", "unresolved_call", "body_sha256", "call_source"):
            self.assertNotEqual(original[key], changed[key])

    def test_observations_share_only_the_selected_paths(self):
        from cpp_contracts.lifetime.algebra import Unsupported
        model, target, calls = self.observations()
        for node, address in zip(calls, (12, 36, None, None), strict=True):
            getter = model.functions[node["dependency"]]
            self.assertEqual(getter["closure_status"], "extracted", getter["unsupported"])
            if address is None:
                for translator in (model, target):
                    with self.assertRaisesRegex(Unsupported, "receiver alias"):
                        translator.observe_getter(node)
            else:
                for phase in (True, False):
                    observed = model.observe_getter(node, entry=phase)
                    emitted = target.observe_getter(node, entry=phase)
                    self.assertEqual(observed["value"], ("cell", ("literal", address)))
                    self.assertEqual(emitted["value"], f"m{address}")
                    self.assertEqual(observed["receiver"], emitted["receiver"])
                    self.assertEqual(observed["entry"], phase)
