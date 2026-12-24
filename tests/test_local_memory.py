"""Local storage replay for reviewed LLVM paths."""

from hashlib import sha256
import unittest

from cpp_contracts.ir.schema import IRError
from cpp_contracts.lifetime.local_memory import replay_local


CALLER = """target triple = "x86_64-unknown-linux-gnu"
@shard = linkonce_odr hidden thread_local local_unnamed_addr global i32 0, comdat, align 4
%"object" = type { ptr, i64 }
define hidden i32 @caller() local_unnamed_addr #0 {
  %1 = alloca %"object", align 8
  %2 = alloca %"object", align 8
  %3 = tail call noundef align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @shard)
  %4 = load i32, ptr %3, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %1)
  call void @llvm.lifetime.start.p0(ptr nonnull %2)
  %5 = getelementptr inbounds nuw i8, ptr %2, i64 8
  store ptr %5, ptr %1, align 8
  store i64 1, ptr %5, align 8
  call void @notify(ptr noundef nonnull align 8 dereferenceable(16) %1) #0
  %6 = load i64, ptr %5, align 8
  %7 = icmp eq i64 %6, 3
  br i1 %7, label %9, label %8
8:
  call void @abort() #0
  unreachable
9:
  store ptr null, ptr %1, align 8
  call void @llvm.lifetime.end.p0(ptr nonnull %2)
  call void @llvm.lifetime.end.p0(ptr nonnull %1)
  ret i32 %4
}
"""
CALLEE = """target triple = "x86_64-unknown-linux-gnu"
define hidden void @notify(ptr noundef nonnull align 8 dereferenceable(16) %0) #0 {
  %2 = load ptr, ptr %0, align 8
  store i64 3, ptr %2, align 8
  ret void
}
"""


class LocalReplayTests(unittest.TestCase):
    def replay(self, caller=CALLER, callee=CALLEE, pins=None, *, size=16):
        modules = dict(a=caller, b=callee)
        return replay_local(modules, pins or {k: sha256(v.encode()).hexdigest() for k, v in modules.items()},
                            {"caller": "a", "notify": "b"}, "caller",
                            sizes={"object": size}, tls="shard", vtable="table")

    def test_reached_callee_and_storage(self):
        result = self.replay()
        self.assertEqual(result["frames"][0]["blocks"], ["0", "9"])
        self.assertEqual(result["frames"][1]["arguments"], [[1, 0]])
        self.assertIn(["store", [2, 8], "i64", 3], result["events"])
        self.assertEqual(result["events"][-3:], [["end", 2], ["end", 1], ["return", 1]])
        self.assertFalse(result["source_acceptance"])
        with self.assertRaisesRegex(IRError, "unreviewed"):
            self.replay(callee=CALLEE + "\n", pins=result["modules"])

    def test_refuse_retained_link_and_unknown_call(self):
        with self.assertRaisesRegex(IRError, "surviving reference"):
            self.replay(CALLER.replace("  store ptr null, ptr %1, align 8\n", ""))
        with self.assertRaisesRegex(IRError, "unresolved"):
            self.replay(callee=CALLEE.replace("i64 3", "i64 2"))

    def test_refuse_escape_or_unmodeled_effect(self):
        for line in ("store ptr %1, ptr %3, align 8", "store ptr %1, ptr @global, align 8",
                     "call void @publish(ptr noundef nonnull align 8 dereferenceable(16) %1) #0",
                     "%10 = ptrtoint ptr %1 to i64", "%10 = load volatile ptr, ptr %1, align 8",
                     "%10 = icmp eq i32 %4, 1", "store i32 2, ptr %3, align 4"):
            with self.subTest(line=line), self.assertRaises(IRError):
                self.replay(CALLER.replace("  %6 =", "  " + line + "\n  %6 ="))

    def test_refuse_invalid_storage(self):
        for old, new in (("i64 8", "i64 16"), ("i64 8", "i64 4"),
                         ("store ptr %5, ptr %1, align 8", ""),
                         ("store i64 1, ptr %5", "store i8 1, ptr %5"),
                         ("dereferenceable(16)", "dereferenceable(17)"),
                         ("@llvm.lifetime.start.p0(ptr nonnull %2)", "@llvm.lifetime.start.p0(ptr nonnull %1)"),
                         ("call void @llvm.lifetime.end.p0(ptr nonnull %2)", ""),
                         ("ret i32 %4", "%10 = load ptr, ptr %1, align 8\n  ret i32 %4")):
            with self.subTest(change=(old, new)), self.assertRaises(IRError):
                self.replay(CALLER.replace(old, new))

    def test_reject_different_control_or_return(self):
        for old, new in (("label %9", "label %0"), ("@shard)", "@other)"),
                         ("ret i32 %4", "ret i32 0"), ("ret i32 %4", "unreachable"),
                         ("x86_64", "aarch64"), ("thread_local ", "")):
            with self.subTest(change=(old, new)), self.assertRaises(IRError):
                self.replay(CALLER.replace(old, new))

    def test_vector_transfer_and_nulling(self):
        callee = CALLEE.replace("  ret void", """  %3 = load <2 x ptr>, ptr %0, align 8
  store <2 x ptr> %3, ptr %0, align 8
  call void @llvm.memset.p0.i64(ptr noundef nonnull align 8 dereferenceable(16) %0, i8 0, i64 16, i1 false)
  ret void""")
        with self.assertRaisesRegex(IRError, "uninitialized"):
            self.replay(callee=callee)
        callee = callee.replace("%3 = load <2 x ptr>", """%3 = getelementptr inbounds nuw i8, ptr %0, i64 8
  store ptr null, ptr %3, align 8
  %4 = load <2 x ptr>""").replace("store <2 x ptr> %3", "store <2 x ptr> %4")
        caller = CALLER.replace("  store ptr null, ptr %1, align 8\n", "")
        self.assertIn(["store", [1, 0], "ptr", None], self.replay(caller, callee)["events"])

    def test_zero_three_pointer_slots_without_touching_the_tail(self):
        line = ("  call void @llvm.memset.p0.i64(ptr noundef nonnull align 8 "
                "dereferenceable(32) %1, i8 0, i64 24, i1 false)")
        caller = CALLER.replace('type { ptr, i64 }', 'type { ptr, ptr, ptr, i64 }').replace(
            '  store ptr %5', line + '\n  store ptr %5')
        with self.assertRaisesRegex(IRError, "bounds"):
            self.replay(caller)
        result = self.replay(caller, size=32)
        self.assertEqual([e[1][1] for e in result["events"] if e[0] == "store" and e[3] is None],
                         [0, 8, 16, 0])
        with self.assertRaisesRegex(IRError, "zeroing range"):
            self.replay(caller.replace("dereferenceable(32)", "dereferenceable(16)"), size=32)
