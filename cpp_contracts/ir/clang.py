"""IR-specific typed extensions of the inventory's libclang binding."""

import ctypes as C

from cpp_contracts.inventory.clang import Clang, Cursor, String, Type, Range


class SourceRangeList(C.Structure):
    _fields_ = [("count", C.c_uint), ("ranges", C.POINTER(Range))]


class IRClang(Clang):
    def __init__(self, library=None):
        super().__init__(library)
        for family in ("Binary", "Unary"):
            self._bind("getCursor" + family + "OperatorKind", C.c_int, Cursor)
            self._bind("get" + family + "OperatorKindSpelling", String, C.c_int)
        self._bind("Type_getSizeOf", C.c_longlong, Type)
        self._bind("isVolatileQualifiedType", C.c_uint, Type)
        self._bind("getPointeeType", Type, Type)
        self._bind("Cursor_getStorageClass", C.c_uint, Cursor)
        self._bind("getCursorTLSKind", C.c_uint, Cursor)
        self._bind("isFunctionTypeVariadic", C.c_uint, Type)
        self._bind("Cursor_getNumArguments", C.c_int, Cursor)
        self._bind("Cursor_getArgument", Cursor, Cursor, C.c_uint)
        self._bind("Cursor_Evaluate", C.c_void_p, Cursor)
        self._bind("EvalResult_getKind", C.c_int, C.c_void_p)
        self._bind("EvalResult_isUnsignedInt", C.c_uint, C.c_void_p)
        self._bind("EvalResult_getAsLongLong", C.c_longlong, C.c_void_p)
        self._bind("EvalResult_getAsUnsigned", C.c_ulonglong, C.c_void_p)
        self._bind("EvalResult_dispose", None, C.c_void_p)
        self._bind("Cursor_getMangling", String, Cursor)
        self._bind("getAllSkippedRanges", C.POINTER(SourceRangeList), C.c_void_p)
        self._bind("disposeSourceRangeList", None, C.POINTER(SourceRangeList))

    def parse(self, path, arguments):
        tu = super().parse(path, arguments)
        # Retain the original invocation for independent source-evidence
        # adapters; it does not contain or extend any native handle lifetime.
        tu.source_path = str(path)
        tu.source_arguments = tuple(arguments)
        return tu

    def skipped_ranges(self, tu):
        ranges = self.getAllSkippedRanges(tu.handle)
        if not ranges:
            raise RuntimeError("Clang did not expose preprocessing branch evidence")
        try:
            return [{"begin": self.location(self.getRangeStart(ranges.contents.ranges[index])),
                     "end": self.location(self.getRangeEnd(ranges.contents.ranges[index]))}
                    for index in range(ranges.contents.count)]
        finally:
            self.disposeSourceRangeList(ranges)

    def token_spellings(self, cursor):
        return [token["spelling"] for token in self.tokens(cursor)]

    def operator(self, cursor, family):
        code = getattr(self, "getCursor" + family + "OperatorKind")(cursor)
        return self.string(getattr(self, "get" + family + "OperatorKindSpelling")(code))

    def integer(self, cursor):
        result = self.Cursor_Evaluate(cursor)
        if not result:
            raise ValueError("Clang could not evaluate integral literal")
        try:
            if self.EvalResult_getKind(result) != 1:
                raise ValueError("literal is not an integral constant")
            getter = self.EvalResult_getAsUnsigned if self.EvalResult_isUnsignedInt(result) else self.EvalResult_getAsLongLong
            return getter(result)
        finally:
            self.EvalResult_dispose(result)
