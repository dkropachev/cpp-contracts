"""IR-specific typed extensions of the inventory's libclang binding."""

import ctypes as C

from cpp_contracts.inventory.clang import Clang, Cursor, String, Token, Type, Range, SourceRangeList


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

    def token_spellings(self, cursor):
        """Read the cursor's tokens without materializing unused kinds and locations."""
        tu = self.Cursor_getTranslationUnit(cursor)
        tokens, count = C.POINTER(Token)(), C.c_uint()
        self.tokenize(tu, self.getCursorExtent(cursor), C.byref(tokens), C.byref(count))
        try:
            return [self.string(self.getTokenSpelling(tu, tokens[i])) for i in range(count.value)]
        finally:
            self.disposeTokens(tu, tokens, count)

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
