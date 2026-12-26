"""Small, explicit binding to the stable libclang C API (CINDEX 0.64).

The owning translation unit must outlive every cursor, type and location.
Only strings and Python values may escape its lifetime.
"""

import ctypes as C
import ctypes.util
import os

from .toolchain import file_identity


class Cursor(C.Structure):
    _fields_ = [("kind", C.c_uint), ("xdata", C.c_int), ("data", C.c_void_p * 3)]


class Type(C.Structure):
    _fields_ = [("kind", C.c_uint), ("data", C.c_void_p * 2)]


class String(C.Structure):
    _fields_ = [("data", C.c_void_p), ("flags", C.c_uint)]


class Location(C.Structure):
    _fields_ = [("ptr_data", C.c_void_p * 2), ("int_data", C.c_uint)]


class Range(C.Structure):
    _fields_ = [("ptr_data", C.c_void_p * 2), ("begin", C.c_uint), ("end", C.c_uint)]


class SourceRangeList(C.Structure):
    _fields_ = [("count", C.c_uint), ("ranges", C.POINTER(Range))]


class Token(C.Structure):
    _fields_ = [("int_data", C.c_uint * 4), ("ptr_data", C.c_void_p)]


class DlInfo(C.Structure):
    _fields_ = [("filename", C.c_char_p), ("base", C.c_void_p),
                ("symbol", C.c_char_p), ("symbol_address", C.c_void_p)]


Visitor = C.CFUNCTYPE(C.c_uint, Cursor, Cursor, C.c_void_p)
InclusionVisitor = C.CFUNCTYPE(None, C.c_void_p, C.POINTER(Location), C.c_uint, C.c_void_p)


class Clang:
    def __init__(self, library=None):
        library = library or os.environ.get("LIBCLANG_LIBRARY") or ctypes.util.find_library("clang")
        if not library:
            raise OSError("libclang unavailable; set LIBCLANG_LIBRARY to the pinned shared library")
        self.library = library
        self.lib = C.CDLL(library)
        self._unit_epochs = {}
        self._translation_units = {}
        self._kind_spellings = {}
        self._bind("getCString", C.c_char_p, String)
        self._bind("disposeString", None, String)
        self._bind("getClangVersion", String)
        self._bind("createIndex", C.c_void_p, C.c_int, C.c_int)
        self._bind("disposeIndex", None, C.c_void_p)
        self._bind("parseTranslationUnit2", C.c_int, C.c_void_p, C.c_char_p,
                   C.POINTER(C.c_char_p), C.c_int, C.c_void_p, C.c_uint, C.c_uint,
                   C.POINTER(C.c_void_p))
        self._bind("disposeTranslationUnit", None, C.c_void_p)
        self._bind("getAllSkippedRanges", C.POINTER(SourceRangeList), C.c_void_p)
        self._bind("disposeSourceRangeList", None, C.POINTER(SourceRangeList))
        self._bind("getTranslationUnitCursor", Cursor, C.c_void_p)
        self._bind("visitChildren", C.c_uint, Cursor, Visitor, C.c_void_p)
        self._bind("getCursorKindSpelling", String, C.c_uint)
        self._bind("isExpression", C.c_uint, C.c_uint)
        self._bind("isReference", C.c_uint, C.c_uint)
        self._bind("getNumOverloadedDecls", C.c_uint, Cursor)
        self._bind("getOverloadedDecl", Cursor, Cursor, C.c_uint)
        for name in ("getCursorSpelling", "getCursorDisplayName", "getCursorUSR"):
            self._bind(name, String, Cursor)
        for name in ("getCanonicalCursor", "getCursorDefinition", "getCursorSemanticParent",
                     "getCursorReferenced", "getSpecializedCursorTemplate"):
            self._bind(name, Cursor, Cursor)
        self._bind("getCursorLinkage", C.c_uint, Cursor)
        self._bind("isCursorDefinition", C.c_uint, Cursor)
        for name in ("CXXMethod_isDefaulted", "CXXMethod_isDeleted", "CXXMethod_isStatic",
                     "CXXMethod_isConst"):
            self._bind(name, C.c_uint, Cursor)
        self._bind("getCXXAccessSpecifier", C.c_uint, Cursor)
        self._bind("getCursorExceptionSpecificationType", C.c_int, Cursor)
        self._bind("getCursorType", Type, Cursor)
        self._bind("getCursorResultType", Type, Cursor)
        self._bind("getCanonicalType", Type, Type)
        self._bind("getTypeSpelling", String, Type)
        self._bind("getTypeDeclaration", Cursor, Type)
        self._bind("Type_getCXXRefQualifier", C.c_uint, Type)
        self._bind("getCursorLocation", Location, Cursor)
        self._bind("getCursorExtent", Range, Cursor)
        self._bind("getCursorPrintingPolicy", C.c_void_p, Cursor)
        self._bind("PrintingPolicy_setProperty", None, C.c_void_p, C.c_uint, C.c_uint)
        self._bind("PrintingPolicy_dispose", None, C.c_void_p)
        self._bind("getCursorPrettyPrinted", String, Cursor, C.c_void_p)
        self._bind("Cursor_getTranslationUnit", C.c_void_p, Cursor)
        self._bind("getRange", Range, Location, Location)
        self._bind("getRangeStart", Location, Range)
        self._bind("getRangeEnd", Location, Range)
        for name in ("getSpellingLocation", "getExpansionLocation"):
            self._bind(name, None, Location, C.POINTER(C.c_void_p), C.POINTER(C.c_uint),
                       C.POINTER(C.c_uint), C.POINTER(C.c_uint))
        self._bind("Location_isInSystemHeader", C.c_int, Location)
        self._bind("getFileName", String, C.c_void_p)
        self._bind("getFile", C.c_void_p, C.c_void_p, C.c_char_p)
        self._bind("getLocationForOffset", Location, C.c_void_p, C.c_void_p, C.c_uint)
        self._bind("getFileContents", C.c_void_p, C.c_void_p, C.c_void_p, C.POINTER(C.c_size_t))
        self._bind("tokenize", None, C.c_void_p, Range, C.POINTER(C.POINTER(Token)), C.POINTER(C.c_uint))
        self._bind("disposeTokens", None, C.c_void_p, C.POINTER(Token), C.c_uint)
        self._bind("getTokenSpelling", String, C.c_void_p, Token)
        self._bind("getTokenKind", C.c_uint, Token)
        self._bind("getTokenLocation", Location, C.c_void_p, Token)
        self._bind("getTokenExtent", Range, C.c_void_p, Token)
        self._bind("annotateTokens", None, C.c_void_p, C.POINTER(Token), C.c_uint, C.POINTER(Cursor))
        self._bind("getInclusions", None, C.c_void_p, InclusionVisitor, C.c_void_p)
        self._bind("getNumDiagnostics", C.c_uint, C.c_void_p)
        self._bind("getDiagnostic", C.c_void_p, C.c_void_p, C.c_uint)
        self._bind("getDiagnosticSeverity", C.c_uint, C.c_void_p)
        self._bind("getDiagnosticSpelling", String, C.c_void_p)
        self._bind("getDiagnosticLocation", Location, C.c_void_p)
        self._bind("disposeDiagnostic", None, C.c_void_p)

    def _bind(self, name, result, *arguments):
        try:
            function = getattr(self.lib, "clang_" + name)
        except AttributeError as error:
            raise OSError(f"libclang lacks required C API clang_{name}") from error
        function.restype, function.argtypes = result, list(arguments)
        setattr(self, name, function)

    def library_identity(self):
        """Identify the file supplying the bound Clang version function.

        A loader search name alone does not identify the loaded DSO. dladdr
        resolves the actual symbol provider; unresolved receipts stay explicit.
        This hashes the on-disk file, not all its dynamic runtime dependencies.
        """
        try:
            dladdr = C.CDLL(None).dladdr
            dladdr.argtypes, dladdr.restype = [C.c_void_p, C.POINTER(DlInfo)], C.c_int
            info = DlInfo()
            if not dladdr(C.cast(self.getClangVersion, C.c_void_p), C.byref(info)) or not info.filename:
                raise OSError("dladdr did not resolve the bound Clang version function")
            return file_identity(os.fsdecode(info.filename))
        except (AttributeError, OSError) as error:
            return {"status": "unresolved", "reason": str(error)}

    def string(self, value):
        try:
            raw = self.getCString(value)
            return raw.decode("utf-8", errors="replace") if raw else ""
        finally:
            self.disposeString(value)

    def kind(self, cursor):
        kind = cursor.kind
        if kind not in self._kind_spellings:
            self._kind_spellings[kind] = self.string(self.getCursorKindSpelling(kind))
        return self._kind_spellings[kind]

    def children(self, cursor):
        children = []

        @Visitor
        def visitor(child, parent, data):
            children.append(child)
            return 1  # Continue; Python controls recursion and exception propagation.

        self.visitChildren(cursor, visitor, None)
        return children

    def file_name(self, file):
        return self.string(self.getFileName(file))

    def location(self, location, spelling=False, *, file_name=None):
        file, line, column, offset = C.c_void_p(), C.c_uint(), C.c_uint(), C.c_uint()
        getter = self.getSpellingLocation if spelling else self.getExpansionLocation
        getter(location, C.byref(file), C.byref(line), C.byref(column), C.byref(offset))
        return {"file": (file_name or self.file_name)(file.value) if file else None,
                "line": line.value, "column": column.value, "offset": offset.value}

    def parse(self, path, arguments):
        return TranslationUnit(self, path, arguments)

    def skipped_ranges(self, tu, *, file_name=None):
        ranges = self.getAllSkippedRanges(tu.handle)
        if not ranges:
            raise RuntimeError("Clang did not expose preprocessing branch evidence")
        try:
            return [{"begin": self.location(self.getRangeStart(ranges.contents.ranges[index]), file_name=file_name),
                     "end": self.location(self.getRangeEnd(ranges.contents.ranges[index]), file_name=file_name)}
                    for index in range(ranges.contents.count)]
        finally:
            self.disposeSourceRangeList(ranges)

    def tokens(self, cursor, extent=None, annotate=False):
        tu = self.Cursor_getTranslationUnit(cursor)
        tokens, count = C.POINTER(Token)(), C.c_uint()
        self.tokenize(tu, extent or self.getCursorExtent(cursor), C.byref(tokens), C.byref(count))
        try:
            annotations = (Cursor * count.value)() if annotate else None
            if annotations is not None:
                self.annotateTokens(tu, tokens, count, annotations)
            result = []
            for index in range(count.value):
                item = {"spelling": self.string(self.getTokenSpelling(tu, tokens[index])),
                        "kind": self.getTokenKind(tokens[index]),
                        "location": self.location(self.getTokenLocation(tu, tokens[index]))}
                if annotations is not None:
                    item["cursor"] = annotations[index]
                result.append(item)
            return result
        finally:
            self.disposeTokens(tu, tokens, count)

    def embed_candidates(self, tu, filename, data):
        """Find raw native lexer #/embed pairs, including skipped source.

        These are candidates only: native raw-token StartOfLine evidence
        distinguishes directive introducers from macro stringification.
        """
        file = self.getFile(tu.handle, os.fsencode(filename))
        if not file:
            raise RuntimeError("native lexer cannot resolve the original parsed file")
        size = C.c_size_t()
        buffer = self.getFileContents(tu.handle, file, C.byref(size))
        if not buffer or size.value != len(data) or C.string_at(buffer, size.value) != data:
            raise RuntimeError("native lexer file differs from its parsed buffer")
        # Exclude only buffers that cannot spell the identifier. In plain
        # ASCII, a splice inside 'embed' must follow e, m or b. Send all
        # possible splices, trigraphs and universal escapes (including a
        # spliced escape) to Clang, regardless of where they occur.
        if data.isascii() and not any(marker in data for marker in (
                b"embed", b"\0", b"??/", b"e\\", b"m\\", b"b\\", b"\\u", b"\\U", b"\\N", b"\\\\")):
            return []
        extent = self.getRange(self.getLocationForOffset(tu.handle, file, 0),
                               self.getLocationForOffset(tu.handle, file, len(data)))
        tokens, count = C.POINTER(Token)(), C.c_uint()
        self.tokenize(tu.handle, extent, C.byref(tokens), C.byref(count))
        candidates, previous = [], None
        try:
            for index in range(count.value):
                token = tokens[index]
                kind = self.getTokenKind(token)
                if kind == 4:  # CXToken_Comment does not separate a directive name.
                    continue
                if previous is not None and kind == 2:
                    if self.string(self.getTokenSpelling(tu.handle, token)) == "embed":
                        candidates.append(previous)
                previous = None
                if kind == 0:
                    spelling = self.string(self.getTokenSpelling(tu.handle, token))
                    if spelling in {"#", "%:", "??="}:
                        previous = self.location(self.getTokenLocation(tu.handle, token))
                        previous["token_spelling"] = spelling
                        previous["token_end"] = self.location(self.getRangeEnd(self.getTokenExtent(tu.handle, token)))
            return candidates
        finally:
            self.disposeTokens(tu.handle, tokens, count)

    def file_contents(self, tu, filename):
        file = self.getFile(tu, os.fsencode(filename))
        size = C.c_size_t()
        buffer = self.getFileContents(tu, file, C.byref(size)) if file else None
        if not buffer:
            raise RuntimeError(f"Clang has no parsed file buffer for {filename}")
        return C.string_at(buffer, size.value)

    def declaration(self, cursor):
        """Clang's semantic declaration, expanded and without implementation."""
        policy = self.getCursorPrintingPolicy(cursor)
        try:
            self.PrintingPolicy_setProperty(policy, 6, 1)   # SuppressInitializers
            self.PrintingPolicy_setProperty(policy, 17, 1)  # TerseOutput
            return self.string(self.getCursorPrettyPrinted(cursor, policy)).strip()
        finally:
            self.PrintingPolicy_dispose(policy)


class TranslationUnit:
    def __init__(self, clang, path, arguments):
        self.clang, self.index, self.handle = clang, None, C.c_void_p()
        self.source_path, self.source_arguments = str(path), tuple(arguments)
        encoded_path = os.fsencode(path)
        encoded_arguments = [os.fsencode(arg) for arg in self.source_arguments]
        if b"\0" in encoded_path or any(b"\0" in arg for arg in encoded_arguments):
            raise ValueError("libclang paths and arguments must not contain NUL bytes")
        args = (C.c_char_p * len(arguments))(*encoded_arguments)
        try:
            self.index = clang.createIndex(0, 0)
            if not self.index:
                raise RuntimeError("libclang index allocation failed")
            error = clang.parseTranslationUnit2(self.index, encoded_path, args, len(args),
                                               None, 0, 1, C.byref(self.handle))
            if error or not self.handle:
                raise RuntimeError(f"libclang parse failed ({error}): {path}")
            clang._unit_epochs[self.handle.value] = object()
            clang._translation_units[self.handle.value] = self
        except BaseException:
            self.close()
            raise

    def close(self):
        if self.handle:
            self.clang._unit_epochs.pop(self.handle.value, None)
            self.clang._translation_units.pop(self.handle.value, None)
            self.clang.disposeTranslationUnit(self.handle)
            self.handle = C.c_void_p()
        if self.index:
            self.clang.disposeIndex(self.index)
            self.index = None

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def diagnostics(self):
        clang, result = self.clang, []
        for index in range(clang.getNumDiagnostics(self.handle)):
            diagnostic = clang.getDiagnostic(self.handle, index)
            try:
                result.append({"severity": clang.getDiagnosticSeverity(diagnostic),
                               "message": clang.string(clang.getDiagnosticSpelling(diagnostic)),
                               "location": clang.location(clang.getDiagnosticLocation(diagnostic))})
            finally:
                clang.disposeDiagnostic(diagnostic)
        return result

    def includes(self):
        files = set()

        @InclusionVisitor
        def visitor(file, stack, depth, data):
            files.add(self.clang.string(self.clang.getFileName(file)))

        self.clang.getInclusions(self.handle, visitor, None)
        return sorted(files)
