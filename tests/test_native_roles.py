"""Native role/replay integration, including the actual standard-library shapes."""

import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.inventory import SourceContext, function_cursors, inventory
from cpp_contracts.inventory.clang import Clang
from cpp_contracts.inventory.extract import _constraint_key
from cpp_contracts.inventory import native_roles


ENVIRONMENT = Path(__file__).parents[1] / "environment"


class NativeRoleTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.source = self.root / "roles.cc"
        self.database = self.root / "compile_commands.json"
        self.database.write_text(json.dumps([{"directory": str(self.root), "file": "roles.cc",
                                             "arguments": ["clang++", "-std=c++23", "roles.cc"]}]))

    def report(self, **options):
        result = inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                           ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"], **options)
        self.assertEqual(result["profiles"][0]["status"], "inventoried", result["profiles"][0].get("reason"))
        return result

    def test_native_roles_exclude_declarator_expressions_and_preserve_constraints(self):
        self.source.write_text('''
template<class T> auto ordinary(T value, int n = sizeof(T)) noexcept(noexcept(value()))
    -> decltype(value(), void(), true) { return true; }
template<class T> auto returned_requirement(T) -> decltype(requires { typename T::value_type; }) { return true; }
template<class T> requires(sizeof(T)>1) auto constrained(T value) -> decltype(value(), true)
    requires requires { value.member; } { return true; }
template<class U> requires(sizeof(U)>1) auto constrained(U renamed) -> decltype(renamed(), true)
    requires requires { renamed.member; };
template<class T> struct Base {};
template<class T> struct Owner:Base<T> { explicit(sizeof(T)>0) Owner() noexcept:Base<T>() {} };
inline auto constrained_lambda=[]<class T>(T value) requires(sizeof(T)>0) { return value; };
inline int use_lambda() { return constrained_lambda(1); }
''')
        report = self.report()
        profile = report["profiles"][0]
        names = {item["qualified_name"]: item for item in profile["functions"]}
        self.assertEqual(len([item for item in profile["functions"] if item["qualified_name"] == "constrained"]), 1)
        self.assertEqual(len(names["constrained"]["declarations"]), 2)
        clang, source = Clang(), SourceContext(self.root, (".",))
        with clang.parse(self.source, profile["translation_units"][0]["arguments"]) as tu:
            pending = [clang.getTranslationUnitCursor(tu.handle)]
            observed = {}
            while pending:
                cursor = pending.pop()
                name = clang.string(clang.getCursorSpelling(cursor))
                if name in {"ordinary", "returned_requirement", "constrained", "Owner<T>"}:
                    observed.setdefault(name, []).append(_constraint_key(clang, clang.getCanonicalCursor(cursor), source))
                pending.extend(clang.children(cursor))
            self.assertEqual(observed["ordinary"], [[]])
            self.assertEqual(observed["returned_requirement"], [[]])
            self.assertTrue(all(observed["constrained"]))
        self.assertIn("native_roles", profile["translation_units"][0])

    def test_constraint_bindings_skip_namespace_and_scan_class_only_when_needed(self):
        self.source.write_text('''
namespace outer::inner {
void first();
void second();
template<class, class> concept Fits = true;
template<class T, Fits<T> U> void constrained(T, U);
template<class T> struct Owner {
    void declared();
    int ordinary(int value) { return value; }
    template<Fits<T> U, Fits<U> V> void member(U, V);
};
}
''')
        clang, source = Clang(), SourceContext(self.root, (".",))
        with clang.parse(self.source, ["-std=c++23"]) as tu:
            functions = {clang.string(clang.getCursorSpelling(cursor)): clang.getCanonicalCursor(cursor)
                         for cursor, _ in function_cursors(clang, tu, source)}
            with patch.object(clang, "children", wraps=clang.children) as children:
                keys = {name: _constraint_key(clang, cursor, source) for name, cursor in functions.items()}
            self.assertEqual(keys["first"], [])
            self.assertEqual(keys["second"], [])
            self.assertEqual(keys["declared"], [])
            self.assertEqual(keys["ordinary"], [])
            self.assertIn("$B0", keys["constrained"][0]["tokens"])
            self.assertIn("$C0.0", keys["member"][0]["tokens"])
            self.assertIn("$B0", keys["member"][1]["tokens"])
            visited = [clang.kind(call.args[0]) for call in children.call_args_list]
            self.assertNotIn("Namespace", visited)
            self.assertEqual(visited.count("ClassTemplate"), 1)

    def test_actual_std_contains_return_type_and_shared_ptr_initializer_are_not_constraints(self):
        self.source.write_text('''
#include <unordered_map>
#include <memory>
#include <variant>
inline bool contains(const std::unordered_map<int,int>& map) { return map.contains(1); }
inline std::shared_ptr<int> empty() { return {}; }
''')
        clang, source = Clang(), SourceContext(self.root, (".",))
        found = set()
        arguments = self.report()["profiles"][0]["translation_units"][0]["arguments"]
        with clang.parse(self.source, arguments) as tu:
            pending = [clang.getTranslationUnitCursor(tu.handle)]
            while pending:
                cursor = pending.pop()
                usr = clang.string(clang.getCursorUSR(cursor))
                if ((clang.kind(cursor) == "FunctionTemplate" and "@unordered_map@" in usr and "contains" in usr)
                        or (clang.kind(cursor) == "CXXConstructor" and "@shared_ptr@F@shared_ptr#" in usr)):
                    self.assertEqual(_constraint_key(clang, clang.getCanonicalCursor(cursor), source), [])
                    found.add(clang.kind(cursor))
                if (clang.kind(cursor) == "FunctionTemplate" and "@variant" in usr
                        and clang.string(clang.getCursorSpelling(cursor)) == "operator=="):
                    self.assertTrue(_constraint_key(clang, clang.getCanonicalCursor(cursor), source))
                    found.add("variant-fold")
                pending.extend(clang.children(cursor))
        self.assertEqual(found, {"FunctionTemplate", "CXXConstructor", "variant-fold"})

    def test_contract_replay_requires_exact_native_role_receipts(self):
        self.source.write_text("template<class T> requires(sizeof(T)>0) T identity(T value) { return value; }\n")
        report = self.report()
        scaffold(report)
        self.assertEqual(lint(report)["status"], "passed")
        for alter in (lambda value: value["toolchain"].pop("native_role_backend"),
                      lambda value: value["toolchain"]["native_role_backend"]["executable"].update(sha256="0" * 64),
                      lambda value: value["profiles"][0]["translation_units"][0].pop("native_roles"),
                      lambda value: value["profiles"][0]["translation_units"][0]["native_roles"].update(facts_fingerprint="0" * 64)):
            changed = copy.deepcopy(report)
            alter(changed)
            self.assertEqual(lint(changed)["status"], "failed")
        with patch.object(native_roles, "QUERIES", (*native_roles.QUERIES, "set output diag")):
            self.assertEqual(lint(report)["status"], "failed")
            changed = self.report()
            self.assertNotEqual(report["profiles"][0]["input_fingerprint"], changed["profiles"][0]["input_fingerprint"])
            self.assertEqual(report["profiles"][0]["functions"][0]["id"], changed["profiles"][0]["functions"][0]["id"])
        helper = Path(native_roles.__file__).with_name("native_replay.py")
        original = Path.read_bytes
        def changed_bytes(path):
            content = original(path)
            return content + b"\n# helper identity mutation\n" if path == helper else content
        with patch.object(Path, "read_bytes", changed_bytes):
            self.assertEqual(lint(report)["status"], "failed")
            changed = self.report()
            self.assertNotEqual(report["profiles"][0]["input_fingerprint"], changed["profiles"][0]["input_fingerprint"])
            self.assertEqual(report["profiles"][0]["functions"][0]["id"], changed["profiles"][0]["functions"][0]["id"])

    def test_original_warnings_require_exact_closed_driver_and_query_diagnostics(self):
        self.source.write_text('''
#define DEPRECATED __attribute__((deprecated("use current instead")))
DEPRECATED inline int old_api() { return 1; }
template<class T> requires(sizeof(T)>0) int use(T) { return old_api(); }
''')
        report = self.report()
        command = report["profiles"][0]["translation_units"][0]
        diagnostics = command["native_roles"]["compilation_diagnostics"]
        self.assertTrue(any(": warning: " in line for line in diagnostics))
        self.assertTrue(any("expanded from macro 'DEPRECATED'" in line for line in diagnostics))
        scaffold(report)
        self.assertEqual(lint(report)["status"], "passed")
        database = json.loads(self.database.read_text())
        database[0]["arguments"].insert(1, "-Wno-deprecated-declarations")
        self.database.write_text(json.dumps(database))
        suppressed = self.report()
        self.assertEqual([item["id"] for item in report["profiles"][0]["functions"]],
                         [item["id"] for item in suppressed["profiles"][0]["functions"]])
        self.assertEqual(command["native_roles"]["facts_fingerprint"],
                         suppressed["profiles"][0]["translation_units"][0]["native_roles"]["facts_fingerprint"])
        run = native_roles.replay._run
        mutations = (
            lambda text: text.replace(": warning: ", ": error: "),
            lambda text: text.replace("explicitly marked deprecated", "different note"),
            lambda text: text + "unknown transport output\n",
            lambda text: "",
            lambda text: text + diagnostics[0] + "\n",
            lambda text: text.replace(str(self.source), "/unfrozen.cc"),
        )
        clang, source = Clang(), SourceContext(self.root, (".",))
        with clang.parse(self.source, command["arguments"]) as tu:
            for mutate in mutations:
                def changed(arguments, **options):
                    output, diagnostic = run(arguments, **options)
                    if options.get("phase") == "native associated-role query":
                        diagnostic = mutate(diagnostic)
                    return output, diagnostic
                with self.subTest(mutation=mutate), patch.object(native_roles.replay, "_run", changed):
                    with self.assertRaises(native_roles.NativeRoleError):
                        native_roles.capture(clang, tu, source)

    def test_transport_rejects_truncation_and_missing_native_owners(self):
        with self.assertRaises(native_roles.NativeReplayError) as rejected:
            native_roles.replay._run([sys.executable, "-c", "import time; time.sleep(10)"], directory=self.root,
                                     timeout=0.02, limit=1024, phase="native role diagnostic fixture")
        self.assertIn("native role diagnostic fixture exceeded its execution bound", str(rejected.exception))
        self.assertIn("limit=0.02s", str(rejected.exception))
        self.assertIn("executable=" + Path(sys.executable).name, str(rejected.exception))
        self.source.write_text("template<class T> requires(sizeof(T)>0) int f(T) { return 0; }\n")
        clang, source = Clang(), SourceContext(self.root, (".",))
        run = native_roles.replay._run
        captured = []
        def observe(arguments, **options):
            result = run(arguments, **options)
            if arguments[0].endswith("clang-query") and "-c" in arguments:
                captured.append(result[0].decode())
            return result
        with clang.parse(self.source, ["-std=c++23"]) as tu, patch.object(native_roles.replay, "_run", observe):
            facts = native_roles.capture(clang, tu, source)
            self.assertTrue(facts.roots)
        self.assertEqual(len(captured), 1)
        for malformed in (captured[0][:-10], captured[0].replace('"owner-functiontemplate" binds here', '"unexpected" binds here', 1)):
            with self.assertRaises(native_roles.NativeRoleError):
                native_roles.parse_transport(malformed)
        sections = native_roles._sections(captured[0])
        sections[1].append(sections[1][0])
        sections[3].append(sections[3][0])
        duplicate = "\n".join("\n".join(
            [*(f"Match #{index + 1}:\n" + "\n".join(record) for index, record in enumerate(records)),
             f"{len(records)} matches."]) for records in sections)
        ambiguous = native_roles.RoleFacts(native_roles.parse_transport(duplicate), source)
        with clang.parse(self.source, ["-std=c++23"]) as tu:
            owner = next(cursor for cursor in clang.children(clang.getTranslationUnitCursor(tu.handle))
                         if clang.kind(cursor) == "FunctionTemplate")
            children = [child for child in clang.children(owner) if clang.isExpression(child.kind)]
            with self.assertRaisesRegex(native_roles.NativeRoleError, "ambiguous source roots"):
                ambiguous.for_cursor(clang, owner, children)

    def test_driver_only_availability_bytes_and_aliases_invalidate_replay(self):
        target = self.root / "target.hh"
        target.write_text("// available, never included\n")
        probe = self.root / "available.hh"
        probe.symlink_to(target)
        self.source.write_text('''
#if __has_include("available.hh")
template<class T> requires(sizeof(T)>0) int available(T) { return 1; }
#else
template<class T> requires(sizeof(T)>0) int unavailable(T) { return 0; }
#endif
''')
        before = self.report()
        command = before["profiles"][0]["translation_units"][0]
        self.assertNotIn("target.hh", {item["path"] for item in command["dependencies"]})
        self.assertEqual({item["path"] for item in command["native_roles"]["driver_only_dependencies"]}, {"target.hh"})
        scaffold(before)
        self.assertEqual(lint(before)["status"], "passed")
        target.write_text("// different available bytes, still never included\n")
        self.assertEqual(lint(before)["status"], "failed")
        after = self.report()
        old, new = before["profiles"][0]["functions"][0], after["profiles"][0]["functions"][0]
        self.assertEqual(old["id"], new["id"])
        self.assertEqual(old["source_fingerprint"], new["source_fingerprint"])
        self.assertNotEqual(old["dependency_fingerprint"], new["dependency_fingerprint"])
        other = self.root / "other.hh"
        other.write_bytes(target.read_bytes())
        probe.unlink()
        probe.symlink_to(other)
        self.assertEqual(lint(after)["status"], "failed")
        aliased = self.report()
        self.assertEqual({item["path"] for item in aliased["profiles"][0]["translation_units"][0]["native_roles"]["driver_only_dependencies"]}, {"other.hh"})
        probe.unlink()
        self.assertEqual(lint(aliased)["status"], "failed")
        absent = self.report()
        self.assertEqual(absent["profiles"][0]["functions"][0]["qualified_name"], "unavailable")

    def test_native_flattened_variable_template_constraints_keep_bound_argument_order(self):
        self.source.write_text('''
template<class T> inline constexpr bool allowed = sizeof(T)>0;
template<class T, class U> inline constexpr bool paired = sizeof(T)>sizeof(U);
template<class T> struct Owner { int n; Owner() requires allowed<T> :n(1) {} };
#define DECL(A,B) template<class A,class B> int ordered(A,B) requires paired<A,B>;
DECL(T,U)
#undef DECL
template<class V,class W> int ordered(V,W) requires paired<V,W> { return 1; }
template<class T,class U> int ordered(T,U) requires paired<U,T> { return 2; }
''')
        before = self.report()
        entries = [entry for entry in before["profiles"][0]["functions"] if entry["qualified_name"] == "ordered"]
        self.assertEqual(len(entries), 2)
        self.assertEqual(sorted(len(entry["declarations"]) for entry in entries), [1, 2])
        self.assertEqual(len({entry["id"] for entry in entries}), 2)
        self.source.write_text(self.source.read_text().replace(":n(1)", ":n(2)")
                               .replace("class V,class W", "class X,class Y")
                               .replace("ordered(V,W) requires paired<V,W>", "ordered(X,Y) requires paired<X,Y>"))
        after = self.report()
        self.assertEqual({entry["id"] for entry in before["profiles"][0]["functions"]},
                         {entry["id"] for entry in after["profiles"][0]["functions"]})

    def test_repeated_include_contexts_are_never_merged_by_physical_anchor(self):
        (self.root / "include").mkdir()
        (self.root / "src").mkdir()
        (self.root / "include/repeated.hh").write_text('''
struct OWNER { template<class T> requires(sizeof(T)>0) int member(T) { return 1; } };
''')
        self.source.write_text('''
#define OWNER First
#include "include/repeated.hh"
#undef OWNER
#define OWNER Second
#include "include/repeated.hh"
#undef OWNER
#include "src/bridge.hh"
''')
        (self.root / "src/bridge.hh").write_text("template<class T> requires(sizeof(T)>0) T bridge(T value) { return value; }\n")
        # Unjoined external/native context ambiguity is retained as metadata,
        # rather than used as a global source-location uniqueness assumption.
        bounded = self.report(include_prefixes=("src",), parse_excluded_translation_units=True)
        self.assertEqual([entry["qualified_name"] for entry in bounded["profiles"][0]["functions"]], ["bridge"])
        whole = inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                          ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        self.assertEqual(whole["profiles"][0]["status"], "unsupported")
        self.assertIn("source owner is ambiguous", whole["profiles"][0]["reason"])
        self.assertFalse(whole["profiles"][0]["functions"])

    def test_out_of_line_implicit_members_resolve_to_native_source_definitions(self):
        self.source.write_text('''
template<class T> struct Value {};
template<class T> struct Factory {
    Value<T> make() noexcept;
    template<class U> requires(sizeof(U)>0) Value<T> convert(U) noexcept;
};
template<class T> inline Value<T> Factory<T>::make() noexcept { return {}; }
template<class T> template<class U> requires(sizeof(U)>0)
inline Value<T> Factory<T>::convert(U) noexcept { return {}; }
inline void observe() { Factory<void> value; value.make(); value.convert(1); }
''')
        report = self.report()
        entries = report["profiles"][0]["functions"]
        source_ids = {entry["id"] for entry in entries if entry["qualified_name"] in {"Factory::make", "Factory::convert"}}
        self.assertEqual(len(source_ids), 2)
        observe = next(entry for entry in entries if entry["qualified_name"] == "observe")
        references = {entry["id"] for entry in observe["references"]}
        self.assertTrue(source_ids <= references)
        self.assertFalse(any("Factory<void>" in entry["qualified_name"] for entry in entries))

    def test_native_embed_guard_covers_empty_macro_spliced_and_inactive_directives(self):
        embedded = self.root / "payload.bin"
        embedded.write_bytes(b"\x01")
        forms = ["#embed \"payload.bin\"", "%:embed \"payload.bin\"",
                 "#define RESOURCE \"payload.bin\"\n#embed RESOURCE",
                 "#em" + "\\\n" + "bed \"payload.bin\""]
        for directive in forms:
            with self.subTest(directive=directive):
                self.source.write_text("unsigned char bytes[]={\n" + directive + "\n};\n")
                report = inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                                   ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
                self.assertEqual(report["profiles"][0]["status"], "unsupported")
                self.assertIn("#embed", report["profiles"][0]["reason"])
        embedded.write_bytes(b"")
        self.source.write_text('unsigned char bytes[]={\n#embed "payload.bin" if_empty(0)\n};\n')
        report = inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                           ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        self.assertEqual(report["profiles"][0]["status"], "unsupported")
        self.assertIn("#embed", report["profiles"][0]["reason"])
        self.source.write_text('#if 0\n#embed "absent.bin"\n#endif\nint ordinary(){return 1;}\n')
        report = inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                           ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        self.assertEqual(report["profiles"][0]["status"], "unsupported")
        self.assertIn("inactive directives also unsupported", report["profiles"][0]["reason"])
        self.source.write_text('#define STRINGIFY(embed) #embed\nconst char *text=STRINGIFY(value);\nint ordinary(){return 1;}\n')
        report = self.report()
        guard = report["profiles"][0]["translation_units"][0]["native_roles"]["semantic_read_guard"]
        self.assertEqual(len(guard["non_directive_candidates"]), 1)
        # A comment cannot forge a non-directive record for a real #embed.
        self.source.write_text("/*\nhash '#'\t\tLoc=<" + str(self.source) + ":5:1>\n*/\nunsigned char bytes[]={\n"
                               '#embed "payload.bin" if_empty(0)\n};\n')
        report = inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                           ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])
        self.assertEqual(report["profiles"][0]["status"], "unsupported")
        self.assertIn("ambiguous #embed ownership", report["profiles"][0]["reason"])

    def test_embed_bytes_changed_after_original_parse_cannot_be_accepted(self):
        embedded = self.root / "payload.bin"
        self.source.write_text('unsigned char bytes[]={\n#embed "payload.bin" if_empty(0)\n};\nint ordinary(){return bytes[0];}\n')
        clang, source = Clang(), SourceContext(self.root, (".",))
        for before, after in ((b"\x01", b""), (b"", b"\x02")):
            with self.subTest(before=before, after=after):
                embedded.write_bytes(before)
                with clang.parse(self.source, ["-std=c++26"]) as tu:
                    self.assertFalse(any(Path(path).name == "payload.bin" for path in tu.includes()))
                    embedded.write_bytes(after)
                    with self.assertRaisesRegex(native_roles.NativeRoleError, "unsupported native #embed"):
                        native_roles.capture(clang, tu, source)

    def test_has_embed_semantic_uses_are_rejected_and_size_branches_remain_bound(self):
        embedded = self.root / "payload.bin"
        embedded.write_bytes(b"\x01")
        self.source.write_text('constexpr int available=__has_embed("payload.bin");\n'
                               'int bytes[__has_embed("payload.bin")];\n'
                               'int ordinary(){return __has_embed("payload.bin");}\n')
        rejected = inventory(self.root, self.database, ENVIRONMENT / "profiles.json", ENVIRONMENT / "toolchain.lock.json")
        self.assertEqual(len(rejected["profiles"]), 6)
        for profile in rejected["profiles"]:
            self.assertEqual(profile["status"], "unsupported")
            diagnostics = profile["translation_units"][0]["diagnostics"]
            self.assertTrue(any("must be used within a preprocessing directive" in item["message"] for item in diagnostics))
        self.source.write_text('#if __has_embed("payload.bin") == __STDC_EMBED_EMPTY__\n'
                               'int ordinary(){return 2;}\n#else\nint ordinary(){return 1;}\n#endif\n')
        clang, source = Clang(), SourceContext(self.root, (".",))
        for before, after in ((b"", b"\x01"), (b"\x01", b"")):
            with self.subTest(before=before, after=after):
                embedded.write_bytes(before)
                with clang.parse(self.source, ["-std=c++26"]) as tu:
                    self.assertFalse(any(Path(path).name == "payload.bin" for path in tu.includes()))
                    embedded.write_bytes(after)
                    with self.assertRaisesRegex(native_roles.NativeReplayError, "preprocessing branches"):
                        native_roles.capture(clang, tu, source)
