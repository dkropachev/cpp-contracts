"""Private replay reuse verifies bytes and context independently of TU lifetime."""

from contextlib import contextmanager
import ctypes as C
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

from cpp_contracts.inventory import SourceContext, native_roles
from cpp_contracts.inventory.clang import Clang


QUERIES = ("set bind-root false", "set traversal AsIs", "set output diag",
           'match functionDecl(hasName("selected")).bind("callee")')


class AvailabilityTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.source = SourceContext(self.root, (".",))
        self.buffers = {str(self.root / "source.cc"): b"//"}
        self.probe = self.root / "probe.hh"

    def test_parsed_bytes_are_counted_once_only_when_needed(self):
        class Buffers(dict):
            scans = 0

            def values(self):
                self.scans += 1
                return super().values()

        buffers = Buffers(self.buffers)
        paths = ["source.cc"]
        self.assertEqual(native_roles._read_availability(self.source, paths, buffers, 2), {})
        self.assertEqual(buffers.scans, 0)
        self.probe.write_bytes(b"abc")
        (self.root / "alias.hh").symlink_to(self.probe)
        paths.extend(["probe.hh", "alias.hh", "probe.hh"])
        result = native_roles._read_availability(self.source, paths, buffers, 8)
        self.assertEqual(list(result.items()), [("probe.hh", b"abc"), ("alias.hh", b"abc")])
        self.assertEqual(buffers.scans, 1)
        with self.assertRaisesRegex(native_roles.NativeRoleError, "availability files exceed the frozen-buffer bound"):
            native_roles._read_availability(self.source, paths, buffers, 7)

    def test_duplicate_reads_replace_bytes_in_place_at_the_limit(self):
        def paths():
            self.probe.write_bytes(b"12345")
            yield "probe.hh"
            self.probe.write_bytes(b"")
            yield "probe.hh"
            (self.root / "other.hh").write_bytes(b"abc")
            yield "other.hh"
            self.probe.write_bytes(b"12")
            yield "probe.hh"

        result = native_roles._read_availability(self.source, paths(), self.buffers, 7)
        self.assertEqual(list(result.items()), [("probe.hh", b"12"), ("other.hh", b"abc")])

    def test_growing_duplicate_refuses_before_next_dependency(self):
        def paths():
            self.probe.write_bytes(b"12")
            yield "probe.hh"
            self.probe.write_bytes(b"123")
            yield "probe.hh"
            self.fail("read past the first overflowing dependency")

        with self.assertRaisesRegex(native_roles.NativeRoleError, "availability files exceed the frozen-buffer bound"):
            native_roles._read_availability(self.source, paths(), self.buffers, 4)


class NativeQuerySessionTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.path = self.root / "source.cc"
        self.path.write_text('int selected() { return 1; }\n')
        self.source, self.clang = SourceContext(self.root, (".",)), Clang()
        self.caller = {"module": __name__, "implementation": native_roles.file_identity(__file__)}

    def query(self, tu, session):
        return native_roles._capture_query(
            self.clang, tu, self.source, queries=QUERIES, transport_id="session-fixture-v1",
            timeout=20, max_bytes=128 * 1024 * 1024, caller=self.caller, session=session)

    def test_embed_guard_skips_only_impossible_buffers(self):
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            data = self.path.read_bytes()
            with patch.object(self.clang, "tokenize", wraps=self.clang.tokenize) as tokenize:
                self.assertEqual(self.clang.embed_candidates(tu, self.path, data), [])
                tokenize.assert_not_called()
            with self.assertRaisesRegex(RuntimeError, "differs from its parsed buffer"):
                self.clang.embed_candidates(tu, self.path, data.replace(b"1", b"2"))

        for marker in (b"embed", b"??/", b"\\u0065", b"\\U00000065", b"\\N{LATIN SMALL LETTER E}",
                       b"\\\\", b"\0", b"\xef\xbb\xbf"):
            with self.subTest(marker=marker):
                data = b"// " + marker + b"\n"
                self.path.write_bytes(data)
                with self.clang.parse(self.path, ["-std=c++23"]) as tu, \
                        patch.object(self.clang, "tokenize", wraps=self.clang.tokenize) as tokenize:
                    self.assertEqual(self.clang.embed_candidates(tu, self.path, data), [])
                    tokenize.assert_called_once()

    def test_embed_guard_keeps_inactive_spliced_directives(self):
        for split in range(1, len(b"embed")):
            with self.subTest(split=split):
                name = b"embed"[:split] + b"\\\n" + b"embed"[split:]
                data = b'#if 0\n%:' + name + b' "absent.bin"\n#endif\n'
                self.path.write_bytes(data)
                with self.clang.parse(self.path, ["-std=c++23"]) as tu:
                    candidate, = self.clang.embed_candidates(tu, self.path, data)
                    self.assertEqual(candidate["token_spelling"], "%:")
                    self.assertEqual(candidate["line"], 2)

    def test_preprocessing_resolves_each_filename_again_on_the_next_scan(self):
        header = self.root / "alias.hh"
        self.path.write_text('#include "alias.hh"\n')
        contents = '#define N 1\n#if 0\nint skipped;\n#endif\nint sum = N + N;\n'
        for name in ("first.hh", "second.hh"):
            (self.root / name).write_text(contents)
        header.symlink_to("first.hh")
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            for name in ("first.hh", "second.hh"):
                if name == "second.hh":
                    header.unlink()
                    header.symlink_to(name)
                with (patch.object(self.source, "path", wraps=self.source.path) as resolve,
                      patch.object(self.clang, "getFileName", wraps=self.clang.getFileName) as lookup):
                    record = native_roles.replay._preprocessing(self.clang, tu, self.source)
                locations = [item["location"] for item in record["macro_expansions"]]
                self.assertEqual([point["file"] for point in locations], [name, name])
                self.assertNotEqual(locations[0]["offset"], locations[1]["offset"])
                extent, = record["skipped_ranges"]
                self.assertEqual([extent[side]["file"] for side in ("begin", "end")], [name, name])
                lookup.assert_called_once()
                resolve.assert_called_once_with(str(header))

    def test_one_immutable_preparation_but_every_query_revalidates(self):
        phases, timings = [], []
        run, semantic, frozen = native_roles.replay._run, native_roles._semantic_read_guard, native_roles.replay.frozen_overlay
        snapshot, preprocessing = native_roles.replay._snapshot, native_roles.replay._preprocessing
        checks = []
        def timed(label, function):
            def measured(*arguments, **options):
                start = time.monotonic()
                try:
                    return function(*arguments, **options)
                finally:
                    checks.append((label, time.monotonic() - start))
            return measured
        def observed(command, **options):
            phases.append(options.get("phase"))
            return run(command, **options)
        def guard(*arguments, **options):
            start = time.monotonic()
            try:
                return semantic(*arguments, **options)
            finally:
                timings.append(("semantic-read-preparation", time.monotonic() - start))
        @contextmanager
        def overlay(*arguments, **options):
            start = time.monotonic()
            with frozen(*arguments, **options) as value:
                timings.append(("frozen-CAPI-preparation", time.monotonic() - start))
                yield value
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            with patch.object(native_roles.replay, "_run", observed), patch.object(native_roles, "_semantic_read_guard", guard), patch.object(native_roles.replay, "frozen_overlay", overlay), patch.object(native_roles.replay, "_snapshot", timed("snapshot", snapshot)), patch.object(native_roles.replay, "_preprocessing", timed("preprocessing", preprocessing)):
                with native_roles._QuerySession(self.clang, tu, self.source) as session:
                    first = self.query(tu, session)
                    second = self.query(tu, session)
                self.assertEqual(first, second)
                native_roles._check_query_result(first)
                native_roles._check_query_result(second)
                self.assertEqual(len(timings), 2)
        for phase in ("native role dependency discovery", "native role closed dependency replay", "native associated-role query"):
            self.assertEqual(phases.count(phase), 2, phase)
        self.assertEqual(sum(label == "snapshot" for label, _ in checks), 5)
        self.assertEqual(sum(label == "preprocessing" for label, _ in checks), 5)
        print("QUERY SESSION PREPARATION TIMINGS", timings, "PER-QUERY CHECKS", checks)

    def test_discovery_only_preprocesses_but_closed_replay_checks_the_full_tu(self):
        header = self.root / "included.hh"
        header.write_text('#pragma once\n[[deprecated("old")]] int old_api();\n')
        (self.root / "available.hh").write_text("// probe only\n")
        (self.root / "alias.hh").symlink_to("available.hh")
        self.path.write_text(
            '#include "included.hh"\n'
            '#if __has_include("alias.hh") && !__has_include("absent.hh")\n'
            'int selected() { return old_api(); }\n'
            '#endif\n')
        phases = {}
        run = native_roles.replay._run

        def observe(command, **options):
            result = run(command, **options)
            if "-MF" in command:
                deps = Path(command[command.index("-MF") + 1]).read_bytes()
                phases[options["phase"]] = command, deps
            return result

        with self.clang.parse(self.path, ["-std=c++23", "-Wall"]) as tu:
            with native_roles._QuerySession(self.clang, tu, self.source) as session, \
                    patch.object(native_roles.replay, "_run", observe):
                receipt = self.query(tu, session)["receipt"]
        discovery, paths = phases["native role dependency discovery"]
        closed, verified = phases["native role closed dependency replay"]
        self.assertIn("-M", discovery)
        self.assertNotIn("-fsyntax-only", discovery)
        self.assertIn("-fsyntax-only", closed)
        self.assertIn("-MD", closed)
        self.assertEqual(paths, verified)
        self.assertEqual([item["path"] for item in receipt["driver_only_dependencies"]], ["available.hh"])
        self.assertTrue(any("deprecated" in line for line in receipt["compilation_diagnostics"]))

    def test_dependency_only_discovery_cannot_mask_a_warning_promoted_to_error(self):
        self.path.write_text('#warning bad input\nint selected() { return 1; }\n')
        with self.clang.parse(self.path, ["-std=c++23", "-Werror"]) as tu:
            with native_roles._QuerySession(self.clang, tu, self.source) as session:
                with self.assertRaisesRegex(native_roles.NativeReplayError, "bad input"):
                    self.query(tu, session)

    def reparse(self, tu, contents=None):
        # Direct official CAPI test only: production exposes no reparse API and
        # its existing epoch token describes wrapper lifetime, not AST revision.
        class Unsaved(C.Structure):
            _fields_ = [("filename", C.c_char_p), ("contents", C.c_char_p), ("length", C.c_ulong)]
        function = self.clang.lib.clang_reparseTranslationUnit
        function.argtypes, function.restype = [C.c_void_p, C.c_uint, C.POINTER(Unsaved), C.c_uint], C.c_int
        if contents is None:
            result = function(tu.handle, 0, None, 0)
        else:
            files = (Unsaved * 1)(Unsaved(bytes(self.path), contents, len(contents)))
            result = function(tu.handle, 1, files, 0)
        self.assertEqual(result, 0)

    def test_actual_same_handle_reparse_verifies_buffers_not_epoch(self):
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            with native_roles._QuerySession(self.clang, tu, self.source) as session:
                before = self.query(tu, session)
                epoch, handle = session.epoch, tu.handle.value
                self.reparse(tu)
                after = self.query(tu, session)
                # Query receipts retain raw output independently of semantic
                # inputs; address-bearing transports need not repeat bytes.
                for result in (before, after):
                    native_roles._check_query_result(result)
                inputs = lambda result: {key: value for key, value in result["receipt"].items()
                                         if key not in {"raw_output_sha256", "fingerprint"}}
                self.assertEqual(inputs(before), inputs(after))
                self.reparse(tu, b'int selected() { return 200; }\n')
                self.assertEqual(tu.handle.value, handle)
                self.assertIs(self.clang._unit_epochs[handle], epoch)
                with self.assertRaisesRegex(native_roles.NativeRoleError, "original role context"):
                    self.query(tu, session)

    def test_reparse_changed_availability_then_restored_disk_refuses_live_pp(self):
        target = self.root / "available.hh"
        target.write_text("// available but never parsed\n")
        self.path.write_text('#if __has_include("available.hh")\n#define VALUE 1\n#else\n#define VALUE 2\n#endif\nint selected() { return VALUE; }\n')
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            with native_roles._QuerySession(self.clang, tu, self.source) as session:
                self.query(tu, session)
                original = {name: self.clang.file_contents(tu.handle, name) for name in tu.includes()}
                preprocessing = native_roles.replay._preprocessing(self.clang, tu, self.source)
                epoch, handle = session.epoch, tu.handle.value
                saved = target.read_bytes()
                target.unlink()
                self.reparse(tu)
                target.write_bytes(saved)
                self.assertEqual(tu.handle.value, handle)
                self.assertIs(self.clang._unit_epochs[handle], epoch)
                self.assertEqual(original, {name: self.clang.file_contents(tu.handle, name) for name in tu.includes()})
                current = native_roles.replay._preprocessing(self.clang, tu, self.source)
                self.assertNotEqual(preprocessing["skipped_ranges"], current["skipped_ranges"])
                with self.assertRaisesRegex(native_roles.NativeRoleError, "original role context"):
                    self.query(tu, session)

    def test_context_change_and_disposal_refuse_before_native_access(self):
        with self.clang.parse(self.path, ["-std=c++23"]) as tu:
            with native_roles._QuerySession(self.clang, tu, self.source) as session:
                self.query(tu, session)
                with self.clang.parse(self.path, ["-std=c++23"]) as other:
                    with self.assertRaisesRegex(native_roles.NativeRoleError, "original TU/context"):
                        self.query(other, session)
                original = tu.source_arguments
                tu.source_arguments += ("-DCHANGED",)
                with self.assertRaisesRegex(native_roles.NativeRoleError, "original TU/context"):
                    self.query(tu, session)
                tu.source_arguments = original
                tu.close()
                with self.clang.parse(self.path, ["-std=c++23"]) as replacement:
                    with self.assertRaisesRegex(native_roles.NativeRoleError, "original TU/context"):
                        self.query(replacement, session)

    def test_owned_overlay_bytes_and_configuration_tampering_refuse(self):
        for name in ("backing", "overlay", "missing-backing", "missing-overlay"):
            with self.subTest(name=name), self.clang.parse(self.path, ["-std=c++23"]) as tu:
                with native_roles._QuerySession(self.clang, tu, self.source) as session:
                    self.query(tu, session)
                    root, overlay, _ = session.overlay_state
                    target = overlay if "overlay" in name else next(root.glob("buffer-*"))
                    if name.startswith("missing-"):
                        target.unlink()
                    else:
                        target.chmod(0o600)
                        target.write_bytes(target.read_bytes() + b" \n")
                    with self.assertRaisesRegex(native_roles.NativeRoleError, "owned overlay/aliases changed"):
                        self.query(tu, session)

    def test_fresh_driver_only_probe_content_presence_and_alias_checks(self):
        for change in ("content", "removed", "added", "alias"):
            with self.subTest(change=change):
                target, alternate = self.root / "available.hh", self.root / "alternate.hh"
                target.unlink(missing_ok=True)
                alternate.write_text("// alternate bytes\n")
                if change != "added":
                    if change == "alias":
                        target.symlink_to(alternate)
                    else:
                        target.write_text("// available only, never included\n")
                self.path.write_text('#if __has_include("available.hh")\n#define FOUND 1\n#endif\nint selected() { return 1; }\n')
                with self.clang.parse(self.path, ["-std=c++23"]) as tu:
                    with native_roles._QuerySession(self.clang, tu, self.source) as session:
                        self.query(tu, session)
                        if change == "removed":
                            target.unlink()
                        elif change == "alias":
                            other = self.root / "other.hh"
                            other.write_text("// other bytes\n")
                            target.unlink()
                            target.symlink_to(other)
                        else:
                            target.write_text("// changed actual probe bytes\n")
                        with self.assertRaises(native_roles.NativeRoleError):
                            self.query(tu, session)
                        if change == "alias":
                            # Cleanup must also validate aliases; restore the
                            # fixture only after the query has refused it.
                            target.unlink()
                            target.symlink_to(alternate)


if __name__ == "__main__":
    unittest.main()
