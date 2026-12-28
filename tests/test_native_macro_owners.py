"""Real macro declaration joins retain exact identities and full evidence."""

import copy
import json
import re
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.inventory import inventory, native_roles, SourceContext
from cpp_contracts.inventory.clang import Clang


ENVIRONMENT = Path(__file__).parents[1] / "environment"
PREFIX = '''#pragma once
struct Data {};
#define LEAF(ATTR, NAME) ATTR Data* NAME(Data*);
#define FOUR(ATTR, NAME) LEAF(ATTR, read_##NAME) LEAF(ATTR, write_##NAME) LEAF(ATTR, extra_##NAME) LEAF(ATTR, last_##NAME)
#define WRAP(NAME) FOUR(extern, NAME)
'''


class NativeMacroOwnerTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / "include").mkdir()
        (self.root / "src").mkdir()
        self.header = self.root / "include/api.hh"
        self.source = self.root / "src/cases.cc"
        self.source.write_text('#include "api.hh"\n')
        self.database = self.root / "compile_commands.json"
        self.database.write_text(json.dumps([{"directory": str(self.root), "file": "src/cases.cc",
                                             "arguments": ["clang++", "-Iinclude", "-c", "src/cases.cc"]}]))

    def report(self):
        return inventory(self.root, self.database, ENVIRONMENT / "profiles.json",
                         ENVIRONMENT / "toolchain.lock.json", selected_profiles=["c++23-dev"])

    def successful(self):
        report = self.report()
        self.assertEqual(report["profiles"][0]["status"], "inventoried", report["profiles"][0].get("reason"))
        return report

    def test_empty_intermediate_index_resolves_each_file_once_per_scan(self):
        self.header.write_text('namespace api { void first(); template<class T> T second(T); }\n')
        self.source.write_text('#include "api.hh"\nextern "C" { void third(); }\n')
        clang, source = Clang(), SourceContext(self.root, (".",))
        with clang.parse(self.source, ["-std=c++23", "-I" + str(self.header.parent)]) as tu:
            facts = native_roles.capture(clang, tu, source)
            self.assertFalse(facts.intermediate_owners)
            self.assertTrue(facts.owners)
            self.assertNotIn("macro_owner_evidence", tu.native_role_receipt)
            before = facts.normalized()
            for _ in range(2):
                with patch.object(clang, "file_name", wraps=clang.file_name) as file_name:
                    evidence = facts.bind_macro_owners(clang, tu, timeout=20, max_bytes=1 << 20)
                self.assertEqual(file_name.call_count, 2)
                self.assertEqual(evidence, [])
                self.assertEqual(facts.macro_query_plan, native_roles._macro_query_plan([]))
                self.assertEqual(facts.normalized(), before)

    def test_empty_intermediate_index_still_checks_spelling_in_frozen_buffer(self):
        self.source.write_text("#define DECL(X) X void foo();\nDECL(extern)\n")
        clang, source = Clang(), SourceContext(self.root, (".",))
        # The expansion starts in column 1, but the spelling starts in column 6.
        facts = native_roles.RoleFacts({"owners": [], "roots": [], "parts": []}, source,
                                       buffers={str(self.source): b"\nDECL"})
        with clang.parse(self.source, ["-std=c++23"]) as tu:
            with self.assertRaisesRegex(native_roles.NativeRoleError, "outside the frozen parsed buffers"):
                facts.bind_macro_owners(clang, tu, timeout=20, max_bytes=1 << 20)

    def test_nested_generated_declarations_batch_and_fresh_full_report_equality(self):
        self.header.write_text(PREFIX + 'namespace first { WRAP(item) }\nnamespace second { WRAP(item) }\n')
        transactions = []
        original = native_roles.replay._run
        def observed(command, **options):
            if command[0].endswith("clang-query") and any(argument.startswith("match ") for argument in command):
                transactions.append("macro-intermediate-owners-v2" if any('.bind("macro-owner-' in argument
                                                                         for argument in command) else "associated-roles-v1")
            return original(command, **options)
        with patch.object(native_roles.replay, "_run", observed):
            before = self.successful()
        self.assertEqual(transactions.count("macro-intermediate-owners-v2"), 1)
        self.assertEqual(transactions.count("associated-roles-v1"), 1)
        after = self.successful()
        self.assertEqual(before, after)
        functions = before["profiles"][0]["functions"]
        self.assertEqual(len(functions), 8)
        self.assertEqual(len({item["id"] for item in functions}), 8)
        self.assertTrue(all(item["classification"] == "declaration-only" for item in functions))
        roles = before["profiles"][0]["translation_units"][0]["native_roles"]
        self.assertEqual(len(roles["macro_owner_evidence"]), 1)
        for evidence in roles["macro_owner_evidence"]:
            native_roles._check_query_result({"raw_output": evidence["raw_output"].encode(), "receipt": evidence["receipt"]})
            self.assertNotIn("0x", evidence["raw_output"])
            self.assertNotIn("set output dump", evidence["receipt"]["transport"]["queries"])

    def test_typed_overloads_and_separate_namespace_occurrences_join_independently(self):
        self.header.write_text(PREFIX + '''
#define OVER(ATTR, TYPE) ATTR Data* overloaded(TYPE, Data*);
#define PAIR(ATTR) OVER(ATTR, int) OVER(ATTR, long)
#define OUTER_PAIR PAIR(extern)
namespace same { OUTER_PAIR WRAP(one) }
namespace same { WRAP(two) }
''')
        report = self.successful()
        entries = report["profiles"][0]["functions"]
        overloaded = [item for item in entries if item["qualified_name"] == "same::overloaded"]
        self.assertEqual(len(overloaded), 2)
        self.assertEqual(len({item["id"] for item in overloaded}), 2)
        self.assertEqual(len(entries), 10)

    def test_bounded_batch_boundary_retains_every_full_query_receipt(self):
        self.header.write_text(PREFIX + 'namespace first { WRAP(item) }\nnamespace second { WRAP(item) }\n')
        # Reduce byte caps to exercise several transactions without a large
        # synthetic library or a higher execution/output limit.
        with patch.dict(native_roles.MACRO_OWNER_TRANSPORT, command_chars=500, transaction_chars=650):
            report = self.successful()
            self.assertEqual(report, self.successful())
        roles = report["profiles"][0]["translation_units"][0]["native_roles"]
        evidence = roles["macro_owner_evidence"]
        self.assertGreater(len(evidence), 1)
        labels = [label for item in evidence for query in item["receipt"]["transport"]["queries"]
                  for label in re.findall(r'\.bind\("(macro-owner-[a-z]+)"\)', query)]
        self.assertEqual(len(labels), 8)
        self.assertEqual(len(set(labels)), 8)
        for item in evidence:
            native_roles._check_query_result({"raw_output": item["raw_output"].encode(), "receipt": item["receipt"]})

    def test_repeated_identical_declarations_and_constraint_different_templates_refuse(self):
        sources = [PREFIX + '''
#define TWICE(ATTR, NAME) LEAF(ATTR, NAME) LEAF(ATTR, NAME)
#define OUTER(NAME) TWICE(extern, NAME)
OUTER(repeated)
''', '''#pragma once
struct Data {};
#define CONSTRAINT(HEAD, N) HEAD requires(sizeof(T)>N) Data* constrained(T);
#define DIFFERENT(HEAD) CONSTRAINT(HEAD, 1) CONSTRAINT(HEAD, 2)
#define OUTER DIFFERENT(template<class T>)
OUTER
''']
        for source in sources:
            self.header.write_text(source)
            profile = self.report()["profiles"][0]
            with self.subTest(source=source):
                self.assertEqual(profile["status"], "unsupported", profile.get("reason"))
                self.assertRegex(profile["reason"], "ambiguous|disagree|unique")
                self.assertFalse(profile["functions"])

    def test_unknown_and_truncated_batched_transport_refuse(self):
        self.header.write_text(PREFIX + 'WRAP(item)\n')
        original = native_roles.replay._run
        for mutation in (lambda raw: raw + b"unknown metadata\n", lambda raw: re.sub(rb"(?m)^\d+ matches?\.\n?", b"", raw)):
            def changed(command, **options):
                output, diagnostic = original(command, **options)
                if any('.bind("macro-owner-' in argument for argument in command):
                    output = mutation(output)
                return output, diagnostic
            with patch.object(native_roles.replay, "_run", changed):
                profile = self.report()["profiles"][0]
            self.assertEqual(profile["status"], "unsupported", profile.get("reason"))
            self.assertFalse(profile["functions"])

    def _overlapping_native_fixture(self, command_chars):
        self.source.write_text("int overloaded(int); int overloaded(long);\nint repeated(int); int repeated(int);\n")
        broad = 'functionDecl(hasName("::overloaded")).bind("macro-owner")'
        typed = 'functionDecl(hasName("::overloaded"),hasType(asString("int (int)"))).bind("macro-owner")'
        repeated = 'functionDecl(hasName("::repeated")).bind("macro-owner")'
        missing = 'functionDecl(hasName("::absent")).bind("macro-owner")'
        with patch.dict(native_roles.MACRO_OWNER_TRANSPORT, command_chars=command_chars):
            plan = native_roles._macro_query_plan(sorted([broad, typed, repeated, missing]))
        self.assertEqual(plan["selector_count"], 4)
        self.assertEqual(plan["transaction_count"], 1)
        clang, context = Clang(), SourceContext(self.root, (".",))
        with clang.parse(self.source, ["-std=c++23"]) as tu:
            result = native_roles.capture_query(clang, tu, context, queries=tuple(plan["transactions"][0]["queries"]),
                                                transport_id="packed-owner-fixture-v1", timeout=20)
        native_roles._check_query_result(result)
        labels = {item["matcher"]: item["label"] for item in plan["selectors"]}
        records = native_roles._macro_records(result["raw_output"].decode(), plan["groups"])
        return plan, result, records, labels, (broad, typed, repeated, missing)

    def test_actual_packed_discriminators_keep_overlapping_and_repeated_native_matches(self):
        plan, result, records, labels, selectors = self._overlapping_native_fixture(65536)
        broad, typed, repeated, missing = selectors
        self.assertEqual(plan["command_count"], 1)
        self.assertIn("eachOf(", plan["groups"][0]["query"])
        self.assertEqual(len(plan["groups"][0]["labels"]), 4)
        self.assertEqual([len(records[labels[x]]) for x in (broad, typed, repeated, missing)], [2, 1, 2, 0])
        self.assertIn(records[labels[typed]][0], records[labels[broad]])
        self.assertEqual(len(records[labels[repeated]]), 2)  # Never deduplicate source anchors.

    def test_actual_separate_commands_reject_cross_section_discriminators(self):
        plan, result, records, labels, selectors = self._overlapping_native_fixture(130)
        broad, typed, repeated, missing = selectors
        self.assertEqual(plan["command_count"], 4)
        self.assertEqual([len(records[labels[x]]) for x in (broad, typed, repeated, missing)], [2, 1, 2, 0])
        self.assertIn(records[labels[typed]][0], records[labels[broad]])
        self.assertEqual(len(records[labels[repeated]]), 2)  # Never deduplicate source anchors.
        raw = result["raw_output"].decode()
        for mutated in (raw.replace('"' + labels[broad] + '" binds', '"macro-owner-unknown" binds', 1),
                        raw.replace('"' + labels[broad] + '" binds', '"' + labels[typed] + '" binds', 1),
                        raw.replace('"' + labels[broad] + '" binds here', '"' + labels[broad] + '" binds here\nnote: "' + labels[typed] + '" binds here', 1)):
            with self.assertRaises(native_roles.NativeRoleError):
                native_roles._macro_records(mutated, plan["groups"])

    def test_complete_static_plan_exists_before_supplements_and_enforces_caps(self):
        self.header.write_text(PREFIX + 'namespace first { WRAP(item) }\nnamespace second { WRAP(item) }\n')
        original, plans = native_roles._macro_query_plan, []
        def planned(matchers):
            result = original(matchers)
            plans.append(result)
            return result
        run = native_roles.replay._run
        def observed(command, **options):
            if any('.bind("macro-owner-' in argument for argument in command):
                self.assertTrue(plans, "native supplement started before full plan census")
                self.assertEqual(plans[-1]["selector_count"], 8)
                self.assertEqual(plans[-1]["transaction_count"], 1)
            return run(command, **options)
        with patch.object(native_roles, "_macro_query_plan", planned), patch.object(native_roles.replay, "_run", observed):
            self.successful()
        self.assertEqual(len(plans), 1)
        plan = plans[0]
        self.assertEqual(plan["fingerprint"], native_roles._digest({k:v for k,v in plan.items() if k != "fingerprint"}))
        labels = [item["label"] for item in plan["selectors"]]
        self.assertEqual(labels, [label for group in plan["groups"] for label in group["labels"]])
        self.assertEqual(plan, original([item["matcher"] for item in plan["selectors"]]))
        for change in ({"command_chars": 30}, {"transaction_chars": 60}, {"transaction_commands": 3}, {"maximum_owners": 1}, {"command_chars": 65537}):
            with self.subTest(change=change), patch.dict(native_roles.MACRO_OWNER_TRANSPORT, change):
                with self.assertRaises(native_roles.NativeRoleError):
                    original([item["matcher"] for item in plan["selectors"]])
        with self.assertRaises(native_roles.NativeRoleError):
            original([plan["selectors"][0]["matcher"]] * 2)

    def test_contract_replay_requires_full_macro_receipts_and_fresh_headers(self):
        self.header.write_text(PREFIX + 'WRAP(item)\n')
        report = self.successful()
        scaffold(report)
        self.assertEqual(lint(report)["status"], "passed")
        for field in ("raw", "query", "context", "backend"):
            altered = copy.deepcopy(report)
            evidence = altered["profiles"][0]["translation_units"][0]["native_roles"]["macro_owner_evidence"][0]
            if field == "raw":
                evidence["raw_output"] += "unknown metadata\n"
            elif field == "query":
                evidence["receipt"]["transport"]["queries"][-1] += "different selector"
            elif field == "context":
                evidence["receipt"]["arguments"].append("-DDIFFERENT_CONTEXT")
            else:
                evidence["receipt"]["backend_fingerprint"] = "0" * 64
            with self.subTest(field=field):
                self.assertEqual(lint(altered)["status"], "failed")
        self.header.write_text(self.header.read_text() + "// dependency bytes changed\n")
        self.assertEqual(lint(report)["status"], "failed")

    def test_availability_change_between_role_transactions_refuses(self):
        target = self.root / "include/available.hh"
        target.write_text("// originally available, never included\n")
        self.header.write_text(PREFIX + '#if __has_include("available.hh")\nWRAP(item)\n#endif\n')
        original = native_roles.RoleFacts.bind_macro_owners
        def changed(facts, *arguments, **options):
            target.write_text("// changed between the guarded role transactions\n")
            return original(facts, *arguments, **options)
        with patch.object(native_roles.RoleFacts, "bind_macro_owners", changed):
            profile = self.report()["profiles"][0]
        if profile["status"] == "inventoried":
            roles = profile["translation_units"][0]["native_roles"]
            print("UNEXPECTED CROSS-CONTEXT AVAILABILITY", json.dumps({
                "base": roles["driver_only_dependencies"],
                "supplement": roles["macro_owner_evidence"][0]["receipt"]["driver_only_dependencies"]}))
        self.assertEqual(profile["status"], "unsupported", profile.get("reason"))
        self.assertIn("original role context", profile["reason"])


if __name__ == "__main__":
    unittest.main()
