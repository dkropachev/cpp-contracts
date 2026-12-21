"""Real macro declaration joins retain exact identities and full evidence."""

import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.contracts import lint, scaffold
from cpp_contracts.inventory import inventory, native_roles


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

    def test_nested_generated_declarations_batch_and_fresh_full_report_equality(self):
        self.header.write_text(PREFIX + 'namespace first { WRAP(item) }\nnamespace second { WRAP(item) }\n')
        transactions = []
        original = native_roles.replay._run
        def observed(command, **options):
            if command[0].endswith("clang-query") and any(argument.startswith("match ") for argument in command):
                transactions.append("macro-intermediate-owners-v1" if any('.bind("macro-owner")' in argument
                                                                         for argument in command) else "associated-roles-v1")
            return original(command, **options)
        with patch.object(native_roles.replay, "_run", observed):
            before = self.successful()
        self.assertEqual(transactions.count("macro-intermediate-owners-v1"), 1)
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
        # Reduce the batch size to exercise several transactions without a
        # large synthetic library or a higher execution/output limit.
        with patch.dict(native_roles.MACRO_OWNER_TRANSPORT, batch_size=2):
            report = self.successful()
            self.assertEqual(report, self.successful())
        roles = report["profiles"][0]["translation_units"][0]["native_roles"]
        evidence = roles["macro_owner_evidence"]
        self.assertEqual(len(evidence), 4)
        self.assertEqual(sum(len(item["receipt"]["transport"]["queries"]) - 3 for item in evidence), 8)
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
        for mutation in (lambda raw: raw + b"unknown metadata\n", lambda raw: raw.rsplit(b"match.", 1)[0]):
            def changed(command, **options):
                output, diagnostic = original(command, **options)
                if any('.bind("macro-owner")' in argument for argument in command):
                    output = mutation(output)
                return output, diagnostic
            with patch.object(native_roles.replay, "_run", changed):
                profile = self.report()["profiles"][0]
            self.assertEqual(profile["status"], "unsupported", profile.get("reason"))
            self.assertFalse(profile["functions"])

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
