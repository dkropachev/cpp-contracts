"""Resolve Cargo features and keep alias certificates independent of the request text."""

from collections import Counter
from copy import deepcopy
import gzip
import json
import os
import subprocess
import unittest
from unittest.mock import patch

from cpp_contracts.rust_frontend.features import (
    PINNED_NIGHTLY, _count, _normalize_package_id, check_artifacts, feature_requests, feature_space, probe_features,
)
from cpp_contracts.verification.feature_partition import (
    _partition_counts, feature_aliases, projected_units, resolve_feature_partition, validate_feature_partition,
)
from cpp_contracts.verification.features import (
    _claim_identity, _selection, validate_feature_matrix, verify_feature_matrix,
)
from tests.test_rust_exits import Fixture, LOCK, TOOLS

PACKAGES = ["exits", "dep"]
EXTENSIONS = ["exits/unstable"]
LAWS = {"exits::increment": {"requires": "arg1 < 255", "ensures": "result == arg1 + 1", "witness": [254]}}
BASE = (False, [])
DEFAULT = (True, [])
ALIAS = (False, ["exits/default", "exits/extras", "dep/fancy"])


class FeatureWorkspace(Fixture):
    def setUp(self):
        super().setUp()
        with self.manifest.open("a") as stream:
            stream.write("""
[workspace]
members = ["dep"]
resolver = "2"
[dependencies]
alias = {path="dep", package="dep"}
[features]
default=["extras"]
extras=["alias/fancy"]
fast=["extras"]
strict=[]
unstable=[]
""")
        dep = self.root / "dep"
        (dep / "src").mkdir(parents=True)
        (dep / "Cargo.toml").write_text("""
[package]
name="dep"
version="0.1.0"
edition="2021"
[features]
fancy=[]
""")
        (dep / "src/lib.rs").write_text('pub fn enabled() -> bool { cfg!(feature="fancy") }')
        self.source.write_text("""
#[cfg(all(feature="strict", feature="fast"))]
compile_error!("unsupported feature pair");
macro_rules! generated {
    () => {
        pub fn increment(x: u8) -> u8 {x + 1}
        pub fn label() -> Option<&'static str> {option_env!("FEATURE_MATRIX_LABEL")}
    }
}
generated!();
pub fn use_dep() -> bool { alias::enabled() }
""")
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"],
                       cwd=self.root, check=True)
        self.space = feature_space(self.manifest, packages=PACKAGES, unstable=EXTENSIONS)

    def run_matrix(self, name, requests):
        return verify_feature_matrix(self.manifest, LOCK, self.root / name, TOOLS, packages=PACKAGES,
                                     unstable=EXTENSIONS, requests=requests, contracts=LAWS)


class FeatureInputs(FeatureWorkspace):
    def test_sibling_dependency_and_uri_fragment(self):
        source = "path+" + self.root.as_uri()
        fragment = "#dep@" + self.root.as_uri()
        self.assertEqual(_normalize_package_id(source + fragment, self.root), "path+<workspace>" + fragment)
        self.assertEqual(_normalize_package_id(source + "/dep#0.1.0", self.root), "path+<workspace>/dep#0.1.0")
        sibling = source + "-old/dep#0.1.0"
        self.assertEqual(_normalize_package_id(sibling, self.root), sibling)

        # Use a real path dependency with a sibling directory whose name
        # begins with the full workspace name, such as /driver-old.
        workspace = self.root / "driver"
        workspace.mkdir()
        (workspace / "src").mkdir()
        (workspace / "src/lib.rs").write_text("")
        (workspace / "Cargo.toml").write_text("""
[workspace]
[package]
name="client"
version="1.0.0"
edition="2021"
[dependencies]
dep={path="../driver-old"}
""")
        (self.root / "dep").rename(self.root / "driver-old")
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"],
                       cwd=workspace, check=True)
        graph = probe_features(workspace / "Cargo.toml", packages=["client"], profile="dev",
                               defaults=True, features=[])
        dep, = [u for u in graph["units"] if u["target"]["name"] == "dep"]
        self.assertEqual(dep["pkg_id"], "path+" + (self.root / "driver-old").as_uri() + "#dep@0.1.0")
        self.assertEqual(dep["target"]["src_path"], str(self.root / "driver-old/src/lib.rs"))

    def test_candidate_counts_and_representatives(self):
        # Five qualified flags plus the default switch.
        self.assertEqual(self.space["requests"], 64)
        self.assertEqual(self.space["unstable"], EXTENSIONS)
        self.assertEqual(self.space["implications"]["exits/fast"], ["dep/fancy", "exits/extras", "exits/fast"])
        closures = Counter()
        for defaults, flags in feature_requests(self.space):
            effective = set(flags)
            if defaults:
                effective.add("exits/default")
            if "exits/fast" in effective or "exits/default" in effective:
                effective.add("exits/extras")
            if "exits/extras" in effective:
                effective.add("dep/fancy")
            closures[tuple(sorted(effective))] += 1
        representatives = list(feature_requests(self.space, representatives=True))
        self.assertEqual(set(representatives), {(False, c) for c in closures})
        self.assertEqual(len(representatives), self.space["candidate_classes"])
        self.assertEqual(sum(closures.values()), self.space["requests"])
        reconstructed = []
        for defaults, flags in representatives:
            aliases = list(feature_aliases(self.space, features=flags, defaults=defaults))
            self.assertEqual(len(aliases), closures[flags])
            reconstructed.extend(aliases)
        self.assertCountEqual(reconstructed, feature_requests(self.space))

    def test_external_partition_and_replay(self):
        # Select only the parent library. Forwarding now controls an
        # external dependency whose feature vector must remain visible.
        def partition(folder):
            return resolve_feature_partition(self.manifest, self.root / folder,
                                             packages=["exits"], unstable=EXTENSIONS)

        result = partition("resolved")
        self.assertEqual(result["space"]["external_axes"], ["exits/extras"])
        for defaults, features in feature_requests(result["space"]):
            arguments = dict(profile="dev", features=features, defaults=defaults)
            predicted = projected_units(self.root / "resolved", result, **arguments)
            self.assertEqual(predicted, probe_features(self.manifest, packages=["exits"], **arguments))
        self.assertEqual(result["source_proofs"], 0)
        self.assertEqual(result["whole_driver"], "unproved")
        for profile in result["profiles"].values():
            self.assertEqual(profile["dependency_selections"], 2)
            self.assertEqual(profile["distinct_projections"], 2)
            rows = [row for row in profile["probes"] if "requests" in row]
            self.assertEqual([(r["requests"], r["classes"]) for r in rows], [(2, 2), (30, 8)])
            self.assertEqual(profile["resolution_classes"], 10)
        replay = partition("resolved-again")
        validate_feature_partition(self.root / "resolved", replay=replay)
        graph = rows[1]["graph"]
        path = self.root / "resolved" / (graph + ".json.gz")
        with gzip.open(path, "rt") as stream:
            original = json.load(stream)
        dep, = [u for u in original["units"] if u["target"]["name"] == "dep"]
        self.assertEqual(dep["features"], ["fancy"])
        dep["features"].clear()
        with gzip.open(path, "wt") as stream:
            json.dump(original, stream)
        with self.assertRaisesRegex(ValueError, "Cargo graph differs"):
            validate_feature_partition(self.root / "resolved", replay=replay)

    def test_partition_checks_the_branch_counter(self):
        counts = _partition_counts(self.space)
        self.assertEqual(counts, {frozenset(): (64, self.space["candidate_classes"])})
        for field in ("candidate_classes", "requests"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "inconsistent"):
                _partition_counts(dict(self.space, **{field: self.space[field] + 1}))

    def test_reject_an_unmodelled_dependency_activation(self):
        self.manifest.write_text(self.manifest.read_text().replace(
            'package="dep"', 'package="dep", features=["fancy"]'))
        with self.assertRaisesRegex(ValueError, "local closure"):
            resolve_feature_partition(self.manifest, self.root / "forced",
                                      packages=PACKAGES, unstable=EXTENSIONS)

    def test_factorization_does_not_materialize_independent_axes(self):
        independent = {str(i): [str(i)] for i in range(70)}
        self.assertEqual(_count(independent), 1 << 70)
        # One umbrella flag connects all seventy axes.
        independent["all"] = ["all", *independent]
        self.assertEqual(_count(independent), (1 << 70) + 1)
        self.assertEqual(_count({"a": ["a", "b"], "b": ["a", "b"]}), 2)

    def test_reject_extensions_and_empty(self):
        for bad in (EXTENSIONS, ["missing/name"]):
            with self.assertRaisesRegex(ValueError, "outside"):
                _selection(self.space, False, bad)
        with self.assertRaisesRegex(ValueError, "outside"):
            _selection(self.space, 1, [])
        with self.assertRaisesRegex(ValueError, "empty"):
            self.run_matrix("empty", [])
        with self.assertRaisesRegex(ValueError, "unknown or default"):
            feature_space(self.manifest, packages=PACKAGES, unstable=["exits/default"])

    def test_resolution_honors_transitive_features(self):
        def graph(selection):
            defaults, flags = selection
            return probe_features(self.manifest, packages=PACKAGES, profile="dev",
                                  defaults=defaults, features=flags)
        self.assertEqual(graph(DEFAULT), graph(ALIAS))
        raw = graph(BASE)
        self.assertNotEqual(raw, graph(DEFAULT))
        units = raw["units"]
        self.assertEqual(len(units), 2)
        artifacts = [dict(package_id=u["pkg_id"], crate=u["target"]["name"], kind=u["target"]["kind"],
                          features=u["features"], profile=u["profile"], selected=True) for u in units]
        check_artifacts(raw, artifacts)
        missing = deepcopy(raw)
        missing["roots"].pop()
        with self.assertRaisesRegex(ValueError, "selected Cargo root"):
            check_artifacts(missing, artifacts)
        invalid_root = deepcopy(raw)
        invalid_root["roots"][0] = -1
        with self.assertRaisesRegex(ValueError, "root index"):
            check_artifacts(invalid_root, artifacts)
        mismatch = deepcopy(raw)
        api, = [u for u in mismatch["units"] if u["target"]["name"] == "exits"]
        api["dependencies"][0]["index"] = -1
        with self.assertRaisesRegex(ValueError, "dependency index"):
            check_artifacts(mismatch, artifacts)
        altered = deepcopy(artifacts)
        altered[0]["features"].append("changed")
        with self.assertRaisesRegex(ValueError, "resolved units"):
            check_artifacts(raw, altered)

    def test_rejected_pair_records_reason_for_both_profiles(self):
        report = self.run_matrix("invalid", [(False, ["exits/fast", "exits/strict"])])
        self.assertFalse(report["selection_passed"])
        failed, = report["members"].values()
        for p in failed["pair"]["profiles"].values():
            self.assertEqual(p["status"], "tool-error")
            self.assertIn("unsupported feature pair", p["reason"])
        self.assertFalse(failed["classes"])


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class FeatureProofs(FeatureWorkspace):
    def test_aliased_requests_need_exact_evidence(self):
        # A build script can change generated code even within one Cargo
        # graph, without changing the Rust source files or selected laws.
        (self.root / "build.rs").write_text("""
fn main() {
    let label = std::env::var("GENERATOR_INPUT").unwrap_or_default();
    println!("cargo::rustc-env=FEATURE_MATRIX_LABEL={label}");
}
""")
        report = self.run_matrix("matrix", [BASE, DEFAULT, ALIAS])
        self.assertTrue(report["selection_passed"], report)
        self.assertEqual(report["checked_classes"], {"dev": 2, "release": 2})
        self.assertEqual(report["unexamined_requests"], 61)
        self.assertFalse(report["all_requests_passed"])
        self.assertEqual(report["whole_driver"], "unproved")
        self.assertEqual(report, json.loads((self.root / "matrix/matrix.json").read_text()))
        first, second, third = report["members"].values()
        self.assertEqual(second["classes"], third["classes"])
        self.assertNotEqual(first["classes"], third["classes"])
        folder = self.root / "matrix" / next(iter(report["members"])) / "dev"
        manifest, spec, proof = [json.loads((folder / name).read_text()) for name in
                                 ("manifest.json", "spec.json", "report.json")]
        identity = first["classes"]["dev"]
        self.assertEqual(_claim_identity(manifest, spec, proof), identity)
        for what in ("transitive", "generated", "contracts", "premises"):
            m, s, p = deepcopy((manifest, spec, proof))
            if what == "transitive":
                m["profile"]["unit_graph"]["units"][0]["features"].append("changed")
            elif what == "generated":
                generated, = [row for row in m["profile"]["definitions"].values()
                              if row["name"] == "exits::increment"]
                self.assertTrue(generated["expansion"])
                generated["exits"]["blocks"].clear()
            elif what == "contracts":
                s["requested"]["exits::increment"]["ensures"] = "true"
            else:
                p["premises"].append("unproved assumption")
            with self.subTest(what=what):
                self.assertNotEqual(_claim_identity(m, s, p), identity)
        replay = self.run_matrix("replay", [BASE, DEFAULT, ALIAS])
        validate_feature_matrix(self.root / "matrix", replay=replay)
        with patch.dict(os.environ, GENERATOR_INPUT="different expansion"):
            generated_edit = self.run_matrix("generated", [BASE])
        self.assertTrue(generated_edit["selection_passed"], generated_edit)
        key = next(iter(generated_edit["members"]))
        altered = self.root / "generated" / key / "dev" / "manifest.json"
        before = manifest["profile"]["invocations"]
        changed_profile = json.loads(altered.read_text())["profile"]
        self.assertEqual(manifest["profile"]["unit_graph"], changed_profile["unit_graph"])
        after = changed_profile["invocations"]
        self.assertEqual([r["inputs"] for r in before.values()], [r["inputs"] for r in after.values()])
        self.assertNotEqual([r["crate_hash"] for r in before.values()],
                            [r["crate_hash"] for r in after.values()])
        self.assertNotEqual(first["classes"], generated_edit["members"][key]["classes"])
        self.source.write_text(self.source.read_text().replace("x + 1", "1 + x"))
        edited = self.run_matrix("changed", [BASE])
        self.assertTrue(edited["selection_passed"], edited)
        changed, = edited["members"].values()
        self.assertNotEqual(first["classes"], changed["classes"])
        matrix = self.root / "matrix/matrix.json"
        forged = deepcopy(replay)
        forged["members"][key]["classes"]["dev"] = "false equivalence"
        matrix.write_text(json.dumps(forged))
        with self.assertRaisesRegex(ValueError, "feature class"):
            validate_feature_matrix(self.root / "matrix", replay=forged)
        matrix.write_text(json.dumps(report))
        (folder / "new.log").write_text("forged receipt")
        with self.assertRaisesRegex(ValueError, "receipt"):
            validate_feature_matrix(self.root / "matrix", replay=replay)


@unittest.skipUnless(TOOLS.antt.is_file() and TOOLS.antt_core.is_file(), "requires pinned proof image")
class CompleteMatrix(Fixture):
    def test_every_request_can_pass_without_claiming_the_workspace(self):
        with self.manifest.open("a") as stream:
            stream.write("\n[features]\nextra=[]\n")
        selection = dict(packages=["exits"], unstable=[])
        space = feature_space(self.manifest, **selection)
        result = verify_feature_matrix(
            self.manifest, LOCK, self.root / "complete", TOOLS, **selection,
            requests=feature_requests(space), contracts={"exits::add": LAWS["exits::increment"]},
        )
        self.assertTrue(result["all_requests_passed"], result)
        self.assertEqual(result["unexamined_requests"], 0)
        self.assertEqual(result["outcomes"], {"dev": {"checked": 4}, "release": {"checked": 4}})
        self.assertEqual(result["checked_classes"], {"dev": 2, "release": 2})
        self.assertEqual(result["whole_driver"], "unproved")
