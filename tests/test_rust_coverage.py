"""Coverage across selected crates, generated bodies, configurations and replay."""

from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.reports import overview
from cpp_contracts.rust_frontend import coverage, extract
from cpp_contracts.shared.schema import canonical_digest
from cpp_contracts.rust_frontend.coverage import (
    DependencyGraph, PINNED_NIGHTLY, RustExtractionError, inventory_workspace, validate_coverage,
)


class CapturePaths(unittest.TestCase):
    def test_workspace_name_inside_source_and_dependency_paths(self):
        raw = dict.fromkeys(("crate_name", "target_triple", "pointer_width", "opt_level",
                             "debug_assertions", "overflow_checks", "panic", "cfg", "features", "mir_stage"))
        raw.update(coverage={"crate_hash": "hash"},
                   source_files=["src/driver_config.rs", "src/driver/driver.rs", "/cargo/tokio/driver.rs"],
                   rustc_args=["/driver/target/driver", "dependency=/driver/target/driver",
                               "/driver-old/a", "/other/driver/b"])
        with (patch.object(coverage, "_compiler_inputs", return_value=(None, {})),
              patch.object(Path, "is_file", return_value=True),
              patch.object(coverage, "_file_sha256", return_value="digest"),
              patch.dict("os.environ", CARGO_HOME="/cargo")):
            receipt = coverage._capture(raw, Path("/driver"), Path("/driver/target"), {"sysroot": "/rust"})
        self.assertEqual(set(receipt["inputs"]), {"<workspace>/src/driver_config.rs",
                                                  "<workspace>/src/driver/driver.rs",
                                                  "<cargo-home>/tokio/driver.rs"})
        self.assertEqual(receipt["rustc_args"], ["<target>/driver", "dependency=<target>/driver",
                                                 "/driver-old/a", "/other/driver/b"])


class WorkspaceCoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        root = Path(work.name)
        cls.manifest = root / "Cargo.toml"
        cls.manifest.write_text('[workspace]\nmembers=["api", "dep", "derive"]\nresolver="2"\n')
        for package, settings, source in (
            ("derive", "[lib]\nproc-macro=true", """
                extern crate proc_macro;
                use proc_macro::TokenStream;
                #[proc_macro_derive(Example)]
                pub fn generate(_: TokenStream) -> TokenStream {
                    "impl Method for Generated { fn same(&self) -> u32 { private() } }"
                        .parse().unwrap()
                }
            """),
            ("dep", "", """
                pub fn value() -> u32 { inside() }
                fn inside() -> u32 { 42 }
            """),
            ("api", """
                [dependencies]
                dep={path="../dep"}
                derive={path="../derive"}
                [features]
                extra=[]
            """, """
                use derive::Example;
                pub trait Method { fn same(&self) -> u32; }
                #[derive(Example)]
                pub struct Generated;
                fn private() -> u32 { dep::value() }
                pub trait Defaults {
                    fn overridden(&self) -> u32 { 1 }
                    fn inherited(&self) -> u32 { 2 }
                }
                pub struct Other;
                impl Defaults for Other {
                    fn overridden(&self) -> u32 { private() }
                }
                pub fn non_scalar(_input: &str) -> u32 { 0 }
                pub struct Short(pub usize, pub usize);
                pub fn prefix<'a>(count: usize, buf: &mut &'a [u8]) -> Result<&'a [u8], Short> {
                    if buf.len() < count { return Err(Short(count, buf.len())); }
                    let (head, tail) = buf.split_at(count);
                    *buf = tail;
                    Ok(head)
                }
                impl Other { pub fn same(&self) -> u32 { 0 } }
                struct Guard;
                impl Drop for Guard { fn drop(&mut self) { private(); } }
                pub fn entry(f: &dyn Method, cb: fn()) -> u32 {
                    let _guard = Guard;
                    cb();
                    f.same() + Generated.same()
                }
                mod nested { pub fn renamed() -> u32 { super::private() } }
                pub use nested::renamed as alias;
                pub use dep::value;
                #[non_exhaustive] pub enum Error { Empty, Limit }
                /// Read a value.
                pub async fn read() -> Result<u32, Error> { Ok(private()) }
                #[cfg(feature="extra")] pub fn optional() -> u32 { helper() }
                #[cfg(feature="extra")] fn helper() -> u32 { private() }
            """),
        ):
            path = root / package
            (path / "src").mkdir(parents=True)
            (path / "Cargo.toml").write_text(
                f'[package]\nname="{package}"\nversion="1.0.0"\nedition="2021"\n{settings}\n')
            (path / "src/lib.rs").write_text(source)
        subprocess.run(["cargo", "+" + PINNED_NIGHTLY, "generate-lockfile", "--offline"],
                       cwd=root, check=True)
        cls.packages = ["api", "dep", "derive"]
        cls.report = inventory_workspace(cls.manifest, packages=cls.packages)

    def test_roots_closure_and_boundaries(self):
        self.assertEqual(overview(self.report)["status"], "unproved")
        for profile in self.report["profiles"]:
            graph = DependencyGraph(profile)
            defs = profile["definitions"]
            names = {row["name"]: key for key, row in defs.items()}
            root = names["api::entry"]
            self.assertIn(root, graph.roots)
            self.assertNotIn(names["api::private"], graph.roots)
            self.assertIn(names["api::nested::renamed"], graph.roots)
            self.assertIn(names["derive::generate"], graph.roots)
            reached = graph.closure([root])
            self.assertIn(names["dep::inside"], reached)
            self.assertIn(names["api::private"], reached)
            methods = [key for key, row in defs.items() if row["name"].endswith("::same")]
            self.assertEqual(len(methods), 3)
            self.assertTrue(any(key in reached and defs[key]["expansion"] for key in methods))
            self.assertNotIn(names["api::Other::same"], reached)
            self.assertTrue(any(key in reached and row["kind"] == "drop-glue"
                                for key, row in profile["instances"].items()))
            self.assertTrue({"trait-dispatch", "indirect-call", "drop"}
                            <= {kind for kind, _ in graph.boundaries[root]})
            read = defs[names["api::read"]]
            self.assertTrue(read["async"])
            self.assertIn("Read a value.", read["docs"])
            self.assertEqual(read["return_error"]["variants"], ["Empty", "Limit"])
            self.assertTrue(read["return_error"]["non_exhaustive"])
            self.assertIn(names["api::private"], graph.closure([names["api::read"]]))
            self.assertNotIn("api::helper", names)

    def test_trait_roots_and_scalar_boundary(self):
        for profile in self.report["profiles"]:
            graph = DependencyGraph(profile)
            defs = profile["definitions"]
            names = {row["name"]: key for key, row in defs.items()}
            for name, count in (("Method::same", 1), ("Defaults::overridden", 1),
                                ("Defaults::inherited", 0)):
                key = names["api::" + name]
                known = {k for k, row in defs.items() if row["implements"] == key}
                self.assertEqual(len(known), count)
                self.assertIn(("trait-dispatch", "api::" + name), graph.boundaries[key])
                reached = graph.closure([key])
                self.assertTrue(known <= reached)
                if count:
                    self.assertIn(names["api::private"], reached)
            # A literal body can lower even when the parameter cannot.
            rejected = defs[names["api::non_scalar"]]
            self.assertEqual(rejected["outcome"], "unsupported")
            self.assertIn("function boundary", rejected["lowering_error"])
            cursor = defs[names["api::prefix"]]
            self.assertIsNone(cursor["annotation"])
            self.assertIsNone(cursor["lowering_error"])
            self.assertEqual(cursor["outcome"], "unproved")

    def test_missing_source_snippet_uses_compiler_file_digests(self):
        # A remapped or expanded span can lack a compiler source snippet.
        # Exercise both callers with real Cargo input sets and a missing span.
        lower = extract._scalar_units
        checked = []

        def omit_snippet(raw, **options):
            for fn in raw["functions"]:
                if fn["qualified_name"] == "dep::inside":
                    fn["source_text"] = None
            units, versions = lower(raw, **options)
            for unit in units:
                if unit["qualified_name"] == "dep::inside":
                    inputs = options["source_file_digests"]
                    self.assertTrue(any(path.endswith("dep/src/lib.rs") for path in inputs))
                    self.assertEqual(unit["freshness"]["source_fingerprint"], canonical_digest(inputs))
                    checked.append(options["profile"])
            return units, versions

        with patch.object(extract, "_scalar_units", omit_snippet):
            extract.extract_rust_shared_input(self.manifest, package="dep", include_uncontracted=True)
        with patch.object(coverage, "_scalar_units", omit_snippet):
            inventory_workspace(self.manifest, packages=["dep"])
        self.assertEqual(checked, ["dev", "dev", "release"])

    def test_feature_selection_and_clean_replay(self):
        replay = inventory_workspace(self.manifest, packages=self.packages)
        validate_coverage(self.report, replay=replay)
        extra = inventory_workspace(self.manifest, packages=self.packages, features=["api/extra"])
        for profile in extra["profiles"]:
            names = {row["name"]: key for key, row in profile["definitions"].items()}
            self.assertIn(names["api::helper"], DependencyGraph(profile).closure([names["api::optional"]]))
        with self.assertRaisesRegex(RustExtractionError, "clean compiler replay"):
            validate_coverage(self.report, replay=extra)

    def test_missing_edge_invocation_or_unsupported_verdict(self):
        broken = deepcopy(self.report)
        profile = broken["profiles"][0]
        helper = next(row for row in profile["definitions"].values() if row["name"] == "api::private")
        self.assertTrue(helper["uses"])
        helper["uses"].clear()
        with self.assertRaisesRegex(RustExtractionError, "coverage"):
            validate_coverage(broken)
        broken = deepcopy(self.report)
        broken["profiles"][1]["invocations"].popitem()
        with self.assertRaisesRegex(RustExtractionError, "missing compiler invocation"):
            validate_coverage(broken)
        broken = deepcopy(self.report)
        broken["whole_driver"] = "proved"
        with self.assertRaisesRegex(RustExtractionError, "whole-driver"):
            validate_coverage(broken)
