//! The host and worker reconstruct the same plan. All paths are relative
//! to a checkout. Receipts cannot supply commands or select the job set.
use crate::Result;
use serde::Serialize;

pub const FULL: [&str; 5] = ["full", "matrix", "loaded", "benchmark", "runtime"];

#[derive(Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Task {
    Native(Vec<String>),
    KernelControls,
    Loaded,
    Benchmark,
    ReplayControls,
    Cargo(Vec<String>),
    Cluster,
    Register,
    Paging,
}

pub struct Job {
    pub seconds: u64,
    pub stages: Vec<(&'static str, Task)>,
}

pub fn plan(name: &str) -> Result<Job> {
    use Task::*;
    let minutes = match name {
        "source" => 60,
        "full" => 270,
        "matrix" => 215,
        "loaded" => 90,
        "benchmark" => 275,
        "runtime" => 95,
        _ => return Err(format!("unknown contract job {name}")),
    };
    let seconds = minutes * 60;
    let args = |line: &str| {
        line.split_ascii_whitespace()
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    let native = |s: &str| Native(args(s));
    let test = |s: &str| {
        Cargo(args(&format!(
            "+stable test --locked --target-dir build/check/stable -p scylla {s}"
        )))
    };
    let mut stages = vec![];
    let full = name == "full";
    match name {
        "runtime" => {
            let nextest = |filter: &str| {
                let mut v = args(
                    "+stable nextest run --locked --all-features --color never --no-tests fail -E",
                );
                v.push(filter.into());
                Cargo(v)
            };
            stages.extend([
                ("stable",nextest("not binary_id(scylla::integration)")),
                ("miri",Cargo(args("+nightly-2026-08-20 miri test --locked -p scylla --lib -- stream_slots_fail_all_concurrent_with_allocate stale_responses"))),
                ("cluster",Cluster),
                ("doctests",Cargo(args("+stable test --locked --doc --all-features"))),
                ("integration",nextest("binary_id(scylla::integration)")),
            ]);
        }
        "loaded" => stages.extend([
            ("replay", Loaded),
            (
                "controls",
                native("test_executable_matrix build/check/loaded"),
            ),
        ]),
        "benchmark" => stages.push(("costs", Benchmark)),
        "matrix" => {
            stages.push(("trust-controls", native("test_trust -v")));
            for phase in ["empty", "primed", "partition", "features", "coverage"] {
                stages.push((phase, native(&format!("build_matrix build/check {phase}"))));
                if phase == "primed" {
                    stages.push(("request-controls", ReplayControls));
                }
            }
        }
        _ => {
            let scope = if full { "full" } else { "source-contracts" };
            stages.push(("coverage-controls", KernelControls));
            stages.push(("selected",native(&format!("check build/check --verifier @verifier --scope {scope} --budget-seconds {seconds}"))));
            stages.extend([
                ("interference",native("test_stream_interference build/check/interference --lock @lock")),
                ("nested",native("nested_request build/check/nested --lock @lock")),
                ("reader",native("reader_progress build/check/reader --lock @lock")),
                ("reader-controls",native("test_reader_progress build/check/reader/target")),
                ("frames",native("frames build/check")),
                ("setup",native("connection_setup build/check/setup")),
                ("tls-tests",test("--lib --features openssl-010,rustls-023 -- network::connection::setup_tests network::connection::deadline_tests::setup_handoff")),
                ("pool",native("pool build/check")),
                ("metadata",native("metadata build/check")),
                ("session",native("session build/check")),
                ("metadata-tests",test("--lib -- metadata_snapshot agreement_tests")),
                ("session-tests",test("--lib --features metrics -- network::connection_pool::tests::generations shutdown_tests background_tasks")),
                ("registration",Register),
                ("reader-tests",test("--lib reader_tests")),
                ("frame-transport",test("--test frame_transport")),
                ("query-tests",test("--lib query_tests")),
                ("paging-tests",test("--lib -- paging_tests slot_channel")),
            ]);
            if full {
                stages.push(("paging-controls", Paging));
            }
            stages.extend([
                ("writer", native("writer build/check/writer --lock @lock")),
                ("public-controls", native("test_public_api")),
                ("public", native("public_api capture build/check/public")),
                (
                    "public-model",
                    native("public_api prove build/check/public"),
                ),
                ("handoff", native("handoff build/check")),
            ]);
            if full {
                stages.extend([
                    (
                        "public-replay",
                        native("public_api replay build/check/public"),
                    ),
                    (
                        "public-all",
                        native("public_api capture --all-features build/check/public-all"),
                    ),
                    (
                        "public-all-replay",
                        native("public_api replay build/check/public-all"),
                    ),
                    (
                        "public-all-model",
                        native("public_api prove build/check/public-all"),
                    ),
                    ("handoff-all", native("handoff build/check --all-features")),
                ]);
            }
            stages.extend([
                ("codec",native(if full {"codec build/check --full"} else {"codec build/check"})),
                ("object",native("scalar_preservation build/check/source-object --verifier @verifier")),
                ("object-controls",native("test_scalar_preservation")),
                ("stream",native("stream_machine build/check/stream-machine --verifier @verifier")),
                ("stream-controls",native("test_stream_machine")),
                ("linkage",native("linkage build/check/linkage --verifier @verifier --streams build/check/stream-machine")),
                ("linkage-controls",native("test_linkage")),
                ("extensions",native("extensions build/check/extensions")),
                ("ledger",native("handoff build/check --validate")),
            ]);
            if full {
                stages.push((
                    "ledger-all",
                    native("handoff build/check --validate --all-features"),
                ));
            }
        }
    }
    Ok(Job { seconds, stages })
}
