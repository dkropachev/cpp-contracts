#!/usr/bin/env bash
# Run in the pinned proof image. All inputs, including the target identity,
# come from this run's compiler and dual-kernel checks.
set -euo pipefail
contracts=$1
export CPP_CONTRACTS_DRIVER_BIN=$2
work=$(mktemp -d)
cd "$work"
mkdir src contracts
cp /workspace/rust/crates/contracts-boundaries/tests/fixtures/native-boundaries.toml contracts/boundaries.toml
sed -i 's@src/tls.cc@src/lib.rs@g;s@scope = "whole-file"@scope = "symbol-scoped"@g' contracts/boundaries.toml
cat >Cargo.toml <<'M'
[package]
name="policy"
version="0.1.0"
edition="2021"
[dependencies]
cpp-contracts-macros={path="/workspace/rust/contracts-macros"}
M
cat >src/lib.rs <<'R'
#[cpp_contracts_macros::contract(ensures(result == (a && b)))]
pub fn both(a:bool,b:bool)->bool{a && b}
R
cat >contracts.toml <<'T'
schema_version=1
[project]
name="policy"
language="rust"
source_roots=["src"]
exclude_prefixes=["target"]
[toolchain]
image="example/verification"
lock_file="environment/toolchain.lock.json"
antt_kernel="both"
allow_axioms=false
allow_holes=false
[boundaries]
registry="contracts/boundaries.toml"
[profiles.rust-dev]
mode="dev"
cargo_profile="dev"
target_triple="x86_64-unknown-linux-gnu"
[features]
packages=["policy"]
target_kinds=["lib"]
T
cargo +stable generate-lockfile --offline
git init -q && git add . && git -c user.name=test -c user.email=test@example.invalid commit -qm test
"$contracts" --root "$work" --container never inventory --driver "$CPP_CONTRACTS_DRIVER_BIN" --workspace-coverage "$work/target.json" >/dev/null
"$contracts" --root "$work" --container never --output funcs.json verify --manifest-path "$work/Cargo.toml" --profile rust-dev --driver-bin "$CPP_CONTRACTS_DRIVER_BIN" --library-inventory "$work/target.json" --json >/dev/null
id=$(jq -er '.verdicts[0].target_id' funcs.json)
echo 'The decision requires both inputs.' > specification.md
cat >contracts/expectations.json <<JSON
{"repository":"example/demo","expectations":[{"id":"both","behavior":"Require both inputs","profiles":["rust-dev"],"evidence":["specification.md"],"assumptions":[],"trigger":"true","property":"result == (b && a)","exclusions":[],"binding":{"kind":"rust-boolean","source":"src/lib.rs","qualified_name":"policy::both","parameters":["a","b"],"targets":{"rust-dev":"$id"}},"require_executable":false}]}
JSON
"$contracts" --root "$work" --container never expectations mutate --rust-coverage "$work/target.json" >check.json || { cat check.json;exit 1; }
jq -e '.assessment | .gaps == [] and .adequacy.source_proved == 1 and
    .adequacy.required_mutations == 4 and .adequacy.detected_mutations == 4 and
    .adequacy.approvals == 0' check.json
cp contracts/expectations.json original.json

# Compare independently extracted receipts before adding other targets.
# Include cache bypass, a fresh empty cache, and a warm lookup.
verify_args=(--root "$work" --container never verify --manifest-path "$work/Cargo.toml"
    --profile rust-dev --driver-bin "$CPP_CONTRACTS_DRIVER_BIN" --cargo-check
    --target-dir "$work/target" --json)
cached=(--cache-dir "$work/proof-cache" --cache-trace "$work/trace.json")
"$contracts" "${verify_args[@]}" --no-cache > uncached.json
"$contracts" "${verify_args[@]}" "${cached[@]}" > cold.json
jq -e '.decisions | length == 1 and all(.hit == false)' trace.json
"$contracts" "${verify_args[@]}" "${cached[@]}" > warm.json
jq -e --slurpfile run warm.json '
  .receipt_sha256 == $run[0].receipt_sha256 and
  (.decisions | length == 1 and all(.hit and .target_id == $run[0].verdicts[0].target_id))
' trace.json
cmp uncached.json cold.json
cmp cold.json warm.json

# Rebuild a target with no verdict, reusing only its identical generated
# projects. The target remains a miss and the complete result must match.
records=(proof-cache/rust-mir-v*/??/*.json)
test "${#records[@]}" = 1
mv "${records[0]}" saved-record.json
"$contracts" "${verify_args[@]}" "${cached[@]}" > projects.json
jq -e '.project_hits > 0 and (.decisions | length == 1 and all(.hit == false))' trace.json
cmp uncached.json projects.json

# Exchange the independent progress and scalar receipts. Each receipt still
# passes its own seal. The generated files and theorem requests must differ.
projects=(proof-cache/rust-mir-v*/projects/??/*.json)
test "${#projects[@]}" = 2
mv "${records[0]}" saved-record.json
cp "${projects[0]}" saved-project.json
cp "${projects[1]}" "${projects[0]}"
rc=0
"$contracts" "${verify_args[@]}" "${cached[@]}" > wrong-project.json 2>wrong-project.log || rc=$?
test "$rc" = 2
grep -q 'receipt does not prove the current MIR project' wrong-project.json wrong-project.log
mv saved-project.json "${projects[0]}"
mv saved-record.json "${records[0]}"

# A cache hit still has to meet the time limit. Exercise the gate with
# an impossible budget and verify the failing metric in the emitted report.
cp contracts.toml normal.toml
printf '\n[budgets]\nmax_warm_elapsed_ms=1\n' >> contracts.toml
rc=0
"$contracts" "${verify_args[@]}" "${cached[@]}" --budget-report "$work/budget.json" \
    --enforce-budget >/dev/null 2>over-budget.log || rc=$?
test "$rc" = 1
grep -q 'incremental.elapsed_ms' over-budget.log || { cat over-budget.log; exit 1; }
jq -e '.passed == false and .summary.incremental_cache_hit_rate == 1 and
    any(.checks[]; .metric == "elapsed_ms" and .passed == false)' budget.json
mv normal.toml contracts.toml

# An independent review can be dismissed without changing compiler inputs.
# Use only a negative control. Never grant an approval or contact a service.
policy=$(mktemp)
rc=0
"$contracts" --root "$work" --container never expectations approvals > approvals.json || rc=$?
test "$rc" = 1
jq '{
  repository:"example/demo", authorized_reviewers:["reviewer"],
  accepted:{both:{
    digest:.assessment.results[0].review_digest, pull_request:1, review_id:1,
    reviewed_commit:("1" * 40), merge_commit:("2" * 40),
    author:"author", reviewer:"reviewer", reviewer_type:"User", state:"DISMISSED"
  }}
}' approvals.json > "$policy"
rc=0
CONTRACTS_EXPECTATION_BASELINE="$policy" "$contracts" --root "$work" --container never \
    expectations approvals > dismissed.json || rc=$?
test "$rc" = 1
jq -e '.assessment | .adequacy.approvals == 0 and .adequacy.stale_approvals == 1 and
    .results[0].approved == false and any(.gaps[]; contains("both lacks current independent approval"))' dismissed.json
rm "$policy"

# Changing the reviewed external premise cannot reuse an unconditional result.
cp contracts/boundaries.toml original-boundaries.toml
sed -i 's@demo::tls::\*@policy::both@' contracts/boundaries.toml
"$contracts" "${verify_args[@]}" "${cached[@]}" > conditional.json
jq -e '.decisions | length == 1 and all(.hit == false)' trace.json
jq -e '.conditional_count == 1 and .proved_count == 0 and
    (.verdicts[0].active_boundaries | length > 0)' conditional.json
"$contracts" "${verify_args[@]}" --no-cache > conditional-clean.json
cmp conditional-clean.json conditional.json
mv original-boundaries.toml contracts/boundaries.toml

check_gap() {
    jq "$1" original.json > contracts/expectations.json
    local rc=0
    "$contracts" --root "$work" --container never expectations mutate --rust-coverage "$work/target.json" >rejected.json || rc=$?
    test "$rc" = 1
    jq -e --arg reason "$2" '.assessment.gaps | any(contains($reason))' rejected.json
}
check_gap '.expectations[0].property = "result == (a || b)"' "counterexample"
check_gap '.expectations[0].trigger = "false"' "unreachable"
check_gap '.expectations[0].property = "true"' "vacuous"
check_gap '.expectations[0].binding.targets["rust-dev"] = ("rustc:" + "0" * 64)' "exact Boolean"
check_gap '.expectations[0].property = "result ==> a"' "outstanding behavioral mutations"

# Rebuild after changing the source. A trait body is accounted for only
# through its own verified definition. No public callback premise is present.
cat >>src/lib.rs <<'R'
pub trait External { fn run(&self); }
trait Unused { fn absent(&self); }
trait Local { fn local(&self); }
trait Incomplete { fn unchecked(&self); }
impl Local for bool {
    #[cpp_contracts_macros::contract(ensures(true))]
    fn local(&self) {}
}
impl Incomplete for bool { fn unchecked(&self) {} }
R
git add src/lib.rs
git -c user.name=test -c user.email=test@example.invalid commit -qm traits
"$contracts" --root "$work" --container never inventory --driver "$CPP_CONTRACTS_DRIVER_BIN" --workspace-coverage "$work/traits.json" >/dev/null
rc=0
"$contracts" --root "$work" --container never gate --rust-coverage "$work/traits.json" --rust-library-proofs "$work/proofs" --format json >gate.json || rc=$?
test "$rc" = 1
jq -e --slurpfile proof proofs/rust-dev.json '
  .rust_interfaces["rust-dev"] as $slots |
  ($slots | keys[0]) as $id |
  ([.blockers[] | select(.code == "unchecked-covered-target") | .message]) as $missing |
  ($slots | length) == 1 and
  .rust_compiler_items["rust-dev"][$id].qualified_name == "policy::Local::local" and
  ($slots[$id].implementations | length) == 1 and
  any($proof[0].verdicts[]; .target_id == $slots[$id].implementations[0] and
      .annotation_status == "ready" and .antt_receipt.dual_kernel.terminal_passed) and
  all(["policy::Incomplete::unchecked", "policy::External::run", "policy::Unused::absent"][];
      . as $name | any($missing[]; contains($name)))
' gate.json
