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
image="ghcr.io/dkropachev/cpp-contracts-toolchain@sha256:837b23221169fbffd84c8c29adf4ec374090e17b3dd61e51107cfe8e29ff8c9e"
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
[rust_artifacts.policy]
T
cargo +stable generate-lockfile --offline
printf '/build/\n/target/\n/*.json\n/failure.log\n' >.gitignore
git init -q && git add . && git -c user.name=test -c user.email=test@example.invalid commit -qm test
test -z "$(git status --porcelain)"
# Rebuild even packages with zero supported lowering proofs. A changed
# implementation can leave all aggregate function counts unchanged.
cli=("$contracts" --root "$work" --container never --format json)
"${cli[@]}" verify --manifest-path "$work/Cargo.toml" --all-targets --cargo-check \
    --check-error-sources --target-dir "$work/build" --profile rust-dev >workspace.json
"${cli[@]}" exec rust --manifest-path "$work/Cargo.toml" --package policy \
    --profiles rust-dev >artifact.json
jq -e '.profiles[0].source_to_optimized == [] and .total_unproved_341 == 1' artifact.json
scorecard=("${cli[@]}" scorecard --verify workspace.json --rust-target-dir "$work/build")
"${scorecard[@]}" --matrix artifact.json >card.json
jq -e '.depth.l4_matrix_extra_checks.rust_m2_unproved_341 == 1' card.json
test -z "$(git status --porcelain)"
reject() {
    local reason=$1 rc=0
    shift
    "$@" >rejected.json 2>failure.log || rc=$?
    test "$rc" = 2
    grep -F "$reason" failure.log
}
reject 'expected --matrix packages' "${scorecard[@]}"
printf '\n[profiles.rust-release]\ncargo_profile="release"\n' >>contracts.toml
reject 'requires certified default builds for profiles' "${scorecard[@]}" --matrix artifact.json
git restore contracts.toml
reject 'duplicate Rust artifact package' "${scorecard[@]}" --matrix artifact.json --matrix artifact.json
jq '.profiles[0].compiler_sha256 = ("0" * 64)' artifact.json >corrupt.json
reject 'Rust artifact policy' "${scorecard[@]}" --matrix corrupt.json
sed -i 's/{a \&\& b}/{b \&\& a}/' src/lib.rs
reject 'stale Rust lowering for policy in rust-dev' "${scorecard[@]}" --matrix artifact.json
git restore src/lib.rs
# Static data changes no function and must still invalidate the artifact.
echo '#[used] pub static BYTE: u8 = 1;' >>src/lib.rs
"${cli[@]}" exec rust --manifest-path "$work/Cargo.toml" --package policy \
    --profiles rust-dev >static.json
sed -i 's/BYTE: u8 = 1/BYTE: u8 = 2/' src/lib.rs
reject 'stale Rust lowering for policy in rust-dev' "${scorecard[@]}" --matrix static.json
git restore src/lib.rs
# A dependency archive with a shared name prefix cannot stand in for a
# selected package compiled only as a dynamic library.
mkdir -p build/policy_helper/src
printf '[package]\nname="policy_helper"\nversion="0.1.0"\nedition="2021"\n' >build/policy_helper/Cargo.toml
echo 'pub fn helper() -> u32 { 1 }' >build/policy_helper/src/lib.rs
printf '\npolicy_helper={path="build/policy_helper"}\n[lib]\ncrate-type=["cdylib"]\n' >>Cargo.toml
cargo +stable generate-lockfile --offline
reject 'primary rustc output' "${cli[@]}" exec rust --manifest-path "$work/Cargo.toml" \
    --package policy --profiles rust-dev
git restore Cargo.toml Cargo.lock
echo 'min_object_proofs.rust-dev = 1' >>contracts.toml
rc=0
"${scorecard[@]}" --matrix artifact.json >card.json 2>failure.log || rc=$?
test "$rc" = 1
grep -F 'policy rust-dev has 0 object proofs, requires 1' failure.log
git restore contracts.toml
"$contracts" --root "$work" --container never inventory --driver "$CPP_CONTRACTS_DRIVER_BIN" \
    --workspace-coverage "$work/target.json" --rust-identities >identities.json
"$contracts" --root "$work" --container never --output funcs.json verify --manifest-path "$work/Cargo.toml" --profile rust-dev --driver-bin "$CPP_CONTRACTS_DRIVER_BIN" --library-inventory "$work/target.json" --json >/dev/null
id=$(jq -er '.verdicts[0].target_id' funcs.json)
jq -e --arg id "$id" --slurpfile coverage target.json '
    .inventory_sha256 == $coverage[0].fingerprint and .proof_status == "unproved" and
    any(.profiles[]; .[$id].qualified_name == "policy::both" and .[$id].source_file == "src/lib.rs")
' identities.json
echo 'The decision requires both inputs.' > specification.md
cat >contracts/expectations.json <<JSON
{"repository":"example/demo","expectations":[{"id":"both","behavior":"Require both inputs","profiles":["rust-dev"],"evidence":["specification.md"],"assumptions":[],"trigger":"true","property":"result == (b && a)","exclusions":[],"binding":{"kind":"rust-boolean","source":"src/lib.rs","qualified_name":"policy::both","parameters":["a","b"],"targets":{"rust-dev":"$id"}},"require_executable":false}]}
JSON
campaign=("${cli[@]}" expectations mutate --all-profiles --rust-coverage "$work/target.json")
"${campaign[@]}" >check.json || { cat check.json;exit 1; }
jq -e '.assessment | .gaps == [] and .adequacy.source_proved == 1 and
    .adequacy.required_mutations == 4 and .adequacy.detected_mutations == 4 and
    .adequacy.approvals == 0' check.json
cp contracts/expectations.json original.json
"${campaign[@]}" --replay check.json >replayed.json
cmp check.json replayed.json
# Alter one observation while preserving the original JSON encoding.
sed 's/"detected":true/"detected":false/' check.json >altered.json
reject 'expectations differ from fresh replay' "${campaign[@]}" --replay altered.json
jq -e '.command == "expectations" and .exit_code == 2 and (.reasons | length) > 0' failure.log
rc=0
"${cli[@]}" expectations verify --all-profiles --rust-coverage "$work/target.json" >unapproved.json || rc=$?
test "$rc" = 1
jq -e '.assessment | .adequacy.accepted == 0 and (.gaps | any(contains("missing trusted integration baseline")))' unapproved.json

# The contract stays unchanged. The fresh MIR now implements a disjunction.
sed -i 's/{a \&\& b}/{a || b}/' src/lib.rs
rc=0
"${cli[@]}" verify --manifest-path "$work/Cargo.toml" --all-targets --cargo-check \
    --check-error-sources --target-dir "$work/build" --profile rust-dev >wrong.json || rc=$?
test "$rc" = 1
jq -e --slurpfile baseline workspace.json '
    .rust_builds[0].compiler_sha256 != $baseline[0].rust_builds[0].compiler_sha256 and
    .verdicts[0].qualified_name == "policy::both" and
    .verdicts[0].proof_status == "violated" and .tool_error_count == 0
' wrong.json
git restore src/lib.rs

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

# Derive signed zero and pairwise order cases from a new compiler inventory.
cat >src/lib.rs <<'R'
#[cpp_contracts_macros::contract(ensures(result == (x > 0)))]
pub fn positive(x:i32)->bool { x > 0 }
#[cpp_contracts_macros::contract(ensures(result == (left < right)))]
pub fn before(left:u16,right:u16)->bool { left < right }
R
cat >>contracts.toml <<'T'
[rust_checks.expectations.positive]
rows = 3
integer_rank_parameters = ["x"]
zero_anchored = true
[rust_checks.expectations.before]
rows = 3
integer_rank_parameters = ["left", "right"]
zero_anchored = false
T
git add src/lib.rs contracts.toml
git -c user.name=test -c user.email=test@example.invalid commit -qm predicates
"${cli[@]}" inventory --driver "$CPP_CONTRACTS_DRIVER_BIN" --workspace-coverage "$work/target.json" >/dev/null
"${cli[@]}" --output integers.json verify --manifest-path "$work/Cargo.toml" --profile rust-dev \
    --library-inventory "$work/target.json" --json >/dev/null
jq -e --slurpfile proof integers.json '
  def predicate($name; $params; $law):
    .expectations[0] | .id = $name | .behavior = $law | .property = $law |
    .binding.parameters = $params | .binding.qualified_name = ("policy::" + $name) |
    .binding.qualified_name as $fn |
    .binding.targets["rust-dev"] = ($proof[0].verdicts[] | select(.qualified_name == $fn) | .target_id);
  .expectations = [predicate("positive"; ["x"]; "result == (x > 0)"),
                   predicate("before"; ["left", "right"]; "result == (right > left)")]
' original.json >contracts/expectations.json
"${campaign[@]}" >orders.json || { cat orders.json; exit 1; }
jq -e '.assessment | .gaps == [] and .adequacy.source_proved == 2 and
    .adequacy.required_mutations == 6 and .adequacy.detected_mutations == 6 and
    all(.results[].profiles["rust-dev"];
        (.rows | map(.input) | unique | length) == 3 and
        (.rows | map(.input)) == (.single_row_controls | map(.input)))' orders.json
table_gap() {
    local rc=0
    git show HEAD:contracts.toml | sed "$1" >contracts.toml
    "${campaign[@]}" >rejected.json || rc=$?
    test "$rc" = 1
    jq -e --arg reason "$2" '.assessment.gaps | any(contains($reason))' rejected.json
}
table_gap 's/expectations.positive/expectations.other/' 'other missing required Rust predicate'
table_gap 's/rows = 3/rows = 2/' 'expected 2 distinct rows and controls'
table_gap 's/"left", "right"/"right", "left"/' 'before rust-dev computed integer ranks'
table_gap 's/zero_anchored = true/zero_anchored = false/' 'positive rust-dev computed integer ranks'

# Multiple definitions from a repeated attribute cannot satisfy a floor
# requiring multiple independent source annotations.
git restore contracts.toml
cat >src/lib.rs <<'R'
macro_rules! identity {
    ($name:ident) => {
        #[cpp_contracts_macros::contract(ensures(result == input))]
        pub fn $name(input: bool) -> bool { input }
    };
}
identity!(first);
identity!(second);
R
sed -i '/^\[rust_checks.expectations/,$d' contracts.toml
printf '\n[rust_checks]\nmin_annotations = 1\ndeny_unwind = true\n' >>contracts.toml
annotations=("${cli[@]}" verify --manifest-path "$work/Cargo.toml" --all-targets --cargo-check
    --check-error-sources --target-dir "$work/build" --profile rust-dev)
"${annotations[@]}" >annotations.json
jq -e '(.rust_builds[0].direct_contracts | length) == 2 and
       (.rust_builds[0].direct_contracts | [.[]] | unique | length) == 1' annotations.json
sed -i 's/min_annotations = 1/min_annotations = 2/' contracts.toml
rc=0
"${annotations[@]}" >annotations.json 2>failure.log || rc=$?
test "$rc" = 1
grep -F '1 distinct annotations, requires 2' failure.log
sed -i 's/min_annotations = 2/min_annotations = 1/' contracts.toml
cat >>src/lib.rs <<'R'
#[cpp_contracts_macros::contract(exits(unwind))]
pub fn cleanup() {}
R
rc=0
"${annotations[@]}" >annotations.json 2>failure.log || rc=$?
test "$rc" = 1
grep -F 'exits(unwind) is forbidden' failure.log

# Pin the expected failure to the independently extracted compiler ID.
git restore contracts.toml
sed -i '/^\[rust_checks.expectations/,$d' contracts.toml
cat >src/lib.rs <<'R'
#[cpp_contracts_macros::contract(ensures(result == a))]
pub fn identity(a:bool) -> bool { a }
#[cfg(negative)]
#[cpp_contracts_macros::contract(ensures(result == a))]
pub fn inverted(a:bool) -> bool { !a }
R
rc=0
"${cli[@]}" verify --manifest-path "$work/Cargo.toml" --package policy --profile rust-dev \
    --cfg negative --json >variant.json || rc=$?
test "$rc" = 1
broken=$(jq -er '.verdicts[] | select(.qualified_name == "policy::inverted" and .proof_status == "violated") | .target_id' variant.json)
cat >>contracts.toml <<T
[rust_mutations.invert]
package = "policy"
profile = "rust-dev"
cfg = "negative"
functional = ["$broken"]
T
controls=("${cli[@]}" mutate --rust-group invert --json)
"${controls[@]}" >controls.json || { cat controls.json; exit 1; }
jq -e --arg id "$broken" '.passed and .controls[0].target == $id' controls.json
"${controls[@]}" --replay controls.json >again.json
cmp controls.json again.json
sed 's/"passed": true/"passed": false/' controls.json >altered.json
reject 'differs from fresh replay' "${controls[@]}" --replay altered.json
cp src/lib.rs ordinary.rs
sed -i '1i#[cfg(not(negative))]' src/lib.rs
rc=0
"${controls[@]}" >missing.json || rc=$?
test "$rc" = 1
jq -e '.passed == false and any(.failures[]; contains("cfg variant removed rustc:"))' missing.json
mv ordinary.rs src/lib.rs
sed -i 's/functional = /progress = /' contracts.toml
rc=0
"${controls[@]}" >rejected.json || rc=$?
test "$rc" = 1
jq -e '.passed == false and any(.failures[]; contains("expected progress violation=true"))' rejected.json
sed -i 's/-> bool { a }/-> bool { !a }/' src/lib.rs
reject 'invalid control baseline' "${controls[@]}"
