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
