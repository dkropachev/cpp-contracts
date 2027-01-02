//! A bit of a pointwise integer operation depends only on the corresponding
//! bits of its arguments. Extract those expressions independently from HIR
//! and each MIR graph. The proof ranges over both possible values of each
//! bit, with no restrictions on the arguments or choice of bit position.
use contracts_exec::rust_m2::{
    self, ObservedLlvmDefinition, PreservationExpr as Expr, PreservationProgram as Program,
    RustLlvmClaimInput, RustLlvmPartitionFile, RustLtoMode, RustMachineObjectInput, RustMemoryKind,
    RUST_BASELINE_X86_FEATURES, RUST_X86_64_LINUX_DATALAYOUT,
};
use contracts_frontend_rust::RawRustFunction;
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex, sha256_bytes};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::fmt::Write;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Claim {
    definition: String,
    name: String,
    source_sha256: String,
    ty: String,
    source: Value,
    mir: Value,
    optimized: Value,
    settings: Value,
    units: Vec<String>,
    partitions: Vec<String>,
    llvm_paths: Vec<PathBuf>,
    lto: RustLtoMode,
    symbol: String,
    llvm: Option<Llvm>,
    machine: Option<RustMachineObjectInput>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Llvm {
    partition_sha256: String,
    emitted: ObservedLlvmDefinition,
}

fn bit_op(op: &str, a: &str, b: &str) -> Option<String> {
    match op {
        "or" => Some(format!("({a} || {b})")),
        "and" => Some(format!("({a} && {b})")),
        "xor" => Some(format!("(not (beq {a} {b}))")),
        _ => None,
    }
}

fn hir(source: &Value, ty: &str) -> Option<String> {
    let [a, b] = source["parameters"].as_array()?.as_slice() else {
        return None;
    };
    let body = &source["body"];
    let tail = &body["tail"];
    if !body["statements"].as_array()?.is_empty()
        || [a, b, body, tail, &tail["left"], &tail["right"]]
            .iter()
            .any(|v| v["type"] != ty)
        || tail.as_object()?.len() != 4
    {
        return None;
    }
    let args = [
        a["binding"]["local"].as_u64()?,
        b["binding"]["local"].as_u64()?,
    ];
    if args[0] == args[1] {
        return None;
    }
    let read = |v: &Value| {
        if v.as_object()?.len() != 2 {
            return None;
        }
        let id = v["local"].as_u64()?;
        args.iter().position(|&x| x == id).map(|i| ["x", "y"][i])
    };
    let op = match tail["binary"].as_str()? {
        "|" => "or",
        "&" => "and",
        "^" => "xor",
        _ => return None,
    };
    bit_op(op, read(&tail["left"])?, read(&tail["right"])?)
}

fn local(place: &Value) -> Option<usize> {
    let [id] = place.as_array()?.as_slice() else {
        return None;
    };
    id.as_u64()?.try_into().ok()
}

fn read_operand(value: &Value, env: &mut [Option<String>]) -> Option<String> {
    if value.as_object()?.len() != 1 {
        return None;
    }
    if let Some(place) = value.get("copy") {
        env.get(local(place)?)?.clone()
    } else {
        env.get_mut(local(&value["move"])?)?.take()
    }
}

fn mir(graph: &Value, ty: &str, definition: &str, optimized: bool) -> Option<String> {
    let (query, phase) = if optimized {
        ("instance_mir", "Runtime(Optimized)")
    } else {
        (
            "mir_drops_elaborated_and_const_checked",
            "Runtime(PostCleanup)",
        )
    };
    let [block] = graph["blocks"].as_array()?.as_slice() else {
        return None;
    };
    let types = graph["types"].as_array()?;
    let layouts = graph["layouts"].as_array()?;
    let bytes = ty.get(1..)?.parse::<u64>().ok()? / 8;
    if graph["query"] != query
        || graph["phase"] != phase
        || graph["def_hash"] != definition
        || graph["arguments"] != 2
        || !graph["closures"].as_array()?.is_empty()
        || !graph["inlined"].as_array()?.is_empty()
        || block["kind"] != "return"
        || block["block"] != 0
        || block["cleanup"] != false
        || !block["successors"].as_array()?.is_empty()
        || types.len() < 3
        || types.len() != layouts.len()
        || types.iter().any(|t| t != ty)
        || layouts
            .iter()
            .any(|l| l["size"] != bytes || l["align"] != bytes)
    {
        return None;
    }
    let mut env = vec![None; types.len()];
    env[1] = Some("x".to_owned());
    env[2] = Some("y".to_owned());
    // Only locals without storage markers live for the entire body. This
    // fragment admits one block, so the statement order is the only path.
    let statements = block["statements"].as_array()?;
    let mut live = vec![true; types.len()];
    let marker = |s: &Value| {
        let allocation = s.get("storage_live");
        let slot = allocation.or_else(|| s.get("storage_dead"))?.as_u64()?;
        Some((usize::try_from(slot).ok()?, allocation.is_some()))
    };
    for (slot, _) in statements.iter().filter_map(marker) {
        if slot < 3 {
            return None;
        }
        *live.get_mut(slot)? = false;
    }
    let mut operations = 0;
    for statement in statements {
        if let Some((id, allocated)) = marker(statement) {
            if statement.as_object()?.len() != 1 || live[id] == allocated {
                return None;
            }
            live[id] = allocated;
            *env.get_mut(id)? = None;
            continue;
        }
        if statement.as_object()?.len() != 2 {
            return None;
        }
        let dest = local(&statement["dest"])?;
        if !*live.get(dest)? {
            return None;
        }
        let v = &statement["value"];
        let expr = if let Some(op) = v.get("operation") {
            operations += 1;
            if operations > 1 || v["type"] != ty || v.as_object()?.len() != 3 {
                return None;
            }
            let op = match op.as_str()? {
                "BitOr" => "or",
                "BitAnd" => "and",
                "BitXor" => "xor",
                _ => return None,
            };
            let [a, b] = v["args"].as_array()?.as_slice() else {
                return None;
            };
            bit_op(op, &read_operand(a, &mut env)?, &read_operand(b, &mut env)?)?
        } else {
            read_operand(v, &mut env)?
        };
        *env.get_mut(dest)? = Some(expr);
    }
    if operations != 1 {
        return None;
    }
    env[0].take()
}

impl Claim {
    pub(super) fn llvm_identity(&self, definition: &str) -> Option<(&str, &str)> {
        (self.definition == definition).then_some((&self.llvm.as_ref()?.emitted.unit, &self.symbol))
    }

    pub(super) fn has_machine_proof(&self) -> bool {
        self.machine.is_some() && self.llvm.is_some()
    }

    pub(super) fn machine(&self) -> Option<&RustMachineObjectInput> {
        self.machine.as_ref()
    }

    pub(super) fn source_and_image(&self, code: &[u8], profile: &str) -> Result<(String, String), String> {
        let mut loaded = self.machine.clone().ok_or("missing object proof")?;
        loaded.text_bytes = code.to_vec();
        loaded.function.raw_bytes = code.to_vec();
        loaded.function.bytes_sha256 = sha256_bytes(code);
        let [hir, _, _] = self.expressions().ok_or("missing source relation")?;
        Ok((hir, self.machine_expression(&loaded, profile)?))
    }

    pub(super) fn capture(f: &RawRustFunction) -> Option<Self> {
        let p = &f.preservation;
        if f.is_generic
            || f.is_async
            || f.is_unsafe
            || !f.dependencies.is_empty()
            || f.mir_safety["has_unsafe_block"] != false
            || f.parameters.len() != 2
            || f.parameters.iter().any(|a| a.ty != f.result_type)
            || p["abi"] != "Rust"
        {
            return None;
        }
        let claim = Self {
            definition: f.def_hash.clone(),
            name: f.qualified_name.clone(),
            source_sha256: sha256_bytes(f.source_text.as_ref()?.as_bytes()),
            ty: f.result_type["source_type"].as_str()?.to_owned(),
            source: p["source"].clone(),
            mir: p["mir"].clone(),
            optimized: p["optimized"].clone(),
            settings: p["settings"].clone(),
            units: serde_json::from_value(p["units"].clone()).ok()?,
            partitions: serde_json::from_value(p["partitions"].clone()).ok()?,
            llvm_paths: serde_json::from_value(p["llvm_paths"].clone()).ok()?,
            lto: serde_json::from_value(p["lto"].clone()).ok()?,
            symbol: p["symbol"].as_str()?.to_owned(),
            llvm: None,
            machine: None,
        };
        claim.expressions()?;
        Some(claim)
    }

    fn expressions(&self) -> Option<[String; 3]> {
        if !matches!(
            self.ty.as_str(),
            "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64"
        ) || self.definition.is_empty()
            || self.name.is_empty()
            || self.symbol.is_empty()
            || self.units.is_empty()
            || self
                .units
                .iter()
                .any(|u| u.is_empty() || !self.partitions.contains(u))
            || self.partitions.len() != self.llvm_paths.len()
            || self.settings["cpu"] != "x86-64"
            || self.settings["features"] != ""
            || !matches!(
                (
                    self.settings["opt_level"].as_str()?,
                    self.settings["mir_opt_level"].as_u64()?
                ),
                ("No", 1) | ("Default" | "Aggressive" | "Less" | "Size" | "SizeMin", 2)
            )
            || !is_valid_sha256_hex(&self.source_sha256)
            || !self.settings["mir_enable_passes"].as_array()?.is_empty()
            || !self.settings["inline_mir"].is_null()
            || self.settings["target_layout"].as_str()?.is_empty()
        {
            return None;
        }
        Some([
            hir(&self.source, &self.ty)?,
            mir(&self.mir, &self.ty, &self.definition, false)?,
            mir(&self.optimized, &self.ty, &self.definition, true)?,
        ])
    }
}

pub(super) fn append(
    source: &mut String,
    profiles: &[super::RustM2ProfileEvidence],
) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for profile in profiles {
        // Cover all build inputs and emitted artifacts, even in a profile
        // where no standalone definition qualifies for a semantic proof.
        let digest = canonical_json_sha256(profile).map_err(|e| e.to_string())?;
        writeln!(source, "-- profile {digest}").unwrap();
        let mut definitions = std::collections::BTreeSet::new();
        for claim in &profile.source_to_optimized {
            if !definitions.insert(&claim.definition) {
                return Err("duplicate MIR correspondence".into());
            }
            let [hir, mir, opt] = claim.expressions().ok_or("invalid MIR correspondence")?;
            let hash = canonical_json_sha256(&(&digest, claim)).map_err(|e| e.to_string())?;
            let mut stages = vec![
                ("drops", &hir, &mir),
                ("optimized", &mir, &opt),
                ("composed", &hir, &opt),
            ];
            let ir;
            let obj;
            if let Some(llvm) = &claim.llvm {
                ir = claim.llvm_expression(llvm)?;
                stages.push(("llvm", &opt, &ir));
                if let Some(machine) = &claim.machine {
                    if profile.rlib_sha256.is_none() {
                        return Err("missing machine archive".into());
                    }
                    obj = claim.machine_expression(machine, &profile.profile)?;
                    stages.push(("object", &ir, &obj));
                    stages.push(("source_object", &hir, &obj));
                }
            } else if claim.machine.is_some() {
                return Err("missing LLVM evidence".into());
            }
            for (stage, left, right) in stages {
                let name = format!("{stage}_{hash}");
                writeln!(
                    source,
                    "\npub {name} : (x y : Bool) → {left} ≡ {right}\n{name} x y = refl"
                )
                .unwrap();
                names.push(format!("rust_m2_cert.{name}"));
            }
        }
    }
    Ok(names)
}

// Interpret the two independent lowerers' typed results. A guard, store,
// additional exit, uninitialized register or narrowing needs its own proof.
fn bit_expression(program: &Program) -> Result<String, String> {
    let value = match program {
        Program::Assign { slot, value, next } if matches!(next.as_ref(), Program::MirExit { status: 0, value: Expr::Parameter {slot: out} } if out == slot) => {
            value
        }
        Program::MirExit { status: 0, value } => value,
        _ => return Err(format!("unsupported bitwise program {program:?}")),
    };
    let (op, left, right) = match value {
        Expr::UnionBits { lhs, rhs } => ("or", lhs, rhs),
        Expr::Mask { lhs, rhs } => ("and", lhs, rhs),
        Expr::XorBits { lhs, rhs } => ("xor", lhs, rhs),
        _ => return Err(format!("unsupported bitwise expression {value:?}")),
    };
    let argument = |expr: &Expr| match expr {
        Expr::Parameter { slot } if *slot == rust_m2::llvm::SLOT_FIRST_ARG => Ok("x"),
        Expr::Parameter { slot } if *slot == rust_m2::llvm::SLOT_FIRST_ARG + 1 => Ok("y"),
        _ => Err("non-input operand"),
    };
    bit_op(op, argument(left)?, argument(right)?).ok_or_else(|| "unsupported operation".into())
}

impl Claim {
    fn llvm_input(&self) -> RustLlvmClaimInput {
        RustLlvmClaimInput {
            claim_name: self.definition.clone(),
            symbol: self.symbol.clone(),
            abi: "Rust".into(),
            lto: self.lto,
            units: self.units.clone(),
            inline_sites: vec![],
            signature_types: vec![self.ty.clone(); 3],
            memory: RustMemoryKind::None,
            buffer_geometry: None,
            has_requires: false,
            has_writes: false,
        }
    }

    fn llvm_expression(&self, llvm: &Llvm) -> Result<String, String> {
        let e = &llvm.emitted;
        if !is_valid_sha256_hex(&llvm.partition_sha256)
            || e.symbol != self.symbol
            || self.units != [e.unit.clone()]
            || e.body_sha256 != sha256_bytes(e.body.as_bytes())
            || self.settings["target_layout"] != RUST_X86_64_LINUX_DATALAYOUT
        {
            return Err("wrong LLVM partition, symbol, digest or layout".into());
        }
        let module = contracts_exec::llvm_ir::parse_llvm_ir(&format!("{}\n{}", e.context, e.body))
            .map_err(|e| e.to_string())?;
        if module.functions.len() != 1
            || module.target_triple.as_deref() != Some("x86_64-unknown-linux-gnu")
            || module.target_datalayout.as_deref() != Some(RUST_X86_64_LINUX_DATALAYOUT)
            || module.source_filename.as_ref() != Some(&e.unit)
            || !module.module_asm.is_empty()
            || !module.aliases.is_empty()
        {
            return Err("wrong LLVM module".into());
        }
        let function = module
            .functions
            .get(&self.symbol)
            .ok_or("missing LLVM definition")?;
        let mut checks = vec![];
        let checked =
            rust_m2::lower_rust_llvm_body(function, &module, &self.llvm_input(), &mut checks, None)
                .map_err(|e| e.to_string())?;
        if checked.basic_block_count != 1
            || !checked.called_leaves.is_empty()
            || checks.iter().any(|(a, b)| a != b)
            || function.blocks[0].instructions.len() != 2
        {
            return Err("unexpected control flow or layout in LLVM definition".into());
        }
        bit_expression(&checked.program)
    }

    fn machine_expression(
        &self,
        m: &RustMachineObjectInput,
        profile: &str,
    ) -> Result<String, String> {
        if m.claim_name != self.definition
            || self.units != [m.unit.clone()]
            || m.function.name != self.symbol
            || !is_valid_sha256_hex(&m.object_sha256)
            || m.memory != RustMemoryKind::None
            || m.has_requires
            || m.has_writes
            || m.signature_types != vec![self.ty.clone(); 3]
            || !m.function.relocations.is_empty()
            || m.function
                .file_offset
                .checked_add(m.text_bytes.len())
                .is_none_or(|end| end > m.object_size)
        {
            return Err("mismatched object definition or ABI".into());
        }
        let result =
            rust_m2::verify_rust_machine_function(m, profile).map_err(|e| e.to_string())?;
        if result.abi.return_paths != 1
            || result.abi.dead_panic_paths != 0
            || !result.abi.calls.is_empty()
            || !result.abi.unresolved_symbols.is_empty()
        {
            return Err("unexpected object control flow".into());
        }
        bit_expression(&result.program)
    }
}

/// Capture the inputs to direct correspondence independently of rustc's
/// session-specific crate hashes in the call and drop safety graphs. No
/// call or drop can occur in the supported HIR or either MIR graph.
pub(super) fn compiler_digest(
    raw: &contracts_frontend_rust::RawDriverExtraction,
    driver: &str,
) -> Result<String, String> {
    let definitions: Vec<_> = raw
        .functions
        .iter()
        .map(|f| {
            (
                &f.def_hash,
                &f.qualified_name,
                &f.source,
                &f.source_text,
                &f.contract_docs,
                &f.parameters,
                &f.result_type,
                &f.dependencies,
                &f.preservation,
                f.is_generic,
                f.is_async,
                f.is_unsafe,
                &f.mir_safety["has_unsafe_block"],
            )
        })
        .collect();
    canonical_json_sha256(&(
        driver,
        &raw.driver_version,
        &raw.target_triple,
        &raw.rustc_args,
        &raw.cfg,
        &raw.features,
        &raw.crate_name,
        &raw.mir_stage,
        &raw.opt_level,
        &raw.panic,
        raw.overflow_checks,
        raw.debug_assertions,
        raw.pointer_width,
        &raw.codegen_instances,
        definitions,
    ))
    .map_err(|e| e.to_string())
}

// Only paths under this invocation's private Cargo target directory vary
// between clean builds. Leave source, dependency identities and flags intact.
pub(super) fn relativize_outputs(
    raw: &mut contracts_frontend_rust::RawDriverExtraction,
    target: &Path,
) -> Result<(), String> {
    for arg in &mut raw.rustc_args {
        let (prefix, value) = arg
            .split_once('=')
            .map_or((None, arg.as_str()), |(p, v)| (Some(p), v));
        if let Ok(path) = Path::new(value).strip_prefix(target) {
            let normalized = format!("$TARGET/{}", path.display());
            *arg = match prefix {
                Some(p) => format!("{p}={normalized}"),
                None => normalized,
            };
        }
    }
    for func in &mut raw.functions {
        if let Some(paths) = func
            .preservation
            .get_mut("llvm_paths")
            .and_then(Value::as_array_mut)
        {
            for path in paths {
                let name = path.as_str().ok_or("invalid compiler output path")?;
                *path = Value::String(
                    Path::new(name)
                        .strip_prefix(target)
                        .map_err(|_| "compiler output outside private build directory")?
                        .to_str()
                        .ok_or("invalid UTF-8 in LLVM path")?
                        .to_owned(),
                );
            }
        }
    }
    Ok(())
}

pub(super) fn observe(
    claims: &mut [Claim],
    target: &Path,
    files: &[PathBuf],
    archive: &Path,
    started: u128,
    profile: &str,
) -> Result<(), String> {
    let inputs: Vec<_> = claims
        .iter()
        .filter(|c| {
            c.units.len() == 1
                && c.settings["opt_level"] == "No"
                && c.lto == RustLtoMode::Off
                && matches!(c.ty.as_str(), "i64" | "u64")
        })
        .map(Claim::llvm_input)
        .collect();
    if inputs.is_empty() {
        return Ok(());
    }
    let owner = &claims[0];
    let mut paths: Vec<_> = owner
        .llvm_paths
        .iter()
        .map(|path| target.join(path))
        .collect();
    paths.sort();
    if paths != files
        || claims
            .iter()
            .any(|c| c.llvm_paths != owner.llvm_paths || c.partitions != owner.partitions)
    {
        return Err("LLVM files disagree with compiler partition inventory".into());
    }
    let parts: Vec<_> = owner
        .partitions
        .iter()
        .zip(&owner.llvm_paths)
        .map(|(unit, path)| RustLlvmPartitionFile {
            unit: unit.clone(),
            path: target.join(path),
        })
        .collect();
    let observed = rust_m2::observe_rust_llvm_partitions(&inputs, &parts, target, started)
        .map_err(|e| e.to_string())?;
    let bytes = contracts_schema::read_regular_bytes(archive).map_err(|e| e.to_string())?;
    let members = rust_m2::parse_rlib_members(&bytes).map_err(|e| e.to_string())?;
    for claim in claims {
        let Some(defs) = observed.claim_definitions.get(&claim.definition) else {
            continue;
        };
        let [def] = defs.as_slice() else {
            // rustc can assign an always-inline callee a partition even
            // though only its callers survive as LLVM definitions. Keep
            // its MIR proof and leave its own LLVM and object rows open.
            if defs.is_empty() && claim.settings["always_inline"] == true {
                continue;
            }
            return Err(format!(
                "missing or ambiguous LLVM instance {}",
                claim.symbol
            ));
        };
        let llvm = Llvm {
            partition_sha256: observed.partition_sha256s[&def.unit].clone(),
            emitted: def.clone(),
        };
        claim.llvm_expression(&llvm)?;
        claim.llvm = Some(llvm);
        let suffix = format!(".{}.rcgu.o", def.unit);
        let mut names = members.keys().filter(|n| n.ends_with(&suffix));
        let name = names.next().ok_or("missing codegen unit in rlib")?;
        if names.next().is_some() {
            return Err("ambiguous codegen unit in rlib".into());
        }
        let (_, obj) =
            rust_m2::extract_rlib_object_member(&bytes, name).map_err(|e| e.to_string())?;
        let function = obj
            .functions
            .get(&claim.symbol)
            .ok_or("absent object symbol")?
            .clone();
        let machine = RustMachineObjectInput {
            claim_name: claim.definition.clone(),
            unit: def.unit.clone(),
            cpu: claim.settings["cpu"].as_str().ok_or("missing CPU")?.into(),
            features: RUST_BASELINE_X86_FEATURES
                .iter()
                .map(|s| s.to_string())
                .collect(),
            object_size: obj.file_size,
            object_sha256: obj.object_sha256,
            text_bytes: function.raw_bytes.clone(),
            function,
            signature_types: vec![claim.ty.clone(); 3],
            memory: RustMemoryKind::None,
            has_requires: false,
            has_writes: false,
        };
        claim.machine_expression(&machine, profile)?;
        claim.machine = Some(machine);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exec_cmd::{
        check_rust_matrix, replay_rust_m2_antt_certificate, run_rust_m2_pipeline,
        validate_rust_m2_receipt,
    };

    #[test]
    #[ignore = "requires the pinned compiler driver and both AnTT kernels"]
    fn changes_to_optimized_mir_invalidate_the_correspondence() {
        let work = tempfile::tempdir().unwrap();
        let root = work.path();
        std::fs::create_dir(root.join("src")).unwrap();
        std::fs::write(
            root.join("Cargo.toml"),
            "[package]\nname = 'algebra'\nversion = '0.1.0'\nedition = '2021'\n",
        )
        .unwrap();
        std::fs::write(
            root.join("src/lib.rs"),
            "pub fn combine(a: u64, b: u64) -> u64 { a ^ b }\n",
        )
        .unwrap();
        assert!(std::process::Command::new("cargo")
            .args(["generate-lockfile", "--offline"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());
        let cfg = contracts_schema::parse_config_str(
            r#"
schema_version = 1
[project]
name = "algebra"
language = "rust"
source_roots = ["src"]
[toolchain]
image = "example/verification"
lock_file = "environment/toolchain.lock.json"
antt_kernel = "both"
allow_axioms = false
allow_holes = false
[boundaries]
registry = "contracts/boundaries.toml"
[profiles.debug]
cargo_profile = "dev"
[rust_artifacts.algebra]
min_object_proofs.debug = 1
"#,
        )
        .unwrap();
        let tc = contracts_antt::AnTTToolchain::discover().unwrap();
        let mut report = run_rust_m2_pipeline(
            Some(&cfg),
            root,
            Path::new("Cargo.toml"),
            "algebra",
            &["debug".into()],
            &[],
            false,
            None,
            Some(&tc),
        )
        .unwrap();
        validate_rust_m2_receipt(&report).unwrap();
        let matrix = serde_json::to_value(&report).unwrap();
        let failures = check_rust_matrix(root, &cfg, Some(&matrix)).unwrap();
        assert!(failures.is_empty(), "{failures:?}");
        // Both checksums are valid. The local tool and its resulting receipt
        // must still be the ones used for this exact claim.
        let mut substituted = report.clone();
        let certificate = substituted.antt_receipt.as_mut().unwrap();
        certificate.tools.antt_sha256 = sha256_bytes(b"different executable");
        certificate.receipt_sha256 = certificate.compute_sha256().unwrap();
        substituted.receipt_sha256.clear();
        substituted.receipt_sha256 = canonical_json_sha256(&substituted).unwrap();
        validate_rust_m2_receipt(&substituted).unwrap();
        let changed = serde_json::to_value(&substituted).unwrap();
        assert!(check_rust_matrix(root, &cfg, Some(&changed))
            .unwrap_err()
            .contains("differs from fresh artifact replay"));
        replay_rust_m2_antt_certificate(&tc, &report.profiles).unwrap();
        for mutate_machine in [false, true] {
            let mut stale = report.clone();
            let claim = stale
                .profiles
                .iter_mut()
                .flat_map(|p| &mut p.source_to_optimized)
                .find(|c| c.machine.is_some())
                .expect("no standalone object correspondence");
            if mutate_machine {
                // Change the opcode of the bitwise instruction in the live function.
                let m = claim.machine.as_mut().unwrap();
                let decoded = contracts_exec::target_x86_64::decode_x86_64_function(
                    &m.text_bytes,
                    &[],
                    &m.features,
                    false,
                )
                .unwrap();
                let insn = decoded
                    .instructions
                    .iter()
                    .find(|i| matches!(i.mnemonic.as_str(), "and" | "or" | "xor"))
                    .unwrap();
                let opcode = &mut m.text_bytes[insn.next_offset() - 2];
                *opcode = match *opcode {
                    0x09 => 0x21,
                    0x0b => 0x23,
                    0x21 | 0x31 => 0x09,
                    0x23 | 0x33 => 0x0b,
                    other => panic!("unexpected opcode {other:x}"),
                };
                m.function.bytes_sha256 = sha256_bytes(&m.text_bytes);
            } else {
                let e = &mut claim.llvm.as_mut().unwrap().emitted;
                let op = [" or ", " and ", " xor "]
                    .into_iter()
                    .find(|op| e.body.contains(op))
                    .unwrap();
                e.body = e
                    .body
                    .replacen(op, if op == " or " { " and " } else { " or " }, 1);
                e.body_sha256 = sha256_bytes(e.body.as_bytes());
            }
            stale.receipt_sha256.clear();
            stale.receipt_sha256 = canonical_json_sha256(&stale).unwrap();
            assert!(validate_rust_m2_receipt(&stale).is_err());
            // The changed program is well-formed. It fails equality in AnTT.
            super::super::rust_accounting_project(&stale.profiles).unwrap();
            assert!(replay_rust_m2_antt_certificate(&tc, &stale.profiles).is_err());
        }
        let mut stale = report.clone();
        stale.profiles.last_mut().unwrap().cfgs.push("stale".into());
        stale.receipt_sha256.clear();
        stale.receipt_sha256 = canonical_json_sha256(&stale).unwrap();
        assert!(validate_rust_m2_receipt(&stale).is_err());
        let mut stale = report.clone();
        stale.profiles[0].target_triple.clear();
        stale.receipt_sha256.clear();
        stale.receipt_sha256 = canonical_json_sha256(&stale).unwrap();
        assert!(validate_rust_m2_receipt(&stale).is_err());
        let claim = report
            .profiles
            .iter_mut()
            .flat_map(|p| &mut p.source_to_optimized)
            .next()
            .expect("no directly emitted bitwise definition");
        let mut missing = claim.clone();
        missing.units.clear();
        assert!(missing.expressions().is_none());
        let mut mismatched = claim.clone();
        mismatched.optimized["def_hash"] = Value::Null;
        assert!(mismatched.expressions().is_none());
        for write_after_dead in [false, true] {
            let mut invalid = claim.clone();
            let stmts = invalid.mir["blocks"][0]["statements"]
                .as_array_mut()
                .unwrap();
            let i = stmts
                .iter()
                .position(|s| s.get("storage_live").is_some())
                .expect("unoptimized MIR has a temporary");
            let id = stmts[i]["storage_live"].clone();
            if write_after_dead {
                stmts.insert(i + 1, serde_json::json!({"storage_dead": id}));
            } else {
                stmts.remove(i);
            }
            assert!(invalid.expressions().is_none());
        }
        let op = claim.optimized["blocks"][0]["statements"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find_map(|stmt| stmt.get_mut("value")?.get_mut("operation"))
            .unwrap();
        *op = Value::String(if *op == "BitOr" { "BitAnd" } else { "BitOr" }.to_owned());
        let [hir, mir, opt] = claim.expressions().unwrap();
        assert_eq!(hir, mir);
        assert_ne!(mir, opt);
        report.receipt_sha256.clear();
        report.receipt_sha256 = canonical_json_sha256(&report).unwrap();
        assert!(validate_rust_m2_receipt(&report).is_err());
        assert!(replay_rust_m2_antt_certificate(&tc, &report.profiles).is_err());
    }
}
