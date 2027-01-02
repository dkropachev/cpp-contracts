//! Compile the real binary in the same private Cargo directory as the
//! checked archive. No harness, exported shim or generated entry is used.
use super::{lowering, object, paths, RustM2ProfileEvidence};
use contracts_exec::rust_m2::{
    loaded::{self, Entry, Fragment, Image, Inputs, Outcome},
    parse_rlib_members, RlibMember,
};
use contracts_frontend_rust::{
    build_driver_plan, execute_driver_plan, generate_random_nonce, DriverConfig,
    DriverInvocationPlan, RustTargetKind,
};
use contracts_schema::{
    canonical_json_sha256, read_regular_bytes, read_regular_to_string, sha256_bytes, ProofStatus,
};
use std::{collections::BTreeMap, fmt::Write, path::Path};

pub(super) type Images = BTreeMap<String, Image>;

fn read(path: &Path) -> Result<Vec<u8>, String> {
    read_regular_bytes(path).map_err(|e| e.to_string())
}

fn pointwise<'a>(
    profile: &'a RustM2ProfileEvidence,
    item: &paths::Instance,
) -> Option<&'a lowering::Claim> {
    profile.source_to_optimized.iter().find(|p| {
        p.llvm_identity(&item.definition) == Some((&item.unit, &item.symbol))
            && p.has_machine_proof()
    })
}

fn fragments<'a>(
    profile: &'a RustM2ProfileEvidence,
    members: &'a BTreeMap<String, RlibMember>,
) -> Result<Vec<Fragment<'a>>, String> {
    profile
        .llvm_instances
        .iter()
        .zip(&profile.llvm_to_machine)
        .map(|(item, record)| {
            let proved = if let Some(m) = pointwise(profile, item).and_then(|p| p.machine()) {
                let suffix = format!(".{}.rcgu.o", item.unit);
                let mut owners = members.values().filter(|m| m.name.ends_with(&suffix));
                let member = owners.next().ok_or("missing linked object")?;
                if owners.next().is_some()
                    || member.sha256 != m.object_sha256
                    || member.size != m.object_size
                {
                    return Err(format!("wrong object owner for {}", item.symbol));
                }
                Some((member, &m.function, m.text_bytes.as_slice()))
            } else if let Some(code) = object::proved_code(record) {
                if members.get(&code.member.name) != Some(&code.member) {
                    return Err(format!("wrong archive for {}", item.symbol));
                }
                Some((&code.member, &code.function, code.text.as_slice()))
            } else {
                None
            };
            Ok(Fragment {
                definition: &item.definition,
                unit: &item.unit,
                symbol: &item.symbol,
                proved,
            })
        })
        .collect()
}

pub(super) fn build(
    profile: &RustM2ProfileEvidence,
    config: &DriverConfig,
    library: &DriverInvocationPlan,
    archive: &Path,
    bin: &str,
) -> Result<Image, String> {
    let mut config = config.clone();
    let (owner, name) = bin.split_once('/').ok_or("expected package/bin")?;
    config.packages = vec![owner.into()];
    config.target_kind = RustTargetKind::Bin(name.to_owned());
    let target = &config.target_dir;
    let out = target.join(format!("linked-{}", sha256_bytes(bin.as_bytes())));
    std::fs::create_dir(&out).map_err(|e| e.to_string())?;
    let mut plan = build_driver_plan(
        &config,
        library.driver.clone(),
        out.join("extraction.json"),
        generate_random_nonce().map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    for (key, value) in &library.env {
        plan.env.entry(key.clone()).or_insert_with(|| value.clone());
    }
    plan.env
        .insert("CPP_CONTRACTS_RUST_LINK".into(), "1".into());
    let build = plan
        .args
        .iter_mut()
        .find(|s| s.as_str() == "build")
        .ok_or("missing cargo build")?;
    *build = "rustc".into();
    plan.args.extend([
        "--".into(),
        "-Csave-temps".into(),
        "-Clink-arg=-Wl,--emit-relocs".into(),
    ]);
    for (flag, file) in [
        ("-Map", "map"),
        ("--print-gc-sections", "discard"),
        ("--dependency-file", "inputs"),
    ] {
        plan.args.push(format!(
            "-Clink-arg=-Wl,{flag}={}",
            out.join(file).display()
        ));
    }
    let mut received = execute_driver_plan(&plan, &config.profile).map_err(|e| e.to_string())?;
    let raw = &mut received.extraction;
    if raw.target_triple != profile.target_triple
        || !raw
            .rustc_args
            .windows(2)
            .any(|a| a == ["--crate-type", "bin"])
        // Transitive consumers need not have a direct --extern. The link
        // dependencies must include this exact archive in both cases.
        || owner == profile.package && !raw.rustc_args.windows(2).any(|a| {
            a[0] == "--extern"
                && a[1]
                    .split_once('=')
                    .is_some_and(|(_, v)| Path::new(v) == archive)
        })
    {
        return Err("binary did not import this profile's archive".into());
    }
    let mut outputs = raw
        .codegen_outputs
        .iter()
        .map(Path::new)
        .filter(|p| p.extension().is_none());
    let binary = outputs
        .next()
        .ok_or("missing linked compiler output")?
        .to_owned();
    let path = binary
        .strip_prefix(target)
        .map_err(|_| "binary outside Cargo target")?
        .to_owned();
    if outputs.next().is_some()
        || path
            .components()
            .any(|p| !matches!(p, std::path::Component::Normal(_)))
    {
        return Err("ambiguous or invalid linked compiler output".into());
    }
    lowering::relativize_outputs(raw, target)?;
    let compiler = lowering::compiler_digest(raw, &plan.driver.sha256)?;
    let items = raw
        .codegen_instances
        .take()
        .ok_or("no binary compiler inventory")?;
    let mut roots = raw
        .functions
        .iter()
        .filter(|f| f.preservation.get("linked_entry").is_some());
    let root = roots.next().ok_or("missing rustc entry")?;
    let mut owners = items.iter().filter(|(_, _, d)| d == &root.def_hash);
    let (unit, symbol, definition) = owners.next().ok_or("missing entry instance")?;
    if owners.next().is_some() || roots.next().is_some() {
        return Err("ambiguous entry point".into());
    }
    let entry = Entry {
        definition: definition.clone(),
        symbol: symbol.clone(),
        unit: unit.clone(),
        inlined: serde_json::from_value(root.preservation["linked_entry"].clone())
            .map_err(|e| e.to_string())?,
        dependencies: root
            .dependencies
            .iter()
            .map(|d| d.def_hash.clone())
            .collect(),
    };
    let bytes = read(archive)?;
    if Some(sha256_bytes(&bytes)) != profile.rlib_sha256 {
        return Err("link rebuilt the checked archive".into());
    }
    let members = parse_rlib_members(&bytes).map_err(|e| e.to_string())?;
    let text = |f: &str| read_regular_to_string(&out.join(f)).map_err(|e| e.to_string());
    let inputs = Inputs {
        binary: &binary,
        target,
        archive,
        dependencies: &text("inputs")?,
        map: &text("map")?,
        discarded: &text("discard")?,
    };
    loaded::capture(
        &inputs,
        compiler,
        items,
        entry,
        &fragments(profile, &members)?,
    )
}

pub(super) fn recheck(p: &RustM2ProfileEvidence, work: &Path) -> Result<(), String> {
    let target = work.join(format!("m2-{}", sha256_bytes(p.profile.as_bytes())));
    for (name, image) in &p.linked_images {
        let out = target.join(format!("linked-{}", sha256_bytes(name.as_bytes())));
        if sha256_bytes(&read(&target.join(&image.path))?) != image.executable_sha256
            || sha256_bytes(&read(&out.join("map"))?) != image.link_map_sha256
            || sha256_bytes(&read(&out.join("discard"))?) != image.garbage_collection_sha256
            || Some(sha256_bytes(&read(&target.join(
                p.rlib_path.as_deref().ok_or("missing linked archive")?,
            ))?))
                != p.rlib_sha256
        {
            return Err(format!("linked input for {name} changed during proof"));
        }
        image.load.recheck()?;
    }
    Ok(())
}

// Fold each exact byte in a fixed-width chunk into an injective natural.
// The last length is fixed by requiring equal nonempty byte counts.
fn encoded(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0, |v, &b| (v << 8) | u64::from(b))
}

pub(super) fn append(
    source: &mut String,
    profiles: &[RustM2ProfileEvidence],
) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for profile in profiles {
        for (bin, image) in &profile.linked_images {
            let root = &image.entry;
            if image.premises != loaded::PREMISES
                || image.executable != ProofStatus::Unproved
                || image.instances.len() != profile.llvm_instances.len()
                || image
                    .binary_items
                    .iter()
                    .filter(|(unit, symbol, id)| {
                        unit == &root.unit && symbol == &root.symbol && id == &root.definition
                    })
                    .count()
                    != 1
            {
                return Err(format!("incomplete entry or promoted program {bin}"));
            }
            let build = canonical_json_sha256(&(
                bin,
                image,
                &profile.compiler_sha256,
                &profile.rlib_sha256,
            ))
            .map_err(|e| e.to_string())?;
            for ((instance, item), record) in image
                .instances
                .iter()
                .zip(&profile.llvm_instances)
                .zip(&profile.llvm_to_machine)
            {
                if instance.unit != item.unit
                    || instance.symbol != item.symbol
                    || instance.definition != item.definition
                {
                    return Err(format!("missing linked instance {}", item.definition));
                }
                let claim = pointwise(profile, item);
                let member = match &instance.outcome {
                    Outcome::Open => continue,
                    Outcome::Discarded { member, .. } | Outcome::Conditional { member, .. } => {
                        member
                    }
                };
                let (function, checked) = if let Some(object) = claim.and_then(|p| p.machine()) {
                    if member.sha256 != object.object_sha256 || member.size != object.object_size {
                        return Err("selected archive member changed".into());
                    }
                    (&object.function, &object.text_bytes)
                } else {
                    let code =
                        object::proved_code(record).ok_or("missing independent object proof")?;
                    if member != &code.member {
                        return Err("selected machine member changed".into());
                    }
                    (&code.function, &code.text)
                };
                let Outcome::Conditional { placement: p, .. } = &instance.outcome else {
                    continue;
                };
                if checked.len() != p.bytes.len()
                    || checked.is_empty()
                    || !function.relocations.is_empty()
                    || p.segment.flags != 5
                {
                    return Err("invalid linked extent".into());
                }
                let seg = &p.segment;
                let mut checks = vec![
                    format!(
                        "(eqb ({} + {}) ({} + {}))",
                        p.address, seg.offset, p.file_offset, seg.virtual_address
                    ),
                    format!("(leb {} {})", seg.offset, p.file_offset),
                    format!(
                        "(leb ({} + {}) ({} + {}))",
                        p.file_offset,
                        p.bytes.len(),
                        seg.offset,
                        seg.file_size
                    ),
                ];
                for (before, after) in checked.chunks(8).zip(p.bytes.chunks(8)) {
                    checks.push(format!("(eqb {} {})", encoded(before), encoded(after)));
                }
                for call in &p.calls {
                    let at = call
                        .place
                        .checked_sub(image.entry_address)
                        .ok_or("call before entry")? as usize;
                    let field = image
                        .entry_code
                        .get(at..)
                        .and_then(|s| s.get(..4))
                        .ok_or("call outside entry")?;
                    if field != call.displacement.to_le_bytes() {
                        return Err(format!("changed call to {}", item.symbol));
                    }
                    if loaded::linear_path(&image.entry_code, at, call.got.is_some())
                        != call.from_entry
                    {
                        return Err(format!("invalid entry path to {}", item.symbol));
                    }
                    if let Some(lengths) = &call.from_entry {
                        let mut pc = image.entry_address.to_string();
                        for len in lengths {
                            write!(pc, " + {len}").unwrap();
                        }
                        let opcode = if call.got.is_some() { 2 } else { 1 };
                        checks.push(format!("(eqb ({pc} + {opcode}) {})", call.place));
                    }
                    let plus = call.displacement.max(0) as u32;
                    let minus = call.displacement.min(0).unsigned_abs();
                    checks.push(format!(
                        "(eqb ({} + 4 + {plus}) ({} + {minus}))",
                        call.place,
                        call.got.unwrap_or(call.destination)
                    ));
                    checks.push(format!("(eqb {} {})", call.destination, p.address));
                }
                let id = canonical_json_sha256(&(&build, instance)).map_err(|e| e.to_string())?;
                let name = format!("linked_{id}");
                writeln!(
                    source,
                    "\npub {name} : ({}) ≡ true\n{name} = refl",
                    checks.join(" && ")
                )
                .unwrap();
                names.push(format!("rust_m2_cert.{name}"));
                if let Some(claim) = claim {
                    let (left, right) = claim.source_and_image(&p.bytes, &profile.profile)?;
                    let name = format!("source_image_{id}");
                    writeln!(
                        source,
                        "\npub {name} : (x y : Bool) → {left} ≡ {right}\n{name} x y = refl"
                    )
                    .unwrap();
                    names.push(format!("rust_m2_cert.{name}"));
                }
            }
        }
    }
    Ok(names)
}

#[cfg(test)]
mod tests;
