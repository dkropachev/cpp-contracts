//! Direct enum construction from a single whole input. Resolve the requested
//! variant against the return ADT independently of the MIR aggregate.
use super::*;

pub(super) fn prove<E: AnTTExecutor>(
    raw: &RawRustFunction,
    target_id: &str,
    meta: &ContractMetadata,
    requested: &str,
    batch: &MirBatch<'_, E>,
) -> Result<Option<TargetVerdict>, VerifyError> {
    if raw.is_async
        || raw.is_unsafe
        // The source parameter list can contain several scalar projections
        // of the same MIR argument. Only the MIR arity is authoritative.
        || raw.parameters.is_empty()
        || !raw.dependencies.is_empty()
        || !raw.mutable_parameters.is_empty()
        || raw.mir_safety["has_unsafe_block"] != false
        || !meta.requires.is_empty()
        || !meta.modifies.is_empty()
        || meta.exits.is_some()
        || meta.ordering.is_some()
        || meta.unsafe_boundary.is_some()
        || meta.progress.is_some()
        || meta.decreases.is_some()
        || !meta.excluded_derives.is_empty()
    {
        return Ok(None);
    }
    let fact = &raw.mir_safety["functional_facts"]["payload_constructor"];
    let Some((variants, tags, actual, local)) = extract(fact) else {
        return Ok(None);
    };
    let Some(expected) = variants.iter().position(|v| v == requested) else {
        return Ok(None);
    };
    let actual_tag = tags[actual];
    let expected_tag = tags[expected];
    let fingerprint = contracts_schema::canonical_json_sha256(&(
        &raw.def_hash,
        &raw.mir_safety["mir_sha256"],
        target_id,
        meta,
        fact,
    ))
    .map_err(|e| VerifyError::RustMir(e.to_string()))?;
    let name = format!("payload_{fingerprint}");
    // The token environment is arbitrary. No comparison or computation on
    // an opaque payload is used. A move selects the compiler-observed local.
    let source = format!(
        "pub mod Structured\n\
         from Prim.Native.Nat use ℕ\n\
         from std.Path use refl, ◌≡◌\n\
         from obligations.Structured use build, packed, push, empty\n\n\
         pub {name} : (env : ℕ → ℕ) → build env {actual} {actual_tag} (push {local} empty) ≡ packed {expected} {expected_tag} (push (env 1) empty)\n\
         {name} env = refl\n"
    );
    let mut project = AnTTProjectInput::new("obligations");
    project
        .add_packaged_library_as("verification/Structured", "src/Structured.antt")
        .map_err(VerifyError::AnTT)?;
    project.add_file("src/Lib.antt", source);
    let theorem = format!("obligations.{name}");
    project.show_theorem(theorem.clone());
    let proof = execute_functional_project(
        FunctionalFamily::StructsAndOpaqueBuilders,
        target_id,
        &project,
        theorem,
        Vec::new(),
        build_progress_record(ProofStatus::Unproved, Vec::new())?,
        format!("verified variant {requested} and whole input transfer"),
        batch.engine,
    )?;
    let verdict = functional_verdict_to_target(proof, raw, VerificationDomain::Structured, batch);
    super::super::structural::check_return_exits(raw, meta, batch, verdict)
}

fn extract(fact: &Value) -> Option<(&[Value], Vec<u64>, usize, u64)> {
    let variants = fact["variants"].as_array()?;
    let tags = fact["tags"]
        .as_array()?
        .iter()
        .map(|v| v.as_str()?.parse::<u64>().ok())
        .collect::<Option<Vec<_>>>()?;
    let actual = usize::try_from(fact["index"].as_u64()?).ok()?;
    let local = fact["input_local"].as_u64()?;
    if fact["enum"].as_str()?.is_empty()
        || tags.len() != variants.len()
        || actual >= tags.len()
        || fact["argument_count"] != 1
        || local != 1
        || variants.iter().any(|v| !v.is_string())
    {
        return None;
    }
    Some((variants, tags, actual, local))
}
