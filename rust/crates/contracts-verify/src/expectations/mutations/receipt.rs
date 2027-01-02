//! Offline consistency checks for scalar evidence in a saved scorecard.
//! Only live replay can establish that these programs still match the source.
use super::*;
use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex};

fn digest(profile: &Value) -> Result<String, String> {
    canonical_json_sha256(&(
        &profile["mutation_inputs"],
        &profile["operator_version"],
        &profile["skipped"],
        &profile["mutations"],
    ))
    .map_err(|e| e.to_string())
}

impl Campaign {
    pub fn attach_to(&self, profile: &mut Value) -> Result<(), String> {
        profile["mutations"] = json!(self.observations);
        profile["operator_version"] = json!(self.operator_version);
        profile["skipped"] = json!(self.skipped);
        profile["mutation_inputs"] = json!({
            "source":self.source, "baseline_sha256":self.baseline_sha256,
            "profile":self.profile, "flags":self.flags, "input_sha256":self.input_sha256,
            "program":self.baseline_program,
            "sites":self.observations.iter().map(|s| (&s.id, &s.source_sha256)).collect::<Vec<_>>()
        });
        profile["mutation_sha256"] = json!(digest(profile)?);
        Ok(())
    }
}

/// Rebuild the obligation set and compare the full outcome and evidence. A
/// recomputed report digest alone cannot validate a detection or equivalence.
pub fn validate_scalar_campaign(e: &Expectation, profile: &str, row: &Value) -> Result<(), String> {
    let Binding::Function { source, .. } = &e.binding else {
        return Err("expected a scalar function".into());
    };
    let inputs = &row["mutation_inputs"];
    if inputs["source"] != *source
        || inputs["profile"] != profile
        || row["operator_version"] != OPERATOR_VERSION
        || row["mutation_sha256"] != digest(row)?
    {
        return Err("changed scalar mutation inventory".into());
    }
    let load = |value: &Value, hash: &Value, input: &Value| -> Result<CfgFunction, String> {
        let cfg: CfgFunction = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
        let key = canonical_json_sha256(&(e, input)).map_err(|e| e.to_string())?;
        if cfg.fingerprint.is_none()
            || cfg.source.begin.file != *source
            || cfg.metadata.profile.as_deref() != Some(profile)
            || !hash.as_str().is_some_and(is_valid_sha256_hex)
            || !input.as_str().is_some_and(is_valid_sha256_hex)
            || cfg.metadata.source_sha256.as_deref() != hash.as_str()
            || cfg.metadata.attributes.get("expectation.inputs") != Some(&key)
            || !total(&cfg)
        {
            return Err("unbound scalar mutation program".into());
        }
        Ok(cfg)
    };
    let original = load(
        &inputs["program"],
        &inputs["baseline_sha256"],
        &inputs["input_sha256"],
    )?;
    if row["cfg"].as_str() != original.fingerprint.as_deref() {
        return Err("changed scalar baseline".into());
    }
    let edits = row["mutations"].as_array().ok_or("missing scalar edits")?;
    let sites = edits
        .iter()
        .map(|site| (&site["id"], &site["source_sha256"]))
        .collect::<Vec<_>>();
    if inputs["sites"] != json!(sites) {
        return Err("changed scalar site list".into());
    }
    for (index, site) in edits.iter().enumerate() {
        let edit = json!({"operator":site["operator"],"offset":site["offset"],
                          "before":site["before"],"after":site["after"]});
        let id = canonical_json_sha256(&(OPERATOR_VERSION, e, profile, &row["cfg"], edit))
            .map_err(|e| e.to_string())?;
        if site["id"] != id
            || site["source_sha256"] == inputs["baseline_sha256"]
            || !site["source_sha256"]
                .as_str()
                .is_some_and(is_valid_sha256_hex)
        {
            return Err("changed scalar edit identity".into());
        }
        let evidence = &site["evidence"];
        if evidence.is_null()
            && matches!(
                site["outcome"].as_str(),
                Some("invalid" | "unsupported" | "inconclusive")
            )
        {
            continue;
        }
        let cfg = load(
            &evidence["program"],
            &site["source_sha256"],
            &evidence["inputs"],
        )?;
        if index >= EXECUTION_LIMIT || cfg.id != original.id || cfg.contract != original.contract {
            return Err("unexpected scalar mutation target or contract".into());
        }
        let (outcome, reason, result) = evaluate(&original, cfg, e).map_err(|e| e.to_string())?;
        if site["outcome"] != json!(outcome)
            || site["reason"] != reason
            || evidence["result"] != result
        {
            return Err("scalar mutation replay differs".into());
        }
    }
    Ok(())
}
