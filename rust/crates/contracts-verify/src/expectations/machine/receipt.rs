//! Recheck saved finite receiver results against the corresponding kernel inputs.
use super::*;

fn invalid() -> ScalarError {
    ScalarError::Invalid("inconsistent finite receiver mutation proof".into())
}

fn kernel(result: &Value, conditions: &[VcResult]) -> Result<(), ScalarError> {
    let fingerprint = result["cfg"].as_str().ok_or_else(invalid)?;
    if conditions.is_empty() || conditions.len() > 512 {
        return Err(invalid());
    }
    let emitted =
        antt_discharge::emit_project("receiver", None, &[(fingerprint.to_owned(), conditions)])
            .map_err(|_| invalid())?;
    let receipt = serde_json::from_value(result["kernel"].clone()).map_err(|_| invalid())?;
    if !receipt_matches_vcs(Some(&emitted.project), fingerprint, conditions, &receipt) {
        return Err(invalid());
    }
    Ok(())
}

/// Require checked violations for detection and separate reachable-state
/// comparisons for equivalent edits. Compiler failures earn neither.
pub fn validate_finite_campaign(
    e: &Expectation,
    profile: &str,
    row: &Value,
) -> Result<(), ScalarError> {
    let Binding::Transition {
        implementation: Some(binding),
        ..
    } = &e.binding
    else {
        return Err(invalid());
    };
    if binding.resource_model.is_some() || row["operator_version"] != mutations::OPERATOR_VERSION {
        return Err(invalid());
    }
    let edits = row["mutations"].as_array().ok_or_else(invalid)?;
    let original = binding
        .methods
        .keys()
        .map(|op| (op, &row["methods"][op]["flow"]["graph"]))
        .collect::<BTreeMap<_, _>>();
    if edits.iter().any(|s| {
        matches!(
            s["outcome"].as_str(),
            Some("detected" | "equivalent" | "survived")
        )
    }) {
        let baseline = &row["safety"];
        let digest = canonical_json_sha256(&(
            e,
            &row["source_sha256"],
            &row["inputs"],
            &original,
            &baseline["steps"],
        ))
        .map_err(|_| invalid())?;
        if baseline["cfg"] != digest || baseline["passed"] != true {
            return Err(invalid());
        }
        let conditions: Vec<VcResult> =
            serde_json::from_value(baseline["conditions"].clone()).map_err(|_| invalid())?;
        kernel(baseline, &conditions)?;
    }
    for site in edits {
        let op = site["operation"].as_str().ok_or_else(invalid)?;
        let method = binding.methods.get(op).ok_or_else(invalid)?;
        let edit = json!({"operator":site["operator"], "offset":site["offset"],
                          "before":site["before"], "after":site["after"]});
        let id = canonical_json_sha256(&(
            mutations::OPERATOR_VERSION,
            e,
            profile,
            &row["inputs"],
            &row["source_sha256"],
            op,
            edit,
        ))
        .map_err(|_| invalid())?;
        if site["id"] != id {
            return Err(invalid());
        }
        if !matches!(
            site["outcome"].as_str(),
            Some("detected" | "equivalent" | "survived")
        ) {
            continue;
        }
        let evidence = &site["evidence"];
        let result = &evidence["result"];
        let flows = binding
            .methods
            .iter()
            .map(|(name, m)| {
                let flow = if method == m {
                    &evidence["flow"]["graph"]
                } else {
                    &evidence["peers"][&m.symbol]
                };
                (name, flow)
            })
            .collect::<BTreeMap<_, _>>();
        let cfg = canonical_json_sha256(&(
            e,
            &evidence["source_sha256"],
            &row["inputs"],
            &flows,
            &result["steps"],
        ))
        .map_err(|_| invalid())?;
        if evidence["compiled"] != true
            || evidence["inputs"] != row["inputs"]
            || result["cfg"] != cfg
        {
            return Err(invalid());
        }
        let conditions: Vec<VcResult> =
            serde_json::from_value(result["conditions"].clone()).map_err(|_| invalid())?;
        let (certified, violations) = certify_observations(&conditions)?;
        if json!(certified) != result["kernel_conditions"] {
            return Err(invalid());
        }
        kernel(result, &certified)?;
        let comparison = &result["comparison"];
        if violations > 0 {
            let index = result["violation"].as_u64().ok_or_else(invalid)? as usize;
            let step = &result["steps"][index];
            let end = step["conditions"]["end"].as_u64().ok_or_else(invalid)? as usize;
            let condition = conditions
                .get(end.checked_sub(1).ok_or_else(invalid)?)
                .ok_or_else(invalid)?;
            if site["outcome"] != "detected"
                || !comparison.is_null()
                || step["trigger"] != true
                || condition.vc.kind != VcKind::Postcondition
                || !condition.outcome.is_refuted()
                || step["path"] != json!(condition.vc.cfg_path)
            {
                return Err(invalid());
            }
        } else if !result["violation"].is_null() {
            return Err(invalid());
        } else if site["outcome"] == "equivalent" {
            let paired: Vec<VcResult> =
                serde_json::from_value(comparison["conditions"].clone()).map_err(|_| invalid())?;
            let digest = canonical_json_sha256(&(
                &row["source_sha256"],
                &cfg,
                &original,
                &flows,
                &comparison["steps"],
            ))
            .map_err(|_| invalid())?;
            if comparison["cfg"] != digest
                || comparison["steps"].as_array().map(Vec::len) != Some(paired.len())
            {
                return Err(invalid());
            }
            kernel(comparison, &paired)?;
        } else {
            let index = comparison["difference"].as_u64().ok_or_else(invalid)? as usize;
            let step = &comparison["steps"][index];
            if site["outcome"] != "survived"
                || (step["original"]["post"] == step["edited"]["post"]
                    && step["original"]["returned"] == step["edited"]["returned"])
            {
                return Err(invalid());
            }
        }
    }
    Ok(())
}
