//! Search is only a hint to the prover. The kernel checks the selected
//! arguments against exactly the predicate and ranges used by the theorem.
use super::*;

fn encode(ty: &SharedType, value: i128) -> Option<u128> {
    match ty {
        SharedType::Bool { .. } if matches!(value, 0 | 1) => Some(value as u128),
        SharedType::Integer { bits, signed, .. } => encode_machine_bits(value, *bits, *signed).ok(),
        _ => None,
    }
}

// Consider constants and adjacent values before the usual boundary cases.
// No state-space allocation proportional to the product of the domains.
fn candidates(ty: &SharedType, seeds: &[i128]) -> Vec<i128> {
    let mut values = vec![0, 1];
    for &x in seeds {
        for v in [
            x,
            x.saturating_sub(1),
            x.saturating_add(1),
            -x,
            (-x).saturating_sub(1),
            (-x).saturating_add(1),
        ] {
            if encode(ty, v).is_some() && !values.contains(&v) {
                values.push(v);
            }
        }
    }
    for v in candidate_values_for_type(ty) {
        if !values.contains(&v) {
            values.push(v);
        }
    }
    values
}

fn literals(text: &str) -> impl Iterator<Item = i128> + '_ {
    text.split(|c: char| !c.is_ascii_digit())
        .filter_map(|s| s.parse().ok())
}

/// Put values meeting single-parameter constraints first. Token matching
/// here only affects search order. The typed conjunction is always rechecked.
pub(super) fn domains(unit: &SharedVerificationUnit, clauses: &[Predicate]) -> Vec<Vec<i128>> {
    let names: BTreeMap<_, _> = unit
        .parameters
        .iter()
        .enumerate()
        .map(|(i, p)| (p.name.as_str(), i))
        .collect();
    let mut local = vec![Vec::new(); unit.parameters.len()];
    for (i, text) in unit.contract.requires.iter().enumerate() {
        let mut params = text
            .split(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '.' | '[' | ']'))
            .filter_map(|token| names.get(token));
        if let Some(&first) = params.next() {
            if params.all(|&p| p == first) {
                local[first].push(i);
            }
        }
    }
    let shared: Vec<_> = unit
        .contract
        .requires
        .iter()
        .flat_map(|s| literals(s))
        .take(16)
        .collect();
    unit.parameters
        .iter()
        .zip(local)
        .map(|(param, indices)| {
            let seeds: Vec<_> = indices
                .iter()
                .flat_map(|&i| literals(&unit.contract.requires[i]))
                .chain(shared.iter().copied())
                .take(16)
                .collect();
            let mut values = candidates(&param.ty, &seeds);
            if !indices.is_empty() && unit.parameters.len() > 1 {
                let mut env = BTreeMap::new();
                values.sort_by_cached_key(|&x| {
                    env.insert(param.name.clone(), x);
                    !indices
                        .iter()
                        .all(|&i| clauses[i].evaluate(&env).unwrap_or(false))
                });
            }
            values
        })
        .collect()
}

pub(super) fn theorem(
    unit: &SharedVerificationUnit,
    pre: &str,
    params: &str,
    arrows: &str,
) -> Result<String, VerifyError> {
    if unit.contract.requires.is_empty() {
        return Ok(String::new());
    }
    let clauses = unit
        .contract
        .requires
        .iter()
        .map(|s| Predicate::parse(unit, s, false))
        .collect::<Result<Vec<_>, _>>()?;
    let domains = domains(unit, &clauses);
    let mut env = BTreeMap::new();
    let mut choices = vec![0; domains.len()];
    // Try uniform assignments as well as mixed-radix enumeration so the
    // first parameter can vary even on high-arity signatures.
    let mut index = 0;
    for attempt in 0..512 {
        let uniform = attempt % 2 == 0;
        let mut n = index;
        for (i, domain) in domains.iter().enumerate() {
            let value = if uniform {
                (attempt / 2) % domain.len()
            } else {
                n % domain.len()
            };
            n /= domain.len();
            choices[i] = domain[value];
            env.insert(unit.parameters[i].name.clone(), choices[i]);
        }
        if !uniform {
            if n != 0 {
                break;
            }
            index += 1;
        }
        if !clauses.iter().all(|c| c.evaluate(&env).unwrap_or(false)) {
            continue;
        }
        let mut ranges = Vec::new();
        let mut args = Vec::new();
        for (p, &v) in unit.parameters.iter().zip(&choices) {
            let Some(value) = encode(&p.ty, v) else {
                return Err(VerifyError::SharedScalar("invalid witness value".into()));
            };
            let bound = match p.ty {
                SharedType::Integer { bits, .. } => bit_modulus_str(bits)?,
                _ => "2".into(),
            };
            ranges.push(format!("(ltb {value} {bound})"));
            args.push(value.to_string());
        }
        let arguments = args.join(" ");
        ranges.push(format!("(admitted {arguments})"));
        let condition = ranges.join(" && ");
        return Ok(format!("abbrev pub admitted : {arrows}Bool\nadmitted {params} = {pre}\n\npub precondition_witness : ({condition}) ≡ true\nprecondition_witness = refl\n\n"));
    }
    Err(VerifyError::Unsupported {
        target: unit.id.clone(),
        reason: "no satisfying input found within the scalar precondition witness budget".into(),
    })
}
