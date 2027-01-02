//! A closed synchronous graph covers the root and each compiler-selected
//! callee. Indices refer to earlier bodies from the same compiler run.
use super::*;

#[derive(Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Exhaustion {
    definition: String,
    tags: Vec<String>,
}

#[derive(Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
enum Exit {
    Return,
    Jump(u32),
    Call {
        callee: usize,
        target: u32,
        definition: String,
        provider: String,
        substitution: String,
    },
    ConstantShift {
        target: u32,
        amount: u32,
        width: u32,
    },
    MaskedNegation {
        target: u32,
        mask: u64,
        width: u32,
    },
    SaturatingSub {
        target: u32,
        width: u32,
        definition: String,
        provider: String,
        mir: String,
    },
    Switch {
        arms: Vec<(String, u32)>,
        otherwise: u32,
        exhaustive: Option<Exhaustion>,
    },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Body {
    definition: String,
    provider: String,
    substitution: Option<String>,
    stage: String,
    mir: String,
    blocks: Vec<(u32, Exit)>,
    checked_asserts: Vec<(u32, Exit)>,
}

fn discriminants<'a>(values: impl Iterator<Item = &'a String>) -> Option<BTreeSet<u128>> {
    let mut seen = BTreeSet::new();
    for value in values {
        if !seen.insert(value.parse().ok()?) {
            return None;
        }
    }
    (!seen.is_empty()).then_some(seen)
}

impl Body {
    // Cross-check every independently reported non-sysroot call. Calls
    // without a safety inventory entry still require their own MIR proof.
    fn matches_sites(&self, mir: &Value) -> Option<()> {
        for site in mir["call_sites"].as_array()? {
            let id = site["block"].as_u64()?;
            let (
                _,
                Exit::Call {
                    definition,
                    provider,
                    ..
                },
            ) = self.blocks.iter().find(|(b, _)| u64::from(*b) == id)?
            else {
                return None;
            };
            if site["callee_def_hash"] != *definition || site["callee_provider"] != *provider {
                return None;
            }
        }
        Some(())
    }

    fn graph(&self, earlier: &[Self], used: &mut BTreeSet<usize>) -> Option<(Graph, usize)> {
        // A checked edge cannot become an ordinary jump, even in an
        // instantiated callee without a separate source verdict.
        let mut assertions: Vec<_> = self
            .blocks
            .iter()
            .filter(|(_, exit)| {
                matches!(
                    exit,
                    Exit::ConstantShift { .. } | Exit::MaskedNegation { .. }
                )
            })
            .collect();
        assertions.sort_unstable_by_key(|(block, _)| *block);
        if !assertions.into_iter().eq(&self.checked_asserts) {
            return None;
        }
        let mut blocks = vec![];
        let mut defaults = BTreeSet::new();
        let mut calls = vec![];
        let mut saturating = BTreeMap::new();
        let mut guards = BTreeMap::new();
        for (block, exit) in &self.blocks {
            let mut row = vec![*block];
            match exit {
                Exit::Return => (),
                Exit::Jump(next) => row.push(*next),
                Exit::Call {
                    callee,
                    target,
                    definition,
                    provider,
                    substitution,
                } => {
                    // The edge records the compiler's resolution at this
                    // site. An ordinal alone cannot identify an instance.
                    let body = earlier.get(*callee)?;
                    if body.definition != *definition
                        || body.provider != *provider
                        || body.substitution.as_ref() != Some(substitution)
                    {
                        return None;
                    }
                    used.insert(*callee);
                    calls.push(Call {
                        block: *block,
                        callee: callee.to_string(),
                    });
                    row.push(*target);
                }
                Exit::ConstantShift {
                    target,
                    amount,
                    width,
                } => {
                    if !matches!(width, 8 | 16 | 32 | 64) || amount >= width {
                        return None;
                    }
                    guards.insert(
                        *block,
                        Guard::Shift {
                            amount: *amount,
                            width: *width,
                        },
                    );
                    row.push(*target);
                }
                Exit::MaskedNegation {
                    target,
                    mask,
                    width,
                } => {
                    if !matches!(width, 8 | 16 | 32 | 64) {
                        return None;
                    }
                    let sign = 1u64 << (width - 1);
                    if *mask >= sign {
                        return None;
                    }
                    guards.insert(*block, Guard::Negation { mask: *mask, sign });
                    row.push(*target);
                }
                Exit::SaturatingSub {
                    target,
                    width,
                    definition,
                    provider,
                    mir,
                } => {
                    if definition.is_empty()
                        || provider.is_empty()
                        || !is_valid_sha256_hex(mir)
                        || !matches!(*width, 8 | 16 | 32 | 64 | 128)
                    {
                        return None;
                    }
                    saturating.insert(*block, u128::MAX >> (128 - *width));
                    row.push(*target);
                }
                Exit::Switch {
                    arms,
                    otherwise,
                    exhaustive,
                } => {
                    let labels = discriminants(arms.iter().map(|(label, _)| label))?;
                    row.extend(arms.iter().map(|(_, target)| target));
                    if let Some(tags) = exhaustive {
                        // Eliminate only an Unreachable default after testing
                        // the exact set of compiler-declared discriminants.
                        if tags.definition.is_empty() || labels != discriminants(tags.tags.iter())?
                        {
                            return None;
                        }
                        defaults.insert(*otherwise);
                    } else {
                        row.push(*otherwise);
                    }
                }
            }
            blocks.push(row);
        }
        if blocks.iter().any(|r| defaults.contains(&r[0])) {
            return None;
        }
        let extent = blocks.len() + defaults.len();
        Some((
            Graph {
                blocks,
                calls,
                guarded_subtractions: vec![],
                saturating,
                guards,
            },
            extent,
        ))
    }
}

pub(super) fn source(raw: &RawRustFunction) -> Option<String> {
    let mir = &raw.mir_safety;
    if raw.is_async
        || raw.is_unsafe
        || !raw.coroutines.is_empty()
        || !raw.cleanups.is_empty()
        || raw.unrolled_backedges != 0
        || mir["has_unsafe_syntax"] != false
        || mir["has_unsafe_block"] != false
        || mir["is_acyclic"] != true
        || mir["has_normal_return"] != true
        || [
            "asserts",
            "non_exhaustive_unreachables",
            "normal_drops",
            "closures",
            "coroutine_bodies",
            "inline_asm_blocks",
            "other_terminators",
        ]
        .iter()
        .any(|k| !mir[k].as_array().is_some_and(Vec::is_empty))
    {
        return None;
    }
    let observation = &mir["finite_returns"];
    let bodies = Vec::<Body>::deserialize(observation).ok()?;
    let root = bodies.last()?;
    if root.definition != raw.def_hash
        || root.provider != mir["provider_hash"]
        || root.mir != mir["mir_sha256"]
        || root.substitution.is_some()
        || root.stage != "mir_drops_elaborated_and_const_checked"
    {
        return None;
    }
    root.matches_sites(mir)?;
    let digest = contracts_schema::canonical_json_sha256(observation).ok()?;
    if mir["discharged_asserts"].as_u64()? != root.checked_asserts.len() as u64 {
        return None;
    }
    let mut text = rules(bodies.iter().any(|b| !b.checked_asserts.is_empty()));
    let mut functions = BTreeMap::new();
    let mut used = BTreeSet::new();
    let ids: Vec<_> = (0..bodies.len()).map(|i| i.to_string()).collect();
    let mut available = 256;
    for (i, body) in bodies.iter().enumerate() {
        let (graph, extent) = body.graph(&bodies[..i], &mut used)?;
        available = usize::checked_sub(available, extent)?;
        if !is_valid_sha256_hex(&body.mir)
            || body.definition.is_empty()
            || body.provider.is_empty()
            || !matches!(
                body.stage.as_str(),
                "mir_drops_elaborated_and_const_checked" | "optimized_mir"
            )
            || if i + 1 == ids.len() {
                extent as u64 != mir["block_count"].as_u64()?
            } else {
                body.substitution.as_deref().is_none_or(str::is_empty)
            }
        {
            return None;
        }
        let prefix = format!("finite_{digest}_{i}_");
        graph.emit(&mut text, &prefix, &functions)?;
        functions.insert(ids[i].as_str(), prefix);
    }
    if used.len() + 1 != ids.len() {
        return None;
    }
    let root = functions.get(ids.last()?.as_str())?;
    writeln!(
        text,
        "pub mir_cfg_returns : Returns {root}bb0\nmir_cfg_returns = {root}ret0"
    )
    .ok()?;
    Some(text)
}
