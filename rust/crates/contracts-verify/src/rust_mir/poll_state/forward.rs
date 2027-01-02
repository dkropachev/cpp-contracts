//! A wrapper can forward permission to poll its inner field again only
//! after Pending. Use the actual callee's state theorem and every observed
//! exit. This does not discharge the wrapper's unwind or progress obligations.
mod awaits;
mod factory;
pub(in crate::rust_mir) use awaits::check_awaits;

use super::*;
use contracts_frontend_rust::RustExtractionReport;
use contracts_schema::ProofStatus;

struct Protocol<'a> {
    id: &'a str,
    provider: &'a str,
    machine: Machine,
    project: AnTTProjectInput,
    path: Forward,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Forward {
    wrapper: String,
    state: String,
    field: usize,
    poll_block: usize,
    callee: String,
    provider: String,
    map_err_block: Option<usize>,
    steps: Vec<usize>,
}

impl Forward {
    /// Reconcile the data-flow slice with the independently recorded
    /// normal successors and resolved calls. Exclude cleanup edges.
    fn agrees(&self, raw: &RawRustFunction) -> bool {
        let mir = &raw.mir_safety;
        let n = self.steps.len();
        if n != 4 + usize::from(self.map_err_block.is_some())
            || self.steps[0] != 0
            || self.steps[2] != self.poll_block
            || self.map_err_block.is_some_and(|bb| bb != self.steps[3])
            || mir["block_count"] != n
            || self.steps.iter().collect::<BTreeSet<_>>().len() != n
        {
            return false;
        }
        let (Some(cfg), Some(calls)) = (
            mir["poll_cfg"].as_array(),
            mir["interaction_sites"].as_array(),
        ) else {
            return false;
        };
        if cfg.len() != n || calls.iter().filter(|site| site["cleanup"] == false).count() != n - 1 {
            return false;
        }
        for (i, &bb) in self.steps.iter().enumerate() {
            let next = self.steps.get(i + 1);
            let edge = &self.steps[i..(i + 2).min(n)];
            if !cfg.iter().any(|row| row == &serde_json::json!(edge)) {
                return false;
            }
            if let Some(&succ) = next {
                let Some(site) = calls.iter().find(|site| {
                    site["block"] == bb
                        && site["caller"] == raw.def_hash
                        && site["cleanup"] == false
                        && site["normal"] == succ
                        && (site["kind"] == "call" || site["kind"] == "checked")
                }) else {
                    return false;
                };
                if bb == self.poll_block
                    && (site["callee"] != self.callee || site["provider"] != self.provider)
                {
                    return false;
                }
            }
        }
        true
    }
}

// The inner proof remains in scope in the same AnTT project. In the
// mapped case Poll::map_err preserving the tag on normal return is an
// explicit standard library premise. No result payload is inferred.
fn extend(
    machine: &Machine,
    project: &mut AnTTProjectInput,
    digest: &str,
    mapped: bool,
) -> Option<()> {
    let text = project.files.get_mut("src/Lib.antt")?;
    text.push_str(
        "
pub data Signal : Type 0 where
  waiting : Signal
  complete : Signal
  noResult : Signal

abbrev pub forwarded : Action → Signal
forwarded (restore s) = waiting
forwarded (finish s) = complete
forwarded trapped = noResult

abbrev pub mayPoll : Signal → Bool
mayPoll waiting = true
mayPoll complete = false
mayPoll noResult = false

abbrev pub fieldLive : Action → Bool
fieldLive (restore s) = active s
fieldLive (finish s) = active s
fieldLive trapped = false
",
    );
    let name = format!("poll_forward_{digest}");
    if mapped {
        // Abstract the observable tag only. Require the tag preservation
        // law explicitly, even though we identified the standard adapter.
        writeln!(text, "\npub {name} : (adapt : Signal → Signal) → ((s : Signal) → mayPoll (adapt s) ≡ mayPoll s) → (x : Observation) → mayPoll (adapt (forwarded (outcome x))) ≡ fieldLive (outcome x)").ok()?;
    } else {
        writeln!(text, "\npub {name} : (x : Observation) → mayPoll (forwarded (outcome x)) ≡ fieldLive (outcome x)").ok()?;
    }
    for (i, (_, bb, _)) in machine.exits()?.iter().enumerate() {
        let exit = format!("exit{i}_bb{bb}");
        if mapped {
            writeln!(
                text,
                "{name} adapt law {exit} = law (forwarded (outcome {exit}))"
            )
            .ok()?;
        } else {
            writeln!(text, "{name} {exit} = refl").ok()?;
        }
    }
    project.shown_theorems.clear();
    project.show_theorem(format!("obligations.{name}"));
    Some(())
}

pub(in crate::rust_mir) fn compose<E: AnTTExecutor>(
    report: &RustExtractionReport,
    verdicts: &mut [TargetVerdict],
    engine: &VerificationEngine<E>,
) -> Result<(), VerifyError> {
    protocols(report, verdicts, Some(engine)).map(|_| ())
}

// A workspace may only use evidence already checked in the dependency
// pass. Rebuild the same projects without issuing missing receipts.
fn protocols<E: AnTTExecutor>(
    report: &RustExtractionReport,
    verdicts: &mut [TargetVerdict],
    engine: Option<&VerificationEngine<E>>,
) -> Result<BTreeMap<String, factory::Witness>, VerifyError> {
    let mut polls = BTreeMap::new();
    let functions = &report.extraction.functions;
    for unit in &report.units {
        let raw = &functions[unit.function_index];
        let mir = &raw.mir_safety;
        let Some(facts) = mir.get("poll_forward") else {
            continue;
        };
        let Some(provider) = mir["provider_hash"].as_str().filter(|p| !p.is_empty()) else {
            continue;
        };
        if raw.is_unsafe
            || mir["has_unsafe_syntax"] != false
            || !mir["mir_sha256"].as_str().is_some_and(is_valid_sha256_hex)
        {
            continue;
        }
        let path: Forward = serde_json::from_value(facts.clone())
            .map_err(|e| VerifyError::RustMir(format!("invalid poll forwarding evidence: {e}")))?;
        if !path.agrees(raw) {
            return Err(VerifyError::IntegrityViolation(format!(
                "inconsistent poll forwarding graph for {}",
                unit.id
            )));
        }
        // A missing, external, recursive or unverified callee cannot
        // establish the field invariant. Never key this by the method name.
        let Some(inner) = report
            .units
            .iter()
            .find(|u| functions[u.function_index].def_hash == path.callee)
        else {
            continue;
        };
        let child = &functions[inner.function_index];
        if inner.id == unit.id
            || path.wrapper.is_empty()
            || path.state.is_empty()
            || child.mir_safety["poll_enum"] != path.state
            || path.provider.is_empty()
            || child.mir_safety["provider_hash"] != path.provider
        {
            continue;
        }
        let Some(v) = verdicts
            .iter()
            .find(|v| v.target_id == inner.id && v.proof_status == ProofStatus::Conditional)
        else {
            continue;
        };
        let Some((machine, mut project)) = state_project(child, &inner.id)? else {
            continue;
        };
        if !recorded(v, &project)? {
            continue;
        }
        let digest = canonical_json_sha256(&(
            &unit.id,
            &raw.def_hash,
            &mir["provider_hash"],
            &mir["mir_sha256"],
            facts,
            &mir["poll_cfg"],
            &mir["interaction_sites"],
            &inner.id,
            &project.shown_theorems,
        ))?;
        let Some(outer) = verdicts
            .iter_mut()
            .find(|v| v.target_id == unit.id && v.proof_status == ProofStatus::Conditional)
        else {
            continue;
        };
        extend(
            &machine,
            &mut project,
            &digest,
            path.map_err_block.is_some(),
        )
        .ok_or_else(|| VerifyError::RustMir("invalid forwarded poll observations".into()))?;
        if let Some(engine) = engine {
            let receipt = engine.executor().execute(&project)?;
            check_project(&receipt, &project)?;
            outer
                .theorem_names
                .extend_from_slice(&project.shown_theorems);
            outer.conjunct_receipts.push(receipt);
            let premise = if path.map_err_block.is_some() {
                " assuming Poll::map_err preserves the poll tag on normal return"
            } else {
                ""
            };
            outer.diagnostic.get_or_insert_with(String::new).push_str(&format!(
            ". MIR poll forwarding: field {} via {} remains live on Pending and terminal on Ready{premise}. Initial state, caller discipline, delegated calls and destruction remain open", path.field, inner.id));
        } else if !recorded(outer, &project)? {
            continue;
        }
        let poll = Protocol {
            id: &unit.id,
            provider,
            machine,
            project,
            path,
        };
        if polls.insert(raw.def_hash.as_str(), poll).is_some() {
            return Err(VerifyError::IntegrityViolation(
                "ambiguous poll implementation".into(),
            ));
        }
    }
    factory::attach(report, verdicts, engine, &polls)
}

fn recorded(v: &TargetVerdict, project: &AnTTProjectInput) -> Result<bool, VerifyError> {
    let Some(receipt) = v
        .conjunct_receipts
        .iter()
        .find(|r| r.dual_kernel.shown_theorems == project.shown_theorems)
    else {
        return Ok(false);
    };
    check_project(receipt, project)?;
    Ok(project
        .shown_theorems
        .iter()
        .all(|name| v.theorem_names.contains(name)))
}
