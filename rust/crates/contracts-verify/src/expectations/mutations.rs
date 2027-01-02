//! Enumerate one isolated edit per matched Clang expression. The only source
//! of addresses is the current translation unit, never a search for its text.
use super::*;
use serde::Serialize;

mod constructors;
mod receipt;
pub use receipt::validate_scalar_campaign;

pub const OPERATOR_VERSION: u32 = 3;
const EXECUTION_LIMIT: usize = 64;

#[derive(Serialize, Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Edit {
    pub offset: usize,
    pub before: String,
    pub after: String,
    pub operator: &'static str,
}

impl Edit {
    pub fn apply(&self, source: &str) -> Result<String, String> {
        let end = self
            .offset
            .checked_add(self.before.len())
            .ok_or("invalid edit")?;
        if self.before.is_empty() || source.get(self.offset..end) != Some(&self.before) {
            return Err("mutation span changed".into());
        }
        let mut changed = source.to_owned();
        changed.replace_range(self.offset..end, &self.after);
        Ok(changed)
    }
}

#[derive(Debug, Default, Serialize)]
pub struct Sites {
    pub edits: BTreeSet<Edit>,
    pub skipped: BTreeSet<String>,
}

fn span(node: &Value) -> Option<std::ops::Range<usize>> {
    let range = &node["range"];
    let start = range["begin"]["offset"].as_u64()?;
    let end = &range["end"];
    let stop = end["offset"]
        .as_u64()?
        .checked_add(end["tokLen"].as_u64()?)?;
    (start < stop).then_some(usize::try_from(start).ok()?..usize::try_from(stop).ok()?)
}

fn children(node: &Value) -> &[Value] {
    node["inner"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default()
}

// Gather only directly spelled members of this instance. Do not transplant
// expressions with an arbitrary receiver or a second evaluation of a call.
fn fields<'a>(source: &'a str, node: &Value, out: &mut BTreeSet<&'a str>) {
    if matches!(
        node["kind"].as_str(),
        Some("LambdaExpr" | "CXXMethodDecl" | "FunctionDecl")
    ) {
        return;
    }
    if node["kind"] == "MemberExpr"
        && node["valueCategory"] == "lvalue"
        && node["type"]["qualType"] != "<bound member function type>"
        && node["inner"][0]["kind"] == "CXXThisExpr"
        && node["inner"][0]["implicit"] == true
        && node["referencedMemberDecl"].is_string()
    {
        if let Some(text) = span(node)
            .and_then(|r| source.get(r))
            .filter(|t| node["name"] == *t)
        {
            out.insert(text);
        }
    }
    for child in children(node) {
        fields(source, child, out);
    }
}

fn uses_parameter(node: &Value, param: &Value) -> bool {
    (node["kind"] == "DeclRefExpr"
        && param["id"].is_string()
        && node["referencedDecl"]["id"] == param["id"])
        || children(node).iter().any(|n| uses_parameter(n, param))
}

impl Sites {
    fn insert(
        &mut self,
        source: &str,
        node: &Value,
        operator: &'static str,
        replacement: impl FnOnce(&str) -> String,
    ) {
        let Some((offset, before)) = span(node).and_then(|r| Some((r.start, source.get(r)?)))
        else {
            self.skipped.insert(format!(
                "{operator} has no direct spelling range at {}",
                node["range"]
            ));
            return;
        };
        let after = replacement(before);
        if before != after {
            self.edits.insert(Edit {
                offset,
                before: before.into(),
                after,
                operator,
            });
        }
    }

    /// Work only within the selected definition. A conditional may have
    /// initializer statements, so identify its condition relative to the arms.
    pub fn discover(source: &str, definition: &Value) -> Self {
        let mut sites = Self::default();
        let mut todo = vec![];
        let mut members = BTreeSet::new();
        for body in children(definition) {
            if body["kind"] == "CompoundStmt" {
                fields(source, body, &mut members);
            }
        }
        let move_parameter = children(definition).iter().find(|n| {
            n["kind"] == "ParmVarDecl"
                && n["type"]["qualType"]
                    .as_str()
                    .is_some_and(|t| t.strip_suffix(" &&") == definition["name"].as_str())
        });
        for child in definition["inner"].as_array().into_iter().flatten() {
            if matches!(
                child["kind"].as_str(),
                Some("CompoundStmt" | "CXXCtorInitializer")
            ) {
                todo.push((child, false));
            }
        }
        while let Some((node, statement)) = todo.pop() {
            let kind = node["kind"].as_str().unwrap_or_default();
            let children = node["inner"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default();
            let op = node["opcode"].as_str().unwrap_or_default();
            let mut arms = usize::MAX;
            match kind {
                "CXXCtorInitializer"
                    if children.len() == 1 && node["anyInit"]["kind"] == "FieldDecl" =>
                {
                    let value = &children[0];
                    if node["anyInit"]["type"]["qualType"]
                        .as_str()
                        .is_some_and(|t| t.ends_with('*'))
                    {
                        sites.insert(source, value, "clear-pointer", |_| "nullptr".into());
                        if let Some(param) = move_parameter.filter(|p| uses_parameter(value, p)) {
                            if let (Some(name), Some(field)) =
                                (param["name"].as_str(), node["anyInit"]["name"].as_str())
                            {
                                sites.insert(source, value, "copy-instead-of-transfer", |_| {
                                    format!("{name}.{field}")
                                });
                            }
                        }
                    }
                }
                "VarDecl"
                    if node["type"]["qualType"] == "bool"
                        && children.len() == 1
                        && node["init"] == "c" =>
                {
                    let value = &children[0];
                    sites.insert(source, value, "force-true", |_| "true".into());
                    sites.insert(source, value, "force-false", |_| "false".into());
                    for field in &members {
                        sites.insert(source, value, "weaken-on-empty", |v| {
                            format!("({v}) || !this->{field}")
                        });
                    }
                }
                "ReturnStmt" if children.len() == 1 => {
                    let value = &children[0];
                    let ty = &value["type"];
                    let spelling = ty["desugaredQualType"]
                        .as_str()
                        .or_else(|| ty["qualType"].as_str());
                    match spelling {
                        Some("bool" | "_Bool") => {
                            sites.insert(source, value, "invert-return", |v| format!("!({v})"))
                        }
                        Some(
                            "int" | "unsigned int" | "long" | "unsigned long" | "long long"
                            | "unsigned long long" | "short" | "unsigned short" | "char"
                            | "unsigned char" | "signed char",
                        ) => {
                            sites.insert(source, value, "replace-return", |v| {
                                if v.trim() == "0" { "1" } else { "0" }.into()
                            });
                        }
                        _ if value["kind"] == "CXXConstructExpr" => {
                            sites.insert(source, value, "default-result", |_| "{}".into());
                        }
                        _ => {
                            sites
                                .skipped
                                .insert(format!("unsupported return type {spelling:?}"));
                        }
                    }
                }
                "IfStmt" | "ConditionalOperator" => {
                    let n = if kind == "ConditionalOperator" || node["hasElse"] == true {
                        2
                    } else {
                        1
                    };
                    if children.len() > n {
                        let i = children.len() - n - 1;
                        let cond = &children[i];
                        if kind == "IfStmt" {
                            arms = i + 1;
                        }
                        if node["hasVar"] == true || node["isConstexpr"] == true {
                            sites
                                .skipped
                                .insert(format!("unsupported conditional at {}", node["range"]));
                        } else {
                            sites.insert(source, cond, "invert-condition", |v| format!("!({v})"));
                            sites.insert(source, cond, "remove-guard", |_| "1".into());
                            sites.insert(source, cond, "suppress-branch", |_| "0".into());
                        }
                    } else {
                        sites.skipped.insert("missing conditional operands".into());
                    }
                }
                "BinaryOperator" | "CompoundAssignOperator" if children.len() == 2 => {
                    let replacement = match op {
                        "+" => Some("-"),
                        "-" => Some("+"),
                        "*" => Some("/"),
                        "/" => Some("*"),
                        "+=" => Some("-="),
                        "-=" => Some("+="),
                        "==" => Some("!="),
                        "!=" => Some("=="),
                        "<" => Some(">="),
                        "<=" => Some(">"),
                        ">" => Some("<="),
                        ">=" => Some("<"),
                        "&&" => Some("||"),
                        "||" => Some("&&"),
                        _ => None,
                    };
                    if let Some(after) = replacement {
                        let gap = span(&children[0])
                            .zip(span(&children[1]))
                            .and_then(|(a, b)| {
                                let between = source.get(a.end..b.start)?;
                                (between.trim() == op)
                                    .then(|| a.end + between.len() - between.trim_start().len())
                            });
                        if let Some(offset) = gap {
                            sites.edits.insert(Edit {
                                offset,
                                before: op.into(),
                                after: after.into(),
                                operator: "replace-operator",
                            });
                        } else {
                            sites
                                .skipped
                                .insert(format!("ambiguous operator at {}", node["range"]));
                        }
                    }
                    if statement && (op == "=" || kind == "CompoundAssignOperator") {
                        sites.insert(source, node, "delete-assignment", |_| "(void)0".into());
                    }
                }
                "UnaryOperator" if statement && matches!(op, "++" | "--") => {
                    sites.insert(source, node, "delete-update", |_| "(void)0".into())
                }
                "CallExpr" | "CXXMemberCallExpr" | "CXXOperatorCallExpr" if statement => {
                    sites.insert(source, node, "delete-call", |_| "(void)0".into());
                    if kind == "CXXMemberCallExpr" {
                        let mut receivers = BTreeSet::new();
                        fields(source, &node["inner"][0], &mut receivers);
                        for field in receivers {
                            sites.insert(source, node, "clear-receiver", |v| {
                                format!("((void)({v}), this->{field} = {{}})")
                            });
                        }
                    }
                }
                "LambdaExpr" | "FunctionDecl" | "CXXMethodDecl" => {
                    sites
                        .skipped
                        .insert(format!("nested definition at {}", node["range"]));
                    continue;
                }
                _ => {}
            }
            for (i, child) in children.iter().enumerate() {
                todo.push((
                    child,
                    kind == "CompoundStmt"
                        || i >= arms
                        || (statement && kind == "ExprWithCleanups"),
                ));
            }
        }
        sites
    }
}

#[derive(Debug, Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Outcome {
    Detected,
    Survived,
    Equivalent,
    Invalid,
    Unsupported,
    Inconclusive,
}

#[derive(Debug, Serialize)]
pub struct Observation {
    #[serde(flatten)]
    pub edit: Edit,
    pub id: String,
    pub source_sha256: String,
    pub outcome: Outcome,
    pub reason: String,
    pub evidence: Value,
}

#[derive(Debug, Serialize)]
pub struct Campaign {
    pub operator_version: u32,
    pub source: String,
    pub baseline_sha256: String,
    pub baseline_cfg: String,
    pub baseline_program: CfgFunction,
    pub profile: String,
    pub flags: Vec<String>,
    pub expectation: String,
    pub input_sha256: String,
    pub skipped: BTreeSet<String>,
    pub observations: Vec<Observation>,
}

impl CompilationInputs {
    /// Rebind the generated sites to a freshly proved baseline before
    /// attempting a mutation. A failed baseline cannot produce detections.
    pub fn automatic_mutations(
        &mut self,
        root: &Path,
        e: &Expectation,
        profile: &str,
        flags: &[String],
    ) -> Result<Campaign, ScalarError> {
        let Binding::Function {
            source, target_id, ..
        } = &e.binding
        else {
            return Err(ScalarError::Unsupported(
                "missing source transition mapping".into(),
            ));
        };
        let unit = extract(self, root, &[e], profile, flags, None)?;
        let baseline = unit.lower(e, profile)?;
        let check = check_cfg(baseline.clone(), e, true)?;
        if !check.gaps.is_empty() || !check.source_proved || !check.implication_proved {
            return Err(ScalarError::Failed(format!(
                "unproved mutation baseline for {}: {:?}",
                e.id, check.gaps
            )));
        }
        let ast = unit.summaries[target_id]
            .matched_definition(&unit.targets[target_id])
            .map_err(|e| e.to_string())?;
        let file = strict_contained_path(root, source).map_err(|e| e.to_string())?;
        let text = read_regular_to_string(&file).map_err(|e| e.to_string())?;
        if contracts_schema::sha256_bytes(text.as_bytes()) != unit.source_digest {
            return Err(ScalarError::Invalid(
                "source changed before mutation".into(),
            ));
        }
        let sites = Sites::discover(&text, &ast);
        let mut campaign = Campaign {
            operator_version: OPERATOR_VERSION,
            source: source.clone(),
            profile: profile.into(),
            flags: flags.to_vec(),
            expectation: e.id.clone(),
            baseline_sha256: unit.source_digest,
            baseline_program: baseline.clone(),
            baseline_cfg: baseline
                .fingerprint
                .clone()
                .ok_or("unsealed baseline".to_string())?,
            input_sha256: unit.input_digest,
            skipped: sites.skipped,
            observations: vec![],
        };
        for (index, edit) in sites.edits.into_iter().enumerate() {
            let id = contracts_schema::canonical_json_sha256(&(
                OPERATOR_VERSION,
                e,
                profile,
                &campaign.baseline_cfg,
                &edit,
            ))
            .map_err(|e| e.to_string())?;
            let changed = edit.apply(&text)?;
            let digest = contracts_schema::sha256_bytes(changed.as_bytes());
            let result = if index >= EXECUTION_LIMIT {
                Ok((
                    Outcome::Inconclusive,
                    "execution budget exhausted".into(),
                    Value::Null,
                ))
            } else {
                extract(self, root, &[e], profile, flags, Some(&changed)).and_then(|mutant| {
                    let cfg = mutant.lower(e, profile)?;
                    let (outcome, reason, evidence) = evaluate(&baseline, cfg.clone(), e)?;
                    Ok((
                        outcome,
                        reason,
                        json!({"inputs":mutant.input_digest,"program":cfg,"result":evidence}),
                    ))
                })
            };
            let (outcome, reason, evidence) = match result {
                Ok(r) => r,
                Err(ScalarError::Unsupported(s)) => (Outcome::Unsupported, s, Value::Null),
                Err(ScalarError::Failed(s)) => (Outcome::Invalid, s, Value::Null),
                Err(ScalarError::Invalid(s)) if s == "Clang timed out" => {
                    (Outcome::Inconclusive, s, Value::Null)
                }
                Err(err) => return Err(err),
            };
            campaign.observations.push(Observation {
                edit,
                id,
                source_sha256: digest,
                outcome,
                reason,
                evidence,
            });
        }
        self.verify_live()?;
        Ok(campaign)
    }
}

fn evaluate(
    original: &CfgFunction,
    mut cfg: CfgFunction,
    e: &Expectation,
) -> Result<(Outcome, String, Value), ScalarError> {
    if !total(&cfg) {
        return Err(ScalarError::Unsupported(
            "unsupported mutant control flow".into(),
        ));
    }
    // Equality of the entire typed, total SSA program is sufficient. A
    // successful test or a weaker postcondition is never an equivalence proof.
    if cfg.params == original.params
        && cfg.return_type == original.return_type
        && cfg.entry_block == original.entry_block
        && cfg.blocks == original.blocks
        && cfg.semantics == original.semantics
    {
        return Ok((
            Outcome::Equivalent,
            "identical typed control flow".into(),
            json!({"cfg":cfg.fingerprint}),
        ));
    }
    use contracts_sidecar::{parse_contract_expr, ClausePhase};
    let env = build_contract_env_from_cfg(&cfg);
    cfg.contract.requires = e
        .assumptions
        .iter()
        .chain([&e.trigger])
        .map(|p| parse_contract_expr(p, ClausePhase::Requires, &env).map_err(|err| err.to_string()))
        .collect::<Result<_, _>>()?;
    cfg.contract.ensures =
        vec![parse_contract_expr(&e.property, ClausePhase::Ensures, &env)
            .map_err(|e| e.to_string())?];
    let cfg = cfg.seal().map_err(|e| e.to_string())?;
    let report =
        verify_cfg_function(&cfg, &VcVerifyOptions::default()).map_err(|e| e.to_string())?;
    let evidence = json!({"cfg":report.cfg_fingerprint,"conditions":report.vc_results});
    if !report.unsupported_constructs.is_empty()
        || report
            .vc_results
            .iter()
            .any(|r| matches!(r.outcome, VcOutcome::Unsupported { .. }))
    {
        return Ok((
            Outcome::Unsupported,
            "unsupported mutant obligations".into(),
            evidence,
        ));
    }
    if !report.unknown_reasons.is_empty()
        || report
            .vc_results
            .iter()
            .any(|r| r.vc.kind != VcKind::Postcondition && !r.outcome.is_proved())
    {
        return Ok((
            Outcome::Inconclusive,
            "incomplete safety or solver result".into(),
            evidence,
        ));
    }
    let mut checked = false;
    for r in &report.vc_results {
        if r.vc.kind != VcKind::Postcondition {
            continue;
        }
        if let VcOutcome::Refuted(cex) = &r.outcome {
            if !verify_counterexample_against_vc(&r.vc, cex) {
                return Err(ScalarError::Invalid(
                    "invalid behavioral counterexample".into(),
                ));
            }
            return Ok((
                Outcome::Detected,
                "checked expectation violation".into(),
                evidence,
            ));
        }
        checked |= r.outcome.is_proved();
    }
    if !checked || report.overall_status != ProofStatus::Proved {
        return Ok((
            Outcome::Inconclusive,
            "no complete postcondition result".into(),
            evidence,
        ));
    }
    Ok((
        Outcome::Survived,
        "expectation still holds".into(),
        evidence,
    ))
}
