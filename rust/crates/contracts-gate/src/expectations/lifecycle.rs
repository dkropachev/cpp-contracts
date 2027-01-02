//! Report evidence obtained in this invocation. These labels never grant credit.
use super::*;

pub(super) struct Status<'a> {
    pub stage: Stage,
    pub approval: &'static str,
    pub conflicts: &'a [String],
    pub applicable: bool,
    pub gaps: &'a [String],
}

impl Status<'_> {
    // The assessment counts each of these properties once per expectation
    // after checking all its profiles. Take a snapshot across exactly one row.
    pub fn report(&self, before: &Adequacy, after: &Adequacy) -> Value {
        let validating = !matches!(self.stage, Stage::Inventory | Stage::Approvals);
        let proving = matches!(self.stage, Stage::Prove | Stage::Mutate | Stage::Verify);
        let valid = validating
            && self.applicable
            && self.conflicts.is_empty()
            && after.satisfiable > before.satisfiable
            && after.non_vacuous > before.non_vacuous;
        let proved = proving
            && after.source_proved > before.source_proved
            && after.implication_proved > before.implication_proved;
        let accepted = self.approval == "accepted";
        let verified =
            self.stage == Stage::Verify && accepted && valid && proved && self.gaps.is_empty();
        let state = if verified {
            "verified"
        } else if accepted {
            "accepted"
        } else if valid {
            "validated"
        } else {
            "formalized"
        };
        json!({
            "state":state,
            "approval":self.approval,
            "validation":if !validating {"not-checked"} else if valid {"passed"} else {"incomplete"},
            "proof":if !proving {"not-checked"} else if proved {"proved"} else {"incomplete"},
            "verification":if self.stage != Stage::Verify {"not-checked"} else if verified {"passed"} else {"blocked"},
            "conflicts":self.conflicts,
            "gaps":self.gaps,
        })
    }
}

/// Show a review in progress without relying on a target-provided assertion
/// about the reviewer or modifying the trusted integration baseline.
pub fn observe_pull(root: &Path, number: u64, assessment: &Assessment) -> Result<Value, String> {
    if number == 0 {
        return Err("expected a positive pull request number".into());
    }
    let inventory = contracts_sidecar::expectations::inventory(root)?;
    let repo = &inventory.repository;
    let pull = Pull::fetch(repo, number)?;
    let git = |args: &[&str]| {
        let output = Command::new("git")
            .current_dir(root)
            .args(args)
            .output()
            .map_err(|e| e.to_string())?;
        if !output.status.success() {
            return Err("cannot determine inventory revision".to_string());
        }
        String::from_utf8(output.stdout).map_err(|e| e.to_string())
    };
    let head = git(&["rev-parse", "--verify", "HEAD"])?;
    let head = head.trim();
    let report = pull_snapshot(&pull, repo, number, head)?;
    if assessment.results.len() != inventory.expectations.len() {
        return Err("inventory changed before PR inspection".into());
    }
    // The manifest can reference ignored or untracked inputs. Compare each
    // recorded file to the Git object even if git status reports no changes.
    let mut files = BTreeMap::new();
    for (e, row) in inventory.expectations.iter().zip(&assessment.results) {
        if row["expectation"] != json!(e) {
            return Err("PR inventory entry differs".into());
        }
        let graph = row["provenance"]["files"]
            .as_object()
            .ok_or("expected inventory provenance")?;
        for (file, edge) in graph {
            let hash = edge["sha256"].as_str().ok_or("missing evidence digest")?;
            if files
                .insert(file.as_str(), hash)
                .is_some_and(|prior| prior != hash)
            {
                return Err(format!("conflicting inventory revisions for {file}"));
            }
        }
    }
    for file in [MANIFEST, "contracts.toml"] {
        if show(root, head, file)?
            != contracts_schema::read_regular_bytes(&root.join(file)).map_err(|e| e.to_string())?
        {
            return Err(format!("PR content differs for {file}"));
        }
    }
    for (file, hash) in files {
        let path =
            contracts_schema::strict_contained_path(root, file).map_err(|e| e.to_string())?;
        if contracts_schema::sha256_bytes(&show(root, head, file)?) != hash
            || contracts_schema::sha256_file(&path).map_err(|e| e.to_string())? != hash
        {
            return Err(format!("PR evidence differs for {file}"));
        }
    }
    if git(&["rev-parse", "--verify", "HEAD"])?.trim() != head {
        return Err("checkout moved during PR inspection".into());
    }
    Ok(report)
}

fn pull_snapshot(pull: &Pull, repo: &str, number: u64, head: &str) -> Result<Value, String> {
    let pr = &pull.metadata;
    let author = pr["user"]["id"]
        .as_u64()
        .filter(|id| *id > 0)
        .ok_or("missing PR author")?;
    if pr["base"]["repo"]["full_name"] != repo
        || pr["number"] != number
        || pr["head"]["sha"] != head
        || !matches!(pr["state"].as_str(), Some("open" | "closed"))
        || !pr["merged"].is_boolean()
    {
        return Err("inventory checkout does not match the target PR head".into());
    }
    let decisions = pull
        .effective
        .values()
        .filter(|r| {
            r["commit_id"] == head
                && r["user"]["type"] == "User"
                && r["user"]["id"]
                    .as_u64()
                    .is_some_and(|id| id != 0 && id != author)
                && r["id"].as_u64().is_some_and(|id| id > 0)
        })
        .map(|r| json!({"review_id":r["id"],"reviewer_id":r["user"]["id"],"state":r["state"]}))
        .collect::<Vec<_>>();
    Ok(json!({"repository":repo,"number":number,"head":head,
        "state":pr["state"],"merged":pr["merged"],"author_id":author,
        "other_user_reviews":decisions, "authority_checked":false}))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn acceptance_requires_separate_live_proof_and_unblocked_verification() {
        let before = Adequacy::default();
        let mut after = Adequacy {
            satisfiable: 1,
            non_vacuous: 1,
            ..Adequacy::default()
        };
        let mut row = Status {
            stage: Stage::Verify,
            approval: "accepted",
            applicable: true,
            conflicts: &[],
            gaps: &[],
        };
        assert_eq!(row.report(&before, &after)["state"], "accepted");
        after.implication_proved = 1;
        after.source_proved = 1;
        assert_eq!(row.report(&before, &after)["state"], "verified");
        let gaps = vec!["outstanding mutation".to_string()];
        row.gaps = &gaps;
        assert_eq!(row.report(&before, &after)["verification"], "blocked");
        row.gaps = &[];
        row.approval = "stale";
        assert_eq!(row.report(&before, &after)["state"], "validated");
        assert_eq!(row.report(&before, &after)["verification"], "blocked");
        // A prior row's totals cannot give a later row credit.
        assert_eq!(row.report(&after, &after)["state"], "formalized");
        assert_eq!(row.report(&after, &after)["proof"], "incomplete");
    }

    #[test]
    fn pull_observation_is_bound_to_the_head_and_excludes_self_and_bots() {
        let repo = "example/project";
        let head = "e".repeat(40);
        let mut pull = Pull {
            metadata: json!({"number":3,"base":{"repo":{"full_name":repo}},
            "head":{"sha":head},"state":"open","merged":false,"user":{"id":1}}),
            effective: Default::default(),
        };
        for (name, id, kind, sha) in [
            ("author", 1, "User", &head),
            ("other", 2, "User", &head),
            ("bot", 3, "Bot", &head),
            ("old", 4, "User", &"a".repeat(40)),
        ] {
            pull.effective.insert(
                name.into(),
                json!({"commit_id":sha,"state":"APPROVED",
                "id":100+id,"user":{"id":id,"type":kind}}),
            );
        }
        let observed = pull_snapshot(&pull, repo, 3, &head).unwrap();
        assert_eq!(observed["authority_checked"], false);
        assert_eq!(
            observed["other_user_reviews"],
            json!([{"state":"APPROVED","review_id":102,"reviewer_id":2}])
        );
        assert!(pull_snapshot(&pull, "another/project", 3, &head).is_err());
        assert!(pull_snapshot(&pull, repo, 4, &head).is_err());
        assert!(pull_snapshot(&pull, repo, 3, &"a".repeat(40)).is_err());
    }
}
