//! Exercise the production mutation engine in isolated C++ projects.
//! Expected outcomes apply only after discovery. No edits are supplied.
use crate::expectations::{mutations::Outcome, CompilationInputs};
use contracts_schema::expectations::{Binding, Expectation};
use serde_json::{json, Value};
use std::{fs, time::Duration};

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
enum Case {
    PositiveBranch,
    UnreachableReturn,
    DeducedReturn,
    Deadline,
    Dependency,
}

impl Case {
    fn run(self) -> Result<Value, String> {
        use Outcome::*;
        let expected: &[Outcome] = match self {
            Self::PositiveBranch => &[Detected, Detected, Survived, Detected, Detected, Survived],
            // Replacing the live return leaves an unused parameter. Changing
            // the return after it leaves the typed control flow unchanged.
            Self::UnreachableReturn => &[Invalid, Equivalent],
            // The integer literal changes the deduced result type.
            Self::DeducedReturn => &[Unsupported],
            Self::Deadline => &[Inconclusive],
            Self::Dependency => &[Detected],
        };
        let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
        let root = dir.path();
        let write =
            |name: &str, text: &str| fs::write(root.join(name), text).map_err(|e| e.to_string());
        let body = match self {
            Self::PositiveBranch => "if (x > 0) return x; return 0;",
            Self::UnreachableReturn => "return x; return 1;",
            Self::Dependency => "\n#if RETAIN\nreturn x;\n#else\nreturn 0;\n#endif\n",
            _ => "return x;",
        };
        let (ret, ty) = if self == Self::DeducedReturn {
            ("auto", "unsigned int")
        } else {
            ("int", "int")
        };
        let mut flags = vec!["-std=c++20".into()];
        let mut inputs = CompilationInputs::default();
        let mut prefix = "";
        match self {
            Self::UnreachableReturn => flags.push("-Werror=unused-parameter".into()),
            Self::Deadline => inputs.mutation_timeout = Some(Duration::ZERO),
            Self::Dependency => {
                write("policy.h", "#define RETAIN 1\n")?;
                prefix = "#include \"policy.h\"\n";
            }
            _ => {}
        }
        let source = format!("{prefix}{ret} select_value({ty} x) {{ {body} }}\n");
        let binding = json!({
            "canonical_signature":format!("{ty} ({ty})"),"id":"clang:select_value",
            "owner":{"column":ret.len()+2,"file":"select.cc","line":prefix.lines().count()+1,
                "offset":prefix.len()+ret.len()+1},
            "ownership":"definition","profiles":{"dev":{}},
            "qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},
            "template_context":[],"template_parameters":[]
        });
        write("select.cc", &source)?;
        write(
            "select.cc.contracts.hpp",
            &format!(
                r#"//@ target select_value({ty})
//@ bind {binding}
//@ status ready
//@ requires x >= 0
//@ ensures result == x
//@ throws false
//@ modifies nothing
{ty} c_select_value({ty} x);
"#
            ),
        )?;
        let requirement = "A positive input produces a positive result.";
        write("spec.md", requirement)?;
        let e = Expectation {
            id: "positive".into(),
            behavior: requirement.into(),
            trigger: "x > 0".into(),
            property: "result > 0".into(),
            profiles: vec!["dev".into()],
            assumptions: vec![],
            exclusions: vec![],
            evidence: vec!["spec.md".into()],
            binding: Binding::Function {
                source: "select.cc".into(),
                sidecar: "select.cc.contracts.hpp".into(),
                target_id: "clang:select_value".into(),
            },
            require_executable: false,
        };
        let mut campaign = inputs
            .automatic_mutations(root, &e, "dev", &flags)
            .map_err(|err| err.to_string())?;
        let outcomes = campaign
            .observations
            .iter()
            .map(|o| o.outcome)
            .collect::<Vec<_>>();
        if outcomes != expected || !campaign.skipped.is_empty() {
            return Err(format!(
                "unexpected mutation outcomes for {source:?}: {outcomes:?}"
            ));
        }
        for observation in &mut campaign.observations {
            // Clang prints the fresh temporary directory in diagnostics.
            observation.reason = observation
                .reason
                .replace(root.to_string_lossy().as_ref(), "<root>");
            if observation.outcome == Inconclusive && observation.reason != "Clang timed out" {
                return Err("expected the compiler deadline to expire".into());
            }
        }
        if fs::read_to_string(root.join("select.cc")).map_err(|e| e.to_string())? != source {
            return Err("source mutation escaped its overlay".into());
        }
        let mut receipt = json!({"cfg":campaign.baseline_cfg});
        campaign.attach_to(&mut receipt)?;
        crate::expectations::mutations::validate_scalar_campaign(&e, "dev", &receipt)?;
        let mut report = json!({"name":self,"source":source,"expectation":e,"campaign":receipt});
        if self == Self::Dependency {
            inputs.verify_live()?;
            write("policy.h", "#define RETAIN 0\n")?;
            if inputs.verify_live().is_ok() {
                return Err("compiler dependency drift went undetected".into());
            }
            write("policy.h", "#define RETAIN 1\n")?;
            inputs.verify_live()?;
            report["changed_dependency_rejected"] = json!("policy.h");
        }
        Ok(report)
    }
}

/// Successful controls show that the expected distinctions were made.
/// These synthetic cases confer no production proof or mutation credit.
pub fn run() -> Result<Value, String> {
    let cases = [
        Case::PositiveBranch,
        Case::UnreachableReturn,
        Case::DeducedReturn,
        Case::Deadline,
        Case::Dependency,
    ]
    .into_iter()
    .map(Case::run)
    .collect::<Result<Vec<_>, _>>()?;
    Ok(json!({"kind":"vc-mutation-benchmark","cases":cases}))
}
