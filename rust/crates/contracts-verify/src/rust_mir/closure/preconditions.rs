//! Generate a closed implication check over the *observed* argument
//! bounds, difference constraints and domain facts at each call. The input
//! digest binds those checks to this caller and the selected requirements.
use super::*;
use contracts_antt::AnTTProjectInput;
use contracts_schema::canonical_json_sha256;

pub const THEOREM: &str = "obligations.mir_call_preconditions";

#[derive(Default)]
pub(super) struct Goals {
    tests: Vec<String>,
    bindings: Vec<String>,
}

impl Goals {
    pub(super) fn bind(&mut self, site: &Value, requires: &[String]) -> Result<(), VerifyError> {
        self.bindings
            .push(canonical_json_sha256(&(site, requires))?);
        Ok(())
    }

    // Translate signed bounds to naturals by shifting *both* endpoints
    // by the same offset. abs_diff is also defined at the i128 extremes.
    fn compare(&mut self, a: i128, b: i128, strict: bool) -> bool {
        let base = a.min(b).min(0);
        let op = if strict { "ltb" } else { "leb" };
        self.tests
            .push(format!("({op} {} {})", a.abs_diff(base), b.abs_diff(base)));
        if strict {
            a < b
        } else {
            a <= b
        }
    }

    pub(super) fn interval(&mut self, lo: i128, hi: i128, op: &str, val: i128) -> bool {
        match op {
            "<" | "<=" => self.compare(hi, val, op == "<"),
            ">" | ">=" => self.compare(val, lo, op == ">"),
            "==" => self.compare(val, lo, false) && self.compare(hi, val, false),
            "!=" if hi < val => self.compare(hi, val, true),
            "!=" => self.compare(val, lo, true),
            _ => false,
        }
    }

    pub(super) fn pair(
        &mut self,
        i: usize,
        j: usize,
        strict: bool,
        args: &[Value],
        relations: &[Value],
    ) -> bool {
        let required = i128::from(strict);
        let diff = relations
            .iter()
            .filter_map(|r| {
                let [left, right, offset] = r.as_array()?.as_slice() else {
                    return None;
                };
                if left.as_u64()? != i as u64 || right.as_u64()? != j as u64 {
                    return None;
                }
                Some(i128::from(offset.as_i64()?))
            })
            .max();
        if let Some(d) = diff.filter(|&d| d >= required) {
            return self.compare(required, d, false);
        }
        let bound = |k: usize| parse_interval_json(&args.get(k)?["interval"]);
        bound(i)
            .zip(bound(j))
            .is_some_and(|((_, hi), (lo, _))| self.compare(hi, lo, strict))
    }

    pub(super) fn membership(&mut self, fact: &str, observed: &[Value]) -> bool {
        if !observed.iter().any(|v| v == fact) {
            return false;
        }
        // Intern complete domain predicates into a local, injective symbol
        // table. The binding retains the actual names and their argument.
        let mut symbols = BTreeSet::from([fact]);
        symbols.extend(observed.iter().filter_map(Value::as_str));
        let symbol = |s: &str| symbols.iter().position(|&v| v == s).unwrap();
        let required = symbol(fact);
        let values = observed
            .iter()
            .filter_map(Value::as_str)
            .map(|s| format!("(eqb {required} {})", symbol(s)))
            .collect::<Vec<_>>();
        self.tests.push(format!("({})", values.join(" || ")));
        true
    }

    pub(super) fn check<E: AnTTExecutor>(
        self,
        raw: &RawRustFunction,
        v: &mut TargetVerdict,
        engine: &VerificationEngine<E>,
    ) -> Result<(), VerifyError> {
        if self.bindings.is_empty() || !v.proof_status.is_discharged() {
            return Ok(());
        }
        if self.tests.is_empty() {
            return Err(VerifyError::IntegrityViolation(
                "empty call precondition proof".into(),
            ));
        }
        let binding = canonical_json_sha256(&(
            &raw.def_hash,
            &raw.mir_safety["provider_hash"],
            &raw.mir_safety["mir_sha256"],
            Delegations::extract(raw).ok_or_else(|| {
                VerifyError::RustMir(format!("incomplete sites for {}", raw.qualified_name))
            })?,
            &self.bindings,
        ))?;
        let checks = self.tests.join(" && ");
        let text = format!(
            "from Prim.Native.Nat use ℕ
from native.Bool use eqb, leb, ltb
from std.Bool use Bool, true, ◌&&◌, ◌||◌
from std.Path use refl, ◌≡◌

abbrev pub requires_{binding} : Bool
requires_{binding} = {checks}

pub mir_call_preconditions : requires_{binding} ≡ true
mir_call_preconditions = refl
"
        );
        let mut project = AnTTProjectInput::new("obligations");
        project.add_file("src/Lib.antt", text);
        project.show_theorem(THEOREM);
        let receipt = engine.executor().execute(&project)?;
        super::super::check_project(&receipt, &project)?;
        // Workspace composition can add requirements from another crate.
        // Replace the crate-only derivation with the complete one.
        v.theorem_names.retain(|n| n != THEOREM);
        v.conjunct_receipts
            .retain(|r| r.dual_kernel.shown_theorems != [THEOREM]);
        v.theorem_names.push(THEOREM.to_owned());
        v.conjunct_receipts.push(receipt);
        Ok(())
    }
}
