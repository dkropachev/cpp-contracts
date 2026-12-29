//! Complete contracts for a single field assignment or a read whose
//! only extra condition is a named caller obligation.
use super::{
    copyable_value_type, equation, ident, lvalue_ref_type, pure_getter, scalar, singleton,
    split_params_and_suffix, split_signature, value_type, Equation, Initial, Member, Read,
    TargetBlock,
};

pub(super) fn precondition(t: &TargetBlock, guard: Option<&str>) -> bool {
    preconditions(t, guard.as_slice())
}

pub(super) fn preconditions(t: &TargetBlock, guards: &[&str]) -> bool {
    if guards.is_empty() {
        return t.antt_decls.is_empty() && singleton(t.requires(), "true");
    }
    named_requirements(t, guards, &t.requires())
}

pub(super) fn dereference_requirements(t: &TargetBlock, guards: &[&str], field: &str) -> bool {
    let requirements = t.requires();
    let Some((nonnull, named)) = requirements.split_last() else {
        return false;
    };
    nonnull.text == format!("self.{field} != nullptr") && named_requirements(t, guards, named)
}

fn named_requirements(
    t: &TargetBlock,
    guards: &[&str],
    requirements: &[&contracts_sidecar::ContractClause],
) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    guards.len() == requirements.len()
        && guards.len() == t.antt_decls.len()
        && guards
            .iter()
            .zip(&t.antt_decls)
            .zip(requirements)
            .all(|((&name, decl), clause)| {
                super::guard_name(name)
                    && seen.insert(name)
                    && decl.name == name
                    && decl.params == ["self"]
                    && decl.return_type == "bool"
                    && clause.text == format!("{name}(self)")
            })
}

// An equation quantified over every frame needs no hypothesis about the
// predicate. Record the restriction on callers without assuming its truth
// in the kernel or treating it as a proved fact about the environment.
pub(super) fn complete(t: &TargetBlock, member: &Member, eq: &Equation) -> bool {
    let Some((result, rest)) = split_signature(&t.bind.canonical_signature) else {
        return false;
    };
    let Some((params, suffix)) = split_params_and_suffix(rest) else {
        return false;
    };
    let guard = t.antt_decls.first().map(|decl| decl.name.as_str());
    let constant = matches!(member, Member::Getter(Read::Constant { .. }));
    if (!constant && (t.clauses.len() != 4 || !precondition(t, guard)))
        || !singleton(t.ensures(), &eq.clause)
    {
        return false;
    }
    // Reject equations for another operation even if the postcondition
    // has the same spelling.
    if !equation(member, &eq.clause).is_some_and(|expected| {
        expected.code == eq.code && expected.result == eq.result && expected.fields == eq.fields
    }) {
        return false;
    }
    match member {
        Member::Getter(Read::Constant { is_bool, .. }) => {
            let guards: Vec<_> = t.antt_decls.iter().map(|d| d.name.as_str()).collect();
            if *is_bool {
                super::bool_constant_contract(t, &eq.clause, &guards)
            } else {
                params.is_empty()
                    && scalar(result)
                    && super::getter_requirements(t, &eq.clause, &guards, suffix)
            }
        }
        Member::Getter(read) => {
            guard.is_some()
                && params.is_empty()
                && pure_getter(t, &eq.clause, guard, suffix)
                && match read {
                    Read::Field(name) => {
                        (ident(name) && value_type(result))
                            || (name.split('.').count() == 2
                                && super::field_path(name)
                                && matches!(result, "unsigned long" | "unsigned long long"))
                    }
                    Read::RefField(name) => ident(name) && lvalue_ref_type(result),
                    Read::CopyField(name) => ident(name) && copyable_value_type(result),
                    _ => false,
                }
        }
        Member::Setter {
            parameters,
            assignments,
        } => {
            let q = &t.bind.qualifiers;
            if result != "void"
                || q.is_const
                || q.is_static
                || t.is_pure
                || !matches!(
                    (q.exception_specification, suffix),
                    (0, "") | (4, " noexcept")
                )
                || assignments.len() != 1
            {
                return false;
            }
            let Some((field, value)) = assignments.first_key_value() else {
                return false;
            };
            if !ident(field) || !singleton(t.modifies(), &format!("self.{field}")) {
                return false;
            }
            match (value, parameters.as_slice()) {
                (Initial::Parameter(0), [name]) => {
                    ident(name)
                        && !matches!(name.as_str(), "self" | "result" | "exception")
                        && super::split_top_level_params(params)
                            .is_some_and(|ps| matches!(ps.as_slice(), [ty] if value_type(ty)))
                        && eq.clause == format!("self.{field} == {name}")
                }
                (Initial::Bool(value), []) => {
                    params.is_empty() && eq.clause == format!("self.{field} == {value}")
                }
                _ => false,
            }
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::members::{pure_projection, pure_source_contract};

    fn contract(spec: &str, sig: &str) -> TargetBlock {
        let text = r#"
//@ target sample::item::apply()
//@ bind {"canonical_signature":"SIGNATURE","id":"clang:apply","owner":{"column":4,"file":"item.hh","line":3,"offset":51},"ownership":"definition","profiles":{},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
SPEC
//@ throws false
void c_item(void* self);
"#.replace("SIGNATURE",sig).replace("SPEC",spec);
        contracts_sidecar::parse_sidecar_str("item.hh.contracts.hpp", &text, Some("item.hh"))
            .unwrap()
            .target_blocks
            .remove(0)
    }

    const SET: &str = "//@ requires true\n//@ ensures self.limit == n\n//@ modifies self.limit";
    const GET:&str = "//@ pure\n//@ antt ready(self) -> bool\n//@ requires ready(self)\n//@ ensures result == self.limit\n//@ modifies nothing";

    #[test]
    fn boolean_getter_requires_all_named_predicates() {
        let m = Member::Getter(Read::Constant {
            is_bool: true,
            value: 0,
        });
        let eq = equation(&m, "result == false").unwrap();
        let spec = "//@ pure\n//@ antt owned(self) -> bool\n//@ antt live(self) -> bool\n//@ requires owned(self)\n//@ requires live(self)\n//@ ensures result == false\n//@ modifies nothing";
        let matches = |s: &str| pure_source_contract(&contract(s, "bool ()"), &m, &eq);
        assert!(matches(spec));
        for changed in [
            spec.replace("//@ requires live(self)\n", ""),
            spec.replace("requires live(self)", "requires other(self)"),
            spec.replace("live(self)", "owned(self)"),
            spec.replace("ensures result == false", "ensures result == true"),
            spec.replace("modifies nothing", "modifies self"),
        ] {
            assert!(!matches(&changed));
        }
    }

    #[test]
    fn complete_setter_needs_exactly_one_named_write() {
        let mut m = Member::Setter {
            parameters: vec!["n".into()],
            assignments: [("limit".into(), Initial::Parameter(0))].into(),
        };
        let eq = equation(&m, "self.limit == n").unwrap();
        let block = contract(SET, "void (unsigned long)");
        assert!(pure_source_contract(&block, &m, &eq));
        let guarded = SET.replace(
            "//@ requires true",
            "//@ antt ready(self) -> bool\n//@ requires ready(self)",
        );
        assert!(pure_source_contract(
            &contract(&guarded, "void (unsigned long)"),
            &m,
            &eq
        ));
        for clause in ["self.other", "self", "nothing"] {
            let changed = SET.replace("modifies self.limit", &format!("modifies {clause}"));
            assert!(!pure_source_contract(
                &contract(&changed, "void (unsigned long)"),
                &m,
                &eq
            ));
        }
        for sig in [
            "item &(unsigned long)",
            "void (unsigned long &)",
            "void (unsigned long, bool)",
            "void (item)",
            "void ()",
        ] {
            assert!(!pure_source_contract(&contract(SET, sig), &m, &eq));
        }
        let Member::Setter { assignments, .. } = &mut m else {
            unreachable!()
        };
        assignments.insert("other".into(), Initial::Bool(true));
        let partial = equation(&m, "self.limit == n").unwrap();
        assert!(!pure_source_contract(&block, &m, &partial));
        assert!(!pure_source_contract(&block, &m, &eq));
    }

    #[test]
    fn boolean_write_rejects_swapped_values_and_purity() {
        let m = Member::Setter {
            parameters: vec![],
            assignments: [("enabled".into(), Initial::Bool(true))].into(),
        };
        let eq = equation(&m, "self.enabled == true").unwrap();
        let spec = SET.replace("limit", "enabled").replace("== n", "== true");
        let mut block = contract(&spec, "void ()");
        assert!(pure_source_contract(&block, &m, &eq));
        assert!(!pure_source_contract(
            &contract(&spec.replace("== true", "== false"), "void ()"),
            &m,
            &eq
        ));
        block.is_pure = true;
        assert!(!pure_source_contract(&block, &m, &eq));
    }

    #[test]
    fn guarded_reference_requires_the_exact_direct_field_and_lvalue_result() {
        let member = Member::Getter(Read::RefField("limit".into()));
        let eq = equation(&member, "result == self.limit").unwrap();
        for sig in [
            "const ns::value &()",
            "ns::value &()",
            "const ns::box<int> &()",
        ] {
            assert!(pure_source_contract(&contract(GET, sig), &member, &eq));
        }
        for sig in [
            "ns::value ()",
            "ns::value &&()",
            "volatile int &()",
            "int &(int)",
        ] {
            assert!(!pure_source_contract(&contract(GET, sig), &member, &eq));
        }
        for spec in [
            GET.replace("//@ pure\n", ""),
            GET.replace("self.limit", "self.other"),
            GET.replace("requires ready", "requires other"),
            GET.replace("modifies nothing", "modifies self"),
            format!("{GET}\n//@ ensures ready(self)"),
        ] {
            assert!(!pure_source_contract(
                &contract(&spec, "int &()"),
                &member,
                &eq
            ));
        }
        let nested = Member::Getter(Read::RefField("node.limit".into()));
        let nested_eq = equation(&nested, "result == self.node.limit").unwrap();
        let spec = GET.replace("self.limit", "self.node.limit");
        assert!(!pure_source_contract(
            &contract(&spec, "int &()"),
            &nested,
            &nested_eq
        ));
    }

    #[test]
    fn caller_predicate_is_only_a_precondition() {
        let m = Member::Getter(Read::Field("limit".into()));
        let eq = equation(&m, "result == self.limit").unwrap();
        let block = contract(GET, "int ()");
        assert!(pure_source_contract(&block, &m, &eq));
        assert!(!pure_projection(&block, "limit"));
        for other in [
            GET.replace("requires ready", "requires other"),
            GET.replace("requires ready(self)", "requires true"),
            GET.replace("antt ready(self)", "antt ready(result)"),
            GET.replace("-> bool", "-> integer"),
            GET.replace("modifies nothing", "modifies self"),
            format!("{GET}\n//@ ensures ready(self)"),
            format!("{GET}\n//@ antt other(self) -> bool"),
        ] {
            assert!(
                !pure_source_contract(&contract(&other, "int ()"), &m, &eq),
                "{other}"
            );
        }
        let mut changed = block.clone();
        changed.bind.qualifiers.is_static = true;
        assert!(!pure_source_contract(&changed, &m, &eq));
        let mut invalid = eq;
        invalid.code = "skip".into();
        assert!(!pure_source_contract(&block, &m, &invalid));
    }
}
