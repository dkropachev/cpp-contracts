//! Reduce a defined getter model to the very same postcondition as the
//! field equation. An opaque predicate is never a definition.
use super::{
    equation, guard_name, primary_read_contract, pure_source_contract, Equation, Member, Read,
    TargetBlock,
};
use contracts_frontend_cpp::members::PrimaryRead;
use contracts_sidecar::ClauseKind;

#[derive(serde::Serialize)]
pub struct FieldModel<'a> {
    definition: &'a str,
    postcondition: &'a str,
    expanded: &'a str,
}

/// The equation theorem discharges both occurrences of the same proposition.
/// Keep the original block hash and the exact substitution in the evidence.
pub fn field_model<'a>(
    target: &'a TargetBlock,
    member: &Member,
    eq: &Equation,
    primary: Option<&PrimaryRead>,
) -> Option<FieldModel<'a>> {
    let Member::Getter(Read::Field(field) | Read::RefField(field)) = member else {
        return None;
    };
    let models = target.models();
    let [model] = models.as_slice() else {
        return None;
    };
    let posts = target.ensures();
    let [alias, direct] = posts.as_slice() else {
        return None;
    };
    let (name, _) = model.text.split_once('(')?;
    let actual = equation(member, &direct.text)?;
    if !guard_name(name)
        || !guard_name(field)
        || matches!(name, "old" | "math" | "machine")
        || target.antt_decls.iter().any(|d| d.name == name)
        || target.status != contracts_schema::AnnotationStatus::Ready
        || model.line >= alias.line
        || !matches!(target.stub.params.as_slice(), [p] if p.name == "self"
            && p.is_ref && p.is_const == target.bind.qualifiers.is_const)
        || eq.clause != direct.text
        || actual.code != eq.code
        || actual.result != eq.result
        || actual.fields != eq.fields
    {
        return None;
    }
    let relation = model.text == format!("{name}(self, result) -> bool = {}", direct.text)
        && alias.text == format!("{name}(self, result)");
    let flag = matches!(member, Member::Getter(Read::Field(_)))
        && target.bind.canonical_signature.starts_with("bool ()")
        && model.text == format!("{name}(self) -> bool = self.{field}")
        && alias.text == format!("result == {name}(self)");
    if !relation && !flag {
        return None;
    }

    // After exact expansion and deduplication, check the entire remaining
    // contract, including the original caller guards and write frame.
    let mut reduced = target.clone();
    reduced.clauses.retain(|c| {
        c.kind != ClauseKind::Model && !(c.kind == ClauseKind::Ensures && c.text == alias.text)
    });
    let checked = if target.bind.template_context.is_empty() {
        pure_source_contract(&reduced, member, eq)
    } else {
        primary_read_contract(&reduced, member, eq, primary?)
    };
    checked.then_some(FieldModel {
        definition: &model.text,
        postcondition: &alias.text,
        expanded: &direct.text,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = r#"
//@ target sample::item::flag() const noexcept
//@ bind {"canonical_signature":"bool () const noexcept","id":"clang:flag","owner":{"column":4,"file":"item.hh","line":3,"offset":51},"ownership":"definition","profiles":{},"qualifiers":{"const":true,"exception_specification":4,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ pure
//@ antt ready(self) -> bool
//@ model reads_flag(self, result) -> bool = result == self.enabled
//@ requires ready(self)
//@ ensures reads_flag(self, result)
//@ ensures result == self.enabled
//@ throws false
//@ modifies nothing
bool c_item(const Item& self) noexcept;
"#;

    fn block(text: &str) -> TargetBlock {
        contracts_sidecar::parse_sidecar_str("item.hh.contracts.hpp", text, Some("item.hh"))
            .unwrap()
            .target_blocks
            .remove(0)
    }

    #[test]
    fn field_model_requires_exact_expansion_and_the_original_frame() {
        let member = Member::Getter(Read::Field("enabled".into()));
        let mut eq = equation(&member, "result == self.enabled").unwrap();
        let flag = SOURCE
            .replace(
                "reads_flag(self, result) -> bool = result == self.enabled",
                "is_on(self) -> bool = self.enabled",
            )
            .replace(
                "ensures reads_flag(self, result)",
                "ensures result == is_on(self)",
            );
        for text in [SOURCE, &flag] {
            let b = block(text);
            let model = field_model(&b, &member, &eq, None).unwrap();
            assert_eq!(model.expanded, eq.clause);
            assert_eq!(model.definition, b.models()[0].text);
            assert_eq!(model.postcondition, b.ensures()[0].text);
            assert!(!pure_source_contract(&b, &member, &eq));
        }
        for (from, to) in [
            (
                "model reads_flag(self, result) -> bool = result == self.enabled",
                "antt reads_flag(self, result) -> bool",
            ),
            (
                "bool = result == self.enabled",
                "bool = result == self.other",
            ),
            ("bool = result == self.enabled", "bool = true"),
            (
                "ensures result == self.enabled",
                "ensures result == self.other",
            ),
            (
                "ensures reads_flag(self, result)",
                "ensures reads_flag(result, self)",
            ),
            ("reads_flag", "ready"),
            ("reads_flag", "old"),
            ("requires ready(self)", "requires true"),
            ("modifies nothing", "modifies self"),
            ("throws false", "throws true"),
            ("throws false", "ensures true\n//@ throws false"),
            ("const Item& self", "const Item self"),
            (
                "status ready",
                "status ready\n//@ model alias(self) -> bool = self.enabled",
            ),
        ] {
            assert!(
                field_model(&block(&SOURCE.replace(from, to)), &member, &eq, None).is_none(),
                "{to}"
            );
        }
        let mut template = block(SOURCE);
        template.bind.template_context.push(serde_json::json!({}));
        assert!(field_model(&template, &member, &eq, None).is_none());
        assert!(field_model(
            &block(&flag.replace("bool ()", "int ()")),
            &member,
            &eq,
            None
        )
        .is_none());
        eq.result = "m".into();
        assert!(field_model(&block(SOURCE), &member, &eq, None).is_none());
    }

    #[test]
    fn field_model_distinguishes_a_reference_from_a_copy() {
        let b = block(
            &SOURCE
                .replace("bool ()", "const Record &()")
                .replace("bool c_item", "const Record& c_item"),
        );
        let read = Member::Getter(Read::RefField("enabled".into()));
        let eq = equation(&read, "result == self.enabled").unwrap();
        assert!(field_model(&b, &read, &eq, None).is_some());
        let copy = Member::Getter(Read::CopyField("enabled".into()));
        assert!(field_model(&b, &copy, &eq, None).is_none());
    }
}
