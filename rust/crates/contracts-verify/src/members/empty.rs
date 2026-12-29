//! A no-op preserves any predicate of the unchanged frame. A predicate
//! stated only as a postcondition would still need a separate proof.
use super::{
    equation, ident, lvalue_ref_type, split_params_and_suffix, split_signature, Equation, Member,
    TargetBlock,
};

pub(super) fn guarded(t: &TargetBlock, eq: &Equation) -> bool {
    let Some(("void", rest)) = split_signature(&t.bind.canonical_signature) else {
        return false;
    };
    let Some((params, suffix)) = split_params_and_suffix(rest) else {
        return false;
    };
    let q = &t.bind.qualifiers;
    let whole = eq.clause == "self == old(self)";
    if q.is_static
        || (q.is_const && !whole)
        || !matches!(
            (q.is_const, q.exception_specification, suffix),
            (false, 0, "")
                | (false, 4, " noexcept")
                | (true, 0, " const")
                | (true, 4, " const noexcept")
        )
    {
        return false;
    }
    let receiver = match t.stub.params.as_slice() {
        [receiver] if params.is_empty() => receiver,
        [receiver, arg]
            if !whole
                && lvalue_ref_type(params)
                && !params.contains(',')
                && ident(&arg.name)
                && !matches!(arg.name.as_str(), "self" | "result" | "exception") =>
        {
            receiver
        }
        _ => return false,
    };
    if receiver.name != "self"
        || t.is_pure
        || (whole && (!receiver.is_ref || receiver.is_const != q.is_const))
    {
        return false;
    }
    // The modifies set is an upper bound. This implementation writes
    // neither the receiver nor the optional reference argument.
    let modifies = t.modifies();
    match modifies.as_slice() {
        [m] if m.text == "nothing" || (!whole && m.text == "self") => (),
        [m, n]
            if m.text == "self" && t.stub.params.get(1).is_some_and(|arg| n.text == arg.name) => {}
        _ => return false,
    }
    let requires = t.requires();
    let posts = t.ensures();
    if requires.is_empty()
        || requires.len() != t.antt_decls.len()
        || t.clauses.len() != requires.len() + posts.len() + 1 + modifies.len()
        || (!whole && (eq.fields.is_empty() || !eq.fields.iter().all(|name| ident(name))))
    {
        return false;
    }
    let repeat = match posts.as_slice() {
        [post] if whole && post.text == eq.clause => false,
        [first, post] if first.text == requires[0].text && post.text == eq.clause => true,
        _ => return false,
    };
    let mut names = std::collections::BTreeSet::new();
    for (i, (decl, clause)) in t.antt_decls.iter().zip(requires).enumerate() {
        let name = decl.name.as_str();
        // Only a predicate on the stable receiver can be repeated on exit.
        // Nullary environmental facts are entry assumptions only.
        let args = match decl.params.as_slice() {
            [arg] if arg == "self" && (whole || i == 0) => "self",
            [] if (whole && !repeat) || i != 0 => "",
            _ => return false,
        };
        if !super::guard_name(name)
            || name == "old"
            || !names.insert(name)
            || decl.return_type != "bool"
            || clause.text != format!("{name}({args})")
        {
            return false;
        }
    }
    equation(&Member::NoOp, &eq.clause).is_some_and(|actual| {
        actual.code == eq.code && actual.result == eq.result && actual.fields == eq.fields
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::members::pure_source_contract;

    const BLOCK: &str = r#"
//@ target sample::item::wait()
//@ bind {"canonical_signature":"void ()","id":"clang:wait","owner":{"column":4,"file":"item.hh","line":3,"offset":51},"ownership":"definition","profiles":{},"qualifiers":{"const":false,"exception_specification":0,"ref":"none","static":false},"template_context":[],"template_parameters":[]}
//@ status ready
//@ antt ready(self) -> bool
//@ requires ready(self)
//@ ensures ready(self)
//@ ensures self.x == old(self.x)
//@ throws false
//@ modifies self
void c_wait(item& self);
"#;

    fn check(text: &str, eq: &Equation) -> bool {
        let sidecar =
            contracts_sidecar::parse_sidecar_str("item.hh.contracts.hpp", text, Some("item.hh"))
                .unwrap();
        pure_source_contract(&sidecar.target_blocks[0], &Member::NoOp, eq)
    }

    #[test]
    fn whole_receiver_accepts_entry_facts_without_promoting_them_to_invariants() {
        let eq = equation(&Member::NoOp, "self == old(self)").unwrap();
        let whole = BLOCK
            .replace("self.x", "self")
            .replace("modifies self", "modifies nothing");
        let entry = whole
            .replace("//@ ensures ready(self)\n", "")
            .replace("ready(self)", "ready()");
        let shared = entry
            .replace("void ()", "void () const")
            .replace("\"const\":false", "\"const\":true")
            .replace("item& self", "const item& self");
        let paired = shared.replace("ready()", "ready(self)").replace(
            "//@ requires ready(self)",
            "//@ antt active(self) -> bool\n//@ requires ready(self)\n//@ requires active(self)",
        );
        for valid in [&whole, &entry, &shared, &paired] {
            assert!(check(valid, &eq), "{valid}");
        }
        for bad in [
            whole.replace("ready(self)", "ready()"),
            entry.replace("requires ready()", "requires ready(self)"),
            entry.replace("modifies nothing", "modifies self"),
            shared.replace("const item&", "item&"),
            shared.replace("const item&", "const item"),
            paired.replace("active(self)", "ready(self)"),
            paired.replace("ensures self", "ensures extra(self)\n//@ ensures self"),
            paired.replace("self == old(self)", "self == old(other)"),
            paired.replace("throws false", "throws true"),
        ] {
            assert!(!check(&bad, &eq), "{bad}");
        }
    }

    #[test]
    fn only_entry_predicates_are_preserved() {
        let mut eq = equation(&Member::NoOp, "self.x == old(self.x)").unwrap();
        assert!(check(BLOCK, &eq));
        assert!(check(
            &BLOCK.replace("modifies self", "modifies nothing"),
            &eq
        ));
        for (from, to) in [
            ("requires ready(self)", "requires true"),
            ("ensures ready(self)", "ensures valid(self)"),
            ("antt ready(self)", "antt ready(other)"),
            ("antt ready(self) -> bool", "antt ready(self) -> integer"),
            ("throws false", "throws true"),
            ("modifies self", "modifies self.x"),
            ("void ()", "void (sample::owner)"),
            ("void ()", "void (int)"),
            ("void ()", "void () const"),
            ("old(self.x)", "old(self.y)"),
            ("throws false", "ensures extra(self)\n//@ throws false"),
            ("static\":false", "static\":true"),
        ] {
            assert!(!check(&BLOCK.replace(from, to), &eq), "{to}");
        }
        eq.result = "put m 4 0".into();
        assert!(!check(BLOCK, &eq));
    }
}
