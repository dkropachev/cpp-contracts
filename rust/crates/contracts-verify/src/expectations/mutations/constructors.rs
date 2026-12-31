//! Changes that need the surrounding record in addition to the selected body.
use super::*;

fn sole_parameter(node: &Value) -> Option<&Value> {
    let mut params = children(node).iter().filter(|n| n["kind"] == "ParmVarDecl");
    let param = params.next()?;
    params.next().is_none().then_some(param)
}

impl Sites {
    pub(crate) fn constructors(
        &mut self,
        source: &str,
        definition: &Value,
        definitions: &[(String, Value)],
    ) {
        if definition["kind"] != "CXXConstructorDecl" {
            return;
        }
        let Some((qualified, _)) = definitions
            .iter()
            .find(|(_, n)| std::ptr::eq(n, definition))
        else {
            return;
        };
        let Some(param) = sole_parameter(definition) else {
            return;
        };
        let (Some(class), Some(name)) = (definition["name"].as_str(), param["name"].as_str())
        else {
            return;
        };
        let copy = format!("const {class} &");
        let ty = &param["type"]["qualType"];
        if *ty == format!("{class} &&") {
            if definitions.iter().any(|(q, n)| {
                q == qualified
                    && n["kind"] == "CXXConstructorDecl"
                    && sole_parameter(n).is_some_and(|p| p["type"]["qualType"] == copy)
            }) {
                self.delegate_move(source, definition, param, class, name);
            }
        } else if *ty == copy {
            // A nested class may hold a pointer to its enclosing record.
            // Try dropping a copied pointer based on a const boolean query
            // available on that very record. Clang rechecks access and types.
            let Some((outer, _)) = qualified
                .rsplit_once("::")
                .and_then(|(q, _)| q.rsplit_once("::"))
            else {
                return;
            };
            let pointer = format!("{} *", outer.rsplit("::").next().unwrap());
            for init in children(definition)
                .iter()
                .filter(|n| n["kind"] == "CXXCtorInitializer")
            {
                let value = &init["inner"][0];
                let member = &value["inner"][0];
                if value["castKind"] != "LValueToRValue"
                    || value["type"]["qualType"] != pointer
                    || member["kind"] != "MemberExpr"
                    || member["inner"][0]["kind"] != "DeclRefExpr"
                    || !uses_parameter(member, param)
                    || member["name"] != init["anyInit"]["name"]
                {
                    continue;
                }
                for (q, query) in definitions {
                    if q.rsplit_once("::").map(|(scope, _)| scope) != Some(outer)
                        || query["kind"] != "CXXMethodDecl"
                        || !matches!(
                            query["type"]["qualType"].as_str(),
                            Some("bool () const" | "bool () const noexcept")
                        )
                    {
                        continue;
                    }
                    let Some(method) = query["name"].as_str() else {
                        continue;
                    };
                    self.insert(source, value, "guard-pointer-copy", |v| {
                        format!("(({v}) && ({v})->{method}() ? nullptr : ({v}))")
                    });
                }
            }
        }
    }

    fn delegate_move(
        &mut self,
        source: &str,
        definition: &Value,
        param: &Value,
        class: &str,
        name: &str,
    ) {
        let Some(body) = children(definition)
            .iter()
            .find(|n| n["kind"] == "CompoundStmt")
        else {
            return;
        };
        let Some((parameter, body)) = span(param).zip(span(body)) else {
            return;
        };
        let Some(between) = source.get(parameter.end..body.start) else {
            return;
        };
        // Limit this operator to simple, directly spelled constructor tails.
        // Never search the rest of the file for a matching initializer.
        let Some((prefix, _)) = between.split_once(':') else {
            return;
        };
        if !matches!(
            prefix.split_whitespace().collect::<String>().as_str(),
            ")" | ")noexcept"
        ) {
            return;
        }
        let offset = parameter.end + prefix.len();
        if let Some(before) = source.get(offset..body.end) {
            let after = format!(": {class}({name}) {{}}");
            if before != after {
                self.edits.insert(Edit {
                    offset,
                    before: before.to_owned(),
                    after,
                    operator: "delegate-move-to-copy",
                });
            }
        }
    }
}
