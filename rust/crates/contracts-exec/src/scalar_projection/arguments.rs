//! Empty free functions and static methods. No implicit receiver is passed.
//! The accepted x86-64 instruction touches neither an argument nor its referent.
pub mod spill;
use super::{bad, check_leaf, record_layout, target, Body, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Parameter {
    pub name: String,
    pub ty: String,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Function {
    pub symbol: String,
    pub static_method: bool,
    pub parameters: Vec<Parameter>,
}

fn llvm(f: &Function, layout: &str, ir: &str) -> Result<()> {
    let mut args = Vec::new();
    for (index, param) in f.parameters.iter().enumerate() {
        let name = param.ty.strip_prefix("const ").unwrap_or(&param.ty);
        let attrs = if let Some(record) = name.strip_suffix(" &") {
            let (r, _) = record_layout(layout, record, None)?;
            let memory = if f.static_method { "" } else { "readnone " };
            let capture = if f.static_method {
                ""
            } else {
                "captures(none) "
            };
            format!(
                "nonnull {memory}align {} {capture}dereferenceable({}) ",
                r.record_align, r.dsize
            )
        } else if name.ends_with(" *") {
            if f.static_method {
                ""
            } else {
                "readnone captures(none) "
            }
            .to_owned()
        } else {
            return Err(bad());
        };
        args.push(format!("ptr noundef {attrs}%{index}"));
    }
    let (linkage, before, after) = if f.static_method {
        ("linkonce_odr hidden", "", " comdat align 2 {")
    } else {
        ("hidden", " local_unnamed_addr", " {")
    };
    let head = format!(
        "define {linkage} void @{}({}){before} #",
        f.symbol,
        args.join(", ")
    );
    let mut lines = ir.lines();
    let attrs = lines
        .find_map(|line| line.strip_prefix(&head))
        .and_then(|tail| tail.strip_suffix(after))
        .ok_or_else(bad)?;
    if args.is_empty()
        || args.len() > 6
        || attrs.parse::<usize>().is_err()
        || lines.next() != Some("  ret void")
        || lines.next() != Some("}")
    {
        return Err(bad());
    }
    Ok(())
}

pub fn check(f: &Function, layout: &str, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    llvm(f, layout, ir)?;
    check_leaf(
        json!(f),
        (),
        Body::leaf(&f.symbol, &[0xc3]),
        layout,
        ir,
        object,
        image,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn check_abi_and_entire_body() {
        let mut f = Function {
            symbol: "_ZN1A1fEPS_".into(),
            static_method: true,
            parameters: vec![Parameter {
                name: "arg0".into(),
                ty: "A *".into(),
            }],
        };
        let ir = "define linkonce_odr hidden void @_ZN1A1fEPS_(ptr noundef %0) #2 comdat align 2 {\n  ret void\n}";
        llvm(&f, "", ir).unwrap();
        for changed in [
            ir.replace("%0", "%1"),
            ir.replace("ptr", "i64"),
            ir.replace("  ret", "  store i8 0, ptr %0\n  ret"),
            ir.replace("  ret", "  call void @g()\n  ret"),
            ir.replace("void @", "fastcc void @"),
            ir.replace(" %0", " %0, ptr %1"),
        ] {
            assert!(llvm(&f, "", &changed).is_err());
        }
        f.static_method = false;
        assert!(llvm(&f, "", ir).is_err());
        f.parameters[0].ty = "const A &".into();
        let layout = "0 | struct A\n  | [sizeof=8, dsize=5, align=4,\n";
        let ir = "define hidden void @_ZN1A1fEPS_(ptr noundef nonnull readnone align 4 captures(none) dereferenceable(5) %0) local_unnamed_addr #1 {\n  ret void\n}";
        llvm(&f, layout, ir).unwrap();
        assert!(llvm(&f, layout, &ir.replace("align 4", "align 8")).is_err());
        assert!(llvm(
            &f,
            layout,
            &ir.replace("dereferenceable(5)", "dereferenceable(6)")
        )
        .is_err());
    }
}
