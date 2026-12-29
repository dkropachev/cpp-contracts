//! Unoptimized SysV leaves that spill pointer arguments below the entry
//! stack pointer. Reject all loads through the arguments and all calls,
//! including any instrumentation requiring a sanitizer runtime.
use super::{bad, check_leaf, record_layout, target, Body, Function, Result};
use regex::Regex;
use serde::Serialize;
use serde_json::{json, Value};
use std::path::Path;

#[derive(Serialize)]
pub struct Frame {
    pub saved_rbp: i32,
    pub argument_offsets: Vec<i32>,
    pub return_address: i32,
    pub return_rsp: i32,
}

pub fn frame(f: &Function) -> Result<Frame> {
    let params = &f.parameters;
    let supported = if f.static_method {
        (1..=2).contains(&params.len())
            && params
                .iter()
                .enumerate()
                .all(|(i, p)| p.ty.ends_with(" *") && p.name == format!("arg{i}"))
    } else {
        matches!(params.as_slice(), [p] if p.ty.ends_with(" &") && !p.name.is_empty()
            && !p.name.as_bytes()[0].is_ascii_digit()
            && p.name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'))
    };
    if !supported {
        return Err(bad());
    }
    Ok(Frame {
        saved_rbp: -8,
        argument_offsets: if params.len() == 1 {
            vec![-16]
        } else {
            vec![-16, -24]
        },
        return_address: 0,
        return_rsp: 8,
    })
}

impl Frame {
    pub fn body(&self, symbol: &str) -> Body {
        // push rbp; mov rbp,rsp; mov [rbp-8],rdi; optionally mov [rbp-16],rsi.
        // pop rbp and ret read only the saved base and entry return address.
        let mut code = vec![0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x7d, 0xf8];
        if self.argument_offsets.len() == 2 {
            code.extend([0x48, 0x89, 0x75, 0xf0]);
        }
        code.extend([0x5d, 0xc3]);
        Body::leaf(symbol, &code)
    }
}

fn llvm(f: &Function, layout: &str, ir: &str) -> Result<()> {
    let mut args = Vec::new();
    let mut allocas = String::new();
    let mut stores = String::new();
    for (i, p) in f.parameters.iter().enumerate() {
        let (name, local, attrs) = if f.static_method {
            (
                i.to_string(),
                if i == 0 { ".addr" } else { ".addr1" }.to_owned(),
                String::new(),
            )
        } else {
            let ty = p.ty.strip_suffix(" &").ok_or_else(bad)?;
            let (r, _) = record_layout(layout, ty.strip_prefix("const ").unwrap_or(ty), None)?;
            (
                p.name.clone(),
                format!("{}.addr", p.name),
                format!(
                    "nonnull align {} dereferenceable({}) ",
                    r.record_align, r.dsize
                ),
            )
        };
        args.push(format!("ptr noundef {attrs}%{name}"));
        allocas.push_str(&format!(
            "  %{local} = alloca ptr, align 8, !annotation !N\n"
        ));
        stores.push_str(&format!("  store ptr %{name}, ptr %{local}, align 8\n    #dbg_declare(ptr %{local}, !N, !DIExpression(), !N)\n"));
    }
    let (linkage, suffix) = if f.static_method {
        ("linkonce_odr hidden", " comdat align 2")
    } else {
        ("hidden", "")
    };
    let head = format!("define {linkage} void @{}({}) #", f.symbol, args.join(", "));
    debug_leaf(
        ir,
        &head,
        suffix,
        &format!("{allocas}{stores}  ret void, !dbg !N"),
    )
}

pub(in crate::scalar_projection) fn debug_leaf(
    ir: &str,
    head: &str,
    suffix: &str,
    ops: &str,
) -> Result<()> {
    let mut defs = ir.lines().filter_map(|l| l.strip_prefix(head));
    let tail = defs.next().ok_or_else(bad)?;
    let (attr, _) = tail.split_once(' ').ok_or_else(bad)?;
    if defs.next().is_some() || attr.parse::<u32>().is_err() {
        return Err(bad());
    }
    let attributes = format!("attributes #{attr} = {{ mustprogress noinline nounwind optnone sanitize_address uwtable \"frame-pointer\"=\"all\" ");
    if !ir.lines().any(|l| l.starts_with(&attributes)) {
        return Err(bad());
    }
    let start = ir.split_once(&format!("\n{head}")).ok_or_else(bad)?.1;
    let (body, _) = start.split_once("\n}").ok_or_else(bad)?;
    let expected = format!(
        "{attr}{suffix} !dbg !N !func_sanitize !N {{\nentry:\n{ops}"
    );
    // Normalize only numbered metadata references. All instructions,
    // debug records, operand identities and address spaces must match.
    if Regex::new(r"![0-9]+").unwrap().replace_all(body, "!N") != expected {
        return Err(bad());
    }
    Ok(())
}

pub fn check(f: &Function, layout: &str, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    let stack = frame(f)?;
    llvm(f, layout, ir)?;
    let mut backend = check_leaf(
        json!(f),
        (),
        stack.body(&f.symbol),
        layout,
        ir,
        object,
        image,
    )?;
    backend["spill_frame"] = json!(stack);
    Ok(backend)
}

#[cfg(test)]
mod tests {
    use super::super::Parameter;
    use super::*;

    #[test]
    fn accept_only_private_argument_spills() {
        let mut f = Function {
            symbol: "_ZN4demo1A4moveEPS0_S1_".into(),
            static_method: true,
            parameters: (0..2)
                .map(|i| Parameter {
                    name: format!("arg{i}"),
                    ty: "demo::A *".into(),
                })
                .collect(),
        };
        let ir = r#"
define linkonce_odr hidden void @_ZN4demo1A4moveEPS0_S1_(ptr noundef %0, ptr noundef %1) #5 comdat align 2 !dbg !1 !func_sanitize !2 {
entry:
  %.addr = alloca ptr, align 8, !annotation !3
  %.addr1 = alloca ptr, align 8, !annotation !3
  store ptr %0, ptr %.addr, align 8
    #dbg_declare(ptr %.addr, !4, !DIExpression(), !5)
  store ptr %1, ptr %.addr1, align 8
    #dbg_declare(ptr %.addr1, !6, !DIExpression(), !7)
  ret void, !dbg !8
}
attributes #5 = { mustprogress noinline nounwind optnone sanitize_address uwtable "frame-pointer"="all" }
"#;
        llvm(&f, "", ir).unwrap();
        assert_eq!(
            frame(&f).unwrap().body(&f.symbol).code,
            "554889e548897df8488975f05dc3"
        );
        for (from, to) in [
            ("ptr %.addr1,", "ptr %0,"),
            ("store ptr %1", "store ptr %0"),
            ("ret void", "call void @hook()\n  ret void"),
            ("optnone", "optsize"),
            ("ptr noundef %1", "i64 %1"),
            ("align 8", "align 16"),
        ] {
            assert!(llvm(&f, "", &ir.replace(from, to)).is_err(), "{to}");
        }
        f.parameters.pop();
        assert_eq!(
            frame(&f).unwrap().body(&f.symbol).code,
            "554889e548897df85dc3"
        );
        assert!(llvm(&f, "", ir).is_err());
        f.parameters.clear();
        assert!(frame(&f).is_err());
    }
}
