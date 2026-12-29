//! Small unsigned constants from parameterless methods and namespace
//! functions. The caller observes the declared
//! result width, independently of the byte used for the proof model.
use super::{
    arguments::spill, bad, check_leaf, read_header, receiver, record_layout, target, Body, Result,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Entry {
    StaticDebug,
    InlineDebug,
    FunctionDebug,
    FunctionOptimized,
    Method(String),
}

impl Entry {
    pub fn uses_frame(&self) -> bool {
        !matches!(self, Self::FunctionOptimized | Self::Method(_))
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Literal {
    pub entry: Entry,
    pub symbol: String,
    pub result: String,
    pub value: u8,
}

impl Literal {
    pub(super) fn abi(&self) -> Result<(&'static str, &'static str)> {
        match self.result.as_str() {
            "unsigned short" => Ok(("zeroext ", "i16")),
            "unsigned int" => Ok(("", "i32")),
            "unsigned long" | "unsigned long long" => Ok(("", "i64")),
            _ => Err(bad()),
        }
    }

    pub(super) fn return_bytes(&self) -> Result<Vec<u8>> {
        let (_, width) = self.abi()?;
        // MOV AX defines the low 16 bits. Writing EAX clears the high
        // 32 bits of RAX for a 64-bit result.
        Ok(if width == "i16" {
            vec![0x66, 0xb8, self.value, 0]
        } else if self.value == 0 {
            vec![0x31, 0xc0]
        } else {
            vec![0xb8, self.value, 0, 0, 0]
        })
    }

    pub fn body(&self) -> Result<Body> {
        let mut code = Vec::new();
        if self.entry.uses_frame() {
            code.extend([0x55, 0x48, 0x89, 0xe5]);
        }
        code.extend(self.return_bytes()?);
        if self.entry.uses_frame() {
            code.push(0x5d);
        }
        code.push(0xc3);
        Ok(Body::leaf(&self.symbol, &code))
    }

    fn llvm(&self, ir: &str) -> Result<()> {
        let (ext, width) = self.abi()?;
        let (linkage, suffix) = match self.entry {
            Entry::Method(_) => return Err(bad()),
            Entry::StaticDebug => ("linkonce_odr hidden", " comdat align 2"),
            Entry::InlineDebug => ("linkonce_odr hidden", " comdat"),
            Entry::FunctionDebug => ("hidden", ""),
            Entry::FunctionOptimized => {
                let prefix = format!("define hidden noundef {ext}{width} @{}()", self.symbol);
                let mut lines = ir.lines();
                let header = lines
                    .find_map(|line| line.strip_prefix(&prefix))
                    .ok_or_else(bad)?;
                // Clang can omit local_unnamed_addr when code takes the address.
                header
                    .strip_prefix(" local_unnamed_addr")
                    .unwrap_or(header)
                    .strip_prefix(" #")
                    .and_then(|s| s.strip_suffix(" {"))
                    .ok_or_else(bad)?
                    .parse::<u32>()
                    .map_err(|_| bad())?;
                if lines.next() != Some(&format!("  ret {width} {}", self.value))
                    || lines.next() != Some("}")
                    || lines.any(|line| line.starts_with(&prefix))
                {
                    return Err(bad());
                }
                return Ok(());
            }
        };
        let head = format!("define {linkage} noundef {ext}{width} @{}() #", self.symbol);
        let ops = format!("  ret {width} {}, !dbg !N", self.value);
        spill::debug_leaf(ir, &head, suffix, &ops)
    }
}

pub fn check(
    literal: Literal,
    debug: bool,
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Value> {
    target(ir)?;
    if let Entry::Method(name) = &literal.entry {
        if debug {
            return receiver::check(
                receiver::Method::Unsigned(literal),
                layout,
                ir,
                object,
                image,
            );
        }
        let (record, _) = record_layout(layout, name, None)?;
        let (ext, width) = literal.abi()?;
        let mut lines = read_header(
            ir,
            &literal.symbol,
            &format!("{ext}{width}"),
            true,
            false,
            &record,
        )?;
        if lines.next() != Some(&format!("  ret {width} {}", literal.value))
            || lines.next() != Some("}")
            || lines.any(|line| {
                line.starts_with("define ") && line.contains(&format!("@{}(", literal.symbol))
            })
        {
            return Err(bad());
        }
        return check_leaf(
            json!(literal),
            record,
            literal.body()?,
            layout,
            ir,
            object,
            image,
        );
    }
    if literal.entry.uses_frame() != debug {
        return Err(bad());
    }
    literal.llvm(ir)?;
    check_leaf(
        json!(literal),
        (),
        literal.body()?,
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
    fn frameless_zero_requires_a_complete_constant_body() {
        let mut f = Literal {
            symbol: "get".into(),
            value: 0,
            result: "unsigned long".into(),
            entry: Entry::FunctionOptimized,
        };
        let ir = "define hidden noundef i64 @get() local_unnamed_addr #9 {\n  ret i64 0\n}\n";
        assert_eq!(f.body().unwrap().code, "31c0c3");
        f.llvm(ir).unwrap();
        for wrong in [
            ir.repeat(2),
            ir.replace("ret i64 0", "ret i64 1"),
            ir.replace("i64", "i32"),
            ir.replace("  ret", "  call void @g()\n  ret"),
        ] {
            assert!(f.llvm(&wrong).is_err());
        }
        f.entry = Entry::FunctionDebug;
        assert_eq!(f.body().unwrap().code, "554889e531c05dc3");
        assert!(f.llvm(ir).is_err());
    }

    #[test]
    fn match_the_complete_integer_and_return_width() {
        for (result, abi, width, code) in [
            (
                "unsigned short",
                "zeroext i16",
                "i16",
                "554889e566b8ff005dc3",
            ),
            ("unsigned int", "i32", "i32", "554889e5b8ff0000005dc3"),
            ("unsigned long", "i64", "i64", "554889e5b8ff0000005dc3"),
        ] {
            let mut f = Literal {
                entry: Entry::StaticDebug,
                symbol: "_ZN4demo1A4sizeEv".into(),
                result: result.into(),
                value: 255,
            };
            let ir = format!(
                r#"
define linkonce_odr hidden noundef {abi} @{}() #5 comdat align 2 !dbg !1 !func_sanitize !2 {{
entry:
  ret {width} 255, !dbg !8
}}
attributes #5 = {{ mustprogress noinline nounwind optnone sanitize_address uwtable "frame-pointer"="all" }}
"#,
                f.symbol
            );
            f.llvm(&ir).unwrap();
            assert_eq!(f.body().unwrap().code, code);
            for bad in [
                ir.replace("255", "511"),
                ir.replace("  ret", "  call void @f()\n  ret"),
                ir.replace("noundef", "signext"),
                ir.replace(width, "i8"),
                ir.replace("() #5", "(ptr %this) #5"),
            ] {
                assert!(f.llvm(&bad).is_err());
            }
            f.result = "short".into();
            assert!(f.llvm(&ir).is_err());
            assert!(f.body().is_err());
        }
    }
}
