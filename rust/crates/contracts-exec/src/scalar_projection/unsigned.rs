//! Small unsigned constants from parameterless static methods in a
//! sanitizer-enabled Debug build. The caller observes the declared
//! result width, independently of the byte used for the proof model.
use super::{arguments::spill, bad, check_leaf, target, Body, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Literal {
    pub symbol: String,
    pub result: String,
    pub value: u8,
}

impl Literal {
    fn abi(&self) -> Result<(&'static str, &'static str)> {
        match self.result.as_str() {
            "unsigned short" => Ok(("zeroext ", "i16")),
            "unsigned int" => Ok(("", "i32")),
            "unsigned long" | "unsigned long long" => Ok(("", "i64")),
            _ => Err(bad()),
        }
    }

    pub fn body(&self) -> Result<Body> {
        let (_, width) = self.abi()?;
        // Save RBP and set up the frame. MOV AX defines the low 16 bits,
        // MOV EAX clears the high 32 bits of RAX for a 64-bit result.
        let mut code = vec![0x55, 0x48, 0x89, 0xe5];
        if width == "i16" {
            code.extend([0x66, 0xb8, self.value, 0]);
        } else {
            code.extend([0xb8, self.value, 0, 0, 0]);
        }
        code.extend([0x5d, 0xc3]);
        Ok(Body::leaf(&self.symbol, &code))
    }

    fn llvm(&self, ir: &str) -> Result<()> {
        let (ext, width) = self.abi()?;
        let head = format!(
            "define linkonce_odr hidden noundef {ext}{width} @{}() #",
            self.symbol
        );
        let ops = format!("  ret {width} {}, !dbg !N", self.value);
        spill::debug_leaf(ir, &head, " comdat align 2", &ops)
    }
}

pub fn check(
    literal: &Literal,
    layout: &str,
    ir: &str,
    object: &Path,
    image: &Path,
) -> Result<Value> {
    target(ir)?;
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
