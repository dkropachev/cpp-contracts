//! A reference return forms an address. A load from the same displacement
//! returns a value and cannot establish the identity of the subobject.
use super::{bad, check_bound_leaf, record_layout, target, Record, Result};
use crate::linked::Body;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Reference {
    pub symbol: String,
    pub receiver: String,
    pub name: String,
    pub referent: String,
    pub spelling: String,
    pub inline: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub anonymous_union: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub local_file: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub parameter: Option<super::arguments::Parameter>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Address {
    pub offset: u32,
    pub size: usize,
    pub align: usize,
}

impl Address {
    pub fn body(&self, symbol: &str) -> Result<Body> {
        let mut code = match self.offset {
            0 => vec![0x48, 0x89, 0xf8], // mov rdi, rax
            n @ 1..=127 => vec![0x48, 0x8d, 0x47, n as u8],
            n => {
                let mut lea = vec![0x48, 0x8d, 0x87];
                lea.extend(i32::try_from(n).map_err(|_| bad())?.to_le_bytes());
                lea
            }
        };
        code.push(0xc3);
        Ok(Body::leaf(symbol, &code))
    }
}

// Clang emits elaborated class names and separates nested closing
// brackets in a layout dump. Keep the exact row for the offset lookup.
fn layout_type<'a>(layout: &'a str, canonical: &str) -> Result<&'a str> {
    let base = canonical.split('<').next();
    let mut matching = layout.lines().filter_map(|line| {
        let tag = line.trim().strip_prefix("0 | ")?;
        let name = tag
            .strip_prefix("struct ")
            .or_else(|| tag.strip_prefix("class "))?;
        if name.split('<').next() != base {
            return None;
        }
        let normalized = name
            .replace("<class ", "<")
            .replace("<struct ", "<")
            .replace(", class ", ", ")
            .replace(", struct ", ", ")
            .replace("> >", ">>");
        (normalized == canonical).then_some(name)
    });
    let name = matching.next().ok_or_else(bad)?;
    if matching.next().is_some() {
        return Err(bad());
    }
    Ok(name)
}

pub(super) fn location(f: &Reference, layout: &str) -> Result<(Record, Address)> {
    let ty = f.referent.as_str();
    let scalar = match ty {
        "bool" | "char" | "unsigned char" | "signed char" => Some(1),
        "short" | "unsigned short" => Some(2),
        "int" | "unsigned int" => Some(4),
        "long" | "unsigned long" | "long long" | "unsigned long long" => Some(8),
        _ => None,
    };
    let (size, align, spelling) = if let Some(bytes) = scalar {
        let spelling = if f.spelling == "bool" {
            "_Bool"
        } else {
            &f.spelling
        };
        (bytes, bytes, spelling.to_owned())
    } else {
        let ty = if (f.parameter.is_some() || f.local_file.is_some()) && ty.contains('<') {
            layout_type(layout, ty)?
        } else {
            ty
        };
        let (sub, _) = record_layout(layout, ty, None)?;
        let class = format!("0 | class {ty}");
        let tag = if layout.lines().any(|s| s.trim() == class) {
            "class"
        } else {
            "struct"
        };
        (sub.size, sub.record_align, format!("{tag} {ty}"))
    };
    let row = format!("  {spelling} {}", f.name);
    let (receiver, offset) = if let Some(union) = &f.anonymous_union {
        if f.inline
            || f.local_file.is_some()
            || f.parameter.is_some()
            || !union.starts_with(&format!("{}::(anonymous at ", f.receiver))
        {
            return Err(bad());
        }
        let (storage, inner) = super::record_layout_for(layout, union, Some(&row), true)?;
        let outer = format!("  union {union} ");
        let (owner, offset) = record_layout(layout, &f.receiver, Some(&outer))?;
        let start = usize::try_from(offset.ok_or_else(bad)?).map_err(|_| bad())?;
        if inner != Some(0)
            || storage.size < size
            || storage.record_align < align
            || storage.record_align > owner.record_align
            || !start.is_multiple_of(storage.record_align)
            || start.checked_add(storage.size).ok_or_else(bad)? > owner.dsize
        {
            return Err(bad());
        }
        (owner, offset)
    } else {
        record_layout(layout, &f.receiver, Some(&row))?
    };
    let offset = u32::try_from(offset.ok_or_else(bad)?).map_err(|_| bad())?;
    if align > receiver.record_align
        || !(offset as usize).is_multiple_of(align)
        || (offset as usize).checked_add(size).ok_or_else(bad)? > receiver.dsize
    {
        return Err(bad());
    }
    Ok((
        receiver,
        Address {
            offset,
            size,
            align,
        },
    ))
}

fn llvm(f: &Reference, rec: &Record, addr: &Address, ir: &str) -> Result<()> {
    let (linkage, effects, captures, suffix, end) = if f.local_file.is_some() {
        if !f.inline || f.parameter.is_some() || addr.offset == 0 {
            return Err(bad());
        }
        (
            "internal",
            "readnone ",
            "captures(ret: address, provenance) ",
            " unnamed_addr",
            " align 2 {",
        )
    } else if f.inline {
        (
            "linkonce_odr hidden",
            "",
            "",
            " unnamed_addr",
            " comdat align 2 {",
        )
    } else {
        let effects = if addr.offset == 0 {
            "readnone returned "
        } else {
            "readnone "
        };
        (
            "hidden",
            effects,
            "captures(ret: address, provenance) ",
            " local_unnamed_addr",
            if f.parameter.is_some() {
                " {"
            } else {
                " align 2 {"
            },
        )
    };
    let result = if f.anonymous_union.is_some() {
        "nonnull".to_owned()
    } else {
        format!(
            "nonnull align {} dereferenceable({})",
            addr.align, addr.size
        )
    };
    let head = format!(
        "define {linkage} noundef {result} ptr @{}(ptr noundef nonnull {effects}align {} {captures}dereferenceable(",
        f.symbol, rec.record_align,
    );
    let mut lines = ir.lines();
    let (span, tail) = lines
        .find_map(|s| s.strip_prefix(&head))
        .and_then(|s| s.strip_suffix(end))
        .and_then(|s| s.split_once(") %0)"))
        .ok_or_else(bad)?;
    let attrs = tail.strip_prefix(suffix).unwrap_or(tail);
    attrs
        .strip_prefix(" #")
        .ok_or_else(bad)?
        .parse::<usize>()
        .map_err(|_| bad())?;
    if ![rec.dsize, rec.size].contains(&span.parse::<usize>().map_err(|_| bad())?) {
        return Err(bad());
    }
    let ret = if addr.offset == 0 {
        "  ret ptr %0"
    } else {
        let gep = format!(
            "  %2 = getelementptr inbounds nuw i8, ptr %0, i64 {}",
            addr.offset
        );
        if lines.next() != Some(&gep) {
            return Err(bad());
        }
        "  ret ptr %2"
    };
    if lines.next() != Some(ret) || lines.next() != Some("}") {
        return Err(bad());
    }
    Ok(())
}

pub fn check(f: &Reference, layout: &str, ir: &str, object: &Path, image: &Path) -> Result<Value> {
    target(ir)?;
    let (record, address) = location(f, layout)?;
    llvm(f, &record, &address, ir)?;
    let body = address.body(&f.symbol)?;
    let mut report = check_bound_leaf(
        json!(f),
        record,
        (body, f.local_file.as_deref()),
        layout,
        ir,
        object,
        image,
    )?;
    report["address"] = json!(address);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    const LAYOUT: &str = "0 | struct demo::data
0 |   long value
  | [sizeof=8, dsize=8, align=8,
0 | struct demo::view
0 |   struct demo::data a
8 |   struct demo::data b
  | [sizeof=16, dsize=16, align=8,";
    const IR: &str = "define linkonce_odr hidden noundef nonnull align 8 dereferenceable(8) ptr @get(ptr noundef nonnull align 8 dereferenceable(16) %0) #1 comdat align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 8
  ret ptr %2
}";

    #[test]
    fn template_layout_must_uniquely_match_all_arguments() {
        let layout = "0 | class demo::pair<struct demo::left, class demo::box<int> >";
        let ty = "demo::pair<demo::left, demo::box<int>>";
        assert_eq!(
            layout_type(layout, ty).unwrap(),
            "demo::pair<struct demo::left, class demo::box<int> >"
        );
        assert!(layout_type(layout, "demo::pair<demo::left, demo::box<long>>").is_err());
        assert!(layout_type(&format!("{layout}\n0 | struct {ty}"), ty).is_err());
        assert!(layout_type(
            "0 |   class demo::pair<struct demo::left, class demo::box<int> > field",
            ty
        )
        .is_err());
    }

    #[test]
    fn union_address_requires_the_exact_storage_and_address_calculation() {
        let f = Reference {
            symbol: "get".into(),
            receiver: "view".into(),
            name: "key".into(),
            referent: "int".into(),
            spelling: "int".into(),
            inline: false,
            anonymous_union: Some("view::(anonymous at main.cc:3:2)".into()),
            parameter: None,
            local_file: None,
        };
        // Clang leaves a space after an unnamed field's type.
        let layout = concat!(
            "0 | union view::(anonymous at main.cc:3:2)\n",
            "0 |   int key\n",
            "  | [sizeof=4, dsize=4, align=4,\n",
            "0 | struct view\n",
            "4 |   union view::(anonymous at main.cc:3:2) \n",
            "  | [sizeof=8, dsize=8, align=4,",
        );
        let ir = "define hidden noundef nonnull ptr @get(ptr noundef nonnull readnone align 4 captures(ret: address, provenance) dereferenceable(8) %0) local_unnamed_addr #1 align 2 {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 4
  ret ptr %2
}";
        let (record, addr) = location(&f, layout).unwrap();
        assert_eq!(addr.offset, 4);
        llvm(&f, &record, &addr, ir).unwrap();
        for changed in [
            layout.replace("int key", "int other"),
            layout.replace("0 |   int", "1 |   int"),
            layout.replace("4 |   union", "8 |   union"),
            layout.replace("0 | union", "0 | struct"),
            layout.replacen("main.cc:3", "main.cc:4", 1),
            layout.replace("sizeof=4", "sizeof=8"),
            layout.replace("4 |   union", "2 |   union"),
        ] {
            assert!(location(&f, &changed).is_err());
        }
        for changed in [
            ir.replace("i64 4", "i64 8"),
            ir.replace("ret ptr %2", "%3 = load ptr, ptr %2\n  ret ptr %3"),
            ir.replace("nonnull ptr", "nonnull align 4 dereferenceable(4) ptr"),
        ] {
            assert!(llvm(&f, &record, &addr, &changed).is_err());
        }
    }

    #[test]
    fn reference_requires_exact_subobject_and_no_load() {
        let f = Reference {
            symbol: "get".into(),
            receiver: "demo::view".into(),
            name: "b".into(),
            referent: "demo::data".into(),
            spelling: "data".into(),
            inline: true,
            anonymous_union: None,
            parameter: None,
            local_file: None,
        };
        let (record, mut addr) = location(&f, LAYOUT).unwrap();
        llvm(&f, &record, &addr, IR).unwrap();
        for changed in [
            IR.replace("i64 8", "i64 0"),
            IR.replace("dereferenceable(8)", "dereferenceable(16)"),
            IR.replace("ret ptr %2", "ret ptr %0"),
            IR.replace("ret ptr %2", "%3 = load ptr, ptr %2\n  ret ptr %3"),
            IR.replace("align 8 dereferenceable(8)", "align 16 dereferenceable(8)"),
        ] {
            assert!(llvm(&f, &record, &addr, &changed).is_err());
        }
        for changed in [
            LAYOUT.replace("8 |", "4 |"),
            LAYOUT.replace("8 |", "16 |"),
            LAYOUT.replace("data b", "data c"),
            LAYOUT.replace("8 |   struct", "8 |     struct"),
        ] {
            assert!(location(&f, &changed).is_err());
        }
        for (offset, code) in [
            (0, "4889f8c3"),
            (8, "488d4708c3"),
            (128, "488d8780000000c3"),
        ] {
            addr.offset = offset;
            assert_eq!(json!(addr.body("get").unwrap())["code"], code);
        }
        addr.offset = u32::MAX;
        assert!(addr.body("get").is_err());
    }
}
