use super::{receiver, AnTTProjectInput, Result};
use crate::decision::zeros::Rule;
use contracts_exec::scalar_projection::zeros::{validate, Count};
use serde_json::{json, Value};

pub(super) const ASSUMPTIONS: [&str; 3] = [
    "The immutable x86-64-v3 image enters the selected symbol with the positive word in RDI.",
    "LZCNT and TZCNT implement the 64-bit leading and trailing zero counts. The normalized Rattle input is the corresponding highest or lowest set bit index.",
    "The return address is valid and the 40 bytes below it are private writable stack space. Neither sanitizer handler runs on this domain.",
];

pub(super) fn premises(rule: &Rule) -> Value {
    let mut p = rule.premises();
    p.as_array_mut()
        .unwrap()
        .extend(ASSUMPTIONS.map(Value::from));
    p
}

pub(super) fn top(b: &Value) -> Result<Option<u8>> {
    let rule: Rule = serde_json::from_value(b["specification"].clone())?;
    Ok(rule.leading().then_some(rule.digits() - 1))
}

pub(super) fn project(input: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    let b = if bridge { &input["binding"] } else { input };
    let rule: Rule = serde_json::from_value(b["specification"].clone())?;
    let backend = &b["backend"];
    let f: Count = serde_json::from_value(backend["projection"].clone())?;
    validate(backend)?;
    if rule
        .symbol(b["name"].as_str().ok_or("missing specialization")?)
        .as_deref()
        != Some(&f.symbol)
        || f.leading != rule.leading()
        || f.adjust != rule.adjusts()
        || b["translation_unit"] != json!(rule.translation_unit)
        || rule.translation_unit.is_none()
        || b["premises"] != premises(&rule)
        || !receiver::sanitized(b)?
        || !b["arguments"]
            .as_array()
            .is_some_and(|args| args.iter().any(|s| s == "-march=x86-64-v3"))
    {
        return Err("inconsistent zero-count binding".into());
    }
    if !bridge {
        return Ok(rule.project(input)?);
    }
    let module = "zero_count_bridge";
    let mut project = AnTTProjectInput::new(module);
    let mut code = String::new();
    // The positive input skips the invalid-builtin call. For signed
    // leading counts the input's top bit is clear, hence DEC starts
    // between 1 and 63 and cannot set OF. No sign extension changes
    // the result. Compare the machine operations with the normalized
    // function for each possible set bit, including both endpoints.
    let count = if f.leading {
        "subtract 18446744073709551616 (literal 63) (input 0)"
    } else {
        "input 0"
    };
    let normalized = match top(b)? {
        None => "input 0".to_owned(),
        Some(n) => format!("subtract 18446744073709551616 (literal {n}) (input 0)"),
    };
    let (guard, value) = if f.adjust {
        (
            format!("less (literal 0) ({count})"),
            format!("subtract 4294967296 ({count}) (literal 1)"),
        )
    } else {
        (
            "literal 1".to_owned(),
            format!("convert 4294967296 ({count})"),
        )
    };
    for bit in 0..rule.digits() {
        let name = format!("position_{bit}");
        code.push_str(&format!("
pub {name} : eval (both ({guard}) (both (less ({value}) (literal 2147483648)) (equal ({value}) ({normalized})))) (λ _. {bit}) (λ _. 0) ≡ 1
{name} = refl
"));
        project.show_theorem(format!("{module}.{name}"));
    }
    // Disjoint stack slots, numbered down from the return address.
    // The 64-bit saves occupy RBP, RBP-8 and RBP-16. Only the signed
    // adjustment uses the 32-bit slots at RBP-20 and RBP-24.
    let spills = "put (put (put memory 1 base) 2 word) 3 word";
    let mut stack = spills.to_owned();
    let mut reads = vec![
        ("restore_base", 1, "base"),
        ("return_address", 0, "memory 0"),
    ];
    if f.adjust {
        stack = format!("put (put ({spills}) 5 before) 4 after");
        reads.push(("reload_result", 4, "after"));
    }
    code.push_str(&format!(
        "
pub input_guard : (memory : ℕ → ℕ) (base word : ℕ) →
    eval (nonzero (input 0)) (λ _. ({spills}) 2) memory ≡ bit (truth word)
input_guard memory base word = refl
pub reload_input : (memory : ℕ → ℕ) (base word : ℕ) → ({spills}) 3 ≡ word
reload_input memory base word = refl
"
    ));
    project.show_theorem(format!("{module}.input_guard"));
    project.show_theorem(format!("{module}.reload_input"));
    for (name, slot, value) in reads {
        let args = if f.adjust {
            "base word before after"
        } else {
            "base word"
        };
        code.push_str(&format!(
            "
pub {name} : (memory : ℕ → ℕ) ({args} : ℕ) → ({stack}) {slot} ≡ {value}
{name} memory {args} = refl
"
        ));
        project.show_theorem(format!("{module}.{name}"));
    }
    project.add_file("src/Lib.antt", crate::members::source_text(input, &code)?);
    Ok(project)
}
