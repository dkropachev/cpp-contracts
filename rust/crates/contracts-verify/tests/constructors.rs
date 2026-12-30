//! A partial frame equation is insufficient to prove construction.
use contracts_frontend_cpp::members::extract_with_primary_methods;
use contracts_verify::members::{constructor_contract, member_equation};
use serde_json::json;
use std::path::Path;

fn contract(source: &str, post: &str) -> String {
    let offset = source.find("box(unsigned").unwrap();
    let bind = json!({"canonical_signature":"void (unsigned int, demo::item &) noexcept",
      "id":"clang:box_ctor","owner":{"column":offset-source[..offset].rfind('\n').unwrap(),
      "file":"box.hh","line":source[..offset].lines().count(),"offset":offset},
      "ownership":"definition","profiles":{},"qualifiers":{"const":false,"exception_specification":4,"ref":"none","static":false},
      "template_context":[],"template_parameters":[]});
    format!("//@ target demo::box::box(unsigned int, demo::item &) noexcept\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures {post}\n//@ throws false\n//@ modifies self\nvoid create(box& self, unsigned n, item& i) noexcept;\n")
}

fn check(root: &Path, ast: &[u8], text: &str) -> (bool, bool) {
    let sidecar =
        contracts_sidecar::parse_sidecar_str("box.hh.contracts.hpp", text, Some("box.hh")).unwrap();
    let t = &sidecar.target_blocks[0];
    let batch = extract_with_primary_methods(root, ast, &[t]).unwrap();
    let Some(m) = batch.members.get(&t.bind.id) else {
        return (false, false);
    };
    let Some(eq) = member_equation(t, m) else {
        return (false, false);
    };
    (
        true,
        batch
            .constructors
            .get(&t.bind.id)
            .is_some_and(|proof| constructor_contract(t, m, &eq, proof)),
    )
}

#[test]
fn require_all_fields_and_no_unmodeled_initialization() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("box.hh");
    let source="namespace demo { struct item {}; unsigned side_effect();\nstruct box {\n unsigned size; item *target; bool ready;\n box(unsigned n,item& i) noexcept : size(n),target(&i),ready(false) {}\n}; }";
    let post = "self.size == n && self.target == &i && self.ready == false";
    for unit in [
        source.to_owned(),
        source.replace("unsigned size;", "unsigned size = side_effect();"),
        source
            .replace("unsigned size;", "unsigned size = side_effect();")
            .replace("size(n),", ""),
        source.replace("struct box {", "struct box : item {"),
        source.replace("unsigned size;", "unsigned extra; unsigned size;"),
        source.replace(
            "unsigned size;",
            "unsigned extra = side_effect(); unsigned size;",
        ),
        source.replace("unsigned size;", "unsigned size : 8;"),
        source.replace("unsigned size;", "volatile unsigned size;"),
        source.replace("unsigned size;", "virtual void run(); unsigned size;"),
        source.replace("size(n)", "size(side_effect())"),
        source.replace("ready(false) {}", "ready(false) { side_effect(); }"),
    ] {
        std::fs::write(&file, &unit).unwrap();
        let out = std::process::Command::new(&compiler)
            .args([
                "-x",
                "c++",
                "-std=c++23",
                "-fsyntax-only",
                "-Xclang",
                "-ast-dump=json",
                "-Xclang",
                "-ast-dump-filter=demo::box",
            ])
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let f = |text: &str| check(dir.path(), &out.stdout, text);
        let text = contract(&unit, post);
        if unit != source
            && unit != source.replace("unsigned size;", "unsigned size = side_effect();")
        {
            assert!(!f(&text).1, "{unit}");
            continue;
        }
        assert_eq!(f(&text), (true, true));
        assert_eq!(f(&contract(&unit, "self.size == n")), (true, false));
        let split = text.replace(" && ", "\n//@ ensures ");
        let frame = "modifies self.target\n//@ modifies self.ready\n//@ modifies self.size";
        let both = split.replace("modifies self", frame);
        assert_eq!(f(&split), (true, true));
        assert_eq!(f(&both), (true, true));
        assert_eq!(f(&text.replace("modifies self", frame)), (true, true));
        for bad in [
            both.replace("modifies self.target", "modifies self.ready"),
            both.replace("modifies self.target", "modifies self.other"),
            both.replace("modifies self.target", "modifies self"),
            both.replace("//@ modifies self.target\n", ""),
            both.replace("ensures self.ready == false", "ensures self.size == n"),
            both.replace("ensures self.ready == false", "ensures self.ready == true"),
            both.replace("//@ ensures self.target == &i\n", ""),
            both.replace("throws false", "ensures true\n//@ throws false"),
        ] {
            assert!(!f(&bad).1, "{bad}");
        }
        for bad in [
            text.replace("requires true", "requires false"),
            text.replace("throws false", "throws true"),
            text.replace("modifies self", "modifies self.size"),
            text.replace("== &i", "== i"),
            text.replace("unsigned n", "unsigned other"),
            text.replace("== false", "== true"),
            text.replace("status ready", "status ready\n//@ pure"),
            text.replace("throws false", "ensures self.size == n\n//@ throws false"),
        ] {
            assert!(!f(&bad).1, "{bad}");
        }
    }
}
