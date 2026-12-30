//! Only the resolved read in a primary template can establish the source
//! contract. A concrete specialization with the right bytes is insufficient.
use contracts_frontend_cpp::members::{extract_with_primary_methods, Member, Read};
use contracts_sidecar::TargetBlock;
use contracts_verify::members::{equation, primary_read_contract, pure_source_contract};
use serde_json::{json, Value};
use std::path::Path;

fn target() -> String {
    let bind = json!({"canonical_signature":"unsigned long () const noexcept",
        "id":"clang:box_size","owner":{"column":5,"file":"box.hh","line":10,"offset":100},
        "ownership":"definition","profiles":{},"qualifiers":{"const":true,"exception_specification":4,"ref":"none","static":false},
        "template_context":[{"constraints":[],"display_name":"box<T>","kind":"ClassTemplate","name":"box","usr":"c:@N@demo@ST>1#T@box"}],
        "template_parameters":[],"toolchain":"tc"});
    format!("//@ target demo::box::size() const noexcept\n//@ bind {bind}\n//@ status ready\n//@ pure\n//@ requires true\n//@ ensures result == self.count\n//@ throws false\n//@ modifies nothing\nunsigned long c1(const void* self) noexcept;\n")
}

fn parse(source: &str) -> TargetBlock {
    contracts_sidecar::parse_sidecar_str("box.hh.contracts.hpp", source, Some("box.hh"))
        .unwrap()
        .target_blocks
        .remove(0)
}

fn declaration() -> Value {
    let field = json!({"kind":"FieldDecl","id":"field","name":"count","type":{"qualType":"size_t","desugaredQualType":"unsigned long"}});
    let member = json!({"kind":"MemberExpr","name":"count","isArrow":true,"referencedMemberDecl":"field","valueCategory":"lvalue",
        "type":{"qualType":"const size_t","desugaredQualType":"const unsigned long"},
        "inner":[{"kind":"CXXThisExpr","type":{"qualType":"const demo::box<T> *"}}]});
    let cast = json!({"kind":"ImplicitCastExpr","castKind":"LValueToRValue","type":field["type"],"inner":[member]});
    let body = json!({"kind":"CompoundStmt","inner":[{"kind":"ReturnStmt","inner":[cast]}]});
    let method = json!({"kind":"CXXMethodDecl","name":"size","type":{"qualType":"size_t () const noexcept"},
        "loc":{"line":10,"col":5,"offset":100},"inner":[body]});
    json!({"kind":"ClassTemplateDecl","name":"box","loc":{"file":"/repo/box.hh","line":1},
        "inner":[{"kind":"CXXRecordDecl","name":"box","completeDefinition":true,"tagUsed":"struct","inner":[field,method]}]})
}

fn complete(source: &str, ast: &Value) -> bool {
    let block = parse(source);
    let stream = serde_json::to_string_pretty(ast).unwrap();
    let batch =
        extract_with_primary_methods(Path::new("/repo"), stream.as_bytes(), &[&block]).unwrap();
    let Some(read) = batch.primary.get(&block.bind.id) else {
        return false;
    };
    let member = &batch.members[&block.bind.id];
    let Some(eq) = equation(member, &block.ensures()[0].text) else {
        return false;
    };
    assert!(!pure_source_contract(&block, member, &eq));
    primary_read_contract(&block, member, &eq, read)
}

#[test]
fn requires_resolved_scalar_field_in_primary_definition() {
    let source = target();
    let ast = declaration();
    assert!(complete(&source, &ast));
    let mut duplicate = ast.clone();
    duplicate["inner"]
        .as_array_mut()
        .unwrap()
        .push(ast["inner"][0].clone());
    assert!(!complete(&source, &duplicate));
    let mut specialized = ast["inner"][0].clone();
    specialized["kind"] = json!("ClassTemplateSpecializationDecl");
    specialized["inner"][1]["mangledName"] = json!("concrete");
    let mut both = ast.clone();
    both["inner"]
        .as_array_mut()
        .unwrap()
        .push(specialized.clone());
    assert!(complete(&source, &both));
    both["inner"][1]["inner"][1]["inner"][0]["inner"][0]["inner"][0] = json!({"kind":"CallExpr"});
    assert!(!complete(&source, &both));
    let mut single = ast.clone();
    single["inner"][0] = specialized;
    assert!(!complete(&source, &single));
    for (path, value) in [
        ("/inner/0/tagUsed", json!("union")),
        ("/inner/0/inner/0/id", json!("another")),
        (
            "/inner/0/inner/0/type/desugaredQualType",
            json!("type-parameter-0-0"),
        ),
        ("/inner/0/inner/0/isBitfield", json!(true)),
        ("/inner/0/inner/0/mutable", json!(true)),
        ("/inner/0/inner/1/pure", json!(true)),
        (
            "/inner/0/inner/1/inner/0/inner/0/inner/0/castKind",
            json!("IntegralCast"),
        ),
    ] {
        let mut other = ast.clone();
        let (parent, field) = path.rsplit_once('/').unwrap();
        other.pointer_mut(parent).unwrap()[field] = value;
        assert!(!complete(&source, &other), "{path}");
    }
}

#[test]
fn complete_contract_checks_every_clause_and_equation() {
    let source = target();
    let ast = declaration();
    let guarded = source.replace(
        "//@ requires true",
        "//@ antt live(self) -> bool\n//@ requires live(self)",
    );
    assert!(complete(&guarded, &ast));
    for (from, to) in [
        ("requires live(self)", "requires true"),
        ("self.count", "self.other"),
        ("throws false", "throws true"),
        ("modifies nothing", "modifies self"),
        ("//@ pure\n", ""),
        (
            "//@ throws false",
            "//@ ensures live(self)\n//@ throws false",
        ),
    ] {
        assert!(!complete(&guarded.replace(from, to), &ast), "{from}");
    }
    let block = parse(&source);
    let stream = serde_json::to_string_pretty(&ast).unwrap();
    let batch =
        extract_with_primary_methods(Path::new("/repo"), stream.as_bytes(), &[&block]).unwrap();
    let member = &batch.members[&block.bind.id];
    let read = &batch.primary[&block.bind.id];
    let eq = equation(member, "result == self.count").unwrap();
    assert!(!primary_read_contract(
        &block,
        &Member::Getter(Read::Field("wrong".into())),
        &eq,
        read
    ));
    assert!(!primary_read_contract(&parse(&guarded), member, &eq, read));
}

#[test]
fn comparison_requires_builtin_zero_test_on_the_same_field() {
    let source = target()
        .replace("unsigned long () const", "bool () const")
        .replace("unsigned long c1", "bool c1")
        .replace("result == self.count", "result == (self.count == 0)");
    let mut ast = declaration();
    let method = &mut ast["inner"][0]["inner"][1];
    method["type"]["qualType"] = json!("bool () const noexcept");
    let expr = &mut method["inner"][0]["inner"][0]["inner"][0];
    let read = expr.take();
    *expr = json!({"kind":"BinaryOperator","opcode":"==","type":{"qualType":"bool"},
        "inner":[read,{"kind":"ImplicitCastExpr","castKind":"IntegralCast","type":{"qualType":"unsigned long"},
            "inner":[{"kind":"IntegerLiteral","type":{"qualType":"int"},"value":"0"}]}]});
    assert!(complete(&source, &ast));
    assert!(!complete(&source.replace("count == 0", "count != 0"), &ast));
    let expr = &mut ast["inner"][0]["inner"][1]["inner"][0]["inner"][0]["inner"][0];
    expr["inner"][1]["inner"][0]["value"] = json!("1");
    assert!(!complete(&source, &ast));
    let expr = &mut ast["inner"][0]["inner"][1]["inner"][0]["inner"][0]["inner"][0];
    expr["inner"][1]["inner"][0]["value"] = json!("0");
    expr["kind"] = json!("CXXOperatorCallExpr");
    assert!(!complete(&source, &ast));
}

#[test]
fn clang_checks_the_primary_body_even_with_instantiations() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("box.hh");
    for (ty, expr, expect) in [
        ("word", "count", true),
        ("word", "this->count", true),
        ("volatile word", "count", false),
        ("T", "count", false),
        ("unsigned int", "count", false),
        ("word", "count + 0", false),
    ] {
        let unit=format!("namespace demo {{\nusing word = unsigned long;\ntemplate<class T> struct box {{\n {ty} count;\n word size() const noexcept {{ return {expr}; }}\n}};\ntemplate struct box<word>;\n}}\n");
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
        let mut block = parse(&target());
        let pos = unit.find("size()").unwrap();
        block.bind.owner.offset = Some(pos as u64);
        block.bind.owner.column = Some((pos - unit[..pos].rfind('\n').unwrap()) as u64);
        block.bind.owner.line = unit[..pos].lines().count();
        let batch =
            extract_with_primary_methods(tmp.path(), out.stdout.as_slice(), &[&block]).unwrap();
        let result = batch.primary.get(&block.bind.id).is_some_and(|read| {
            let member = &batch.members[&block.bind.id];
            let eq = equation(member, "result == self.count").unwrap();
            primary_read_contract(&block, member, &eq, read)
        });
        assert_eq!(result, expect, "{unit}");
    }
}

fn empty_block() -> String {
    target()
        .replace("unsigned long", "void")
        .replace("//@ pure\n", "")
        .replace("result == self.count", "self.count == old(self.count)")
}

fn complete_empty(root: &Path, block: &TargetBlock, stream: &[u8]) -> bool {
    let batch = extract_with_primary_methods(root, stream, &[block]).unwrap();
    let Some(method) = batch.empty.get(&block.bind.id) else {
        return false;
    };
    let member = &batch.members[&block.bind.id];
    let Some(eq) = equation(member, &block.ensures()[0].text) else {
        return false;
    };
    contracts_verify::members::primary_empty_contract(block, member, &eq, method)
}

#[test]
fn empty_primary_rejects_another_record_or_a_stronger_postcondition() {
    let mut ast = declaration();
    let method = &mut ast["inner"][0]["inner"][1];
    method["type"]["qualType"] = json!("void () const noexcept");
    method["inner"] = json!([{"kind":"CompoundStmt"}]);
    let check = |contract: String, node: &Value| {
        complete_empty(
            Path::new("/repo"),
            &parse(&contract),
            &serde_json::to_vec_pretty(node).unwrap(),
        )
    };
    assert!(check(empty_block(), &ast));
    let mut implementation = ast.clone();
    let method = &mut implementation["inner"][0]["inner"][1];
    method["virtual"] = json!(true);
    method["inner"] = json!([{"kind":"CompoundStmt"},{"kind":"OverrideAttr"},{"kind":"FinalAttr"}]);
    assert!(check(empty_block(), &implementation));
    implementation["inner"][0]["inner"][1]["pure"] = json!(true);
    assert!(!check(empty_block(), &implementation));

    for changed in [
        empty_block().replace("self.count", "self.other"),
        empty_block().replace("old(self.count)", "0"),
        empty_block().replace("modifies nothing", "modifies self"),
        empty_block().replace("throws false", "throws true"),
        empty_block().replace("requires true", "requires self.count != 0"),
        empty_block().replace("//@ throws", "//@ ensures self == old(self)\n//@ throws"),
    ] {
        assert!(!check(changed, &ast));
    }
    let stream = serde_json::to_string_pretty(&ast).unwrap();
    assert!(!complete_empty(
        Path::new("/repo"),
        &parse(&empty_block()),
        format!("{stream}\n{stream}").as_bytes()
    ));
    for (path, value) in [
        ("/inner/0/name", json!("other")),
        ("/inner/0/tagUsed", json!("union")),
        (
            "/inner/0/inner/1/inner/0",
            json!({"kind":"CompoundStmt","inner":[{"kind":"NullStmt"}]}),
        ),
        ("/inner/0/inner/1/type/qualType", json!("void () noexcept")),
        ("/inner/0/kind", json!("ClassTemplateSpecializationDecl")),
    ] {
        let mut changed = ast.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert!(!check(empty_block(), &changed), "{path}");
    }
}

#[test]
fn clang_binds_empty_nested_method_to_its_own_fields() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("box.hh");
    for (field, body, marker, expected) in [
        ("count", "", "", true),
        ("count", "", "override final", true),
        ("other", "", "", false),
        ("count", "++count;", "override final", false),
        ("count", "++count;", "", false),
        ("count", "if constexpr (sizeof(T)>4) ++count;", "", false),
    ] {
        let base = if marker.is_empty() { "" } else { ": base" };
        let unit = format!("namespace demo {{\nstruct base {{ virtual void size() const noexcept = 0; }};\ntemplate<class T> struct box {{\n int count;\n struct child {base} {{\n mutable int {field};\n void size() const noexcept {marker} {{ {body} }}\n }};\n}};\ntemplate struct box<int>;\n}}\n");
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
        let mut block = parse(&empty_block().replace("box::size", "box::child::size"));
        let pos = unit.rfind("size()").unwrap();
        block.bind.owner.offset = Some(pos as u64);
        block.bind.owner.column = Some((pos - unit[..pos].rfind('\n').unwrap()) as u64);
        block.bind.owner.line = unit[..pos].lines().count();
        assert_eq!(
            complete_empty(tmp.path(), &block, &out.stdout),
            expected,
            "{unit}"
        );
    }
}

#[test]
fn out_of_line_nested_method_requires_both_clang_references() {
    let block = parse(&empty_block().replace("box::size", "box::child::size"));
    let mut outer = declaration();
    let mut child = outer["inner"][0].clone();
    outer["inner"][0]["id"] = json!("owner");
    outer["inner"][0]["inner"] =
        json!([{"kind":"CXXRecordDecl","name":"child","id":"forward","tagUsed":"struct"}]);
    child["loc"] = json!({"file":"/repo/box.hh","line":8});
    child["name"] = json!("child");
    child["parentDeclContextId"] = json!("owner");
    child["previousDecl"] = json!("forward");
    child["inner"][1]["type"]["qualType"] = json!("void () const noexcept");
    child["inner"][1]["inner"] = json!([{"kind":"CompoundStmt"}]);
    let stream = |parent: &Value, node: &Value| {
        let input = format!(
            "{}\n{}",
            serde_json::to_string_pretty(parent).unwrap(),
            serde_json::to_string_pretty(node).unwrap()
        );
        complete_empty(Path::new("/repo"), &block, input.as_bytes())
    };
    assert!(stream(&outer, &child));
    let namespace = json!({"kind":"NamespaceDecl","name":"demo",
        "loc":{"file":"/repo/box.hh","line":1},"inner":[outer,child]});
    assert!(complete_empty(
        Path::new("/repo"),
        &block,
        &serde_json::to_vec_pretty(&namespace).unwrap()
    ));
    for key in ["parentDeclContextId", "previousDecl", "name"] {
        let mut changed = child.clone();
        changed[key] = json!("other");
        assert!(!stream(&outer, &changed), "{key}");
    }
    let mut specialization = outer.clone();
    specialization["inner"][0]["kind"] = json!("ClassTemplateSpecializationDecl");
    assert!(!stream(&specialization, &child));
    let mut duplicate = outer.clone();
    duplicate["inner"][0]["inner"]
        .as_array_mut()
        .unwrap()
        .push(outer["inner"][0]["inner"][0].clone());
    assert!(!stream(&duplicate, &child));
}

#[test]
fn clang_joins_the_nested_definition_to_its_primary() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("box.hh");
    let unit="namespace demo {\ntemplate<class T> struct box { struct child; };\ntemplate<class T> struct box<T>::child {\n int count;\n void size() const noexcept {}\n};\n}\n";
    std::fs::write(&file, unit).unwrap();
    let out = std::process::Command::new(&compiler)
        .args([
            "-x",
            "c++",
            "-std=c++23",
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=demo",
        ])
        .arg(&file)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let mut block = parse(&empty_block().replace("box::size", "box::child::size"));
    let pos = unit.find("size()").unwrap();
    block.bind.owner.offset = Some(pos as u64);
    block.bind.owner.column = Some((pos - unit[..pos].rfind('\n').unwrap()) as u64);
    block.bind.owner.line = unit[..pos].lines().count();
    assert!(complete_empty(tmp.path(), &block, &out.stdout));
}

#[test]
fn pointer_and_reference_reads_require_a_matching_canonical_result_and_primary() {
    use contracts_frontend_cpp::{
        libclang::LibClang, CompileCommandEntry, ProfileSpec, ScopeFilter,
    };
    use std::collections::BTreeMap;

    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let lib = LibClang::load(None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let file = root.join("box.hh");
    let probe = root.join("probe.cc");
    std::fs::write(&probe, "#include \"box.hh\"\n").unwrap();
    let entry = CompileCommandEntry {
        directory: root.to_owned(),
        file: probe.clone(),
        rel_path: None,
        cleaned_args: vec![],
        is_header_probe: false,
        is_c_source: false,
        source_std: None,
        exclusion_reason: None,
        context_id: "test".into(),
    };
    let scope = ScopeFilter::new(root, vec![".".into()], vec![]).unwrap();
    let profile = ProfileSpec::new("test", "c++23", "", vec![]);
    for (field, ret, cv, expr, expect) in [
        ("node *", "demo::node *", "", "count", true),
        ("demo::node *", "node *", " const", "this->count", true),
        ("node *", "node *", "", "other", false),
        ("derived *", "node *", "", "count", false),
        ("node *volatile", "node *", "", "count", false),
        ("T *", "T *", "", "count", false),
        ("T *", "node *", "", "count", false),
        ("node", "node &", "", "count", true),
        ("alias", "const alias &", " const", "count", true),
        ("alias", "const alias &", " const", "other", false),
        ("derived", "const node &", " const", "count", false),
        ("mutable node", "const node &", " const", "count", false),
        ("T", "T &", "", "count", false),
        ("T *", "T &", " const", "*count", true),
        ("mutable T *", "T &", " const", "*count", true),
        ("T *", "T &", "", "*count", true),
        ("T *", "const T &", " const", "*count", true),
        ("derived *", "node &", "", "*count", false),
        ("node *volatile", "node &", "", "*count", false),
        ("T *", "T &", "", "*(count + 1)", false),
        ("T *", "T &", "", "*other", false),
    ] {
        let (base, prefix, attr) = match (ret, cv, expect) {
            ("demo::node *", _, true) => (": base", "virtual ", " override"),
            ("node *", " const", true) => (": base", "", " final"),
            _ => ("", "", ""),
        };
        let indirect = expr.starts_with('*');
        let other = if indirect {
            "T *"
        } else if ret.ends_with('&') {
            "node"
        } else {
            "node *"
        };
        let unit=format!("namespace demo {{\nstruct node {{}}; struct derived : node {{}};\nstruct base {{ virtual node *size(){cv} noexcept = 0; }};\ntemplate<class T> struct box {base} {{\n using alias = node; {field} count; {other} other;\n {prefix}{ret}size(){cv} noexcept{attr} {{ return {expr}; }}\n}};\ntemplate struct box<node>;\n}}\n");
        std::fs::write(&file, &unit).unwrap();
        let ast = std::process::Command::new(&compiler)
            .args([
                "-std=c++23",
                "-fsyntax-only",
                "-Xclang",
                "-ast-dump=json",
                "-Xclang",
                "-ast-dump-filter=demo::box",
            ])
            .arg(&probe)
            .output()
            .unwrap();
        assert!(
            ast.status.success(),
            "{}",
            String::from_utf8_lossy(&ast.stderr)
        );
        let inventory = lib
            .extract_translation_unit(&entry, &profile, &scope)
            .unwrap();
        let f = inventory
            .functions
            .iter()
            .find(|f| f.qualified_name == "demo::box::size" && f.template_context.len() == 1)
            .unwrap();
        let contract = if indirect {
            target()
                .replace("requires true", "requires self.count != nullptr")
                .replace("result == self.count", "result == *self.count")
        } else {
            target()
        };
        let mut block = parse(
            &contract
                .replace("unsigned long () const noexcept", &f.canonical_signature)
                .replace(
                    "const void* self",
                    if cv.is_empty() {
                        "box& self"
                    } else {
                        "const box& self"
                    },
                )
                .replace("size() const noexcept", &format!("size(){cv} noexcept"))
                .replace(
                    "\"const\":true",
                    if cv.is_empty() {
                        "\"const\":false"
                    } else {
                        "\"const\":true"
                    },
                ),
        );
        block.bind.id = f.id.clone();
        block.bind.owner.column = Some(u64::from(f.owner.column));
        block.bind.owner.offset = Some(u64::from(f.owner.offset));
        block.bind.owner.line = f.owner.line as usize;
        let deps = BTreeMap::from([(
            "box.hh".to_string(),
            contracts_schema::sha256_file(&file).unwrap(),
        )]);
        let check = |b: &TargetBlock| {
            let mut batch =
                extract_with_primary_methods(root, ast.stdout.as_slice(), &[b]).unwrap();
            assert!(batch.primary.is_empty());
            batch
                .resolve_canonical_types(&lib, &entry, &profile, &scope, &deps)
                .unwrap();
            batch.primary.get(&b.bind.id).is_some_and(|read| {
                let m = &batch.members[&b.bind.id];
                equation(m, &b.ensures()[0].text)
                    .is_some_and(|eq| primary_read_contract(b, m, &eq, read))
            })
        };
        assert_eq!(check(&block), expect, "{unit} {f:#?}");
        if expect {
            let mut wrong = block.clone();
            if indirect {
                for pre in ["true", "self.other != nullptr", "self.count == nullptr"] {
                    wrong.clauses[0].text = pre.into();
                    assert!(!check(&wrong), "{pre}");
                }
                wrong = block.clone();
                wrong.clauses[1].text = "result == self.count".into();
                assert!(!check(&wrong));
                let guarded = parse(&contract.replace(
                    "//@ requires self.count",
                    "//@ antt live(self) -> bool\n//@ requires live(self)\n//@ requires self.count",
                ));
                wrong = block.clone();
                wrong.clauses = guarded.clauses;
                wrong.antt_decls = guarded.antt_decls;
                assert!(check(&wrong));
                wrong.clauses.swap(0, 1);
                assert!(!check(&wrong));
                wrong = block.clone();
            }
            let kind = if ret.ends_with('&') { "&" } else { "*" };
            wrong.bind.canonical_signature = format!("other::node {kind}(){cv} noexcept");
            assert!(!check(&wrong));
            wrong = block.clone();
            wrong.bind.template_context[0]["constraints"] = json!([{
                "kind":"type-constraint","concepts":["c:@CT@Other"],"tokens":["Other"]
            }]);
            assert!(!check(&wrong));
            wrong = block.clone();
            wrong.bind.template_context[0]["usr"] = json!("another");
            assert!(!check(&wrong));
        }
    }
}

#[test]
fn clang_checks_boolean_return_in_the_primary_definition() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("box.hh");
    for (field, result, post, expected) in [
        (
            "mutable int* flag;",
            "flag",
            "result == (self.flag != nullptr)",
            true,
        ),
        (
            "T* flag;",
            "flag != nullptr",
            "result == (self.flag != nullptr)",
            true,
        ),
        (
            "T* flag;",
            "flag == nullptr",
            "result == (self.flag == nullptr)",
            true,
        ),
        (
            "T* flag;",
            "flag == nullptr",
            "result == (self.flag != nullptr)",
            false,
        ),
        (
            "T* volatile flag;",
            "flag != nullptr",
            "result == (self.flag != nullptr)",
            false,
        ),
        (
            "T* flag;",
            "*flag",
            "result == (self.flag != nullptr)",
            false,
        ),
        (
            "T* flag;",
            "flag + 1",
            "result == (self.flag != nullptr)",
            false,
        ),
        (
            "struct custom { bool operator!=(decltype(nullptr)) const; } flag;",
            "flag != nullptr",
            "result == (self.flag != nullptr)",
            false,
        ),
        ("bool flag;", "false", "!result", true),
        ("bool flag;", "true", "result == true", true),
        ("bool flag;", "true", "!result", false),
        ("bool flag;", "sizeof(T) == 4", "result", false),
        ("bool flag;", "!flag", "result == !self.flag", true),
        ("bool other;", "!other", "result == !self.flag", false),
        ("bool flag:1;", "!flag", "result == !self.flag", false),
        (
            "volatile bool flag;",
            "!flag",
            "result == !self.flag",
            false,
        ),
        ("T flag;", "!flag", "result == !self.flag", false),
    ] {
        let (prefix, declaration, name) = if result == "flag != nullptr" {
            (
                "struct other {}; bool operator!=(other,other);",
                "explicit operator bool",
                "operator bool",
            )
        } else {
            ("", "bool size", "size")
        };
        let unit = format!("namespace demo {{\n{prefix}\ntemplate<class T> struct box {{\n {field}\n {declaration}() const noexcept {{ return {result}; }}\n}};\ntemplate struct box<int>;\n}}\n");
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
        let text = target()
            .replace("box::size", &format!("box::{name}"))
            .replace("unsigned long", "bool")
            .replace("const void* self", "const box& self")
            .replace("result == self.count", post);
        let mut block = parse(&text);
        let pos = unit.find(&format!("{name}()")).unwrap();
        block.bind.owner.offset = Some(pos as u64);
        block.bind.owner.column = Some((pos - unit[..pos].rfind('\n').unwrap()) as u64);
        block.bind.owner.line = unit[..pos].lines().count();
        let check = |ast: &[u8]| {
            let batch = extract_with_primary_methods(tmp.path(), ast, &[&block]).unwrap();
            batch.boolean.get(&block.bind.id).is_some_and(|method| {
                if expected && field.contains('*') {
                    let evidence = json!(method);
                    let test = &evidence["pointer_test"];
                    assert_eq!(test["mutable"], field.starts_with("mutable"));
                    assert_eq!(
                        test["field_type"],
                        if field.starts_with("mutable") {
                            "int *"
                        } else {
                            "T *"
                        }
                    );
                    assert_eq!(
                        test["expression_kind"],
                        match result {
                            "flag" => "ImplicitCastExpr",
                            "flag != nullptr" => "CXXOperatorCallExpr",
                            _ => "BinaryOperator",
                        }
                    );
                }
                let m = &batch.members[&block.bind.id];
                equation(m, post).is_some_and(|mut eq| {
                    let valid =
                        contracts_verify::members::primary_boolean_contract(&block, m, &eq, method);
                    eq.clause.push('0');
                    assert!(!contracts_verify::members::primary_boolean_contract(
                        &block, m, &eq, method
                    ));
                    valid
                })
            })
        };
        assert_eq!(check(&out.stdout), expected, "{unit}");
        if expected && (result == "!flag" || field.contains('*')) {
            let ast = String::from_utf8(out.stdout).unwrap();
            let changed = ast.replace(
                "\"referencedMemberDecl\": \"0x",
                "\"referencedMemberDecl\": \"missing",
            );
            assert_ne!(changed, ast);
            assert!(!check(changed.as_bytes()));
        }
    }
}

#[test]
fn selected_override_and_nested_scalar_read_keep_their_owner() {
    let mut ast = declaration();
    let method = &mut ast["inner"][0]["inner"][1];
    method["virtual"] = json!(true);
    method["inner"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"OverrideAttr"}));
    assert!(complete(&target(), &ast));
    let mut invalid = ast.clone();
    invalid["inner"][0]["inner"][1]["pure"] = json!(true);
    assert!(!complete(&target(), &invalid));

    let mut nested = declaration();
    let mut record = nested["inner"][0].clone();
    record["name"] = json!("part");
    let this = record
        .pointer_mut("/inner/1/inner/0/inner/0/inner/0/inner/0/inner/0")
        .unwrap();
    assert_eq!(this["kind"], "CXXThisExpr");
    this["type"]["qualType"] = json!("const demo::box::part *");
    nested["inner"][0]["inner"] = json!([record]);
    let source = target().replace("box::size", "box::part::size");
    assert!(complete(&source, &nested));
    assert!(!complete(&target(), &nested));
    assert!(!complete(
        &source.replace("demo::box", "demo::wrong"),
        &nested
    ));
    nested["inner"][0]["inner"][0]["tagUsed"] = json!("union");
    assert!(!complete(&source, &nested));
}

#[test]
fn fixed_scalar_read_retains_inventory_expressions() {
    let mut block = parse(&target());
    let constraints = json!([
        {"kind":"expression","ast":{"kind":"RequiresExpr","children":[]}},
        {"kind":"requires-expression","tokens":["requires","{","f","(","x",")",";","}"]}
    ]);
    block.bind.template_context[0]["constraints"] = constraints.clone();
    let ast = serde_json::to_vec_pretty(&declaration()).unwrap();
    let batch =
        extract_with_primary_methods(Path::new("/repo"), ast.as_slice(), &[&block]).unwrap();
    let read = &batch.primary[&block.bind.id];
    assert_eq!(json!(read)["template_constraints"], constraints);
    let member = &batch.members[&block.bind.id];
    let eq = equation(member, "result == self.count").unwrap();
    assert!(primary_read_contract(&block, member, &eq, read));
    block.bind.template_context[0]["constraints"] = json!([]);
    assert!(!primary_read_contract(&block, member, &eq, read));
}

#[test]
fn primary_scalar_read_drops_const_only_on_the_value() {
    let mut ast = declaration();
    let record = &mut ast["inner"][0]["inner"];
    record[0]["type"] =
        json!({"qualType":"const size_t","desugaredQualType":"const unsigned long"});
    record[1]["virtual"] = json!(true);
    record[1]["inner"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"OverrideAttr"}));
    assert!(complete(&target(), &ast));
    let block = parse(&target());
    let stream = serde_json::to_vec_pretty(&ast).unwrap();
    let batch =
        extract_with_primary_methods(Path::new("/repo"), stream.as_slice(), &[&block]).unwrap();
    let proof = json!(batch.primary[&block.bind.id]);
    assert_eq!(proof["field_type"], "const unsigned long");
    assert_eq!(proof["result_type"], "unsigned long");
    for (path, ty) in [
        ("/inner/0/inner/0", "const volatile unsigned long"),
        ("/inner/0/inner/0", "const long"),
        (
            "/inner/0/inner/1/inner/0/inner/0/inner/0",
            "const unsigned long",
        ),
        (
            "/inner/0/inner/1/inner/0/inner/0/inner/0/inner/0",
            "unsigned long",
        ),
    ] {
        let mut wrong = ast.clone();
        wrong.pointer_mut(path).unwrap()["type"]["desugaredQualType"] = json!(ty);
        assert!(!complete(&target(), &wrong), "{path}: {ty}");
    }
}
