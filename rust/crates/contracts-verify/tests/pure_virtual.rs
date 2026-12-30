use contracts_frontend_cpp::members::extract_with_primary_methods;
use contracts_sidecar::TargetBlock;
use serde_json::{json, Value};
use std::path::Path;

fn target() -> TargetBlock {
    let bind = json!({"canonical_signature":"bool () const",
        "id":"clang:ready","owner":{"column":5,"file":"iface.hh","line":10,"offset":100},
        "ownership":"declaration","profiles":{},"qualifiers":{"const":true,"exception_specification":0,"ref":"none","static":false},
        "template_context":[],"template_parameters":[],"toolchain":"tc"});
    let sidecar=format!("//@ target demo::iface::ready() const\n//@ bind {bind}\n//@ status ready\n//@ requires true\n//@ ensures result == true\n//@ throws false\n//@ modifies nothing\nbool c1(const void* self);\n");
    contracts_sidecar::parse_sidecar_str("iface.hh.contracts.hpp", &sidecar, Some("iface.hh"))
        .unwrap()
        .target_blocks
        .remove(0)
}

fn accepted(root: &Path, block: &TargetBlock, stream: &[u8]) -> bool {
    let batch = extract_with_primary_methods(root, stream, &[block]).unwrap();
    assert!(batch.members.is_empty() && batch.primary.is_empty() && batch.empty.is_empty());
    batch.dispatch.contains_key(&block.bind.id)
}

#[test]
fn only_a_unique_bodyless_pure_declaration_matches() {
    let ast = json!({"kind":"CXXRecordDecl","name":"iface","completeDefinition":true,"tagUsed":"class",
        "definitionData":{"isAbstract":true},"loc":{"file":"/repo/iface.hh","line":1},
        "inner":[{"kind":"CXXMethodDecl","name":"ready","mangledName":"_ZNK4demo5iface5readyEv",
        "virtual":true,"pure":true,"type":{"qualType":"bool () const"},
        "loc":{"line":10,"col":5,"offset":100}}]});
    let matches = |bytes: &[u8]| accepted(Path::new("/repo"), &target(), bytes);
    let stream = serde_json::to_string_pretty(&ast).unwrap();
    assert!(matches(stream.as_bytes()));
    assert!(!matches(format!("{stream}\n{stream}").as_bytes()));
    for (path, value) in [
        ("/definitionData/isAbstract", json!(false)),
        ("/name", json!("other")),
        ("/inner/0/pure", json!(false)),
        ("/inner/0/virtual", json!(false)),
        ("/inner/0/type/qualType", json!("bool ()")),
        ("/inner/0/loc/line", json!(11)),
        ("/inner/0/loc/offset", json!(101)),
        ("/inner/0/mangledName", json!("_ZNK5other5iface5readyEv")),
    ] {
        let mut changed = ast.clone();
        *changed.pointer_mut(path).unwrap() = value;
        assert!(
            !matches(&serde_json::to_vec_pretty(&changed).unwrap()),
            "{path}"
        );
    }
    let mut body = ast;
    body["inner"][0]["inner"] = Value::Array(vec![json!({"kind":"CompoundStmt"})]);
    assert!(!matches(&serde_json::to_vec_pretty(&body).unwrap()));
}

#[test]
fn clang_separates_the_declaration_from_an_out_of_line_definition() {
    if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
        return;
    }
    let compiler = contracts_exec::llvm_ir::discover_compiler("clang++").unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("iface.hh");
    for (ending, extra, expected) in [
        ("= 0", "", true),
        ("= 0", "bool iface::ready() const { return false; }", true),
        ("", "", false),
        ("{ return true; }", "", false),
    ] {
        let unit=format!("namespace demo {{\nstruct iface {{\n virtual bool ready() const {ending};\n virtual void other() = 0;\n}};\n{extra}\n}}\n");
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
                "-ast-dump-filter=demo::",
            ])
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let mut block = target();
        let pos = unit.find("ready()").unwrap();
        block.bind.owner.offset = Some(pos as u64);
        block.bind.owner.column = Some((pos - unit[..pos].rfind('\n').unwrap()) as u64);
        block.bind.owner.line = unit[..pos].lines().count();
        assert_eq!(
            accepted(tmp.path(), &block, &out.stdout),
            expected,
            "{unit}"
        );
    }
}

#[test]
fn alias_requires_live_canonical_type_identity_and_matching_dependencies() {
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
    let file = root.join("iface.hh");
    let unit="namespace demo { using flag = bool; struct iface {\n virtual flag ready() const = 0;\n virtual flag ready(int) const = 0;\n virtual int take() && = 0;\n virtual long operator()(int) = 0;\n};\n template<class T> struct iface_template {\n virtual bool read() = 0;\n struct nested { virtual void close() noexcept = 0; };\n }; }";
    std::fs::write(&file, unit).unwrap();
    let probe = root.join("probe.cc");
    std::fs::write(&probe, "#include \"iface.hh\"\n").unwrap();
    let ast = std::process::Command::new(compiler)
        .args([
            "-std=c++23",
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=demo::iface",
        ])
        .arg(&probe)
        .output()
        .unwrap();
    assert!(ast.status.success());
    let entry = CompileCommandEntry {
        directory: root.to_owned(),
        file: probe,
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
    let inventory = lib
        .extract_translation_unit(&entry, &profile, &scope)
        .unwrap();
    let method = |sig: &str| {
        inventory
            .functions
            .iter()
            .find(|f| f.canonical_signature == sig)
            .unwrap()
    };
    let mut block = target();
    let f = method("bool () const");
    block.bind.id = f.id.clone();
    block.bind.owner.column = Some(u64::from(f.owner.column));
    block.bind.owner.offset = Some(u64::from(f.owner.offset));
    block.bind.owner.line = f.owner.line as usize;
    let deps = BTreeMap::from([(
        "iface.hh".to_string(),
        contracts_schema::sha256_file(&file).unwrap(),
    )]);
    let resolve = |t: &TargetBlock, deps: &BTreeMap<String, String>| {
        let mut batch = extract_with_primary_methods(root, ast.stdout.as_slice(), &[t]).unwrap();
        assert!(batch.dispatch.is_empty());
        batch.resolve_canonical_types(&lib, &entry, &profile, &scope, deps)?;
        Ok::<_, contracts_frontend_cpp::CppFrontendError>(batch.dispatch.remove(&t.bind.id))
    };
    let proof = serde_json::to_value(resolve(&block, &deps).unwrap().unwrap()).unwrap();
    assert_eq!(proof["signature"], "bool () const");
    assert_eq!(proof["canonicalization"]["spelling"], "flag () const");
    assert_eq!(proof["canonicalization"]["usr"], f.usr);
    let mut other = block.clone();
    other.bind.id = method("bool (int) const").id.clone();
    assert!(resolve(&other, &deps).unwrap().is_none());
    other.bind.id = block.bind.id.clone();
    other.bind.canonical_signature = "int () const".into();
    assert!(resolve(&other, &deps).unwrap().is_none());
    for (signature, qualifier, exception, primary) in [
        ("int () &&", "&&", 0, false),
        ("long (int)", "none", 0, false),
        ("bool ()", "none", 0, true),
        ("void () noexcept", "none", 4, true),
    ] {
        let method = method(signature);
        let mut t = block.clone();
        t.qualified_name = method.qualified_name.clone();
        t.bind.id = method.id.clone();
        t.bind.canonical_signature = signature.into();
        t.bind.qualifiers.is_const = false;
        t.bind.qualifiers.exception_specification = exception;
        t.bind.qualifiers.ref_qualifier = qualifier.into();
        t.bind.owner.column = Some(u64::from(method.owner.column));
        t.bind.owner.offset = Some(u64::from(method.owner.offset));
        t.bind.owner.line = method.owner.line as usize;
        t.bind.template_context = method
            .template_context
            .iter()
            .map(|entry| {
                json!({
                    "name":entry.name, "kind":entry.kind, "usr":entry.usr,
                    "constraints":entry.constraints,
                })
            })
            .collect();
        let proof = resolve(&t, &deps)
            .unwrap()
            .unwrap_or_else(|| panic!("missing declaration {method:?}"));
        let value = serde_json::to_value(proof).unwrap();
        assert_eq!(value["canonicalization"]["usr"], method.usr);
        assert_eq!(value["primary"].is_object(), primary);
        assert_eq!(value["symbol"].is_string(), !primary);
        if primary {
            t.bind.template_context[0]["usr"] = json!("wrong");
            assert!(resolve(&t, &deps).unwrap().is_none());
            t.bind.template_context.clear();
        } else {
            t.bind.qualifiers.ref_qualifier = "&".into();
        }
        assert!(resolve(&t, &deps).unwrap().is_none());
    }
    assert!(resolve(&block, &BTreeMap::new()).is_err());
    std::fs::write(file, unit.replace("flag = bool", "flag = int")).unwrap();
    assert!(resolve(&block, &deps).is_err());
}

#[test]
fn canonical_member_lookup_respects_owner_scope_under_system_includes() {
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
    let file = root.join("iface.hh");
    let system = tempfile::tempdir().unwrap();
    let wrapper = system.path().join("wrapper.hh");
    let probe = root.join("probe.cc");
    std::fs::write(
        &file,
        r#"namespace demo {
        using flag = bool;
        struct base { virtual bool ready() const = 0; };
        struct iface : base {
            virtual flag ready() const override = 0;
        };
    }"#,
    )
    .unwrap();
    std::fs::write(&wrapper, "#include <iface.hh>\n").unwrap();
    std::fs::write(&probe, "#include <iface.hh>\n").unwrap();
    let entry = CompileCommandEntry {
        directory: root.to_owned(),
        file: probe.clone(),
        rel_path: None,
        cleaned_args: vec![
            "-I".into(),
            root.display().to_string(),
            "-isystem".into(),
            system.path().display().to_string(),
        ],
        is_header_probe: false,
        is_c_source: false,
        source_std: None,
        exclusion_reason: None,
        context_id: "test".into(),
    };
    let scope = ScopeFilter::new(root, vec![".".into()], vec![]).unwrap();
    let profile = ProfileSpec::new("test", "c++23", "", vec![]);
    let inventory = lib
        .extract_translation_unit(&entry, &profile, &scope)
        .unwrap();
    let f = inventory
        .functions
        .iter()
        .find(|f| f.qualified_name == "demo::iface::ready")
        .unwrap();
    let mut block = target();
    block.bind.id = f.id.clone();
    block.bind.owner.column = Some(u64::from(f.owner.column));
    block.bind.owner.offset = Some(u64::from(f.owner.offset));
    block.bind.owner.line = f.owner.line as usize;

    std::fs::write(&probe, "#include <wrapper.hh>\n").unwrap();
    let inherited = lib
        .extract_translation_unit(&entry, &profile, &scope)
        .unwrap();
    assert_eq!(inherited.status, "parsed");
    assert!(inherited.functions.is_empty());
    let ast = std::process::Command::new(compiler)
        .args(&entry.cleaned_args)
        .args([
            "-std=c++23",
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=demo::iface",
        ])
        .arg(&probe)
        .output()
        .unwrap();
    assert!(ast.status.success());
    let mut deps = BTreeMap::from([
        (
            "iface.hh".to_string(),
            contracts_schema::sha256_file(&file).unwrap(),
        ),
        (
            wrapper.display().to_string(),
            contracts_schema::sha256_file(&wrapper).unwrap(),
        ),
    ]);
    let check = |scope: &ScopeFilter, deps: &BTreeMap<String, String>| {
        let mut batch =
            extract_with_primary_methods(root, ast.stdout.as_slice(), &[&block]).unwrap();
        assert!(batch.needs_canonical_types());
        batch.resolve_canonical_types(&lib, &entry, &profile, scope, deps)?;
        Ok::<_, contracts_frontend_cpp::CppFrontendError>(
            batch.dispatch.contains_key(&block.bind.id),
        )
    };
    assert!(check(&scope, &deps).unwrap());
    let excluded = ScopeFilter::new(root, vec![".".into()], vec!["iface.hh".into()]).unwrap();
    assert!(!check(&excluded, &deps).unwrap());
    deps.remove(&wrapper.display().to_string());
    assert!(check(&scope, &deps).is_err());
}
