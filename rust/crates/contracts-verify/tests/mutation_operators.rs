use contracts_verify::expectations::mutations::Sites;
use serde_json::Value;
use std::{fs, process::Command};

#[test]
fn move_initializers_and_receiver_edits_use_the_live_field_and_parameter() {
    let source = r#"struct File {
    struct Device { void sync(); };
    Device *device;
    int pending;
    File(File&& old): device(old.take()) {}
    Device *take();
    void notify();
    bool flush() {
        bool dirty = pending != 0;
        if (dirty) device->sync();
        notify();
        return dirty;
    }
};"#;
    let temp = tempfile::tempdir().unwrap();
    let file = temp.path().join("file.cc");
    fs::write(&file, source).unwrap();
    let out = Command::new("clang++")
        .args([
            "-std=c++20",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            "-ast-dump-filter=File",
            "-fsyntax-only",
        ])
        .arg(&file)
        .output()
        .unwrap();
    assert!(out.status.success());
    let record: Value = serde_json::from_slice(&out.stdout).unwrap();
    let mut seen = std::collections::BTreeSet::new();
    for decl in record["inner"].as_array().unwrap() {
        let sites = Sites::discover(source, decl);
        for edit in sites.edits {
            if matches!(
                edit.operator,
                "clear-receiver"
                    | "clear-pointer"
                    | "force-true"
                    | "weaken-on-empty"
                    | "copy-instead-of-transfer"
            ) {
                if edit.operator == "copy-instead-of-transfer" {
                    assert_eq!(edit.after, "old.device");
                }
                if edit.operator == "clear-receiver" {
                    assert!(edit.after.contains("this->device = {}"));
                }
                seen.insert(edit.operator);
                let overlay = temp.path().join("changed.cc");
                fs::write(&overlay, edit.apply(source).unwrap()).unwrap();
                assert!(
                    Command::new("clang++")
                        .args(["-std=c++20", "-fsyntax-only"])
                        .arg(overlay)
                        .status()
                        .unwrap()
                        .success(),
                    "{edit:?}"
                );
            }
        }
    }
    assert_eq!(seen.len(), 5, "{seen:?}");
    assert_eq!(fs::read_to_string(file).unwrap(), source);
}
