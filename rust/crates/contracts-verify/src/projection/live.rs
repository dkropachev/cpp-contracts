//! Live measurements belong to one replay only. Several independent
//! specifications may refer to exactly the same compiler invocation.
use super::*;
use contracts_exec::llvm_ir::CompilerIdentity;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::PathBuf;

#[derive(PartialEq, Eq)]
pub(super) struct Tools {
    pub compiler: CompilerIdentity,
    pub antt: String,
    pub core: String,
    pub backend: crate::getter_backend::ToolDigests,
}

impl Tools {
    fn discover() -> Result<Self> {
        let tools = contracts_antt::AnTTToolchain::discover()?;
        Ok(Self {
            compiler: probe_compiler_identity(&discover_compiler("clang++")?)?,
            antt: sha256_file(&tools.antt_bin)?,
            core: sha256_file(&tools.antt_core_bin)?,
            backend: crate::getter_backend::ToolDigests::read()?,
        })
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Invocation {
    root: PathBuf,
    directory: String,
    unit: PathBuf,
    options: Vec<String>,
}

#[derive(Default)]
struct Measurements {
    files: BTreeMap<OsString, String>,
    headers: BTreeMap<PathBuf, String>,
    expansions: BTreeMap<Invocation, (String, String)>,
}

impl Measurements {
    fn digest(&mut self, path: &Path) -> Result<&str> {
        use std::collections::btree_map::Entry;
        Ok(match self.files.entry(path.as_os_str().to_owned()) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(sha256_file(path)?),
        })
    }

    fn check_files(&self) -> Result<()> {
        for (header, digest) in &self.headers {
            if sha256_file(&header.canonicalize()?)? != *digest {
                return Err("projection dependency changed during replay".into());
            }
        }
        for (file, digest) in &self.files {
            if sha256_file(Path::new(file))? != *digest {
                return Err("production input changed during replay".into());
            }
        }
        Ok(())
    }

    fn check_expansion(
        &mut self,
        input: Invocation,
        binding: &Value,
        measure: impl FnOnce(&Invocation) -> Result<(String, BTreeMap<String, String>)>,
    ) -> Result<()> {
        use std::collections::btree_map::Entry;
        let actual = match self.expansions.entry(input) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let (expanded, deps) = measure(entry.key())?;
                let digest = canonical_json_sha256(&deps)?;
                for (name, sha) in deps {
                    // dependencies() uses paths relative to the source root
                    // for project files and absolute paths for other headers.
                    let path = entry.key().root.join(name);
                    if self.headers.get(&path).is_some_and(|old| old != &sha) {
                        return Err("inconsistent header across translation units".into());
                    }
                    self.headers.insert(path, sha);
                }
                entry.insert((expanded, digest))
            }
        };
        if binding["preprocessed_sha256"] != actual.0 || binding["dependencies_sha256"] != actual.1
        {
            return Err("projection include closure changed".into());
        }
        Ok(())
    }
}

pub(super) struct Pass {
    pub tools: Tools,
    inputs: Measurements,
}

impl Pass {
    pub fn start() -> Result<Self> {
        Ok(Self {
            tools: Tools::discover()?,
            inputs: Measurements::default(),
        })
    }

    pub fn finish(&self) -> Result<()> {
        if self.tools != Tools::discover()? {
            return Err("production tools changed during replay".into());
        }
        self.inputs.check_files()
    }

    pub fn digest(&mut self, path: &Path) -> Result<&str> {
        self.inputs.digest(path)
    }

    pub fn check_unit(
        &mut self,
        root: &Path,
        unit: PathBuf,
        directory: &str,
        options: &[String],
        binding: &Value,
    ) -> Result<()> {
        let input = Invocation {
            root: root.to_owned(),
            unit,
            directory: directory.to_owned(),
            options: options.to_vec(),
        };
        self.inputs.check_expansion(input, binding, |inv| {
            let tmp = tempfile::tempdir()?;
            let dep = tmp.path().join("unit.d");
            let result = compiler_command(&self.tools.compiler)
                .current_dir(&inv.directory)
                .args(&inv.options)
                .args(["-E", "-MT", "unit", "-MD", "-MF"])
                .arg(&dep)
                .arg(&inv.unit)
                .output()?;
            if !result.status.success() {
                return Err("projection preprocessing failed".into());
            }
            Ok((
                sha256_bytes(&result.stdout),
                dependencies(&inv.root, &inv.unit, &dep, "unit:")?,
            ))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    fn invocation() -> Invocation {
        Invocation {
            root: "/source".into(),
            unit: "/source/view.cc".into(),
            directory: "/build".into(),
            options: vec!["-DFLAG".into(), "-UFLAG".into()],
        }
    }

    #[test]
    fn only_identical_invocations_share_measurements() {
        let mut inputs = Measurements::default();
        let key = invocation();
        let deps = BTreeMap::from([("view.hh".to_string(), "abc".to_string())]);
        let binding = json!({"preprocessed_sha256":"one","dependencies_sha256":canonical_json_sha256(&deps).unwrap()});
        let measure = |_: &Invocation| Ok(("one".into(), deps.clone()));
        inputs
            .check_expansion(key.clone(), &binding, measure)
            .unwrap();
        inputs
            .check_expansion(key.clone(), &binding, |_| panic!("repeated expansion"))
            .unwrap();
        for field in ["preprocessed_sha256", "dependencies_sha256"] {
            let mut stale = binding.clone();
            stale[field] = json!("changed");
            assert!(inputs
                .check_expansion(key.clone(), &stale, measure)
                .is_err());
        }
        for changed in [
            Invocation {
                root: "/other".into(),
                ..key.clone()
            },
            Invocation {
                unit: "/source/next.cc".into(),
                ..key.clone()
            },
            Invocation {
                directory: "/other".into(),
                ..key.clone()
            },
            Invocation {
                options: vec!["-UFLAG".into(), "-DFLAG".into()],
                ..key.clone()
            },
        ] {
            assert!(inputs
                .check_expansion(changed.clone(), &binding, |_| Err("must measure".into()))
                .is_err());
            inputs.check_expansion(changed, &binding, measure).unwrap();
        }
        assert_eq!(inputs.expansions.len(), 5);
        let mut fresh = Measurements::default();
        assert!(fresh
            .check_expansion(key, &binding, |_| Err("new pass".into()))
            .is_err());
    }

    #[test]
    fn shared_inputs_are_checked_again_at_the_end_of_a_batch() {
        let dir = tempfile::tempdir().unwrap();
        let header = dir.path().join("view.hh");
        let image = dir.path().join("app");
        fs::write(&header, b"first").unwrap();
        fs::write(&image, b"old").unwrap();
        let mut inputs = Measurements::default();
        let key = Invocation {
            root: dir.path().to_owned(),
            ..invocation()
        };
        let deps = BTreeMap::from([("view.hh".to_string(), sha256_file(&header).unwrap())]);
        let binding = json!({"preprocessed_sha256":"one","dependencies_sha256":canonical_json_sha256(&deps).unwrap()});
        inputs
            .check_expansion(key.clone(), &binding, |_| Ok(("one".into(), deps)))
            .unwrap();
        assert_eq!(inputs.digest(&image).unwrap(), sha256_bytes(b"old"));
        inputs.check_files().unwrap();
        fs::write(&image, b"new").unwrap();
        assert!(inputs.check_files().is_err());
        assert_eq!(
            Measurements::default().digest(&image).unwrap(),
            sha256_bytes(b"new")
        );
        fs::write(&image, b"old").unwrap();
        fs::write(&header, b"later").unwrap();
        assert!(inputs.check_files().is_err());
        let more = BTreeMap::from([(header.display().to_string(), sha256_file(&header).unwrap())]);
        let other = json!({"preprocessed_sha256":"two","dependencies_sha256":canonical_json_sha256(&more).unwrap()});
        assert!(inputs
            .check_expansion(
                Invocation {
                    unit: "/source/second.cc".into(),
                    ..key
                },
                &other,
                |_| Ok(("two".into(), more))
            )
            .is_err());
    }

    #[test]
    fn empty_batch_requires_no_toolchain() {
        recheck_all([]).unwrap();
    }
}
