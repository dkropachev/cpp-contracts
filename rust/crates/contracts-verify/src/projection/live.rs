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

    fn expect(&mut self, input: Invocation, binding: &Value) -> Result<()> {
        let expected = (
            binding["preprocessed_sha256"]
                .as_str()
                .ok_or("missing expansion digest")?
                .to_owned(),
            binding["dependencies_sha256"]
                .as_str()
                .ok_or("missing dependency digest")?
                .to_owned(),
        );
        if self
            .expansions
            .entry(input)
            .or_insert_with(|| expected.clone())
            != &expected
        {
            return Err("conflicting projection digests for the same compilation".into());
        }
        Ok(())
    }

    // Each invocation is measured from scratch during this pass. Merge
    // headers on the caller thread so collisions across workers still fail.
    fn measure(
        &mut self,
        workers: usize,
        run: impl Fn(&Invocation) -> Result<(String, BTreeMap<String, String>)> + Sync,
    ) -> Result<()> {
        let entries: Vec<_> = self.expansions.iter().collect();
        super::plan::ordered(
            &entries,
            workers,
            |(input, _)| run(input),
            |(input, expected), (expanded, deps)| {
                if expanded != expected.0 || canonical_json_sha256(&deps)? != expected.1 {
                    return Err("projection include closure changed".into());
                }
                for (name, sha) in deps {
                    // Project files are relative to the source root. External
                    // headers have absolute paths.
                    let path = input.root.join(name);
                    if self.headers.get(&path).is_some_and(|old| old != &sha) {
                        return Err("inconsistent header across translation units".into());
                    }
                    self.headers.insert(path, sha);
                }
                Ok(())
            },
        )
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

    pub fn finish(mut self, workers: usize, shared: bool) -> Result<()> {
        self.inputs.measure(workers, |inv| {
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
        })?;
        if shared {
            if self.tools != Tools::discover()? {
                return Err("production tools changed during replay".into());
            }
            self.inputs.check_files()?;
        }
        Ok(())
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
        self.inputs.expect(input, binding)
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
        inputs.expect(key.clone(), &binding).unwrap();
        inputs.expect(key.clone(), &binding).unwrap();
        for field in ["preprocessed_sha256", "dependencies_sha256"] {
            let mut stale = binding.clone();
            stale[field] = json!("changed");
            assert!(inputs.expect(key.clone(), &stale).is_err());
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
            inputs.expect(changed, &binding).unwrap();
        }
        assert_eq!(inputs.expansions.len(), 5);
        for workers in [1, 4] {
            let count = std::sync::atomic::AtomicUsize::new(0);
            inputs
                .measure(workers, |inv| {
                    count.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    measure(inv)
                })
                .unwrap();
            assert_eq!(count.into_inner(), 5);
            assert!(inputs
                .measure(workers, |_| Ok(("changed".into(), deps.clone())))
                .is_err());
            assert!(inputs
                .measure(workers, |_| Ok(("one".into(), BTreeMap::new())))
                .is_err());
            assert!(inputs
                .measure(workers, |_| Err("compiler failed".into()))
                .is_err());
        }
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
        inputs.expect(key.clone(), &binding).unwrap();
        inputs
            .measure(1, |_| Ok(("one".into(), deps.clone())))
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
        let mut fresh = Measurements::default();
        fresh.expect(key.clone(), &binding).unwrap();
        fresh
            .expect(
                Invocation {
                    unit: "/source/second.cc".into(),
                    ..key.clone()
                },
                &other,
            )
            .unwrap();
        assert!(fresh
            .measure(3, |inv| if inv == &key {
                Ok(("one".into(), deps.clone()))
            } else {
                Ok(("two".into(), more.clone()))
            })
            .unwrap_err()
            .to_string()
            .contains("inconsistent header"));
    }

    #[test]
    fn empty_batch_requires_no_toolchain() {
        recheck_all([], 1).unwrap();
    }
}
