//! Run each stage in its own bounded process group and keep failed attempts inspectable.
use crate::{
    digest, features, gate, inventory, io,
    plan::{plan, Task},
    replay, runtime, Result,
};
use serde_json::{json, Value};
use std::{
    env,
    ffi::CString,
    fs::{self, File},
    io::{Read, Seek, SeekFrom},
    mem::MaybeUninit,
    os::unix::{ffi::OsStrExt, process::ExitStatusExt},
    path::Path,
    process::{Command, ExitStatus},
    thread,
    time::{Duration, Instant},
};

fn available(path: &Path) -> Result<u64> {
    let name = CString::new(path.as_os_str().as_bytes()).map_err(|e| e.to_string())?;
    let mut buf = MaybeUninit::<libc::statvfs>::uninit();
    // SAFETY: name is terminated, statvfs writes the structure on success.
    let stat = unsafe {
        if libc::statvfs(name.as_ptr(), buf.as_mut_ptr()) != 0 {
            return Err(std::io::Error::last_os_error().to_string());
        }
        buf.assume_init()
    };
    Ok(stat.f_bavail * stat.f_frsize)
}

fn wait(pid: libc::pid_t, dir: &Path, minimum: &mut u64) -> Result<(ExitStatus, i64)> {
    let mut status = 0;
    let mut usage = MaybeUninit::<libc::rusage>::uninit();
    let mut error = None;
    loop {
        // SAFETY: this worker exclusively owns this child and reads its usage only after reaping it.
        let done = unsafe { libc::wait4(pid, &mut status, libc::WNOHANG, usage.as_mut_ptr()) };
        if done < 0 {
            let err = std::io::Error::last_os_error();
            if err.kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return Err(err.to_string());
        }
        match available(dir) {
            Ok(bytes) => *minimum = (*minimum).min(bytes),
            Err(e) => error = Some(e),
        }
        if done == pid {
            if let Some(e) = error {
                return Err(e);
            }
            // SAFETY: wait4 returned this child's PID and populated usage.
            return Ok((
                ExitStatus::from_raw(status),
                unsafe { usage.assume_init() }.ru_maxrss,
            ));
        }
        thread::sleep(Duration::from_millis(250));
    }
}

struct Checkout<'a> {
    driver: &'a Path,
    verifier: &'a Path,
    job: &'a str,
}
impl Checkout<'_> {
    fn command(&self, task: &Task, seconds: u64) -> Result<Command> {
        let exe = env::current_exe().map_err(|e| e.to_string())?;
        let mut cmd = Command::new("timeout");
        cmd.args(["--kill-after=30s", &seconds.to_string()])
            .current_dir(self.driver)
            .env("SCYLLA_DRIVER", self.driver)
            .env("CONTRACTS_SCYLLA", &exe)
            .env("PYTHONDONTWRITEBYTECODE", "1")
            .env("PYTHONPATH", self.verifier);
        match task {
            Task::KernelControls => {
                cmd.current_dir(self.verifier).args([
                    "python3",
                    "-m",
                    "unittest",
                    "-v",
                    "tests.test_complete_coverage_gate",
                ]);
            }
            Task::Proof(args) => {
                let adapters = self.verifier.join("cpp_contracts/scylla");
                cmd.args(["python3", "-u"])
                    .arg(adapters.join(format!("{}.py", args[0])));
                for s in &args[1..] {
                    match s.as_str() {
                        "@lock" => cmd.arg(self.verifier.join("environment/toolchain.lock.json")),
                        "@verifier" => cmd.arg(self.verifier),
                        s if s.starts_with("build/") => cmd.arg(self.driver.join(s)),
                        _ => cmd.arg(s),
                    };
                }
            }
            Task::Cargo(args) => {
                if self.job == "runtime" && args[0] == "+stable" {
                    cmd.env("RUSTFLAGS", "--cfg scylla_unstable");
                }
                cmd.arg("cargo").args(args);
            }
            Task::Cluster => {
                cmd.args(["make", "up"]);
            }
            Task::Loaded => {
                cmd.arg(&exe)
                    .args(["scylla", "loaded", "build/check/loaded", "--verifier"])
                    .arg(self.verifier);
            }
            Task::Benchmark => {
                cmd.arg(&exe)
                    .arg("scylla")
                    .arg("benchmark")
                    .arg("--verifier")
                    .arg(self.verifier);
            }
            Task::ReplayControls => {
                cmd.arg(&exe).arg("scylla").arg("replay-controls");
            }
            Task::Register => {
                cmd.arg(exe).arg("scylla").arg("registration");
            }
            Task::Paging => {
                cmd.arg(exe)
                    .arg("scylla")
                    .arg("paging")
                    .env("CARGO_TARGET_DIR", self.driver.join("build/check/stable"));
            }
        }
        Ok(cmd)
    }

    fn measure(&self, task: &Task, deadline: Instant, log: &Path) -> Result<Value> {
        let start = Instant::now();
        let remaining = deadline.saturating_duration_since(start).as_secs();
        if remaining == 0 {
            return Err("combined stage budget exhausted".into());
        }
        let dir = log.parent().unwrap();
        let initial = available(dir)?;
        let mut minimum = initial;
        let stream = File::create_new(log).map_err(|e| e.to_string())?;
        let err = stream.try_clone().map_err(|e| e.to_string())?;
        let child = self
            .command(task, remaining)?
            .stdout(stream)
            .stderr(err)
            .spawn()
            .map_err(|e| e.to_string())?;
        let (status, peak) = wait(child.id() as _, dir, &mut minimum)?;
        Ok(
            json!({"command":task, "seconds":start.elapsed().as_secs_f64(),
            "exit_code":status.code().unwrap_or_else(||-status.signal().unwrap_or(1)),
            "peak_process_kib":peak,"initial_free_bytes":initial,"minimum_free_bytes":minimum,
            "log":log.file_name().unwrap().to_str(),"log_sha256":io::sha256(log)?}),
        )
    }
}
/// Re-read a completed job from disk without running or modifying a proof.
pub fn reconstruct(driver: &Path, job: &str, binding: &Value) -> Result<Value> {
    let root = driver.join("build/check");
    let rev = binding["driver"].as_str().ok_or("no driver revision")?;
    match job {
        "runtime" => runtime::runtime_selection(&driver.join("build/logs")),
        "loaded" => replay::loaded::reconstruct(&root.join("loaded"), binding),
        "benchmark" => crate::benchmark::reconstruct(&root, rev),
        "matrix" => {
            let mut selection = features::summarize(driver, &root, rev)?;
            selection["request_replay"] = replay::request_summary(&root, binding)?;
            Ok(selection)
        }
        "source" | "full" => {
            let full = job == "full";
            let mut values = inventory::ledger(&root, rev, full)?;
            let events = replay::event_report(&root, rev)?;
            let map = values.as_object_mut().ok_or("missing operation ledger")?;
            map.extend(events.as_object().ok_or("missing event evidence")?.clone());
            let space = crate::domain::space(driver)?;
            values["decoder_requests"] = features::requests(driver, &space)?;
            values["space"] = space;
            crate::selection::evidence::reconstruct(
                &root,
                rev,
                binding["verifier"]
                    .as_str()
                    .ok_or("missing verifier revision")?,
                full,
                &values,
            )
        }
        _ => Err("unknown selection".into()),
    }
}

fn last_lines(log: &Path) -> std::io::Result<()> {
    let mut stream = File::open(log)?;
    stream.seek(SeekFrom::Start(
        stream.metadata()?.len().saturating_sub(4000),
    ))?;
    let mut tail = Vec::new();
    stream.read_to_end(&mut tail)?;
    eprintln!("{}", String::from_utf8_lossy(&tail));
    Ok(())
}

pub fn binding(driver: &Path, verifier: &Path, attempt: &str) -> Result<Value> {
    let mut id = io::identity(driver, attempt)?;
    let manifest =
        contracts_schema::load_config(&driver.join("contracts.toml")).map_err(|e| e.to_string())?;
    if manifest.project.language != contracts_schema::ProjectLanguage::Rust
        || manifest.project.name != "scylla-rust-driver"
        || manifest.project.upstream_readonly.as_deref() != Some("scylladb/scylla-rust-driver")
        || manifest.toolchain.lock_file != "environment/toolchain.lock.json"
        || !manifest.boundaries.require_canonical
        || manifest.profiles.len() != 2
    {
        return Err("unexpected driver manifest or proof toolchain".into());
    }
    for mode in ["dev", "release"] {
        let profile = manifest
            .profiles
            .get(&format!("rust-{mode}"))
            .ok_or("missing driver profile")?;
        if profile.mode.as_deref() != Some(mode)
            || profile.cargo_profile.as_deref() != Some(mode)
            || profile.target_triple.as_deref() != Some("x86_64-unknown-linux-gnu")
            || !profile.features.is_empty()
        {
            return Err(format!("changed {mode} base profile"));
        }
    }
    let (boundaries, _) = contracts_boundaries::load_registry(
        &driver.join(manifest.boundaries.registry),
        driver,
        true,
    )
    .map_err(|e| e.to_string())?;
    if boundaries.repository != "dkropachev/scylla-rust-driver"
        || !["compiler/ordinary-rust", "progress/request"]
            .iter()
            .all(|required| boundaries.entries.iter().any(|e| e.id == *required))
    {
        return Err("missing driver compiler or request progress boundary".into());
    }
    id["boundaries"] =
        json!(contracts_boundaries::registry_digest(&boundaries).map_err(|e| e.to_string())?);
    if let Some(image) = env::var_os("CPP_CONTRACTS_PROOF_IMAGE") {
        if image != std::ffi::OsStr::new(&manifest.toolchain.image) {
            return Err("the selected image differs from contracts.toml".into());
        }
    }
    id["proof_image"] = json!(manifest.toolchain.image);
    id["proof_lock"] = json!(io::sha256(&verifier.join(manifest.toolchain.lock_file))?);
    if id["verifier"] != io::revision(verifier)? {
        return Err("verifier differs from the pinned revision".into());
    }
    Ok(id)
}

pub fn run(driver: &Path, verifier: &Path, job: &str, attempt: &str) -> Result<()> {
    let start = Instant::now();
    let worker = Checkout {
        driver,
        verifier,
        job,
    };
    let specification = plan(job)?;
    let deadline = start + Duration::from_secs(specification.seconds);
    let build = driver.join("build");
    let logs = build.join("logs");
    let receipt = build.join(format!("receipts/{job}.json"));
    if receipt.exists() || build.join("check").exists() || logs.exists() {
        return Err("use a fresh build directory".into());
    }
    fs::create_dir_all(&logs).map_err(|e| e.to_string())?;
    let id = binding(driver, verifier, attempt)?;
    let mut result = json!({"job":job,"identity":id,"budget_seconds":specification.seconds,"stages":{},"passed":false});
    io::save(&receipt, &result)?;
    let outcome = (|| -> Result<()> {
        for (name, task) in specification.stages {
            println!("Running {name} {task:?}");
            let log = logs.join(format!("{name}.log"));
            let stage = worker.measure(&task, deadline, &log)?;
            println!("{stage}");
            let code = stage["exit_code"].clone();
            result["stages"][name] = stage;
            io::save(&receipt, &result)?;
            if code != 0 {
                let _ = last_lines(&log);
                return Err(format!("{name} exited {code}, see {name}.log"));
            }
        }
        let selected = reconstruct(driver, job, &id)?;
        result["selection_sha256"] = json!(digest(&selected)?);
        result["selection"] = selected;
        if binding(driver, verifier, attempt)? != id {
            return Err("job inputs changed".into());
        }
        result["passed"] = json!(true);
        result["seconds"] = json!(start.elapsed().as_secs_f64());
        gate::validate(driver, job, &result, &id)?;
        let elapsed = start.elapsed();
        if elapsed.as_secs_f64() > specification.seconds as f64 {
            return Err("combined job budget exhausted during receipt validation".into());
        }
        result["seconds"] = json!(elapsed.as_secs_f64());
        Ok(())
    })();
    if let Err(e) = &outcome {
        result["passed"] = json!(false);
        result["seconds"] = json!(start.elapsed().as_secs_f64());
        result["error"] = json!(e);
        if let Ok(summary) = io::read(&build.join("check/summary.json")) {
            result["failed_cases"] = Value::Array(
                summary["suites"]
                    .as_object()
                    .into_iter()
                    .flat_map(|m| m.values())
                    .filter_map(Value::as_array)
                    .flatten()
                    .filter(|row| row["passed"] != true)
                    .cloned()
                    .collect(),
            );
            result["unfinished"] = summary["remaining_suites"].clone();
            result["progress"] = summary["async_progress"]["claims"].clone();
        }
    }
    io::save(&receipt, &result)?;
    outcome
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn measure_records_failures_and_rejects_expired_work() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let worker = Checkout {
            driver: root,
            verifier: root,
            job: "runtime",
        };
        let log = root.join("exit.log");
        let task = Task::Cargo(vec!["--not-a-cargo-option".into()]);
        let result = worker
            .measure(&task, Instant::now() + Duration::from_secs(10), &log)
            .unwrap();
        assert_ne!(result["exit_code"], 0);
        assert!(result["peak_process_kib"].as_u64().unwrap() > 0);
        assert_eq!(result["log_sha256"], io::sha256(&log).unwrap());
        assert!(worker
            .measure(&task, Instant::now(), &root.join("expired"))
            .is_err());
        assert!(!root.join("expired").exists());
        assert!(worker
            .measure(&task, Instant::now() + Duration::from_secs(10), &log)
            .is_err());
    }
}
