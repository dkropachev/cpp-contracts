//! Native Rust Linux host/container proof-resource preflight verifier
//! replacing `scripts/proof_resources.py`.

use chrono::Utc;
use clap::{Args, ValueEnum};
use contracts_schema::{atomic_write_json, to_pretty_canonical_json_string};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::ffi::CString;
use std::fs;
use std::io::Write;
use std::path::{Component, Path, PathBuf};

use crate::{run_command_measured, validate_existing_dir, validate_output_file_path, XtaskError};

pub const GIB: u64 = 1024 * 1024 * 1024;
pub const PROOF_MEMORY_BYTES: u64 = 12 * GIB;
pub const HOST_RESERVE_BYTES: u64 = GIB;
pub const MIN_DISK_GIB: u64 = 50;
pub const MIN_DISK_BYTES: u64 = MIN_DISK_GIB * GIB;
pub const MIN_EFFECTIVE_CPUS: f64 = 2.0;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ResourceScope {
    Host,
    Container,
}

impl ResourceScope {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Host => "host",
            Self::Container => "container",
        }
    }
}

#[derive(Debug, Args)]
pub struct ProofResourcesArgs {
    /// Inspection scope (`host` or `container`)
    #[arg(value_enum)]
    pub scope: ResourceScope,

    /// Destination path for canonical JSON preflight receipt
    #[arg(long)]
    pub output: PathBuf,

    /// Optional explicit absolute directory for disk free-space check (defaults to container storage root)
    #[arg(long)]
    pub disk_path: Option<PathBuf>,

    /// Minimum free disk space in GiB required for `host` scope (default: 50 GiB; must be >= 1)
    #[arg(long, default_value_t = MIN_DISK_GIB)]
    pub min_disk_gib: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CgroupRecord {
    pub path: String,
    #[serde(rename = "memory.max", skip_serializing_if = "Option::is_none")]
    pub memory_max: Option<String>,
    #[serde(rename = "memory.current", skip_serializing_if = "Option::is_none")]
    pub memory_current: Option<String>,
    #[serde(rename = "memory.peak", skip_serializing_if = "Option::is_none")]
    pub memory_peak: Option<String>,
    #[serde(rename = "memory.events", skip_serializing_if = "Option::is_none")]
    pub memory_events: Option<String>,
    #[serde(rename = "cpu.max", skip_serializing_if = "Option::is_none")]
    pub cpu_max: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiskObservation {
    pub directory: String,
    pub free_bytes: u64,
    pub total_bytes: u64,
    pub detector: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResourceEvaluation {
    pub effective_available_bytes: u64,
    pub effective_memory_limit_bytes: Option<u64>,
    pub effective_cpus: f64,
    pub failures: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResourceReport {
    pub schema_version: u32,
    pub kind: String,
    pub scope: ResourceScope,
    pub observed_at: String,
    pub status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kernel_release: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub host_memory: Option<BTreeMap<String, u64>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cgroups: Option<Vec<CgroupRecord>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub disk: Option<DiskObservation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min_disk_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective_available_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective_memory_limit_bytes: Option<Option<u64>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub effective_cpus: Option<f64>,
    #[serde(default)]
    pub failures: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diagnostic: Option<String>,
    pub limits: Vec<String>,
}

/// Parse `/proc/meminfo` text into a map of field name -> bytes.
pub fn parse_meminfo(text: &str) -> Result<BTreeMap<String, u64>, XtaskError> {
    let mut map = BTreeMap::new();
    for line in text.lines() {
        let Some((key, rest)) = line.split_once(':') else {
            continue;
        };
        if matches!(key, "MemTotal" | "MemAvailable" | "SwapTotal" | "SwapFree") {
            let mut parts = rest.split_whitespace();
            let val_str = parts.next().ok_or_else(|| {
                XtaskError::IntegrityOrTool(format!("malformed /proc/meminfo line: {line}"))
            })?;
            let kib: u64 = val_str.parse().map_err(|e| {
                XtaskError::IntegrityOrTool(format!(
                    "failed to parse /proc/meminfo value for {key}: {e}"
                ))
            })?;
            let bytes = kib.checked_mul(1024).ok_or_else(|| {
                XtaskError::IntegrityOrTool(format!("overflow parsing /proc/meminfo {key}"))
            })?;
            map.insert(key.to_string(), bytes);
        }
    }
    if !map.contains_key("MemTotal") || !map.contains_key("MemAvailable") {
        return Err(XtaskError::IntegrityOrTool(
            "/proc/meminfo missing required MemTotal or MemAvailable entries".to_string(),
        ));
    }
    Ok(map)
}

/// Resolve unified cgroup v2 directory chain from `/proc/<pid>/cgroup` and `/proc/self/mountinfo` text.
pub fn resolve_cgroup_v2_directories(
    cgroup_text: &str,
    mountinfo_text: &str,
) -> Result<Vec<PathBuf>, XtaskError> {
    let unified = cgroup_text
        .lines()
        .find_map(|line| line.strip_prefix("0::"))
        .ok_or_else(|| {
            XtaskError::IntegrityOrTool(
                "requires a unified cgroup v2 entry (`0::`) in /proc/self/cgroup".to_string(),
            )
        })?;

    let unified_path = Path::new(unified);
    for line in mountinfo_text.lines() {
        let Some((before, after)) = line.split_once(" - ") else {
            continue;
        };
        let fstype = after.split_whitespace().next().unwrap_or("");
        if fstype != "cgroup2" {
            continue;
        }
        let fields: Vec<&str> = before.split_whitespace().collect();
        if fields.len() < 5 {
            continue;
        }
        let root = Path::new(fields[3]);
        let mount = Path::new(fields[4]);
        let Ok(relative) = unified_path.strip_prefix(root) else {
            continue;
        };
        let mut current = if relative.as_os_str().is_empty() {
            mount.to_path_buf()
        } else {
            mount.join(relative)
        };
        if !current.is_dir() {
            return Err(XtaskError::IntegrityOrTool(format!(
                "unified cgroup directory `{}` is not visible in mounted hierarchy",
                current.display()
            )));
        }
        let mut chain = Vec::new();
        loop {
            chain.push(current.clone());
            if current == mount {
                return Ok(chain);
            }
            match current.parent() {
                Some(parent) if parent != current => current = parent.to_path_buf(),
                _ => {
                    return Err(XtaskError::IntegrityOrTool(
                        "cgroup ancestor walk did not reach mount root".to_string(),
                    ));
                }
            }
        }
    }

    Err(XtaskError::IntegrityOrTool(
        "requires a visible unified cgroup v2 hierarchy in /proc/self/mountinfo".to_string(),
    ))
}

/// Snapshot cgroup v2 limit and accounting files along the resolved directory chain.
pub fn cgroup_snapshot(pid: &str) -> Result<Vec<CgroupRecord>, XtaskError> {
    let cgroup_text = fs::read_to_string(format!("/proc/{pid}/cgroup")).map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to read /proc/{pid}/cgroup: {e}"))
    })?;
    let mountinfo_text = fs::read_to_string("/proc/self/mountinfo").map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to read /proc/self/mountinfo: {e}"))
    })?;
    let dirs = resolve_cgroup_v2_directories(&cgroup_text, &mountinfo_text)?;

    let mut records = Vec::with_capacity(dirs.len());
    for dir in dirs {
        let read_opt = |name: &str| -> Option<String> {
            let p = dir.join(name);
            if p.is_file() {
                fs::read_to_string(p).ok().map(|s| s.trim().to_string())
            } else {
                None
            }
        };
        records.push(CgroupRecord {
            path: dir.display().to_string(),
            memory_max: read_opt("memory.max"),
            memory_current: read_opt("memory.current"),
            memory_peak: read_opt("memory.peak"),
            memory_events: read_opt("memory.events"),
            cpu_max: read_opt("cpu.max"),
        });
    }
    Ok(records)
}

/// Pure, deterministic evaluation of resource limits against proof thresholds
/// (using the default 50 GiB host disk requirement).
pub fn evaluate_resources(
    memory_available: u64,
    affinity_cpus: usize,
    groups: &[CgroupRecord],
    scope: ResourceScope,
    disk_free: Option<u64>,
) -> Result<ResourceEvaluation, XtaskError> {
    evaluate_resources_with_min_disk(
        memory_available,
        affinity_cpus,
        groups,
        scope,
        disk_free,
        MIN_DISK_BYTES,
    )
}

/// Pure, deterministic evaluation of resource limits with an explicit host
/// minimum free-disk threshold in bytes.
pub fn evaluate_resources_with_min_disk(
    memory_available: u64,
    affinity_cpus: usize,
    groups: &[CgroupRecord],
    scope: ResourceScope,
    disk_free: Option<u64>,
    min_disk_bytes: u64,
) -> Result<ResourceEvaluation, XtaskError> {
    let mut limits: Vec<u64> = Vec::new();
    let mut headroom: Vec<u64> = vec![memory_available];
    let mut cpu: f64 = affinity_cpus as f64;

    for row in groups {
        if let Some(ref max_str) = row.memory_max {
            if max_str != "max" {
                let maximum: u64 = max_str.parse().map_err(|e| {
                    XtaskError::IntegrityOrTool(format!(
                        "invalid cgroup memory.max `{max_str}` at `{}`: {e}",
                        row.path
                    ))
                })?;
                let current_str = row.memory_current.as_deref().ok_or_else(|| {
                    XtaskError::IntegrityOrTool(format!(
                        "missing cgroup memory.current alongside memory.max at `{}`",
                        row.path
                    ))
                })?;
                let current: u64 = current_str.parse().map_err(|e| {
                    XtaskError::IntegrityOrTool(format!(
                        "invalid cgroup memory.current `{current_str}` at `{}`: {e}",
                        row.path
                    ))
                })?;
                limits.push(maximum);
                headroom.push(maximum.saturating_sub(current));
            }
        }
        if let Some(ref cpu_max) = row.cpu_max {
            let mut parts = cpu_max.split_whitespace();
            let quota_str = parts.next().ok_or_else(|| {
                XtaskError::IntegrityOrTool(format!(
                    "malformed cgroup cpu.max `{cpu_max}` at `{}`",
                    row.path
                ))
            })?;
            let period_str = parts.next().ok_or_else(|| {
                XtaskError::IntegrityOrTool(format!(
                    "malformed cgroup cpu.max `{cpu_max}` at `{}`",
                    row.path
                ))
            })?;
            if quota_str != "max" {
                let quota: u64 = quota_str.parse().map_err(|e| {
                    XtaskError::IntegrityOrTool(format!(
                        "invalid cgroup cpu.max quota `{quota_str}`: {e}"
                    ))
                })?;
                let period: u64 = period_str.parse().map_err(|e| {
                    XtaskError::IntegrityOrTool(format!(
                        "invalid cgroup cpu.max period `{period_str}`: {e}"
                    ))
                })?;
                if period == 0 {
                    return Err(XtaskError::IntegrityOrTool(
                        "invalid cgroup cpu.max period 0".to_string(),
                    ));
                }
                cpu = cpu.min(quota as f64 / period as f64);
            }
        }
    }

    let available = headroom.into_iter().min().unwrap_or(0);
    let effective_limit = limits.iter().copied().min();
    let mut failures = Vec::new();

    if cpu < MIN_EFFECTIVE_CPUS {
        failures.push("requires at least 2 effective CPUs".to_string());
    }

    match scope {
        ResourceScope::Host => {
            if available < PROOF_MEMORY_BYTES + HOST_RESERVE_BYTES {
                failures.push(
                    "requires 12 GiB available memory plus 1 GiB host reserve".to_string(),
                );
            }
            match disk_free {
                Some(free) if free >= min_disk_bytes => {}
                _ => {
                    let gib = min_disk_bytes / GIB;
                    failures.push(format!(
                        "requires {gib} GiB free on the container storage filesystem"
                    ));
                }
            }
        }
        ResourceScope::Container => match effective_limit {
            Some(limit) if limit >= PROOF_MEMORY_BYTES => {}
            _ => failures.push(
                "requires an explicit effective cgroup memory limit of at least 12 GiB"
                    .to_string(),
            ),
        },
    }

    Ok(ResourceEvaluation {
        effective_available_bytes: available,
        effective_memory_limit_bytes: effective_limit,
        effective_cpus: cpu,
        failures,
    })
}

/// Query effective CPU affinity count for the current process on Linux.
#[cfg(target_os = "linux")]
pub fn cpu_affinity_count() -> Result<usize, XtaskError> {
    let mut set: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut set) };
    if rc != 0 {
        return Err(XtaskError::IntegrityOrTool(format!(
            "sched_getaffinity failed: {}",
            std::io::Error::last_os_error()
        )));
    }
    let count = unsafe { libc::CPU_COUNT(&set) };
    if count <= 0 {
        return Err(XtaskError::IntegrityOrTool(
            "sched_getaffinity returned 0 CPUs".to_string(),
        ));
    }
    Ok(count as usize)
}

#[cfg(not(target_os = "linux"))]
pub fn cpu_affinity_count() -> Result<usize, XtaskError> {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .map_err(|e| XtaskError::IntegrityOrTool(format!("failed to query CPU count: {e}")))
}

/// Query filesystem available and total bytes using `libc::statvfs`.
#[cfg(unix)]
pub fn statvfs_bytes(directory: &Path) -> Result<(u64, u64), XtaskError> {
    let c_path = CString::new(directory.as_os_str().as_encoded_bytes()).map_err(|_| {
        XtaskError::IntegrityOrTool(format!(
            "directory `{}` contains embedded NUL byte",
            directory.display()
        ))
    })?;
    let mut stat: libc::statvfs = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::statvfs(c_path.as_ptr(), &mut stat) };
    if rc != 0 {
        return Err(XtaskError::IntegrityOrTool(format!(
            "statvfs failed for `{}`: {}",
            directory.display(),
            std::io::Error::last_os_error()
        )));
    }
    let block_size = if stat.f_frsize > 0 {
        stat.f_frsize as u64
    } else {
        stat.f_bsize as u64
    };
    if block_size == 0 {
        return Err(XtaskError::IntegrityOrTool(format!(
            "statvfs returned zero block size for `{}`",
            directory.display()
        )));
    }
    let free = (stat.f_bavail as u64).saturating_mul(block_size);
    let total = (stat.f_blocks as u64).saturating_mul(block_size);
    Ok((free, total))
}

/// Validate a container storage directory string reported by `docker info` or `podman info`,
/// rejecting NUL bytes, control characters, relative paths, `..` traversal components,
/// and symlinked paths/ancestors.
pub fn validate_probed_storage_dir(raw: &str, detector: &str) -> Result<PathBuf, XtaskError> {
    if raw.is_empty() || raw.contains('\0') || raw.chars().any(char::is_control) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{detector}: reported empty or control-character storage path"
        )));
    }
    let dir = PathBuf::from(raw);
    if !dir.is_absolute() {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{detector}: reported non-absolute storage path `{raw}`"
        )));
    }
    if dir.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(XtaskError::IntegrityOrTool(format!(
            "{detector}: reported storage path `{raw}` containing forbidden `..` component"
        )));
    }
    validate_existing_dir(&dir, detector)
}

/// Detect the container storage root directory on the host, supporting both
/// Docker (`DockerRootDir`) and Podman (`Store.GraphRoot`).
fn detect_container_storage_root(override_path: Option<&Path>) -> Result<(PathBuf, String), XtaskError> {
    if let Some(explicit) = override_path {
        if !explicit.is_absolute() {
            return Err(XtaskError::IntegrityOrTool(format!(
                "--disk-path `{}` must be an absolute directory path",
                explicit.display()
            )));
        }
        let dir = validate_existing_dir(explicit, "disk path")?;
        return Ok((dir, "explicit".to_string()));
    }

    let probes: &[(&str, &[&str], &str)] = &[
        ("docker", &["info", "--format", "{{.DockerRootDir}}"], "docker-root-dir"),
        ("docker", &["info", "--format", "{{.Store.GraphRoot}}"], "docker-podman-graph-root"),
        ("podman", &["info", "--format", "{{.Store.GraphRoot}}"], "podman-graph-root"),
    ];

    let mut errors = Vec::new();
    for (bin, args, detector) in probes {
        let owned_args: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
        match run_command_measured(bin, &owned_args, None, &[], None) {
            Ok(cap) if cap.exit_code == 0 => {
                let raw = cap.stdout.trim();
                match validate_probed_storage_dir(raw, detector) {
                    Ok(dir) => return Ok((dir, (*detector).to_string())),
                    Err(e) => errors.push(e.to_string()),
                }
            }
            Ok(cap) => {
                errors.push(format!(
                    "{detector}: exit {} ({})",
                    cap.exit_code,
                    cap.stderr.trim()
                ));
            }
            Err(e) => {
                errors.push(format!("{detector}: {e}"));
            }
        }
    }

    Err(XtaskError::IntegrityOrTool(format!(
        "failed to detect container storage root via docker/podman ({})",
        errors.join("; ")
    )))
}

/// Inspect actual Linux host/container resources and construct a receipt.
pub fn inspect_resources(
    scope: ResourceScope,
    disk_path_override: Option<&Path>,
    min_disk_gib: u64,
) -> Result<ResourceReport, XtaskError> {
    if min_disk_gib == 0 {
        return Err(XtaskError::IntegrityOrTool(
            "--min-disk-gib must be >= 1".to_string(),
        ));
    }
    let min_disk_bytes = min_disk_gib.checked_mul(GIB).ok_or_else(|| {
        XtaskError::IntegrityOrTool(format!("--min-disk-gib `{min_disk_gib}` overflows bytes"))
    })?;

    let meminfo_text = fs::read_to_string("/proc/meminfo").map_err(|e| {
        XtaskError::IntegrityOrTool(format!("failed to read /proc/meminfo: {e}"))
    })?;
    let host_memory = parse_meminfo(&meminfo_text)?;
    let mem_available = *host_memory.get("MemAvailable").ok_or_else(|| {
        XtaskError::IntegrityOrTool("/proc/meminfo missing MemAvailable".to_string())
    })?;

    let kernel_release = fs::read_to_string("/proc/sys/kernel/osrelease")
        .map(|s| s.trim().to_string())
        .map_err(|e| {
            XtaskError::IntegrityOrTool(format!(
                "failed to read /proc/sys/kernel/osrelease: {e}"
            ))
        })?;

    let affinity = cpu_affinity_count()?;
    let groups = cgroup_snapshot("self")?;

    let disk = if scope == ResourceScope::Host {
        let (dir, detector) = detect_container_storage_root(disk_path_override)?;
        let (free_bytes, total_bytes) = statvfs_bytes(&dir)?;
        Some(DiskObservation {
            directory: dir.display().to_string(),
            free_bytes,
            total_bytes,
            detector,
        })
    } else {
        None
    };

    let eval = evaluate_resources_with_min_disk(
        mem_available,
        affinity,
        &groups,
        scope,
        disk.as_ref().map(|d| d.free_bytes),
        min_disk_bytes,
    )?;

    let status = if eval.failures.is_empty() {
        "passed".to_string()
    } else {
        "failed".to_string()
    };

    Ok(ResourceReport {
        schema_version: 1,
        kind: "proof-resource-preflight".to_string(),
        scope,
        observed_at: Utc::now().to_rfc3339(),
        status,
        kernel_release: Some(kernel_release),
        host_memory: Some(host_memory),
        cgroups: Some(groups),
        disk,
        min_disk_bytes: (scope == ResourceScope::Host).then_some(min_disk_bytes),
        effective_available_bytes: Some(eval.effective_available_bytes),
        effective_memory_limit_bytes: Some(eval.effective_memory_limit_bytes),
        effective_cpus: Some(eval.effective_cpus),
        failures: eval.failures,
        diagnostic: None,
        limits: vec![
            "preflight estimates do not guarantee future resource availability or proof completion"
                .to_string(),
            "resource preflight is not a source-linked or executable proof verdict".to_string(),
        ],
    })
}

pub fn run<W1: Write, W2: Write>(
    args: &ProofResourcesArgs,
    out: &mut W1,
    err: &mut W2,
) -> Result<(), XtaskError> {
    // Reject symlinks and traversal BEFORE doing any work or writing anything.
    validate_output_file_path(&args.output, "output path")?;

    match inspect_resources(args.scope, args.disk_path.as_deref(), args.min_disk_gib) {
        Ok(report) => {
            atomic_write_json(&args.output, &report).map_err(|e| {
                XtaskError::IntegrityOrTool(format!(
                    "failed to write preflight receipt `{}`: {e}",
                    args.output.display()
                ))
            })?;
            let rendered = to_pretty_canonical_json_string(&report)
                .map_err(|e| XtaskError::IntegrityOrTool(format!("JSON serialization failed: {e}")))?;
            if report.status == "passed" {
                let _ = write!(out, "{rendered}");
                Ok(())
            } else {
                let _ = write!(err, "{rendered}");
                Err(XtaskError::CheckFailed(format!(
                    "proof resource preflight ({}) failed: {}",
                    args.scope.as_str(),
                    report.failures.join("; ")
                )))
            }
        }
        Err(error) => {
            let report = ResourceReport {
                schema_version: 1,
                kind: "proof-resource-preflight".to_string(),
                scope: args.scope,
                observed_at: Utc::now().to_rfc3339(),
                status: "tool-error".to_string(),
                kernel_release: None,
                host_memory: None,
                cgroups: None,
                disk: None,
                min_disk_bytes: None,
                effective_available_bytes: None,
                effective_memory_limit_bytes: None,
                effective_cpus: None,
                failures: Vec::new(),
                diagnostic: Some(error.to_string()),
                limits: vec![
                    "preflight failed with a tool or integrity error; no resource availability is established"
                        .to_string(),
                ],
            };
            let _ = atomic_write_json(&args.output, &report);
            Err(XtaskError::IntegrityOrTool(error.to_string()))
        }
    }
}
