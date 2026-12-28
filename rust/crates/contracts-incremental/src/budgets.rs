//! Measured incremental verification telemetry and fail-closed budget evaluation.

use contracts_schema::BudgetsConfig;
use serde::{Deserialize, Serialize};

use crate::error::IncrementalError;

/// Schema version for budget evaluation reports.
pub const BUDGET_SCHEMA_VERSION: u32 = 1;

/// Kind identifier for budget evaluation reports.
pub const BUDGET_REPORT_KIND: &str = "contracts-incremental-budget-evaluation";

/// Measure peak resident set size across self and waited children in KiB.
pub fn peak_rss_kib() -> u64 {
    #[cfg(unix)]
    {
        let mut self_usage: libc::rusage = unsafe { std::mem::zeroed() };
        let mut child_usage: libc::rusage = unsafe { std::mem::zeroed() };
        let self_ok = unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut self_usage) } == 0;
        let child_ok = unsafe { libc::getrusage(libc::RUSAGE_CHILDREN, &mut child_usage) } == 0;
        let self_val = if self_ok && self_usage.ru_maxrss > 0 {
            self_usage.ru_maxrss as u64
        } else {
            0
        };
        let child_val = if child_ok && child_usage.ru_maxrss > 0 {
            child_usage.ru_maxrss as u64
        } else {
            0
        };
        let raw_max = self_val.max(child_val);
        #[cfg(target_os = "macos")]
        {
            raw_max / 1024
        }
        #[cfg(not(target_os = "macos"))]
        {
            raw_max
        }
    }
    #[cfg(not(unix))]
    {
        0
    }
}

/// Configurable CI thresholds for cold, warm, and incremental verification phases.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetThresholds {
    pub max_cold_elapsed_ms: f64,
    pub max_warm_elapsed_ms: f64,
    pub max_incremental_elapsed_ms: f64,
    pub max_peak_memory_kib: u64,
    pub min_warm_cache_hit_rate: f64,
    pub min_incremental_cache_hit_rate: f64,
    pub max_incremental_reverified_ratio: f64,
}

impl Default for BudgetThresholds {
    fn default() -> Self {
        Self {
            max_cold_elapsed_ms: 15_000.0,
            max_warm_elapsed_ms: 5_000.0,
            max_incremental_elapsed_ms: 8_000.0,
            max_peak_memory_kib: 1_500_000,
            min_warm_cache_hit_rate: 0.95,
            min_incremental_cache_hit_rate: 0.50,
            max_incremental_reverified_ratio: 0.50,
        }
    }
}

impl BudgetThresholds {
    /// Merge overrides from `contracts.toml` `[budgets]` and validate fail-closed.
    pub fn from_config(cfg: &BudgetsConfig) -> Result<Self, IncrementalError> {
        let mut out = Self::default();
        if let Some(ms) = cfg.max_cold_elapsed_ms {
            out.max_cold_elapsed_ms = ms as f64;
        }
        if let Some(ms) = cfg.max_warm_elapsed_ms {
            out.max_warm_elapsed_ms = ms as f64;
            out.max_incremental_elapsed_ms = ms as f64;
        }
        if let Some(kib) = cfg.max_peak_memory_kib {
            out.max_peak_memory_kib = kib;
        }
        if let Some(rate) = cfg.min_warm_cache_hit_rate {
            out.min_warm_cache_hit_rate = rate;
        }
        if let Some(ratio) = cfg.max_incremental_reverified_ratio {
            out.max_incremental_reverified_ratio = ratio;
        }
        out.validate()?;
        Ok(out)
    }

    /// Fail-closed validation rejecting `NaN`/`inf`, negative caps, `< 1` memory cap,
    /// and ratios outside `[0.0, 1.0]`.
    pub fn validate(&self) -> Result<(), IncrementalError> {
        for (name, val) in [
            ("max_cold_elapsed_ms", self.max_cold_elapsed_ms),
            ("max_warm_elapsed_ms", self.max_warm_elapsed_ms),
            (
                "max_incremental_elapsed_ms",
                self.max_incremental_elapsed_ms,
            ),
        ] {
            if !val.is_finite() || val < 0.0 {
                return Err(IncrementalError::Validation(format!(
                    "threshold `{name}` must be a finite non-negative number (got {val})"
                )));
            }
        }
        if self.max_peak_memory_kib < 1 {
            return Err(IncrementalError::Validation(format!(
                "threshold `max_peak_memory_kib` must be >= 1 (got {})",
                self.max_peak_memory_kib
            )));
        }
        for (name, val) in [
            ("min_warm_cache_hit_rate", self.min_warm_cache_hit_rate),
            (
                "min_incremental_cache_hit_rate",
                self.min_incremental_cache_hit_rate,
            ),
            (
                "max_incremental_reverified_ratio",
                self.max_incremental_reverified_ratio,
            ),
        ] {
            if !val.is_finite() || !(0.0..=1.0).contains(&val) {
                return Err(IncrementalError::Validation(format!(
                    "threshold `{name}` must be a finite ratio within [0.0, 1.0] (got {val})"
                )));
            }
        }
        Ok(())
    }
}

/// Measured telemetry for a single verification phase (`cold`, `warm`, or `incremental`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PhaseTelemetry {
    pub elapsed_ms: f64,
    pub peak_memory_kib: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub reverified_targets: u64,
    pub hit_rate: f64,
    pub reverified_ratio: f64,
    #[serde(default)]
    pub broadened_to_full: bool,
}

impl PhaseTelemetry {
    /// Construct validated phase telemetry from measured counters.
    pub fn from_measured(
        elapsed_ms: f64,
        peak_memory_kib: u64,
        cache_hits: u64,
        cache_misses: u64,
        broadened_to_full: bool,
    ) -> Result<Self, IncrementalError> {
        if !elapsed_ms.is_finite() || elapsed_ms < 0.0 {
            return Err(IncrementalError::Validation(format!(
                "elapsed_ms must be finite and non-negative (got {elapsed_ms})"
            )));
        }
        let total = cache_hits.checked_add(cache_misses).ok_or_else(|| {
            IncrementalError::Validation("cache_hits + cache_misses overflowed u64".to_string())
        })?;
        let hit_rate = if total > 0 {
            ((cache_hits as f64 / total as f64) * 1_000_000.0).round() / 1_000_000.0
        } else {
            0.0
        };
        let reverified_ratio = if total > 0 {
            ((cache_misses as f64 / total as f64) * 1_000_000.0).round() / 1_000_000.0
        } else {
            1.0
        };
        let elapsed_rounded = (elapsed_ms * 1000.0).round() / 1000.0;
        Ok(Self {
            elapsed_ms: elapsed_rounded,
            peak_memory_kib,
            cache_hits,
            cache_misses,
            reverified_targets: cache_misses,
            hit_rate,
            reverified_ratio,
            broadened_to_full,
        })
    }

    /// Validate telemetry invariants fail-closed.
    pub fn validate(&self, phase: &str) -> Result<(), IncrementalError> {
        if !self.elapsed_ms.is_finite() || self.elapsed_ms < 0.0 {
            return Err(IncrementalError::Validation(format!(
                "{phase}.elapsed_ms must be finite and non-negative (got {})",
                self.elapsed_ms
            )));
        }
        if !self.hit_rate.is_finite() || !(0.0..=1.0).contains(&self.hit_rate) {
            return Err(IncrementalError::Validation(format!(
                "{phase}.hit_rate must be finite and within [0.0, 1.0] (got {})",
                self.hit_rate
            )));
        }
        if !self.reverified_ratio.is_finite() || !(0.0..=1.0).contains(&self.reverified_ratio) {
            return Err(IncrementalError::Validation(format!(
                "{phase}.reverified_ratio must be finite and within [0.0, 1.0] (got {})",
                self.reverified_ratio
            )));
        }
        Ok(())
    }
}

/// Single budget check evaluation record.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetCheckItem {
    pub phase: String,
    pub metric: String,
    pub observed: String,
    pub limit: String,
    pub passed: bool,
    pub reason: String,
}

/// Summary metrics extracted across evaluated phases.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetSummary {
    pub cold_elapsed_ms: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub warm_elapsed_ms: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub incremental_elapsed_ms: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub warm_cache_hit_rate: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub incremental_cache_hit_rate: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub incremental_reverified_ratio: Option<f64>,
}

/// Complete fail-closed budget evaluation result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BudgetEvaluation {
    pub schema_version: u32,
    pub kind: String,
    pub status: String,
    pub passed: bool,
    pub thresholds: BudgetThresholds,
    pub summary: BudgetSummary,
    pub checks: Vec<BudgetCheckItem>,
    pub violations: Vec<String>,
}

#[derive(Default)]
struct BudgetAccumulator {
    checks: Vec<BudgetCheckItem>,
    violations: Vec<String>,
}

impl BudgetAccumulator {
    fn record(
        &mut self,
        phase: &str,
        metric: &str,
        observed: String,
        limit: String,
        passed: bool,
        reason: &str,
    ) {
        if !passed {
            self.violations.push(format!(
                "{phase}.{metric}: {reason} (observed={observed}, limit={limit})"
            ));
        }
        self.checks.push(BudgetCheckItem {
            phase: phase.to_string(),
            metric: metric.to_string(),
            observed,
            limit,
            passed,
            reason: reason.to_string(),
        });
    }

    fn check_common(
        &mut self,
        phase: &str,
        m: &PhaseTelemetry,
        max_elapsed: f64,
        max_peak_memory_kib: u64,
    ) -> Result<(u64, u64, f64), IncrementalError> {
        let total = m.cache_hits.checked_add(m.cache_misses).ok_or_else(|| {
            IncrementalError::Validation(format!(
                "{phase}: cache_hits + cache_misses overflowed u64"
            ))
        })?;
        if m.reverified_targets != m.cache_misses {
            self.record(
                phase,
                "reverified_matches_misses",
                m.reverified_targets.to_string(),
                m.cache_misses.to_string(),
                false,
                "reverified_targets telemetry inconsistent with cache_misses",
            );
        }
        let elapsed_ok = m.elapsed_ms <= max_elapsed;
        self.record(
            phase,
            "elapsed_ms",
            format!("{:.3}", m.elapsed_ms),
            format!("{max_elapsed:.3}"),
            elapsed_ok,
            if elapsed_ok {
                "within wall-clock budget"
            } else {
                "exceeded wall-clock budget"
            },
        );
        let mem_ok = m.peak_memory_kib <= max_peak_memory_kib;
        self.record(
            phase,
            "peak_memory_kib",
            m.peak_memory_kib.to_string(),
            max_peak_memory_kib.to_string(),
            mem_ok,
            if mem_ok {
                "within memory budget"
            } else {
                "exceeded peak memory budget"
            },
        );
        let computed_hit_rate = if total > 0 {
            ((m.cache_hits as f64 / total as f64) * 1_000_000.0).round() / 1_000_000.0
        } else {
            0.0
        };
        Ok((m.cache_hits, m.cache_misses, computed_hit_rate))
    }
}

/// Evaluate cold, optional warm, and optional incremental telemetry against `thresholds`.
///
/// Fails closed on invalid thresholds, invalid/inconsistent telemetry, or any budget breach.
pub fn evaluate_budgets(
    cold: &PhaseTelemetry,
    warm: Option<&PhaseTelemetry>,
    incremental: Option<&PhaseTelemetry>,
    thresholds: &BudgetThresholds,
) -> Result<BudgetEvaluation, IncrementalError> {
    thresholds.validate()?;
    cold.validate("cold")?;
    if let Some(w) = warm {
        w.validate("warm")?;
    }
    if let Some(inc) = incremental {
        inc.validate("incremental")?;
    }

    let mut acc = BudgetAccumulator::default();

    // 1. Cold baseline
    let (cold_hits, cold_misses, _) = acc.check_common(
        "cold",
        cold,
        thresholds.max_cold_elapsed_ms,
        thresholds.max_peak_memory_kib,
    )?;
    let baseline_ok = cold_misses >= 1 && cold_hits == 0;
    acc.record(
        "cold",
        "baseline_exercised",
        format!("misses={cold_misses},hits={cold_hits}"),
        "misses>=1,hits==0".to_string(),
        baseline_ok,
        if baseline_ok {
            "cold clean pass verified targets without prior cache"
        } else {
            "cold baseline must verify >=1 target with 0 prior cache hits"
        },
    );

    // 2. Optional warm pass
    let mut warm_hit_rate = None;
    if let Some(w) = warm {
        let (w_hits, w_misses, w_rate) = acc.check_common(
            "warm",
            w,
            thresholds.max_warm_elapsed_ms,
            thresholds.max_peak_memory_kib,
        )?;
        let total_w = w_hits.checked_add(w_misses).ok_or_else(|| {
            IncrementalError::Validation("warm: cache_hits + cache_misses overflowed u64".to_string())
        })?;
        warm_hit_rate = Some(w_rate);
        let ok = total_w > 0 && w_rate >= thresholds.min_warm_cache_hit_rate;
        acc.record(
            "warm",
            "cache_hit_rate",
            format!("{w_rate:.6}"),
            format!("{:.6}", thresholds.min_warm_cache_hit_rate),
            ok,
            if ok {
                "warm no-change cache reuse meets budget"
            } else {
                "warm cache hit rate regressed below budget"
            },
        );
    }

    // 3. Optional incremental pass
    let mut inc_hit_rate = None;
    let mut inc_rev_ratio = None;
    if let Some(inc) = incremental {
        let (i_hits, i_misses, i_rate) = acc.check_common(
            "incremental",
            inc,
            thresholds.max_incremental_elapsed_ms,
            thresholds.max_peak_memory_kib,
        )?;
        let total_inc = i_hits.checked_add(i_misses).ok_or_else(|| {
            IncrementalError::Validation(
                "incremental: cache_hits + cache_misses overflowed u64".to_string(),
            )
        })?;
        let rev_ratio = if total_inc > 0 {
            ((i_misses as f64 / total_inc as f64) * 1_000_000.0).round() / 1_000_000.0
        } else {
            1.0
        };
        inc_hit_rate = Some(i_rate);
        inc_rev_ratio = Some(rev_ratio);

        let ok_hit = total_inc > 0 && i_rate >= thresholds.min_incremental_cache_hit_rate;
        acc.record(
            "incremental",
            "cache_hit_rate",
            format!("{i_rate:.6}"),
            format!("{:.6}", thresholds.min_incremental_cache_hit_rate),
            ok_hit,
            if ok_hit {
                "incremental cache reuse meets budget"
            } else if inc.broadened_to_full {
                "incremental cache hit rate regressed (broadened to full profile)"
            } else {
                "incremental cache hit rate regressed below budget"
            },
        );

        let ok_rev = total_inc > 0 && rev_ratio <= thresholds.max_incremental_reverified_ratio;
        acc.record(
            "incremental",
            "reverified_ratio",
            format!("{rev_ratio:.6}"),
            format!("{:.6}", thresholds.max_incremental_reverified_ratio),
            ok_rev,
            if ok_rev {
                "incremental re-verification scope within budget"
            } else {
                "incremental re-verified target ratio exceeded budget"
            },
        );
    }

    let checks = acc.checks;
    let violations = acc.violations;

    let passed = violations.is_empty();
    Ok(BudgetEvaluation {
        schema_version: BUDGET_SCHEMA_VERSION,
        kind: BUDGET_REPORT_KIND.to_string(),
        status: if passed { "passed" } else { "failed" }.to_string(),
        passed,
        thresholds: thresholds.clone(),
        summary: BudgetSummary {
            cold_elapsed_ms: cold.elapsed_ms,
            warm_elapsed_ms: warm.map(|w| w.elapsed_ms),
            incremental_elapsed_ms: incremental.map(|i| i.elapsed_ms),
            warm_cache_hit_rate: warm_hit_rate,
            incremental_cache_hit_rate: inc_hit_rate,
            incremental_reverified_ratio: inc_rev_ratio,
        },
        checks,
        violations,
    })
}

/// Evaluate an incremental-only pass (e.g., when only an incremental bundle with warm hits
/// is supplied) without fabricating a synthetic cold pass.
pub fn evaluate_incremental_only_budget(
    incremental: &PhaseTelemetry,
    thresholds: &BudgetThresholds,
) -> Result<BudgetEvaluation, IncrementalError> {
    thresholds.validate()?;
    incremental.validate("incremental")?;

    let mut acc = BudgetAccumulator::default();
    let (i_hits, i_misses, i_rate) = acc.check_common(
        "incremental",
        incremental,
        thresholds.max_incremental_elapsed_ms,
        thresholds.max_peak_memory_kib,
    )?;
    let total_inc = i_hits.checked_add(i_misses).ok_or_else(|| {
        IncrementalError::Validation(
            "incremental: cache_hits + cache_misses overflowed u64".to_string(),
        )
    })?;
    let rev_ratio = if total_inc > 0 {
        ((i_misses as f64 / total_inc as f64) * 1_000_000.0).round() / 1_000_000.0
    } else {
        1.0
    };

    let ok_hit = total_inc > 0 && i_rate >= thresholds.min_incremental_cache_hit_rate;
    acc.record(
        "incremental",
        "cache_hit_rate",
        format!("{i_rate:.6}"),
        format!("{:.6}", thresholds.min_incremental_cache_hit_rate),
        ok_hit,
        if ok_hit {
            "incremental cache reuse meets budget"
        } else if incremental.broadened_to_full {
            "incremental cache hit rate regressed (broadened to full profile)"
        } else {
            "incremental cache hit rate regressed below budget"
        },
    );

    let ok_rev = total_inc > 0 && rev_ratio <= thresholds.max_incremental_reverified_ratio;
    acc.record(
        "incremental",
        "reverified_ratio",
        format!("{rev_ratio:.6}"),
        format!("{:.6}", thresholds.max_incremental_reverified_ratio),
        ok_rev,
        if ok_rev {
            "incremental re-verification scope within budget"
        } else {
            "incremental re-verified target ratio exceeded budget"
        },
    );

    let passed = acc.violations.is_empty();
    Ok(BudgetEvaluation {
        schema_version: BUDGET_SCHEMA_VERSION,
        kind: BUDGET_REPORT_KIND.to_string(),
        status: if passed { "passed" } else { "failed" }.to_string(),
        passed,
        thresholds: thresholds.clone(),
        summary: BudgetSummary {
            cold_elapsed_ms: 0.0,
            warm_elapsed_ms: None,
            incremental_elapsed_ms: Some(incremental.elapsed_ms),
            warm_cache_hit_rate: None,
            incremental_cache_hit_rate: Some(i_rate),
            incremental_reverified_ratio: Some(rev_ratio),
        },
        checks: acc.checks,
        violations: acc.violations,
    })
}
