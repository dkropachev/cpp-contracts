//! Compiler work can overlap. The backend owns one reusable Bazel workspace,
//! and snapshot identities depend on plan order, including scalar groups.
use super::{codegen, verify_in_plan, Checked, Request, Result};
use contracts_schema::strict_contained_path;
use std::{collections::VecDeque, path::Path};

#[derive(Default)]
pub(super) struct Cache {
    pub units: codegen::Cache,
    pub sidecars: Option<super::SidecarIndexCache>,
    pub databases: Option<super::CompileDbCache>,
}

impl Checked {
    pub fn build(
        root: &Path,
        requests: &[Request],
        work: &Path,
        cache: &Path,
        workers: usize,
    ) -> Result<Vec<Self>> {
        let root = root.canonicalize()?;
        let mut proofs = Vec::new();
        let inputs = Cache {
            sidecars: (requests.len() > 1).then(Default::default),
            databases: (requests.len() > 1).then(Default::default),
            ..Cache::default()
        };
        ordered(
            requests,
            workers,
            |request| {
                let spec = strict_contained_path(&root, &request.spec)?;
                let source = verify_in_plan(
                    &root,
                    &root.join("contracts.toml"),
                    &request.profile,
                    &spec,
                    &request.database,
                    &request.image,
                    &inputs,
                )?;
                if source.get("site_outcome").is_some() {
                    return Err(
                        "inline site evidence cannot discharge a whole implementation".into(),
                    );
                }
                Ok(source)
            },
            |request, source| {
                proofs.extend(Self::finish(&root, request, source, work, cache)?);
                Ok(())
            },
        )?;
        // All workers have joined. Release the compiler output and sidecars
        // before the next phase allocates its own ASTs and proof bundles.
        drop(inputs);
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        if !requests.is_empty() {
            // SAFETY: glibc takes no pointers and only returns unused pages.
            // This is a best-effort hint. It cannot reset the RSS high-water mark.
            unsafe { libc::malloc_trim(0) };
        }
        Ok(proofs)
    }
}

// Reserve one worker for the ordered stage. Keep only a bounded window
// in flight. On failure, join outstanding tasks before returning.
pub(super) fn ordered<T: Sync, V: Send>(
    items: &[T],
    workers: usize,
    prepare: impl Fn(&T) -> Result<V> + Sync,
    mut finish: impl FnMut(&T, V) -> Result<()>,
) -> Result<()> {
    if workers <= 1 || items.len() <= 1 {
        for item in items {
            finish(item, prepare(item)?)?;
        }
        return Ok(());
    }
    std::thread::scope(|scope| {
        let mut waiting = items.iter();
        let mut pending = VecDeque::new();
        let prepare = &prepare;
        let launch = |item| {
            std::thread::Builder::new().spawn_scoped(scope, move || {
                prepare(item).map_err(|error| error.to_string())
            })
        };
        for item in waiting.by_ref().take(workers - 1) {
            pending.push_back((item, launch(item)?));
        }
        while let Some((item, job)) = pending.pop_front() {
            let value = job.join().map_err(|_| "projection worker panicked")??;
            if let Some(next) = waiting.next() {
                pending.push_back((next, launch(next)?));
            }
            finish(item, value)?;
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    #[test]
    fn plan_order_survives_out_of_order_preparation() {
        let (send, recv) = std::sync::mpsc::channel();
        let recv = std::sync::Mutex::new(recv);
        let mut seen = Vec::new();
        ordered(
            &[0, 1, 2, 3, 4],
            3,
            |&i| {
                if i == 0 {
                    recv.lock()
                        .unwrap()
                        .recv_timeout(std::time::Duration::from_secs(10))?;
                } else if i == 1 {
                    send.send(())?;
                }
                Ok(i + 10)
            },
            |&i, result| {
                seen.push((i, result));
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(seen, [(0, 10), (1, 11), (2, 12), (3, 13), (4, 14)]);
    }

    #[test]
    fn preparation_and_backend_errors_do_not_publish_later_results() {
        for workers in [1, 2, 3] {
            for fail_prepare in [true, false] {
                let starts = AtomicUsize::new(0);
                let mut seen = Vec::new();
                let result = ordered(
                    &[0, 1, 2, 3, 4, 5],
                    workers,
                    |&i| {
                        starts.fetch_add(1, SeqCst);
                        if fail_prepare && i == 1 {
                            return Err("compile".into());
                        }
                        Ok(i)
                    },
                    |&i, v| {
                        assert_eq!(i, v);
                        if !fail_prepare && i == 1 {
                            return Err("build".into());
                        }
                        seen.push(i);
                        Ok(())
                    },
                );
                assert_eq!(
                    result.unwrap_err().to_string(),
                    if fail_prepare { "compile" } else { "build" }
                );
                assert_eq!(seen, [0]);
                assert!(starts.load(SeqCst) <= workers + 1);
            }
        }
    }
}
