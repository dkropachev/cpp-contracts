//! Share compiler output only within a single build. Each caller still
//! preprocesses, selects the declaration and checks its own linked image.
use super::Result;
use std::{
    collections::VecDeque,
    path::PathBuf,
    sync::{Arc, Mutex, OnceLock},
};

pub(super) struct Unit {
    pub layout: String,
    pub ir: String,
    pub files: tempfile::TempDir,
}

impl Unit {
    pub fn object(&self) -> PathBuf {
        self.files.path().join("unit.o")
    }

    fn bytes(&self) -> u64 {
        // Include the disk copy of the object in the retention limit.
        let object = self.object().metadata().map_or(u64::MAX, |v| v.len());
        object.saturating_add((self.layout.capacity() + self.ir.capacity()) as u64)
    }
}

type Slot = Arc<OnceLock<std::result::Result<Arc<Unit>, String>>>;

#[derive(Default)]
pub(super) struct Cache {
    recent: Mutex<VecDeque<(String, Slot)>>,
}

impl Cache {
    pub fn get(&self, key: String, compile: impl FnOnce() -> Result<Unit>) -> Result<Arc<Unit>> {
        // Never hold the queue lock while waiting on Clang or another worker.
        let slot = {
            let mut queue = self.recent.lock().map_err(|_| "compiler cache poisoned")?;
            let slot = queue
                .iter()
                .position(|(k, _)| *k == key)
                .and_then(|at| queue.remove(at))
                .map(|(_, slot)| slot)
                .unwrap_or_default();
            queue.push_front((key, slot.clone()));
            queue.truncate(16);
            slot
        };
        let unit = slot
            .get_or_init(|| compile().map(Arc::new).map_err(|e| e.to_string()))
            .clone()?;
        // Workers keep their own references. Eviction can only cause a new
        // compilation, even when the oldest entry is still being built.
        let mut queue = self.recent.lock().map_err(|_| "compiler cache poisoned")?;
        let mut remaining = 512 * 1024 * 1024u64;
        queue.retain(|(_, s)| match s.get() {
            Some(Ok(u)) => match remaining.checked_sub(u.bytes()) {
                Some(left) => {
                    remaining = left;
                    true
                }
                None => false,
            },
            Some(Err(_)) => false,
            None => true,
        });
        Ok(unit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    fn fixture() -> Result<Unit> {
        let files = tempfile::tempdir()?;
        std::fs::write(files.path().join("unit.o"), b"test")?;
        Ok(Unit {
            layout: String::new(),
            ir: String::new(),
            files,
        })
    }

    #[test]
    fn identical_parallel_inputs_compile_once_and_errors_never_supply_outputs() {
        let cache = Cache::default();
        let count = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..6 {
                scope.spawn(|| {
                    let u = cache
                        .get("one".into(), || {
                            count.fetch_add(1, SeqCst);
                            fixture()
                        })
                        .unwrap();
                    assert_eq!(std::fs::read(u.object()).unwrap(), b"test");
                });
            }
        });
        assert_eq!(count.load(SeqCst), 1);
        assert!(cache
            .get("different".into(), || Err("rejected".into()))
            .is_err());
        let other = cache.get("two".into(), fixture).unwrap();
        assert_ne!(
            other.object(),
            cache.get("one".into(), || panic!()).unwrap().object()
        );
    }

    #[test]
    fn eviction_cannot_invalidate_active_readers_or_cross_builds() {
        let cache = Cache::default();
        let first = cache.get("0".into(), fixture).unwrap();
        for i in 1..=16 {
            cache.get(i.to_string(), fixture).unwrap();
        }
        assert_ne!(
            first.object(),
            cache.get("0".into(), fixture).unwrap().object()
        );
        assert_ne!(
            first.object(),
            Cache::default().get("0".into(), fixture).unwrap().object()
        );
        let path = first.object();
        assert!(path.exists());
        drop(first);
        assert!(!path.exists());
    }
}
