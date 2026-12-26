//! The caller supplies a fresh generation and serializes use of each winning handle.
use std::sync::atomic::{fence, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

pub enum Status {
    Free,
    Waiting,
    Ready,
    Abandoned,
}

pub struct Entry {
    pub generation: u64,
    pub status: Status,
}

pub struct Reservation {
    pub used: AtomicU64,
    pub published: OnceLock<()>,
    pub closed: OnceLock<()>,
    pub slot: Mutex<Entry>,
    pub neighbor: Mutex<Entry>,
    pub tracker: Mutex<bool>,
}

pub fn claim(r: &Reservation) -> bool {
    r.used.fetch_or(1, Ordering::Acquire) & 1 == 0
}

pub fn install(r: &Reservation, generation: u64) {
    r.published.get_or_init(|| ());
    let mut entry = r.slot.lock().unwrap();
    fence(Ordering::SeqCst);
    entry.generation = generation;
    entry.status = if r.closed.get().is_some() {
        Status::Ready
    } else {
        Status::Waiting
    };
}

pub fn scan(r: &Reservation) {
    r.closed.get_or_init(|| ());
    fence(Ordering::SeqCst);
    if r.published.get().is_some() {
        let mut entry = r.slot.lock().unwrap();
        if let Status::Waiting = entry.status {
            entry.status = Status::Ready;
        }
    }
}

// The return value tells the caller whether to clear the bit after unlock.
pub fn cancel(r: &Reservation) -> bool {
    let mut entry = r.slot.lock().unwrap();
    if let Status::Waiting = entry.status {
        entry.status = Status::Abandoned;
        *r.tracker.lock().unwrap() = true;
        false
    } else {
        entry.status = Status::Free;
        true
    }
}

pub fn complete(r: &Reservation, generation: u64) -> bool {
    let mut entry = r.slot.lock().unwrap();
    if entry.generation != generation {
        return false;
    }
    match entry.status {
        Status::Waiting => {
            entry.status = Status::Ready;
            false
        }
        Status::Abandoned => {
            *r.tracker.lock().unwrap() = false;
            entry.status = Status::Free;
            true
        }
        _ => false,
    }
}

pub fn take(r: &Reservation) -> bool {
    let mut entry = r.slot.lock().unwrap();
    if let Status::Ready = entry.status {
        entry.status = Status::Free;
        true
    } else {
        false
    }
}

pub fn release(r: &Reservation) {
    r.used.fetch_and(!1, Ordering::Release);
}
