use reservation::*;
use std::sync::atomic::Ordering::{Acquire, Release};
use std::thread;

fn empty() -> Reservation {
    let free = || {
        Entry {
            generation: 0,
            status: Status::Free,
        }
        .into()
    };
    Reservation {
        slot: free(),
        neighbor: free(),
        used: 0.into(),
        tracker: false.into(),
        published: Default::default(),
        closed: Default::default(),
    }
}

#[test]
fn concurrent_claim_and_shutdown() {
    let r = empty();
    thread::scope(|s| {
        let other = s.spawn(|| {
            r.used.fetch_or(2, Acquire);
            r.used.fetch_and(!2, Release);
        });
        let competing = s.spawn(|| claim(&r));
        s.spawn(|| scan(&r));
        let won = claim(&r);
        assert_ne!(won, competing.join().unwrap());
        install(&r, 1);
        other.join().unwrap();
    });
    assert!(take(&r));
    assert!(!take(&r));
    release(&r);
    assert_eq!(r.used.load(Acquire), 0);
}

#[test]
fn cancellation_and_reuse() {
    let r = empty();
    assert!(claim(&r));
    install(&r, 1);
    thread::scope(|s| {
        let completion = s.spawn(|| complete(&r, 1));
        assert_ne!(cancel(&r), completion.join().unwrap());
    });
    assert!(!*r.tracker.lock().unwrap());
    release(&r);

    assert!(claim(&r));
    install(&r, 2);
    assert!(!complete(&r, 1));
    assert!(!take(&r));
    assert!(!complete(&r, 2));
    assert!(take(&r));
    release(&r);
}
