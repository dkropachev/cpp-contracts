use collections::{borrow, consume, empty, pause, upgrade};
use std::cell::Cell;
use std::future::Future;
use std::rc::Rc;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

struct Token(Rc<Cell<u32>>);

impl Drop for Token {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn growth_order_and_early_return() {
    assert!(empty::<Token>().is_none());
    for early in [false, true] {
        let a = Rc::new(Cell::new(0));
        let b = Rc::new(Cell::new(0));
        let (head, tail) = consume(Token(a.clone()), Token(b.clone()), early);
        if early {
            assert!(head.is_none() && tail.is_none());
        } else {
            assert_eq!((a.get(), b.get()), (0, 0));
            assert!(Rc::ptr_eq(&head.unwrap().0, &a));
            assert_eq!((a.get(), b.get()), (1, 0));
            assert!(Rc::ptr_eq(&tail.unwrap().0, &b));
        }
        assert_eq!((a.get(), b.get()), (1, 1));
    }
}

#[test]
fn retained_handle_outlives_vector() {
    for f in [borrow::<Token>, upgrade::<Token>] {
        let drops = Rc::new(Cell::new(0));
        let result = f(Token(drops.clone())).unwrap();
        assert_eq!(Arc::strong_count(&result), 1);
        let weak = Arc::downgrade(&result);
        let other = weak.upgrade().unwrap();
        drop(result);
        assert_eq!(drops.get(), 0);
        drop(other);
        assert_eq!(drops.get(), 1);
        assert!(weak.upgrade().is_none());
    }
}

#[test]
fn cancel_and_resume_partial_iterator() {
    for cancel in [false, true] {
        let a = Rc::new(Cell::new(0));
        let b = Rc::new(Cell::new(0));
        let mut remaining = 2;
        let gate = std::future::poll_fn(move |_| {
            if remaining == 0 {
                Poll::Ready(())
            } else {
                remaining -= 1;
                Poll::Pending
            }
        });
        let mut cx = Context::from_waker(Waker::noop());
        let mut future = Box::pin(pause(Token(a.clone()), Token(b.clone()), gate));
        for _ in 0..2 {
            assert!(future.as_mut().poll(&mut cx).is_pending());
            assert_eq!((a.get(), b.get()), (1, 0));
        }
        if !cancel {
            assert!(future.as_mut().poll(&mut cx).is_ready());
            assert_eq!((a.get(), b.get()), (1, 1));
        }
        drop(future);
        assert_eq!((a.get(), b.get()), (1, 1));
    }
}
