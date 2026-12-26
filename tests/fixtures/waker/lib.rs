use std::future::Future;
use std::pin::Pin;
use std::sync::Mutex;
use std::task::{Context, Poll, Waker};

#[derive(Default)]
pub enum State {
    #[default]
    Free,
    Waiting(Option<Waker>),
    Ready(Result<String, String>),
}

pub struct Ticket<'a>(pub &'a Mutex<State>, pub String);

impl Ticket<'_> {
    pub fn check(&self, cx: &mut Context<'_>) -> Poll<Result<String, String>> {
        let mut guard = self.0.lock().unwrap();
        if let State::Waiting(saved) = &mut *guard {
            match saved {
                Some(old) => old.clone_from(cx.waker()),
                None => *saved = Some(cx.waker().clone()),
            }
            return Poll::Pending;
        }
        let State::Ready(value) = std::mem::take(&mut *guard) else {
            unreachable!();
        };
        Poll::Ready(value)
    }
}

pub struct Wait<'a>(pub Option<Ticket<'a>>);

impl Future for Wait<'_> {
    type Output = Result<String, String>;

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let ticket = self.0.take().expect("already finished");
        let result = ticket.check(cx);
        if result.is_pending() {
            self.0 = Some(ticket);
        } else {
            drop(ticket);
        }
        result
    }
}

pub async fn run(wait: Wait<'_>) -> Result<String, String> {
    wait.await
}

pub fn resolve(slot: &Mutex<State>, value: String) -> bool {
    let mut guard = slot.lock().unwrap();
    match std::mem::take(&mut *guard) {
        State::Waiting(saved) => {
            *guard = State::Ready(Ok(value));
            drop(guard);
            if let Some(w) = saved {
                w.wake();
            }
            true
        }
        old => {
            *guard = old;
            false
        }
    }
}

pub fn shutdown(slot: &Mutex<State>, error: &String) {
    let mut guard = slot.lock().unwrap();
    if let State::Waiting(saved) = &mut *guard {
        let waker = saved.take();
        *guard = State::Ready(Err(error.clone()));
        drop(guard);
        if let Some(w) = waker {
            w.wake();
        }
    }
}
