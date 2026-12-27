use std::sync::Arc;

pub fn consume<T>(one: T, two: T, early: bool) -> (Option<Arc<T>>, Option<Arc<T>>) {
    let mut v = Vec::with_capacity(1);
    let first = Arc::new(one);
    let weak = Arc::downgrade(&first);
    v.push(Arc::clone(&first));
    drop(first);
    v.push(Arc::new(two));
    let mut it = v.into_iter();
    let out = it.next();
    if early {
        drop(out);
        return (None, weak.upgrade());
    }
    (out, it.next())
}

pub fn empty<T>() -> Option<Arc<T>> {
    let v = Vec::new();
    v.into_iter().next()
}

pub fn borrow<T>(one: T) -> Option<Arc<T>> {
    let mut v = Vec::new();
    v.push(Arc::new(one));
    let r = &v[0];
    Some(Arc::clone(r))
}

pub async fn pause<T, F: std::future::Future<Output = ()>>(one: T, two: T, gate: F) {
    let mut v = Vec::new();
    v.push(Arc::new(one));
    v.push(Arc::new(two));
    let mut it = v.into_iter();
    drop(it.next());
    gate.await;
    drop(it);
}

pub fn upgrade<T>(one: T) -> Option<Arc<T>> {
    let mut v = Vec::new();
    let a = Arc::new(one);
    let w = Arc::downgrade(&a);
    v.push(a);
    w.upgrade()
}
