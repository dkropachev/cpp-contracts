//! The alignment specializations are leaf functions.
use super::{patterns, Result};
use contracts_exec::linked::{check_pie, Body};
use serde_json::Value;

pub(super) fn check(data: &[u8], digest: &str, release: bool) -> Result<Value> {
    let bodies = patterns(release).map(|p| Body::leaf(p.symbol, &p.code));
    Ok(check_pie(data, digest, &bodies)?)
}
