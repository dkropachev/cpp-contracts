//! Contract selection, execution and verification for the Scylla Rust driver.

pub type Result<T> = std::result::Result<T, String>;

mod digest;
pub use digest::{canonical_digest, digest};
pub mod antt_suite;
pub mod assets;
pub mod benchmark;
pub mod cli;
pub mod domain;
pub mod feature_audit;
pub mod features;
pub mod gate;
pub mod inventory;
pub mod io;
pub mod matrix;
pub mod native;
pub mod ownership;
pub mod plan;
pub mod public;
pub mod replay;
pub mod runner;
pub mod runtime;
pub mod selection;
pub mod verify;
pub mod workspace_audit;
