//! Finite projection of single-resource owners. The alphabet distinguishes
//! null, equal and unequal resources, plus aliasing of the owner objects.
//! Effects are requests to acquire/release a particular resource. The
//! provider must separately prove what these requests do to its counter.
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Rule {
    Preserve,
    Empty,
    Acquire,
    TryAcquire,
    Copy,
    Move,
    Detach,
    Release,
    CopyAssign,
    MoveAssign,
}

/// Lowered effects on the destination, peer and result. A second effect of
/// the same polarity traps instead of overwriting a previous observation.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Action {
    Clear,
    Save,
    LeaveSaved,
    CopyPeer,
    ClearPeer,
    Retain,
    Enter,
    ThrowIfClosed,
    IfOpen,
    IfDifferent,
    UnlessSelf,
}

// Cells 8..15 hold destination, peer, self-alias, closed, detached result,
// debit, credit and exception. Source adapters only choose typed operations.
pub fn lower(actions: &[Action]) -> String {
    let mut tail = String::from("skip");
    for action in actions.iter().rev() {
        let command = match action {
            Action::Clear => "write (literal 8) (literal 0)",
            Action::Save => "write (literal 12) (cell (literal 8))",
            Action::LeaveSaved => "branch (cell (literal 12)) (sequence (require (negate (cell (literal 13)))) (sequence (write (literal 13) (cell (literal 12))) (write (literal 12) (literal 0)))) skip",
            Action::CopyPeer => "write (literal 8) (cell (literal 9))",
            Action::ClearPeer => "write (literal 9) (literal 0)",
            Action::Retain => "branch (cell (literal 8)) (sequence (require (negate (cell (literal 14)))) (write (literal 14) (cell (literal 8)))) skip",
            Action::Enter => "sequence (require (negate (cell (literal 11)))) (sequence (require (negate (cell (literal 14)))) (sequence (write (literal 14) (literal 1)) (write (literal 8) (literal 1))))",
            Action::ThrowIfClosed => {
                tail = format!("branch (cell (literal 11)) (write (literal 15) (literal 1)) ({tail})");
                continue;
            }
            Action::IfOpen | Action::IfDifferent | Action::UnlessSelf => {
                let guard = match action {
                    Action::IfOpen => "negate (cell (literal 11))",
                    Action::IfDifferent => "negate (equal (cell (literal 8)) (cell (literal 9)))",
                    _ => "negate (cell (literal 10))",
                };
                tail = format!("branch ({guard}) ({tail}) skip");
                continue;
            }
        };
        tail = format!("sequence ({command}) ({tail})");
    }
    tail
}

pub const PRELUDE: &str = include_str!("ownership.antt");

impl Rule {
    /// Emit independent expected observations for every equality class of
    /// two handles. The program is a closed Lifetime.Code expression.
    pub fn equation(self, program: &str) -> String {
        // (destination, peer, same object, closed)
        let cases: &[(u8, u8, u8)] = match self {
            Self::Preserve | Self::Release | Self::Detach => &[(0, 0, 0), (1, 0, 0)],
            Self::Empty => &[(2, 0, 0)],
            Self::Acquire | Self::TryAcquire => &[(0, 0, 0)],
            Self::Copy | Self::Move => &[(0, 0, 0), (0, 1, 0)],
            Self::CopyAssign | Self::MoveAssign => &[
                (0, 0, 1),
                (1, 1, 1),
                (0, 0, 0),
                (0, 1, 0),
                (1, 0, 0),
                (1, 1, 0),
                (1, 2, 0),
            ],
        };
        let mut checks = Vec::new();
        for &(d, s, alias) in cases {
            for closed in 0..=1 {
                // expected (destination, source, returned handle, release, acquire, exception)
                let (dst, src, ret, debit, credit, thrown) = match self {
                    Self::Empty => (0, 0, 0, 0, 0, 0),
                    Self::Acquire | Self::TryAcquire if closed == 0 => (1, 0, 0, 0, 1, 0),
                    Self::Acquire => (0, 0, 0, 0, 0, 1),
                    Self::TryAcquire => (0, 0, 0, 0, 0, 0),
                    Self::Detach => (0, s, d, 0, 0, 0),
                    Self::Release => (0, s, 0, d, 0, 0),
                    Self::Copy => (s, s, 0, 0, s, 0),
                    Self::Move => (s, 0, 0, 0, 0, 0),
                    Self::CopyAssign if d != s => (s, s, 0, d, s, 0),
                    Self::MoveAssign if alias == 0 => (s, 0, 0, d, 0, 0),
                    _ => (d, s, 0, 0, 0, 0),
                };
                checks.push(format!("(owner_case {program} {d} {s} {alias} {closed} {dst} {src} {ret} {debit} {credit} {thrown})"));
            }
        }
        format!("({}) ≡ true", checks.join(" && "))
    }
}
