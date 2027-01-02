//! Follow the variant holding Option<Waker> from a guard call through
//! both possible occupancies. A normal path ends at return or a backedge
//! to the guard's incoming predecessor chain, never at an arbitrary join.
use super::*;
use serde::Serialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Facts {
    some: usize,
    none: usize,
    blocks: Vec<Block>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Resolution {
    observation_sha256: String,
    cases: BTreeMap<usize, Cases>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Cases {
    slot: Slot,
    present: Vec<Step>,
    absent: Vec<Step>,
}

// The first operand identifies the MIR block. The others identify
// origins before moves and reborrows, discriminants and field indices.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum Step {
    Guard(usize, usize),
    Borrow(usize, usize, usize),
    Inspect(usize, usize, usize),
    TakeState(usize, usize, usize),
    TakeField(usize, usize, usize, usize, usize),
    Extract(usize, usize, usize, usize, usize),
    Dispose(usize, usize),
    Publish(usize, usize, usize),
    Unlock(usize, usize),
    Test(usize, usize, bool),
    Unwrap(usize, usize, usize),
    Wake(usize, usize),
    Return(usize),
    Repeat(usize),
}

#[derive(Clone, Copy)]
enum Source {
    Guard(usize),
    State(usize),
    Owned(usize),
    Tag(usize),
    Field(usize, usize, usize),
    Signal(usize),
    Occupied(usize),
    Waker(usize),
    Constructed(usize),
    Shared,
    Flag(bool),
}

struct Run<'a> {
    slot: &'a Slot,
    present: bool,
    locals: BTreeMap<usize, Source>,
    steps: Vec<Step>,
}

impl Run<'_> {
    fn statement(&mut self, bb: usize, op: &[Value]) -> Option<()> {
        use Source::*;
        let (kind, args) = op.split_first()?;
        let get = |v: &Value| self.locals.get(&index(v)?).copied();
        let (dst, value) = match (kind.as_str()?, args) {
            ("clear" | "data", [d]) => (d, None),
            ("flag", [d, v]) => (d, Some(Flag(v.as_bool()?))),
            ("move", [d, s]) => (d, self.locals.remove(&index(s)?)),
            ("borrow", [d, s]) => (d, Some(get(s)?)),
            ("shared", [d, s]) if get(s).is_none() => (d, Some(Shared)),
            ("tag", [d, s]) => {
                let State(view) = get(s)? else { return None };
                (d, Some(Tag(view)))
            }
            ("owned_tag", [d, s]) => match get(s)? {
                Owned(old) => (d, Some(Tag(old))),
                Signal(signal) => (d, Some(Occupied(signal))),
                _ => return None,
            },
            ("field", [d, s, tag, field]) => {
                let State(view) = get(s)? else { return None };
                (d, Some(Field(view, index(tag)?, index(field)?)))
            }
            ("extract", [d, s, tag, field]) => {
                let Owned(old) = get(s)? else { return None };
                self.steps.push(Step::Extract(
                    bb,
                    old,
                    index(tag)?,
                    index(field)?,
                    index(d)?,
                ));
                (d, Some(Signal(index(d)?)))
            }
            ("unwrap", [d, s]) if self.present => {
                let Signal(signal) = self.locals.remove(&index(s)?)? else {
                    return None;
                };
                self.steps.push(Step::Unwrap(bb, signal, index(d)?));
                (d, Some(Waker(index(d)?)))
            }
            ("make", [d, id, provider, tag]) => {
                let known =
                    id.as_str()? == self.slot.adt && provider.as_str()? == self.slot.provider;
                (d, known.then_some(Constructed(index(tag)?)))
            }
            ("publish", [place, s]) => {
                let State(view) = get(place)? else {
                    return None;
                };
                let Constructed(tag) = self.locals.remove(&index(s)?)? else {
                    return None;
                };
                self.steps.push(Step::Publish(bb, view, tag));
                return Some(());
            }
            _ => return None,
        };
        let local = index(dst)?;
        self.locals.remove(&local);
        if let Some(value) = value {
            self.locals.insert(local, value);
        }
        Some(())
    }

    fn call(&mut self, bb: usize, call: &Call, event: Option<&str>) -> Option<()> {
        use Source::*;
        let [Some(arg)] = call.args.as_slice() else {
            return None;
        };
        let dst = call.dest;
        let source = self.locals.remove(arg)?;
        let (step, value) = match (call.role.as_str(), source) {
            ("deref", Guard(owner)) => (Step::Borrow(bb, owner, dst), Some(State(dst))),
            ("take_state", State(view)) => (Step::TakeState(bb, view, dst), Some(Owned(dst))),
            ("take_slot", Field(view, tag, field)) => (
                Step::TakeField(bb, view, tag, field, dst),
                Some(Signal(dst)),
            ),
            ("drop", Guard(owner)) if event == Some("mutex-drop") => {
                (Step::Unlock(bb, owner), None)
            }
            ("wake", Waker(w)) if event == Some("wake") => (Step::Wake(bb, w), None),
            // A separate payload may be cloned while holding the lock.
            // The implementation and reentrancy remain caller premises.
            ("clone_data", Shared)
                if matches!(
                    self.steps.last(),
                    Some(Step::TakeField(..) | Step::Extract(..))
                ) =>
            {
                self.locals.remove(&dst);
                return Some(());
            }
            _ => return None,
        };
        self.steps.push(step);
        self.locals.remove(&dst);
        if let Some(value) = value {
            self.locals.insert(dst, value);
        }
        Some(())
    }

    fn branch(&mut self, bb: usize, test: usize, b: &Value, facts: &Facts) -> Option<usize> {
        let (arms, otherwise) = switch(b)?;
        let arm = |tag| arms.get(&tag).copied().unwrap_or(otherwise);
        match *self.locals.get(&test)? {
            Source::Flag(flag) => Some(arm(usize::from(flag))),
            Source::Tag(view) => {
                // A partially moved enum still has its original discriminant.
                if !self
                    .steps
                    .iter()
                    .any(|s| matches!(s,Step::Extract(_,x,..) if *x==view))
                {
                    self.steps.push(Step::Inspect(bb, view, self.slot.tag));
                }
                Some(arm(self.slot.tag))
            }
            Source::Occupied(signal) => {
                if arm(facts.some) == arm(facts.none) {
                    return None;
                }
                self.steps.push(Step::Test(bb, signal, self.present));
                Some(arm(if self.present { facts.some } else { facts.none }))
            }
            _ => None,
        }
    }
}

impl Graph<'_> {
    fn headers(&self, start: usize) -> BTreeSet<usize> {
        let mut headers = BTreeSet::new();
        let mut bb = start;
        while headers.insert(bb) {
            let Some([prev]) = self.predecessors.get(&bb).map(Vec::as_slice) else {
                break;
            };
            bb = *prev;
        }
        headers
    }

    fn resolve(
        &self,
        facts: &Facts,
        start: usize,
        slot: &Slot,
        present: bool,
    ) -> Option<Vec<Step>> {
        let (guard, mut bb) = self.call(start)?;
        if guard.role != "guard" || self.flow.get(start)?["kind"] != "call" {
            return None;
        }
        let mut run = Run {
            slot,
            present,
            locals: BTreeMap::from([(guard.dest, Source::Guard(guard.dest))]),
            steps: vec![Step::Guard(start, guard.dest)],
        };
        let headers = self.headers(start);
        let mut seen = BTreeSet::new();
        loop {
            if headers.contains(&bb) {
                run.steps.push(Step::Repeat(bb));
                return Some(run.steps);
            }
            let block = self.blocks.get(&bb)?;
            let b = self.flow.get(bb)?;
            if !seen.insert(bb) {
                return None;
            }
            for op in &block.ops {
                run.statement(bb, op)?;
            }
            bb = match b["kind"].as_str()? {
                "goto" => {
                    let [n] = b["successors"].as_array()?.as_slice() else {
                        return None;
                    };
                    index(n)?
                }
                "call" => {
                    let (call, next) = self.call(bb)?;
                    run.call(bb, call, b["event"].as_str())?;
                    next
                }
                "drop" => {
                    let local = block.dispose?;
                    let Source::State(view) = *run.locals.get(&local)? else {
                        return None;
                    };
                    let site = self.sites.get(&bb)?;
                    let next = index(&b["normal"])?;
                    if b["local"] != local
                        || b["successors"][0] != next
                        || site["normal"] != next
                        || site["kind"] != "glue"
                        || !is_valid_sha256_hex(site["shim"].as_str()?)
                    {
                        return None;
                    }
                    run.steps.push(Step::Dispose(bb, view));
                    next
                }
                "switch" => run.branch(bb, block.test?, b, facts)?,
                "return" if b["successors"].as_array()?.is_empty() => {
                    run.steps.push(Step::Return(bb));
                    return Some(run.steps);
                }
                _ => return None,
            };
        }
    }
}

impl Resolution {
    pub fn extract(raw: &RawRustFunction, target: &str) -> Option<Self> {
        Self::prepare(raw, target).map(|(r, _)| r)
    }

    pub(super) fn prepare(raw: &RawRustFunction, target: &str) -> Option<(Self, AnTTProjectInput)> {
        let mir = &raw.mir_safety;
        let input = mir.get("waker_resolution")?;
        if raw.is_unsafe
            || raw.is_async
            || !raw.coroutines.is_empty()
            || mir["has_unsafe_block"] != false
            || mir["has_unsafe_syntax"] != false
            || !mir["mir_sha256"].as_str().is_some_and(is_valid_sha256_hex)
            || mir["provider_hash"].as_str().is_none_or(str::is_empty)
        {
            return None;
        }
        let facts = Facts::deserialize(input).ok()?;
        if facts.some == facts.none {
            return None;
        }
        let graph = Graph::read(raw, &facts.blocks)?;
        let mut cases = BTreeMap::new();
        for b in &facts.blocks {
            if let Some(slot) = &b.slot {
                cases.insert(
                    b.block,
                    Cases {
                        slot: slot.clone(),
                        present: graph.resolve(&facts, b.block, slot, true)?,
                        absent: graph.resolve(&facts, b.block, slot, false)?,
                    },
                );
            }
        }
        let observation_sha256 = canonical_json_sha256(&(
            &raw.def_hash,
            &mir["provider_hash"],
            &mir["mir_sha256"],
            input,
            &raw.synchronization,
            &mir["interaction_sites"],
        ))
        .ok()?;
        let resolution = Self {
            observation_sha256,
            cases,
        };
        let project = resolution.project(target)?;
        Some((resolution, project))
    }

    fn project(&self, target: &str) -> Option<AnTTProjectInput> {
        if self.cases.is_empty() || !is_valid_sha256_hex(&self.observation_sha256) {
            return None;
        }
        let digest = canonical_json_sha256(&(target, self)).ok()?;
        let mut project = AnTTProjectInput::new("obligations");
        let mut text = String::from(include_str!("resolution.antt"));
        for (start, cases) in &self.cases {
            let name = format!("waker_resolution_{digest}_{start}");
            text.push_str(&cases.theorem(*start, &name)?);
            project.show_theorem(format!("obligations.{name}"));
        }
        project.add_file("src/Lib.antt", text);
        Some(project)
    }

    pub fn matches(&self, target: &str, receipt: &contracts_antt::AnTTReceipt) -> bool {
        self.project(target).is_some_and(|p| {
            p.shown_theorems == receipt.dual_kernel.shown_theorems
                && check_project(receipt, &p).is_ok()
        })
    }
}

impl Cases {
    fn theorem(&self, start: usize, name: &str) -> Option<String> {
        use Step::*;
        let slot = &self.slot;
        if slot.adt.is_empty() || slot.state.is_empty() || slot.provider.is_empty() {
            return None;
        }
        let [Guard(h, g), Borrow(a, owner, view), removal @ .., Borrow(b, second, place), Dispose(d, old_place), Publish(p, dest, next), Unlock(u, released), Test(check, tested, true), Unwrap(m, signal, w), Wake(c, called), end] =
            self.present.as_slice()
        else {
            return None;
        };
        let [prefix @ .., Test(empty, absent, false), stop] = self.absent.as_slice() else {
            return None;
        };
        if self.present.get(..self.present.len() - 4)? != prefix
            || check != empty
            || tested != signal
            || absent != signal
            || w != called
            || end != stop
            || *h != start
            || g != owner
            || g != second
            || g != released
            || place != old_place
            || dest != place
        {
            return None;
        }
        let end = match end {
            Return(n) => format!("(returned {n})"),
            Repeat(n) => format!("(repeated {n})"),
            _ => return None,
        };
        let tag = slot.tag;
        let field = slot.field;
        let (actual, proof) = match removal {
            [Inspect(i, read, t), TakeField(j, src, v, f, out)]
                if read == view
                    && src == view
                    && *t == tag
                    && *v == tag
                    && *f == field
                    && out == signal =>
            {
                (
                    format!("borrowed {i} {read} {t} {j} {src} {v} {f} {out}"),
                    format!("takeField {view} {tag} {field} {signal} {i} {j}"),
                )
            }
            [TakeState(j, src, value), Inspect(i, read, t), Extract(x, from, v, f, out)]
                if src == view
                    && value == read
                    && from == value
                    && *t == tag
                    && *v == tag
                    && *f == field
                    && out == signal =>
            {
                (
                    format!("byValue {j} {src} {value} {i} {read} {t} {x} {from} {v} {f} {out}"),
                    format!("moveField {view} {tag} {field} {signal} {j} {value} {i} {x}"),
                )
            }
            _ => return None,
        };
        let (order, lower, upper) = match tag.cmp(next) {
            std::cmp::Ordering::Less => ("greaterTag", tag, *next),
            std::cmp::Ordering::Greater => ("smallerTag", *next, tag),
            std::cmp::Ordering::Equal => return None,
        };
        Some(format!(
            "
pub distinct_{start} : {lower} < {upper}
distinct_{start} = omega

pub {name} : Resolves {tag} {field}
  (resolve {h} {g} {a} {owner} {view} ({actual})
    {b} {second} {place} {d} {old_place} {p} {dest} {next} {u} {released}
    (checkBoth {check} {tested} {m} {signal} {w} {c} {called} {end} {empty} {absent} {end}))
{name} = beforeWake {tag} {field} {h} {g} {a} {view} {b} {place} {d} {p} {next} {u} {signal}
  ({proof}) ({order} {tag} {next} distinct_{start})
  (exact {signal} {check} {m} {w} {c} {end})
"
        ))
    }
}
