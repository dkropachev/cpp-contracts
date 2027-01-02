//! Execute the decoded bytes. Uninitialized registers, unknown flags,
//! stack adjustments, callee-saved writes and extra effects are rejected.
use super::*;
use crate::target_x86_64::Operand as Op;
type Edges = BTreeMap<usize, Vec<usize>>;

#[derive(Debug, Clone, PartialEq, Eq)]
enum V {
    Word(String),
    Pair,
    Frame,
    Table,
    Data,
    Slice,
    Bytes,
    Index,
    Next,
    Tag(String),
}
impl V {
    fn word(self) -> Check<String> {
        match self {
            Self::Word(s) => Ok(s),
            _ => Err(format!("expected integer, got {self:?}")),
        }
    }
}

#[derive(Clone)]
enum Flags {
    Compare(V, V),
    Zero(String),
}
impl Flags {
    fn test(&self, cond: &str) -> Check<(String, bool)> {
        match self {
            Self::Compare(V::Word(a), V::Word(b)) => Ok(match cond {
                "b" | "ae" => (format!("(ltb {a} {b})"), cond == "b"),
                "a" | "be" => {
                    if let Some(bound) = b.parse::<u64>().ok().and_then(|k| k.checked_add(1)) {
                        (format!("(ltb {a} {bound})"), cond == "be")
                    } else {
                        (format!("(ltb {b} {a})"), cond == "a")
                    }
                }
                "e" | "ne" => (format!("(eqb {a} {b})"), cond == "e"),
                _ => return Err("unsupported comparison flags".into()),
            }),
            Self::Compare(V::Bytes, V::Next) | Self::Compare(V::Next, V::Bytes)
                if matches!(cond, "e" | "ne") =>
            {
                Ok((LAST.into(), cond == "e"))
            }
            Self::Zero(word) if matches!(cond, "e" | "ne") => {
                Ok((format!("(eqb {word} 0)"), cond == "e"))
            }
            _ => Err("unresolved comparison".into()),
        }
    }
}

#[derive(Clone)]
struct State {
    regs: BTreeMap<String, V>,
    red_zone: BTreeMap<i32, V>,
    memory: Memory,
    flags: Option<Flags>,
    seen: BTreeSet<usize>,
    guards: BTreeMap<String, bool>,
    step: bool,
    read: bool,
}

fn word(s: &str) -> V {
    V::Word(s.into())
}
impl State {
    fn new(abi: Abi, step: bool) -> Self {
        let args = match abi {
            Abi::Pair => vec![V::Pair, word("arg")],
            Abi::Unary => vec![word("x")],
            Abi::Binary => vec![word("x"), word("y")],
            Abi::Slice if !step => vec![V::Slice, word("n"), word("arg")],
            Abi::Slice => vec![V::Slice, V::Bytes],
            Abi::Poll => vec![V::Frame],
            Abi::Dispatch => vec![V::Data, V::Table, word("arg")],
        };
        let mut regs = BTreeMap::new();
        for (r, v) in ["rdi", "rsi", "rdx"].into_iter().zip(args) {
            regs.insert(r.into(), v);
        }
        if step {
            // Other registers and the red zone become unavailable. If
            // one is live across the backedge, the step cannot check.
            regs.insert("rax".into(), word("acc"));
            regs.insert("rcx".into(), V::Index);
        }
        Self {
            regs,
            red_zone: BTreeMap::new(),
            memory: Memory::initial(),
            flags: None,
            seen: BTreeSet::new(),
            guards: BTreeMap::new(),
            step,
            read: false,
        }
    }
    fn reg(&self, name: &str) -> Check<V> {
        self.regs
            .get(name)
            .cloned()
            .ok_or_else(|| format!("read of uninitialized {name}"))
    }
    fn read(&mut self, o: &Op, events: &mut Vec<String>) -> Check<V> {
        match o {
            Op::Reg { name, bits: 64, .. } => self.reg(name),
            Op::Imm { value, .. } => Ok(word(&(*value as u64).to_string())),
            Op::Mem {
                base: Some(r),
                index: None,
                disp,
                bits: 64,
                rip_relative: false,
                ..
            } => {
                if r == "rsp" {
                    return self
                        .red_zone
                        .get(disp)
                        .cloned()
                        .ok_or("read outside initialized red zone".into());
                }
                match (self.reg(r)?, *disp) {
                    (V::Pair | V::Frame, 0) => Ok(word(&self.memory.0[0])),
                    (V::Pair, 8) => Ok(word(&self.memory.0[1])),
                    _ => Err("unsupported read field".into()),
                }
            }
            Op::Mem {
                base: Some(base),
                index: Some(idx),
                disp: 0,
                bits: 64,
                scale: 1,
                rip_relative: false,
                ..
            } if self.step
                && !self.read
                && self.reg(base)? == V::Slice
                && self.reg(idx)? == V::Index =>
            {
                self.read = true;
                events.push("readWord i".into());
                Ok(word("elem"))
            }
            _ => Err("unsupported machine read".into()),
        }
    }
    fn write(&mut self, o: &Op, v: V, events: &mut Vec<String>) -> Check<()> {
        match o {
            Op::Reg { name, bits: 64, .. }
                if matches!(
                    name.as_str(),
                    "rax" | "rcx" | "rdx" | "rdi" | "rsi" | "r8" | "r9" | "r10" | "r11"
                ) =>
            {
                self.regs.insert(name.clone(), v);
                Ok(())
            }
            Op::Mem {
                base: Some(r),
                index: None,
                disp,
                bits: 64,
                rip_relative: false,
                ..
            } => {
                if r == "rsp" && (-128..=-8).contains(disp) && *disp % 8 == 0 {
                    self.red_zone.insert(*disp, v);
                    return Ok(());
                }
                match (self.reg(r)?, *disp) {
                    (V::Pair | V::Frame, 0) => self.memory.store(0, v.word()?, events),
                    (V::Pair, 8) => self.memory.store(1, v.word()?, events),
                    _ => Err("unsupported store field".into()),
                }
            }
            _ => Err("unknown write or callee-saved clobber".into()),
        }
    }
    fn test(&self, i: &DecodedInstruction) -> Check<(String, bool)> {
        self.flags
            .as_ref()
            .ok_or("undefined flags")?
            .test(i.cond.as_deref().ok_or("unknown condition code")?)
    }
    fn step(&mut self, i: &DecodedInstruction, events: &mut Vec<String>) -> Check<()> {
        let op = i.mnemonic.as_str();
        match (op, i.op_bits, i.operands.as_slice()) {
            ("nop", _, []) => Ok(()),
            ("mov", 64, [to, from]) => {
                let v = self.read(from, events)?;
                self.write(to, v, events)
            }
            ("cmp", 64, [a, b]) => {
                self.flags = Some(Flags::Compare(self.read(a, events)?, self.read(b, events)?));
                Ok(())
            }
            ("test", 64, [a, b]) if a == b && matches!(a, Op::Reg { .. }) => {
                self.flags = Some(Flags::Zero(self.read(a, events)?.word()?));
                Ok(())
            }
            ("setb", 8, [Op::Reg { name, .. }]) if name == "al" => {
                let (g, true) = self.test(i)? else {
                    return Err("inverted return predicate".into());
                };
                // Only the low byte is available for a zeroext i1 return.
                self.regs.insert("rax".into(), V::Tag(g));
                Ok(())
            }
            ("not", 64, [to]) => {
                let a = self.read(to, events)?.word()?;
                require(a.len() < 2048, "oversized complement")?;
                self.write(to, V::Word(bit("xor", &a, "18446744073709551615")), events)
            }
            ("xor", 32, [a, b]) if a == b => {
                let Op::Reg { canonical, .. } = a else {
                    return Err("expected register".into());
                };
                require(
                    matches!(canonical.as_str(), "rcx" | "rax"),
                    "unsupported zeroing",
                )?;
                self.regs.insert(canonical.clone(), word("0"));
                self.flags = Some(Flags::Zero("0".into()));
                Ok(())
            }
            (
                "lea",
                64,
                [to, Op::Mem {
                    base: Some(r),
                    index: None,
                    rip_relative: false,
                    disp,
                    ..
                }],
            ) => {
                let a = self.reg(r)?.word()?;
                require(a.len() < 2048, "oversized address arithmetic")?;
                self.write(to, V::Word(add(&a, &(*disp as u64).to_string())), events)
            }
            ("add" | "xor" | "or" | "and" | "shl" | "shr" | "sar", 64, [to, from]) => {
                let a = self.read(to, events)?;
                let b = self.read(from, events)?.word()?;
                let v = if op == "shl" && a == word("n") && b == "3" {
                    V::Bytes
                } else if op == "add" && a == V::Index && b == "8" {
                    V::Next
                } else {
                    let x = a.word()?;
                    require(x.len() + b.len() < 2048, "oversized machine arithmetic")?;
                    V::Word(match op {
                        "add" => add(&x, &b),
                        "shl" | "shr" | "sar" => {
                            require(
                                b != "0" && matches!(from, Op::Imm { .. }),
                                "invalid shift count",
                            )?;
                            shift(
                                match op {
                                    "shr" => "lshr",
                                    "sar" => "ashr",
                                    _ => "shl",
                                },
                                &x,
                                &b,
                            )?
                        }
                        _ => bit(op, &x, &b),
                    })
                };
                self.flags = match &v {
                    V::Word(x) => Some(Flags::Zero(x.clone())),
                    _ => None,
                };
                self.write(to, v, events)
            }
            _ => Err(format!(
                "unsupported {op} operands or width at +{}",
                i.offset
            )),
        }
    }
}

struct Interpreter<'a> {
    code: BTreeMap<usize, &'a DecodedInstruction>,
    abi: Abi,
    header: Option<usize>,
    edges: Edges,
    cuts: [usize; 2],
    budget: usize,
}

impl Interpreter<'_> {
    fn visit(&mut self, mut s: State, pc: usize, start_step: bool) -> Check<String> {
        self.budget = self.budget.checked_sub(1).ok_or("machine path budget")?;
        if self.header == Some(pc) && !start_step {
            require(
                s.reg("rdi")? == V::Slice && s.reg("rsi")? == V::Bytes,
                "unstable slice or byte limit",
            )?;
            let value = s.reg("rax")?.word()?;
            self.cuts[usize::from(s.step)] += 1;
            if s.step {
                require(
                    s.read && s.reg("rcx")? == V::Next && s.guards.get(LAST) == Some(&false),
                    "non-inductive machine backedge",
                )?;
                return Ok(format!("(scanWord (i + 1) {value})"));
            }
            require(
                s.reg("rcx")? == word("0") && s.guards.get(EMPTY) == Some(&false),
                "unguarded machine loop entry",
            )?;
            return Ok(format!("(scanWord 0 {value})"));
        }
        require(s.seen.insert(pc), "unresolved machine cycle")?;
        let i = *self.code.get(&pc).ok_or("fallthrough outside function")?;
        let next = i.next_offset();
        let op = i.mnemonic.as_str();
        let mut events = Vec::new();
        let exit = match (op, i.operands.as_slice()) {
            ("ret", []) => {
                self.edges.insert(pc, vec![]);
                match (self.abi, s.reg("rax")?) {
                    (Abi::Poll, V::Tag(t)) => format!("(pollWord {t} {})", s.memory.0[0]),
                    (Abi::Binary | Abi::Unary | Abi::Pair | Abi::Slice, V::Word(v)) => {
                        s.memory.exit(&format!("returnedWord {v}"))
                    }
                    _ => return Err("invalid result ABI".into()),
                }
            }
            (
                "jmp",
                [Op::Mem {
                    base: Some(r),
                    index: None,
                    disp,
                    bits: 64,
                    rip_relative: false,
                    ..
                }],
            ) => {
                require(
                    self.abi == Abi::Dispatch
                        && s.reg(r)? == V::Table
                        && *disp >= 24
                        && *disp % 8 == 0
                        && s.reg("rdi")? == V::Data
                        && s.reg("rsi")? == word("arg"),
                    "invalid tail-call slot or arguments",
                )?;
                self.edges.insert(pc, vec![]);
                format!("(transferWord {disp} arg)")
            }
            ("jmp", [Op::Rel { target, .. }]) => {
                self.edges.insert(pc, vec![*target as usize]);
                self.visit(s, *target as usize, false)?
            }
            (_, [Op::Rel { target, .. }]) if i.cond.is_some() => {
                let (guard, positive) = s.test(i)?;
                let dest = *target as usize;
                let (yes, no) = if positive { (dest, next) } else { (next, dest) };
                self.edges.insert(pc, vec![dest, next]);
                let mut y = s.clone();
                y.guards.insert(guard.clone(), true);
                s.guards.insert(guard.clone(), false);
                branch(
                    &guard,
                    self.visit(y, yes, false)?,
                    self.visit(s, no, false)?,
                )
            }
            _ => {
                s.step(i, &mut events)?;
                self.edges.insert(pc, vec![next]);
                self.visit(s, next, false)?
            }
        };
        wrap(events, exit)
    }
}

pub(super) fn execute(
    abi: Abi,
    ins: &[DecodedInstruction],
) -> Check<(Actions, Edges, Option<usize>)> {
    let code: BTreeMap<_, _> = ins.iter().map(|i| (i.offset, i)).collect();
    let header = if abi == Abi::Slice {
        let back = ins
            .iter()
            .filter_map(|i| match i.operands.as_slice() {
                [Op::Rel { target, .. }] if (*target as usize) < i.offset => Some(*target as usize),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [h] = back.as_slice() else {
            return Err("expected one slice backedge".into());
        };
        Some(*h)
    } else {
        None
    };
    let mut interp = Interpreter {
        code,
        abi,
        header,
        edges: BTreeMap::new(),
        cuts: [0, 0],
        budget: 512,
    };
    let entry = interp.visit(State::new(abi, false), 0, false)?;
    let step = if let Some(h) = header {
        let term = interp.visit(State::new(abi, true), h, true)?;
        require(interp.cuts == [1, 1], "missing loop entry or backedge")?;
        Some(term)
    } else {
        None
    };
    require(
        interp.edges.len() == ins.len(),
        "unaccounted machine instruction",
    )?;
    Ok((Actions { entry, step }, interp.edges, header))
}
