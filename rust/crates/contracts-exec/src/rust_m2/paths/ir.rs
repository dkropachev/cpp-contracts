//! A path interpreter over the shared LLVM parser. Ordinary memory lives
//! in the exclusive tuple. Spills keep allocation identity and offset,
//! including the two words of the exception record used by unoptimized IR.
use super::*;
use crate::llvm_ir::{InstOperands as Op, LlvmFunction, LlvmInstruction, LlvmModule};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Val {
    Word(String),
    Bool(String),
    Pointer { base: String, offset: usize },
    Exception,
    ExceptionPointer,
    Selector,
    PartialException,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Normal,
    Cleanup,
    Terminate,
}

#[derive(Clone)]
struct State {
    registers: BTreeMap<String, Val>,
    sizes: BTreeMap<String, usize>,
    spills: BTreeMap<(String, usize), Val>,
    memory: Memory,
    path: BTreeSet<String>,
    mode: Mode,
    dropped: bool,
}

impl State {
    fn value(&self, name: &str) -> Check<&Val> {
        self.registers
            .get(name)
            .ok_or_else(|| format!("undefined SSA value {name}"))
    }
    fn word(&self, name: &str) -> Check<String> {
        if let Ok(n) = name.parse::<i64>() {
            return Ok((n as u64).to_string());
        }
        match self.value(name)? {
            Val::Word(x) => Ok(x.clone()),
            _ => Err(format!("expected i64 {name}")),
        }
    }
    fn ptr(&self, name: &str) -> Check<(String, usize)> {
        let Val::Pointer { base, offset } = self.value(name)? else {
            return Err("expected pointer".into());
        };
        require(
            self.sizes
                .get(base)
                .is_some_and(|size| *offset < *size && *offset % 8 == 0),
            "invalid or expired pointer",
        )?;
        Ok((base.clone(), *offset))
    }
    fn put(&mut self, i: &LlvmInstruction, val: Val) -> Check<()> {
        let dest = i.dest.as_ref().ok_or("missing SSA result")?;
        require(
            self.registers.insert(dest.clone(), val).is_none(),
            "reassigned SSA value",
        )
    }

    fn step(
        &mut self,
        i: &LlvmInstruction,
        predecessor: &str,
        events: &mut Vec<String>,
    ) -> Check<()> {
        let result = match &i.operands {
            Op::Alloca {
                ty,
                count: None,
                align: Some(8),
            } => {
                let n = match ty.as_str() {
                    "[16 x i8]" => 16,
                    "[8 x i8]" => 8,
                    _ => return Err(format!("unsupported allocation {ty}")),
                };
                let base = i.dest.clone().ok_or("anonymous alloca")?;
                self.sizes.insert(base.clone(), n);
                Val::Pointer { base, offset: 0 }
            }
            Op::Gep {
                base_type,
                ptr_type,
                ptr,
                indices,
            } if base_type == "i8" && ptr_type == "ptr" => {
                let [index] = indices.as_slice() else {
                    return Err("unsupported address".into());
                };
                let (base, offset) = self.ptr(ptr)?;
                require(
                    index.ty == "i64"
                        && index.value == "8"
                        && offset == 0
                        && self.sizes[&base] == 16,
                    "invalid field offset or allocation",
                )?;
                Val::Pointer { base, offset: 8 }
            }
            Op::Load {
                ty,
                ptr_type,
                ptr,
                align: Some(8),
                ordering: None,
                syncscope: None,
            } if ptr_type == "ptr" => {
                let address = self.ptr(ptr)?;
                if address.0 == "pair" {
                    require(ty == "i64", "wrong field width")?;
                    Val::Word(self.memory.0[address.1 / 8].clone())
                } else {
                    let v = self.spills.get(&address).ok_or("uninitialized spill")?;
                    require(
                        matches!(
                            (v, ty.as_str()),
                            (Val::Word(_), "i64")
                                | (Val::Selector, "i32")
                                | (Val::ExceptionPointer, "ptr")
                        ),
                        "mistyped spill",
                    )?;
                    v.clone()
                }
            }
            Op::Store {
                value_type,
                value,
                ptr_type,
                ptr,
                align: Some(8),
                ordering: None,
                syncscope: None,
            } if ptr_type == "ptr" => {
                let address = self.ptr(ptr)?;
                if address.0 == "pair" {
                    require(value_type == "i64", "wrong store width")?;
                    self.memory
                        .store(address.1 / 8, self.word(value)?, events)?;
                } else {
                    let v = match value_type.as_str() {
                        "i64" => Val::Word(self.word(value)?),
                        "i32" if self.value(value)? == &Val::Selector => Val::Selector,
                        "ptr" if self.value(value)? == &Val::ExceptionPointer => {
                            Val::ExceptionPointer
                        }
                        _ => return Err("unsupported spill value".into()),
                    };
                    self.spills.insert(address, v);
                }
                return Ok(());
            }
            Op::BinOp { ty, lhs, rhs } if ty == "i64" => {
                let (a, b) = (self.word(lhs)?, self.word(rhs)?);
                require(a.len() + b.len() < 2048, "oversized SSA term")?;
                Val::Word(match i.opcode.as_str() {
                    "add" => add(&a, &b),
                    "sub" if a == "0" => negate(&b),
                    "and" => bit("and", &a, &b),
                    "or" => bit("or", &a, &b),
                    "xor" => bit("xor", &a, &b),
                    op @ ("shl" | "ashr" | "lshr") => shift(op, &a, &b)?,
                    _ => return Err(format!("unsupported LLVM binary operation {}", i.opcode)),
                })
            }
            Op::ICmp {
                predicate,
                ty,
                lhs,
                rhs,
            } if ty == "i64" => {
                let (a, b) = (self.word(lhs)?, self.word(rhs)?);
                Val::Bool(match predicate.as_str() {
                    "ult" => format!("(ltb {a} {b})"),
                    "ugt" => format!("(ltb {b} {a})"),
                    "eq" => format!("(eqb {a} {b})"),
                    _ => return Err(format!("unsupported comparison {predicate}")),
                })
            }
            Op::Phi { ty, incoming } if ty == "i64" => {
                let mut edges = incoming.iter().filter(|edge| edge.block == predecessor);
                let edge = edges.next().ok_or("missing incoming phi value")?;
                require(edges.next().is_none(), "ambiguous phi")?;
                Val::Word(self.word(&edge.value)?)
            }
            Op::LandingPad { .. } => {
                let clause = match self.mode {
                    Mode::Cleanup => "cleanup",
                    Mode::Terminate => "filter [0 x ptr] zeroinitializer",
                    Mode::Normal => return Err("unexpected landing pad".into()),
                };
                let dest = i.dest.as_ref().ok_or("missing exception record")?;
                require(
                    i.raw == format!("{dest} = landingpad {{ ptr, i32 }} {clause}"),
                    "unrecognized landing pad clause",
                )?;
                Val::Exception
            }
            Op::ExtractValue {
                agg_type,
                value,
                indices,
            } if agg_type == "{ ptr, i32 }" && self.value(value)? == &Val::Exception => {
                match indices.as_slice() {
                    [0] => Val::ExceptionPointer,
                    [1] => Val::Selector,
                    _ => return Err("invalid exception projection".into()),
                }
            }
            Op::InsertValue {
                agg_type,
                value,
                elt_type,
                elt,
                indices,
            } if agg_type == "{ ptr, i32 }" => {
                match (indices.as_slice(), elt_type.as_str(), self.value(elt)?) {
                    ([0], "ptr", Val::ExceptionPointer) if value == "poison" => {
                        Val::PartialException
                    }
                    ([1], "i32", Val::Selector) if self.value(value)? == &Val::PartialException => {
                        Val::Exception
                    }
                    _ => return Err("incomplete resumed exception".into()),
                }
            }
            _ => return Err(format!("unsupported LLVM instruction {}", i.raw)),
        };
        self.put(i, result)
    }
}

struct Interpreter<'a> {
    input: &'a Input,
    module: &'a LlvmModule,
    blocks: BTreeMap<&'a str, &'a [LlvmInstruction]>,
    seen: BTreeSet<String>,
    boundaries: BTreeSet<String>,
    budget: usize,
}

impl Interpreter<'_> {
    fn unreachable(&mut self, label: &str) -> Check<()> {
        let body = self
            .blocks
            .get(label)
            .ok_or("missing impossible continuation")?;
        require(
            body.len() == 1 && body[0].raw == "unreachable",
            "nonempty noreturn continuation",
        )?;
        self.seen.insert(label.to_owned());
        Ok(())
    }

    // Unknown call-site flags can strengthen the callee's contract, notably
    // nounwind on an interaction that has a reachable cleanup continuation.
    fn call(
        &mut self,
        i: &LlvmInstruction,
        callee: &str,
        args: &[String],
        allowed: &[&str],
    ) -> Check<()> {
        let call = i.raw.strip_prefix("tail ").unwrap_or(&i.raw);
        let prefix = format!("{} void @{callee}({})", i.opcode, args.join(", "));
        let mut rest = call.strip_prefix(&prefix).ok_or("unknown call ABI")?;
        if let Op::Invoke {
            normal_target,
            unwind_target,
            ..
        } = &i.operands
        {
            rest = rest
                .strip_suffix(&format!(
                    " to label %{normal_target} unwind label %{unwind_target}"
                ))
                .ok_or("invalid invoke continuations")?;
        }
        if !rest.is_empty() {
            let group = rest.trim();
            let attrs = self
                .module
                .attribute_groups
                .get(group)
                .ok_or("unknown call-site attributes")?;
            require(
                attrs.iter().all(|a| allowed.contains(&a.as_str())),
                "unsupported call-site guarantees",
            )?;
        }
        self.boundaries.insert(callee.to_owned());
        Ok(())
    }

    fn drop_arg(&mut self, state: &mut State, callee: &str, args: &[String]) -> Check<String> {
        let bindings = &self.input.interactions;
        require(
            !state.dropped
                && (bindings.drop.as_deref() == Some(callee)
                    || bindings.glue.as_deref() == Some(callee)),
            "unresolved destructor",
        )?;
        let [ptr] = args else {
            return Err("wrong drop signature".into());
        };
        let (attrs, ident) = ptr.rsplit_once(' ').ok_or("wrong drop argument")?;
        require(
            matches!(
                attrs,
                "ptr align 8"
                    | "ptr noalias nofree noundef nonnull readonly align 8 dereferenceable(8)"
            ),
            "unsupported drop reference attributes",
        )?;
        let addr = state.ptr(ident)?;
        require(
            addr.0 != "pair" && addr.1 == 0 && state.sizes[&addr.0] == 8,
            "drop needs private owner storage",
        )?;
        state.sizes.remove(&addr.0);
        state.dropped = true;
        let Some(Val::Word(value)) = state.spills.remove(&addr) else {
            return Err("uninitialized drop operand".into());
        };
        Ok(value)
    }

    fn overflow_arg(&self, args: &[String]) -> Check<()> {
        let [ptr] = args else {
            return Err("wrong panic signature".into());
        };
        let (attrs, location) = ptr.rsplit_once(' ').ok_or("wrong panic argument")?;
        let allowed = matches!(
            attrs,
            "ptr align 8"
                | "ptr noalias nofree noundef readonly align 8 captures(address, read_provenance) dereferenceable(24)"
        );
        require(
            allowed && location.starts_with('@'),
            "unsupported panic location",
        )
    }

    fn walk(&mut self, mut s: State, label: &str, from: &str, landing: bool) -> Check<String> {
        self.budget = self.budget.checked_sub(1).ok_or("LLVM path budget")?;
        let instructions = *self.blocks.get(label).ok_or("missing basic block")?;
        require(s.path.insert(label.into()), "cyclic LLVM control flow")?;
        self.seen.insert(label.into());
        let mut events = Vec::new();
        let mut dropped = None;
        let mut exit = None;
        for (index, i) in instructions.iter().enumerate() {
            require(
                exit.is_none()
                    && (matches!(i.operands, Op::LandingPad { .. }) == (index == 0 && landing)),
                "unexpected LLVM continuation",
            )?;
            require(
                i.flags.is_empty()
                    || i.flags.iter().all(|flag| {
                        matches!(
                            (i.opcode.as_str(), flag.as_str()),
                            ("getelementptr", "inbounds" | "nuw") | ("call", "tail")
                        )
                    }),
                &format!("poison-sensitive or unsupported flags on {}", i.raw),
            )?;
            require(
                i.metadata
                    .iter()
                    .all(|(name, _)| name == "!noundef" && i.opcode == "load"),
                "unsupported instruction metadata",
            )?;
            match &i.operands {
                Op::BrCond {
                    condition,
                    true_target,
                    false_target,
                } => {
                    let Val::Bool(cond) = s.value(condition)? else {
                        return Err("invalid branch condition".into());
                    };
                    let yes = self.walk(s.clone(), true_target, label, false)?;
                    let no = self.walk(s.clone(), false_target, label, false)?;
                    exit = Some(branch(cond, yes, no));
                }
                Op::BrUncond { target } => {
                    exit = Some(self.walk(s.clone(), target, label, false)?)
                }
                Op::Ret {
                    ty: Some(ty),
                    value: Some(value),
                } if ty == "i64" && s.mode == Mode::Normal => {
                    exit = Some(s.memory.exit(&format!("returnedWord {}", s.word(value)?)));
                }
                Op::Resume { ty, value }
                    if ty == "{ ptr, i32 }"
                        && s.mode == Mode::Cleanup
                        && s.value(value)? == &Val::Exception =>
                {
                    exit = Some(s.memory.exit("resumedWord"));
                }
                Op::Invoke {
                    ret_type,
                    callee,
                    args,
                    is_indirect: false,
                    normal_target,
                    unwind_target,
                } if ret_type == "void" => {
                    if callee == &self.input.interactions.overflow && s.mode == Mode::Normal {
                        self.call(i, callee, args, &["noreturn", "cold", "noinline"])?;
                        self.overflow_arg(args)?;
                        self.unreachable(normal_target)?;
                        let mut unwind = s.clone();
                        unwind.mode = Mode::Cleanup;
                        let cleanup = self.walk(unwind, unwind_target, label, true)?;
                        exit = Some(format!("(overflowedWord {cleanup})"));
                    } else {
                        require(s.mode == Mode::Cleanup, "expected a cleanup destructor")?;
                        self.call(i, callee, args, &["cold", "noinline"])?;
                        let value = self.drop_arg(&mut s, callee, args)?;
                        let normal = self.walk(s.clone(), normal_target, label, false)?;
                        let mut fail = s.clone();
                        fail.mode = Mode::Terminate;
                        let panic = self.walk(fail, unwind_target, label, true)?;
                        exit = Some(format!("(droppedWord {value} {normal} {panic})"));
                    }
                }
                Op::Call {
                    ret_type,
                    callee,
                    args,
                    is_indirect: false,
                    is_inline_asm: false,
                    has_operand_bundle: false,
                } if ret_type == "void" => {
                    let panic = if callee == &self.input.interactions.overflow {
                        Some("overflowedWord")
                    } else if callee == &self.input.interactions.neg_overflow {
                        Some("negatedMinimum")
                    } else {
                        None
                    };
                    if panic.is_some() || callee == &self.input.interactions.terminate {
                        require(
                            index + 2 == instructions.len()
                                && instructions[index + 1].raw == "unreachable",
                            "panic must not return",
                        )?;
                        if let Some(event) = panic {
                            require(s.mode == Mode::Normal, "unexpected panic during cleanup")?;
                            self.call(i, callee, args, &["noreturn", "cold", "noinline"])?;
                            self.overflow_arg(args)?;
                            exit = Some(format!("({event} {})", s.memory.exit("resumedWord")));
                        } else {
                            require(
                                s.mode == Mode::Terminate
                                    && args.is_empty()
                                    && callee == &self.input.interactions.terminate,
                                "wrong terminate path",
                            )?;
                            self.call(i, callee, args, &["cold", "nounwind", "noreturn"])?;
                            exit = Some(s.memory.exit("terminatedWord"));
                        }
                        break;
                    }
                    require(s.mode == Mode::Normal, "missing unwind edge for destructor")?;
                    self.call(i, callee, args, &["noinline", "cold"])?;
                    dropped = Some((
                        self.drop_arg(&mut s, callee, args)?,
                        s.memory.exit("resumedWord"),
                    ));
                }
                Op::Store { .. } if dropped.is_some() => {
                    return Err("unexpected store after drop".into())
                }
                _ => s.step(i, from, &mut events)?,
            }
        }
        let mut result = exit.ok_or("missing LLVM terminator")?;
        if let Some((value, panic)) = dropped {
            result = format!("(droppedWord {value} {result} {panic})");
        }
        wrap(events, result)
    }
}

// The shared parser intentionally skips unknown header tokens. Rebuild the
// complete accepted signature so an inline nounwind, stronger parameter
// precondition, or unidentified calling convention cannot silently disappear.
fn check_header(f: &LlvmFunction) -> Check<()> {
    let mut args = Vec::new();
    for p in &f.params {
        let mut tokens = vec![p.ty.format()];
        for a in &p.attrs {
            tokens.push(match a.value.as_deref() {
                None => a.name.clone(),
                Some(n) if a.name == "align" => format!("align {n}"),
                Some(n) => format!("{}({n})", a.name),
            });
        }
        tokens.push(p.name.clone());
        args.push(tokens.join(" "));
    }
    let [group] = f.attr_group_refs.as_slice() else {
        return Err("expected one function attribute group".into());
    };
    let ret = if f.return_attrs.is_empty() {
        ""
    } else {
        "noundef "
    };
    let mut tail = format!(
        "{ret}i64 @{}({}) unnamed_addr {group}",
        f.name,
        args.join(", ")
    );
    if let Some(sym) = &f.personality {
        tail.push_str(&format!(" personality ptr {sym}"));
    }
    for (name, value) in &f.metadata {
        require(name == "!guid", "unsupported header metadata")?;
        tail.push_str(&format!(" {name} {value}"));
    }
    tail.push_str(" {");
    require(
        f.raw_header
            .strip_suffix(&tail)
            .is_some_and(|s| matches!(s, "define " | "define internal " | "define hidden ")),
        "unrecognized LLVM signature or inline attributes",
    )
}

fn entry(input: &Input, module: &LlvmModule, f: &LlvmFunction) -> Check<State> {
    require(
        f.calling_conv == "ccc"
            && f.return_type.format() == "i64"
            && !f.is_variadic
            && input.optimized["arguments"] == f.params.len()
            && f.return_attrs.iter().all(|a| a.name == "noundef")
            && f.unsupported_types.is_empty()
            && f.blocks.len() <= 48
            && f.personality
                .as_deref()
                .is_none_or(|sym| sym == "@rust_eh_personality"),
        "unsupported LLVM ABI or body",
    )?;
    require(
        f.personality.is_some() == f.all_instructions().any(|i| i.opcode == "invoke"),
        "unmatched exception personality",
    )?;
    let pure = input.referent.is_none()
        && f.all_instructions().all(|i| {
            matches!(
                i.operands,
                Op::BinOp { .. }
                    | Op::ICmp { .. }
                    | Op::Phi { .. }
                    | Op::BrCond { .. }
                    | Op::BrUncond { .. }
                    | Op::Ret { .. }
            )
        });
    let closed_pair = input.referent.is_some()
        && input.interactions.owner.is_none()
        && f.all_instructions()
            .all(|i| !matches!(i.operands, Op::Call { .. } | Op::Invoke { .. }));
    for group in &f.attr_group_refs {
        for attr in module
            .attribute_groups
            .get(group)
            .ok_or("unknown LLVM function attributes")?
        {
            require(
                matches!(
                    attr.as_str(),
                    "nonlazybind"
                        | "uwtable"
                        | "noinline"
                        | "\"target-cpu\"=\"x86-64\""
                        | "\"probe-stack\"=\"inline-asm\""
                ) || (closed_pair || pure)
                    && matches!(
                        attr.as_str(),
                        "mustprogress"
                            | "nofree"
                            | "norecurse"
                            | "nosync"
                            | "nounwind"
                            | "willreturn"
                    )
                    || closed_pair && attr == "memory(argmem: readwrite)"
                    || pure && attr == "memory(none)",
                &format!("unsupported function attribute {attr}"),
            )?;
        }
    }
    let mut registers = BTreeMap::new();
    for (n, p) in f.params.iter().enumerate() {
        let v = if n == 0 && input.referent.is_some() {
            require(
                p.ty.format() == "ptr"
                    && p.attr_usize("align") == Some(8)
                    && p.attrs.iter().all(|a| match a.name.as_str() {
                        "noalias" | "nofree" | "noundef" | "nonnull" => true,
                        "align" => a.value.as_deref() == Some("8"),
                        "captures" => a.value.as_deref() == Some("none"),
                        "dereferenceable" => a.value.as_deref() == Some("16"),
                        _ => false,
                    }),
                &format!("unsupported pair pointer ABI {p:?}"),
            )?;
            Val::Pointer {
                base: "pair".into(),
                offset: 0,
            }
        } else {
            require(
                p.ty.format() == "i64" && p.attrs.iter().all(|a| a.name == "noundef"),
                "unsupported scalar ABI",
            )?;
            let names = if input.referent.is_some() {
                ["", "arg", "owner"]
            } else {
                ["x", "y", ""]
            };
            Val::Word(names[n].into())
        };
        require(
            registers.insert(p.name.clone(), v).is_none(),
            "reused parameter",
        )?;
    }
    check_header(f)?;
    Ok(State {
        registers,
        sizes: BTreeMap::from([("pair".into(), 16)]),
        spills: BTreeMap::new(),
        memory: Memory::initial(),
        path: BTreeSet::new(),
        mode: Mode::Normal,
        dropped: false,
    })
}

pub(super) fn execute(
    input: &Input,
    module: &LlvmModule,
) -> Check<(String, Vec<String>, Vec<String>)> {
    let f = module
        .functions
        .get(&input.symbol)
        .ok_or("missing exact LLVM symbol")?;
    let state = entry(input, module, f)?;
    let blocks = f
        .blocks
        .iter()
        .map(|b| (b.label.as_str(), b.instructions.as_slice()))
        .collect::<BTreeMap<_, _>>();
    require(blocks.len() == f.blocks.len(), "duplicate LLVM label")?;
    let mut interpreter = Interpreter {
        input,
        module,
        blocks,
        seen: BTreeSet::new(),
        boundaries: BTreeSet::new(),
        budget: 128,
    };
    let first = f.blocks.first().ok_or("empty LLVM definition")?;
    let tree = interpreter.walk(state, &first.label, "", false)?;
    require(
        interpreter.seen.len() == f.blocks.len(),
        "unaccounted LLVM block",
    )?;
    Ok((
        tree,
        interpreter.seen.into_iter().collect(),
        interpreter.boundaries.into_iter().collect(),
    ))
}
