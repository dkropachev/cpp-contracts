//! Independent LLVM transitions for three additional ABI shapes. Keep the
//! header exact because the common parser skips unknown attribute tokens.
use super::*;
use crate::llvm_ir::{InstOperands as Op, LlvmFunction, LlvmInstruction, LlvmModule};

#[derive(Clone, PartialEq, Eq, Debug)]
enum V {
    Word(String),
    Test(String, Option<u64>),
    Slice,
    Bytes,
    End,
    Cursor,
    Next,
    Frame,
    Table,
    Slot(usize),
    Method(usize),
}

#[derive(Clone, Default)]
struct State {
    vars: BTreeMap<String, V>,
    guards: BTreeMap<String, bool>,
    path: BTreeSet<String>,
    stored: Option<String>,
    state_limit: Option<u64>,
    read: bool,
    step: bool,
}
impl State {
    fn put(&mut self, i: &LlvmInstruction, v: V) -> Check<()> {
        let name = i.dest.as_ref().ok_or("missing SSA destination")?;
        require(
            self.vars.insert(name.clone(), v).is_none(),
            "non-SSA result",
        )
    }
    fn get(&self, k: &str) -> Check<V> {
        if let Ok(n) = k.parse::<i64>() {
            return Ok(V::Word((n as u64).to_string()));
        }
        self.vars
            .get(k)
            .cloned()
            .ok_or_else(|| format!("undefined SSA input {k}"))
    }
    fn word(&self, k: &str) -> Check<String> {
        let V::Word(v) = self.get(k)? else {
            return Err("expected initialized word".into());
        };
        Ok(v)
    }
    fn eval(
        &mut self,
        i: &LlvmInstruction,
        from: &str,
        abi: Abi,
        events: &mut Vec<String>,
    ) -> Check<()> {
        let v = match &i.operands {
            Op::Phi { ty, incoming } if ty == "i64" => {
                let mut vs = incoming.iter().filter(|v| v.block == from);
                let x = vs.next().ok_or("missing phi input")?;
                require(vs.next().is_none(), "duplicate phi input")?;
                V::Word(self.word(&x.value)?)
            }
            Op::BinOp { ty, lhs, rhs } if ty == "i64" => {
                let (a, b) = (self.word(lhs)?, self.word(rhs)?);
                if abi == Abi::Slice && i.opcode == "shl" && a == "n" && b == "3" {
                    // The signature bounds n by 2^60 - 1. Scaling by 8
                    // is therefore representable even with nsw and nuw.
                    V::Bytes
                } else if abi == Abi::Poll && i.opcode == "add" && a == "x" {
                    let delta = b.parse::<u64>().map_err(|_| "variable state increment")?;
                    if !i.flags.is_empty() {
                        require(
                            self.state_limit.is_some_and(|bound| {
                                bound > 0
                                    && (bound - 1)
                                        .checked_add(delta)
                                        .is_some_and(|last| last <= i64::MAX as u64)
                            }),
                            "unproved poll increment flags",
                        )?;
                    }
                    V::Word(add(&a, &b))
                } else {
                    require(
                        abi == Abi::Slice && i.flags.is_empty(),
                        "unsupported arithmetic flags",
                    )?;
                    V::Word(scan_op(&i.opcode, &a, &b)?)
                }
            }
            Op::Gep {
                base_type,
                ptr_type,
                ptr,
                indices,
            } if base_type == "i8" && ptr_type == "ptr" => {
                let [idx] = indices.as_slice() else {
                    return Err("multi-index address".into());
                };
                require(idx.ty == "i64", "wrong address index width")?;
                match (self.get(ptr)?, self.get(&idx.value)?) {
                    (V::Slice, V::Bytes) => V::End,
                    (V::Cursor, V::Word(k)) if k == "8" => V::Next,
                    (V::Table, V::Word(k)) => {
                        let offset = k.parse::<usize>().map_err(|_| "variable dispatch slot")?;
                        require(offset >= 24 && offset % 8 == 0, "invalid vtable offset")?;
                        V::Slot(offset)
                    }
                    _ => return Err("wrong buffer stride or vtable index".into()),
                }
            }
            Op::Load {
                ty,
                ptr_type,
                ptr,
                align: Some(8),
                ordering: None,
                syncscope: None,
            } if ptr_type == "ptr" => match self.get(ptr)? {
                V::Cursor if ty == "i64" && self.step && !self.read => {
                    self.read = true;
                    events.push("readWord i".into());
                    V::Word("elem".into())
                }
                V::Frame if ty == "i64" => {
                    V::Word(self.stored.clone().unwrap_or_else(|| "x".into()))
                }
                V::Slot(off) if ty == "ptr" => V::Method(off),
                _ => return Err("unsupported load".into()),
            },
            Op::Store {
                value_type,
                value,
                ptr_type,
                ptr,
                align: Some(8),
                ordering: None,
                syncscope: None,
            } if ptr_type == "ptr" && value_type == "i64" && self.get(ptr)? == V::Frame => {
                let word = self.word(value)?;
                events.push(format!("storedWord 0 {word}"));
                self.stored = Some(word);
                return Ok(());
            }
            Op::ICmp {
                predicate,
                ty,
                lhs,
                rhs,
            } => {
                if ty == "ptr" {
                    require(
                        predicate == "eq" && self.get(lhs)? == V::Next && self.get(rhs)? == V::End,
                        "unrelated pointer comparison",
                    )?;
                    V::Test(LAST.into(), None)
                } else {
                    require(ty == "i64", "wrong comparison width")?;
                    let (a, b) = (self.word(lhs)?, self.word(rhs)?);
                    let bound = if a == "x" && predicate == "ult" {
                        b.parse().ok()
                    } else {
                        None
                    };
                    let term = match predicate.as_str() {
                        "eq" => format!("(eqb {a} {b})"),
                        "ult" => format!("(ltb {a} {b})"),
                        _ => return Err("unsupported integer comparison".into()),
                    };
                    V::Test(term, bound)
                }
            }
            _ => return Err(format!("unsupported extended LLVM instruction {}", i.raw)),
        };
        self.put(i, v)
    }
}

fn clean(i: &LlvmInstruction, abi: Abi) -> Check<()> {
    require(
        i.flags.iter().all(|f| {
            matches!(
                (i.opcode.as_str(), f.as_str()),
                ("shl" | "add", "nsw" | "nuw")
                    | ("getelementptr", "inbounds" | "nuw")
                    | ("call", "tail")
            )
        }) && i.metadata.iter().all(|(k, _)| {
            i.opcode == "load"
                && (k == "!noundef"
                    || abi == Abi::Dispatch && matches!(k.as_str(), "!invariant.load" | "!nonnull"))
        }),
        "unsupported flag or metadata",
    )
}

struct Interp<'a> {
    abi: Abi,
    blocks: BTreeMap<&'a str, &'a [LlvmInstruction]>,
    seen: BTreeSet<String>,
    header: Option<&'a str>,
    header_state: Option<State>,
    budget: usize,
}

impl Interp<'_> {
    // The pointer phi and the carried word are live at the cut. Their
    // incoming values must come from the actual predecessor, including
    // on the edge back to the header. All other live values are invariant.
    fn cut(&mut self, mut s: State, from: &str, block: &[LlvmInstruction]) -> Check<String> {
        let [a, b, ..] = block else {
            return Err("absent loop phis".into());
        };
        let mut word = None;
        let mut ptr = None;
        for phi in [a, b] {
            let Op::Phi { ty, incoming } = &phi.operands else {
                return Err("missing induction phi".into());
            };
            let mut inputs = incoming.iter().filter(|v| v.block == from);
            let value = s.get(&inputs.next().ok_or("absent induction input")?.value)?;
            require(
                incoming.len() == 2 && inputs.next().is_none(),
                "ambiguous induction edge",
            )?;
            match (ty.as_str(), value) {
                ("i64", V::Word(v)) => word = Some((phi, v)),
                ("ptr", v) if v == if s.step { V::Next } else { V::Slice } => ptr = Some(phi),
                _ => return Err("non-inductive loop cursor or accumulator".into()),
            }
        }
        let (acc, value) = word.ok_or("absent accumulator")?;
        let cursor = ptr.ok_or("absent induction pointer")?;
        if s.step {
            require(
                s.read && s.guards.get(LAST) == Some(&false),
                "missing read or unchecked backedge",
            )?;
            Ok(format!("(scanWord (i + 1) {value})"))
        } else {
            require(
                s.guards.get(EMPTY) == Some(&false) && self.header_state.is_none(),
                "unguarded or multiple slice entries",
            )?;
            s.path.clear();
            s.step = true;
            s.put(cursor, V::Cursor)?;
            s.put(acc, V::Word("acc".into()))?;
            self.header_state = Some(s);
            Ok(format!("(scanWord 0 {value})"))
        }
    }

    fn walk(&mut self, mut s: State, label: &str, from: &str, start_step: bool) -> Check<String> {
        self.budget = self.budget.checked_sub(1).ok_or("LLVM path budget")?;
        let mut block = *self.blocks.get(label).ok_or("unknown LLVM block")?;
        if self.header == Some(label) {
            if !start_step {
                return self.cut(s, from, block);
            }
            block = block.get(2..).ok_or("missing loop instructions")?;
        }
        require(s.path.insert(label.into()), "unresolved LLVM cycle")?;
        self.seen.insert(label.into());
        let (last, body) = block.split_last().ok_or("empty LLVM block")?;
        let mut events = Vec::new();
        for i in body {
            s.eval(i, from, self.abi, &mut events)?;
        }
        let exit = match &last.operands {
            Op::BrCond {
                condition,
                true_target,
                false_target,
            } => {
                let V::Test(guard, bound) = s.get(condition)? else {
                    return Err("unknown LLVM condition".into());
                };
                let mut yes = s.clone();
                yes.state_limit = bound.or(yes.state_limit);
                yes.guards.insert(guard.clone(), true);
                s.guards.insert(guard.clone(), false);
                branch(
                    &guard,
                    self.walk(yes, true_target, label, false)?,
                    self.walk(s, false_target, label, false)?,
                )
            }
            Op::BrUncond { target } => self.walk(s, target, label, false)?,
            Op::Ret {
                ty: Some(t),
                value: Some(v),
            } if self.abi == Abi::Slice && t == "i64" => finish(&s.word(v)?),
            Op::Ret {
                ty: Some(t),
                value: Some(v),
            } if self.abi == Abi::Poll && t == "i1" => {
                let V::Test(g, _) = s.get(v)? else {
                    return Err("wrong poll tag".into());
                };
                format!("(pollWord {g} {})", s.stored.as_deref().unwrap_or("x"))
            }
            _ => return Err(format!("unknown LLVM terminator {}", last.raw)),
        };
        wrap(events, exit)
    }
}

fn dispatch(
    f: &LlvmFunction,
    m: &LlvmModule,
    mut s: State,
) -> Check<(Actions, Vec<String>, Option<usize>)> {
    let [block] = f.blocks.as_slice() else {
        return Err("multiple dispatch blocks".into());
    };
    let [gep, load, call, ret] = block.instructions.as_slice() else {
        return Err("dispatch must be a pure tail transfer".into());
    };
    let mut events = Vec::new();
    for i in [gep, load] {
        s.eval(i, "", Abi::Dispatch, &mut events)?
    }
    let Op::Call {
        is_indirect: true,
        callee,
        ret_type,
        is_inline_asm: false,
        has_operand_bundle: false,
        ..
    } = &call.operands
    else {
        return Err("expected indirect call".into());
    };
    let V::Method(offset) = s.get(callee)? else {
        return Err("wrong dispatch target".into());
    };
    let ptr = &f.params[0].name;
    let arg = &f.params[2].name;
    let result = call.dest.as_ref().ok_or("discarded call result")?;
    let transfer = format!(
        "{result} = tail call noundef i64 {callee}(ptr noundef nonnull {ptr}, i64 noundef {arg}) "
    );
    let group = call
        .raw
        .strip_prefix(&transfer)
        .ok_or("changed virtual call convention or operands")?;
    require(
        ret_type == "i64"
            && ret.raw == format!("ret i64 {result}")
            && m.attribute_groups
                .get(group)
                .is_some_and(|a| a == &["inlinehint"]),
        "changed call effects or continuation",
    )?;
    let n = f.params[1]
        .attr_usize("dereferenceable")
        .ok_or("unknown vtable extent")?;
    require(
        offset.checked_add(8).is_some_and(|end| end <= n),
        "method outside vtable",
    )?;
    Ok((
        Actions {
            entry: format!("(transferWord {offset} arg)"),
            step: None,
        },
        vec![block.label.clone()],
        Some(offset),
    ))
}

pub(super) fn execute(e: &Extra) -> Check<(Actions, Vec<String>, Option<usize>)> {
    let a = &e.emitted;
    require(
        a.body_sha256 == sha256_bytes(a.body.as_bytes())
            && is_valid_sha256_hex(&e.source_sha256)
            && e.settings["cpu"] == "x86-64"
            && e.settings["features"] == ""
            && e.settings["target_layout"] == RUST_X86_64_LINUX_DATALAYOUT,
        "wrong machine target or LLVM digest",
    )?;
    let module = parse_llvm_ir(&format!("{}\n{}", a.context, a.body)).map_err(|x| x.to_string())?;
    require(
        module.target_triple.as_deref() == Some(REQUIRED_TARGET_TRIPLE)
            && module.target_datalayout.as_deref() == Some(RUST_X86_64_LINUX_DATALAYOUT)
            && module.source_filename.as_ref() == Some(&a.unit)
            && module.functions.len() == 1
            && module.module_asm.is_empty()
            && module.aliases.is_empty(),
        "wrong module identity or layout",
    )?;
    let f = module
        .functions
        .get(&a.symbol)
        .ok_or("absent LLVM definition")?;
    let abi = e.origin.abi;
    let mut s = State::default();
    let (ret, signature) = match abi {
        Abi::Slice => (
            "i64",
            vec![
                ("ptr noalias nofree noundef nonnull readonly align 8 captures(address)", Some(V::Slice)),
                ("i64 noundef range(i64 0, 1152921504606846976)", Some(V::Word("n".into()))),
                ("i64 noundef", Some(V::Word("arg".into()))),
            ],
        ),
        Abi::Dispatch => (
            "i64",
            vec![
                ("ptr noundef nonnull", None),
                ("ptr noalias nofree noundef readonly align 8 captures(none) dereferenceable(32)", Some(V::Table)),
                ("i64 noundef", Some(V::Word("arg".into()))),
            ],
        ),
        Abi::Poll => (
            "zeroext i1",
            vec![
                ("ptr noalias nofree noundef align 8 captures(none) dereferenceable(8)", Some(V::Frame)),
                ("ptr noalias nofree noundef readnone align 8 captures(none) dereferenceable(32)", None),
            ],
        ),
        _ => return Err("unknown extended ABI".into()),
    };
    require(
        f.params.len() == signature.len() && f.blocks.len() <= 24,
        "wrong argument count or oversized body",
    )?;
    let mut args = Vec::new();
    for (param, (attrs, init)) in f.params.iter().zip(signature) {
        args.push(format!("{attrs} {}", param.name));
        if let Some(v) = init {
            s.vars.insert(param.name.clone(), v);
        }
    }
    let [group] = f.attr_group_refs.as_slice() else {
        return Err("expected one function attribute group".into());
    };
    let mut header = format!(
        "define noundef {ret} @{}({}) unnamed_addr {group}",
        f.name,
        args.join(", ")
    );
    for (k, v) in &f.metadata {
        require(k == "!guid", "unsupported function metadata")?;
        header.push_str(&format!(" {k} {v}"))
    }
    header.push_str(" {");
    require(
        f.raw_header == header && f.calling_conv == "ccc",
        "unsupported LLVM ABI or attributes",
    )?;
    for attr in module
        .attribute_groups
        .get(group)
        .ok_or("missing function attributes")?
    {
        require(
            matches!(
                attr.as_str(),
                "nonlazybind"
                    | "uwtable"
                    | "noinline"
                    | "\"target-cpu\"=\"x86-64\""
                    | "\"probe-stack\"=\"inline-asm\""
            ) || abi != Abi::Dispatch
                && matches!(
                    attr.as_str(),
                    "nofree" | "norecurse" | "nosync" | "nounwind" | "mustprogress" | "willreturn"
                )
                || abi == Abi::Slice && attr == "memory(argmem: read)"
                || abi == Abi::Poll && attr == "memory(argmem: readwrite)",
            "unsupported function effects",
        )?;
    }
    for i in f.all_instructions() {
        clean(i, abi)?
    }
    if abi == Abi::Dispatch {
        return dispatch(f, &module, s);
    }
    let mut blocks = BTreeMap::new();
    let mut header = None;
    for b in &f.blocks {
        require(
            blocks
                .insert(b.label.as_str(), b.instructions.as_slice())
                .is_none(),
            "duplicate LLVM label",
        )?;
        if b.instructions
            .iter()
            .any(|i| matches!(&i.operands,Op::Phi{ty,..} if ty=="ptr"))
        {
            require(
                abi == Abi::Slice && header.replace(b.label.as_str()).is_none(),
                "ambiguous loop header",
            )?;
        }
    }
    require(
        header.is_some() == (abi == Abi::Slice),
        "missing slice induction",
    )?;
    let mut interp = Interp {
        abi,
        blocks,
        header,
        seen: BTreeSet::new(),
        header_state: None,
        budget: 64,
    };
    let entry = interp.walk(
        s,
        &f.blocks.first().ok_or("empty LLVM body")?.label,
        "",
        false,
    )?;
    let step = if let Some(h) = header {
        let init = interp.header_state.take().ok_or("missing loop entry")?;
        Some(interp.walk(init, h, "", true)?)
    } else {
        None
    };
    require(
        interp.seen.len() == f.blocks.len(),
        "unaccounted LLVM blocks",
    )?;
    Ok((
        Actions { entry, step },
        interp.seen.into_iter().collect(),
        None,
    ))
}
