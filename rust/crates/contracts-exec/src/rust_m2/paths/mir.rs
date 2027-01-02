use super::*;

fn idx(v: &Value) -> Check<usize> {
    v.as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or("invalid MIR index".into())
}
fn array(v: &Value) -> Check<&[Value]> {
    v.as_array()
        .map(Vec::as_slice)
        .ok_or("expected MIR array".into())
}

#[derive(Clone)]
enum Local {
    Word(String),
    Shift(u32),
    Bool(String),
    Checked([Option<String>; 2]),
}

impl Local {
    fn word(self) -> Check<String> {
        match self {
            Self::Word(n) => Ok(n),
            _ => Err("expected u64".into()),
        }
    }
    fn boolean(self) -> Check<String> {
        match self {
            Self::Bool(v) => Ok(v),
            _ => Err("expected bool".into()),
        }
    }
}

#[derive(Clone)]
struct State<'a> {
    input: &'a Input,
    locals: Vec<Option<Local>>,
    live: Vec<bool>,
    memory: Memory,
    path: BTreeSet<usize>,
    dropped: bool,
}
impl State<'_> {
    fn read(&mut self, v: &Value) -> Check<Local> {
        if let Some(n) = v["u64"].as_u64() {
            return Ok(Local::Word(n.to_string()));
        }
        if v["type"] == "i64" {
            return Ok(Local::Word(
                v["bits"].as_u64().ok_or("invalid signed bits")?.to_string(),
            ));
        }
        if let Some(n) = v["u32"]
            .as_u64()
            .or_else(|| (v["type"] == "i32").then(|| v["bits"].as_u64()).flatten())
        {
            return Ok(Local::Shift(
                n.try_into().map_err(|_| "invalid shift bits")?,
            ));
        }
        let moved = v.get("move").is_some();
        let place = array(if moved { &v["move"] } else { &v["copy"] })?;
        match place {
            [a, star, f] if self.input.referent.is_some() && *a == 1 && *star == "*" && !moved => {
                Ok(Local::Word(
                    self.memory.0.get(idx(f)?).ok_or("invalid field")?.clone(),
                ))
            }
            [n] => {
                let value = self.locals.get_mut(idx(n)?).ok_or("unknown scalar")?;
                if moved { value.take() } else { value.clone() }
                    .ok_or("uninitialized scalar".into())
            }
            [n, f] => {
                let Some(Some(Local::Checked(pair))) = self.locals.get_mut(idx(n)?) else {
                    return Err("not a checked pair".into());
                };
                let field = idx(f)?;
                let value = pair.get_mut(field).ok_or("unknown checked field")?;
                let term = if moved { value.take() } else { value.clone() }
                    .ok_or("moved checked field")?;
                Ok(if field == 1 {
                    Local::Bool(term)
                } else {
                    Local::Word(term)
                })
            }
            _ => Err("unsupported MIR place".into()),
        }
    }

    fn value(&mut self, v: &Value) -> Check<Local> {
        if let Some(cast) = v["cast"].as_str() {
            let x = self.read(&v["operand"])?;
            return match (cast, x) {
                ("i64 as u64" | "u64 as i64", x @ Local::Word(_))
                | ("i32 as u32", x @ Local::Shift(_)) => Ok(x),
                _ => Err("unsupported MIR cast".into()),
            };
        }
        let Some(op) = v["operation"].as_str() else {
            return self.read(v);
        };
        if let [operand] = array(&v["args"])? {
            let a = self.read(operand)?.word()?;
            require(
                matches!(v["type"].as_str(), Some("u64" | "i64")) && a.len() < 2048,
                "invalid unary MIR operand",
            )?;
            return Ok(Local::Word(match op {
                "Not" => format!("(bit_xor {a} 18446744073709551615)"),
                "Neg" if v["type"] == "i64" => negate(&a),
                _ => return Err("unknown MIR unary operator".into()),
            }));
        }
        let [left, right] = array(&v["args"])? else {
            return Err("not a binary operation".into());
        };
        let lhs = self.read(left)?;
        let rhs = self.read(right)?;
        if let (Local::Shift(a), Local::Shift(b)) = (&lhs, &rhs) {
            require(
                op == "Lt" && v["type"] == "u32" && a < b,
                "undischarged constant shift bound",
            )?;
            return Ok(Local::Bool("true".into()));
        }
        let a = lhs.word()?;
        let b = match rhs {
            Local::Shift(k) if matches!(op, "Shl" | "Shr") => k.to_string(),
            value => value.word()?,
        };
        let unsigned = v["type"] == "u64";
        require(
            (unsigned || v["type"] == "i64") && a.len() + b.len() < 2048,
            "unsupported MIR operand type or size",
        )?;
        Ok(match op {
            "BitXor" => Local::Word(format!("(bit_xor {a} {b})")),
            "BitAnd" => Local::Word(format!("(bit_and {a} {b})")),
            "BitOr" => Local::Word(format!("(bit_or {a} {b})")),
            "Shl" => Local::Word(shift("shl", &a, &b)?),
            "Shr" => Local::Word(shift(if unsigned { "lshr" } else { "ashr" }, &a, &b)?),
            "Lt" if unsigned => Local::Bool(format!("(ltb {a} {b})")),
            "Gt" if unsigned => Local::Bool(format!("(ltb {b} {a})")),
            "Eq" => Local::Bool(format!("(eqb {a} {b})")),
            "Add" => Local::Word(add(&a, &b)),
            "AddWithOverflow" if unsigned => {
                let sum = add(&a, &b);
                // Unsigned carry iff the wrapped sum is below the first addend.
                let carry = format!("(ltb {sum} {a})");
                Local::Checked([Some(sum), Some(carry)])
            }
            _ => return Err(format!("unsupported optimized MIR operation {op}")),
        })
    }

    fn walk(
        mut self,
        bb: usize,
        cleanup: bool,
        seen: &mut BTreeSet<usize>,
        fuel: &mut usize,
    ) -> Check<String> {
        *fuel = fuel.checked_sub(1).ok_or("MIR path budget")?;
        let g = &self.input.optimized;
        let b = &g["blocks"][bb];
        require(
            self.path.insert(bb) && idx(&b["block"])? == bb && b["cleanup"] == cleanup,
            "invalid MIR edge or cycle",
        )?;
        seen.insert(bb);
        let mut events = Vec::new();
        for s in array(&b["statements"])? {
            if let Some(v) = s.get("storage_live").or_else(|| s.get("storage_dead")) {
                let id = idx(v)?;
                let new = s.get("storage_live").is_some();
                let live = self.live.get_mut(id).ok_or("unknown storage slot")?;
                require(
                    *live != new && id > idx(&g["arguments"])?,
                    "invalid storage marker",
                )?;
                *live = new;
                self.locals[id] = None;
                continue;
            }
            let value = self.value(&s["value"])?;
            match array(&s["dest"])? {
                [n] => {
                    let id = idx(n)?;
                    let ty = match &value {
                        Local::Word(_) if g["types"][id] == "i64" => "i64",
                        Local::Word(_) => "u64",
                        Local::Shift(_) => "u32",
                        Local::Bool(_) => "bool",
                        Local::Checked(_) => "(u64, bool)",
                    };
                    require(
                        g["types"][id] == ty
                            && self.live.get(id) == Some(&true)
                            && !(id == 3 && self.input.interactions.owner.is_some()),
                        "mistyped MIR write or dead storage",
                    )?;
                    self.locals[id] = Some(value);
                }
                [a, star, field] if self.input.referent.is_some() && *a == 1 && *star == "*" => {
                    self.memory.store(idx(field)?, value.word()?, &mut events)?
                }
                _ => return Err("unsupported MIR write".into()),
            }
        }
        let edges = array(&b["successors"])?;
        let exit = match b["kind"].as_str() {
            Some("switch") if b["boolean"] == true => {
                let [case] = array(&b["cases"])? else {
                    return Err("unsupported switch".into());
                };
                require(
                    case["value"] == 0 && edges == [case["target"].clone(), b["otherwise"].clone()],
                    "wrong switch edges",
                )?;
                let cond = self.read(&b["discr"])?.boolean()?;
                let yes = self
                    .clone()
                    .walk(idx(&b["otherwise"])?, cleanup, seen, fuel)?;
                let no = self.walk(idx(&case["target"])?, cleanup, seen, fuel)?;
                branch(&cond, yes, no)
            }
            Some("goto") if edges.len() == 1 => self.walk(idx(&edges[0])?, cleanup, seen, fuel)?,
            Some("assert") if !cleanup && b["expected"] == true => {
                require(
                    self.read(&b["condition"])?.boolean()? == "true"
                        && b["on_panic"] == "resume"
                        && edges == [b["normal"].clone()],
                    "unresolved shift assertion",
                )?;
                self.walk(idx(&b["normal"])?, false, seen, fuel)?
            }
            Some("assert") if !cleanup && b["expected"] == false => {
                let event = if self.input.interactions.checked_add_blocks.contains(&bb) {
                    "overflowedWord"
                } else if self.input.interactions.checked_neg_blocks.contains(&bb) {
                    "negatedMinimum"
                } else {
                    return Err("unsupported MIR assertion".into());
                };
                let cond = self.read(&b["condition"])?.boolean()?;
                let target = &b["on_panic"];
                let failure = if target == "resume" {
                    require(edges == [b["normal"].clone()], "unexpected unwind edge")?;
                    self.memory.exit("resumedWord")
                } else {
                    require(
                        edges == [b["normal"].clone(), target.clone()],
                        "wrong unwind edge",
                    )?;
                    self.clone().walk(idx(target)?, true, seen, fuel)?
                };
                let success = self.walk(idx(&b["normal"])?, false, seen, fuel)?;
                branch(&cond, format!("({event} {failure})"), success)
            }
            Some("drop") => {
                require(
                    !self.dropped
                        && self
                            .input
                            .interactions
                            .owner
                            .as_deref()
                            .is_some_and(|ty| b["drop_type"] == ty)
                        && array(&b["place"])? == [Value::from(3)]
                        && edges == [b["normal"].clone()]
                        && b["on_panic"] == if cleanup { "abort" } else { "resume" },
                    "wrong drop or cleanup continuation",
                )?;
                self.dropped = true;
                let panic = self.memory.exit(if cleanup {
                    "terminatedWord"
                } else {
                    "resumedWord"
                });
                let normal = self.walk(idx(&b["normal"])?, cleanup, seen, fuel)?;
                format!("(droppedWord owner {normal} {panic})")
            }
            Some("return") if edges.is_empty() && !cleanup => {
                let ret = self.locals[0].clone().ok_or("absent return")?.word()?;
                self.memory.exit(&format!("returnedWord {ret}"))
            }
            Some("unwind") if edges.is_empty() && cleanup => self.memory.exit("resumedWord"),
            _ => return Err(format!("unsupported terminator in MIR block {bb}")),
        };
        wrap(events, exit)
    }
}

pub(super) fn execute(input: &Input) -> Check<(String, Vec<usize>)> {
    let g = &input.optimized;
    let types = array(&g["types"])?;
    let layouts = array(&g["layouts"])?;
    let owner = input.interactions.owner.as_deref();
    let n = idx(&g["arguments"])?;
    let blocks = array(&g["blocks"])?;
    require(
        types.len() > n
            && types.len() == layouts.len()
            && (if input.referent.is_some() {
                n == 2 + usize::from(owner.is_some())
                    && types[0] == "u64"
                    && types[1] == "&mut (u64, u64)"
                    && types[2] == "u64"
                    && owner.is_none_or(|name| types[3] == name)
            } else {
                (1..=2).contains(&n)
                    && owner.is_none()
                    && types[..=n]
                        .iter()
                        .all(|t| matches!(t.as_str(), Some("i64" | "u64")))
            })
            && (1..=32).contains(&blocks.len()),
        "unsupported MIR signature or block count",
    )?;
    let mut live = vec![true; types.len()];
    for (index, (t, l)) in types.iter().zip(layouts).enumerate() {
        let (size, align) = match t.as_str() {
            Some("bool") => (1, 1),
            Some("(u64, bool)") if array(&l["offsets"])? == [Value::from(0), Value::from(8)] => {
                (16, 8)
            }
            Some("u64" | "i64") => (8, 8),
            Some("u32") => (4, 4),
            _ if index == 1 || index == 3 && owner.is_some() => (8, 8),
            _ => return Err("unsupported MIR local type".into()),
        };
        require(
            l["size"] == size && l["align"] == align,
            "MIR local layout mismatch",
        )?;
    }
    for b in blocks {
        for s in array(&b["statements"])? {
            if let Some(slot) = s.get("storage_live").or_else(|| s.get("storage_dead")) {
                *live.get_mut(idx(slot)?).ok_or("bad storage index")? = false;
            }
        }
    }
    let mut locals = vec![None; types.len()];
    if input.referent.is_some() {
        locals[2] = Some(Local::Word("arg".into()));
    } else {
        locals[1] = Some(Local::Word("x".into()));
        if n == 2 {
            locals[2] = Some(Local::Word("y".into()));
        }
    }
    let state = State {
        input,
        locals,
        live,
        memory: Memory::initial(),
        path: BTreeSet::new(),
        dropped: false,
    };
    let mut seen = BTreeSet::new();
    let tree = state.walk(0, false, &mut seen, &mut 128)?;
    require(
        seen.len() == blocks.len(),
        "unaccounted optimized MIR block",
    )?;
    Ok((tree, seen.into_iter().collect()))
}
