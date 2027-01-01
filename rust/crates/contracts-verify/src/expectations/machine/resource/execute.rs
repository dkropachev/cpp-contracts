//! Interpret resolved object operations on a single resource. Each trace
//! represents an interval of initial counts. Reads and writes must be
//! uniform throughout that interval, including all intermediate updates.
use super::*;
use contracts_frontend_cpp::transitions::effects::{Effect, Term};
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Object {
    Resource,
    Destination,
    Peer,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Item {
    Unit,
    Object(Object),
    Pointer(bool),
    Flag(bool),
    Counter,
    Optional,
    Contained,
    NewValue,
    Engaged,
    Observer(String),
    Handle,
    Empty,
    Owner(bool),
    Exception,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub(super) struct State {
    pub lo: i128,
    pub hi: i128,
    pub delta: i128,
    pub guards: Vec<(i128, bool)>,
    pub updates: Vec<i128>,
    pub closed: bool,
    pub ready: bool,
    pub dest: bool,
    pub peer: bool,
    pub raised: bool,
    pub result: Option<bool>,
    pub returned_handle: bool,
    pub signals: usize,
    pub trace: Vec<Value>,
    pub boundaries: Vec<String>,
}

impl State {
    pub fn input(role: Role, lo: i128, hi: i128, closed: bool, live: bool) -> Self {
        Self {
            lo,
            hi,
            delta: 0,
            guards: vec![],
            updates: vec![],
            closed,
            ready: closed && hi == 0,
            dest: role == Role::Release && live,
            peer: matches!(role, Role::Transfer | Role::Retain) && live,
            raised: false,
            result: None,
            returned_handle: false,
            signals: 0,
            trace: vec![],
            boundaries: vec![],
        }
    }

    pub fn run(&mut self, model: &Model, program: &Program, role: Role) -> Result<(), String> {
        use Item::*;
        let (object, params) = match role {
            Role::Transfer | Role::Retain => {
                (self::Object::Destination, vec![Object(self::Object::Peer)])
            }
            Role::Acquire => (
                self::Object::Destination,
                vec![Object(self::Object::Resource)],
            ),
            Role::Release => (self::Object::Destination, vec![]),
            _ => (self::Object::Resource, vec![]),
        };
        let mut runner = Runner {
            model,
            program,
            state: self,
            stack: BTreeSet::new(),
            steps: 0,
        };
        let v = runner.call(&program.entry, object, params)?;
        if self.raised {
            if !matches!(role, Role::Admit | Role::Factory) {
                return Err("exception in nonthrowing operation".into());
            }
            // Failed construction does not create a live destination.
            self.dest = false;
            self.result = Some(false);
            return Ok(());
        }
        match (role, v) {
            (Role::Admit, Unit) => self.result = Some(true),
            (Role::Factory | Role::OptionalFactory, Owner(b)) => self.result = Some(b),
            (Role::OptionalFactory, Empty) => self.result = Some(false),
            (Role::OptionalFactory | Role::Factory, _) => return Err("missing owner return".into()),
            (Role::Attempt, Flag(b)) => self.result = Some(b),
            (Role::Seal, Handle) => self.returned_handle = true,
            (Role::Seal, _) => return Err("missing observable handle".into()),
            (_, Unit) if role != Role::Attempt => (),
            _ => return Err("incompatible resource result".into()),
        }
        Ok(())
    }
}

struct Frame {
    object: Object,
    locals: BTreeMap<u64, Item>,
    returned: Option<Item>,
}
struct Runner<'a> {
    model: &'a Model,
    program: &'a Program,
    state: &'a mut State,
    stack: BTreeSet<String>,
    steps: usize,
}

impl Runner<'_> {
    fn call(&mut self, symbol: &str, object: Object, params: Vec<Item>) -> Result<Item, String> {
        let p = self.program;
        let f = p
            .functions
            .get(symbol)
            .ok_or_else(|| format!("unresolved helper {symbol}"))?;
        let owner = if object == Object::Resource {
            &self.model.resource
        } else {
            &self.model.owner
        };
        if f.owner != *owner || self.stack.len() > 16 || !self.stack.insert(symbol.into()) {
            return Err(format!("invalid receiver or recursion for {symbol}"));
        }
        self.state
            .trace
            .push(json!({"call":symbol,"offset":f.offset}));
        let mut frame = Frame {
            object,
            locals: BTreeMap::new(),
            returned: None,
        };
        let mut args = params.into_iter();
        for term in &f.body {
            if let Effect::Parameter(pos) = term.effect {
                let value = args.next().ok_or("missing argument")?;
                frame.locals.insert(pos, value);
            } else {
                self.eval(&mut frame, term)?;
            }
            if frame.returned.is_some() || self.state.raised {
                break;
            }
        }
        if args.next().is_some() {
            return Err("extra argument".into());
        }
        self.stack.remove(symbol);
        Ok(frame.returned.unwrap_or(Item::Unit))
    }

    fn flag(&mut self, frame: &mut Frame, t: &Term) -> Result<bool, String> {
        match self.eval(frame, t)? {
            Item::Pointer(b) | Item::Flag(b) => Ok(b),
            Item::Counter => {
                let s = &mut self.state;
                if s.lo + s.delta > 0 {
                    s.guards.push((s.delta, true));
                    Ok(true)
                } else if s.hi + s.delta == 0 {
                    s.guards.push((s.delta, false));
                    Ok(false)
                } else {
                    Err("counter test crosses interval boundary".into())
                }
            }
            _ => Err(format!("unsupported condition at {}", t.span)),
        }
    }

    fn field(&self, object: Object, name: &str) -> Result<Item, String> {
        let m = self.model;
        if name == m.pointer {
            return match object {
                Object::Destination => Ok(Item::Pointer(self.state.dest)),
                Object::Peer => Ok(Item::Pointer(self.state.peer)),
                _ => Err("invalid owner pointer base".into()),
            };
        }
        if object == Object::Resource {
            if name == m.counter {
                return Ok(Item::Counter);
            }
            if name == m.status {
                return Ok(Item::Optional);
            }
        }
        if m.observers.contains_key(name) {
            return Ok(Item::Observer(name.to_owned()));
        }
        Err(format!("unmodeled resource field {name}"))
    }

    fn receiver(value: Item) -> Result<Object, String> {
        match value {
            Item::Object(o) => Ok(o),
            Item::Pointer(true) => Ok(Object::Resource),
            Item::Pointer(false) => Err("null resource dereference".into()),
            _ => Err("invalid member receiver".into()),
        }
    }

    fn init(&mut self, frame: &mut Frame, name: &str, expr: &Term) -> Result<(), String> {
        use Effect::*;
        if name == self.model.pointer && frame.object == Object::Destination {
            let Item::Pointer(value) = self.eval(frame, expr)? else {
                return Err("invalid pointer initializer".into());
            };
            self.state.dest = value;
        } else if name == self.model.counter && frame.object == Object::Resource {
            let mut init = expr;
            if matches!(expr.effect, DefaultValue) {
                init = expr
                    .args
                    .first()
                    .or(self.program.fields[name].initializer.as_ref())
                    .ok_or("uninitialized counter")?;
            }
            while matches!(&init.effect,Cast(c) if c=="IntegralCast") && init.args.len() == 1 {
                init = &init.args[0];
            }
            if !matches!(&init.effect,Integer(x) if x=="0") {
                return Err("counter must start at zero".into());
            }
            self.state.lo = 0;
            self.state.hi = 0;
            self.state.delta = 0;
        } else if name == self.model.status
            && frame.object == Object::Resource
            && matches!(&expr.effect,Construct(c) if c=="void () noexcept")
            && expr.args.is_empty()
        {
            self.state.closed = false;
            self.state.ready = false;
        } else if self.model.observers.contains_key(name)
            && matches!(&expr.effect, Construct(_))
            && expr.args.is_empty()
        {
            self.state.boundaries.push(format!("construct {name}"));
        } else {
            return Err(format!("unmodeled initialization {name}"));
        }
        self.state
            .trace
            .push(json!({"initialize":name,"span":expr.span}));
        Ok(())
    }

    fn eval(&mut self, frame: &mut Frame, t: &Term) -> Result<Item, String> {
        use Effect::*;
        use Item::{Flag, Pointer, Unit};
        self.steps += 1;
        if self.steps > 1024 {
            return Err("resource expression budget exceeded".into());
        }
        let m = self.model;
        let result = match (&t.effect, t.args.as_slice()) {
            (Sequence, body) => {
                for child in body {
                    self.eval(frame, child)?;
                    if frame.returned.is_some() || self.state.raised {
                        break;
                    }
                }
                Unit
            }
            (Branch, [prefix @ .., test, body]) if prefix.len() <= 1 => {
                for stmt in prefix {
                    self.eval(frame, stmt)?;
                }
                let yes = self.flag(frame, test)?;
                self.state
                    .trace
                    .push(json!({"branch":yes,"span":test.span,"delta":self.state.delta}));
                if yes {
                    self.eval(frame, body)?;
                }
                Unit
            }
            (DoWhile, [body, test]) => {
                self.eval(frame, body)?;
                if self.flag(frame, test)? {
                    return Err("repeating loop".into());
                }
                Unit
            }
            (Conditional, [test, left, right]) => {
                let yes = self.flag(frame, test)?;
                self.state
                    .trace
                    .push(json!({"conditional":yes,"span":test.span}));
                self.eval(frame, if yes { left } else { right })?
            }
            (Return, [v]) => {
                let result = self.eval(frame, v)?;
                frame.returned = Some(result);
                Unit
            }
            (Return, []) => {
                frame.returned = Some(Unit);
                Unit
            }
            (This, []) => Item::Object(frame.object),
            (Read(pos), []) => frame.locals.get(pos).cloned().ok_or("unbound local")?,
            (Local(pos), [init]) => {
                let value = self.eval(frame, init)?;
                if !matches!(value, Pointer(_) | Flag(_)) {
                    return Err("unmodeled local".into());
                }
                frame.locals.insert(*pos, value);
                Unit
            }
            (Initialize(name), [init]) => {
                self.init(frame, name, init)?;
                Unit
            }
            (Delegate(symbol), [peer]) => {
                let arg = self.eval(frame, peer)?;
                self.call(symbol, frame.object, vec![arg])?
            }
            (Member(name), [base]) => {
                let receiver = Self::receiver(self.eval(frame, base)?)?;
                self.field(receiver, name)?
            }
            (Invoke(symbol), [base]) => {
                let receiver = Self::receiver(self.eval(frame, base)?)?;
                self.call(symbol, receiver, vec![])?
            }
            (Standard(op), [arg]) if op == "move" => self.eval(frame, arg)?,
            (Standard(op), [ptr, empty])
                if op == "exchange"
                    && matches!(&ptr.effect,Member(name) if name==&m.pointer)
                    && matches!(ptr.args.as_slice(),[base] if matches!(base.effect,This)) =>
            {
                let saved = self.eval(frame, ptr)?;
                if self.eval(frame, empty)? != Pointer(false) {
                    return Err("unsupported exchange".into());
                }
                match frame.object {
                    Object::Peer => self.state.peer = false,
                    Object::Destination => self.state.dest = false,
                    _ => return Err("unbound exchange".into()),
                }
                self.state
                    .trace
                    .push(json!({"exchange":false,"span":t.span}));
                saved
            }
            (Unary(op), [arg]) if matches!(op.as_str(), "++" | "--") => {
                if self.eval(frame, arg)? != Item::Counter {
                    return Err("unmodeled increment".into());
                }
                let s = &mut self.state;
                s.delta += if op == "++" { 1 } else { -1 };
                s.trace.push(json!({"delta":s.delta,"span":t.span}));
                s.updates.push(s.delta);
                if s.lo + s.delta < 0 || s.hi + s.delta > MAX {
                    return Err("unsigned count may wrap".into());
                }
                Unit
            }
            (Unary(op), [v]) if op == "!" => Flag(!self.flag(frame, v)?),
            (Unary(op), [v])
                if op == "&" && self.eval(frame, v)? == Item::Object(Object::Resource) =>
            {
                Pointer(true)
            }
            (Unary(op), [v]) if op == "*" && matches!(v.effect, This) => Item::Object(frame.object),
            (Binary(op), [a, b]) if op == "," => {
                if self.eval(frame, a)? != Unit || self.state.raised {
                    return Err("unsupported left operand of comma".into());
                }
                self.eval(frame, b)?
            }
            (Binary(op), [a, b]) if op == "&&" => {
                Flag(self.flag(frame, a)? && self.flag(frame, b)?)
            }
            (Binary(op), [a, b]) if op == "||" => {
                Flag(self.flag(frame, a)? || self.flag(frame, b)?)
            }
            (Cast(kind), [arg])
                if matches!(
                    kind.as_str(),
                    "LValueToRValue"
                        | "NoOp"
                        | "ParenExpr"
                        | "ExprWithCleanups"
                        | "MaterializeTemporaryExpr"
                        | "CXXBindTemporaryExpr"
                        | "ConstructorConversion"
                        | "NullToPointer"
                ) =>
            {
                self.eval(frame, arg)?
            }
            (Cast(kind), [arg])
                if matches!(kind.as_str(), "IntegralToBoolean" | "PointerToBoolean") =>
            {
                Flag(self.flag(frame, arg)?)
            }
            (Cast(kind), [arg])
                if kind == "UserDefinedConversion"
                    && t.ty == "bool"
                    && matches!(&arg.effect, ExternalMember(name) if name == "operator bool") =>
            {
                self.eval(frame, arg)?
            }
            (Cast(kind), [arg]) if kind == "UncheckedDerivedToBase" => {
                let value = self.eval(frame, arg)?;
                if !matches!(value, Item::Observer(_)) {
                    return Err("unmodeled base conversion".into());
                }
                value
            }
            (Cast(kind), [arg]) if kind == "ToVoid" => {
                self.eval(frame, arg)?;
                Unit
            }
            (Cast(kind), [arg]) if kind == "ArrayToPointerDecay" && matches!(arg.effect, Text) => {
                Pointer(true)
            }
            (Null, []) => Pointer(false),
            (Integer(v), []) if v == "0" || v == "1" => Flag(v == "1"),
            (Boolean(b), []) => Flag(*b),
            (ExternalMember(op), [base, rest @ ..]) => {
                let receiver = self.eval(frame, base)?;
                match receiver {
                    Item::Optional if op == "operator bool" && rest.is_empty() => {
                        Flag(self.state.closed)
                    }
                    Item::Observer(name) if m.observers[&name].contains(op) => {
                        for arg in rest {
                            if self.eval(frame, arg)? != Item::Object(frame.object) {
                                return Err("unmodeled observer argument".into());
                            }
                        }
                        self.state.boundaries.push(format!("{name}.{op}"));
                        Unit
                    }
                    Item::Contained if op == &m.signal && rest.is_empty() => {
                        if self.state.ready {
                            return Err("signaling an already ready value".into());
                        }
                        self.state.ready = true;
                        self.state.signals += 1;
                        self.state.trace.push(json!({"signal":true,"span":t.span}));
                        Unit
                    }
                    Item::Contained if op == &m.observe && rest.is_empty() => Item::Handle,
                    _ => return Err(format!("unmodeled external call {op}")),
                }
            }
            (ExternalCall { name, signature }, [base])
                if name == "operator->"
                    && signature.ends_with("() noexcept")
                    && self.eval(frame, base)? == Item::Optional =>
            {
                if !self.state.closed {
                    return Err("disengaged resource access".into());
                }
                Item::Contained
            }
            (Virtual { symbol, signature }, [base])
                if symbol == &m.exception_factory
                    && signature == "std::exception_ptr () const"
                    && self.eval(frame, base)? == Item::Object(Object::Resource) =>
            {
                self.state.boundaries.push(symbol.clone());
                Item::Exception
            }
            (Standard(name), [arg])
                if name == "rethrow_exception" && self.eval(frame, arg)? == Item::Exception =>
            {
                self.state.raised = true;
                self.state.trace.push(json!({"rethrow":true,"span":t.span}));
                Unit
            }
            (Standard(name), []) if name == "nullopt" => Item::Empty,
            (Construct(sig), [arg])
                if matches!(
                    sig.as_str(),
                    "void (nullopt_t) noexcept" | "void (const nullopt_t &) noexcept"
                ) && self.eval(frame, arg)? == Item::Empty =>
            {
                Item::Empty
            }
            (Construct(sig), [arg])
                if sig == &m.acquire.signature
                    && (t.ty == m.owner || m.owner.rsplit("::").next() == Some(&t.ty))
                    && self.eval(frame, arg)? == Item::Object(Object::Resource) =>
            {
                self.call(
                    &m.acquire.symbol,
                    Object::Destination,
                    vec![Item::Object(Object::Resource)],
                )?;
                Item::Owner(self.state.dest)
            }
            (Standard(name), [arg])
                if name == "make_optional"
                    && t.ty == format!("std::optional<{}>", m.owner)
                    && self.eval(frame, arg)? == Item::Object(Object::Resource) =>
            {
                self.call(
                    &m.acquire.symbol,
                    Object::Destination,
                    vec![Item::Object(Object::Resource)],
                )?;
                Item::Owner(self.state.dest)
            }
            (Construct(sig), []) if sig == "void () noexcept" && t.ty == m.value_type => {
                Item::NewValue
            }
            (Standard(op), [value])
                if op == "make_optional" && self.eval(frame, value)? == Item::NewValue =>
            {
                Item::Engaged
            }
            (Construct(sig), [])
                if sig == "void () noexcept"
                    && t.ty.strip_prefix("std::").unwrap_or(&t.ty)
                        == format!("optional<{}>", m.value_type) =>
            {
                Item::Empty
            }
            (ExternalCall { name, signature }, [lhs, rhs])
                if name == "operator="
                    && signature
                        == &format!("optional<{0}> &(optional<{0}> &&) noexcept", m.value_type) =>
            {
                let value = self.eval(frame, rhs)?;
                if self.eval(frame, lhs)? != Item::Optional {
                    return Err("unmodeled assignment receiver".into());
                }
                match value {
                    Item::Engaged if !self.state.closed => {
                        self.state.closed = true;
                        self.state.ready = false;
                    }
                    // Reset after fulfillment disengages the status field.
                    // The result of the already signaled handle persists.
                    Item::Empty if self.state.closed && self.state.ready => {
                        self.state.closed = false;
                    }
                    _ => return Err("unsupported completion replacement".into()),
                }
                self.state
                    .trace
                    .push(json!({"engage":self.state.closed,"span":t.span}));
                Unit
            }
            _ => return Err(format!("unmodeled {:?} at {}", t.effect, t.span)),
        };
        Ok(result)
    }
}
