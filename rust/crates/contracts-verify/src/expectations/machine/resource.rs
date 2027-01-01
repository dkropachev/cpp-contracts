//! Conditional verification of one counted resource on a serial caller.
//! The target specifies the observation boundary and component contracts.
//! Only the live program determines transitions.
mod execute;
mod progress;
mod proof;
use super::*;
use contracts_frontend_cpp::transitions::effects::{Effect, Program};
use execute::State as ResourceState;
pub use proof::validate_resource_campaign;
pub(crate) use proof::Campaign;
use serde::{Deserialize, Serialize};

const MAX: i128 = u64::MAX as i128;

#[derive(Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Debug)]
#[serde(rename_all = "kebab-case")]
enum Role {
    Initialize,
    Acquire,
    Seal,
    Attempt,
    Transfer,
    Release,
    Decrement,
    Retain,
    Admit,
    Factory,
    OptionalFactory,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Component {
    role: Role,
    method: Method,
    requires: String,
    ensures: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Model {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    response: Option<progress::Response>,
    resource: String,
    sidecar_sha256: String,
    owner: String,
    pointer: String,
    counter: String,
    status: String,
    value_type: String,
    exception_factory: String,
    signal: String,
    observe: String,
    observers: BTreeMap<String, BTreeSet<String>>,
    premises: Vec<String>,
    initialize: Method,
    acquire: Method,
    manual: Method,
    seal: Method,
    operations: BTreeMap<String, Component>,
}

impl Model {
    pub(crate) fn load(
        root: &Path,
        inputs: &mut CompilationInputs,
        e: &Expectation,
        i: &Implementation,
    ) -> Result<Option<Self>, ScalarError> {
        let Some(file) = &i.resource_model else {
            return Ok(None);
        };
        if !e.evidence.contains(file) {
            return Err("resource model absent from reviewed evidence"
                .to_owned()
                .into());
        }
        let path = strict_contained_path(root, file).map_err(|e| e.to_string())?;
        let data = read_regular_to_string(&path).map_err(|e| e.to_string())?;
        inputs.record(&path, &contracts_schema::sha256_bytes(data.as_bytes()))?;
        let model: Self = serde_json::from_str(&data).map_err(|err| err.to_string())?;
        let sidecar = strict_contained_path(root, &i.sidecar).map_err(|err| err.to_string())?;
        let digest = sha256_file(&sidecar).map_err(|err| err.to_string())?;
        inputs.record(&sidecar, &digest)?;
        if digest != model.sidecar_sha256 {
            return Err(ScalarError::Unsupported(
                "resource projection needs review after a sidecar change".into(),
            ));
        }
        if model.resource != i.record
            || model.premises.is_empty()
            || model.premises.iter().any(|p| p.trim().is_empty())
            || model.signal == model.observe
            || model
                .observers
                .keys()
                .any(|k| k == &model.counter || k == &model.status || k == &model.pointer)
            || i.methods
                .iter()
                .any(|(op, m)| model.operations.get(op).is_none_or(|c| c.method != *m))
        {
            return Err("incomplete resource mapping".to_owned().into());
        }
        if let Binding::Transition { fairness, .. } = &e.binding {
            if !fairness.is_empty() {
                model
                    .response
                    .as_ref()
                    .ok_or_else(|| ScalarError::Unsupported("missing progress binding".into()))?
                    .validate(root, inputs, &model, e, i)?;
            }
        }
        Ok(Some(model))
    }

    fn check(&self, p: &Program, role: Role) -> Result<(), String> {
        let entry = p
            .functions
            .get(&p.entry)
            .ok_or("missing resource definition")?;
        let field = |key: &str| {
            p.fields
                .get(key)
                .map(|f| f.ty.as_str())
                .ok_or_else(|| format!("unbound field {key}"))
        };
        let owner_of = |key: &str, record: &str| {
            key.rsplit_once("::")
                .is_some_and(|(r, f)| r == record && !f.is_empty())
        };
        if self.resource == self.owner
            || !owner_of(&self.pointer, &self.owner)
            || !owner_of(&self.counter, &self.resource)
            || !owner_of(&self.status, &self.resource)
            || p.unsupported_layouts.contains(&self.resource)
            || p.unsupported_layouts.contains(&self.owner)
            || !p.gaps.is_empty()
        {
            return Err(format!(
                "incomplete resource layout or program: {:?}",
                p.gaps
            ));
        }
        for key in p.fields.keys() {
            if (owner_of(key, &self.owner) || owner_of(key, &self.resource))
                && key != &self.counter
                && key != &self.pointer
                && key != &self.status
                && !self.observers.contains_key(key)
            {
                return Err(format!("unmodeled subobject {key}"));
            }
        }
        let ty = field(&self.pointer)?;
        let name = self
            .resource
            .rsplit("::")
            .next()
            .ok_or("missing resource name")?;
        if !matches!(
            field(&self.counter)?,
            "unsigned long" | "unsigned long long"
        ) || field(&self.status)? != format!("std::optional<{}>", self.value_type)
            || !(ty == format!("{name} *") || ty == format!("{} *", self.resource))
        {
            return Err("unsupported resource layout".into());
        }
        let owner = match role {
            Role::Transfer | Role::Retain | Role::Acquire | Role::Release => &self.owner,
            _ => &self.resource,
        };
        let constructor = matches!(
            role,
            Role::Transfer | Role::Retain | Role::Acquire | Role::Initialize
        );
        if matches!(role, Role::Initialize | Role::Acquire)
            && self.operations.values().any(|c| c.method.symbol == p.entry)
        {
            return Err("setup operation cannot stand in for a behavioral observation".into());
        }
        if entry.owner != *owner
            || constructor != (entry.kind == "CXXConstructorDecl")
            || (!matches!(role, Role::Acquire | Role::Admit | Role::Factory)
                && !entry.signature.ends_with(" noexcept"))
        {
            return Err(format!("invalid {role:?} receiver or signature"));
        }
        let class = self.owner.rsplit("::").next().ok_or("missing owner")?;
        if match role {
            Role::Retain => entry.signature != format!("void (const {class} &) noexcept"),
            Role::Transfer => entry.signature != format!("void ({class} &&) noexcept"),
            Role::Release | Role::Decrement | Role::Initialize => {
                entry.signature != "void () noexcept"
            }
            Role::Acquire => entry.signature != format!("void ({name} &)"),
            Role::Admit => entry.signature != "void ()",
            Role::Factory => entry.signature != format!("{class} ()"),
            Role::OptionalFactory => {
                entry.signature != format!("std::optional<{class}> () noexcept")
            }
            Role::Attempt => entry.signature != "bool () noexcept",
            Role::Seal => false,
        } {
            return Err(format!("incompatible declaration for {role:?}"));
        }
        // Check delegated constructors too. A missing pointer initializer
        // is indeterminate storage, never a null pointer.
        for f in p
            .functions
            .values()
            .filter(|f| f.kind == "CXXConstructorDecl")
        {
            if f.body
                .iter()
                .any(|t| matches!(t.effect, Effect::Delegate(_)))
            {
                continue;
            }
            for name in p.fields.keys().filter(|name| owner_of(name, &f.owner)) {
                if !f
                    .body
                    .iter()
                    .any(|t| matches!(&t.effect, Effect::Initialize(k) if k == name))
                {
                    return Err(format!("uninitialized field {name}"));
                }
            }
        }
        Ok(())
    }
}

type Image = BTreeMap<String, Program>;

impl Record {
    fn resource_image(
        &self,
        m: &Model,
        i: &Implementation,
        edit: Option<(&Method, &mutations::Edit)>,
    ) -> Result<Image, ScalarError> {
        let mut image = BTreeMap::new();
        let edited = if let Some((method, change)) = edit {
            let key = (method.symbol.clone(), change.clone());
            let evidence = self
                .compiled
                .get(&key)
                .ok_or_else(|| "missing compilation".to_string())?;
            if evidence["compiled"] != true
                || evidence["inputs"] != self.inputs
                || evidence["source_sha256"]
                    != contracts_schema::sha256_bytes(change.apply(&self.text)?.as_bytes())
            {
                return Err("mutant compilation mismatch".to_owned().into());
            }
            Some(
                self.edited_programs
                    .get(&key)
                    .ok_or_else(|| "missing edited object graph".to_owned())?,
            )
        } else {
            None
        };
        let required = [
            (&m.manual, Role::Attempt),
            (&m.initialize, Role::Initialize),
            (&m.acquire, Role::Acquire),
            (&m.seal, Role::Seal),
        ];
        for (method, role) in required.into_iter().chain(
            i.methods
                .iter()
                .map(|(op, method)| (method, m.operations[op].role)),
        ) {
            let original = self.program(method).map_err(ScalarError::Unsupported)?;
            let p = if let (Some(source), Some((_, change))) = (edited, edit) {
                let candidate = source
                    .get(&method.symbol)
                    .ok_or_else(|| "missing edited entry".to_string())?;
                let current = candidate
                    .functions
                    .get(&method.symbol)
                    .ok_or_else(|| "unresolved edited entry".to_string())?;
                let prior = original
                    .functions
                    .get(&method.symbol)
                    .ok_or_else(|| "unresolved original entry".to_string())?;
                let offset = if prior.offset < change.offset as u64 {
                    prior.offset
                } else {
                    prior
                        .offset
                        .checked_sub(change.before.len() as u64)
                        .and_then(|n| n.checked_add(change.after.len() as u64))
                        .ok_or("invalid shifted offset".to_string())?
                };
                if current.owner != prior.owner
                    || current.signature != prior.signature
                    || current.kind != prior.kind
                    || current.offset != offset
                {
                    return Err("edited operation identity changed".to_owned().into());
                }
                candidate
            } else {
                original
            };
            m.check(p, role).map_err(ScalarError::Unsupported)?;
            image.insert(method.symbol.clone(), p.clone());
        }
        let acquire = &image[&m.acquire.symbol];
        let nested = acquire.functions.clone();
        for op in i.methods.keys() {
            let c = &m.operations[op];
            if matches!(c.role, Role::Factory | Role::OptionalFactory) {
                image
                    .get_mut(&c.method.symbol)
                    .ok_or("missing factory".to_owned())?
                    .functions
                    .extend(nested.clone());
            }
        }
        Ok(image)
    }
}
