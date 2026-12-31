mod arguments;
mod codegen;
mod live;
mod network;
mod plan;
mod pointer;
mod receiver;
mod reference;
pub mod snapshot;
mod source;
mod zeros;
use contracts_antt::{AnTTProjectInput, AnTTReceipt, AnTTRunner, DualKernelVerdict};
use contracts_exec::scalar_projection::{load, receiver as sanitized, unsigned};
use contracts_exec::{
    llvm_ir::{compiler_command, discover_compiler, probe_compiler_identity},
    optional::{check, Projection},
};
use contracts_frontend_cpp::{probe::dependencies, split_shell_command, RawCompileCommand};
use contracts_schema::{
    canonical_json_sha256, read_regular_bytes, sha256_bytes, sha256_file, strict_contained_path,
};
use contracts_sidecar::{scanner::scan_files, ScanOptions, SidecarFile, TargetBlock};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(test)]
thread_local! {
    static TEST_COMPILE_DB_PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_SIDECAR_INDEX_BUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

enum CompileDbEntry {
    One(RawCompileCommand),
    Duplicate,
}

pub(super) struct ParsedCompileDb {
    raw: Vec<u8>,
    sha256: String,
    by_file: HashMap<PathBuf, CompileDbEntry>,
}

impl ParsedCompileDb {
    fn parse(raw: Vec<u8>) -> Result<Self> {
        #[cfg(test)]
        TEST_COMPILE_DB_PARSES.with(|c| c.set(c.get() + 1));
        let rows: Vec<RawCompileCommand> = serde_json::from_slice(&raw)?;
        let sha256 = sha256_bytes(&raw);
        let mut by_file: HashMap<PathBuf, CompileDbEntry> = HashMap::with_capacity(rows.len());
        for row in rows {
            let key = PathBuf::from(&row.file);
            match by_file.entry(key) {
                std::collections::hash_map::Entry::Vacant(e) => {
                    e.insert(CompileDbEntry::One(row));
                }
                std::collections::hash_map::Entry::Occupied(mut e) => {
                    e.insert(CompileDbEntry::Duplicate);
                }
            }
        }
        Ok(Self {
            raw,
            sha256,
            by_file,
        })
    }

    fn row_for(&self, unit: &Path) -> Result<&RawCompileCommand> {
        match self.by_file.get(unit) {
            Some(CompileDbEntry::One(row)) => Ok(row),
            _ => Err("expected one exact compile command".into()),
        }
    }
}

#[derive(Default)]
pub(super) struct CompileDbCache {
    entries: Mutex<HashMap<PathBuf, Arc<ParsedCompileDb>>>,
}

impl CompileDbCache {
    fn load(&self, database: &Path) -> Result<Arc<ParsedCompileDb>> {
        let raw = read_regular_bytes(database)?;
        {
            let guard = self
                .entries
                .lock()
                .map_err(|_| "compile database cache poisoned")?;
            if let Some(existing) = guard.get(database) {
                if existing.raw == raw {
                    return Ok(Arc::clone(existing));
                }
            }
        }
        let parsed = Arc::new(ParsedCompileDb::parse(raw)?);
        let mut guard = self
            .entries
            .lock()
            .map_err(|_| "compile database cache poisoned")?;
        guard.insert(database.to_path_buf(), Arc::clone(&parsed));
        Ok(parsed)
    }
}

pub(super) struct SidecarIndex {
    by_id: HashMap<String, Vec<(usize, usize)>>,
}

impl SidecarIndex {
    fn build(sidecars: &[SidecarFile]) -> Self {
        #[cfg(test)]
        TEST_SIDECAR_INDEX_BUILDS.with(|c| c.set(c.get() + 1));
        let mut by_id: HashMap<String, Vec<(usize, usize)>> = HashMap::new();
        for (sc_idx, sc) in sidecars.iter().enumerate() {
            for (tb_idx, tb) in sc.target_blocks.iter().enumerate() {
                by_id
                    .entry(tb.bind.id.clone())
                    .or_default()
                    .push((sc_idx, tb_idx));
            }
        }
        Self { by_id }
    }
}

type CachedSidecarIndex = (Arc<Vec<SidecarFile>>, Arc<SidecarIndex>);

#[derive(Default)]
pub(super) struct SidecarIndexCache {
    scans: contracts_sidecar::scanner::ScanCache,
    index: Mutex<Option<CachedSidecarIndex>>,
}

impl SidecarIndexCache {
    fn load(
        &self,
        root: &Path,
        options: &ScanOptions,
    ) -> Result<(Arc<Vec<SidecarFile>>, Arc<SidecarIndex>)> {
        let sidecars = self.scans.scan_files(root, options)?;
        {
            let guard = self
                .index
                .lock()
                .map_err(|_| "sidecar index cache poisoned")?;
            if let Some((cached_sidecars, cached_index)) = guard.as_ref() {
                if Arc::ptr_eq(cached_sidecars, &sidecars) {
                    return Ok((sidecars, Arc::clone(cached_index)));
                }
            }
        }
        let built = Arc::new(SidecarIndex::build(&sidecars));
        let mut guard = self
            .index
            .lock()
            .map_err(|_| "sidecar index cache poisoned")?;
        *guard = Some((Arc::clone(&sidecars), Arc::clone(&built)));
        Ok((sidecars, built))
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Spec {
    target_id: String,
    relation: String,
    pointer: String,
    pointee: String,
    field: String,
    width: u32,
    absent: u8,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Method {
    target_id: String,
    field: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    guard: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    value_type: Option<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UnsignedSpec {
    target_id: String,
    unsigned_constant: u8,
    #[serde(skip_serializing_if = "Option::is_none")]
    receiver: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    guards: Vec<String>,
    translation_unit: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ConstantSpec {
    target_id: String,
    constant: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    guards: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    translation_unit: Option<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct InlineSpec {
    target_id: String,
    field: String,
    translation_unit: String,
    inline_site: contracts_exec::scalar_projection::inline::Site,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Selection {
    Nullable(Spec),
    Inline(InlineSpec),
    Constant(ConstantSpec),
    Unsigned(UnsignedSpec),
    Zeros(crate::decision::zeros::Rule),
    Network(network::Spec),
    Pointer(pointer::Spec),
    Empty(EmptySpec),
    Arguments(arguments::Spec),
    Reference(reference::Spec),
    Pair(PairSpec),
    Scalar {
        methods: Vec<Method>,
        #[serde(default)]
        function_local: bool,
        translation_unit: Option<String>,
    },
}

impl Selection {
    fn unit<'a>(&'a self, owner: &'a str) -> &'a str {
        match self {
            Self::Nullable(_) => owner,
            Self::Network(spec) => &spec.translation_unit,
            Self::Zeros(spec) => spec.translation_unit.as_deref().unwrap_or(owner),
            Self::Inline(spec) => &spec.translation_unit,
            Self::Reference(spec) => spec.translation_unit.as_deref().unwrap_or(owner),
            Self::Arguments(spec) => spec.translation_unit.as_deref().unwrap_or(owner),
            Self::Empty(spec) => spec.translation_unit.as_deref().unwrap_or(owner),
            Self::Pair(spec) => spec.translation_unit.as_deref().unwrap_or(owner),
            Self::Constant(spec) => spec.translation_unit.as_deref().unwrap_or(owner),
            Self::Unsigned(spec) => &spec.translation_unit,
            Self::Pointer(spec) => spec.translation_unit.as_deref().unwrap_or(owner),
            Self::Scalar {
                translation_unit, ..
            } => translation_unit.as_deref().unwrap_or(owner),
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PairSpec {
    target_id: String,
    fields: [String; 2],
    truth_table: [bool; 4],
    #[serde(skip_serializing_if = "Option::is_none")]
    translation_unit: Option<String>,
}

fn pair_project(input: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    use contracts_frontend_cpp::members::{Member, Predicate, Read};
    let binding = if bridge { &input["binding"] } else { input };
    let spec: PairSpec = serde_json::from_value(binding["specification"].clone())?;
    let backend = &binding["backend"];
    let pair: contracts_exec::scalar_projection::pair::Pair =
        serde_json::from_value(backend["projection"].clone())?;
    let expression: Predicate = serde_json::from_value(backend["expression"].clone())?;
    let clause = backend["clause"].as_str().ok_or("missing Boolean clause")?;
    let equation =
        crate::members::equation(&Member::Getter(Read::Predicate(expression.clone())), clause)
            .ok_or("predicate does not match the source contract")?;
    fn bits(expr: &Predicate, fields: &[String; 2]) -> Option<u8> {
        match expr {
            Predicate::Field(f) if f == &fields[0] => Some(0b1100),
            Predicate::Field(f) if f == &fields[1] => Some(0b1010),
            Predicate::Not(x) => Some(bits(x, fields)? ^ 15),
            Predicate::And(x, y) => Some(bits(x, fields)? & bits(y, fields)?),
            Predicate::Or(x, y) => Some(bits(x, fields)? | bits(y, fields)?),
            _ => None,
        }
    }
    let mask = bits(&expression, &spec.fields).ok_or("unsupported predicate leaf")?;
    let source_table: [bool; 4] = std::array::from_fn(|i| mask & (1 << i) != 0);
    if pair.fields != spec.fields
        || equation.fields != spec.fields
        || spec.truth_table != source_table
        || pair.table != source_table
        || backend["llvm_table"] != json!(source_table)
        || backend["machine_table"] != json!(source_table)
    {
        return Err("Boolean truth tables disagree".into());
    }
    let mut project = AnTTProjectInput::new(if bridge {
        "boolean_bridge"
    } else {
        "boolean_source"
    });
    let code = if bridge {
        let mut code = String::new();
        for (idx, bit) in source_table.into_iter().enumerate() {
            let (a, b) = (idx >> 1, idx & 1);
            let value = u8::from(bit);
            let name = format!("inputs_{a}_{b}");
            code.push_str(&format!(
                "
pub {name} : (args frame : ℕ → ℕ) →
    let m = put (put (put frame 4 {a}) 8 {b}) 0 0 in
    run ({}) args m ≡ put (put (put m 0 1) 1 {value}) 3 0
{name} args frame = refl
",
                equation.code
            ));
            project.show_theorem(format!("boolean_bridge.{name}"));
        }
        code
    } else {
        project.show_theorem("boolean_source.member_0");
        equation.theorem(0)
    };
    project.add_file("src/Lib.antt", crate::members::source_text(input, &code)?);
    Ok(project)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EmptySpec {
    target_id: String,
    preserves: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    entry_conditions: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    translation_unit: Option<String>,
}

#[derive(Clone, Copy)]
enum Preserved {
    Fields,
    Arguments,
}

fn preserved_slots(source: &Value) -> Preserved {
    if source["kind"] == "empty-function-projection" {
        Preserved::Arguments
    } else {
        Preserved::Fields
    }
}

fn empty_conditions(conditions: &[String]) -> Vec<String> {
    if conditions.is_empty() {
        return Vec::new();
    }
    vec![
        format!("The caller must establish {} at entry.", conditions.join(" && ")),
        "The receiver invariant observes only the stable modeled state. Referents remain live, aligned and free of interference. Argument evaluation is a caller obligation.".into(),
    ]
}

fn empty_project(input: &Value, bridge: bool, preserved: Preserved) -> Result<AnTTProjectInput> {
    let b = if bridge { &input["binding"] } else { input };
    let backend = &b["backend"];
    let symbol = backend["projection"]["symbol"]
        .as_str()
        .ok_or("missing empty implementation")?;
    let locations = backend["linked_image"]["locations"]
        .as_array()
        .ok_or("missing empty symbol")?;
    let mut expected = contracts_exec::linked::Body::leaf(symbol, &[0xc3]);
    let mut stack = None;
    let source_module = match preserved {
        Preserved::Arguments => {
            stack = arguments::validate(b)?;
            if let Some(frame) = &stack {
                expected = frame.body(symbol);
            }
            "empty_function"
        }
        Preserved::Fields => {
            let spec: EmptySpec = serde_json::from_value(b["specification"].clone())?;
            let f: contracts_exec::scalar_projection::Empty =
                serde_json::from_value(backend["projection"].clone())?;
            let premises = b["premises"]
                .as_array()
                .ok_or("missing empty method premises")?;
            if spec.preserves.is_empty()
                || f.preserves != spec.preserves
                || f.entry_conditions != spec.entry_conditions
                || !premises.ends_with(
                    &empty_conditions(&spec.entry_conditions)
                        .into_iter()
                        .map(Value::String)
                        .collect::<Vec<_>>(),
                )
            {
                return Err("empty method field mismatch".into());
            }
            "empty_method"
        }
    };
    let guarded = matches!(preserved, Preserved::Fields) && receiver::guarded(b)?;
    if !guarded
        && (backend["body"] != json!(expected)
            || locations.len() != 1
            || locations[0]["calls"] != json!({})
            || locations[0]["symbol"] != symbol
            || locations[0]["size"] != expected.code.len() / 2)
    {
        return Err("empty implementation mismatch".into());
    }
    let (module, name, code) = if bridge {
        (
            "empty_bridge",
            "slot",
            "
pub slot : (args frame : ℕ → ℕ) (i : ℕ) →
    run skip args frame i ≡ frame i
slot args frame i = refl
",
        )
    } else {
        (
            source_module,
            "preserve",
            "
pub preserve : (args frame : ℕ → ℕ) →
    run skip args frame ≡ frame
preserve args frame = refl
",
        )
    };
    let mut project = AnTTProjectInput::new(module);
    project.show_theorem(format!("{module}.{name}"));
    let mut text = code.to_owned();
    if let (true, Some(frame)) = (bridge, stack) {
        arguments::prove_stack(&mut project, &mut text, &frame.argument_offsets, module);
    }
    if matches!(preserved, Preserved::Fields)
        && b["specification"].get("entry_conditions").is_some()
    {
        // Quantify over observations, without importing any predicate as an axiom.
        text.push_str(
            "
pub invariant : (args frame : ℕ → ℕ) (observe : (ℕ → ℕ) → ℕ) →
    observe (run skip args frame) ≡ observe frame
invariant args frame observe = refl
",
        );
        project.show_theorem(format!("{module}.invariant"));
    }
    if guarded && bridge {
        receiver::bridge(b, &mut project, &mut text, module);
    }
    project.add_file("src/Lib.antt", crate::members::source_text(input, &text)?);
    Ok(project)
}

fn guard_premise(name: &str) -> Value {
    json!(format!("The caller must establish {name}(self). This check does not establish the predicate or its satisfiability."))
}

fn constant_premises(guards: &[String], debug: bool) -> Result<Value> {
    let mut premises = vec![
        json!("A live aligned receiver, Clang layout, System V entry and unchanged loaded code apply."),
        json!("Only this exact implementation is checked. Callers must establish the dispatch target."),
    ];
    if debug {
        premises.push(json!(sanitized::PREMISE));
    }
    let mut seen = std::collections::BTreeSet::new();
    for name in guards {
        if !crate::members::guard_name(name) || !seen.insert(name) {
            return Err("invalid constant precondition".into());
        }
        premises.push(guard_premise(name));
    }
    Ok(Value::Array(premises))
}

fn constant_project(binding: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    let module = if bridge {
        "constant_bridge"
    } else {
        "constant_return"
    };
    let b = if bridge { &binding["binding"] } else { binding };
    let spec: ConstantSpec = serde_json::from_value(b["specification"].clone())?;
    let expected = spec.constant;
    let backend = &b["backend"];
    let projection: contracts_exec::scalar_projection::Constant =
        serde_json::from_value(backend["projection"].clone())?;
    let locations = backend["linked_image"]["locations"]
        .as_array()
        .ok_or("missing symbol locations")?;
    let guarded = receiver::guarded(b)?;
    if projection.value != expected
        || b["premises"] != constant_premises(&spec.guards, guarded)?
        || (!guarded
            && (backend["body"] != json!(projection.body())
                || locations.len() != 1
                || locations[0]["symbol"] != projection.symbol
                || locations[0]["size"] != 3))
    {
        return Err("constant does not match the implementation".into());
    }
    let value = u8::from(projection.value);
    let want = u8::from(expected);
    literal_project(binding, module, value, want, false)
}

const LITERAL_STACK: &str = "A valid System V call supplies a stable return address and eight bytes of private writable stack immediately below the entry stack pointer.";

fn unsigned_premises(spec: &UnsignedSpec, entry: &unsigned::Entry, debug: bool) -> Result<Value> {
    if let unsigned::Entry::Method(name) = entry {
        if name.is_empty() || spec.receiver.as_ref() != Some(name) {
            return Err("wrong unsigned receiver".into());
        }
        return constant_premises(&spec.guards, debug);
    }
    if spec.receiver.is_some() || !spec.guards.is_empty() || entry.uses_frame() != debug {
        return Err("wrong unsigned entry".into());
    }
    let premise = if entry.uses_frame() {
        LITERAL_STACK
    } else {
        "A valid System V call supplies a stable return address."
    };
    Ok(json!([premise]))
}

fn unsigned_project(input: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    let b = if bridge { &input["binding"] } else { input };
    let spec: UnsignedSpec = serde_json::from_value(b["specification"].clone())?;
    let backend = &b["backend"];
    let literal: unsigned::Literal = serde_json::from_value(backend["projection"].clone())?;
    let guarded = spec.receiver.is_some() && receiver::guarded(b)?;
    let debug = if spec.receiver.is_some() {
        guarded
    } else {
        receiver::sanitized(b)?
    };
    let body = literal.body()?;
    let locations = backend["linked_image"]["locations"]
        .as_array()
        .ok_or("missing unsigned function")?;
    if spec.unsigned_constant != literal.value
        || b["translation_unit"] != spec.translation_unit
        || b["premises"] != unsigned_premises(&spec, &literal.entry, debug)?
        || (!guarded
            && (backend.get("receiver_guard").is_some()
                || backend["body"] != json!(body)
                || locations.len() != 1
                || locations[0]["symbol"] != literal.symbol
                || locations[0]["calls"] != json!({})
                || locations[0]["size"] != body.code.len() / 2))
    {
        return Err("unsigned constant does not match the implementation".into());
    }
    let module = if bridge {
        "unsigned_bridge"
    } else {
        "unsigned_return"
    };
    literal_project(
        input,
        module,
        literal.value,
        spec.unsigned_constant,
        bridge && literal.entry.uses_frame(),
    )
}

fn literal_project(
    binding: &Value,
    module: &str,
    value: u8,
    want: u8,
    stack: bool,
) -> Result<AnTTProjectInput> {
    let mut theorem = format!(
        "
pub literal_result : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (finish 1 (literal {value}) (literal 0)) args m ≡
    put (put (put m 0 1) 1 {want}) 3 0
literal_result args frame = refl
"
    );
    let mut project = AnTTProjectInput::new(module);
    project.show_theorem(format!("{module}.literal_result"));
    if stack {
        arguments::prove_stack(&mut project, &mut theorem, &[], module);
    }
    if matches!(module, "constant_bridge" | "unsigned_bridge") {
        receiver::bridge(&binding["binding"], &mut project, &mut theorem, module);
    }
    project.add_file(
        "src/Lib.antt",
        crate::members::source_text(binding, &theorem)?,
    );
    Ok(project)
}

// Instantiate the field model from the decoded base register and actual
// displacement for each distinct address calculation in the selected copies.
fn inline_bridge(item: &Value) -> Result<AnTTProjectInput> {
    let b = &item["binding"]["backend"];
    let offset = b["access"]["offset"]
        .as_u64()
        .ok_or("missing inline displacement")?;
    let locations = b["linked_image"]["locations"]
        .as_array()
        .ok_or("missing inline locations")?;
    let mut regs = std::collections::BTreeSet::new();
    for loc in locations {
        regs.insert(
            loc["receiver_register"]
                .as_u64()
                .ok_or("missing inline base register")?,
        );
    }
    if regs.is_empty() {
        return Err("no inline addresses".into());
    }
    let mut project = AnTTProjectInput::new("inline_bridge");
    let mut code = String::new();
    for reg in regs {
        code.push_str(&format!(
            "
pub load{reg} : (regs mem frame : ℕ → ℕ) →
    let m = put (put frame 4 (mem ((regs {reg} + {offset}) % 18446744073709551616))) 0 0 in
    run (finish 1 (cell (literal 4)) (literal 0)) regs m ≡
    put (put (put m 0 1) 1 (mem ((regs {reg} + {offset}) % 18446744073709551616))) 3 0
load{reg} regs mem frame = refl
"
        ));
        project.show_theorem(format!("inline_bridge.load{reg}"));
    }
    if item["kind"] == "inline-pointer-guard" {
        let mut seen = std::collections::BTreeSet::new();
        for loc in locations {
            let reg = loc["receiver_register"]
                .as_u64()
                .ok_or("missing receiver")?;
            let other = loc["guard"]["other_offset"]
                .as_u64()
                .ok_or("missing second field")?;
            if !seen.insert((reg, other)) {
                continue;
            }
            let name = format!("other_{reg}_{other}");
            code.push_str(&format!(
                "
pub {name} : (regs mem frame : ℕ → ℕ) →
    let m = put (put frame 8 (mem ((regs {reg} + {other}) % 18446744073709551616))) 0 0 in
    run (finish 1 (cell (literal 8)) (literal 0)) regs m ≡
    put (put (put m 0 1) 1 (mem ((regs {reg} + {other}) % 18446744073709551616))) 3 0
{name} regs mem frame = refl
"
            ));
            project.show_theorem(format!("inline_bridge.{name}"));
        }
        // Every admitted site has the same three JNEs with this exact polarity.
        for mask in 0..8 {
            let (a, b, c) = (mask >> 2, (mask >> 1) & 1, mask & 1);
            let result = u8::from(a == 1 && (b == 1 || c == 1));
            let name = format!("guard_{a}_{b}_{c}");
            code.push_str(&format!(
                "
pub {name} : (args frame : ℕ → ℕ) →
    let m = put (put (put (put frame 4 {a}) 6 {b}) 8 {c}) 0 0 in
    run (branch (negate (equal (cell (literal 4)) (literal 1)))
                (finish 1 (literal 0) (literal 0))
                (branch (cell (literal 6)) (finish 1 (literal 1) (literal 0))
                        (branch (negate (equal (cell (literal 8)) (literal 0)))
                                (finish 1 (literal 1) (literal 0))
                                (finish 1 (literal 0) (literal 0))))) args m ≡
    put (put (put m 0 1) 1 {result}) 3 0
{name} args frame = refl
"
            ));
            project.show_theorem(format!("inline_bridge.{name}"));
        }
    }
    if item["kind"] == "inline-field-branch" {
        let when = item["binding"]["specification"]["inline_site"]["fallthrough_call"]["when"]
            .as_bool()
            .ok_or("missing conditional call value")?;
        for (i, loc) in locations.iter().enumerate() {
            let imm = loc["branch"]["immediate"]
                .as_u64()
                .filter(|v| *v <= 1)
                .ok_or("missing comparison operand")?;
            let eq = loc["branch"]["jump_if_equal"]
                .as_bool()
                .ok_or("missing jump direction")?;
            let zf = format!("equal (cell (literal 4)) (literal {imm})");
            let jump = if eq { zf } else { format!("negate ({zf})") };
            for value in [0, 1] {
                let calls = u8::from((value == 1) == when);
                let name = format!("edge_{i}_{value}");
                // Slot 1 describes only whether this call instruction is reached.
                code.push_str(&format!("
pub {name} : (args frame : ℕ → ℕ) →
    let m = put (put frame 4 {value}) 0 0 in
    run (branch ({jump}) (finish 1 (literal 0) (literal 0)) (finish 1 (literal 1) (literal 0))) args m ≡
    put (put (put m 0 1) 1 {calls}) 3 0
{name} args frame = refl
"));
                project.show_theorem(format!("inline_bridge.{name}"));
            }
        }
    }
    if item["kind"] == "inline-string-choice" {
        let spec = &item["binding"]["specification"]["inline_site"]["string_choice"];
        for (i, loc) in locations.iter().enumerate() {
            let choice = &loc["choice"];
            let imm = choice["immediate"]
                .as_u64()
                .filter(|v| *v <= 1)
                .ok_or("missing comparison operand")?;
            let eq = choice["move_if_equal"]
                .as_bool()
                .ok_or("missing selection condition")?;
            let zf = format!("equal (cell (literal 4)) (literal {imm})");
            let condition = if eq { zf } else { format!("negate ({zf})") };
            let src = choice["source"]["address"]
                .as_u64()
                .ok_or("missing source address")?;
            let dst = choice["initial"]["address"]
                .as_u64()
                .ok_or("missing initial address")?;
            for (value, key) in ["when_false", "when_true"].iter().enumerate() {
                let expected = if choice["source"]["text"] == spec[*key] {
                    src
                } else if choice["initial"]["text"] == spec[*key] {
                    dst
                } else {
                    return Err("unmatched literal in selection".into());
                };
                let name = format!("choice_{i}_{value}");
                code.push_str(&format!(
                    "
pub {name} : (args frame : ℕ → ℕ) →
    let m = put (put frame 4 {value}) 0 0 in
    run (finish 1 (select ({condition}) (literal {src}) (literal {dst})) (literal 0)) args m ≡
    put (put (put m 0 1) 1 {expected}) 3 0
{name} args frame = refl
"
                ));
                project.show_theorem(format!("inline_bridge.{name}"));
            }
        }
    }
    project.add_file("src/Lib.antt", crate::members::source_text(item, &code)?);
    Ok(project)
}

fn load_premises() -> Value {
    json!([
        "Only this exact implementation is checked. Callers must establish the dispatch target.",
        "Slot 4 models the initialized unsigned 64-bit field. Clang layout, System V entry, no interference and unchanged loaded code apply.",
        load::PREMISE,
    ])
}

fn scalar_project(binding: &Value, bridge: bool) -> Result<AnTTProjectInput> {
    let module = if bridge { "scalar_bridge" } else { "scalar" };
    let mut project = AnTTProjectInput::new(module);
    let source = if bridge { &binding["binding"] } else { binding };
    let backend = &source["backend"];
    let spec = &source["specification"];
    let debug = receiver::sanitized(source)?;
    if debug != backend.get("shadow_guard").is_some() {
        return Err("missing or unexpected shadow guard".into());
    }
    let offset = if debug {
        let field = spec["field"].as_str().ok_or("missing read field")?;
        let mut expected = load_premises();
        if let Some(guard) = spec["guard"].as_str() {
            expected.as_array_mut().unwrap().push(guard_premise(guard));
        }
        if source["premises"] != expected || spec.get("value_type").is_some() {
            return Err("inconsistent sanitized load".into());
        }
        Some(load::validate(backend, field)?)
    } else {
        None
    };
    if spec["field"].as_str().is_some_and(|s| s.contains('.'))
        || backend["projection"].get("nested_record").is_some()
    {
        let field: contracts_exec::scalar_projection::Field =
            serde_json::from_value(backend["projection"].clone())?;
        if field.name != spec["field"] || spec.get("value_type").is_some() {
            return Err("changed nested field".into());
        }
        field.check_nested(backend)?;
    } else if spec.get("value_type").is_some() || backend["projection"].get("value_type").is_some() {
        let field: contracts_exec::scalar_projection::Field =
            serde_json::from_value(backend["projection"].clone())?;
        if field.name != spec["field"] {
            return Err("changed field name".into());
        }
        field.check_read(
            spec["value_type"].as_str().ok_or("missing field type")?,
            backend,
        )?;
    }
    let write = source["backend"]["projection"]["write"]
        .as_bool()
        .ok_or("missing scalar direction")?;
    let (theorem, code) = if write {
        // The source proof fixes the whole frame. The bridge uses the
        // normalized scalar argument as the post-state value of slot 4.
        let (args, input) = if bridge {
            ("λ index. value", "value")
        } else {
            ("args", "args 0")
        };
        let params = if bridge {
            "(value : ℕ) (frame : ℕ → ℕ)"
        } else {
            "(args frame : ℕ → ℕ)"
        };
        let var = if bridge { "value" } else { "args" };
        (
            "store",
            format!(
                "
pub store : {params} →
    run (write (literal 4) (input 0)) ({args}) frame ≡ put frame 4 ({input})
store {var} frame = refl
"
            ),
        )
    } else {
        let (init, want) = if bridge {
            ("put (put frame 4 (args 0)) 0 0", "args 0")
        } else {
            ("put frame 0 0", "m 4")
        };
        let code = format!(
            "
pub read : (args frame : ℕ → ℕ) →
    let m = {init} in
    run (finish 1 (cell (literal 4)) (literal 0)) args m ≡
    put (put (put m 0 1) 1 ({want})) 3 0
read args frame = refl
"
        );
        ("read", code)
    };
    project.show_theorem(format!("{module}.{theorem}"));
    let mut code = code;
    if let (true, Some(offset)) = (bridge, offset) {
        receiver::shadow_bridge(&mut project, &mut code, offset);
    }
    project.add_file("src/Lib.antt", crate::members::source_text(binding, &code)?);
    Ok(project)
}

// Reproduce the build without invoking a shell or executing arbitrary
// compile-database commands. Accept only the understood driver switches.
fn flags(args: &[String], dialect: &str, mode: &str) -> Result<()> {
    let mut includes = false;
    let mut optimization = None;
    let mut sanitizers = Vec::new();
    let mut standard = None;
    for a in args {
        if includes {
            if !Path::new(a).is_absolute() {
                return Err("expected absolute include path".into());
            }
            includes = false;
        } else if a == "-isystem" || a == "-I" {
            includes = true
        } else if a.starts_with("-D")
            || a.starts_with("-I/")
            || a.starts_with("-Wno-")
            || a.starts_with("-Werror=")
            || matches!(
                a.as_str(),
                "-Wall"
                    | "-Werror"
                    | "-Wimplicit-fallthrough"
                    | "-Wdeprecated"
                    | "-g"
                    | "-gz"
                    | "-fvisibility=hidden"
                    | "-fstack-clash-protection"
                    | "-fno-semantic-interposition"
                    | "-march=x86-64-v3"
            )
        {
            continue;
        } else if let Some(sanitizer) = a.strip_prefix("-fsanitize=") {
            sanitizers.push(sanitizer);
        } else if matches!(a.as_str(), "-O2" | "-O3") {
            optimization = Some(a)
        } else if let Some(s) = a.strip_prefix("-std=") {
            standard = Some(s)
        } else {
            return Err(format!("unsupported build argument {a}").into());
        }
    }
    let modes_match = match mode {
        "debug" => {
            optimization.is_none()
                && args.iter().any(|a| a == "-g")
                && sanitizers == ["address", "undefined", "vptr"]
        }
        "dev" | "release" => {
            optimization.is_some()
                && sanitizers.is_empty()
                && args.iter().filter(|a| a.starts_with("-O")).count() == 1
        }
        _ => false,
    };
    if includes
        || !modes_match
        || args.iter().filter(|a| a.starts_with("-std=")).count() != 1
        || args.iter().any(|a| a == "-DNDEBUG") != (mode == "release")
        || standard != Some(dialect.replace("c++", "gnu++").as_str())
    {
        return Err("profile does not match this build".into());
    }
    Ok(())
}

fn prove_project(binding: &Value, absent: u8) -> Result<AnTTProjectInput> {
    let mut project = AnTTProjectInput::new("nullable");
    let code = format!(
        "
pub read : (args frame : ℕ → ℕ) →
    let m = put frame 0 0 in
    run (branch (cell (literal 4))
       (finish 1 (cell (literal 8)) (literal 0))
       (finish 1 (literal {absent}) (literal 0))) args m ≡
    cond (truth (m 4)) (put (put (put m 0 1) 1 (m 8)) 3 0)
                       (put (put (put m 0 1) 1 {absent}) 3 0)
read args frame = refl
"
    );
    project.add_file("src/Lib.antt", crate::members::source_text(binding, &code)?);
    project.show_theorem("nullable.read".to_string());
    Ok(project)
}

/// Live evidence for one build. Both the translation unit and the linked
/// image are supplied by the caller and never executed.
pub fn verify(
    root: &Path,
    config: &Path,
    profile: &str,
    spec_file: &Path,
    database: &Path,
    image: &Path,
) -> Result<Value> {
    verify_in_plan(root, config, profile, spec_file, database, image, &plan::Cache::default())
}

fn active_targets<'a>(
    sidecars: &'a [SidecarFile],
    profile: &str,
    ids: &[&str],
) -> Result<Vec<(&'a SidecarFile, &'a TargetBlock)>> {
    let blocks = sidecars
        .iter()
        .flat_map(|sc| sc.target_blocks.iter().map(move |t| (sc, t)));
    let active = |t: &TargetBlock| t.effective_profiles.iter().any(|v| v == profile);
    if let &[id] = ids {
        let mut matches = blocks.filter(|(_, t)| t.bind.id == id && active(t));
        let (sc, t) = matches.next().ok_or("missing active target")?;
        if matches.next().is_some() || sc.source_relpath != t.bind.owner.file {
            return Err("expected one active definition".into());
        }
        return Ok(vec![(sc, t)]);
    }

    const INVALID: &str = "expected one to 128 distinct projection targets";
    if !(1..=128).contains(&ids.len()) {
        return Err(INVALID.into());
    }
    let mut requested = std::collections::BTreeMap::new();
    for &id in ids {
        if requested.insert(id, (None, false)).is_some() {
            return Err(INVALID.into());
        }
    }
    for (sc, t) in blocks {
        if let Some((found, duplicate)) = requested.get_mut(t.bind.id.as_str()) {
            if active(t) {
                *duplicate = found.replace((sc, t)).is_some();
            }
        }
    }

    // Report errors and pair methods with their evidence in specification order.
    let mut targets = Vec::with_capacity(ids.len());
    for &id in ids {
        let (found, duplicate) = requested[id];
        let (sc, t) = found.ok_or("missing active target")?;
        if duplicate || sc.source_relpath != t.bind.owner.file {
            return Err("expected one active definition".into());
        }
        targets.push((sc, t));
    }
    Ok(targets)
}

fn active_targets_indexed<'a>(
    sidecars: &'a [SidecarFile],
    index: &SidecarIndex,
    profile: &str,
    ids: &[&str],
) -> Result<Vec<(&'a SidecarFile, &'a TargetBlock)>> {
    const INVALID: &str = "expected one to 128 distinct projection targets";
    if !(1..=128).contains(&ids.len()) {
        return Err(INVALID.into());
    }
    if ids.len() > 1 {
        let mut unique = std::collections::HashSet::with_capacity(ids.len());
        for &id in ids {
            if !unique.insert(id) {
                return Err(INVALID.into());
            }
        }
    }
    let active = |t: &TargetBlock| t.effective_profiles.iter().any(|v| v == profile);
    let mut targets = Vec::with_capacity(ids.len());
    for &id in ids {
        let mut matches = index
            .by_id
            .get(id)
            .into_iter()
            .flatten()
            .map(|&(sc_idx, tb_idx)| (&sidecars[sc_idx], &sidecars[sc_idx].target_blocks[tb_idx]))
            .filter(|(_, t)| active(t));
        let (sc, t) = matches.next().ok_or("missing active target")?;
        if matches.next().is_some() || sc.source_relpath != t.bind.owner.file {
            return Err("expected one active definition".into());
        }
        targets.push((sc, t));
    }
    Ok(targets)
}

fn write_typed_input(path: &Path, expanded: &[u8], checks: &str) -> std::io::Result<()> {
    use std::io::Write;
    let mut file = std::fs::File::create(path)?;
    file.write_all(expanded)?;
    file.write_all(checks.as_bytes())
}

fn verify_in_plan(
    root: &Path,
    config: &Path,
    profile: &str,
    spec_file: &Path,
    database: &Path,
    image: &Path,
    cache: &plan::Cache,
) -> Result<Value> {
    let root = root.canonicalize()?;
    let config_sha = sha256_file(config)?;
    let cfg = contracts_schema::load_config(config)?;
    let p = cfg.profiles.get(profile).ok_or("unknown profile")?;
    let spec_bytes = read_regular_bytes(spec_file)?;
    let selection: Selection = serde_json::from_slice(&spec_bytes)?;
    let options = ScanOptions {
        source_roots: cfg.project.source_roots,
        exclude_prefixes: cfg.project.exclude_prefixes,
        paths: vec![],
        sidecar_root: None,
    };
    let (sidecars, sidecar_index) = match &cache.sidecars {
        Some(scans) => {
            let (files, idx) = scans.load(&root, &options)?;
            (files, Some(idx))
        }
        None => (Arc::new(scan_files(&root, &options)?), None),
    };
    let ids: Vec<&str> = match &selection {
        Selection::Nullable(s) => vec![&s.target_id],
        Selection::Inline(s) => vec![&s.target_id],
        Selection::Constant(s) => vec![&s.target_id],
        Selection::Unsigned(s) => vec![&s.target_id],
        Selection::Network(s) => vec![&s.target_id],
        Selection::Zeros(s) => vec![&s.target_id],
        Selection::Pointer(s) => vec![&s.target_id],
        Selection::Reference(s) => vec![&s.target_id],
        Selection::Arguments(s) => vec![&s.target_id],
        Selection::Empty(s) => vec![&s.target_id],
        Selection::Pair(s) => vec![&s.target_id],
        Selection::Scalar { methods, .. } => methods.iter().map(|g| g.target_id.as_str()).collect(),
    };
    let targets = match &sidecar_index {
        Some(idx) => active_targets_indexed(&sidecars, idx, profile, &ids)?,
        None => active_targets(&sidecars, profile, &ids)?,
    };
    let (sc, first) = targets[0];
    let receiver = first
        .qualified_name
        .rsplit_once("::")
        .ok_or("missing class")?
        .0;
    if targets.iter().any(|(file, t)| {
        file.relpath != sc.relpath
            || t.qualified_name.rsplit_once("::").map(|v| v.0) != Some(receiver)
    }) {
        return Err("projection group must share one translation unit and receiver".into());
    }
    let source = strict_contained_path(&root, &sc.source_relpath)?;
    let source_sha = sha256_file(&source)?;
    let unit_rel = selection.unit(&sc.source_relpath);
    let unit = strict_contained_path(&root, unit_rel)?;
    let unit_sha = sha256_file(&unit)?;
    let parsed_db = match &cache.databases {
        Some(dbs) => dbs.load(database)?,
        None => Arc::new(ParsedCompileDb::parse(read_regular_bytes(database)?)?),
    };
    let row = parsed_db.row_for(&unit)?;
    let args = match (&row.arguments, &row.command) {
        (Some(a), None) => a.clone(),
        (None, Some(s)) => split_shell_command(s)?,
        _ => return Err("ambiguous compiler invocation".into()),
    };
    let [driver, options @ .., o, obj, c, src] = args.as_slice() else {
        return Err("invalid compiler command".into());
    };
    let compiler = probe_compiler_identity(&discover_compiler("clang++")?)?;
    if !Path::new(driver).is_absolute()
        || !Path::new(&row.directory).is_absolute()
        || o != "-o"
        || c != "-c"
        || src != &row.file
        || Path::new(driver).canonicalize()? != Path::new(&compiler.binary_path)
        || p.target_triple.as_deref() != Some("x86_64-unknown-linux-gnu")
    {
        return Err("compiler, target or source mismatch".into());
    }
    let debug = p.mode.as_deref() == Some("debug");
    if debug
        && !matches!(
            selection,
            Selection::Arguments(_)
                | Selection::Scalar { .. }
                | Selection::Unsigned(_)
                | Selection::Network(_)
                | Selection::Zeros(_)
                | Selection::Empty(_)
                | Selection::Pointer(_)
                | Selection::Constant(_)
                | Selection::Reference(_)
        )
    {
        return Err("unsupported Debug projection".into());
    }
    flags(
        options,
        p.std.as_deref().ok_or("missing dialect")?,
        p.mode.as_deref().ok_or("missing mode")?,
    )?;
    let build = Path::new(&row.directory);
    let object = strict_contained_path(build, obj)?;
    let work = tempfile::tempdir()?;
    let dep = work.path().join("deps");
    let ll = work.path().join("unit.ll");
    let compile = |extra: &[&str], dest: Option<&Path>| -> Result<_> {
        let mut cmd = compiler_command(&compiler);
        cmd.current_dir(build)
            .args(options)
            .args(extra)
            .args(["-MD", "-MT", "unit", "-MF"])
            .arg(&dep);
        if let Some(dest) = dest {
            cmd.arg("-o").arg(dest);
        }
        let output = cmd.arg(&unit).output()?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned().into());
        }
        Ok((output.stdout, dependencies(&root, &unit, &dep, "unit:")?))
    };
    let ns = match &selection {
        Selection::Network(_) => &first.qualified_name,
        Selection::Reference(spec) if spec.function_local => {
            if unit != source {
                return Err("a local reference must be defined in its producing file".into());
            }
            receiver.rsplit("::").next().ok_or("missing local record")?
        }
        Selection::Reference(spec) if spec.parameter.is_some() => &first.qualified_name,
        Selection::Unsigned(spec) if spec.receiver.is_some() => receiver,
        Selection::Arguments(_) | Selection::Unsigned(_) if !first.bind.qualifiers.is_static => {
            &first.qualified_name
        }
        Selection::Arguments(_) => receiver,
        Selection::Nullable(spec) => spec.pointee.rsplit_once("::").ok_or("missing namespace")?.0,
        Selection::Scalar { function_local, .. }
            if *function_local || receiver.split("::").any(|s| s == "(anonymous)") =>
        {
            if unit != source {
                return Err("a local method must be defined in its producing file".into());
            }
            // The dump filter is only a preselection. The AST receiver,
            // location and complete local symbol must all agree below.
            receiver.rsplit("::").next().ok_or("missing local record")?
        }
        Selection::Scalar { .. }
        | Selection::Inline(_)
        | Selection::Unsigned(_)
        | Selection::Zeros(_)
        | Selection::Constant(_)
        | Selection::Pointer(_)
        | Selection::Reference(_)
        | Selection::Empty(_)
        | Selection::Pair(_) => receiver,
    };
    if ns.is_empty()
        || !ns
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b':' || c == b'_')
    {
        return Err("invalid namespace".into());
    }
    let (expanded, initial_deps) = compile(&["-E"], None)?;
    let (ast, deps) = compile(
        &[
            "-fsyntax-only",
            "-Xclang",
            "-ast-dump=json",
            "-Xclang",
            &format!("-ast-dump-filter={ns}"),
        ],
        None,
    )?;
    let mut llvm_flags = vec!["-S", "-emit-llvm", "-Xclang", "-fdump-record-layouts"];
    if matches!(selection, Selection::Inline(_)) {
        llvm_flags.push("-gline-tables-only");
    }
    if (unit != source && deps.get(&sc.source_relpath) != Some(&source_sha))
        || initial_deps != deps
    {
        return Err("build object or dependency mismatch".into());
    }
    let expanded_sha = sha256_bytes(&expanded);
    let deps_sha = canonical_json_sha256(&deps)?;
    let db_sha = parsed_db.sha256.as_str();
    let object_sha = sha256_file(&object)?;
    // The filter affects only the per-request AST. Every input to the two
    // code generation commands must agree before their output can be shared.
    let key = canonical_json_sha256(&(
        &root, profile, &config_sha, &compiler, build, &args, &db_sha, &unit, &unit_sha,
        &expanded_sha, &deps_sha, &llvm_flags, &object_sha,
    ))?;
    let generated = cache.units.get(key, || {
        let files = tempfile::tempdir()?;
        let rebuilt = files.path().join("unit.o");
        let (layout, llvm_deps) = compile(&llvm_flags, Some(&ll))?;
        let (_, obj_deps) = compile(&["-c"], Some(&rebuilt))?;
        if llvm_deps != deps || obj_deps != deps || sha256_file(&rebuilt)? != object_sha {
            return Err("build object or dependency mismatch".into());
        }
        Ok(codegen::Unit {
            files,
            layout: String::from_utf8(layout)?,
            ir: contracts_schema::read_regular_to_string(&ll)?,
        })
    })?;
    let rebuilt = generated.object();
    if sha256_file(&rebuilt)? != object_sha {
        return Err("rebuilt object changed".into());
    }
    let layout = generated.layout.as_str();
    let ir = generated.ir.as_str();
    let (backends, premises) = match &selection {
        Selection::Network(spec) => {
            if !debug {
                return Err("network projection requires Debug".into());
            }
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let conversion = spec
                .definition(first, &source, &roots)
                .ok_or("unsupported network conversion")?;
            let backend =
                contracts_exec::scalar_projection::network::check(conversion, ir, &rebuilt, image)?;
            (vec![backend], network::premises())
        }
        Selection::Zeros(rule) => {
            if !debug {
                return Err("zero-count projection requires Debug".into());
            }
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let symbol = rule
                .definition(first, &source, &roots)
                .ok_or("unsupported count specialization")?;
            let count = contracts_exec::scalar_projection::zeros::Count {
                symbol,
                parameter: first.stub.params[0].name.clone(),
                leading: rule.leading(),
                adjust: rule.adjusts(),
            };
            let backend =
                contracts_exec::scalar_projection::zeros::check(count, ir, &rebuilt, image)?;
            (vec![backend], zeros::premises(rule))
        }
        Selection::Inline(spec) => {
            use contracts_exec::scalar_projection::inline;
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let method = Method {
                target_id: spec.target_id.clone(),
                field: spec.field.clone(),
                guard: None,
                value_type: None,
            };
            let field = source::scalar(&method, first, &source, &roots, false)
                .ok_or("unsupported inline field or contract")?;
            let read = source::inline_read(first, &source, &unit, &roots)
                .ok_or("unsupported inline read position")?;
            if let Some(rule) = &spec.inline_site.and_pointer_or {
                source::guard_field(&rule.or_field, first, &source, &roots)
                    .ok_or("expected direct second Boolean field")?;
            }
            let annotated = work.path().join("annotated.o");
            if compile(&["-c", "-gline-tables-only", "-gz=none"], Some(&annotated))?.1 != deps {
                return Err("line-table dependencies changed".into());
            }
            let backend = inline::check(
                &field,
                &read,
                &spec.inline_site,
                inline::Artifacts {
                    object: &rebuilt,
                    annotated: &annotated,
                    image,
                    ir,
                    layout,
                },
            )?;
            let premises = if spec.inline_site.and_pointer_or.is_some() {
                json!([
                    "Execution reaches the first comparison with a live receiver in the base register. Slots 4 and 8 hold the stable canonical Boolean bytes at the two offsets.",
                    "The tested register represents the source pointer. Slot 6 is its non-null bit. Clang layout and locations, instruction boundaries and unchanged code apply.",
                    "The proof covers the Boolean decision up to the checked successor addresses. Pointer provenance, successor bodies, other copies and the continuation remain open."
                ])
            } else if spec.inline_site.string_choice.is_some() {
                json!([
                    "Execution reaches the first literal move with a live receiver in the comparison base register. Slot 4 holds its stable canonical Boolean byte.",
                    "The Clang layout and locations, instruction boundaries, fixed executable addresses and unchanged read-only data and code apply.",
                    "The proof covers the selected pointer and literal bytes at the conditional move. It leaves later uses and other copies open."
                ])
            } else if spec.inline_site.fallthrough_call.is_some() {
                json!([
                    "Each comparison is reached with its base register pointing at the live receiver. Slot 4 holds a stable canonical Boolean byte.",
                    "Clang layout and locations, LLVM instruction boundaries, unchanged code and valid stack space for argument setup and the call are assumed.",
                    "The call receives the getter receiver under the System V ABI. The proof covers reaching or skipping this call, leaving the callee body, continuation and other copies open."
                ])
            } else {
                json!([
                    "Only the listed instructions are checked. Reaching each boundary with its base register pointing at the live receiver is a premise.",
                    "Slot 4 is the initialized stable Boolean byte (0 or 1). EAX receives its zero-extended value at this step.",
                    "Clang layout and inline locations, LLVM instruction boundaries and unchanged loaded code apply. No other copy, caller behavior or dispatch is proved."
                ])
            };
            (vec![backend], premises)
        }
        Selection::Nullable(spec) => {
            let projection = source::extract(spec, first, &source, &ast)
                .ok_or("unsupported nullable source or contract")?;
            (vec![check(&projection,layout,ir,&rebuilt,image)?],json!([
                "The supplied relation defines the contract predicate for this build.",
                "Slot 4 is pointer presence. Slot 8 is the initialized unsigned field when present.",
                "Live, aligned objects, standard unique_ptr semantics and no interfering writes.",
                "Clang layout, System V entry, instruction interpretation and unchanged loaded code apply."]))
        }
        Selection::Reference(spec) => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let field = source::reference(spec, first, &source, &roots)
                .ok_or("unsupported direct reference or contract")?;
            let backend = if debug {
                sanitized::check(sanitized::Method::Storage(field), layout, ir, &rebuilt, image)?
            } else {
                contracts_exec::scalar_projection::reference::check(
                    &field, layout, ir, &rebuilt, image,
                )?
            };
            if spec.union_address {
                (vec![backend], json!([
                    "Slot 4 holds the raw address of the named anonymous union member. Equality compares addresses. No stored value is read.",
                    "The aligned receiver and its union storage are live. Forming the member address is valid and the range does not wrap. A later access needs separate lifetime and active-member checks.",
                    "Clang layout, System V entry and unchanged loaded code apply."
                ]))
            } else {
                (vec![backend], json!([
                    "Equality denotes reference identity. Slot 4 holds the address of the named direct field.",
                    "The aligned receiver and subobject are live and their address range does not wrap. Future use requires a live referent.",
                    "The caller establishes the dispatch target. Clang layout, System V entry and unchanged loaded code apply."
                ]))
            }
        }
        Selection::Arguments(spec) => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let f = source::arguments(spec, first, &source, &roots)
                .ok_or("unsupported empty function or argument contract")?;
            use contracts_exec::scalar_projection::arguments as abi;
            let check = if debug { abi::spill::check } else { abi::check };
            let backend = check(&f, layout, ir, &rebuilt, image)?;
            (vec![backend], json!([
                "Each slot represents an initialized parameter value or a live, stable referent. Equality is reflexive and there is no interference.",
                "The caller enters the selected implementation with valid System V call and return state. Argument evaluation and dispatch are caller obligations."
            ]))
        }
        Selection::Empty(spec) => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let empty = source::empty(spec, first, &source, &roots)
                .ok_or("unsupported empty method or contract")?;
            (vec![if debug {
             sanitized::check(sanitized::Method::Empty(empty),layout,ir,&rebuilt,image)?
            } else { contracts_exec::scalar_projection::check_empty(&empty,layout,ir,&rebuilt,image)? }],json!([
                "The receiver is live and aligned. Its selected fields have stable initialized model values and no interfering writer.",
                "Only the selected implementation is checked. Callers establish the dispatch target and valid System V call and return state."
            ]))
        }
        Selection::Pair(spec) => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let (pair, expression, clause) = source::pair(spec, first, &source, &roots)
                .ok_or("unsupported two-field source or contract")?;
            let mut backend = contracts_exec::scalar_projection::pair::check(
                &pair, layout, ir, &rebuilt, image,
            )?;
            backend["expression"] = json!(expression);
            backend["clause"] = json!(clause);
            (vec![backend],json!([
                "Both Boolean fields must be live, initialized to 0 or 1 and stable, even on a short-circuited path.",
                "Slots 4 and 8 hold the fields in rule order. The four cases are 00, 01, 10 and 11.",
                "A live aligned receiver, Clang layout, System V entry and unchanged code apply. Callers must establish the dispatch target."
            ]))
        }
        Selection::Pointer(spec) => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let f = source::pointer(spec, first, &source, &roots)
                .ok_or("unsupported constant pointer definition or contract")?;
            (vec![if debug {
             sanitized::check(sanitized::Method::Pointer(f),layout,ir,&rebuilt,image)?
            } else { contracts_exec::scalar_projection::pointer::check(&f,layout,ir,&rebuilt,image)? }],json!([
                "The specified symbol is entered with a live receiver and the System V ABI. The caller must establish the dispatch target.",
                "Loaded code and any selected read-only string mapping remain unchanged. Only the returned pointer and its nullness are checked."
            ]))
        }
        Selection::Unsigned(spec) => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let literal = source::unsigned(spec, debug, first, &source, &roots)
                .ok_or("unsupported unsigned literal or contract")?;
            let premises = unsigned_premises(spec, &literal.entry, debug)?;
            let proof = unsigned::check(literal, debug, layout, ir, &rebuilt, image)?;
            (vec![proof], premises)
        }
        Selection::Constant(spec) => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let literal = source::constant(spec.constant, &spec.guards, first, &source, &roots)
                .ok_or("unsupported Boolean return or contract")?;
            (
                vec![if debug {
                    sanitized::check(
                        sanitized::Method::Boolean(literal),
                        layout,
                        ir,
                        &rebuilt,
                        image,
                    )?
                } else {
                    contracts_exec::scalar_projection::check_constant(
                        &literal, layout, ir, &rebuilt, image,
                    )?
                }],
                constant_premises(&spec.guards, debug)?,
            )
        }
        Selection::Scalar {
            methods,
            function_local,
            ..
        } => {
            let roots = contracts_frontend_cpp::parse_ast_roots(std::str::from_utf8(&ast)?)?;
            let mut checks = String::new();
            let fields = methods
                .iter()
                .zip(&targets)
                .map(|(g, (_, t))| {
                    if *function_local && g.value_type.is_some() {
                        None
                    } else if g.value_type.is_some() {
                        source::stored(g, t, &source, &roots, layout, &mut checks)
                    } else {
                        source::scalar(g, t, &source, &roots, *function_local)
                    }
                    .ok_or_else(|| format!("unsupported scalar method {}", t.qualified_name))
                })
                .collect::<std::result::Result<Vec<_>, _>>()?;
            if !checks.is_empty() {
                // Reuse the exact expansion. Re-including the source would change
                // __INCLUDE_LEVEL__ and could select a different definition.
                let typed = work.path().join("types.ii");
                write_typed_input(&typed, &expanded, &checks)?;
                let checked = compiler_command(&compiler)
                    .current_dir(build)
                    .args(options)
                    .args([
                        "-Qunused-arguments",
                        "-x",
                        "c++-cpp-output",
                        "-fsyntax-only",
                    ])
                    .arg(&typed)
                    .output()?;
                if !checked.status.success() {
                    return Err(format!(
                        "field type or copy check failed: {}",
                        String::from_utf8_lossy(&checked.stderr)
                    )
                    .into());
                }
            }
            if debug {
                (
                    load::check(&fields, layout, ir, &rebuilt, image)?,
                    load_premises(),
                )
            } else {
                (
                    contracts_exec::scalar_projection::check(&fields, layout, ir, &rebuilt, image)?,
                    json!([
                        "Only this exact implementation is checked. Callers must establish the dispatch target.",
                        "Slot 4 models the field. Reads require an initialized value. Writes require exclusive access and a writable receiver.",
                        "The value is the zero-extended integer bit pattern or a canonical Boolean byte (0 or 1).",
                        "A live aligned receiver, no interference, Clang layout, System V entry and unchanged loaded code apply."
                    ]),
                )
            }
        }
    };
    let image_sha = sha256_file(image)?;
    let mut reports = vec![];
    for (index, ((_, t), backend)) in targets.iter().zip(backends).enumerate() {
        if object_sha != backend["object_sha256"] || image_sha != backend["linked_image"]["sha256"]
        {
            return Err("production artifact changed".into());
        }
        let specification = match &selection {
            Selection::Nullable(spec) => json!(spec),
            Selection::Inline(spec) => json!(spec),
            Selection::Constant(spec) => json!(spec),
            Selection::Unsigned(spec) => json!(spec),
            Selection::Network(spec) => json!(spec),
            Selection::Zeros(spec) => json!(spec),
            Selection::Pointer(spec) => json!(spec),
            Selection::Pair(spec) => json!(spec),
            Selection::Reference(spec) => json!(spec),
            Selection::Arguments(spec) => json!(spec),
            Selection::Empty(spec) => json!(spec),
            Selection::Scalar { methods, .. } => json!(methods[index]),
        };
        let mut premises = premises.clone();
        if backend["projection"]["local_file"].is_string() {
            premises.as_array_mut().ok_or("missing projection premises")?.push(json!(
                    "The linked symbol table and its unique local file marker identify the producing translation unit."
                ));
        }
        if let Selection::Scalar { methods, .. } = &selection {
            if let Some(ty) = &methods[index].value_type {
                let premise = if ty.ends_with(" *") {
                    "The initialized pointer is represented by its 64-bit address. Provenance, lifetime and dereferences remain caller obligations."
                } else {
                    "Equality is identity of the copied unsigned object representation. No overloaded comparison is evaluated."
                };
                premises
                    .as_array_mut()
                    .ok_or("missing projection premises")?
                    .push(json!(premise));
            }
        }
        if backend.get("receiver_guard").is_some()
            && !matches!(selection, Selection::Constant(_) | Selection::Unsigned(_))
        {
            premises
                .as_array_mut()
                .ok_or("missing receiver premises")?
                .push(json!(if matches!(selection, Selection::Reference(_)) {
                    sanitized::STORAGE_PREMISE
                } else if backend["record"]["record_align"] == 16 {
                    sanitized::ALIGNED_EMPTY_PREMISE
                } else {
                    sanitized::PREMISE
                }));
        }
        if debug && matches!(selection, Selection::Arguments(_)) {
            premises
                .as_array_mut()
                .ok_or("missing stack premises")?
                .push(json!(arguments::STACK));
        }
        if let Selection::Empty(spec) = &selection {
            premises
                .as_array_mut()
                .ok_or("missing empty method premises")?
                .extend(
                    empty_conditions(&spec.entry_conditions)
                        .into_iter()
                        .map(Value::String),
                );
        }
        let guard = match &selection {
            Selection::Scalar { methods, .. } => &methods[index].guard,
            Selection::Reference(spec) => &spec.guard,
            _ => &None,
        };
        if let Some(guard) = guard {
            premises.as_array_mut().ok_or("missing projection premises")?.push(guard_premise(guard));
        }
        let binding = json!({"specification":specification,"spec_sha256":sha256_bytes(&spec_bytes),"profile":profile,"config_sha256":config_sha,"compiler":compiler,"source":sc.source_relpath,
            "source_sha256":source_sha,"translation_unit":unit_rel,"translation_unit_sha256":unit_sha,"sidecar_sha256":sc.sha256,"contract_sha256":t.block_sha256,"owner":t.bind.owner,
            "directory":build,"sidecar":sc.relpath,"name":t.qualified_name,"database_sha256":db_sha,"arguments":args,
            "preprocessed_sha256":expanded_sha,"dependencies_sha256":deps_sha,"backend":backend,"premises":premises});
        let (kind, project) = match &selection {
            Selection::Network(_) => (
                "network-order-projection",
                network::project(&binding, false)?,
            ),
            Selection::Zeros(_) => ("zero-count-projection", zeros::project(&binding, false)?),
            Selection::Inline(spec) => {
                let kind = if spec.inline_site.and_pointer_or.is_some() {
                    "inline-pointer-guard"
                } else if spec.inline_site.string_choice.is_some() {
                    "inline-string-choice"
                } else if spec.inline_site.fallthrough_call.is_some() {
                    "inline-field-branch"
                } else {
                    "inline-field-read"
                };
                let mut item = json!({"kind":kind,"binding":binding,
                    "antt_receipt":run(scalar_project(&binding,false)?)?,
                    "site_outcome":"conditional","symbol_outcome":"unproved","whole_project_complete":false});
                item["bridge"] = run(inline_bridge(&item)?)?;
                reports.push(item);
                continue;
            }
            Selection::Nullable(spec) => (
                "nullable-field-projection",
                prove_project(&binding, spec.absent)?,
            ),
            Selection::Reference(_) => {
                ("reference-projection", reference::project(&binding, false)?)
            }
            Selection::Arguments(_) => (
                "empty-function-projection",
                empty_project(&binding, false, Preserved::Arguments)?,
            ),
            Selection::Empty(_) => (
                "empty-method-projection",
                empty_project(&binding, false, Preserved::Fields)?,
            ),
            Selection::Pair(_) => ("boolean-pair-projection", pair_project(&binding, false)?),
            Selection::Pointer(_) => (
                "pointer-return-projection",
                pointer::project(&binding, false)?,
            ),
            Selection::Unsigned(_) => (
                "unsigned-constant-projection",
                unsigned_project(&binding, false)?,
            ),
            Selection::Constant(_) => (
                "constant-return-projection",
                constant_project(&binding, false)?,
            ),
            Selection::Scalar { .. } => {
                ("scalar-field-projection", scalar_project(&binding, false)?)
            }
        };
        reports.push(
            json!({"kind":kind,"binding":binding,"antt_receipt":run(project)?,
            "symbol_outcome":"conditional","whole_project_complete":false}),
        );
    }
    if config_sha != sha256_file(config)?
        || compiler != probe_compiler_identity(&discover_compiler("clang++")?)?
        || source_sha != sha256_file(&source)?
        || unit_sha != sha256_file(&unit)?
        || sha256_file(&strict_contained_path(&root, &sc.relpath)?)? != sc.sha256
        || sha256_file(&object)? != object_sha
        || sha256_file(image)? != image_sha
        || parsed_db.raw != read_regular_bytes(database)?
        || spec_bytes != read_regular_bytes(spec_file)?
        || compile(&["-E"], None)? != (expanded, deps)
    {
        return Err("input changed during verification".into());
    }
    match selection {
        Selection::Nullable(_)
        | Selection::Inline(_)
        | Selection::Unsigned(_)
        | Selection::Network(_)
        | Selection::Zeros(_)
        | Selection::Constant(_)
        | Selection::Pointer(_)
        | Selection::Reference(_)
        | Selection::Empty(_)
        | Selection::Arguments(_)
        | Selection::Pair(_) => Ok(reports.remove(0)),
        Selection::Scalar { .. } => Ok(
            json!({"kind":"scalar-projections","projections":reports,"whole_project_complete":false}),
        ),
    }
}

/// Caller-selected production inputs. The specification is always relative
/// to the repository, never supplied by a prior report.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub profile: String,
    pub spec: String,
    pub database: std::path::PathBuf,
    pub image: std::path::PathBuf,
}

/// Constructed only after both compiler checks and the verified build.
/// Restoration requires an independently trusted snapshot digest and live checks.
pub struct Checked {
    root: std::path::PathBuf,
    request: Request,
    project: std::path::PathBuf,
    report: Value,
}

fn bridge_project(source: &Value, fallback: u8) -> Result<AnTTProjectInput> {
    let mut project = AnTTProjectInput::new("projection_bridge");
    let mut code = String::new();
    for present in 0..=1 {
        let name = format!("branch_{present}");
        code.push_str(&format!(
            "
pub {name} : (args frame : ℕ → ℕ) →
    let m = put (put frame 4 {present}) 0 0 in
    run (branch (cell (literal 4))
      (finish 1 (cell (literal 8)) (literal 0))
      (finish 1 (literal {fallback}) (literal 0))) args m ≡
    put (put (put m 0 1) 1 (cond (eqb {present} 0) {fallback} (m 8))) 3 0
{name} args frame = refl
"
        ));
        project.show_theorem(format!("projection_bridge.{name}"));
    }
    project.add_file("src/Lib.antt", crate::members::source_text(source, &code)?);
    Ok(project)
}

impl Checked {
    fn finish(
        root: &Path,
        request: &Request,
        source: Value,
        work: &Path,
        cache: &Path,
    ) -> Result<Vec<Self>> {
        let reports = if source["kind"] == "scalar-projections" {
            // Each method has its own premise, source proof and bridge. Only the
            // normalized identity function and its verified build are shared.
            let mut pairs = vec![];
            let mut bindings = vec![];
            for item in source["projections"]
                .as_array()
                .ok_or("missing scalar projections")?
            {
                let bridge = run(scalar_project(item, true)?)?;
                bindings.push(canonical_json_sha256(&(item, &bridge))?);
                pairs.push((item, bridge));
            }
            let backend =
                crate::getter_backend::scalar(canonical_json_sha256(&bindings)?, work, cache)?;
            pairs.into_iter().enumerate().map(|(index,(item,bridge))|json!({
                "source":item,"bridge":bridge,"backend":backend,
                "scalar_bindings":bindings,"scalar_index":index,
                "assumptions":["The supplied build and linked image define the deployment being checked.",
                "The normalized value is the field read into the return register or the argument written to the field, with canonical Boolean bytes.",
                "The Rattle theorem covers identity on this input. The mapping relies on checked Clang and System V instruction forms."]
            })).collect::<Vec<_>>()
        } else if source["kind"] == "network-order-projection" {
            let bridge = run(network::project(&source, true)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::reflection(
                binding,
                network::top(&source["binding"])?,
                work,
                cache,
            )?;
            vec![
                json!({"source":source,"bridge":bridge,"backend":backend,"assumptions":network::ASSUMPTIONS}),
            ]
        } else if source["kind"] == "zero-count-projection" {
            let bridge = run(zeros::project(&source, true)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::count(
                binding,
                zeros::top(&source["binding"])?,
                work,
                cache,
            )?;
            vec![
                json!({"source":source,"bridge":bridge,"backend":backend,"assumptions":zeros::ASSUMPTIONS}),
            ]
        } else if source["kind"] == "reference-projection" {
            let bridge = run(reference::project(&source, true)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let offset = reference::offset(&source["binding"])?;
            let backend = crate::getter_backend::reference(binding, offset, work, cache)?;
            vec![json!({"source":source,"bridge":bridge,"backend":backend,
                "assumptions":["The supplied image enters this exact implementation with the receiver address in RDI.",
                    "Rattle checks the 64-bit address calculation. Pointer provenance, lifetime and caller dispatch remain external."]})]
        } else if matches!(
            source["kind"].as_str(),
            Some("empty-method-projection" | "empty-function-projection")
        ) {
            let bridge = run(empty_project(&source, true, preserved_slots(&source))?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::scalar(binding, work, cache)?;
            vec![json!({"source":source,"bridge":bridge,"backend":backend,
                "assumptions":["The selected symbol is entered in the supplied immutable image. Dispatch selection remains external.",
                "Rattle checks identity on an arbitrary normalized word of the frame. The function never accesses an argument referent or receiver. Any private stack writes are outside the observable frame."]})]
        } else if source["kind"] == "boolean-pair-projection" {
            let table =
                serde_json::from_value(source["binding"]["specification"]["truth_table"].clone())?;
            let bridge = run(pair_project(&source, true)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::pair(binding, table, work, cache)?;
            vec![json!({"source":source,"bridge":bridge,"backend":backend,
                "assumptions":["The exact symbol is entered in the supplied image. Virtual dispatch is a caller obligation.",
                "The two inputs are initialized, stable canonical Boolean bytes. The Rattle theorem covers the four normalized results."]})]
        } else if source["kind"] == "pointer-return-projection" {
            let bridge = run(pointer::project(&source, true)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::pointer(
                binding,
                pointer::address(&source["binding"])?,
                work,
                cache,
            )?;
            vec![json!({"source":source,"bridge":bridge,"backend":backend,
                "assumptions":["The specified implementation is entered in the supplied immutable image. Virtual dispatch and inlined copies are caller obligations.",
                    "Rattle checks the numeric address. The checked image mapping and the System V calling convention supply its pointer interpretation."]})]
        } else if source["kind"] == "unsigned-constant-projection" {
            let value = serde_json::from_value(
                source["binding"]["specification"]["unsigned_constant"].clone(),
            )?;
            let bridge = run(unsigned_project(&source, true)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::constant(binding, value, work, cache)?;
            let mut assumptions: Vec<String> =
                serde_json::from_value(source["binding"]["premises"].clone())?;
            assumptions.push("The supplied immutable image enters the selected definition directly. Inlined callers are outside this proof.".into());
            assumptions.push("Rattle checks the unsigned byte. The checked System V return instructions preserve this value at the declared result width.".into());
            vec![
                json!({"source":source,"bridge":bridge,"backend":backend,"assumptions":assumptions}),
            ]
        } else if source["kind"] == "constant-return-projection" {
            let value = u8::from(serde_json::from_value::<bool>(
                source["binding"]["specification"]["constant"].clone(),
            )?);
            let bridge = run(constant_project(&source, true)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::constant(binding, value, work, cache)?;
            vec![json!({"source":source,"bridge":bridge,"backend":backend,
                "assumptions":["The supplied build and linked image define the deployment being checked.",
                "The exact symbol is entered directly. Virtual dispatch and inlined callers are outside this proof.",
                "The Rattle theorem checks the constant byte. The mapping uses the checked Clang and System V Boolean return forms."]})]
        } else {
            let fallback =
                serde_json::from_value(source["binding"]["specification"]["absent"].clone())?;
            let bridge = run(bridge_project(&source, fallback)?)?;
            let binding = canonical_json_sha256(&(&source, &bridge))?;
            let backend = crate::getter_backend::nullable(binding, fallback, work, cache)?;
            let report = json!({"source":source,"bridge":bridge,"backend":backend,
            "assumptions":["The supplied build and linked image define the deployment being checked.",
             "The normalized inputs are pointer presence (0 or 1) and the extracted unsigned field.",
             "The Rattle theorem covers this normalized function. The C++ mapping uses checked Clang and System V instruction forms."]});
            vec![report]
        };
        // Keep the checked files in distinct directories while allowing
        // Bazel to reuse the same workspace path for subsequent targets.
        let parent = work.parent().ok_or("missing production workspace parent")?;
        let retained = tempfile::Builder::new()
            .prefix("projection-")
            .tempdir_in(parent)?;
        let project = retained.path().join("project");
        for entry in std::fs::read_dir(work)? {
            let entry = entry?;
            if entry.file_type()?.is_symlink()
                && entry.file_name().to_string_lossy().starts_with("bazel-")
            {
                std::fs::remove_file(entry.path())?;
            }
        }
        std::fs::rename(work, &project)?;
        let _ = retained.keep();
        let proofs = reports
            .into_iter()
            .map(|mut report| {
                report["retained_project"] = json!(project);
                Self {
                    root: root.to_owned(),
                    request: request.clone(),
                    project: project.clone(),
                    report,
                }
            })
            .collect::<Vec<_>>();
        recheck_all(&proofs, 1)?;
        Ok(proofs)
    }

    pub fn report(&self) -> &Value {
        &self.report
    }

    /// Re-resolve includes even on a warm proof hit, then re-pin the live
    /// binary, generated inputs, action graph and retained theorem.
    pub fn recheck(&self) -> Result<()> {
        recheck_all([self], 1)
    }

    fn recheck_inputs(&self, pass: &mut live::Pass, replay: &mut Replay) -> Result<()> {
        check_record(&self.report)?;
        let b = &self.report["source"]["binding"];
        let r = &self.request;
        let get = |k: &str| b[k].as_str().ok_or("missing projection binding");
        let src = strict_contained_path(&self.root, get("source")?)?;
        let side = strict_contained_path(&self.root, get("sidecar")?)?;
        let rule = strict_contained_path(&self.root, &r.spec)?;
        let live_rule = replay.read_rule(&rule)?;
        let selection = &live_rule.selection;
        if selection.unit(get("source")?) != get("translation_unit")? {
            return Err("changed projection translation unit".into());
        }
        let unit = strict_contained_path(&self.root, get("translation_unit")?)?;
        let expected = match selection {
            Selection::Nullable(spec) => json!(spec),
            Selection::Inline(spec) => json!(spec),
            Selection::Constant(spec) => json!(spec),
            Selection::Unsigned(spec) => json!(spec),
            Selection::Network(spec) => json!(spec),
            Selection::Zeros(spec) => json!(spec),
            Selection::Pointer(spec) => json!(spec),
            Selection::Pair(spec) => json!(spec),
            Selection::Reference(spec) => json!(spec),
            Selection::Arguments(spec) => json!(spec),
            Selection::Empty(spec) => json!(spec),
            Selection::Scalar { methods, .. } => {
                let index: usize = serde_json::from_value(self.report["scalar_index"].clone())?;
                if self.report["scalar_bindings"].as_array().map(Vec::len) != Some(methods.len()) {
                    return Err("changed scalar group".into());
                }
                json!(methods.get(index).ok_or("missing scalar method")?)
            }
        };
        if expected != b["specification"]
            || live_rule.digest != b["spec_sha256"]
            || pass.digest(&rule)? != b["spec_sha256"]
        {
            return Err("changed projection rule".into());
        }
        let args: Vec<String> = serde_json::from_value(b["arguments"].clone())?;
        let [_, opts @ .., _, obj, _, _] = args.as_slice() else {
            return Err("missing compiler args".into());
        };
        let directory = get("directory")?;
        let source_tools = &self.report["source"]["antt_receipt"]["tools"];
        if source_tools != &self.report["bridge"]["tools"]
            || pass.tools.antt != source_tools["antt_sha256"]
            || pass.tools.core != source_tools["antt_core_sha256"]
            || r.profile != b["profile"]
            || json!(pass.tools.compiler) != b["compiler"]
            || pass.digest(&src)? != b["source_sha256"]
            || pass.digest(&unit)? != b["translation_unit_sha256"]
            || args.last().map(Path::new) != Some(unit.as_path())
            || pass.digest(&side)? != b["sidecar_sha256"]
            || pass.digest(&self.root.join("contracts.toml"))? != b["config_sha256"]
            || pass.digest(&r.database)? != b["database_sha256"]
            || pass.digest(&r.image)? != b["backend"]["linked_image"]["sha256"]
            || pass.digest(&strict_contained_path(Path::new(directory), obj)?)?
                != b["backend"]["object_sha256"]
        {
            return Err("stale production projection".into());
        }
        pass.check_unit(&self.root, unit, directory, opts, b)?;
        let data = &self.report["backend"]["evidence"];
        for (k, prefix) in [("inputs", ""), ("artifacts", "checked-artifacts/")] {
            for (rel, hash) in data[k].as_object().ok_or("missing backend files")? {
                let file = strict_contained_path(&self.project, &format!("{prefix}{rel}"))?;
                if pass.digest(&file)? != *hash {
                    return Err(format!("changed projection artifact {rel}").into());
                }
            }
        }
        crate::getter_backend::replay_tools(
            &self.project,
            data,
            &pass.tools.backend,
            &mut replay.action,
        )?;
        if pass.digest(&self.project.join("build.log"))? != data["build_log_sha256"] {
            return Err("changed build evidence".into());
        }
        Ok(())
    }
}

struct Rule {
    raw: Vec<u8>,
    selection: Selection,
    digest: String,
}

// Scalar proofs are adjacent. Keep one entry per input and re-read the
// current file for every proof, even within a group.
#[derive(Default)]
struct Replay {
    rule: Option<Rule>,
    action: Option<crate::getter_backend::ValidatedAction>,
}

impl Replay {
    fn read_rule(&mut self, path: &Path) -> Result<&Rule> {
        let raw = read_regular_bytes(path)?;
        if self.rule.as_ref().is_none_or(|rule| rule.raw != raw) {
            self.rule = Some(Rule {
                selection: serde_json::from_slice(&raw)?,
                digest: sha256_bytes(&raw),
                raw,
            });
        }
        Ok(self.rule.as_ref().expect("just populated the rule"))
    }
}

pub fn recheck_all<'a>(
    proofs: impl IntoIterator<Item = &'a Checked>,
    workers: usize,
) -> Result<()> {
    let proofs: Vec<_> = proofs.into_iter().collect();
    if proofs.is_empty() {
        return Ok(());
    }
    let mut pass = live::Pass::start()?;
    {
        let mut replay = Replay::default();
        for proof in &proofs {
            proof.recheck_inputs(&mut pass, &mut replay)?;
        }
    }
    // Re-pin shared inputs before releasing the measurements. No state
    // survives this call, including on snapshot restore or a warm hit.
    pass.finish(workers, proofs.len() > 1)
}

fn validate(project: &AnTTProjectInput, receipt: &AnTTReceipt) -> Result<()> {
    receipt.verify_integrity()?;
    if receipt.verdict != DualKernelVerdict::Passed
        || receipt.allow_axioms_used
        || receipt.allow_holes_used
        || receipt.project_name != project.project_name
        || receipt.native_extensions != project.native_extensions
        || receipt.dual_kernel.shown_theorems != project.shown_theorems
        || receipt.dual_kernel.axioms_none_count != project.shown_theorems.len()
        || project.files.iter().any(|(path, code)| {
            receipt.input_digests.get(path) != Some(&sha256_bytes(code.as_bytes()))
        })
    {
        return Err("projection receipt does not prove this program".into());
    }
    Ok(())
}

fn run(project: AnTTProjectInput) -> Result<Value> {
    let receipt = AnTTRunner::discover()?.verify_project(&project)?;
    validate(&project, &receipt)?;
    Ok(json!(receipt))
}

/// Check structural integrity without opening any paths supplied by a bundle.
/// Admission to the live catalog separately requires a checked build.
pub fn check_record(report: &Value) -> Result<()> {
    let source = &report["source"];
    let b = &source["binding"];
    let bridge = &report["bridge"];
    let pair = canonical_json_sha256(&(source, bridge))?;
    let (binding, scope, src, link, files) = match source["kind"].as_str() {
        Some("scalar-field-projection") => {
            let bindings: Vec<String> = serde_json::from_value(report["scalar_bindings"].clone())?;
            let index: usize = serde_json::from_value(report["scalar_index"].clone())?;
            if bindings.get(index) != Some(&pair)
                || bindings.len() > 128
                || bindings
                    .iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
                    != bindings.len()
                || bindings
                    .iter()
                    .any(|v| !contracts_schema::is_valid_sha256_hex(v))
            {
                return Err("invalid scalar bindings".into());
            }
            let binding = canonical_json_sha256(&bindings)?;
            let files = crate::getter_backend::scalar_sources(&binding);
            (
                binding,
                "generated-scalar-projection",
                scalar_project(b, false)?,
                scalar_project(source, true)?,
                files,
            )
        }
        Some("network-order-projection") => {
            if report["assumptions"] != json!(network::ASSUMPTIONS) {
                return Err("changed network assumptions".into());
            }
            let files = crate::getter_backend::index_sources(&pair, Some(network::top(b)?));
            (
                pair,
                "generated-byte-index",
                network::project(b, false)?,
                network::project(source, true)?,
                files,
            )
        }
        Some("zero-count-projection") => {
            if report["assumptions"] != json!(zeros::ASSUMPTIONS) {
                return Err("changed count assumptions".into());
            }
            let files = crate::getter_backend::index_sources(&pair, zeros::top(b)?);
            (
                pair,
                "generated-zero-count",
                zeros::project(b, false)?,
                zeros::project(source, true)?,
                files,
            )
        }
        Some("reference-projection") => {
            let files = crate::getter_backend::reference_sources(&pair, reference::offset(b)?);
            (
                pair,
                "generated-reference-projection",
                reference::project(b, false)?,
                reference::project(source, true)?,
                files,
            )
        }
        Some("empty-method-projection" | "empty-function-projection") => {
            let slots = preserved_slots(source);
            let files = crate::getter_backend::scalar_sources(&pair);
            (
                pair,
                "generated-scalar-projection",
                empty_project(b, false, slots)?,
                empty_project(source, true, slots)?,
                files,
            )
        }
        Some("boolean-pair-projection") => {
            let table = serde_json::from_value(b["specification"]["truth_table"].clone())?;
            let files = crate::getter_backend::pair_sources(&pair, table);
            (
                pair,
                "generated-boolean-pair",
                pair_project(b, false)?,
                pair_project(source, true)?,
                files,
            )
        }
        Some("pointer-return-projection") => {
            let files = crate::getter_backend::pointer_sources(&pair, pointer::address(b)?);
            (
                pair,
                "generated-pointer-projection",
                pointer::project(b, false)?,
                pointer::project(source, true)?,
                files,
            )
        }
        Some("unsigned-constant-projection") => {
            let value = serde_json::from_value(b["specification"]["unsigned_constant"].clone())?;
            let files = crate::getter_backend::constant_sources(&pair, value);
            (
                pair,
                "generated-constant-projection",
                unsigned_project(b, false)?,
                unsigned_project(source, true)?,
                files,
            )
        }
        Some("constant-return-projection") => {
            let value = u8::from(serde_json::from_value::<bool>(
                b["specification"]["constant"].clone(),
            )?);
            let files = crate::getter_backend::constant_sources(&pair, value);
            (
                pair,
                "generated-constant-projection",
                constant_project(b, false)?,
                constant_project(source, true)?,
                files,
            )
        }
        Some("nullable-field-projection") => {
            let fallback = serde_json::from_value(b["specification"]["absent"].clone())?;
            let files = crate::getter_backend::nullable_sources(&pair, fallback);
            (
                pair,
                "generated-nullable-projection",
                prove_project(b, fallback)?,
                bridge_project(source, fallback)?,
                files,
            )
        }
        _ => return Err("unexpected projection".into()),
    };
    validate(
        &src,
        &serde_json::from_value(source["antt_receipt"].clone())?,
    )?;
    validate(&link, &serde_json::from_value(bridge.clone())?)?;
    let backend = &report["backend"];
    let data = &backend["evidence"];
    let artifacts = &data["artifacts"];
    if source["symbol_outcome"] != "conditional"
        || backend["scope"] != scope
        || data["projection_binding"] != binding
        || data["actions_bytes"].as_u64().is_none()
        || backend["evidence_sha256"] != canonical_json_sha256(data)?
        || artifacts["checked"] != artifacts["checked.verdict"]
        || ["checked", "checked.theorem"].iter().any(|k| {
            !artifacts[*k]
                .as_str()
                .is_some_and(contracts_schema::is_valid_sha256_hex)
        })
        || files
            .iter()
            .any(|(key, code)| data["inputs"][*key] != sha256_bytes(code.as_bytes()))
    {
        return Err("mismatched projection backend".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grouped_targets_preserve_selection_and_error_order() {
        let parse = |file: &str, id: &str, profile: &str| {
            let bind = json!({"id":id, "owner":{"file":file, "line":1}, "profiles":{profile:{}}});
            let text = format!("//@ target demo::view::{id}()\n//@ bind {bind}\n//@ status ready\nvoid c_{id}();\n");
            contracts_sidecar::parse_sidecar_str(
                &format!("{file}.contracts.hpp"),
                &text,
                Some(file),
            )
            .unwrap()
        };
        let mut files = vec![
            parse("a.cc", "a", "dev"),
            parse("b.cc", "b", "dev"),
            parse("c.cc", "a", "other"),
        ];
        let targets = active_targets(&files, "dev", &["b", "a"]).unwrap();
        assert_eq!(targets[0].0.source_relpath, "b.cc");
        assert_eq!(targets[1].0.source_relpath, "a.cc");
        assert!(active_targets(&files, "dev", &["a", "a"]).is_err());
        files[1].target_blocks[0].bind.owner.file = "wrong.cc".into();
        assert!(active_targets(&files, "dev", &["a", "b"]).is_err());
        files.push(parse("d.cc", "a", "dev"));
        for (ids, expected) in [
            (["a", "missing"], "expected one active definition"),
            (["missing", "a"], "missing active target"),
        ] {
            assert_eq!(
                active_targets(&files, "dev", &ids).unwrap_err().to_string(),
                expected
            );
        }
        assert!(active_targets(&files, "dev", &["a"]).is_err());
    }

    #[test]
    fn replay_reads_the_current_rule_even_for_adjacent_methods() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("rule.json");
        let mut replay = Replay::default();
        let first = br#"{"methods":[{"target_id":"a","field":"x"},{"target_id":"b","field":"y"}]}"#;
        std::fs::write(&path, first).unwrap();
        let rule = replay.read_rule(&path).unwrap();
        let saved = rule.raw.as_ptr();
        assert_eq!(rule.selection.unit("a.cc"), "a.cc");
        let same = replay.read_rule(&path).unwrap();
        assert_eq!(same.raw.as_ptr(), saved);
        assert_eq!(same.selection.unit("b.cc"), "b.cc");
        let second = br#"{"methods":[],"translation_unit":"other.cc"}"#;
        std::fs::write(&path, second).unwrap();
        let changed = replay.read_rule(&path).unwrap();
        assert_eq!(changed.digest, sha256_bytes(second));
        assert_eq!(changed.selection.unit("a.cc"), "other.cc");
        std::fs::write(&path, b"{").unwrap();
        assert!(replay.read_rule(&path).is_err());
        std::fs::remove_file(&path).unwrap();
        assert!(replay.read_rule(&path).is_err());
    }

    #[test]
    fn typed_input_appends_checks_without_reencoding_the_expansion() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("types.ii");
        write_typed_input(&path, b"// \xff\r\nint x;", "\nstatic_assert(true);").unwrap();
        assert_eq!(
            std::fs::read(path).unwrap(),
            b"// \xff\r\nint x;\nstatic_assert(true);"
        );
    }

    #[test]
    fn predicate_bridge_exhausts_the_declared_inputs() {
        let table = json!([true, true, false, true]);
        let fields = json!(["required", "present"]);
        let source = json!({"binding":{
            "specification":{"target_id":"example","truth_table":table,"fields":fields},
            "backend":{
                "projection":{"receiver":"demo::flags","symbol":"ready","table":table,"fields":fields},
                "llvm_table":table,"machine_table":table,
                "expression":{"Not":{"And":[{"Field":"required"},{"Not":{"Field":"present"}}]}},
                "clause":"result == !(self.required && !self.present)"
            }
        }});
        for kind in ["llvm_table", "machine_table"] {
            for i in 0..4 {
                let mut altered = source.clone();
                altered["binding"]["backend"][kind][i] = json!(!table[i].as_bool().unwrap());
                assert!(pair_project(&altered, true).is_err());
            }
        }
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_some() {
            let receipt = run(pair_project(&source, true).unwrap()).unwrap();
            assert_eq!(receipt["dual_kernel"]["axioms_none_count"], 4);
            assert_eq!(
                receipt["dual_kernel"]["shown_theorems"],
                json!([
                    "boolean_bridge.inputs_0_0",
                    "boolean_bridge.inputs_0_1",
                    "boolean_bridge.inputs_1_0",
                    "boolean_bridge.inputs_1_1"
                ])
            );
        }
    }

    #[test]
    fn bridge_cannot_move_between_programs() {
        if std::env::var_os("ANTT_REQUIRE_REAL_TOOLS").is_none() {
            return;
        }
        let source = json!({"field":"value"});
        let project = bridge_project(&source, 31).unwrap();
        let receipt = AnTTRunner::discover()
            .unwrap()
            .verify_project(&project)
            .unwrap();
        validate(&project, &receipt).unwrap();
        assert!(validate(&bridge_project(&source, 32).unwrap(), &receipt).is_err());
        assert!(validate(
            &bridge_project(&json!({"field":"other"}), 31).unwrap(),
            &receipt
        )
        .is_err());
        assert!(validate(&prove_project(&source, 31).unwrap(), &receipt).is_err());
    }

    #[test]
    fn compile_db_cache_shares_parsed_database_and_reloads_on_change() {
        let dir = tempfile::tempdir().unwrap();
        let db_path = dir.path().join("compile_commands.json");
        let content1 = serde_json::to_vec(&json!([
            {
                "directory": "/build",
                "file": "/src/a.cc",
                "arguments": ["/usr/bin/clang++", "-c", "/src/a.cc"]
            },
            {
                "directory": "/build",
                "file": "/src/dup.cc",
                "arguments": ["/usr/bin/clang++", "-c", "/src/dup.cc"]
            },
            {
                "directory": "/build",
                "file": "/src/dup.cc",
                "arguments": ["/usr/bin/clang++", "-O2", "-c", "/src/dup.cc"]
            }
        ]))
        .unwrap();
        std::fs::write(&db_path, &content1).unwrap();

        TEST_COMPILE_DB_PARSES.with(|c| c.set(0));
        let cache = CompileDbCache::default();
        let first = cache.load(&db_path).unwrap();
        let second = cache.load(&db_path).unwrap();
        assert!(Arc::ptr_eq(&first, &second));
        assert_eq!(TEST_COMPILE_DB_PARSES.with(|c| c.get()), 1);
        assert_eq!(first.row_for(Path::new("/src/a.cc")).unwrap().file, "/src/a.cc");
        assert!(first.row_for(Path::new("/src/dup.cc")).is_err());
        assert!(first.row_for(Path::new("/src/missing.cc")).is_err());

        // Modifying the database on disk invalidates the cached entry fail-closed.
        let content2 = serde_json::to_vec(&json!([
            {
                "directory": "/build",
                "file": "/src/b.cc",
                "arguments": ["/usr/bin/clang++", "-c", "/src/b.cc"]
            }
        ]))
        .unwrap();
        std::fs::write(&db_path, &content2).unwrap();
        let third = cache.load(&db_path).unwrap();
        assert!(!Arc::ptr_eq(&first, &third));
        assert_eq!(TEST_COMPILE_DB_PARSES.with(|c| c.get()), 2);
        assert!(third.row_for(Path::new("/src/a.cc")).is_err());
        assert_eq!(third.row_for(Path::new("/src/b.cc")).unwrap().file, "/src/b.cc");
    }

    #[test]
    fn sidecar_index_cache_shares_index_and_matches_active_targets_semantics() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir(root.join("include")).unwrap();
        for (name, id) in [("a", "a"), ("b", "b")] {
            let src = format!("include/{name}.hh");
            std::fs::write(root.join(&src), "").unwrap();
            let bind = json!({"id": id, "owner": {"file": src, "line": 1}, "profiles": {"dev": {}}});
            let text = format!(
                "//@ target demo::view::{id}()\n//@ bind {bind}\n//@ status ready\nvoid c_{id}();\n"
            );
            std::fs::write(root.join(format!("{src}.contracts.hpp")), text).unwrap();
        }
        let opts = ScanOptions {
            source_roots: vec!["include".into()],
            exclude_prefixes: vec![],
            paths: vec![],
            sidecar_root: None,
        };

        TEST_SIDECAR_INDEX_BUILDS.with(|c| c.set(0));
        let cache = SidecarIndexCache::default();
        let (sc1, idx1) = cache.load(root, &opts).unwrap();
        let (sc2, idx2) = cache.load(root, &opts).unwrap();
        assert!(Arc::ptr_eq(&sc1, &sc2));
        assert!(Arc::ptr_eq(&idx1, &idx2));
        assert_eq!(TEST_SIDECAR_INDEX_BUILDS.with(|c| c.get()), 1);

        let direct = active_targets(&sc1, "dev", &["b", "a"]).unwrap();
        let indexed = active_targets_indexed(&sc1, &idx1, "dev", &["b", "a"]).unwrap();
        assert_eq!(direct.len(), indexed.len());
        for ((da, dt), (ia, it)) in direct.iter().zip(&indexed) {
            assert_eq!(da.relpath, ia.relpath);
            assert_eq!(dt.bind.id, it.bind.id);
        }
        assert!(active_targets_indexed(&sc1, &idx1, "dev", &["a", "a"]).is_err());
        assert_eq!(
            active_targets_indexed(&sc1, &idx1, "dev", &["missing", "a"])
                .unwrap_err()
                .to_string(),
            "missing active target"
        );
    }
}
