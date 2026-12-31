//! Language-agnostic CFG/SSA verification IR (`cpp-contracts.cfg-ssa.v1`).
//!
//! Captures structured control flow, SSA bindings and phi nodes, mutable
//! field/index/slice state updates, loop headers with invariants and ranking
//! (`decreases`) terms, modular function call contracts (`requires`, `ensures`,
//! `modifies`), explicit exception-unwind edges paired with `ensures_on_throw`,
//! and explicit fail-closed `UnsupportedIrConstruct` markers.
//!
//! All structures enforce `#[serde(deny_unknown_fields)]` and deterministic
//! canonical SHA-256 fingerprinting.

use contracts_schema::{canonical_json_sha256, is_valid_sha256_hex};
use serde::{de, Deserialize, Deserializer, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::error::IrError;
use crate::shared_ir::{SharedExpr, SharedLanguage, SharedParameter, SharedType, SourceSpan};

/// CFG/SSA verification IR schema version.
pub const CFG_IR_SCHEMA_VERSION: u32 = 1;

/// CFG/SSA verification IR semantics identifier.
pub const CFG_IR_SEMANTICS: &str = "cpp-contracts.cfg-ssa.v1";

/// Strongly typed basic-block identifier within a [`CfgFunction`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct BlockId(pub u32);

impl fmt::Display for BlockId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bb{}", self.0)
    }
}

/// Versioned SSA variable binding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SsaVar {
    pub name: String,
    pub version: u32,
    #[serde(rename = "type")]
    pub ty: SharedType,
}

impl SsaVar {
    pub fn new(name: impl Into<String>, version: u32, ty: SharedType) -> Self {
        Self {
            name: name.into(),
            version,
            ty,
        }
    }

    pub fn ssa_name(&self) -> String {
        format!("{}_{}", self.name, self.version)
    }

    pub fn validate(&self, label: &str) -> Result<(), IrError> {
        if self.name.trim().is_empty() {
            return Err(IrError::InvalidIr(format!(
                "{label}.name must be non-empty"
            )));
        }
        self.ty.validate(false, &format!("{label}.type"))
    }
}

/// Incoming value along a predecessor edge for a [`PhiNode`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PhiIncoming {
    pub predecessor: BlockId,
    pub value: SharedExpr,
}

/// SSA phi node merging incoming values at a basic-block entry.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PhiNode {
    pub target: SsaVar,
    pub incoming: Vec<PhiIncoming>,
}

/// Frame specification target for `//@ modifies` clauses and modular call framing.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum ModifiesTarget {
    /// Function/callee modifies no observable state (`modifies nothing`).
    Nothing,
    /// Modifies a whole variable or object (`self`, `x`).
    Variable { name: String },
    /// Modifies a field path (`self.size`, `ptr->head.next`).
    Field {
        base: Box<SharedExpr>,
        field: String,
    },
    /// Modifies a single element (`buf[i]`).
    Index {
        base: Box<SharedExpr>,
        index: Box<SharedExpr>,
    },
    /// Modifies a contiguous slice range (`buf[lo..hi]` or `buf[lo..=hi]`).
    SliceRange {
        base: Box<SharedExpr>,
        lower: Box<SharedExpr>,
        upper: Box<SharedExpr>,
        #[serde(default)]
        inclusive: bool,
    },
    /// Modifies the pointee of a pointer (`*ptr`).
    Deref { pointer: Box<SharedExpr> },
}

impl ModifiesTarget {
    pub fn validate(&self, label: &str) -> Result<(), IrError> {
        match self {
            Self::Nothing => Ok(()),
            Self::Variable { name } => {
                if name.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.name must be non-empty"
                    )));
                }
                Ok(())
            }
            Self::Field { base, field } => {
                if field.trim().is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{label}.field must be non-empty"
                    )));
                }
                base.validate_contract_expr(&format!("{label}.base"))
            }
            Self::Index { base, index } => {
                base.validate_contract_expr(&format!("{label}.base"))?;
                index.validate_contract_expr(&format!("{label}.index"))
            }
            Self::SliceRange {
                base,
                lower,
                upper,
                ..
            } => {
                base.validate_contract_expr(&format!("{label}.base"))?;
                lower.validate_contract_expr(&format!("{label}.lower"))?;
                upper.validate_contract_expr(&format!("{label}.upper"))
            }
            Self::Deref { pointer } => pointer.validate_contract_expr(&format!("{label}.pointer")),
        }
    }
}

/// Loop header metadata attached to a [`BasicBlock`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LoopHeader {
    /// Loop invariants verified on entry and preserved across every back-edge.
    #[serde(default)]
    pub invariants: Vec<SharedExpr>,
    /// Optional well-founded ranking expression (`//@ decreases`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decreases: Option<SharedExpr>,
    /// Basic blocks comprising the loop body (typically including the header).
    #[serde(default)]
    pub body_blocks: Vec<BlockId>,
    /// Back-edge predecessor blocks that branch back to this loop header.
    #[serde(default)]
    pub back_edges: Vec<BlockId>,
}

/// Explicit exception-unwind control-flow edge paired with `ensures_on_throw`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnwindEdge {
    pub target: BlockId,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exception_type: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ensures_on_throw: Vec<SharedExpr>,
}

/// Ordered CFG/SSA statement inside a [`BasicBlock`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum CfgStmt {
    /// Pure SSA assignment (`target = value`).
    Assign {
        target: SsaVar,
        value: Box<SharedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Load a struct/record field into an SSA variable (`target = base.field`).
    FieldLoad {
        target: SsaVar,
        base: Box<SharedExpr>,
        field: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Store a value into a struct/record field (`base.field = value`).
    FieldStore {
        base: Box<SharedExpr>,
        field: String,
        value: Box<SharedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Load an indexed element into an SSA variable (`target = base[index]`).
    IndexLoad {
        target: SsaVar,
        base: Box<SharedExpr>,
        index: Box<SharedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Store an indexed element (`base[index] = value`).
    IndexStore {
        base: Box<SharedExpr>,
        index: Box<SharedExpr>,
        value: Box<SharedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Contiguous slice/memory copy (`dst[dst_offset..+len] = src[src_offset..+len]`).
    SliceCopy {
        dst: Box<SharedExpr>,
        dst_offset: Box<SharedExpr>,
        src: Box<SharedExpr>,
        src_offset: Box<SharedExpr>,
        len: Box<SharedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Proof obligation assertion (must be proved valid).
    Assert {
        condition: Box<SharedExpr>,
        message: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Path/specification assumption (assumed along the current control-flow path).
    Assume {
        condition: Box<SharedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Modular function call carrying callee `requires` obligations, `ensures`
    /// & `modifies` framing assumptions, and an optional exception-unwind edge.
    Call {
        callee_symbol: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        callee_id: Option<String>,
        #[serde(default)]
        args: Vec<SharedExpr>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        result_binding: Option<SsaVar>,
        #[serde(default)]
        callee_requires: Vec<SharedExpr>,
        #[serde(default)]
        callee_ensures: Vec<SharedExpr>,
        #[serde(default)]
        callee_modifies: Vec<ModifiesTarget>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unwind: Option<UnwindEdge>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Explicit fail-closed marker for any source construct that the frontend
    /// cannot faithfully lower into CFG/SSA IR. Verifiers MUST fail closed when
    /// encountering this node.
    UnsupportedIrConstruct {
        construct: String,
        reason: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
}

mod i128_serde {
    use serde::{de, Deserializer, Serializer};
    use std::fmt;

    pub fn serialize<S>(value: &i128, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(&value.to_string())
    }

    pub fn deserialize<'de, D>(deserializer: D) -> Result<i128, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct I128Visitor;
        impl<'de> de::Visitor<'de> for I128Visitor {
            type Value = i128;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a 128-bit signed integer or decimal string")
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
                Ok(i128::from(v))
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
                Ok(i128::from(v))
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                v.parse::<i128>()
                    .map_err(|_| de::Error::invalid_value(de::Unexpected::Str(v), &self))
            }
        }
        deserializer.deserialize_any(I128Visitor)
    }
}

/// Switch jump-table case (`value -> target`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SwitchCase {
    #[serde(with = "i128_serde")]
    pub value: i128,
    pub target: BlockId,
}

/// Control-flow terminator of a [`BasicBlock`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum CfgTerminator {
    /// Normal function return.
    Return {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        value: Option<Box<SharedExpr>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Unconditional branch to `target`.
    Goto {
        target: BlockId,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Conditional two-way branch.
    Branch {
        condition: Box<SharedExpr>,
        then_block: BlockId,
        else_block: BlockId,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Multi-way integer switch.
    Switch {
        scrutinee: Box<SharedExpr>,
        cases: Vec<SwitchCase>,
        default_block: BlockId,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Explicit exception throw with optional local catch/cleanup unwind edge.
    Throw {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        value: Option<Box<SharedExpr>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        exception_type: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unwind: Option<UnwindEdge>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Abnormal unwind exit out of the function (checked against `ensures_on_throw`).
    Unwind {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        exception_type: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
    /// Statically unreachable terminator.
    Unreachable {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        span: Option<SourceSpan>,
    },
}

/// Basic block in a [`CfgFunction`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BasicBlock {
    pub id: BlockId,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub loop_header: Option<LoopHeader>,
    #[serde(default)]
    pub phis: Vec<PhiNode>,
    #[serde(default)]
    pub statements: Vec<CfgStmt>,
    pub terminator: CfgTerminator,
}

impl BasicBlock {
    /// Collect all outgoing control-flow target block IDs (including call/throw unwind edges).
    pub fn successors(&self) -> Vec<BlockId> {
        let mut out = Vec::new();
        for stmt in &self.statements {
            if let CfgStmt::Call {
                unwind: Some(edge), ..
            } = stmt
            {
                out.push(edge.target);
            }
        }
        match &self.terminator {
            CfgTerminator::Goto { target, .. } => out.push(*target),
            CfgTerminator::Branch {
                then_block,
                else_block,
                ..
            } => {
                out.push(*then_block);
                out.push(*else_block);
            }
            CfgTerminator::Switch {
                cases,
                default_block,
                ..
            } => {
                for case in cases {
                    out.push(case.target);
                }
                out.push(*default_block);
            }
            CfgTerminator::Throw {
                unwind: Some(edge), ..
            } => out.push(edge.target),
            CfgTerminator::Return { .. }
            | CfgTerminator::Throw { unwind: None, .. }
            | CfgTerminator::Unwind { .. }
            | CfgTerminator::Unreachable { .. } => {}
        }
        out
    }
}

fn is_false(b: &bool) -> bool {
    !*b
}

/// Typed behavioral contract attached to a [`CfgFunction`].
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CfgContract {
    #[serde(default)]
    pub requires: Vec<SharedExpr>,
    #[serde(default)]
    pub ensures: Vec<SharedExpr>,
    #[serde(default)]
    pub ensures_on_throw: Vec<SharedExpr>,
    #[serde(default)]
    pub modifies: Vec<ModifiesTarget>,
    #[serde(default)]
    pub invariants: Vec<SharedExpr>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decreases: Option<SharedExpr>,
    /// Explicit opt-in (`//@ allows_wrap`) allowing unsigned wrap-around arithmetic
    /// without triggering VC-5 unsigned underflow/overflow safety obligations.
    #[serde(default, skip_serializing_if = "is_false")]
    pub allows_wrap: bool,
}

/// Execution / ownership domain attached to a function, type, or object
/// (`//@ domain shard_local | cross_shard_atomic | immutable_after_publish | non_blocking_reactor`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExecutionDomain {
    /// Confined to its owning shard/thread; foreign-shard access requires
    /// explicit cross-shard message passing (`submit_to` / `invoke_on`).
    ShardLocal,
    /// Shared across shards/threads; concurrent mutations require atomic
    /// synchronization (`std::atomic` / mutex / lock guard) or message passing.
    CrossShardAtomic,
    /// Immutable once published to other shards/threads; post-publish non-atomic
    /// mutation is a data race.
    ImmutableAfterPublish,
    /// Non-blocking cooperative reactor execution domain; reachable blocking
    /// syscalls or blocking OS synchronization primitives are forbidden.
    NonBlockingReactor,
}

impl ExecutionDomain {
    pub const ALL_NAMES: &'static [&'static str] = &[
        "shard_local",
        "cross_shard_atomic",
        "immutable_after_publish",
        "non_blocking_reactor",
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ShardLocal => "shard_local",
            Self::CrossShardAtomic => "cross_shard_atomic",
            Self::ImmutableAfterPublish => "immutable_after_publish",
            Self::NonBlockingReactor => "non_blocking_reactor",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim() {
            "shard_local" => Some(Self::ShardLocal),
            "cross_shard_atomic" => Some(Self::CrossShardAtomic),
            "immutable_after_publish" => Some(Self::ImmutableAfterPublish),
            "non_blocking_reactor" => Some(Self::NonBlockingReactor),
            _ => None,
        }
    }
}

impl fmt::Display for ExecutionDomain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Provenance and extraction metadata attached to a [`CfgFunction`].
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CfgMetadata {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provenance: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub profile: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub execution_domains: Vec<ExecutionDomain>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub object_domains: BTreeMap<String, ExecutionDomain>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub attributes: BTreeMap<String, String>,
}

/// Canonical `CfgMetadata.attributes` key storing JSON-encoded `//@ untrusted` source names.
pub const CFG_ATTR_UNTRUSTED_PARAMS: &str = "contracts.taint.untrusted_params";
/// Canonical `CfgMetadata.attributes` key storing the explicit `//@ max_alloc` bound.
pub const CFG_ATTR_MAX_ALLOC: &str = "contracts.taint.max_alloc";
/// Canonical `CfgMetadata.attributes` key storing the explicit `//@ max_entries` bound.
pub const CFG_ATTR_MAX_ENTRIES: &str = "contracts.taint.max_entries";
/// Canonical `CfgMetadata.attributes` key storing the explicit `//@ max_body_size` bound.
pub const CFG_ATTR_MAX_BODY_SIZE: &str = "contracts.taint.max_body_size";
/// Canonical `CfgMetadata.attributes` key storing the JSON-encoded [`TaintPolicy`] payload.
pub const CFG_ATTR_TAINT_POLICY: &str = "contracts.taint.policy";

/// First-class taint and resource-bound policy attached to a [`CfgFunction`] (#637 / VC-7).
///
/// Stored deterministically inside `CfgMetadata.attributes` so canonical CFG SHA-256
/// fingerprints cryptographically bind taint sources and resource caps.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaintPolicy {
    /// Parameter or member-path names marked `//@ untrusted`.
    #[serde(default)]
    pub untrusted_params: BTreeSet<String>,
    /// Explicit maximum allocation size in bytes/elements (`//@ max_alloc`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_alloc: Option<i128>,
    /// Explicit maximum parser collection / wire-cache entries (`//@ max_entries`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_entries: Option<i128>,
    /// Explicit maximum cumulative framed/chunked payload size (`//@ max_body_size`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_body_size: Option<i128>,
    /// Explicit maximum input length permitted into regex matching sinks.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_regex_input: Option<i128>,
    /// Explicit sanitizer callee names whose return values clear taint.
    #[serde(default)]
    pub sanitizers: BTreeSet<String>,
    /// Optional explicit upper-bound parameter/field or constant for indexed arrays/tables
    /// (e.g. `"table" -> "num_shards"` or `"slots" -> "64"`).
    #[serde(default)]
    pub index_bounds: BTreeMap<String, String>,
    /// Require `O_CLOEXEC` / `SOCK_CLOEXEC` on FD creation calls.
    #[serde(default = "default_true")]
    pub require_fd_cloexec: bool,
    /// Require `O_NOFOLLOW` on file open calls (`open` / `openat`).
    #[serde(default = "default_true")]
    pub require_fd_nofollow: bool,
    /// Require `O_EXCL` whenever `O_CREAT` is used on file open calls.
    #[serde(default = "default_true")]
    pub require_fd_excl_for_create: bool,
}

fn default_true() -> bool {
    true
}

impl Default for TaintPolicy {
    fn default() -> Self {
        Self {
            untrusted_params: BTreeSet::new(),
            max_alloc: None,
            max_entries: None,
            max_body_size: None,
            max_regex_input: None,
            sanitizers: BTreeSet::new(),
            index_bounds: BTreeMap::new(),
            require_fd_cloexec: true,
            require_fd_nofollow: true,
            require_fd_excl_for_create: true,
        }
    }
}

impl TaintPolicy {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_untrusted<I, S>(mut self, params: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        for p in params {
            let s = p.into();
            if !s.trim().is_empty() {
                self.untrusted_params.insert(s);
            }
        }
        self
    }

    pub fn with_max_alloc(mut self, limit: i128) -> Self {
        self.max_alloc = Some(limit);
        self
    }

    pub fn with_max_entries(mut self, limit: i128) -> Self {
        self.max_entries = Some(limit);
        self
    }

    pub fn with_max_body_size(mut self, limit: i128) -> Self {
        self.max_body_size = Some(limit);
        self
    }

    pub fn with_max_regex_input(mut self, limit: i128) -> Self {
        self.max_regex_input = Some(limit);
        self
    }

    pub fn with_sanitizer(mut self, callee: impl Into<String>) -> Self {
        self.sanitizers.insert(callee.into());
        self
    }

    pub fn with_index_bound(
        mut self,
        array_or_sink: impl Into<String>,
        bound_expr: impl Into<String>,
    ) -> Self {
        self.index_bounds
            .insert(array_or_sink.into(), bound_expr.into());
        self
    }
}

/// Canonical, language-agnostic CFG/SSA verification IR for a function.
///
/// Deserialization validates all structural, SSA, control-flow, contract, and
/// cryptographic fingerprint invariants fail-closed (`#[serde(deny_unknown_fields)]`).
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct CfgFunction {
    pub schema_version: u32,
    pub semantics: String,
    pub language: SharedLanguage,
    pub id: String,
    pub symbol: String,
    pub source: SourceSpan,
    #[serde(default)]
    pub params: Vec<SharedParameter>,
    pub return_type: SharedType,
    pub entry_block: BlockId,
    pub blocks: Vec<BasicBlock>,
    #[serde(default)]
    pub contract: CfgContract,
    #[serde(default)]
    pub metadata: CfgMetadata,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fingerprint: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCfgFunction {
    schema_version: u32,
    semantics: String,
    language: SharedLanguage,
    id: String,
    symbol: String,
    source: SourceSpan,
    #[serde(default)]
    params: Vec<SharedParameter>,
    return_type: SharedType,
    entry_block: BlockId,
    blocks: Vec<BasicBlock>,
    #[serde(default)]
    contract: CfgContract,
    #[serde(default)]
    metadata: CfgMetadata,
    #[serde(default)]
    fingerprint: Option<String>,
}

impl<'de> Deserialize<'de> for CfgFunction {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = RawCfgFunction::deserialize(deserializer)?;
        let func = Self {
            schema_version: raw.schema_version,
            semantics: raw.semantics,
            language: raw.language,
            id: raw.id,
            symbol: raw.symbol,
            source: raw.source,
            params: raw.params,
            return_type: raw.return_type,
            entry_block: raw.entry_block,
            blocks: raw.blocks,
            contract: raw.contract,
            metadata: raw.metadata,
            fingerprint: raw.fingerprint,
        };
        func.validate().map_err(de::Error::custom)?;
        Ok(func)
    }
}

#[derive(Serialize)]
struct CfgFingerprintPayload<'a> {
    schema_version: u32,
    semantics: &'a str,
    language: SharedLanguage,
    id: &'a str,
    symbol: &'a str,
    source: &'a SourceSpan,
    params: &'a [SharedParameter],
    return_type: &'a SharedType,
    entry_block: BlockId,
    blocks: &'a [BasicBlock],
    contract: &'a CfgContract,
    metadata: &'a CfgMetadata,
}

impl CfgFunction {
    /// Compute the deterministic canonical SHA-256 fingerprint over all fields
    /// except `fingerprint` itself.
    pub fn compute_fingerprint(&self) -> Result<String, IrError> {
        let payload = CfgFingerprintPayload {
            schema_version: self.schema_version,
            semantics: &self.semantics,
            language: self.language,
            id: &self.id,
            symbol: &self.symbol,
            source: &self.source,
            params: &self.params,
            return_type: &self.return_type,
            entry_block: self.entry_block,
            blocks: &self.blocks,
            contract: &self.contract,
            metadata: &self.metadata,
        };
        Ok(canonical_json_sha256(&payload)?)
    }

    /// Deterministic cryptographic SHA-256 fingerprint of this CFG/SSA function.
    pub fn fingerprint(&self) -> Result<String, IrError> {
        self.compute_fingerprint()
    }

    /// Seal `self.fingerprint` and validate all structural, SSA, and contract
    /// invariants fail-closed.
    pub fn seal(mut self) -> Result<Self, IrError> {
        self.fingerprint = Some(self.compute_fingerprint()?);
        self.validate()?;
        Ok(self)
    }

    /// Returns `true` if any basic block contains an explicit fail-closed
    /// [`CfgStmt::UnsupportedIrConstruct`] node.
    pub fn has_unsupported_constructs(&self) -> bool {
        self.blocks.iter().any(|bb| {
            bb.statements
                .iter()
                .any(|s| matches!(s, CfgStmt::UnsupportedIrConstruct { .. }))
        })
    }

    /// Lookup a basic block by its [`BlockId`].
    pub fn block(&self, id: BlockId) -> Option<&BasicBlock> {
        self.blocks.iter().find(|bb| bb.id == id)
    }

    /// Returns `true` if `domain` is declared in `self.metadata.execution_domains`.
    pub fn has_execution_domain(&self, domain: ExecutionDomain) -> bool {
        self.metadata.execution_domains.contains(&domain)
    }

    /// Attach a function-level [`ExecutionDomain`] (deduplicated).
    pub fn add_execution_domain(&mut self, domain: ExecutionDomain) {
        if !self.metadata.execution_domains.contains(&domain) {
            self.metadata.execution_domains.push(domain);
        }
    }

    /// Attach an object/parameter-scoped [`ExecutionDomain`] (e.g. `"self"` -> `CrossShardAtomic`).
    pub fn add_object_domain(&mut self, object: impl Into<String>, domain: ExecutionDomain) {
        self.metadata.object_domains.insert(object.into(), domain);
    }

    /// Return the set of untrusted parameter/field names attached to this CFG function.
    pub fn untrusted_params(&self) -> BTreeSet<String> {
        if let Ok(policy) = self.taint_policy() {
            return policy.untrusted_params;
        }
        BTreeSet::new()
    }

    /// Read the typed [`TaintPolicy`] stored in `self.metadata.attributes` (falling back
    /// cleanly to individual attribute keys or an empty default policy).
    pub fn taint_policy(&self) -> Result<TaintPolicy, IrError> {
        let mut policy = if let Some(raw) = self.metadata.attributes.get(CFG_ATTR_TAINT_POLICY) {
            serde_json::from_str::<TaintPolicy>(raw).map_err(|e| {
                IrError::InvalidIr(format!(
                    "malformed `{CFG_ATTR_TAINT_POLICY}` metadata attribute on `{}`: {e}",
                    self.symbol
                ))
            })?
        } else {
            TaintPolicy::default()
        };

        if let Some(raw_untrusted) = self.metadata.attributes.get(CFG_ATTR_UNTRUSTED_PARAMS) {
            let trimmed = raw_untrusted.trim();
            if trimmed.starts_with('[') {
                let list: Vec<String> = serde_json::from_str(trimmed).map_err(|e| {
                    IrError::InvalidIr(format!(
                        "malformed `{CFG_ATTR_UNTRUSTED_PARAMS}` JSON array on `{}`: {e}",
                        self.symbol
                    ))
                })?;
                policy.untrusted_params.extend(list);
            } else if !trimmed.is_empty() {
                for item in trimmed.split(',') {
                    let s = item.trim();
                    if !s.is_empty() {
                        policy.untrusted_params.insert(s.to_string());
                    }
                }
            }
        }
        if let Some(v) = self.metadata.attributes.get(CFG_ATTR_MAX_ALLOC) {
            let parsed = v.trim().parse::<i128>().map_err(|e| {
                IrError::InvalidIr(format!("invalid `{CFG_ATTR_MAX_ALLOC}` value `{v}`: {e}"))
            })?;
            policy.max_alloc = Some(parsed);
        }
        if let Some(v) = self.metadata.attributes.get(CFG_ATTR_MAX_ENTRIES) {
            let parsed = v.trim().parse::<i128>().map_err(|e| {
                IrError::InvalidIr(format!("invalid `{CFG_ATTR_MAX_ENTRIES}` value `{v}`: {e}"))
            })?;
            policy.max_entries = Some(parsed);
        }
        if let Some(v) = self.metadata.attributes.get(CFG_ATTR_MAX_BODY_SIZE) {
            let parsed = v.trim().parse::<i128>().map_err(|e| {
                IrError::InvalidIr(format!(
                    "invalid `{CFG_ATTR_MAX_BODY_SIZE}` value `{v}`: {e}"
                ))
            })?;
            policy.max_body_size = Some(parsed);
        }
        Ok(policy)
    }

    /// Persist a typed [`TaintPolicy`] into `self.metadata.attributes`.
    pub fn set_taint_policy(&mut self, policy: &TaintPolicy) -> Result<(), IrError> {
        let serialized = serde_json::to_string(policy)
            .map_err(|e| IrError::InvalidIr(format!("failed to serialize taint policy: {e}")))?;
        self.metadata
            .attributes
            .insert(CFG_ATTR_TAINT_POLICY.to_string(), serialized);
        if !policy.untrusted_params.is_empty() {
            let list: Vec<&String> = policy.untrusted_params.iter().collect();
            let list_json = serde_json::to_string(&list).map_err(|e| {
                IrError::InvalidIr(format!("failed to serialize untrusted params: {e}"))
            })?;
            self.metadata
                .attributes
                .insert(CFG_ATTR_UNTRUSTED_PARAMS.to_string(), list_json);
        } else {
            self.metadata.attributes.remove(CFG_ATTR_UNTRUSTED_PARAMS);
        }
        if let Some(v) = policy.max_alloc {
            self.metadata
                .attributes
                .insert(CFG_ATTR_MAX_ALLOC.to_string(), v.to_string());
        } else {
            self.metadata.attributes.remove(CFG_ATTR_MAX_ALLOC);
        }
        if let Some(v) = policy.max_entries {
            self.metadata
                .attributes
                .insert(CFG_ATTR_MAX_ENTRIES.to_string(), v.to_string());
        } else {
            self.metadata.attributes.remove(CFG_ATTR_MAX_ENTRIES);
        }
        if let Some(v) = policy.max_body_size {
            self.metadata
                .attributes
                .insert(CFG_ATTR_MAX_BODY_SIZE.to_string(), v.to_string());
        } else {
            self.metadata.attributes.remove(CFG_ATTR_MAX_BODY_SIZE);
        }
        Ok(())
    }

    /// Attach a [`TaintPolicy`] and re-seal the canonical SHA-256 fingerprint.
    pub fn with_taint_policy(mut self, policy: &TaintPolicy) -> Result<Self, IrError> {
        self.set_taint_policy(policy)?;
        self.seal()
    }

    /// Validate all CFG, SSA, loop, unwind, contract, and fingerprint invariants fail-closed.
    pub fn validate(&self) -> Result<(), IrError> {
        if self.schema_version != CFG_IR_SCHEMA_VERSION {
            return Err(IrError::InvalidIr(format!(
                "unsupported CFG schema_version {} (expected {CFG_IR_SCHEMA_VERSION})",
                self.schema_version
            )));
        }
        if self.semantics != CFG_IR_SEMANTICS {
            return Err(IrError::InvalidIr(format!(
                "unsupported CFG semantics {:?} (expected {CFG_IR_SEMANTICS:?})",
                self.semantics
            )));
        }
        if self.id.trim().is_empty() {
            return Err(IrError::InvalidIr("cfg.id must be non-empty".to_string()));
        }
        if self.symbol.trim().is_empty() {
            return Err(IrError::InvalidIr(
                "cfg.symbol must be non-empty".to_string(),
            ));
        }
        self.source.validate("cfg.source")?;

        // Validate parameters and reject duplicate parameter names.
        let mut param_names = BTreeSet::new();
        for (i, param) in self.params.iter().enumerate() {
            if param.name.trim().is_empty() || param.source_type.trim().is_empty() {
                return Err(IrError::InvalidIr(format!(
                    "cfg.params[{i}] requires non-empty name and source_type"
                )));
            }
            if !param_names.insert(param.name.as_str()) {
                return Err(IrError::InvalidIr(format!(
                    "cfg.params[{i}]: duplicate parameter name `{}`",
                    param.name
                )));
            }
            param
                .ty
                .validate(false, &format!("cfg.params[{i}].type"))?;
        }
        self.return_type.validate(false, "cfg.return_type")?;

        // Validate blocks non-empty, unique block IDs, and valid entry block.
        if self.blocks.is_empty() {
            return Err(IrError::InvalidIr(
                "cfg.blocks must contain at least one basic block".to_string(),
            ));
        }
        let mut block_ids = BTreeSet::new();
        for bb in &self.blocks {
            if !block_ids.insert(bb.id) {
                return Err(IrError::InvalidIr(format!(
                    "duplicate basic block id {}",
                    bb.id
                )));
            }
        }
        if !block_ids.contains(&self.entry_block) {
            return Err(IrError::InvalidIr(format!(
                "cfg.entry_block {} does not exist in cfg.blocks",
                self.entry_block
            )));
        }

        // Build predecessor map and verify all edge targets exist in `block_ids`.
        let mut preds: BTreeMap<BlockId, BTreeSet<BlockId>> = BTreeMap::new();
        for bb in &self.blocks {
            for succ in bb.successors() {
                if !block_ids.contains(&succ) {
                    return Err(IrError::InvalidIr(format!(
                        "block {} references nonexistent target block {}",
                        bb.id, succ
                    )));
                }
                preds.entry(succ).or_default().insert(bb.id);
            }
        }

        // Track SSA single-assignment definitions across the entire function.
        let mut defined_ssa: BTreeSet<(String, u32)> = BTreeSet::new();
        let mut record_ssa = |var: &SsaVar, label: &str| -> Result<(), IrError> {
            var.validate(label)?;
            // The symbolic executor looks up entry parameters and SSA values in
            // the same environment. An assignment to y must not overwrite an
            // unrelated parameter whose source name happens to be y_0.
            if param_names.contains(var.ssa_name().as_str()) {
                return Err(IrError::InvalidIr(format!(
                    "{label}: SSA definition `{}` collides with a parameter",
                    var.ssa_name()
                )));
            }
            let key = (var.name.clone(), var.version);
            if !defined_ssa.insert(key) {
                return Err(IrError::InvalidIr(format!(
                    "{label}: duplicate SSA definition for `{}`",
                    var.ssa_name()
                )));
            }
            Ok(())
        };

        for bb in &self.blocks {
            let bb_label = format!("cfg.blocks[{}]", bb.id);
            let bb_preds = preds.get(&bb.id);

            // Validate loop header if present.
            if let Some(ref lh) = bb.loop_header {
                for (i, inv) in lh.invariants.iter().enumerate() {
                    inv.validate_contract_expr(&format!("{bb_label}.loop_header.invariants[{i}]"))?;
                    if !matches!(inv.ty(), SharedType::Bool { .. }) {
                        return Err(IrError::InvalidIr(format!(
                            "{bb_label}.loop_header.invariants[{i}] must have bool type"
                        )));
                    }
                    if inv.contains_result() {
                        return Err(IrError::InvalidIr(format!(
                            "{bb_label}.loop_header.invariants[{i}] cannot reference `result`"
                        )));
                    }
                }
                if let Some(ref dec) = lh.decreases {
                    dec.validate_contract_expr(&format!("{bb_label}.loop_header.decreases"))?;
                    if dec.contains_result() || dec.contains_old() {
                        return Err(IrError::InvalidIr(format!(
                            "{bb_label}.loop_header.decreases cannot reference `result` or `old(...)`"
                        )));
                    }
                }
                for body_bb in &lh.body_blocks {
                    if !block_ids.contains(body_bb) {
                        return Err(IrError::InvalidIr(format!(
                            "{bb_label}.loop_header.body_blocks references nonexistent block {body_bb}"
                        )));
                    }
                }
                for back_bb in &lh.back_edges {
                    if !block_ids.contains(back_bb) {
                        return Err(IrError::InvalidIr(format!(
                            "{bb_label}.loop_header.back_edges references nonexistent block {back_bb}"
                        )));
                    }
                    if !bb_preds.is_some_and(|ps| ps.contains(back_bb)) {
                        return Err(IrError::InvalidIr(format!(
                            "{bb_label}.loop_header.back_edges lists {back_bb}, which has no edge to {}",
                            bb.id
                        )));
                    }
                }
            }

            // Validate SSA phi nodes.
            for (i, phi) in bb.phis.iter().enumerate() {
                let phi_label = format!("{bb_label}.phis[{i}]");
                record_ssa(&phi.target, &format!("{phi_label}.target"))?;
                if phi.incoming.is_empty() {
                    return Err(IrError::InvalidIr(format!(
                        "{phi_label}.incoming must be non-empty"
                    )));
                }
                let mut seen_preds = BTreeSet::new();
                for (j, inc) in phi.incoming.iter().enumerate() {
                    if !seen_preds.insert(inc.predecessor) {
                        return Err(IrError::InvalidIr(format!(
                            "{phi_label}.incoming[{j}]: duplicate predecessor {}",
                            inc.predecessor
                        )));
                    }
                    if !bb_preds.is_some_and(|ps| ps.contains(&inc.predecessor)) {
                        return Err(IrError::InvalidIr(format!(
                            "{phi_label}.incoming[{j}]: {} is not a predecessor of {}",
                            inc.predecessor, bb.id
                        )));
                    }
                    inc.value
                        .validate(&format!("{phi_label}.incoming[{j}].value"))?;
                }
            }

            // Validate statements.
            for (i, stmt) in bb.statements.iter().enumerate() {
                let sl = format!("{bb_label}.statements[{i}]");
                match stmt {
                    CfgStmt::Assign {
                        target,
                        value,
                        span,
                    } => {
                        record_ssa(target, &format!("{sl}.target"))?;
                        value.validate(&format!("{sl}.value"))?;
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::FieldLoad {
                        target,
                        base,
                        field,
                        span,
                    } => {
                        record_ssa(target, &format!("{sl}.target"))?;
                        if field.trim().is_empty() {
                            return Err(IrError::InvalidIr(format!("{sl}.field must be non-empty")));
                        }
                        base.validate(&format!("{sl}.base"))?;
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::FieldStore {
                        base,
                        field,
                        value,
                        span,
                    } => {
                        if field.trim().is_empty() {
                            return Err(IrError::InvalidIr(format!("{sl}.field must be non-empty")));
                        }
                        base.validate(&format!("{sl}.base"))?;
                        value.validate(&format!("{sl}.value"))?;
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::IndexLoad {
                        target,
                        base,
                        index,
                        span,
                    } => {
                        record_ssa(target, &format!("{sl}.target"))?;
                        base.validate(&format!("{sl}.base"))?;
                        index.validate(&format!("{sl}.index"))?;
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::IndexStore {
                        base,
                        index,
                        value,
                        span,
                    } => {
                        base.validate(&format!("{sl}.base"))?;
                        index.validate(&format!("{sl}.index"))?;
                        value.validate(&format!("{sl}.value"))?;
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::SliceCopy {
                        dst,
                        dst_offset,
                        src,
                        src_offset,
                        len,
                        span,
                    } => {
                        dst.validate(&format!("{sl}.dst"))?;
                        dst_offset.validate(&format!("{sl}.dst_offset"))?;
                        src.validate(&format!("{sl}.src"))?;
                        src_offset.validate(&format!("{sl}.src_offset"))?;
                        len.validate(&format!("{sl}.len"))?;
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::Assert {
                        condition,
                        message,
                        span,
                    } => {
                        if message.trim().is_empty() {
                            return Err(IrError::InvalidIr(format!(
                                "{sl}.message must be non-empty"
                            )));
                        }
                        condition.validate_contract_expr(&format!("{sl}.condition"))?;
                        if !matches!(condition.ty(), SharedType::Bool { .. }) {
                            return Err(IrError::InvalidIr(format!(
                                "{sl}.condition must have bool type"
                            )));
                        }
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::Assume { condition, span } => {
                        condition.validate_contract_expr(&format!("{sl}.condition"))?;
                        if !matches!(condition.ty(), SharedType::Bool { .. }) {
                            return Err(IrError::InvalidIr(format!(
                                "{sl}.condition must have bool type"
                            )));
                        }
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::Call {
                        callee_symbol,
                        callee_id,
                        args,
                        result_binding,
                        callee_requires,
                        callee_ensures,
                        callee_modifies,
                        unwind,
                        span,
                    } => {
                        if callee_symbol.trim().is_empty() {
                            return Err(IrError::InvalidIr(format!(
                                "{sl}.callee_symbol must be non-empty"
                            )));
                        }
                        if let Some(cid) = callee_id {
                            if cid.trim().is_empty() {
                                return Err(IrError::InvalidIr(format!(
                                    "{sl}.callee_id must be non-empty when present"
                                )));
                            }
                        }
                        for (j, arg) in args.iter().enumerate() {
                            arg.validate(&format!("{sl}.args[{j}]"))?;
                        }
                        if let Some(rb) = result_binding {
                            record_ssa(rb, &format!("{sl}.result_binding"))?;
                        }
                        for (j, req) in callee_requires.iter().enumerate() {
                            req.validate_contract_expr(&format!("{sl}.callee_requires[{j}]"))?;
                            if !matches!(req.ty(), SharedType::Bool { .. }) {
                                return Err(IrError::InvalidIr(format!(
                                    "{sl}.callee_requires[{j}] must have bool type"
                                )));
                            }
                        }
                        for (j, ens) in callee_ensures.iter().enumerate() {
                            ens.validate_contract_expr(&format!("{sl}.callee_ensures[{j}]"))?;
                            if !matches!(ens.ty(), SharedType::Bool { .. }) {
                                return Err(IrError::InvalidIr(format!(
                                    "{sl}.callee_ensures[{j}] must have bool type"
                                )));
                            }
                        }
                        validate_modifies_list(callee_modifies, &format!("{sl}.callee_modifies"))?;
                        if let Some(edge) = unwind {
                            validate_unwind_edge(edge, &format!("{sl}.unwind"))?;
                        }
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                    CfgStmt::UnsupportedIrConstruct {
                        construct,
                        reason,
                        span,
                    } => {
                        if construct.trim().is_empty() || reason.trim().is_empty() {
                            return Err(IrError::InvalidIr(format!(
                                "{sl}: unsupported-ir-construct requires non-empty construct and reason"
                            )));
                        }
                        if let Some(sp) = span {
                            sp.validate(&format!("{sl}.span"))?;
                        }
                    }
                }
            }

            // Validate terminator.
            let tl = format!("{bb_label}.terminator");
            match &bb.terminator {
                CfgTerminator::Return { value, span } => {
                    if let Some(v) = value {
                        v.validate(&format!("{tl}.value"))?;
                    }
                    if let Some(sp) = span {
                        sp.validate(&format!("{tl}.span"))?;
                    }
                }
                CfgTerminator::Goto { span, .. } => {
                    if let Some(sp) = span {
                        sp.validate(&format!("{tl}.span"))?;
                    }
                }
                CfgTerminator::Branch {
                    condition, span, ..
                } => {
                    condition.validate(&format!("{tl}.condition"))?;
                    if !matches!(condition.ty(), SharedType::Bool { .. }) {
                        return Err(IrError::InvalidIr(format!(
                            "{tl}.condition must have bool type"
                        )));
                    }
                    if let Some(sp) = span {
                        sp.validate(&format!("{tl}.span"))?;
                    }
                }
                CfgTerminator::Switch {
                    scrutinee,
                    cases,
                    span,
                    ..
                } => {
                    scrutinee.validate(&format!("{tl}.scrutinee"))?;
                    let mut seen_vals = BTreeSet::new();
                    for (j, case) in cases.iter().enumerate() {
                        if !seen_vals.insert(case.value) {
                            return Err(IrError::InvalidIr(format!(
                                "{tl}.cases[{j}]: duplicate switch case value {}",
                                case.value
                            )));
                        }
                    }
                    if let Some(sp) = span {
                        sp.validate(&format!("{tl}.span"))?;
                    }
                }
                CfgTerminator::Throw {
                    value,
                    exception_type,
                    unwind,
                    span,
                } => {
                    if let Some(v) = value {
                        v.validate(&format!("{tl}.value"))?;
                    }
                    if let Some(et) = exception_type {
                        if et.trim().is_empty() {
                            return Err(IrError::InvalidIr(format!(
                                "{tl}.exception_type must be non-empty when present"
                            )));
                        }
                    }
                    if let Some(edge) = unwind {
                        validate_unwind_edge(edge, &format!("{tl}.unwind"))?;
                    }
                    if let Some(sp) = span {
                        sp.validate(&format!("{tl}.span"))?;
                    }
                }
                CfgTerminator::Unwind {
                    exception_type,
                    span,
                } => {
                    if let Some(et) = exception_type {
                        if et.trim().is_empty() {
                            return Err(IrError::InvalidIr(format!(
                                "{tl}.exception_type must be non-empty when present"
                            )));
                        }
                    }
                    if let Some(sp) = span {
                        sp.validate(&format!("{tl}.span"))?;
                    }
                }
                CfgTerminator::Unreachable { span } => {
                    if let Some(sp) = span {
                        sp.validate(&format!("{tl}.span"))?;
                    }
                }
            }
        }

        // Validate contract clauses.
        for (i, req) in self.contract.requires.iter().enumerate() {
            req.validate_contract_expr(&format!("cfg.contract.requires[{i}]"))?;
            if !matches!(req.ty(), SharedType::Bool { .. }) {
                return Err(IrError::InvalidIr(format!(
                    "cfg.contract.requires[{i}] must have bool type"
                )));
            }
            if req.contains_result() || req.contains_old() {
                return Err(IrError::InvalidIr(format!(
                    "cfg.contract.requires[{i}] cannot reference `result` or `old(...)`"
                )));
            }
        }
        for (i, ens) in self.contract.ensures.iter().enumerate() {
            ens.validate_contract_expr(&format!("cfg.contract.ensures[{i}]"))?;
            if !matches!(ens.ty(), SharedType::Bool { .. }) {
                return Err(IrError::InvalidIr(format!(
                    "cfg.contract.ensures[{i}] must have bool type"
                )));
            }
        }
        for (i, eot) in self.contract.ensures_on_throw.iter().enumerate() {
            eot.validate_contract_expr(&format!("cfg.contract.ensures_on_throw[{i}]"))?;
            if !matches!(eot.ty(), SharedType::Bool { .. }) {
                return Err(IrError::InvalidIr(format!(
                    "cfg.contract.ensures_on_throw[{i}] must have bool type"
                )));
            }
            if eot.contains_result() {
                return Err(IrError::InvalidIr(format!(
                    "cfg.contract.ensures_on_throw[{i}] cannot reference `result`"
                )));
            }
        }
        for (i, inv) in self.contract.invariants.iter().enumerate() {
            inv.validate_contract_expr(&format!("cfg.contract.invariants[{i}]"))?;
            if !matches!(inv.ty(), SharedType::Bool { .. }) {
                return Err(IrError::InvalidIr(format!(
                    "cfg.contract.invariants[{i}] must have bool type"
                )));
            }
            if inv.contains_result() {
                return Err(IrError::InvalidIr(format!(
                    "cfg.contract.invariants[{i}] cannot reference `result`"
                )));
            }
        }
        if let Some(ref dec) = self.contract.decreases {
            dec.validate_contract_expr("cfg.contract.decreases")?;
            if dec.contains_result() || dec.contains_old() {
                return Err(IrError::InvalidIr(
                    "cfg.contract.decreases cannot reference `result` or `old(...)`".to_string(),
                ));
            }
        }
        validate_modifies_list(&self.contract.modifies, "cfg.contract.modifies")?;

        // Validate metadata.
        if let Some(ref sha) = self.metadata.source_sha256 {
            if !is_valid_sha256_hex(sha) {
                return Err(IrError::InvalidIr(format!(
                    "cfg.metadata.source_sha256 `{sha}` must be a 64-character lowercase SHA-256 hex digest"
                )));
            }
        }

        // Verify cryptographic fingerprint if sealed.
        if let Some(ref fp) = self.fingerprint {
            if !is_valid_sha256_hex(fp) {
                return Err(IrError::InvalidIr(
                    "cfg.fingerprint must be a 64-character lowercase SHA-256 hex digest"
                        .to_string(),
                ));
            }
            let expected = self.compute_fingerprint()?;
            if fp != &expected {
                return Err(IrError::InvalidIr(format!(
                    "cfg.fingerprint mismatch: expected {expected}, found {fp}"
                )));
            }
        }

        Ok(())
    }
}

fn validate_modifies_list(items: &[ModifiesTarget], label: &str) -> Result<(), IrError> {
    let has_nothing = items.iter().any(|m| matches!(m, ModifiesTarget::Nothing));
    if has_nothing && items.len() > 1 {
        return Err(IrError::InvalidIr(format!(
            "{label}: `nothing` cannot be combined with other modifies targets"
        )));
    }
    for (i, item) in items.iter().enumerate() {
        item.validate(&format!("{label}[{i}]"))?;
    }
    Ok(())
}

fn validate_unwind_edge(edge: &UnwindEdge, label: &str) -> Result<(), IrError> {
    if let Some(ref et) = edge.exception_type {
        if et.trim().is_empty() {
            return Err(IrError::InvalidIr(format!(
                "{label}.exception_type must be non-empty when present"
            )));
        }
    }
    for (i, eot) in edge.ensures_on_throw.iter().enumerate() {
        eot.validate_contract_expr(&format!("{label}.ensures_on_throw[{i}]"))?;
        if !matches!(eot.ty(), SharedType::Bool { .. }) {
            return Err(IrError::InvalidIr(format!(
                "{label}.ensures_on_throw[{i}] must have bool type"
            )));
        }
        if eot.contains_result() {
            return Err(IrError::InvalidIr(format!(
                "{label}.ensures_on_throw[{i}] cannot reference `result`"
            )));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shared_ir::{
        ArithmeticDomain, ExprDomain, OutcomeKind, OverflowMode, SourceLocation,
    };
    use serde_json::json;

    fn sample_span() -> SourceSpan {
        SourceSpan {
            begin: SourceLocation {
                file: "src/buffer.cpp".into(),
                line: 10,
                column: 1,
                offset: 120,
            },
            end: SourceLocation {
                file: "src/buffer.cpp".into(),
                line: 35,
                column: 2,
                offset: 640,
            },
        }
    }

    fn u64_ty() -> SharedType {
        SharedType::integer(64, false, Some("uint64_t".into()))
    }

    fn bool_cmp(op: &str, left: SharedExpr, right: SharedExpr) -> SharedExpr {
        SharedExpr::Binary {
            operator: op.into(),
            left: Box::new(left),
            right: Box::new(right),
            ty: SharedType::bool_type(),
            domain: ExprDomain {
                arithmetic: ArithmeticDomain::NonArithmetic,
                ty: SharedType::bool_type(),
                overflow: OverflowMode::NotApplicable,
            },
            requires: Vec::new(),
            outcomes: vec![OutcomeKind::Normal],
        }
    }

    fn machine_add(left: SharedExpr, right: SharedExpr, ty: SharedType) -> SharedExpr {
        SharedExpr::Binary {
            operator: "+".into(),
            left: Box::new(left),
            right: Box::new(right),
            ty: ty.clone(),
            domain: ExprDomain {
                arithmetic: ArithmeticDomain::Machine,
                ty,
                overflow: OverflowMode::Modulo2Bits,
            },
            requires: Vec::new(),
            outcomes: vec![OutcomeKind::Normal],
        }
    }

    fn sample_cfg_with_loop_and_unwind() -> CfgFunction {
        let u64t = u64_ty();
        let rec_ty = SharedType::Record {
            id: "rec:RingBuf".into(),
            name: "RingBuf".into(),
            source_type: Some("RingBuf".into()),
        };
        let self_expr = SharedExpr::Parameter {
            name: "self".into(),
            ty: rec_ty.clone(),
        };
        let n_expr = SharedExpr::Parameter {
            name: "n".into(),
            ty: u64t.clone(),
        };
        let i0 = SsaVar::new("i", 0, u64t.clone());
        let i1 = SsaVar::new("i", 1, u64t.clone());
        let i2 = SsaVar::new("i", 2, u64t.clone());
        let len_ssa = SsaVar::new("len", 0, u64t.clone());

        let bb0 = BasicBlock {
            id: BlockId(0),
            loop_header: None,
            phis: Vec::new(),
            statements: vec![
                CfgStmt::Assign {
                    target: i0.clone(),
                    value: Box::new(SharedExpr::Literal {
                        value: json!(0),
                        ty: u64t.clone(),
                    }),
                    span: None,
                },
                CfgStmt::FieldLoad {
                    target: len_ssa,
                    base: Box::new(self_expr.clone()),
                    field: "size".into(),
                    span: None,
                },
            ],
            terminator: CfgTerminator::Goto {
                target: BlockId(1),
                span: None,
            },
        };

        let i1_param = SharedExpr::Parameter {
            name: i1.ssa_name(),
            ty: u64t.clone(),
        };
        let bb1 = BasicBlock {
            id: BlockId(1),
            loop_header: Some(LoopHeader {
                invariants: vec![bool_cmp("<=", i1_param.clone(), n_expr.clone())],
                decreases: Some(SharedExpr::Binary {
                    operator: "-".into(),
                    left: Box::new(n_expr.clone()),
                    right: Box::new(i1_param.clone()),
                    ty: SharedType::MathematicalInteger,
                    domain: ExprDomain {
                        arithmetic: ArithmeticDomain::Mathematical,
                        ty: SharedType::MathematicalInteger,
                        overflow: OverflowMode::NotApplicable,
                    },
                    requires: Vec::new(),
                    outcomes: vec![OutcomeKind::Normal],
                }),
                body_blocks: vec![BlockId(1), BlockId(2)],
                back_edges: vec![BlockId(2)],
            }),
            phis: vec![PhiNode {
                target: i1.clone(),
                incoming: vec![
                    PhiIncoming {
                        predecessor: BlockId(0),
                        value: SharedExpr::Parameter {
                            name: i0.ssa_name(),
                            ty: u64t.clone(),
                        },
                    },
                    PhiIncoming {
                        predecessor: BlockId(2),
                        value: SharedExpr::Parameter {
                            name: i2.ssa_name(),
                            ty: u64t.clone(),
                        },
                    },
                ],
            }],
            statements: Vec::new(),
            terminator: CfgTerminator::Branch {
                condition: Box::new(bool_cmp("<", i1_param.clone(), n_expr.clone())),
                then_block: BlockId(2),
                else_block: BlockId(3),
                span: None,
            },
        };

        let bb2 = BasicBlock {
            id: BlockId(2),
            loop_header: None,
            phis: Vec::new(),
            statements: vec![
                CfgStmt::Call {
                    callee_symbol: "push_item".into(),
                    callee_id: Some("clang:push_item".into()),
                    args: vec![self_expr.clone(), i1_param.clone()],
                    result_binding: None,
                    callee_requires: vec![bool_cmp("<", i1_param.clone(), n_expr.clone())],
                    callee_ensures: vec![SharedExpr::Literal {
                        value: json!(true),
                        ty: SharedType::bool_type(),
                    }],
                    callee_modifies: vec![ModifiesTarget::Field {
                        base: Box::new(self_expr.clone()),
                        field: "size".into(),
                    }],
                    unwind: Some(UnwindEdge {
                        target: BlockId(4),
                        exception_type: Some("std::bad_alloc".into()),
                        ensures_on_throw: vec![bool_cmp(
                            "==",
                            SharedExpr::FieldProject {
                                receiver: Box::new(self_expr.clone()),
                                field: "size".into(),
                                opaque_siblings: Vec::new(),
                                ty: u64t.clone(),
                            },
                            SharedExpr::Old {
                                expr: Box::new(SharedExpr::FieldProject {
                                    receiver: Box::new(self_expr.clone()),
                                    field: "size".into(),
                                    opaque_siblings: Vec::new(),
                                    ty: u64t.clone(),
                                }),
                                ty: u64t.clone(),
                            },
                        )],
                    }),
                    span: None,
                },
                CfgStmt::Assign {
                    target: i2,
                    value: Box::new(machine_add(
                        i1_param,
                        SharedExpr::Literal {
                            value: json!(1),
                            ty: u64t.clone(),
                        },
                        u64t.clone(),
                    )),
                    span: None,
                },
            ],
            terminator: CfgTerminator::Goto {
                target: BlockId(1),
                span: None,
            },
        };

        let bb3 = BasicBlock {
            id: BlockId(3),
            loop_header: None,
            phis: Vec::new(),
            statements: vec![CfgStmt::FieldStore {
                base: Box::new(self_expr.clone()),
                field: "size".into(),
                value: Box::new(n_expr.clone()),
                span: None,
            }],
            terminator: CfgTerminator::Return {
                value: Some(Box::new(n_expr.clone())),
                span: None,
            },
        };

        let bb4 = BasicBlock {
            id: BlockId(4),
            loop_header: None,
            phis: Vec::new(),
            statements: Vec::new(),
            terminator: CfgTerminator::Unwind {
                exception_type: Some("std::bad_alloc".into()),
                span: None,
            },
        };

        let old_size = SharedExpr::Old {
            expr: Box::new(SharedExpr::FieldProject {
                receiver: Box::new(self_expr.clone()),
                field: "size".into(),
                opaque_siblings: Vec::new(),
                ty: u64t.clone(),
            }),
            ty: u64t.clone(),
        };
        let cur_size = SharedExpr::FieldProject {
            receiver: Box::new(self_expr.clone()),
            field: "size".into(),
            opaque_siblings: Vec::new(),
            ty: u64t.clone(),
        };

        CfgFunction {
            schema_version: CFG_IR_SCHEMA_VERSION,
            semantics: CFG_IR_SEMANTICS.into(),
            language: SharedLanguage::Cpp,
            id: "clang:demo_fill".into(),
            symbol: "RingBuf::fill".into(),
            source: sample_span(),
            params: vec![
                SharedParameter {
                    name: "self".into(),
                    ty: rec_ty,
                    source_type: "RingBuf&".into(),
                },
                SharedParameter {
                    name: "n".into(),
                    ty: u64t.clone(),
                    source_type: "uint64_t".into(),
                },
            ],
            return_type: u64t.clone(),
            entry_block: BlockId(0),
            blocks: vec![bb0, bb1, bb2, bb3, bb4],
            contract: CfgContract {
                requires: vec![bool_cmp(
                    "<=",
                    n_expr.clone(),
                    SharedExpr::Literal {
                        value: json!(1024),
                        ty: u64t.clone(),
                    },
                )],
                ensures: vec![bool_cmp(
                    "==",
                    SharedExpr::Result { ty: u64t },
                    n_expr,
                )],
                ensures_on_throw: vec![bool_cmp("==", cur_size, old_size)],
                modifies: vec![ModifiesTarget::Field {
                    base: Box::new(self_expr),
                    field: "size".into(),
                }],
                invariants: Vec::new(),
                decreases: None,
                allows_wrap: false,
            },
            metadata: CfgMetadata {
                provenance: Some("source-ast".into()),
                source_sha256: Some("a".repeat(64)),
                profile: Some("default".into()),
                execution_domains: Vec::new(),
                object_domains: BTreeMap::new(),
                attributes: BTreeMap::new(),
            },
            fingerprint: None,
        }
    }

    #[test]
    fn cfg_rejects_ssa_names_that_alias_parameters() {
        for name in ["i_0", "i_1", "len_0"] {
            let mut cfg = sample_cfg_with_loop_and_unwind();
            cfg.params[1].name = name.to_owned();
            let error = cfg.seal().unwrap_err().to_string();
            assert!(error.contains("collides with a parameter"), "{error}");
        }
    }

    #[test]
    fn cfg_seal_roundtrip_and_deterministic_fingerprint() {
        let f1 = sample_cfg_with_loop_and_unwind().seal().expect("valid CFG");
        let f2 = sample_cfg_with_loop_and_unwind().seal().expect("valid CFG");
        assert_eq!(f1.fingerprint, f2.fingerprint);
        assert!(f1.fingerprint.as_deref().is_some_and(is_valid_sha256_hex));
        assert!(!f1.has_unsupported_constructs());

        let json_str = serde_json::to_string_pretty(&f1).expect("serialize CFG");
        let decoded: CfgFunction = serde_json::from_str(&json_str).expect("deserialize CFG");
        assert_eq!(f1, decoded);

        // Changing any field changes the cryptographic fingerprint.
        let mut modified = sample_cfg_with_loop_and_unwind();
        modified.symbol = "RingBuf::fill_v2".into();
        let fp_mod = modified.fingerprint().expect("fingerprint");
        assert_ne!(f1.fingerprint.as_deref(), Some(fp_mod.as_str()));
    }

    #[test]
    fn cfg_rejects_unknown_fields_and_tampered_fingerprint() {
        let sealed = sample_cfg_with_loop_and_unwind().seal().expect("valid CFG");
        let mut val = serde_json::to_value(&sealed).expect("to_value");
        val.as_object_mut()
            .unwrap()
            .insert("injected_field".into(), json!(true));
        let err = serde_json::from_value::<CfgFunction>(val).unwrap_err();
        assert!(err.to_string().contains("unknown field"));

        // Tampered fingerprint fails closed on deserialization.
        let mut tampered = serde_json::to_value(&sealed).expect("to_value");
        tampered.as_object_mut().unwrap().insert(
            "fingerprint".into(),
            json!("0".repeat(64)),
        );
        let err = serde_json::from_value::<CfgFunction>(tampered).unwrap_err();
        assert!(err.to_string().contains("fingerprint mismatch"));
    }

    #[test]
    fn cfg_rejects_invalid_targets_ssa_duplicates_and_phase_violations() {
        // 1. Nonexistent jump target.
        let mut bad_target = sample_cfg_with_loop_and_unwind();
        bad_target.blocks[0].terminator = CfgTerminator::Goto {
            target: BlockId(99),
            span: None,
        };
        assert!(bad_target.validate().is_err());

        // 2. Duplicate SSA variable definition.
        let mut dup_ssa = sample_cfg_with_loop_and_unwind();
        dup_ssa.blocks[3].statements.push(CfgStmt::Assign {
            target: SsaVar::new("i", 0, u64_ty()),
            value: Box::new(SharedExpr::Literal {
                value: json!(42),
                ty: u64_ty(),
            }),
            span: None,
        });
        let err = dup_ssa.validate().unwrap_err();
        assert!(err.to_string().contains("duplicate SSA definition"));

        // 3. Invalid phi predecessor (not actually an edge into bb1).
        let mut bad_phi = sample_cfg_with_loop_and_unwind();
        bad_phi.blocks[1].phis[0].incoming.push(PhiIncoming {
            predecessor: BlockId(3),
            value: SharedExpr::Literal {
                value: json!(0),
                ty: u64_ty(),
            },
        });
        assert!(bad_phi.validate().is_err());

        // 4. `result` in `ensures_on_throw` fails closed.
        let mut bad_throw_ens = sample_cfg_with_loop_and_unwind();
        bad_throw_ens.contract.ensures_on_throw.push(bool_cmp(
            "==",
            SharedExpr::Result { ty: u64_ty() },
            SharedExpr::Literal {
                value: json!(0),
                ty: u64_ty(),
            },
        ));
        let err = bad_throw_ens.validate().unwrap_err();
        assert!(err.to_string().contains("ensures_on_throw"));

        // 5. `old(...)` in `requires` fails closed.
        let mut bad_req = sample_cfg_with_loop_and_unwind();
        bad_req.contract.requires.push(bool_cmp(
            "==",
            SharedExpr::Old {
                expr: Box::new(SharedExpr::Parameter {
                    name: "n".into(),
                    ty: u64_ty(),
                }),
                ty: u64_ty(),
            },
            SharedExpr::Literal {
                value: json!(0),
                ty: u64_ty(),
            },
        ));
        assert!(bad_req.validate().is_err());

        // 6. `modifies nothing` combined with another target fails closed.
        let mut bad_mod = sample_cfg_with_loop_and_unwind();
        bad_mod.contract.modifies.push(ModifiesTarget::Nothing);
        assert!(bad_mod.validate().is_err());
    }

    #[test]
    fn cfg_supports_switch_slice_copy_and_unsupported_ir_construct() {
        let u8_ty = SharedType::integer(8, false, Some("uint8_t".into()));
        let u64t = u64_ty();
        let slice_ty = SharedType::Collection {
            element: Box::new(u8_ty),
            kind_tag: "slice".into(),
            source_type: Some("&[u8]".into()),
        };

        let func = CfgFunction {
            schema_version: CFG_IR_SCHEMA_VERSION,
            semantics: CFG_IR_SEMANTICS.into(),
            language: SharedLanguage::Rust,
            id: "rustc:switch_demo".into(),
            symbol: "demo::switch_copy".into(),
            source: sample_span(),
            params: vec![
                SharedParameter {
                    name: "tag".into(),
                    ty: u64t.clone(),
                    source_type: "u64".into(),
                },
                SharedParameter {
                    name: "dst".into(),
                    ty: slice_ty.clone(),
                    source_type: "&mut [u8]".into(),
                },
                SharedParameter {
                    name: "src".into(),
                    ty: slice_ty.clone(),
                    source_type: "&[u8]".into(),
                },
            ],
            return_type: SharedType::Unit {
                source_type: Some("()".into()),
            },
            entry_block: BlockId(0),
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    loop_header: None,
                    phis: Vec::new(),
                    statements: Vec::new(),
                    terminator: CfgTerminator::Switch {
                        scrutinee: Box::new(SharedExpr::Parameter {
                            name: "tag".into(),
                            ty: u64t.clone(),
                        }),
                        cases: vec![
                            SwitchCase {
                                value: 1,
                                target: BlockId(1),
                            },
                            SwitchCase {
                                value: i128::MAX,
                                target: BlockId(1),
                            },
                        ],
                        default_block: BlockId(2),
                        span: None,
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    loop_header: None,
                    phis: Vec::new(),
                    statements: vec![CfgStmt::SliceCopy {
                        dst: Box::new(SharedExpr::Parameter {
                            name: "dst".into(),
                            ty: slice_ty.clone(),
                        }),
                        dst_offset: Box::new(SharedExpr::Literal {
                            value: json!(0),
                            ty: u64t.clone(),
                        }),
                        src: Box::new(SharedExpr::Parameter {
                            name: "src".into(),
                            ty: slice_ty,
                        }),
                        src_offset: Box::new(SharedExpr::Literal {
                            value: json!(0),
                            ty: u64t.clone(),
                        }),
                        len: Box::new(SharedExpr::Literal {
                            value: json!(8),
                            ty: u64t,
                        }),
                        span: None,
                    }],
                    terminator: CfgTerminator::Return {
                        value: None,
                        span: None,
                    },
                },
                BasicBlock {
                    id: BlockId(2),
                    loop_header: None,
                    phis: Vec::new(),
                    statements: vec![CfgStmt::UnsupportedIrConstruct {
                        construct: "inline_asm".into(),
                        reason: "inline assembly cannot be lowered to pure CFG/SSA".into(),
                        span: Some(sample_span()),
                    }],
                    terminator: CfgTerminator::Unreachable { span: None },
                },
            ],
            contract: CfgContract::default(),
            metadata: CfgMetadata::default(),
            fingerprint: None,
        };

        let sealed = func.seal().expect("valid CFG with switch & unsupported construct");
        assert!(sealed.has_unsupported_constructs());
        let json = serde_json::to_string(&sealed).expect("serialize");
        let rt: CfgFunction = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(sealed, rt);

        // Duplicate switch case value fails closed.
        let mut dup_switch = sealed;
        dup_switch.fingerprint = None;
        if let CfgTerminator::Switch { ref mut cases, .. } = dup_switch.blocks[0].terminator {
            cases.push(SwitchCase {
                value: 1,
                target: BlockId(2),
            });
        }
        assert!(dup_switch.validate().is_err());
    }

    #[test]
    fn cfg_covers_index_load_store_assert_assume_throw_and_loop_backedge_checks() {
        let u8_ty = SharedType::integer(8, false, Some("uint8_t".into()));
        let u64t = u64_ty();
        let slice_ty = SharedType::Collection {
            element: Box::new(u8_ty.clone()),
            kind_tag: "slice".into(),
            source_type: Some("std::span<uint8_t>".into()),
        };
        let buf_expr = SharedExpr::Parameter {
            name: "buf".into(),
            ty: slice_ty.clone(),
        };
        let idx_expr = SharedExpr::Parameter {
            name: "idx".into(),
            ty: u64t.clone(),
        };
        let elem_ssa = SsaVar::new("elem", 0, u8_ty.clone());

        let func = CfgFunction {
            schema_version: CFG_IR_SCHEMA_VERSION,
            semantics: CFG_IR_SEMANTICS.into(),
            language: SharedLanguage::Cpp,
            id: "clang:index_throw".into(),
            symbol: "buf_bump".into(),
            source: sample_span(),
            params: vec![
                SharedParameter {
                    name: "buf".into(),
                    ty: slice_ty,
                    source_type: "std::span<uint8_t>".into(),
                },
                SharedParameter {
                    name: "idx".into(),
                    ty: u64t.clone(),
                    source_type: "uint64_t".into(),
                },
            ],
            return_type: u8_ty.clone(),
            entry_block: BlockId(0),
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    loop_header: None,
                    phis: Vec::new(),
                    statements: vec![
                        CfgStmt::Assume {
                            condition: Box::new(bool_cmp(
                                "<",
                                idx_expr.clone(),
                                SharedExpr::SliceLen {
                                    expr: Box::new(buf_expr.clone()),
                                    ty: u64t.clone(),
                                },
                            )),
                            span: None,
                        },
                        CfgStmt::Assert {
                            condition: Box::new(bool_cmp(
                                "<",
                                idx_expr.clone(),
                                SharedExpr::SliceLen {
                                    expr: Box::new(buf_expr.clone()),
                                    ty: u64t.clone(),
                                },
                            )),
                            message: "index in bounds".into(),
                            span: None,
                        },
                        CfgStmt::IndexLoad {
                            target: elem_ssa.clone(),
                            base: Box::new(buf_expr.clone()),
                            index: Box::new(idx_expr.clone()),
                            span: None,
                        },
                        CfgStmt::IndexStore {
                            base: Box::new(buf_expr),
                            index: Box::new(idx_expr),
                            value: Box::new(SharedExpr::Parameter {
                                name: elem_ssa.ssa_name(),
                                ty: u8_ty,
                            }),
                            span: None,
                        },
                    ],
                    terminator: CfgTerminator::Throw {
                        value: None,
                        exception_type: Some("std::out_of_range".into()),
                        unwind: Some(UnwindEdge {
                            target: BlockId(1),
                            exception_type: Some("std::out_of_range".into()),
                            ensures_on_throw: Vec::new(),
                        }),
                        span: None,
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    loop_header: None,
                    phis: Vec::new(),
                    statements: Vec::new(),
                    terminator: CfgTerminator::Unwind {
                        exception_type: Some("std::out_of_range".into()),
                        span: None,
                    },
                },
            ],
            contract: CfgContract::default(),
            metadata: CfgMetadata::default(),
            fingerprint: None,
        };

        let sealed = func.seal().expect("valid index/assert/assume/throw CFG");
        assert!(sealed.block(BlockId(0)).is_some());

        // Loop header listing a back_edge with no edge to the header fails closed.
        let mut bad_loop = sample_cfg_with_loop_and_unwind();
        bad_loop.blocks[1]
            .loop_header
            .as_mut()
            .unwrap()
            .back_edges
            .push(BlockId(3));
        assert!(bad_loop.validate().is_err());
    }
}
