//! A pure virtual declaration establishes a dispatch obligation. A qualified
//! call can still reach a separate definition of the same method.
use super::{children, primary::Parent, TargetBlock, Value};
use crate::libclang::{ContextEntry, ExtractedFunction};
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Serialize)]
pub struct PureVirtual {
    receiver: String,
    method: String,
    signature: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    canonicalization: Option<Canonicalization>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbol: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    primary: Option<ContextEntry>,
    owner_file: String,
    line: usize,
    column: u64,
    offset: u64,
}

#[derive(Debug, Serialize)]
pub(super) struct Canonicalization {
    pub(super) spelling: String,
    pub(super) usr: String,
    pub(super) libclang_sha256: String,
}

pub(super) struct Candidate {
    spelling: String,
    ref_qualifier: String,
    needs_cursor: bool,
    declaration: PureVirtual,
}

// Match only the nested name. The compiler type and location select the
// overload. An ABI tag is a length-prefixed identifier after the method.
fn nested_symbol(symbol: &str, name: &str, cv: bool, qualifier: &str) -> Option<bool> {
    let mut prefix = String::from(if cv { "_ZNK" } else { "_ZN" });
    prefix.push_str(match qualifier {
        "none" => "",
        "&" => "R",
        "&&" => "O",
        _ => return None,
    });
    for part in name.split("::") {
        if part == "operator()" {
            prefix.push_str("cl");
        } else {
            if part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return None;
            }
            prefix.push_str(&part.len().to_string());
            prefix.push_str(part);
        }
    }
    let mut rest = symbol.strip_prefix(&prefix)?;
    let tagged = rest.starts_with('B');
    while let Some(tag) = rest.strip_prefix('B') {
        let pos = tag.find(|c: char| !c.is_ascii_digit())?;
        let len = tag[..pos].parse::<usize>().ok()?;
        let (text, tail) = tag[pos..].split_at_checked(len)?;
        if text.is_empty() || !text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return None;
        }
        rest = tail;
    }
    (!rest.strip_prefix('E')?.is_empty()).then_some(tagged)
}

impl Candidate {
    pub(super) fn check(parent: Parent<'_>, block: &TargetBlock, node: &Value) -> Option<Self> {
        let (receiver, method) = block.qualified_name.rsplit_once("::")?;
        let (record, primary) = match (parent, block.bind.template_context.as_slice()) {
            (Parent::Record(record), []) => (record, None),
            (Parent::Primary(record), [context]) if context["name"] == record["name"] => {
                (record, Some(context))
            }
            (Parent::Nested(outer, record), [context])
                if context["name"] == outer
                    && receiver.rsplit_once("::")?.0.rsplit("::").next()? == outer =>
            {
                (record, Some(context))
            }
            _ => return None,
        };
        let q = &block.bind.qualifiers;
        let owner = &block.bind.owner;
        let signature = &block.bind.canonical_signature;
        if block.bind.ownership.as_deref() != Some("declaration")
            || !block.bind.template_parameters.is_empty()
            || q.is_static
            || record["definitionData"]["isAbstract"] != true
            || record["name"] != receiver.rsplit("::").next()?
            || node["kind"] != "CXXMethodDecl"
            || node["name"] != method
            || node["virtual"] != true
            || node["pure"] != true
            || node["isImplicit"] == true
            || node["explicitlyDeleted"] == true
            || !node["explicitlyDefaulted"].is_null()
            || node["storageClass"] == "static"
            || node["type"]["qualType"].as_str()?.is_empty()
            || children(node).iter().any(|item| {
                !matches!(
                    item["kind"].as_str(),
                    Some("ParmVarDecl" | "FullComment" | "OverrideAttr")
                )
            })
        {
            return None;
        }
        let cv = if q.is_const { " const" } else { "" };
        let qualifier = match q.ref_qualifier.as_str() {
            "none" => "",
            "&" => " &",
            "&&" => " &&",
            _ => return None,
        };
        let exception = match q.exception_specification {
            0 => "",
            4 => " noexcept",
            _ => return None,
        };
        let suffix = format!("){cv}{qualifier}{exception}");
        let spelling = node["type"]["qualType"].as_str()?;
        if !signature.ends_with(&suffix) || !spelling.ends_with(&suffix) {
            return None;
        }
        let symbol = node["mangledName"].as_str();
        let (primary, needs_cursor) = if let Some(context) = primary {
            if symbol.is_some()
                || context["kind"] != "ClassTemplate"
                || context["usr"].as_str()?.is_empty()
            {
                return None;
            }
            let entry = ContextEntry {
                name: context["name"].as_str()?.to_owned(),
                kind: "ClassTemplate".into(),
                usr: context["usr"].as_str()?.to_owned(),
                constraints: serde_json::from_value(context["constraints"].clone()).ok()?,
                anonymous_anchor: None,
                spelling_anchor: None,
            };
            (Some(entry), true)
        } else {
            let tagged =
                nested_symbol(symbol?, &block.qualified_name, q.is_const, &q.ref_qualifier)?;
            (
                None,
                tagged || method == "operator()" || !qualifier.is_empty(),
            )
        };
        Some(Self {
            spelling: spelling.to_owned(),
            ref_qualifier: q.ref_qualifier.clone(),
            needs_cursor,
            declaration: PureVirtual {
                canonicalization: None,
                receiver: receiver.into(),
                method: method.into(),
                signature: signature.clone(),
                symbol: symbol.map(str::to_owned),
                primary,
                owner_file: owner.file.clone(),
                line: owner.line,
                column: owner.column?,
                offset: owner.offset?,
            },
        })
    }

    pub(super) fn split(self) -> Result<PureVirtual, Box<Self>> {
        if !self.needs_cursor && self.spelling == self.declaration.signature {
            Ok(self.declaration)
        } else {
            Err(Box::new(self))
        }
    }

    fn resolve(mut self, function: &ExtractedFunction, library: &str) -> Option<PureVirtual> {
        let d = &self.declaration;
        if !function.qualifiers.is_pure_virtual
            || !function.qualifiers.is_virtual
            || function.qualifiers.is_static
            || function.qualifiers.ref_qualifier != self.ref_qualifier
            || function.classification != "declaration-only"
            || function.ownership != "declaration"
            || function.template_context != d.primary.as_slice()
            || !function.template_args.is_empty()
            || !function.template_parameters.is_empty()
            || function.usr.is_empty()
            || function.signature != self.spelling
            || function.canonical_signature != d.signature
            || function.qualified_name != format!("{}::{}", d.receiver, d.method)
            || function.spelling_location != function.owner
            || function.owner.file != d.owner_file
            || function.owner.line as usize != d.line
            || u64::from(function.owner.column) != d.column
            || u64::from(function.owner.offset) != d.offset
        {
            return None;
        }
        self.declaration.canonicalization = Some(Canonicalization {
            spelling: self.spelling,
            usr: function.usr.clone(),
            libclang_sha256: library.to_owned(),
        });
        Some(self.declaration)
    }
}

impl super::MemberBatch {
    pub fn needs_canonical_types(&self) -> bool {
        !self.aliases.is_empty()
            || !self.canonical_reads.is_empty()
            || !self.pending_exchange.is_empty()
    }

    /// The spelling comes from the independent JSON AST. Only a matching
    /// native cursor can bind that spelling to the inventory signature.
    pub fn resolve_canonical_types(
        &mut self,
        lib: &crate::libclang::LibClang,
        entry: &crate::CompileCommandEntry,
        profile: &crate::ProfileSpec,
        scope: &crate::ScopeFilter,
        deps: &BTreeMap<String, String>,
    ) -> Result<(), crate::CppFrontendError> {
        use contracts_schema::sha256_file;
        fn fail(reason: impl ToString) -> crate::CppFrontendError {
            crate::CppFrontendError::Extraction(reason.to_string())
        }
        let root = &scope.source_root;
        let probe = &entry.file;
        let library = lib
            .identity()
            .sha256
            .as_deref()
            .ok_or_else(|| fail("unidentified libclang"))?;
        let owners = self
            .aliases
            .values()
            .map(|c| c.declaration.owner_file.as_str())
            .chain(self.canonical_reads.values().map(|c| c.file.as_str()))
            .chain(
                self.pending_exchange
                    .values()
                    .map(|c| c.owner_file.as_str()),
            )
            .collect();
        let exchange_targets: std::collections::BTreeSet<String> =
            self.pending_exchange.keys().cloned().collect();
        let (inventory, verified_exchange) = lib.extract_with_selected_headers_and_exchange(
            entry,
            profile,
            scope,
            &owners,
            &exchange_targets,
        )?;
        if inventory.status != "parsed" {
            return Err(fail(format!(
                "libclang rejected {}: {:?}",
                profile.id,
                inventory.diagnostics.iter().find(|d| d.severity >= 3)
            )));
        }
        // The driver also tracks file-existence queries. Every opened file
        // must match, even when the driver spells its system path differently.
        let mut measured = BTreeMap::new();
        for (path, digest) in deps {
            let file = root.join(path).canonicalize().map_err(fail)?;
            if measured
                .insert(file, digest)
                .is_some_and(|prior| prior != digest)
            {
                return Err(fail("conflicting dependency digests"));
            }
        }
        let probe_sha = sha256_file(probe)?;
        measured.insert(probe.canonicalize().map_err(fail)?, &probe_sha);
        for d in &inventory.dependencies {
            let file = root.join(&d.path).canonicalize().map_err(fail)?;
            if measured.get(&file).copied() != Some(&d.sha256) {
                return Err(fail(format!("unmatched dependency {}", d.path)));
            }
        }
        let mut by_id = BTreeMap::new();
        for function in &inventory.functions {
            by_id
                .entry(&function.id)
                .and_modify(|row| *row = None)
                .or_insert(Some(function));
        }
        for (id, candidate) in std::mem::take(&mut self.aliases) {
            if let Some(Some(f)) = by_id.get(&id) {
                if let Some(proof) = candidate.resolve(f, library) {
                    self.dispatch.insert(id, proof);
                }
            }
        }
        for (id, candidate) in std::mem::take(&mut self.canonical_reads) {
            if let Some(Some(f)) = by_id.get(&id) {
                if let Some(proof) = candidate.resolve(f, library) {
                    self.primary.insert(id, proof);
                }
            }
        }
        for (id, pending) in std::mem::take(&mut self.pending_exchange) {
            if let Some(sites) = verified_exchange.get(&id) {
                if !pending.sites.is_empty()
                    && pending.sites.iter().all(|site| sites.contains(site))
                {
                    self.members.insert(id, pending.member);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn nested_names_check_call_operators_qualifiers_and_tag_lengths() {
    let accepts = |s| nested_symbol(s, "demo::iface::operator()", false, "&&");
    assert_eq!(accepts("_ZNO4demo5ifaceclEi"), Some(false));
    assert_eq!(accepts("_ZNO4demo5ifaceclB5cxx11Ei"), Some(true));
    for name in [
        "_ZNR4demo5ifaceclEi",
        "_ZNO4demo5ifaceclB4cxx11Ei",
        "_ZNO4demo5ifaceclB0Ei",
        "_ZNO4demo5ifaceclB123Ei",
        "_ZNO4demo5ifaceclE",
    ] {
        assert!(accepts(name).is_none(), "{name}");
    }
}
