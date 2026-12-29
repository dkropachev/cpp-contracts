//! A pure virtual declaration establishes a dispatch obligation. A qualified
//! call can still reach a separate definition of the same method.
use super::{children, primary::Parent, TargetBlock, Value};
use crate::libclang::ExtractedFunction;
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Serialize)]
pub struct PureVirtual {
    receiver: String,
    method: String,
    signature: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    canonicalization: Option<Canonicalization>,
    symbol: String,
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
    declaration: PureVirtual,
}

impl Candidate {
    pub(super) fn check(parent: Parent<'_>, block: &TargetBlock, node: &Value) -> Option<Self> {
        let Parent::Record(record) = parent else {
            return None;
        };
        let (receiver, method) = block.qualified_name.rsplit_once("::")?;
        let q = &block.bind.qualifiers;
        let signature = &block.bind.canonical_signature;
        if block.bind.ownership.as_deref() != Some("declaration")
            || !block.bind.template_context.is_empty()
            || !block.bind.template_parameters.is_empty()
            || q.is_static
            || q.ref_qualifier != "none"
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
        let suffix = match (q.is_const, q.exception_specification) {
            (false, 0) => ")",
            (true, 0) => ") const",
            (false, 4) => ") noexcept",
            (true, 4) => ") const noexcept",
            _ => return None,
        };
        if !signature.ends_with(suffix) {
            return None;
        }
        // Restrict this rule to ordinary nested Itanium names. The
        // location and exact function type above distinguish overloads.
        let mut prefix = String::from(if q.is_const { "_ZNK" } else { "_ZN" });
        for part in block.qualified_name.split("::") {
            if part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return None;
            }
            prefix.push_str(&part.len().to_string());
            prefix.push_str(part);
        }
        prefix.push('E');
        let symbol = node["mangledName"].as_str()?;
        if symbol.strip_prefix(&prefix)?.is_empty() {
            return None;
        }
        let owner = &block.bind.owner;
        Some(Self {
            spelling: node["type"]["qualType"].as_str()?.to_owned(),
            declaration: PureVirtual {
                canonicalization: None,
                receiver: receiver.into(),
                method: method.into(),
                signature: signature.clone(),
                symbol: symbol.into(),
                owner_file: owner.file.clone(),
                line: owner.line,
                column: owner.column?,
                offset: owner.offset?,
            },
        })
    }

    pub(super) fn split(self) -> Result<PureVirtual, Box<Self>> {
        if self.spelling == self.declaration.signature {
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
            || function.qualifiers.ref_qualifier != "none"
            || function.classification != "declaration-only"
            || function.ownership != "declaration"
            || !function.template_context.is_empty()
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
        !self.aliases.is_empty() || !self.canonical_reads.is_empty()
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
            .collect();
        let inventory = lib.extract_with_selected_headers(entry, profile, scope, &owners)?;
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
        Ok(())
    }
}
