//! A pure virtual declaration establishes a dispatch obligation. A qualified
//! call can still reach a separate definition of the same method.
use super::{children, primary::Parent, TargetBlock, Value};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub struct PureVirtual {
    receiver: String,
    method: String,
    signature: String,
    symbol: String,
    owner_file: String,
    line: usize,
    column: u64,
    offset: u64,
}

impl PureVirtual {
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
            || node["type"]["qualType"].as_str()? != signature
            || children(node)
                .iter()
                .any(|item| !matches!(item["kind"].as_str(), Some("ParmVarDecl" | "FullComment")))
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
            receiver: receiver.into(),
            method: method.into(),
            signature: signature.clone(),
            symbol: symbol.into(),
            owner_file: owner.file.clone(),
            line: owner.line,
            column: owner.column?,
            offset: owner.offset?,
        })
    }
}
