//! Non-callable items and compiler-synthesized constructors have different
//! obligations from ordinary MIR function bodies. A failed observation is
//! retained in the receipt and must stay outstanding during replay.
use super::*;
use contracts_schema::is_valid_sha256_hex;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompilerItem {
    pub def_hash: String,
    pub qualified_name: String,
    pub source: SourceSpan,
    pub kind: String,
    pub stage: String,
    pub observation: String,
    pub details: Value,
}

impl CompilerItem {
    fn local(&self, hash: &Value) -> bool {
        hash.as_str().is_some_and(|id| {
            valid_hash(id) && id.split('-').next() == self.def_hash.split('-').next()
        })
    }

    // structured::constructor has already checked the normalized signature
    // against the ADT and the single return block against that signature.
    fn direct_transfer(&self) -> bool {
        let transfer = &self.details["transfer"];
        let body = &transfer["body"];
        let variant = &body["declared"];
        let (Some(fields), Some(moves)) = (body["fields"].as_array(), body["moves"].as_array())
        else {
            return false;
        };
        let is_enum = self.kind == "Ctor(Variant, Fn)";
        transfer["id"] == self.def_hash
            && body["exit"] == "return"
            && self.local(&body["owner_id"])
            && body["owner"].as_str().is_some_and(valid_name)
            && body["return_type"].as_str().is_some_and(valid_name)
            && body["aggregate"] == *variant
            && self.local(&variant["id"])
            && variant["name"].as_str().is_some_and(valid_name)
            && variant["index"].as_u64().is_some()
            && if is_enum {
                variant["tag"]
                    .as_number()
                    .and_then(|n| n.as_u128())
                    .is_some()
                    && variant["id"] != body["owner_id"]
            } else {
                variant.get("tag") == Some(&Value::Null)
                    && variant["index"] == 0
                    && variant["id"] == body["owner_id"]
            }
            && fields.iter().all(|ty| ty.as_str().is_some_and(valid_name))
            && fields.len() == moves.len()
            && moves
                .iter()
                .enumerate()
                .all(|(i, arg)| arg.as_u64() == Some(i as u64 + 1))
    }

    fn hir_declaration(&self) -> bool {
        let owner = &self.details["owner"];
        self.stage == "declaration"
            && owner["id"] == self.def_hash
            && owner["hir"].as_str().is_some_and(valid_hash)
            && self.details["source_sha256"]
                .as_str()
                .is_some_and(is_valid_sha256_hex)
            && self
                .details
                .get("visibility")
                .is_some_and(|v| v.is_null() || v.as_str().is_some_and(valid_name))
    }

    /// Only meaningful on a fresh, validated joint compiler receipt.
    /// No function verdict or progress claim follows from this check.
    pub fn observed(&self) -> bool {
        let mir = self.details["mir_sha256"]
            .as_str()
            .is_some_and(is_valid_sha256_hex);
        const CONSTANT: &str = "Const { is_type_const: false }";
        const ASSOC: &str = "AssocConst { is_type_const: false }";
        match (
            self.kind.as_str(),
            self.stage.as_str(),
            self.observation.as_str(),
        ) {
            ("Ctor(Variant, Fn)" | "Ctor(Struct, Fn)", "mir_for_ctfe", "constructor") => {
                mir && self.direct_transfer()
            }
            ("Ctor(Variant, Const)" | "Ctor(Struct, Const)", "declaration", "unit-constructor") => {
                self.local(&self.details["owner_hash"])
                    && self.details["owner_hash"] != self.def_hash
            }
            (CONSTANT | ASSOC | "AnonConst", "mir_for_ctfe", "constant")
            | (
                "Static { safety: Safe, mutability: Not, nested: false }",
                "mir_for_ctfe",
                "immutable-static",
            ) => mir && self.details["evaluated"] == true,
            (CONSTANT | ASSOC | "AnonConst", "trivial_const", "literal") => {
                self.details["type"].as_str().is_some_and(valid_name)
                    && self.details["value"].as_str().is_some_and(valid_name)
            }
            ("Macro(MacroKinds(1))", "declaration", "macro-rules") => {
                self.hir_declaration()
                    && self.details["visibility"].is_null()
                    && self.details["tokens"].as_u64().is_some_and(|n| n > 0)
            }
            ("AssocFn", "declaration", "trait-method")
            | (ASSOC, "declaration", "trait-constant") => {
                self.hir_declaration()
                    && self.local(&self.details["trait_hash"])
                    && self.details["trait_hash"] != self.def_hash
                    && self.details["trait_path"].as_str().is_some_and(valid_name)
                    && self.details["signature"].as_str().is_some_and(valid_name)
                    && (self.kind == ASSOC || self.details["unsafe"] == false)
            }
            _ => false,
        }
    }
}
