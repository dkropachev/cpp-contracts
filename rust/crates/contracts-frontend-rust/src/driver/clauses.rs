//! Validate extracted Rust contract predicates against the function's compiler
//! signature using the full typed Rust contract expression parser (`contracts_expr`).

use crate::{
    parse_rust_contract_expr, ContractPhase, ContractType, ContractTypeEnv, SharedParameter,
    SharedType,
};

pub(super) fn predicate(
    text: &str,
    params: &[SharedParameter],
    result: Option<&SharedType>,
    width: u16,
) -> bool {
    let mut env = ContractTypeEnv::new(Some(width));
    for p in params {
        if !p.name.is_empty() {
            let Ok(ty) = ContractType::from_shared_type(&p.ty) else {
                return false;
            };
            env.insert_symbol(p.name.clone(), ty);
        }
    }
    let phase = if let Some(ret) = result {
        let Ok(ret_ty) = ContractType::from_shared_type(ret) else {
            return false;
        };
        env.set_result_type(ret_ty);
        ContractPhase::Ensures
    } else {
        ContractPhase::Requires
    };
    parse_rust_contract_expr(text, &env, phase)
        .is_ok_and(|expr| expr.ty() == &ContractType::Bool)
}
