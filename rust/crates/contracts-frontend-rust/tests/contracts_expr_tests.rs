use base64::{engine::general_purpose::STANDARD, Engine};
use contracts_frontend_rust::{
    decode_contract_metadata, parse_rust_contract_expr, typecheck_rust_contract, ContractBinaryOp,
    ContractCastKind, ContractDomain, ContractExpr, ContractPhase, ContractType, ContractTypeEnv,
    ContractUnaryOp, IntLiteralValue, OverflowMode, SharedParameter, SharedType,
};
use contracts_schema::{AnnotationStatus, ProofStatus};
use serde_json::json;
use std::collections::BTreeMap;

fn make_env() -> ContractTypeEnv {
    let mut env = ContractTypeEnv::new(Some(64));
    env.insert_symbol("a", ContractType::integer(32, false, "u32"));
    env.insert_symbol("b", ContractType::integer(32, false, "u32"));
    env.insert_symbol("s", ContractType::integer(32, true, "i32"));
    env.insert_symbol("small", ContractType::integer(8, false, "u8"));
    env.insert_symbol("wide", ContractType::integer(64, false, "u64"));
    env.insert_symbol("idx", ContractType::integer(64, false, "usize"));
    env.insert_symbol("flag", ContractType::Bool);
    env.insert_symbol("cursor.len", ContractType::integer(64, false, "usize"));
    env.insert_symbol("slice[0]", ContractType::integer(8, false, "u8"));

    // Struct, tuple, and array types for nested projections.
    let inner = ContractType::Struct {
        name: "Meta".into(),
        fields: BTreeMap::from([("len".into(), ContractType::integer(64, false, "usize"))]),
    };
    env.insert_symbol(
        "hdr",
        ContractType::Struct {
            name: "Header".into(),
            fields: BTreeMap::from([
                ("tag".into(), ContractType::integer(8, false, "u8")),
                ("meta".into(), inner),
            ]),
        },
    );
    env.insert_symbol(
        "pair",
        ContractType::Tuple {
            elements: vec![
                ContractType::integer(32, false, "u32"),
                ContractType::Bool,
            ],
        },
    );
    env.insert_symbol(
        "buf",
        ContractType::Array {
            element: Box::new(ContractType::integer(8, false, "u8")),
            len: Some(4),
        },
    );
    env.set_result_type(ContractType::integer(32, false, "u32"));
    env
}

#[test]
fn parses_and_typechecks_full_rust_contract_expressions() {
    let env = make_env();

    // fits(type, expr) with arithmetic inside mathematical domain
    let fits_expr = parse_rust_contract_expr("fits(u32, a + b)", &env, ContractPhase::Requires)
        .expect("fits(u32, a + b) must parse");
    assert_eq!(fits_expr.ty(), &ContractType::Bool);
    assert!(matches!(
        fits_expr,
        ContractExpr::Fits {
            target_type: ContractType::Integer { bits: 32, signed: false, .. },
            ..
        }
    ));

    let fits_usize = parse_rust_contract_expr("fits(usize, idx + 1)", &env, ContractPhase::Requires)
        .expect("fits(usize, ...) with pointer_width=64 must parse");
    assert_eq!(fits_usize.ty(), &ContractType::Bool);

    // Explicit `as` casts and `.cast_unsigned()` / `.cast_signed()`
    let cast_up = parse_rust_contract_expr("(a as u64) + wide == (result as u64)", &env, ContractPhase::Ensures)
        .expect("as cast must parse");
    assert_eq!(cast_up.ty(), &ContractType::Bool);

    let bool_cast = parse_rust_contract_expr("(flag as u8) <= 1u8", &env, ContractPhase::Requires)
        .expect("bool as u8 cast must parse");
    assert_eq!(bool_cast.ty(), &ContractType::Bool);

    let sign_casts = parse_rust_contract_expr(
        "s.cast_unsigned() == a && a.cast_signed() == s",
        &env,
        ContractPhase::Requires,
    )
    .expect("cast_unsigned and cast_signed must parse");
    assert_eq!(sign_casts.ty(), &ContractType::Bool);

    // Wrapping, checked, and saturating arithmetic methods
    let wrapping = parse_rust_contract_expr(
        "result == a.wrapping_add(b).wrapping_sub(1).wrapping_mul(2)",
        &env,
        ContractPhase::Ensures,
    )
    .unwrap();
    assert_eq!(wrapping.ty(), &ContractType::Bool);

    let checked = parse_rust_contract_expr("a.checked_add(b)", &env, ContractPhase::Ensures).unwrap();
    assert!(matches!(
        checked,
        ContractExpr::Binary {
            operator: ContractBinaryOp::CheckedAdd,
            overflow: OverflowMode::PanicOnOverflow,
            domain: ContractDomain::Machine,
            ..
        }
    ));

    let saturating =
        parse_rust_contract_expr("a.saturating_sub(1).saturating_mul(2)", &env, ContractPhase::Ensures)
            .unwrap();
    assert!(matches!(
        saturating,
        ContractExpr::Binary {
            operator: ContractBinaryOp::SaturatingMul,
            overflow: OverflowMode::NotApplicable,
            ..
        }
    ));

    // Bitwise, unary ~, and shifts with hex/binary/octal/underscored literals
    let bits = parse_rust_contract_expr(
        "((~a & 0xff_u32) | (b ^ 0b1010)) == ((a << 2) >> 1u32) && 0o77 == 63",
        &env,
        ContractPhase::Requires,
    )
    .unwrap();
    assert_eq!(bits.ty(), &ContractType::Bool);

    // Full i8::MIN and u128::MAX literals
    let min_i8 = parse_rust_contract_expr("-128i8", &env, ContractPhase::Requires).unwrap();
    assert!(matches!(
        min_i8,
        ContractExpr::IntLit {
            value: IntLiteralValue::Signed(-128),
            ty: ContractType::Integer { bits: 8, signed: true, .. }
        }
    ));
    let max_u128 = parse_rust_contract_expr(
        "340282366920938463463374607431768211455u128",
        &env,
        ContractPhase::Requires,
    )
    .unwrap();
    assert!(matches!(
        max_u128,
        ContractExpr::IntLit {
            value: IntLiteralValue::Unsigned(u128::MAX),
            ty: ContractType::Integer { bits: 128, signed: false, .. }
        }
    ));

    // Logical ops & implication precedence (`a && b ==> c || d`)
    let logic = parse_rust_contract_expr(
        "!flag && a < b ==> (result >= a || result == b)",
        &env,
        ContractPhase::Ensures,
    )
    .unwrap();
    assert!(matches!(
        logic,
        ContractExpr::Binary {
            operator: ContractBinaryOp::Implies,
            ..
        }
    ));

    // old(...), if/else, math(...), machine(...)
    let old_and_if = parse_rust_contract_expr(
        "if flag { result == old(a) } else { result == machine(a.wrapping_add(1)) } && math(a + b) >= 0",
        &env,
        ContractPhase::Ensures,
    )
    .unwrap();
    assert_eq!(old_and_if.ty(), &ContractType::Bool);

    // Division & remainder in math domain
    let div_rem = parse_rust_contract_expr(
        "b != 0 ==> (a / b) * b + (a % b) == a",
        &env,
        ContractPhase::Requires,
    )
    .unwrap();
    assert_eq!(div_rem.ty(), &ContractType::Bool);

    // Struct, tuple, array, and flattened MIR projections
    let proj = parse_rust_contract_expr(
        "hdr.tag == buf[0] && hdr.meta.len == cursor.len && pair.0 == a && pair.1 == flag && slice[0] == buf[3]",
        &env,
        ContractPhase::Requires,
    )
    .unwrap();
    assert_eq!(proj.ty(), &ContractType::Bool);

    // Verify unary negation on signed variable works
    let neg_s = parse_rust_contract_expr("-s", &env, ContractPhase::Requires).unwrap();
    assert!(matches!(
        neg_s,
        ContractExpr::Unary {
            operator: ContractUnaryOp::Neg,
            ..
        }
    ));

    // Verify `math(...)` produces ToMath cast
    let to_math = parse_rust_contract_expr("math(a)", &env, ContractPhase::Requires).unwrap();
    assert!(matches!(
        to_math,
        ContractExpr::Cast {
            kind: ContractCastKind::ToMath,
            ty: ContractType::MathematicalInteger,
            ..
        }
    ));
}

#[test]
fn rejects_ill_typed_and_adversarial_contract_expressions() {
    let env = make_env();

    let bad_requires = [
        "",                                // empty
        "result == a",                     // result forbidden in requires
        "old(a) == a",                     // old forbidden in requires
        "fits(bool, flag)",                // fits requires machine integer type
        "fits(u32, flag)",                 // fits requires integer expression
        "a as bool",                       // cannot cast to bool
        "a.cast_unsigned()",               // already unsigned
        "s.cast_signed()",                 // already signed
        "a.wrapping_add(small)",           // mixed machine widths
        "a.checked_add(1u16)",             // mixed machine widths
        "a.saturating_sub(wide)",          // mixed machine widths
        "machine(a + wide)",               // mixed widths in machine mode
        "a & 1u16",                        // mixed widths in bitwise
        "256u8",                           // overflows u8
        "128i8",                           // overflows i8
        "-129i8",                          // underflows i8
        "-1u32",                           // cannot negate unsigned literal
        "-a",                              // cannot negate unsigned symbol
        "a / 0",                           // literal division by zero
        "a % 0",                           // literal remainder by zero
        "a << s",                          // signed shift count
        "flag < true",                     // ordering on bool
        "a && flag",                       // logical on integer
        "!a",                              // logical ! on integer
        "~flag",                           // bitwise ~ on bool
        "if a { 1 } else { 2 }",           // non-bool if condition
        "if flag { a } else { flag }",     // mismatched if branch types
        "hdr.nonexistent == 0",            // unknown struct field
        "pair.2 == 0",                     // out-of-bounds tuple index
        "buf[4] == 0",                     // out-of-bounds array index
        "a[0] == 0",                       // indexing non-array
        "a.foo == 0",                      // field access on scalar
        "unknown_sym == 0",                // unknown symbol
        "evil(a)",                         // unknown function call
        "a.evil(b)",                       // unknown method call
        "a + b ) trailing",                // trailing tokens
    ];

    for expr in bad_requires {
        assert!(
            parse_rust_contract_expr(expr, &env, ContractPhase::Requires).is_err(),
            "expected requires expression to fail closed: {expr}"
        );
    }

    // Ensures-specific negative cases
    for expr in [
        "old(result) == a",   // result inside old()
        "old(old(a)) == a",   // nested old()
        "a + b",              // non-boolean (valid expr, but checked below for typecheck)
    ] {
        if expr == "a + b" {
            let parsed = parse_rust_contract_expr(expr, &env, ContractPhase::Ensures).unwrap();
            assert_ne!(parsed.ty(), &ContractType::Bool);
        } else {
            assert!(
                parse_rust_contract_expr(expr, &env, ContractPhase::Ensures).is_err(),
                "expected ensures expression to fail closed: {expr}"
            );
        }
    }

    // Machine-domain default rejects unsuffixed literal exceeding u32
    let machine_env = env.clone().with_domain(ContractDomain::Machine);
    assert!(
        parse_rust_contract_expr("result == 4294967296", &machine_env, ContractPhase::Ensures)
            .is_err()
    );

    // usize without pointer_width fails closed
    let no_pw_env = ContractTypeEnv::new(None);
    assert!(parse_rust_contract_expr("1usize", &no_pw_env, ContractPhase::Requires).is_err());

    // MIR usize with wrong bit width fails closed
    assert!(ContractType::from_mir_type(
        &json!({"kind": "integer", "bits": 32, "signed": false, "source_type": "usize"}),
        Some(64)
    )
    .is_err());

    // Deeply nested expression hits recursion depth guard safely
    let deep = format!("{}true{}", "(".repeat(200), ")".repeat(200));
    assert!(parse_rust_contract_expr(&deep, &env, ContractPhase::Requires).is_err());
}

#[test]
fn decodes_and_typechecks_rust_contract_metadata_and_rejects_malformed() {
    let payload = json!({
        "schema_version": 1,
        "macro_version": "0.1.0",
        "requires": ["fits(u32, a + b)"],
        "ensures": ["result == a.wrapping_add(b)", "old(a) == a"],
        "modifies": ["state"],
        "ordering": "SeqCst"
    });
    let doc = format!(
        "cpp-contracts:v1:{}",
        STANDARD.encode(payload.to_string().as_bytes())
    );
    let decoded = decode_contract_metadata(std::slice::from_ref(&doc))
        .unwrap()
        .unwrap();
    assert_eq!(decoded.metadata.ordering.as_deref(), Some("SeqCst"));

    let u32_ty = SharedType::integer(32, false, Some("u32".into()));
    let params = vec![
        SharedParameter {
            name: "a".into(),
            ty: u32_ty.clone(),
            source_type: "u32".into(),
        },
        SharedParameter {
            name: "b".into(),
            ty: u32_ty.clone(),
            source_type: "u32".into(),
        },
        SharedParameter {
            name: "state.count".into(),
            ty: u32_ty.clone(),
            source_type: "u32".into(),
        },
    ];
    let env = ContractTypeEnv::from_shared_signature(&params, &u32_ty, Some(64)).unwrap();
    let projections = BTreeMap::from([("state".into(), vec!["state.count".into()])]);

    let checked = typecheck_rust_contract(&decoded, &env, &projections, false).unwrap();
    assert_eq!(checked.annotation_status, AnnotationStatus::Ready);
    assert_eq!(checked.proof_status, ProofStatus::Unproved);
    assert_eq!(checked.modifies, vec!["state.count".to_string()]);
    assert_eq!(checked.requires.len(), 1);
    assert_eq!(checked.ensures.len(), 2);

    // Negative: duplicate metadata attributes
    assert!(decode_contract_metadata(&[doc.clone(), doc]).is_err());

    // Negative: unsupported version v2
    assert!(decode_contract_metadata(&["cpp-contracts:v2:e30=".to_string()]).is_err());

    // Negative: invalid atomic ordering
    let bad_ord = format!(
        "cpp-contracts:v1:{}",
        STANDARD.encode(
            json!({
                "schema_version": 1,
                "macro_version": "0.1.0",
                "requires": [],
                "ensures": ["true"],
                "modifies": [],
                "ordering": "Consume"
            })
            .to_string()
        )
    );
    assert!(decode_contract_metadata(&[bad_ord]).is_err());

    // Negative: missing ensures clause fails typecheck
    let req_only = format!(
        "cpp-contracts:v1:{}",
        STANDARD.encode(
            json!({
                "schema_version": 1,
                "macro_version": "0.1.0",
                "requires": ["a > 0"],
                "ensures": [],
                "modifies": []
            })
            .to_string()
        )
    );
    let dec_req_only = decode_contract_metadata(&[req_only]).unwrap().unwrap();
    assert!(typecheck_rust_contract(&dec_req_only, &env, &projections, false).is_err());

    // Negative: unknown modifies parameter fails typecheck
    let bad_mod = format!(
        "cpp-contracts:v1:{}",
        STANDARD.encode(
            json!({
                "schema_version": 1,
                "macro_version": "0.1.0",
                "requires": [],
                "ensures": ["result == a"],
                "modifies": ["ghost_param"]
            })
            .to_string()
        )
    );
    let dec_bad_mod = decode_contract_metadata(&[bad_mod]).unwrap().unwrap();
    assert!(typecheck_rust_contract(&dec_bad_mod, &env, &BTreeMap::new(), false).is_err());
}

#[test]
fn parses_and_typechecks_duration_and_float_domain_contracts() {
    let mut env = ContractTypeEnv::new(Some(64));
    env.insert_symbol("timeout", ContractType::Duration);
    env.insert_symbol("factor", ContractType::float(64, "f64"));
    env.insert_symbol("rate32", ContractType::float(32, "f32"));
    env.insert_symbol("n", ContractType::integer(64, false, "u64"));

    let dur_ok = parse_rust_contract_expr(
        "timeout.as_nanos() > 0 && timeout.as_secs() >= 1 && timeout.as_millis() > 0 && timeout.as_micros() > 0",
        &env,
        ContractPhase::Requires,
    )
    .unwrap();
    assert_eq!(dur_ok.ty(), &ContractType::Bool);

    let flt_ok = parse_rust_contract_expr(
        "factor.is_finite() && !factor.is_nan() && factor > 0.0 && factor >= 0.0 && rate32 > 0.5f32",
        &env,
        ContractPhase::Requires,
    )
    .unwrap();
    assert_eq!(flt_ok.ty(), &ContractType::Bool);

    // Negative: calling float method on u64 or Duration method on f64 fails closed
    assert!(parse_rust_contract_expr("n.is_finite()", &env, ContractPhase::Requires).is_err());
    assert!(parse_rust_contract_expr("factor.as_nanos() > 0", &env, ContractPhase::Requires).is_err());
    assert!(parse_rust_contract_expr("factor > rate32", &env, ContractPhase::Requires).is_err());
}
