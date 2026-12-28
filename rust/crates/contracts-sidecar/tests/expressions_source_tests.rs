use contracts_sidecar::{
    canonical_record_identity, extract_parameter_names, parse_contract_expression,
    strip_top_level_cv, BinaryOp, ContractPhase, ExprContext, ExprDomainMode, ExprType,
    OwnershipOp, PureModelSig, RecordMethodSig, RecordSchema, SourceFunctionTypeInfo,
    SourceTypeInfo, TypedExprKind, UnaryOp, ValueCategory,
};
use std::collections::{BTreeMap, BTreeSet};

fn int32_ty() -> ExprType {
    ExprType::integer(32, true, Some("int".to_string()))
}

fn uint32_ty() -> ExprType {
    ExprType::integer(32, false, Some("unsigned int".to_string()))
}

fn make_ctx() -> ExprContext {
    let counter_id = canonical_record_identity("StructDecl", "c:@S@Counter", "struct Counter")
        .unwrap()
        .id;
    let mut counter_fields = BTreeMap::new();
    counter_fields.insert("count".to_string(), int32_ty());
    counter_fields.insert("flags".to_string(), uint32_ty());

    let mut counter_methods = BTreeMap::new();
    counter_methods.insert(
        "get".to_string(),
        vec![RecordMethodSig {
            target_id: "clang:get".to_string(),
            parameters: vec![],
            result: int32_ty(),
            result_category: ValueCategory::RValue,
            is_const: true,
            ref_qualifier: "none".to_string(),
            pure: true,
        }],
    );
    counter_methods.insert(
        "mutate".to_string(),
        vec![RecordMethodSig {
            target_id: "clang:mutate".to_string(),
            parameters: vec![],
            result: int32_ty(),
            result_category: ValueCategory::RValue,
            is_const: false,
            ref_qualifier: "none".to_string(),
            pure: false,
        }],
    );
    counter_methods.insert(
        "at".to_string(),
        vec![
            RecordMethodSig {
                target_id: "clang:at_mut".to_string(),
                parameters: vec![],
                result: int32_ty(),
                result_category: ValueCategory::LValue,
                is_const: false,
                ref_qualifier: "&".to_string(),
                pure: true,
            },
            RecordMethodSig {
                target_id: "clang:at_const".to_string(),
                parameters: vec![],
                result: int32_ty(),
                result_category: ValueCategory::LValue,
                is_const: true,
                ref_qualifier: "&".to_string(),
                pure: true,
            },
        ],
    );

    let counter_schema = RecordSchema {
        id: counter_id.clone(),
        usr: "c:@S@Counter".to_string(),
        cpp: "struct Counter".to_string(),
        fields: counter_fields,
        methods: counter_methods,
    };

    let mut records = BTreeMap::new();
    records.insert(counter_id.clone(), counter_schema);

    let mut symbols = BTreeMap::new();
    symbols.insert("x".to_string(), int32_ty());
    symbols.insert("y".to_string(), int32_ty());
    symbols.insert("u".to_string(), uint32_ty());
    symbols.insert("v".to_string(), uint32_ty());
    symbols.insert("flag".to_string(), ExprType::bool_type());
    symbols.insert("result".to_string(), int32_ty());
    symbols.insert("exception".to_string(), int32_ty());
    symbols.insert(
        "self".to_string(),
        ExprType::Record {
            id: counter_id.clone(),
            cpp: Some("struct Counter".to_string()),
        },
    );
    symbols.insert(
        "ro_self".to_string(),
        ExprType::Record {
            id: counter_id.clone(),
            cpp: Some("const struct Counter".to_string()),
        },
    );
    symbols.insert(
        "ptr".to_string(),
        ExprType::Pointer {
            bits: 64,
            pointee: Box::new(ExprType::Record {
                id: counter_id,
                cpp: Some("struct Counter".to_string()),
            }),
            cpp: Some("struct Counter *".to_string()),
        },
    );
    symbols.insert(
        "arr".to_string(),
        ExprType::Array {
            pointee: Box::new(int32_ty()),
            size: Some(8),
            cpp: Some("int[8]".to_string()),
        },
    );

    let mut models = BTreeMap::new();
    models.insert(
        "is_valid".to_string(),
        PureModelSig {
            target_id: Some("antt:is_valid".to_string()),
            parameters: vec![int32_ty()],
            result: ExprType::bool_type(),
            result_category: ValueCategory::RValue,
            is_antt: true,
        },
    );
    models.insert(
        "ns::helper".to_string(),
        PureModelSig {
            target_id: Some("clang:helper".to_string()),
            parameters: vec![int32_ty(), int32_ty()],
            result: int32_ty(),
            result_category: ValueCategory::RValue,
            is_antt: false,
        },
    );

    let mut readonly_types = BTreeSet::new();
    readonly_types.insert("const struct Counter".to_string());

    ExprContext {
        symbols,
        records,
        models,
        readonly_types,
        phase: ContractPhase::Ensures,
        domain: ExprDomainMode::Mathematical,
        result_category: ValueCategory::RValue,
        location: None,
        max_depth: 64,
    }
}

#[test]
fn expressions_positive_literals_arithmetic_logical_implication_and_old() {
    let ctx = make_ctx();

    // Right-associative implication with mathematical promotion & old()
    let expr =
        parse_contract_expression("flag ==> x > 0 ==> result == old(self.count) + x", &ctx)
            .unwrap();
    assert_eq!(expr.ty, ExprType::bool_type());
    if let TypedExprKind::Binary {
        operator: BinaryOp::Implies,
        right,
        ..
    } = expr.kind
    {
        assert!(matches!(
            right.kind,
            TypedExprKind::Binary {
                operator: BinaryOp::Implies,
                ..
            }
        ));
    } else {
        panic!("expected right-associative implication");
    }

    // Machine arithmetic with literal promotion and defined-behavior obligation
    let m = parse_contract_expression("machine(u + 1) == machine(v + 0x1)", &ctx).unwrap();
    assert_eq!(m.ty, ExprType::bool_type());

    // Division attaches nonzero-divisor obligation
    let div = parse_contract_expression("x / y == 2", &ctx).unwrap();
    if let TypedExprKind::Binary { left, .. } = div.kind {
        assert!(left
            .obligations
            .iter()
            .any(|o| o.kind == "nonzero-divisor" && o.status == "unproved"));
    } else {
        panic!("expected binary comparison");
    }

    // Conditional expression
    let cond = parse_contract_expression("flag ? x : y", &ctx).unwrap();
    assert_eq!(cond.ty, ExprType::MathematicalInteger);

    // Unary operators (!, -, +, ~)
    let not_expr = parse_contract_expression("!flag", &ctx).unwrap();
    assert_eq!(not_expr.ty, ExprType::bool_type());
    let neg_expr = parse_contract_expression("-x", &ctx).unwrap();
    assert_eq!(neg_expr.ty, ExprType::MathematicalInteger);
    let bitnot = parse_contract_expression("~u", &ctx).unwrap();
    assert_eq!(bitnot.ty, uint32_ty());
    assert!(matches!(
        bitnot.kind,
        TypedExprKind::Unary {
            operator: UnaryOp::BitNot,
            ..
        }
    ));
}

#[test]
fn expressions_positive_bitwise_fields_pointers_indexing_ownership_and_pure_calls() {
    let ctx = make_ctx();

    // Bitwise & shift operators on machine integers
    let bits = parse_contract_expression("((u & 0xff) | (v ^ 1)) << 2", &ctx).unwrap();
    assert_eq!(bits.ty, uint32_ty());
    assert!(bits
        .obligations
        .iter()
        .any(|o| o.kind == "shift-count-in-range"));

    // Pointer dereference + field access + pure member call + indexing
    let chain = parse_contract_expression(
        "ptr->count == self.get() && arr[0] == ns::helper(x, y) && is_valid(x)",
        &ctx,
    )
    .unwrap();
    assert_eq!(chain.ty, ExprType::bool_type());

    // Overload resolution: readonly receiver picks const overload; mutable picks non-const
    let ro_call = parse_contract_expression("ro_self.at()", &ctx).unwrap();
    if let TypedExprKind::ModelCall { dependency, .. } = ro_call.kind {
        assert_eq!(dependency.as_deref(), Some("clang:at_const"));
    } else {
        panic!("expected ModelCall");
    }
    let rw_call = parse_contract_expression("self.at()", &ctx).unwrap();
    if let TypedExprKind::ModelCall { dependency, .. } = rw_call.kind {
        assert_eq!(dependency.as_deref(), Some("clang:at_mut"));
    } else {
        panic!("expected ModelCall");
    }

    // Ownership predicates require lvalues
    let own = parse_contract_expression("owns(self.count)", &ctx).unwrap();
    assert_eq!(own.ty, ExprType::OwnershipResource);
    assert!(matches!(
        own.kind,
        TypedExprKind::Ownership {
            kind: OwnershipOp::Owns,
            ..
        }
    ));
    let bor = parse_contract_expression("borrowed(arr[1])", &ctx).unwrap();
    assert_eq!(bor.ty, ExprType::OwnershipResource);
}

#[test]
fn expressions_adversarial_negative_controls() {
    let mut ctx = make_ctx();

    // 1. Empty / malformed tokens / trailing garbage
    assert!(parse_contract_expression("", &ctx).is_err());
    assert!(parse_contract_expression("   ", &ctx).is_err());
    assert!(parse_contract_expression("x @ y", &ctx).is_err());
    assert!(parse_contract_expression("12abc", &ctx).is_err());
    assert!(parse_contract_expression("0x", &ctx).is_err());
    assert!(parse_contract_expression("x y", &ctx).is_err());

    // 2. Unknown symbol / unknown field / impure member / unknown model
    assert!(parse_contract_expression("missing_var == 1", &ctx).is_err());
    assert!(parse_contract_expression("self.nonexistent", &ctx).is_err());
    assert!(parse_contract_expression("self.mutate()", &ctx).is_err());
    assert!(parse_contract_expression("unknown_fn(x)", &ctx).is_err());

    // 3. Phase violations: result in requires, result in old(), nested old(), exception in old()
    assert!(parse_contract_expression("old(result) == 0", &ctx).is_err());
    assert!(parse_contract_expression("old(old(x)) == 0", &ctx).is_err());
    assert!(parse_contract_expression("old(exception) == 0", &ctx).is_err());
    ctx.phase = ContractPhase::Requires;
    assert!(parse_contract_expression("result == 0", &ctx).is_err());
    assert!(parse_contract_expression("old(x) == 0", &ctx).is_err());
    ctx.phase = ContractPhase::Ensures;

    // 4. Type mismatches: logical on int, ordering on bool, mixed machine domains, literal overflow
    assert!(parse_contract_expression("x && y", &ctx).is_err());
    assert!(parse_contract_expression("!x", &ctx).is_err());
    assert!(parse_contract_expression("flag < true", &ctx).is_err());
    assert!(parse_contract_expression("machine(x + u)", &ctx).is_err());
    assert!(parse_contract_expression("machine(x + 2147483648)", &ctx).is_err());
    assert!(parse_contract_expression("x & u", &ctx).is_err());
    assert!(parse_contract_expression("~flag", &ctx).is_err());
    assert!(parse_contract_expression("flag ? x : flag", &ctx).is_err());

    // 5. Pointer/field/ownership errors
    assert!(parse_contract_expression("x->count", &ctx).is_err());
    assert!(parse_contract_expression("x.count", &ctx).is_err());
    assert!(parse_contract_expression("x[0]", &ctx).is_err());
    assert!(parse_contract_expression("owns(x + 1)", &ctx).is_err());
    assert!(parse_contract_expression("owns(result)", &ctx).is_err());
    assert!(parse_contract_expression("is_valid(flag)", &ctx).is_err());

    // 6. Deep nesting DoS guard
    let deep = format!("{}x{}", "(".repeat(200), ")".repeat(200));
    assert!(parse_contract_expression(&deep, &ctx).is_err());
}

#[test]
fn source_record_identity_parameter_names_and_type_info() {
    // Top-level CV stripping and canonical identity stability
    assert_eq!(strip_top_level_cv("const volatile struct Counter"), "struct Counter");
    let a = canonical_record_identity("StructDecl", "c:@S@Counter", "struct Counter").unwrap();
    let b = canonical_record_identity("StructDecl", "c:@S@Counter", "const struct Counter").unwrap();
    assert_eq!(a, b);
    assert_eq!(a.id.len(), 64);

    // Non-record kind and empty inputs rejected fail-closed
    assert!(canonical_record_identity("FunctionDecl", "c:@F@foo#", "int ()").is_err());
    assert!(canonical_record_identity("StructDecl", "", "struct Counter").is_err());
    assert!(canonical_record_identity("StructDecl", "c:@S@Counter", "const ").is_err());

    // Collision-free parameter naming with reserved & anonymous parameters
    let names = extract_parameter_names(&["", "self", "result", "exception", "arg0", "arg1_self", "x"]);
    assert_eq!(
        names,
        vec![
            "arg0_",
            "arg1_self_",
            "arg2_result",
            "arg3_exception",
            "arg0",
            "arg1_self",
            "x"
        ]
    );

    // SourceTypeInfo scalar consistency check across TUs
    let mut info = SourceTypeInfo::new("c++23-dev", "/repo");
    info.register_scalar(ExprType::integer(32, true, Some("const int".to_string())))
        .unwrap();
    assert!(info.readonly_types.contains("const int"));
    // Same width/signedness succeeds
    info.register_scalar(ExprType::integer(32, true, Some("int".to_string())))
        .unwrap();
    // Conflicting width for same spelling fails closed!
    assert!(info
        .register_scalar(ExprType::integer(64, true, Some("int".to_string())))
        .is_err());

    // Building an ExprContext from SourceTypeInfo
    let mut syms = BTreeMap::new();
    syms.insert("x".to_string(), int32_ty());
    syms.insert("result".to_string(), int32_ty());
    info.functions.insert(
        "clang:fn1".to_string(),
        SourceFunctionTypeInfo {
            symbols: syms,
            parameter_names: vec!["x".to_string()],
            parameters: vec![int32_ty()],
            result: int32_ty(),
            result_category: ValueCategory::RValue,
            self_type: None,
            source: None,
            loops: Vec::new(),
        },
    );
    let expr_ctx = info
        .build_expr_context(
            "clang:fn1",
            ContractPhase::Ensures,
            ExprDomainMode::Mathematical,
            BTreeMap::new(),
        )
        .unwrap();
    let parsed = parse_contract_expression("result == x + 1", &expr_ctx).unwrap();
    assert_eq!(parsed.ty, ExprType::bool_type());
}
