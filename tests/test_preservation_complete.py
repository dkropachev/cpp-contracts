"""Comprehensive pure-Python Issue #15 preservation tests (zero skips, zero external tools).

Covers all Issue #15 acceptance criteria:
1. Representative construct lowering & correspondence checks across control flow,
   arithmetic (wrapping machine vs mathematical), heap/lifetime (including RAII
   and nested records), loops (bounded + unbounded trace/invariant obligations),
   and exceptional behavior (throw/catch/catch-all/noexcept/unwind/double-throw).
2. Negative/mutated translation fixtures deterministically failing semantic or
   structural correspondence checks.
3. Structured, fingerprinted preservation_summary() evidence packets and
   monotonic propagation of unsupported constructs and explicit assumptions into
   dependent executable claims via propagate_to_claim().
4. Multi-axis invalidation across source, contract, compiler/flags, profile,
   and model/implementation mutations.
"""

import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from cpp_contracts.inventory.extract import digest
from cpp_contracts.lifetime import current_implementation as lifetime_impl
from cpp_contracts.lifetime.algebra import Reify
from cpp_contracts.preservation import (
    Unsupported,
    check,
    construct_coverage,
    generate,
    preservation_summary,
    propagate_to_claim,
    verify_preservation_summary,
)
from cpp_contracts.preservation.closure import AstClosure, closure_objects, ir_context
from cpp_contracts.preservation.generate import AstModel
from cpp_contracts.preservation.loop_generate import declarations as loop_declarations
from cpp_contracts.preservation.loops import AstLoop
from cpp_contracts.preservation.records import AstRecords
from cpp_contracts.preservation.state import (
    AstState,
    related_inputs,
    related_objects,
    state_relation,
    write_state_project,
)
from cpp_contracts.preservation.strategy import StateCorrespondenceStrategy
from cpp_contracts.verification import check as verification
from cpp_contracts.verification.check import VerificationError, file_hash
from cpp_contracts.verification.generate import Serialize, Unsupported as BackendUnsupported


# ---------------------------------------------------------------------------
# Clang AST & IR type/location helpers
# ---------------------------------------------------------------------------

U32 = {"clang_kind": 9, "spelling": "unsigned int", "bytes": 4, "volatile": False}
U64 = {"clang_kind": 10, "spelling": "unsigned long", "bytes": 8, "volatile": False}
BOOL = {"clang_kind": 3, "spelling": "bool", "bytes": 1, "volatile": False}
S32 = {"clang_kind": 17, "spelling": "int", "bytes": 4, "volatile": False}
VOID = {"clang_kind": 2, "spelling": "void", "bytes": None, "volatile": False}
NULL_T = {"clang_kind": 24, "spelling": "std::nullptr_t", "bytes": 8, "volatile": False}
PTR_U32 = {"clang_kind": 101, "spelling": "unsigned int *", "bytes": 8, "volatile": False, "pointee": U32}

IR_U32 = {"kind": "integer", "signed": False, "bits": 32, "cpp": "unsigned int"}
IR_U64 = {"kind": "integer", "signed": False, "bits": 64, "cpp": "unsigned long"}
IR_BOOL = {"kind": "bool", "signed": False, "bits": 1}
IR_VOID = {"kind": "void"}
IR_PTR_U32 = {"kind": "pointer", "bits": 64, "pointee": IR_U32}

SCALAR_CLEANUP = {
    "order": "reverse-completed-declarations",
    "on": ["fallthrough", "return", "break", "continue", "exception"],
    "transition": "end-scalar-lifetime",
    "nontrivial_destructors": "unsupported",
}
LIFETIME_CLEANUP = {
    "order": "reverse-completed-declarations",
    "on": ["fallthrough", "return", "break", "continue", "exception"],
    "transition": "invoke-destructor-then-end-lifetime",
    "partial": "completed-records-only",
}


def loc(offset, *, line=1, col=1, file="unit.cc"):
    return {"file": file, "line": line, "column": col, "offset": offset}


def span(start, end=None, *, line=1, col=1, file="unit.cc"):
    b = loc(start, line=line, col=col, file=file)
    e = loc(start if end is None else end, line=line, col=col, file=file)
    return {"begin": b, "end": e}


def ast_lit(value, type_=U32, offset=10):
    kind = "CXXBoolLiteralExpr" if type_ == BOOL else "IntegerLiteral"
    return {
        "kind": kind,
        "source": span(offset),
        "type": type_,
        "tokens": [str(value)],
        "children": [],
        "literal": int(value),
    }


def ast_nullptr(offset=15):
    return {
        "kind": "CXXNullPtrLiteralExpr",
        "source": span(offset),
        "type": NULL_T,
        "tokens": ["nullptr"],
        "children": [],
    }


def ast_parm(name, offset, type_=U32):
    d = loc(offset)
    return {
        "kind": "ParmDecl",
        "source": {"begin": d, "end": d},
        "type": type_,
        "tokens": [type_["spelling"], name],
        "children": [],
        "declaration": d,
        "declaration_kind": "ParmDecl",
        "declaration_usr": f"c:@parm@{name}@{offset}",
        "declaration_name": name,
    }


def ast_var(name, offset, init_expr, type_=U32, storage_class=0, tls_kind=0):
    d = loc(offset)
    return {
        "kind": "VarDecl",
        "source": {"begin": d, "end": d},
        "type": type_,
        "tokens": [type_["spelling"], name],
        "children": [init_expr],
        "storage_class": storage_class,
        "tls_kind": tls_kind,
        "declaration": d,
        "declaration_kind": "VarDecl",
        "declaration_usr": f"c:@var@{name}@{offset}",
        "declaration_name": name,
    }


def ast_decl_stmt(var):
    return {
        "kind": "DeclStmt",
        "source": var["source"],
        "type": var["type"],
        "tokens": [],
        "children": [var],
    }


def ast_ref(decl, kind=None):
    return {
        "kind": "DeclRefExpr",
        "source": decl["source"],
        "type": decl["type"],
        "tokens": [decl["declaration_name"]],
        "children": [],
        "declaration": decl["declaration"],
        "declaration_kind": kind or decl["declaration_kind"],
        "declaration_usr": decl["declaration_usr"],
        "declaration_name": decl["declaration_name"],
    }


def ast_bin(op, left, right, type_=U32, offset=20):
    return {
        "kind": "BinaryOperator",
        "operator": op,
        "source": span(offset),
        "type": type_,
        "tokens": [op],
        "children": [left, right],
    }


def ast_un(op, operand, type_=BOOL, offset=25):
    return {
        "kind": "UnaryOperator",
        "operator": op,
        "source": span(offset),
        "type": type_,
        "tokens": [op],
        "children": [operand],
    }


def ast_cast(expr, dest_type, kind="CXXStaticCastExpr", offset=28):
    return {
        "kind": kind,
        "source": span(offset),
        "type": dest_type,
        "tokens": [],
        "children": [expr],
    }


def ast_cond(cond_expr, then_expr, else_expr, type_=U32, offset=30):
    return {
        "kind": "ConditionalOperator",
        "source": span(offset),
        "type": type_,
        "tokens": [],
        "children": [cond_expr, then_expr, else_expr],
    }


def ast_ret(expr=None, type_=U32, offset=35):
    return {
        "kind": "ReturnStmt",
        "source": span(offset),
        "type": type_,
        "tokens": ["return"],
        "children": [] if expr is None else [expr],
    }


def ast_compound(stmts, offset=40):
    return {
        "kind": "CompoundStmt",
        "source": span(offset),
        "type": {"clang_kind": 0, "spelling": "", "bytes": None, "volatile": False},
        "tokens": [],
        "children": list(stmts),
    }


def ast_if(cond_expr, then_stmt, else_stmt=None, offset=45):
    children = [cond_expr, then_stmt] + ([else_stmt] if else_stmt is not None else [])
    return {
        "kind": "IfStmt",
        "source": span(offset),
        "type": VOID,
        "tokens": ["if"],
        "children": children,
    }


def ast_new(init_expr, ptr_type=PTR_U32, offset=50):
    return {
        "kind": "CXXNewExpr",
        "source": span(offset),
        "type": ptr_type,
        "tokens": ["new", "unsigned", "(", ")"],
        "children": [init_expr],
    }


def ast_delete(ptr_expr, offset=55):
    return {
        "kind": "CXXDeleteExpr",
        "source": span(offset),
        "type": VOID,
        "tokens": ["delete"],
        "children": [ptr_expr],
    }


def ast_throw(expr, offset=60):
    return {
        "kind": "CXXThrowExpr",
        "source": span(offset),
        "type": VOID,
        "tokens": ["throw"],
        "children": [expr],
    }


def ast_try(body, catches, offset=65):
    return {
        "kind": "CXXTryStmt",
        "source": span(offset),
        "type": VOID,
        "tokens": ["try"],
        "children": [body, *catches],
    }


def ast_catch(body, var=None, offset=70):
    children = [body] if var is None else [var, body]
    return {
        "kind": "CXXCatchStmt",
        "source": span(offset),
        "type": VOID,
        "tokens": ["catch"],
        "children": children,
    }


def ast_while(cond_expr, body, offset=80, line=5, col=5):
    return {
        "kind": "WhileStmt",
        "source": span(offset, offset + 20, line=line, col=col),
        "type": VOID,
        "tokens": ["while"],
        "children": [cond_expr, body],
    }


def ast_func_obs(
    stmts,
    *,
    target_id="clang:" + "1" * 64,
    parameters=(),
    result_type=U32,
    noexcept=False,
    context="ctx0",
    arguments=("-std=c++23", "-O2"),
    definitions=None,
    records=None,
    record_owner=None,
    tree_kind="FunctionDecl",
    extras=(),
):
    body = ast_compound(stmts, offset=100)
    tree = {
        "kind": tree_kind,
        "source": span(0, 200),
        "type": result_type,
        "tokens": [],
        "children": [*parameters, *extras, body],
    }
    obs = {
        "target_id": target_id,
        "context": context,
        "arguments": list(arguments),
        "parsed_buffers": [{"path": "unit.cc", "base64": "Ly8gdW5pdA=="}],
        "is_lambda": False,
        "result_type": result_type,
        "noexcept": noexcept,
        "record_owner": record_owner,
        "tree": tree,
    }
    if definitions is not None:
        obs["definitions"] = definitions
    if records is not None:
        obs["records"] = records
    return obs


# ---------------------------------------------------------------------------
# Exact reference evaluators mirroring AstScalar.antt, Scalar.antt,
# AstState.antt, and Lifetime.antt (for semantic correspondence testing).
# ---------------------------------------------------------------------------

def _parse_sexpr(text):
    tokens = text.replace("(", " ( ").replace(")", " ) ").split()
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            items = []
            while tokens[pos] != ")":
                items.append(parse())
            pos += 1
            return tuple(items)
        return int(tok) if tok.isdigit() else tok

    return parse()


def eval_ast_scalar(expr, env):
    op = expr[0]
    if op == "constant":
        return expr[1]
    if op == "argument":
        return env[expr[1]]
    if op == "unsigned_cast":
        return eval_ast_scalar(expr[2], env) % expr[1]
    if op == "boolean_cast":
        return 1 if eval_ast_scalar(expr[1], env) != 0 else 0
    if op == "sum":
        return (eval_ast_scalar(expr[2], env) + eval_ast_scalar(expr[3], env)) % expr[1]
    if op == "difference":
        return (eval_ast_scalar(expr[2], env) + expr[1] - eval_ast_scalar(expr[3], env)) % expr[1]
    if op == "product":
        return (eval_ast_scalar(expr[2], env) * eval_ast_scalar(expr[3], env)) % expr[1]
    if op == "equals":
        return 1 if eval_ast_scalar(expr[1], env) == eval_ast_scalar(expr[2], env) else 0
    if op == "before":
        return 1 if eval_ast_scalar(expr[1], env) < eval_ast_scalar(expr[2], env) else 0
    if op == "at_most":
        return 1 if eval_ast_scalar(expr[1], env) <= eval_ast_scalar(expr[2], env) else 0
    if op == "logical_not":
        return 1 if eval_ast_scalar(expr[1], env) == 0 else 0
    if op == "logical_and":
        return 1 if (eval_ast_scalar(expr[1], env) != 0 and eval_ast_scalar(expr[2], env) != 0) else 0
    if op == "logical_or":
        return 1 if (eval_ast_scalar(expr[1], env) != 0 or eval_ast_scalar(expr[2], env) != 0) else 0
    if op == "choice":
        return eval_ast_scalar(expr[2], env) if eval_ast_scalar(expr[1], env) != 0 else eval_ast_scalar(expr[3], env)
    raise AssertionError(f"Unknown AstScalar value op: {op}")


def exec_ast_scalar(stmt_text, env):
    def run(node):
        op = node[0]
        if op == "compound":
            return run(node[1])
        if op == "return_value":
            return eval_ast_scalar(node[1], env)
        if op == "if_else":
            return run(node[2]) if eval_ast_scalar(node[1], env) != 0 else run(node[3])
        raise AssertionError(f"Unknown AstScalar stmt op: {op}")

    return run(_parse_sexpr(stmt_text))


def eval_ir_scalar(expr, env):
    op = expr[0]
    if op == "literal":
        return expr[1]
    if op == "parameter":
        return env[expr[1]]
    if op == "convert":
        return eval_ir_scalar(expr[2], env) % expr[1]
    if op == "nonzero":
        return 1 if eval_ir_scalar(expr[1], env) != 0 else 0
    if op == "add":
        return (eval_ir_scalar(expr[2], env) + eval_ir_scalar(expr[3], env)) % expr[1]
    if op == "subtract":
        return (eval_ir_scalar(expr[2], env) + expr[1] - eval_ir_scalar(expr[3], env)) % expr[1]
    if op == "multiply":
        return (eval_ir_scalar(expr[2], env) * eval_ir_scalar(expr[3], env)) % expr[1]
    if op == "equal":
        return 1 if eval_ir_scalar(expr[1], env) == eval_ir_scalar(expr[2], env) else 0
    if op == "less":
        return 1 if eval_ir_scalar(expr[1], env) < eval_ir_scalar(expr[2], env) else 0
    if op == "less_equal":
        return 1 if eval_ir_scalar(expr[1], env) <= eval_ir_scalar(expr[2], env) else 0
    if op == "negate":
        return 1 if eval_ir_scalar(expr[1], env) == 0 else 0
    if op == "both":
        return 1 if (eval_ir_scalar(expr[1], env) != 0 and eval_ir_scalar(expr[2], env) != 0) else 0
    if op == "either":
        return 1 if (eval_ir_scalar(expr[1], env) != 0 or eval_ir_scalar(expr[2], env) != 0) else 0
    if op == "select":
        return eval_ir_scalar(expr[2], env) if eval_ir_scalar(expr[1], env) != 0 else eval_ir_scalar(expr[3], env)
    raise AssertionError(f"Unknown Scalar expr op: {op}")


def exec_ir_scalar(code_text, env):
    def run(node):
        op = node[0]
        if op == "scope":
            return run(node[1])
        if op == "returns":
            return eval_ir_scalar(node[1], env)
        if op == "branch":
            return run(node[2]) if eval_ir_scalar(node[1], env) != 0 else run(node[3])
        raise AssertionError(f"Unknown Scalar code op: {op}")

    return run(_parse_sexpr(code_text))


def eval_ast_term(node, args, state):
    op = node[0]
    if op == "number":
        return node[1]
    if op == "argument_value":
        return args[node[1]] if node[1] < len(args) else 0
    if op == "memory_value":
        return state.get(eval_ast_term(node[1], args, state), 0)
    if op == "unsigned_sum":
        return (eval_ast_term(node[2], args, state) + eval_ast_term(node[3], args, state)) % node[1]
    if op == "unsigned_difference":
        return (eval_ast_term(node[2], args, state) + node[1] - eval_ast_term(node[3], args, state)) % node[1]
    if op == "unsigned_product":
        return (eval_ast_term(node[2], args, state) * eval_ast_term(node[3], args, state)) % node[1]
    if op == "same":
        return 1 if eval_ast_term(node[1], args, state) == eval_ast_term(node[2], args, state) else 0
    if op == "earlier":
        return 1 if eval_ast_term(node[1], args, state) < eval_ast_term(node[2], args, state) else 0
    if op == "no_later":
        return 1 if eval_ast_term(node[1], args, state) <= eval_ast_term(node[2], args, state) else 0
    if op == "conjunction":
        return 1 if (eval_ast_term(node[1], args, state) != 0 and eval_ast_term(node[2], args, state) != 0) else 0
    if op == "disjunction":
        return 1 if (eval_ast_term(node[1], args, state) != 0 or eval_ast_term(node[2], args, state) != 0) else 0
    if op == "logical_inverse":
        return 1 if eval_ast_term(node[1], args, state) == 0 else 0
    if op == "to_boolean":
        return 1 if eval_ast_term(node[1], args, state) != 0 else 0
    if op == "unsigned_value":
        return eval_ast_term(node[2], args, state) % node[1]
    if op == "choose_value":
        return eval_ast_term(node[2], args, state) if eval_ast_term(node[1], args, state) != 0 else eval_ast_term(node[3], args, state)
    raise AssertionError(f"Unknown AstState term op: {op}")


def exec_ast_state(act, args, state=None):
    st = {} if state is None else dict(state)

    def _resume(saved, current):
        out = dict(current)
        for i in (0, 1, 2, 3):
            out[i] = saved.get(i, 0)
        return out

    def _after_finally(saved, current):
        if current.get(0, 0) == 0:
            return _resume(saved, current)
        if saved.get(0, 0) == 2 and current.get(0, 0) == 2:
            out = dict(current)
            out[0] = 3
            return out
        return current

    op = act[0]
    if op == "nothing":
        return st
    if op == "followed_by":
        nxt = exec_ast_state(act[1], args, st)
        return exec_ast_state(act[2], args, nxt) if nxt.get(0, 0) == 0 else nxt
    if op == "save_value":
        addr = eval_ast_term(act[1], args, st)
        val = eval_ast_term(act[2], args, st)
        st[addr] = val
        return st
    if op == "defined_when":
        if eval_ast_term(act[1], args, st) == 0:
            st[0] = 4
        return st
    if op == "choose_action":
        return exec_ast_state(act[2] if eval_ast_term(act[1], args, st) != 0 else act[3], args, st)
    if op == "exit_with":
        st[0] = act[1]
        st[1] = eval_ast_term(act[2], args, st)
        st[3] = eval_ast_term(act[3], args, st)
        return st
    if op == "finally_do":
        saved = exec_ast_state(act[1], args, st)
        if saved.get(0, 0) <= 2:
            reset = dict(saved)
            reset[0] = 0
            return _after_finally(saved, exec_ast_state(act[2], args, reset))
        return saved
    if op == "constructor_body":
        failed = exec_ast_state(act[1], args, st)
        if failed.get(0, 0) == 2:
            reset = dict(failed)
            reset[0] = 0
            return _after_finally(failed, exec_ast_state(act[2], args, reset))
        return failed
    if op == "handle_exception":
        nxt = exec_ast_state(act[1], args, st)
        if nxt.get(0, 0) == 2:
            reset = dict(nxt)
            reset[0] = 0
            return exec_ast_state(act[2], args, reset)
        return nxt
    if op == "noexcept_body":
        nxt = exec_ast_state(act[1], args, st)
        if nxt.get(0, 0) == 2:
            nxt[0] = 3
        return nxt
    if op == "call_function":
        nxt = exec_ast_state(act[1], args, st)
        dest = act[2]
        if nxt.get(0, 0) == 1:
            nxt[0] = 0
            nxt[dest] = nxt.get(1, 0)
        elif nxt.get(0, 0) == 0:
            nxt[dest] = 0
        return nxt
    raise AssertionError(f"Unknown AstState action op: {op}")


def eval_ir_expr(node, inputs, mem):
    op = node[0]
    if op == "literal":
        return node[1]
    if op == "input":
        return inputs[node[1]] if node[1] < len(inputs) else 0
    if op == "cell":
        return mem.get(eval_ir_expr(node[1], inputs, mem), 0)
    if op == "add":
        return (eval_ir_expr(node[2], inputs, mem) + eval_ir_expr(node[3], inputs, mem)) % node[1]
    if op == "subtract":
        return (eval_ir_expr(node[2], inputs, mem) + node[1] - eval_ir_expr(node[3], inputs, mem)) % node[1]
    if op == "multiply":
        return (eval_ir_expr(node[2], inputs, mem) * eval_ir_expr(node[3], inputs, mem)) % node[1]
    if op == "equal":
        return 1 if eval_ir_expr(node[1], inputs, mem) == eval_ir_expr(node[2], inputs, mem) else 0
    if op == "less":
        return 1 if eval_ir_expr(node[1], inputs, mem) < eval_ir_expr(node[2], inputs, mem) else 0
    if op == "less_equal":
        return 1 if eval_ir_expr(node[1], inputs, mem) <= eval_ir_expr(node[2], inputs, mem) else 0
    if op == "both":
        return 1 if (eval_ir_expr(node[1], inputs, mem) != 0 and eval_ir_expr(node[2], inputs, mem) != 0) else 0
    if op == "either":
        return 1 if (eval_ir_expr(node[1], inputs, mem) != 0 or eval_ir_expr(node[2], inputs, mem) != 0) else 0
    if op == "negate":
        return 1 if eval_ir_expr(node[1], inputs, mem) == 0 else 0
    if op == "nonzero":
        return 1 if eval_ir_expr(node[1], inputs, mem) != 0 else 0
    if op == "convert":
        return eval_ir_expr(node[2], inputs, mem) % node[1]
    if op == "select":
        return eval_ir_expr(node[2], inputs, mem) if eval_ir_expr(node[1], inputs, mem) != 0 else eval_ir_expr(node[3], inputs, mem)
    raise AssertionError(f"Unknown Lifetime expr op: {op}")


def exec_ir_state(code, inputs, memory=None):
    mem = {} if memory is None else dict(memory)

    def _restore(saved, current):
        out = dict(current)
        for i in (0, 1, 2, 3):
            out[i] = saved.get(i, 0)
        return out

    def _after_cleanup(saved, cleaned):
        if cleaned.get(0, 0) == 0:
            return _restore(saved, cleaned)
        if saved.get(0, 0) == 2 and cleaned.get(0, 0) == 2:
            out = dict(cleaned)
            out[0] = 3
            return out
        return cleaned

    op = code[0]
    if op in {"skip", "checkpoint"}:
        return mem
    if op == "sequence":
        nxt = exec_ir_state(code[1], inputs, mem)
        return exec_ir_state(code[2], inputs, nxt) if nxt.get(0, 0) == 0 else nxt
    if op == "write":
        addr = eval_ir_expr(code[1], inputs, mem)
        val = eval_ir_expr(code[2], inputs, mem)
        mem[addr] = val
        return mem
    if op == "require":
        if eval_ir_expr(code[1], inputs, mem) == 0:
            mem[0] = 4
        return mem
    if op == "pointer_guard":
        if eval_ir_expr(code[1], inputs, mem) == 0:
            mem[0] = 6
        return mem
    if op == "assertion":
        if eval_ir_expr(code[1], inputs, mem) == 0:
            mem[0] = 5
        return mem
    if op == "branch":
        return exec_ir_state(code[2] if eval_ir_expr(code[1], inputs, mem) != 0 else code[3], inputs, mem)
    if op == "finish":
        mem[0] = code[1]
        mem[1] = eval_ir_expr(code[2], inputs, mem)
        mem[3] = eval_ir_expr(code[3], inputs, mem)
        return mem
    if op == "cleanup":
        saved = exec_ir_state(code[1], inputs, mem)
        if saved.get(0, 0) <= 2:
            reset = dict(saved)
            reset[0] = 0
            return _after_cleanup(saved, exec_ir_state(code[2], inputs, reset))
        return saved
    if op == "invoke":
        nxt = exec_ir_state(code[1], inputs, mem)
        dest = code[2]
        if nxt.get(0, 0) == 1:
            nxt[0] = 0
            nxt[dest] = nxt.get(1, 0)
        elif nxt.get(0, 0) == 0:
            nxt[dest] = 0
        return nxt
    if op == "recover":
        nxt = exec_ir_state(code[1], inputs, mem)
        if nxt.get(0, 0) == 2:
            reset = dict(nxt)
            reset[0] = 0
            return exec_ir_state(code[2], inputs, reset)
        return nxt
    if op == "nonthrowing":
        nxt = exec_ir_state(code[1], inputs, mem)
        if nxt.get(0, 0) == 2:
            nxt[0] = 3
        return nxt
    if op == "unroll":
        fuel, pre, cond_expr, body = code[1], code[2], code[3], code[4]
        cur = mem
        for _ in range(fuel):
            cur = exec_ir_state(pre, inputs, cur)
            if cur.get(0, 0) != 0:
                return cur
            if eval_ir_expr(cond_expr, inputs, cur) == 0:
                return cur
            cur = exec_ir_state(body, inputs, cur)
            if cur.get(0, 0) != 0:
                return cur
        cur = exec_ir_state(pre, inputs, cur)
        if cur.get(0, 0) != 0:
            return cur
        if eval_ir_expr(cond_expr, inputs, cur) != 0:
            cur[0] = 7
        return cur
    raise AssertionError(f"Unknown Lifetime code op: {op}")


def states_correspond(source, target, pairs, ast_st, ir_st):
    """Exact Python evaluation of state.state_relation."""
    if ast_st.get(0, 0) != ir_st.get(0, 0):
        return False, f"outcome mismatch: ast={ast_st.get(0, 0)} ir={ir_st.get(0, 0)}"
    if ast_st.get(0, 0) in {1, 2} and ast_st.get(1, 0) != ir_st.get(1, 0):
        return False, f"payload mismatch: ast={ast_st.get(1, 0)} ir={ir_st.get(1, 0)}"
    if ast_st.get(0, 0) == 2:
        matched = any(
            ast_st.get(3, 0) == tag and ir_st.get(3, 0) == target.exception_types[key]
            for key, tag in source.exception_types.items()
            if key in target.exception_types
        )
        if not matched:
            return False, f"exception tag mismatch: ast={ast_st.get(3, 0)} ir={ir_st.get(3, 0)}"
    for pair in pairs:
        a, b = pair["ast"], pair["ir"]
        for off in (1, 2, 3):
            if ast_st.get(a + off, 0) != ir_st.get(b + off, 0):
                return False, f"meta cell +{off} mismatch for {pair['kind']}: ast={ast_st.get(a + off, 0)} ir={ir_st.get(b + off, 0)}"
        valid = ast_st.get(a + 1, 0) != 0 and ast_st.get(a + 2, 0) != 0 and ast_st.get(a + 3, 0) != 0
        if pair["kind"] in {"parameter", "record"} or valid:
            if pair["type"]["kind"] == "pointer":
                av, bv = ast_st.get(a, 0), ir_st.get(b, 0)
                ok = (av == 0 and bv == 0) or any(av == t["ast"] and bv == t["ir"] for t in pairs)
                if not ok:
                    return False, f"pointer bijection mismatch: ast={av} ir={bv}"
            elif pair["type"]["kind"] == "record":
                phase_map = {0: 0, source.constructing: 1, source.alive: 2, source.destroying: 3, source.dead: 4}
                if phase_map.get(ast_st.get(a, 0)) != ir_st.get(b, 0):
                    return False, f"record phase mismatch: ast={ast_st.get(a, 0)} ir={ir_st.get(b, 0)}"
            else:
                if ast_st.get(a, 0) != ir_st.get(b, 0):
                    return False, f"value mismatch for {pair['kind']}: ast={ast_st.get(a, 0)} ir={ir_st.get(b, 0)}"
    return True, "ok"


# ---------------------------------------------------------------------------
# Lifetime IR fixture builder (passes full cpp_contracts.lifetime.schema.validate)
# ---------------------------------------------------------------------------

def wrap_lifetime_ir(functions, *, profile_id="c++23-dev", supporting=()):
    return {
        "schema_version": 6,
        "kind": "verification-ir",
        "semantics": "cpp-contracts.record-lifetime-cpp23.v6",
        "source_root": "/src",
        "source_revision": "0" * 40,
        "source_dirty": False,
        "toolchain": {"clang": "22.1.0", "flags": ["-std=c++23"]},
        "profile_definitions": {profile_id: {"flags": ["-std=c++23", "-O2"]}},
        "implementation": lifetime_impl(),
        "profiles": [
            {
                "id": profile_id,
                "status": "extracted",
                "input_fingerprint": "pf0",
                "functions": list(functions),
                "supporting_definitions": list(supporting),
            }
        ],
    }


def ir_func(
    fid,
    name,
    params,
    body,
    *,
    result_type=IR_U32,
    noexcept=False,
    dependencies=(),
    assumptions=(),
    closure_status="extracted",
    unsupported=(),
    source=None,
):
    return {
        "id": fid,
        "qualified_name": name,
        "source": source or span(0, 200),
        "observing_contexts": ["ctx0"],
        "extraction_status": "extracted" if body is not None else closure_status,
        "closure_status": closure_status,
        "source_fingerprint": "sf-" + name,
        "dependency_fingerprint": "df-" + name,
        "ir_fingerprint": "if-" + name,
        "parameters": list(params),
        "result_type": result_type,
        "noexcept": noexcept,
        "body": body,
        "dependencies": list(dependencies),
        "assumptions": list(assumptions),
        "unsupported": list(unsupported),
    }


def ir_param(pid, name, offset, type_=IR_U32):
    d = loc(offset)
    return {"id": pid, "name": name, "type": type_, "source": {"begin": d, "end": d}}


def ir_scope(nid, stmts, offset=100, *, cleanup=None):
    return {"id": nid, "op": "scope", "source": span(offset), "type": IR_VOID, "statements": list(stmts), "cleanup": LIFETIME_CLEANUP if cleanup is None else cleanup}


def ir_load(nid, var_id, type_=IR_U32, offset=10):
    return {
        "id": nid,
        "op": "load",
        "source": span(offset),
        "type": type_,
        "place": {"id": nid + "_p", "op": "variable", "source": span(offset), "type": type_, "variable": var_id},
        "requires": ["object-alive", "initialized"],
    }


def ir_lit(nid, value, type_=IR_U32, offset=10):
    return {"id": nid, "op": "literal", "source": span(offset), "type": type_, "value": value}


def ir_bin(nid, op, left, right, type_=IR_U32, offset=20):
    domain = (
        {"arithmetic": "machine", "type": type_, "overflow": "modulo-2^bits"}
        if op in {"+", "-", "*"}
        else {"arithmetic": "non-arithmetic", "type": IR_BOOL, "overflow": "not-applicable"}
    )
    evaluation = "short-circuit" if op in {"&&", "||"} else "pure-operands"
    return {
        "id": nid,
        "op": "binary",
        "source": span(offset),
        "type": type_,
        "operator": op,
        "left": left,
        "right": right,
        "domain": domain,
        "requires": [],
        "evaluation": evaluation,
    }


def ir_ret(nid, value=None, offset=35):
    return {"id": nid, "op": "return", "source": span(offset), "type": IR_VOID, "value": value}


def empty_contracts(fid, profile_id="c++23-dev", *, loop_invariants=()):
    contract = {
        "profile_id": profile_id,
        "target_id": fid,
        "status": "ready",
        "contract_fingerprint": "cf-" + fid[-8:],
        "models": [],
        "predicates": {
            "requires": [],
            "ensures": [],
            "throws": [{"op": "literal", "value": False}],
            "modifies": [{"op": "empty-footprint"}],
            "loop-invariant": list(loop_invariants),
            "ghost": [],
        },
    }
    return {"types": [], "contracts": [contract]}, contract


# ---------------------------------------------------------------------------
# 1. Representative Construct Lowering & Preservation Checks
# ---------------------------------------------------------------------------

class ConstructPreservationTests(unittest.TestCase):
    def test_scalar_control_flow_and_wrapping_arithmetic_correspondence(self):
        """Control flow (if/else, ?:, &&, ||, !) and 32/64-bit wrapping arithmetic."""
        px = ast_parm("x", 10, U32)
        py = ast_parm("y", 20, U32)
        # if (x < y && !(y == 0)) return (x + y) * (y - x); else return (x == y) ? x : (x - y);
        cond_ast = ast_bin(
            "&&",
            ast_bin("<", ast_ref(px), ast_ref(py), BOOL, offset=21),
            ast_un("!", ast_bin("==", ast_ref(py), ast_lit(0, U32), BOOL, offset=22), BOOL, offset=23),
            BOOL,
            offset=24,
        )
        then_ast = ast_ret(
            ast_bin(
                "*",
                ast_bin("+", ast_ref(px), ast_ref(py), U32, offset=25),
                ast_bin("-", ast_ref(py), ast_ref(px), U32, offset=26),
                U32,
                offset=27,
            )
        )
        else_ast = ast_ret(
            ast_cond(
                ast_bin("==", ast_ref(px), ast_ref(py), BOOL, offset=28),
                ast_ref(px),
                ast_bin("-", ast_ref(px), ast_ref(py), U32, offset=29),
                U32,
                offset=30,
            )
        )
        obs = ast_func_obs([ast_if(cond_ast, then_ast, else_ast)], parameters=[px, py], result_type=U32)
        fid = obs["target_id"]
        ir_fn = ir_func(
            fid,
            "ns::arith_branch",
            [ir_param("p0", "x", 10, IR_U32), ir_param("p1", "y", 20, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "if0",
                        "op": "if",
                        "source": span(45),
                        "condition": ir_bin(
                            "c0",
                            "&&",
                            ir_bin("c1", "<", ir_load("l0", "p0"), ir_load("l1", "p1"), IR_BOOL),
                            {
                                "id": "u0",
                                "op": "unary",
                                "source": span(23),
                                "type": IR_BOOL,
                                "operator": "!",
                                "operand": ir_bin("c2", "==", ir_load("l2", "p1"), ir_lit("k0", 0), IR_BOOL),
                                "requires": [],
                            },
                            IR_BOOL,
                        ),
                        "then": ir_ret(
                            "r0",
                            ir_bin(
                                "m0",
                                "*",
                                ir_bin("a0", "+", ir_load("l3", "p0"), ir_load("l4", "p1")),
                                ir_bin("d0", "-", ir_load("l5", "p1"), ir_load("l6", "p0")),
                            ),
                        ),
                        "else": ir_ret(
                            "r1",
                            {
                                "id": "q0",
                                "op": "conditional",
                                "source": span(30),
                                "type": IR_U32,
                                "condition": ir_bin("c3", "==", ir_load("l7", "p0"), ir_load("l8", "p1"), IR_BOOL),
                                "then": ir_load("l9", "p0"),
                                "else": ir_bin("d1", "-", ir_load("l10", "p0"), ir_load("l11", "p1")),
                            },
                        ),
                    }
                ],
                cleanup=SCALAR_CLEANUP,
            ),
        )
        ast_model = AstModel(obs)
        ast_term = ast_model.statement(ast_model.body)
        ir_term = Serialize(ir_fn).code(ir_fn["body"])
        # Test wrapping overflow boundaries (machine modulo 2^32 vs mathematical)
        for x, y in [(0, 0), (0, 1), (5, 10), (2**32 - 1, 5), (65536, 65536), (10, 2**32 - 1), (2**32 - 1, 2**32 - 1)]:
            ast_val = exec_ast_scalar(ast_term, [x, y])
            ir_val = exec_ir_scalar(ir_term, [x, y])
            self.assertEqual(ast_val, ir_val, f"mismatch for ({x}, {y})")
        # Confirm unsigned wrap behavior explicitly: (2^32 - 1) - 0 or 0 - 1 wraps modulo 2^32
        self.assertEqual(exec_ast_scalar(ast_term, [0, 2**32 - 1]), ((0 + 2**32 - 1) * (2**32 - 1)) % (2**32))

        # Confirm project generation succeeds and binds universal domain bounds
        with tempfile.TemporaryDirectory() as tmp:
            _, contract = empty_contracts(fid)
            proj = generate(obs, ir_fn, contract, Path(tmp) / "scalar-proj", Path(tmp) / "antt")
            lib_text = (proj / "src/Lib.antt").read_text()
            self.assertIn("p0 < 4294967296", lib_text)
            self.assertIn("p1 < 4294967296", lib_text)
            self.assertIn("execute source_ast", lib_text)
            self.assertIn("run verification_ir", lib_text)

    def test_stateful_short_circuit_skips_effectful_rhs(self):
        """Short-circuit && and || must not execute RHS side effect when LHS decides."""
        px = ast_parm("x", 10, U32)
        assign_rhs = ast_bin("=", ast_ref(px), ast_lit(99, U32), U32, offset=21)
        short_and = ast_bin("&&", ast_ref(px), assign_rhs, BOOL, offset=22)
        obs = ast_func_obs([short_and, ast_ret(ast_ref(px))], parameters=[px])
        model = AstState(obs)
        # x == 0 -> short-circuit skips assignment, returns 0
        st0 = exec_ast_state(model.program, [0])
        self.assertEqual((st0[0], st0[1]), (1, 0))
        # x == 1 -> evaluates RHS assignment, returns 99
        st1 = exec_ast_state(model.program, [1])
        self.assertEqual((st1[0], st1[1]), (1, 99))

    def test_heap_allocation_dereference_cleanup_and_allocation_failure_correspondence(self):
        """Heap new/delete with explicit allocation-failure choice corresponds to Lifetime Reify."""
        px = ast_parm("x", 10, U32)
        # unsigned* p = new unsigned(x + 1u); unsigned v = *p; delete p; return v;
        new_node = ast_new(ast_bin("+", ast_ref(px), ast_lit(1, U32), U32, offset=21), PTR_U32, offset=50)
        pvar = ast_var("p", 30, new_node, PTR_U32)
        vvar = ast_var("v", 40, ast_un("*", ast_ref(pvar, "VarDecl"), U32, offset=52), U32)
        del_node = ast_delete(ast_ref(pvar, "VarDecl"), offset=55)
        obs = ast_func_obs(
            [ast_decl_stmt(pvar), ast_decl_stmt(vvar), del_node, ast_ret(ast_ref(vvar, "VarDecl"))],
            parameters=[px],
        )
        fid = obs["target_id"]
        ir_fn = ir_func(
            fid,
            "ns::heap_roundtrip",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "d_p",
                        "op": "declare",
                        "source": pvar["source"],
                        "type": IR_VOID,
                        "variable": {"id": "v_p", "name": "p", "type": IR_PTR_U32, "source": pvar["source"]},
                        "initializer": {
                            "id": "alloc0",
                            "op": "allocate",
                            "source": new_node["source"],
                            "type": IR_PTR_U32,
                            "allocated_type": IR_U32,
                            "outcomes": ["normal", "exception"],
                            "allocation_kind": "scalar-new",
                            "initializer": ir_bin("add0", "+", ir_load("ld0", "p0"), ir_lit("k1", 1)),
                        },
                    },
                    {
                        "id": "d_v",
                        "op": "declare",
                        "source": vvar["source"],
                        "type": IR_VOID,
                        "variable": {"id": "v_v", "name": "v", "type": IR_U32, "source": vvar["source"]},
                        "initializer": {
                            "id": "ld_deref",
                            "op": "load",
                            "source": span(52),
                            "type": IR_U32,
                            "place": {
                                "id": "deref0",
                                "op": "deref",
                                "source": span(52),
                                "type": IR_U32,
                                "pointer": ir_load("ld_p1", "v_p", IR_PTR_U32, offset=30),
                                "requires": ["non-null", "live-storage"],
                            },
                            "requires": ["object-alive", "initialized"],
                        },
                    },
                    {
                        "id": "ev_del",
                        "op": "evaluate",
                        "source": del_node["source"],
                        "type": IR_VOID,
                        "expression": {
                            "id": "del0",
                            "op": "deallocate",
                            "source": del_node["source"],
                            "type": IR_VOID,
                            "pointer": ir_load("ld_p2", "v_p", IR_PTR_U32, offset=30),
                            "requires": ["null-or-live-heap-allocation"],
                            "allocation_kind": "scalar-new",
                        },
                    },
                    ir_ret("ret0", ir_load("ld_v", "v_v", IR_U32, offset=40)),
                ],
            ),
        )
        ir_report = wrap_lifetime_ir([ir_fn])
        contracts_report, _ = empty_contracts(fid)

        source = AstState(obs)
        target = Reify(ir_report, "c++23-dev", fid, contracts_report)
        pairs = related_objects(source, target)
        input_map = related_inputs(source, target)

        self.assertTrue(any(p["kind"] == "allocation" for p in pairs))
        self.assertTrue(all(p["ast"] != p["ir"] for p in pairs))
        self.assertEqual([i["kind"] for i in source.inputs], ["source-parameter", "allocation-failure"])

        # Both allocation success (choice=0) and arbitrary failure (choice=1, 7) must correspond
        for x in (0, 42, 2**32 - 1):
            for alloc_fail in (0, 1, 7):
                ir_inputs = [x, alloc_fail]
                ast_inputs = [ir_inputs[idx] for idx in input_map]
                ast_st = exec_ast_state(source.program, ast_inputs)
                ir_st = exec_ir_state(target.program, ir_inputs)
                ok, msg = states_correspond(source, target, pairs, ast_st, ir_st)
                self.assertTrue(ok, f"x={x}, fail={alloc_fail}: {msg}")
                if alloc_fail == 0:
                    self.assertEqual((ast_st[0], ast_st[1]), (1, (x + 1) % 2**32))
                else:
                    self.assertEqual(ast_st[0], 2)  # std::bad_alloc exception

    def test_exception_throw_catch_noexcept_and_unwind_correspondence(self):
        """Throw, typed catch, catch-all, noexcept termination, and exception-storage-failure."""
        px = ast_parm("x", 10, U32)
        evar = {
            "kind": "VarDecl",
            "source": span(72),
            "type": U32,
            "tokens": ["unsigned", "e"],
            "children": [],
            "storage_class": 0,
            "tls_kind": 0,
            "declaration": loc(72),
            "declaration_kind": "VarDecl",
            "declaration_usr": "c:@catch@e",
            "declaration_name": "e",
        }
        # try { if (x == 0) throw 7u; return x; } catch (unsigned e) { return e + 1u; }
        try_stmt = ast_try(
            ast_compound([
                ast_if(ast_bin("==", ast_ref(px), ast_lit(0, U32), BOOL), ast_throw(ast_lit(7, U32), offset=60)),
                ast_ret(ast_ref(px)),
            ]),
            [ast_catch(ast_compound([ast_ret(ast_bin("+", ast_ref(evar, "VarDecl"), ast_lit(1, U32), U32))]), evar)],
        )
        obs = ast_func_obs([try_stmt], parameters=[px])
        fid = obs["target_id"]
        ir_fn = ir_func(
            fid,
            "ns::try_catch",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "try0",
                        "op": "try",
                        "source": span(65),
                        "type": IR_VOID,
                        "body": ir_scope(
                            "s1",
                            [
                                {
                                    "id": "if0",
                                    "op": "if",
                                    "source": span(45),
                                    "type": IR_VOID,
                                    "condition": ir_bin("eq0", "==", ir_load("ld0", "p0"), ir_lit("k0", 0), IR_BOOL),
                                    "then": {
                                        "id": "ev_thr",
                                        "op": "evaluate",
                                        "source": span(60),
                                        "type": IR_VOID,
                                        "expression": {
                                            "id": "thr0",
                                            "op": "throw",
                                            "source": span(60),
                                            "type": IR_VOID,
                                            "value": ir_lit("k7", 7),
                                            "exception_type": IR_U32,
                                            "outcomes": ["exception", "terminate"],
                                            "lifetime": {
                                                "begin": "after-payload-evaluation",
                                                "end": "after-last-handler",
                                                "representation": "scalar-payload",
                                            },
                                        },
                                    },
                                    "else": None,
                                },
                                ir_ret("r0", ir_load("ld1", "p0")),
                            ],
                        ),
                        "handlers": [
                            {
                                "id": "catch0",
                                "op": "catch",
                                "source": span(70),
                                "type": IR_VOID,
                                "exception_type": IR_U32,
                                "variable": {"id": "v_e", "name": "e", "type": IR_U32, "source": span(72)},
                                "body": ir_scope("s2", [ir_ret("r1", ir_bin("add_e", "+", ir_load("ld_e", "v_e"), ir_lit("k1", 1)))]),
                            }
                        ],
                    }
                ],
            ),
        )
        ir_report = wrap_lifetime_ir([ir_fn])
        contracts_report, _ = empty_contracts(fid)
        source = AstState(obs)
        target = Reify(ir_report, "c++23-dev", fid, contracts_report)
        pairs = related_objects(source, target)
        input_map = related_inputs(source, target)

        for x in (0, 5):
            for ex_storage_fail in (0, 1, 3):
                ir_inputs = [x, ex_storage_fail]
                ast_inputs = [ir_inputs[idx] for idx in input_map]
                ast_st = exec_ast_state(source.program, ast_inputs)
                ir_st = exec_ir_state(target.program, ir_inputs)
                ok, msg = states_correspond(source, target, pairs, ast_st, ir_st)
                self.assertTrue(ok, f"x={x}, fail={ex_storage_fail}: {msg}")
                if x == 0 and ex_storage_fail == 0:
                    self.assertEqual((ast_st[0], ast_st[1]), (1, 8))  # caught 7, returned 8
                elif x == 0 and ex_storage_fail > 0:
                    self.assertEqual(ast_st[0], 3)  # exception storage failure -> terminate
                else:
                    self.assertEqual((ast_st[0], ast_st[1]), (1, 5))

        # Noexcept function converts escaping exception (outcome 2) into termination (outcome 3)
        noexcept_obs = ast_func_obs([ast_throw(ast_lit(3, U32), offset=60)], parameters=[px], noexcept=True)
        noexcept_model = AstState(noexcept_obs)
        st_noexcept = exec_ast_state(noexcept_model.program, [0, 0])
        self.assertEqual(st_noexcept[0], 3)

    def test_loop_bounded_unrolling_and_unbounded_trace_obligations(self):
        """AstLoop + loop_generate produce invariant, no-cutoff, and unbounded Trace obligations."""
        px = ast_parm("x", 10, U32)
        # while (x < 2u) { x = x + 1u; } return x;
        loop_cond = ast_bin("<", ast_ref(px), ast_lit(2, U32), BOOL, offset=81)
        loop_body = ast_compound([ast_bin("=", ast_ref(px), ast_bin("+", ast_ref(px), ast_lit(1, U32), U32, offset=83), U32, offset=82)])
        while_node = ast_while(loop_cond, loop_body, offset=80, line=5, col=5)
        obs = ast_func_obs([while_node, ast_ret(ast_ref(px))], parameters=[px], definitions={}, records={})
        obs["definitions"] = {obs["target_id"]: {k: v for k, v in obs.items() if k not in {"definitions", "records", "parsed_buffers"}}}
        fid = obs["target_id"]
        invariants = [
            {
                "op": "<=",
                "left": {"op": "symbol", "name": "x"},
                "right": {"op": "literal", "value": 2},
                "loop_source": {"file": "unit.cc", "line": 5, "column": 5},
            }
        ]
        ir_fn = ir_func(
            fid,
            "ns::loop_inc",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "w0",
                        "op": "while",
                        "source": while_node["source"],
                        "type": IR_VOID,
                        "condition": ir_bin("lt0", "<", ir_load("ld0", "p0"), ir_lit("k2", 2), IR_BOOL),
                        "body": ir_scope(
                            "s1",
                            [
                                {
                                    "id": "ev0",
                                    "op": "evaluate",
                                    "source": span(82),
                                    "type": IR_VOID,
                                    "expression": {
                                        "id": "asgn0",
                                        "op": "assign",
                                        "source": span(82),
                                        "type": IR_U32,
                                        "operator": "=",
                                        "domain": {"arithmetic": "non-arithmetic", "type": IR_U32, "overflow": "not-applicable"},
                                        "evaluation": "right-before-left",
                                        "place": {"id": "vp0", "op": "variable", "source": span(10), "type": IR_U32, "variable": "p0"},
                                        "value": ir_bin("add0", "+", ir_load("ld1", "p0"), ir_lit("k1", 1)),
                                        "requires": ["object-alive"],
                                    },
                                }
                            ],
                        ),
                    },
                    ir_ret("r0", ir_load("ld2", "p0")),
                ],
            ),
        )
        ir_report = wrap_lifetime_ir([ir_fn])
        contracts_report, _ = empty_contracts(fid, loop_invariants=invariants)

        source = AstLoop(obs, bound=2, invariants=invariants)
        target = Reify(
            ir_report,
            "c++23-dev",
            fid,
            contracts_report,
            context={"loop_bounds": {"w0": 2}, "loop_invariants": invariants},
        )
        pairs = related_objects(source, target)
        mapping = related_inputs(source, target)

        text, names = loop_declarations(source, target, pairs, mapping, namespace="preservation")
        self.assertEqual(
            names,
            (
                "entry_relation",
                "result_relation",
                "invariant_entry",
                "source_no_cutoff",
                "target_no_cutoff",
                "invariant_backedge",
                "source_trace",
                "target_trace",
            ),
        )
        self.assertIn("(inputs memory : ℕ → ℕ)", text)
        self.assertIn("source_adequate 2", text)
        self.assertIn("unroll_adequate 2", text)

        # Evaluate AST and IR loops across x = 0, 1, 2, 5 (all terminate within bound=2 without cutoff 7)
        for x in (0, 1, 2, 5):
            ast_st = exec_ast_state(source.program, [x])
            ir_st = exec_ir_state(target.program, [x])
            if x <= 2:
                ok, msg = states_correspond(source, target, pairs, ast_st, ir_st)
                self.assertTrue(ok, f"x={x}: {msg}")
                self.assertNotEqual(ast_st[0], 7)
                self.assertEqual((ast_st[0], ast_st[1]), (1, 2))
            else:
                # For x=5, IR invariant assertion x <= 2 fails (outcome 5) while AST exits loop cleanly -> invariant catches it!
                self.assertEqual(ir_st[0], 5)

        # Insufficient bound=1 on x=0 hits cutoff outcome 7!
        too_small = AstLoop(obs, bound=1, invariants=invariants)
        self.assertEqual(exec_ast_state(too_small.program, [0])[0], 7)

        # Unsupported loop shapes are rejected
        with self.assertRaisesRegex(Unsupported, "invariant"):
            AstLoop(obs, bound=2, invariants=[])
        bad_loc_inv = [{**invariants[0], "loop_source": {"file": "unit.cc", "line": 99, "column": 1}}]
        with self.assertRaisesRegex(Unsupported, "location"):
            AstLoop(obs, bound=2, invariants=bad_loc_inv)
        with self.assertRaisesRegex(Unsupported, "bound"):
            AstLoop(obs, bound=9, invariants=invariants)

    def test_records_raii_construction_destruction_and_nested_unwind(self):
        """AstRecords captures explicit RAII lifecycle phases, FieldDecl order, and destructor unwinding."""
        rec_id = "record:Box"
        ctor_id = "clang:" + "2" * 64
        dtor_id = "clang:" + "3" * 64
        root_id = "clang:" + "4" * 64
        rec_type = {"clang_kind": 105, "spelling": "Box", "bytes": None, "volatile": False, "record": {"id": rec_id, "usr": "c:@S@Box", "cpp": "Box"}}
        field_decl = {
            "kind": "FieldDecl",
            "source": span(200),
            "type": U32,
            "tokens": ["unsigned", "val"],
            "children": [ast_lit(0, U32)],
            "bit_field": False,
            "declaration": loc(200),
            "declaration_kind": "FieldDecl",
            "declaration_usr": "c:@S@Box@FI@val",
            "declaration_name": "val",
        }
        rec_def = {
            "id": rec_id,
            "usr": "c:@S@Box",
            "cpp": "Box",
            "kind": "StructDecl",
            "source": span(190, 260),
            "fields": [field_decl],
            "members": [
                {"target_id": ctor_id, "kind": "CXXConstructor", "source": span(210), "virtual": False, "defaulted": False, "deleted": False},
                {"target_id": dtor_id, "kind": "CXXDestructor", "source": span(230), "virtual": False, "defaulted": False, "deleted": False},
            ],
            "other_declarations": [],
        }
        px_ctor = ast_parm("v", 212, U32)
        member_ref = {
            "kind": "MemberRef",
            "source": span(214),
            "type": U32,
            "tokens": ["val"],
            "children": [],
            "declaration": loc(200),
            "declaration_kind": "FieldDecl",
            "declaration_usr": "c:@S@Box@FI@val",
            "declaration_name": "val",
        }
        ctor_obs = ast_func_obs(
            [],
            target_id=ctor_id,
            parameters=[px_ctor],
            result_type=VOID,
            record_owner=rec_id,
            tree_kind="CXXConstructor",
            extras=[member_ref, ast_ref(px_ctor)],
        )
        dtor_obs = ast_func_obs(
            [],
            target_id=dtor_id,
            parameters=[],
            result_type=VOID,
            record_owner=rec_id,
            tree_kind="CXXDestructor",
        )
        px = ast_parm("x", 10, U32)
        ctor_call = {
            "kind": "CallExpr",
            "source": span(300),
            "type": rec_type,
            "tokens": ["Box"],
            "children": [],
            "callee_kind": "CXXConstructor",
            "callee": ctor_id,
            "arguments": [ast_ref(px)],
        }
        box_var = ast_var("b", 300, ctor_call, rec_type)
        read_field = {
            "kind": "MemberRefExpr",
            "source": span(310),
            "type": U32,
            "tokens": ["b", ".", "val"],
            "children": [ast_ref(box_var, "VarDecl")],
            "declaration": loc(200),
            "declaration_kind": "FieldDecl",
            "declaration_usr": "c:@S@Box@FI@val",
            "declaration_name": "val",
        }
        root_obs = ast_func_obs(
            [ast_decl_stmt(box_var), ast_ret(read_field)],
            target_id=root_id,
            parameters=[px],
            result_type=U32,
        )
        defs = {
            root_id: {k: v for k, v in root_obs.items() if k != "parsed_buffers"},
            ctor_id: {k: v for k, v in ctor_obs.items() if k != "parsed_buffers"},
            dtor_id: {k: v for k, v in dtor_obs.items() if k != "parsed_buffers"},
        }
        root_obs["definitions"] = defs
        root_obs["records"] = {rec_id: rec_def}

        model = AstRecords(root_obs)
        rec_obj = next(o for o in model.objects if o["kind"] == "record")
        st = exec_ast_state(model.program, [77])
        self.assertEqual((st[0], st[1]), (1, 77))
        # Record completed and then destroyed at scope exit (phase == dead == 14, storage == 0)
        self.assertEqual(st[rec_obj["address"]], AstRecords.dead)
        self.assertEqual(st[rec_obj["address"] + 1], 0)
        self.assertEqual(st[rec_obj["address"] + 2], 1)
        self.assertEqual(st[rec_obj["address"] + 3], 0)

        # Double-exception termination: throwing inside destructor while unwinding -> outcome 3
        throwing_dtor = ast_func_obs(
            [ast_throw(ast_lit(9, U32), offset=235)],
            target_id=dtor_id,
            parameters=[],
            result_type=VOID,
            record_owner=rec_id,
            tree_kind="CXXDestructor",
        )
        dbl_obs = ast_func_obs(
            [ast_decl_stmt(box_var), ast_throw(ast_lit(5, U32), offset=320)],
            target_id=root_id,
            parameters=[px],
            result_type=U32,
        )
        dbl_obs["definitions"] = {
            root_id: {k: v for k, v in dbl_obs.items() if k != "parsed_buffers"},
            ctor_id: defs[ctor_id],
            dtor_id: {k: v for k, v in throwing_dtor.items() if k != "parsed_buffers"},
        }
        dbl_obs["records"] = {rec_id: rec_def}
        dbl_model = AstRecords(dbl_obs)
        st_dbl = exec_ast_state(dbl_model.program, [77, 0, 0])
        self.assertEqual(st_dbl[0], 3)  # double exception during unwind -> std::terminate

    def test_finite_internal_call_closure_and_catch_all_and_64bit_narrowing(self):
        """AstClosure internal calls + 64-to-32 narrowing + catch-all correspond to IR."""
        # 1. 64-bit wrapping arithmetic narrowed to 32-bit unsigned
        px64 = ast_parm("x", 10, U64)
        narrow_ast = ast_cast(ast_bin("+", ast_ref(px64), ast_lit(5, U64), U64, offset=20), U32, offset=22)
        obs64 = ast_func_obs([ast_ret(narrow_ast, U32)], parameters=[px64], result_type=U32)
        ir64 = ir_func(
            obs64["target_id"],
            "ns::narrow64",
            [ir_param("p0", "x", 10, IR_U64)],
            ir_scope(
                "s0",
                [
                    ir_ret(
                        "r0",
                        {
                            "id": "cv0",
                            "op": "convert",
                            "source": span(22),
                            "type": IR_U32,
                            "rule": "congruent-modulo-destination-width",
                            "value": ir_bin("add64", "+", ir_load("ld0", "p0", IR_U64), ir_lit("k5", 5, IR_U64), IR_U64),
                        },
                    )
                ],
                cleanup=SCALAR_CLEANUP,
            ),
            result_type=IR_U32,
        )
        ast_s = AstModel(obs64).statement(AstModel(obs64).body)
        ir_s = Serialize(ir64).code(ir64["body"])
        for x in (0, 2**32 - 3, 2**64 - 1):
            self.assertEqual(exec_ast_scalar(ast_s, [x]), exec_ir_scalar(ir_s, [x]))
            self.assertEqual(exec_ast_scalar(ast_s, [x]), ((x + 5) % 2**64) % 2**32)

        # 2. Finite internal call via AstClosure & closure_objects
        callee_id = "clang:" + "5" * 64
        caller_id = "clang:" + "6" * 64
        pc = ast_parm("a", 50, U32)
        callee_obs = ast_func_obs(
            [ast_ret(ast_bin("+", ast_ref(pc), ast_lit(3, U32), U32, offset=52))],
            target_id=callee_id,
            parameters=[pc],
            result_type=U32,
        )
        pr = ast_parm("x", 10, U32)
        call_node = {
            "kind": "CallExpr",
            "source": span(60),
            "type": U32,
            "tokens": ["helper"],
            "children": [],
            "callee_kind": "FunctionDecl",
            "callee": callee_id,
            "arguments": [ast_ref(pr)],
        }
        caller_obs = ast_func_obs([ast_ret(call_node)], target_id=caller_id, parameters=[pr], result_type=U32)
        caller_obs["definitions"] = {
            caller_id: {k: v for k, v in caller_obs.items() if k != "parsed_buffers"},
            callee_id: {k: v for k, v in callee_obs.items() if k != "parsed_buffers"},
        }
        ir_callee = ir_func(
            callee_id,
            "ns::helper",
            [ir_param("cp0", "a", 50, IR_U32)],
            ir_scope("cs0", [ir_ret("cr0", ir_bin("ca0", "+", ir_load("cl0", "cp0"), ir_lit("ck3", 3)))]),
        )
        ir_caller = ir_func(
            caller_id,
            "ns::caller",
            [ir_param("rp0", "x", 10, IR_U32)],
            ir_scope(
                "rs0",
                [
                    ir_ret(
                        "rr0",
                        {
                            "id": "call0",
                            "op": "call",
                            "source": span(60),
                            "type": IR_U32,
                            "target": callee_id,
                            "arguments": [ir_load("rl0", "rp0")],
                            "outcomes": ["normal"],
                            "evaluation": "pure-arguments",
                        },
                    )
                ],
            ),
            dependencies=[{"target": callee_id, "kind": "internal"}],
        )
        src_closure = AstClosure(caller_obs)
        tgt_closure = Reify(wrap_lifetime_ir([ir_caller, ir_callee]), "c++23-dev", caller_id, empty_contracts(caller_id)[0])
        pairs = closure_objects(src_closure, tgt_closure)
        self.assertEqual(len(pairs), 2)
        for x in (0, 10, 2**32 - 1):
            ok, msg = states_correspond(src_closure, tgt_closure, pairs, exec_ast_state(src_closure.program, [x]), exec_ir_state(tgt_closure.program, [x]))
            self.assertTrue(ok, f"x={x}: {msg}")

        # 3. Catch-all (...) catches arbitrary scalar throw
        px = ast_parm("x", 10, U32)
        ca_obs = ast_func_obs(
            [ast_try(ast_compound([ast_throw(ast_ref(px), offset=60)]), [ast_catch(ast_compound([ast_ret(ast_lit(99, U32))]))])],
            parameters=[px],
        )
        ca_model = AstState(ca_obs)
        st_ca = exec_ast_state(ca_model.program, [123, 0])
        self.assertEqual((st_ca[0], st_ca[1]), (1, 99))


# ---------------------------------------------------------------------------
# 2. Negative / Mutated Translation Fixtures
# ---------------------------------------------------------------------------

class NegativeTranslationTests(unittest.TestCase):
    def test_corrupted_scalar_operator_width_and_swapped_branch_fail_correspondence(self):
        px = ast_parm("x", 10, U32)
        py = ast_parm("y", 20, U32)
        obs = ast_func_obs(
            [
                ast_if(
                    ast_bin("<", ast_ref(px), ast_ref(py), BOOL),
                    ast_ret(ast_bin("+", ast_ref(px), ast_ref(py), U32)),
                    ast_ret(ast_bin("-", ast_ref(px), ast_ref(py), U32)),
                )
            ],
            parameters=[px, py],
            result_type=U32,
        )
        base_ir = ir_func(
            obs["target_id"],
            "ns::f",
            [ir_param("p0", "x", 10, IR_U32), ir_param("p1", "y", 20, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "if0",
                        "op": "if",
                        "source": span(45),
                        "condition": ir_bin("c0", "<", ir_load("l0", "p0"), ir_load("l1", "p1"), IR_BOOL),
                        "then": ir_ret("r0", ir_bin("a0", "+", ir_load("l2", "p0"), ir_load("l3", "p1"))),
                        "else": ir_ret("r1", ir_bin("d0", "-", ir_load("l4", "p0"), ir_load("l5", "p1"))),
                    }
                ],
                cleanup=SCALAR_CLEANUP,
            ),
        )
        ast_term = AstModel(obs).statement(AstModel(obs).body)

        # Mutation 1: corrupted operator (+ -> *)
        m_op = copy.deepcopy(base_ir)
        m_op["body"]["statements"][0]["then"]["value"]["operator"] = "*"
        self.assertNotEqual(exec_ast_scalar(ast_term, [2, 5]), exec_ir_scalar(Serialize(m_op).code(m_op["body"]), [2, 5]))

        # Mutation 2: swapped branches (then <-> else)
        m_branch = copy.deepcopy(base_ir)
        if_node = m_branch["body"]["statements"][0]
        if_node["then"], if_node["else"] = if_node["else"], if_node["then"]
        self.assertNotEqual(exec_ast_scalar(ast_term, [2, 5]), exec_ir_scalar(Serialize(m_branch).code(m_branch["body"]), [2, 5]))

        # Mutation 3: wrong width (32-bit -> 64-bit) rejected immediately by generate()
        m_width = copy.deepcopy(base_ir)
        m_width["result_type"] = IR_U64
        _, contract = empty_contracts(obs["target_id"])
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, "result machine type"):
            generate(obs, m_width, contract, Path(tmp) / "bad-width", Path(tmp))

    def test_dropped_heap_delete_and_wrong_exception_handler_fail_state_correspondence(self):
        px = ast_parm("x", 10, U32)
        new_node = ast_new(ast_ref(px), PTR_U32, offset=50)
        pvar = ast_var("p", 30, new_node, PTR_U32)
        del_node = ast_delete(ast_ref(pvar, "VarDecl"), offset=55)
        obs = ast_func_obs([ast_decl_stmt(pvar), del_node, ast_ret(ast_ref(px))], parameters=[px])
        fid = obs["target_id"]
        # IR drops the deallocate (leaks heap allocation)!
        ir_fn_leaked = ir_func(
            fid,
            "ns::leaked",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "d_p",
                        "op": "declare",
                        "source": pvar["source"],
                        "type": IR_VOID,
                        "variable": {"id": "v_p", "name": "p", "type": IR_PTR_U32, "source": pvar["source"]},
                        "initializer": {
                            "id": "alloc0",
                            "op": "allocate",
                            "source": new_node["source"],
                            "type": IR_PTR_U32,
                            "allocated_type": IR_U32,
                            "outcomes": ["normal", "exception"],
                            "allocation_kind": "scalar-new",
                            "initializer": ir_load("ld0", "p0"),
                        },
                    },
                    ir_ret("ret0", ir_load("ld1", "p0")),
                ],
            ),
        )
        ir_report = wrap_lifetime_ir([ir_fn_leaked])
        contracts_report, _ = empty_contracts(fid)
        source = AstState(obs)
        target = Reify(ir_report, "c++23-dev", fid, contracts_report)
        pairs = related_objects(source, target)
        input_map = related_inputs(source, target)

        ast_st = exec_ast_state(source.program, [42, 0])
        ir_st = exec_ir_state(target.program, [42, 0])
        ok, msg = states_correspond(source, target, pairs, ast_st, ir_st)
        self.assertFalse(ok)
        self.assertIn("allocation", msg)

        # Wrong exception path: IR drops noexcept (outcome 2 instead of 3)
        thr_obs = ast_func_obs([ast_throw(ast_lit(11, U32), offset=60)], parameters=[px], noexcept=True)
        ir_fn_wrong_noexcept = ir_func(
            thr_obs["target_id"],
            "ns::wrong_noexcept",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "ev0",
                        "op": "evaluate",
                        "source": span(60),
                        "type": IR_VOID,
                        "expression": {
                            "id": "t0",
                            "op": "throw",
                            "source": span(60),
                            "type": IR_VOID,
                            "value": ir_lit("k11", 11),
                            "exception_type": IR_U32,
                            "outcomes": ["exception", "terminate"],
                            "lifetime": {
                                "begin": "after-payload-evaluation",
                                "end": "after-last-handler",
                                "representation": "scalar-payload",
                            },
                        },
                    }
                ],
            ),
            noexcept=False,  # Deliberate translation bug!
        )
        src_t = AstState(thr_obs)
        tgt_t = Reify(wrap_lifetime_ir([ir_fn_wrong_noexcept]), "c++23-dev", thr_obs["target_id"], empty_contracts(thr_obs["target_id"])[0])
        pairs_t = related_objects(src_t, tgt_t)
        ok_t, msg_t = states_correspond(src_t, tgt_t, pairs_t, exec_ast_state(src_t.program, [0, 0]), exec_ir_state(tgt_t.program, [0, 0]))
        self.assertFalse(ok_t)
        self.assertIn("outcome mismatch", msg_t)

    def test_structural_object_input_parameter_and_encoding_mismatches_rejected(self):
        px = ast_parm("x", 10, U32)
        obs = ast_func_obs([ast_ret(ast_ref(px))], parameters=[px])
        fid = obs["target_id"]
        # Mismatched parameter source location in IR -> related_objects rejects
        ir_bad_param_src = ir_func(
            fid,
            "ns::bad_param",
            [ir_param("p0", "x", 999, IR_U32)],  # Wrong offset!
            ir_scope("s0", [ir_ret("r0", ir_load("l0", "p0"))]),
        )
        src = AstState(obs)
        tgt = Reify(wrap_lifetime_ir([ir_bad_param_src]), "c++23-dev", fid, empty_contracts(fid)[0])
        with self.assertRaisesRegex(Unsupported, "parameter declaration"):
            related_objects(src, tgt)

        # Missing environmental choice in IR -> related_inputs rejects
        new_node = ast_new(ast_ref(px), PTR_U32, offset=50)
        pvar = ast_var("p", 30, new_node, PTR_U32)
        obs_alloc = ast_func_obs([ast_decl_stmt(pvar), ast_ret(ast_ref(px))], parameters=[px])
        src_alloc = AstState(obs_alloc)
        with self.assertRaisesRegex(Unsupported, "environmental choice"):
            related_inputs(src_alloc, tgt)

        # Recursive call rejected by AstClosure
        rec_call = {
            "kind": "CallExpr",
            "source": span(55),
            "type": U32,
            "tokens": ["self"],
            "children": [],
            "callee_kind": "FunctionDecl",
            "callee": fid,
            "arguments": [ast_ref(px)],
        }
        rec_obs = ast_func_obs([ast_ret(rec_call)], target_id=fid, parameters=[px])
        rec_obs["definitions"] = {fid: {k: v for k, v in rec_obs.items() if k != "parsed_buffers"}}
        with self.assertRaisesRegex(Unsupported, "recursive"):
            AstClosure(rec_obs)

        # Non-void fallthrough rejected by AstState
        fallthrough_obs = ast_func_obs([ast_if(ast_ref(px), ast_ret(ast_lit(1)))], parameters=[px])
        with self.assertRaisesRegex(Unsupported, "fall through"):
            AstState(fallthrough_obs)

    def test_altered_exception_handler_mutated_loop_body_and_stale_encoding_rejected(self):
        # 1. Altered exception handler: AST catches & returns 42, IR handler returns 99
        px = ast_parm("x", 10, U32)
        try_obs = ast_func_obs(
            [ast_try(ast_compound([ast_throw(ast_lit(7, U32), offset=60)]), [ast_catch(ast_compound([ast_ret(ast_lit(42, U32))]))])],
            parameters=[px],
        )
        fid = try_obs["target_id"]
        ir_wrong_handler = ir_func(
            fid,
            "ns::wrong_handler",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "try0",
                        "op": "try",
                        "source": span(65),
                        "type": IR_VOID,
                        "body": ir_scope(
                            "s1",
                            [
                                {
                                    "id": "ev0",
                                    "op": "evaluate",
                                    "source": span(60),
                                    "type": IR_VOID,
                                    "expression": {
                                        "id": "t0",
                                        "op": "throw",
                                        "source": span(60),
                                        "type": IR_VOID,
                                        "value": ir_lit("k7", 7),
                                        "exception_type": IR_U32,
                                        "outcomes": ["exception", "terminate"],
                                        "lifetime": {
                                            "begin": "after-payload-evaluation",
                                            "end": "after-last-handler",
                                            "representation": "scalar-payload",
                                        },
                                    },
                                }
                            ],
                        ),
                        "handlers": [
                            {
                                "id": "catch0",
                                "op": "catch",
                                "source": span(70),
                                "type": IR_VOID,
                                "exception_type": None,
                                "variable": None,
                                "body": ir_scope("s2", [ir_ret("r1", ir_lit("k99", 99))]),
                            }
                        ],
                    }
                ],
            ),
        )
        src_h = AstState(try_obs)
        tgt_h = Reify(wrap_lifetime_ir([ir_wrong_handler]), "c++23-dev", fid, empty_contracts(fid)[0])
        pairs_h = related_objects(src_h, tgt_h)
        ok_h, msg_h = states_correspond(src_h, tgt_h, pairs_h, exec_ast_state(src_h.program, [0, 0]), exec_ir_state(tgt_h.program, [0, 0]))
        self.assertFalse(ok_h)
        self.assertIn("payload mismatch", msg_h)

        # 2. Mutated loop body (AST increments by 1, IR increments by 2 -> final value disagrees)
        loop_cond = ast_bin("<", ast_ref(px), ast_lit(2, U32), BOOL, offset=81)
        loop_body = ast_compound([ast_bin("=", ast_ref(px), ast_bin("+", ast_ref(px), ast_lit(1, U32), U32, offset=83), U32, offset=82)])
        while_node = ast_while(loop_cond, loop_body, offset=80, line=5, col=5)
        loop_obs = ast_func_obs([while_node, ast_ret(ast_ref(px))], parameters=[px], definitions={}, records={})
        loop_obs["definitions"] = {fid: {k: v for k, v in loop_obs.items() if k not in {"definitions", "records", "parsed_buffers"}}}
        invariants = [{"op": "<=", "left": {"op": "symbol", "name": "x"}, "right": {"op": "literal", "value": 2},
                       "loop_source": {"file": "unit.cc", "line": 5, "column": 5}}]
        ir_wrong_loop = ir_func(
            fid,
            "ns::wrong_loop",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope(
                "s0",
                [
                    {
                        "id": "w0",
                        "op": "while",
                        "source": while_node["source"],
                        "type": IR_VOID,
                        "condition": ir_bin("lt0", "<", ir_load("ld0", "p0"), ir_lit("k2", 2), IR_BOOL),
                        "body": ir_scope(
                            "s1",
                            [
                                {
                                    "id": "ev0",
                                    "op": "evaluate",
                                    "source": span(82),
                                    "type": IR_VOID,
                                    "expression": {
                                        "id": "asgn0",
                                        "op": "assign",
                                        "source": span(82),
                                        "type": IR_U32,
                                        "operator": "=",
                                        "domain": {"arithmetic": "non-arithmetic", "type": IR_U32, "overflow": "not-applicable"},
                                        "evaluation": "right-before-left",
                                        "place": {"id": "vp0", "op": "variable", "source": span(10), "type": IR_U32, "variable": "p0"},
                                        "value": ir_bin("add0", "+", ir_load("ld1", "p0"), ir_lit("k3", 3)),  # Bug: +3 instead of +1!
                                        "requires": ["object-alive"],
                                    },
                                }
                            ],
                        ),
                    },
                    ir_ret("r0", ir_load("ld2", "p0")),
                ],
            ),
        )
        src_l = AstLoop(loop_obs, bound=2, invariants=invariants)
        tgt_l = Reify(wrap_lifetime_ir([ir_wrong_loop]), "c++23-dev", fid, empty_contracts(fid, loop_invariants=invariants)[0],
                      context={"loop_bounds": {"w0": 2}, "loop_invariants": invariants})
        pairs_l = related_objects(src_l, tgt_l)
        ok_l, _ = states_correspond(src_l, tgt_l, pairs_l, exec_ast_state(src_l.program, [0]), exec_ir_state(tgt_l.program, [0]))
        self.assertFalse(ok_l)

        # 3. Stale encoding.json rejected by StateCorrespondenceStrategy
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "specification/inputs").mkdir(parents=True)
            (root / "specification/inputs/encoding.json").write_text(json.dumps({"program": ["skip"], "inputs": []}))
            ir_ok = ir_func(fid, "ns::id", [ir_param("p0", "x", 10, IR_U32)], ir_scope("s0", [ir_ret("r0", ir_load("l0", "p0"))]))
            ir_rep = wrap_lifetime_ir([ir_ok])
            c_rep, c = empty_contracts(fid)
            obs_ok = ast_func_obs([ast_ret(ast_ref(px))], target_id=fid, parameters=[px])
            fake_ast = {
                "profiles": [{"id": "c++23-dev", "status": "inventoried", "observations": [obs_ok]}],
                "inventory": {"profiles": [{"id": "c++23-dev", "input_fingerprint": "pf0", "functions": [ir_ok]}]},
            }
            strat = StateCorrespondenceStrategy(root, root / "db.json", root / "p.json", root / "lock.json")
            with patch("cpp_contracts.preservation.strategy._capture", return_value=fake_ast):
                with self.assertRaisesRegex(BackendUnsupported, "shared public source encoding"):
                    strat._append(object(), ir_rep, "c++23-dev", fid, c, c_rep, root, root, root)


# ---------------------------------------------------------------------------
# 3. Evidence Summary, Construct Coverage & Unsupported/Assumption Propagation
# ---------------------------------------------------------------------------

class FakeAnTTTools:
    """Deterministic in-memory checker double writing real logs & snapshots."""

    def __init__(self, root: Path, revision="rev-pinned-antt", status_by_target=None):
        self.antt_root = root / "antt-root"
        (self.antt_root / "lib/native").mkdir(parents=True, exist_ok=True)
        self.antt = root / "fake-antt"
        self.antt_core = root / "fake-antt-core"
        self.antt.write_text("antt-bin\n")
        self.antt_core.write_text("antt-core-bin\n")
        self.revision = revision
        self.status_by_target = dict(status_by_target or {})

    def identity(self, lock):
        return {
            "revision": self.revision,
            "library": {},
            "binaries": {
                "antt": {"file": str(self.antt), "sha256": file_hash(self.antt)},
                "antt_core": {"file": str(self.antt_core), "sha256": file_hash(self.antt_core)},
            },
            "environment_acceptance": "synthetic unit test checker",
        }

    def check(self, project):
        project = Path(project).resolve()
        before = check.snapshot(project)
        meta = json.loads((project / "inputs.json").read_text())
        target_id = meta.get("ast_observation", {}).get("target_id")
        status = self.status_by_target.get(target_id, "checked")
        log = project / "antt.log"
        log.write_text(f"status={status}\naxioms: none\n")
        return {
            "status": status,
            "scope": "AST-model-to-IR only",
            "project": str(project),
            "checks": {
                "elaboration": {"status": status, "exit_code": 0 if status == "checked" else 2, "log": str(log), "log_sha256": file_hash(log)},
            },
            "generated_inputs": before,
        }


def build_assess_fixture(root: Path, *, flags=("-std=c++23", "-O2"), extra_fn_assumption=None, include_unsupported=True):
    px = ast_parm("x", 10, U32)
    fid_ok = "clang:" + "a" * 64
    fid_unsup = "clang:" + "b" * 64
    fid_incomp = "clang:" + "c" * 64

    obs_ok = ast_func_obs(
        [ast_ret(ast_bin("+", ast_ref(px), ast_lit(1, U32), U32))],
        target_id=fid_ok,
        parameters=[px],
        arguments=flags,
    )
    fn_ok = ir_func(
        fid_ok,
        "ns::supported_add",
        [ir_param("p0", "x", 10, IR_U32)],
        ir_scope("s0", [ir_ret("r0", ir_bin("a0", "+", ir_load("l0", "p0"), ir_lit("k1", 1)))], cleanup=SCALAR_CLEANUP),
        assumptions=[extra_fn_assumption] if extra_fn_assumption else [],
    )
    functions = [fn_ok]
    observations = [obs_ok]
    contracts_list = [empty_contracts(fid_ok)[1]]

    if include_unsupported:
        # Scalar model rejects signed arithmetic -> unsupported during generate()
        obs_unsup = ast_func_obs(
            [ast_ret(ast_bin("/", ast_ref(px), ast_lit(2, U32), U32))],
            target_id=fid_unsup,
            parameters=[px],
            arguments=flags,
        )
        fn_unsup = ir_func(
            fid_unsup,
            "ns::unsupported_div",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope("s0", [ir_ret("r0", ir_load("l0", "p0"))]),
        )
        obs_incomp = ast_func_obs([ast_ret(ast_ref(px))], target_id=fid_incomp, parameters=[px], arguments=flags)
        fn_incomp = ir_func(
            fid_incomp,
            "ns::incomplete_callee",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope("s0", [ir_ret("r0", ir_load("l0", "p0"))]),
            closure_status="incomplete",
            unsupported=[{"reason": "external callee body unavailable", "callee": "ext::foo"}],
        )
        functions.extend([fn_unsup, fn_incomp])
        observations.extend([obs_unsup, obs_incomp])
        contracts_list.extend([empty_contracts(fid_unsup)[1], empty_contracts(fid_incomp)[1]])

    profile = {
        "id": "c++23-dev",
        "status": "extracted",
        "input_fingerprint": "pf-c++23-dev",
        "functions": functions,
    }
    ir = {
        "source_revision": "1" * 40,
        "source_dirty": False,
        "toolchain": {"clang": "22.1.0", "target": "x86_64-linux-gnu"},
        "profile_definitions": {"c++23-dev": {"flags": list(flags)}},
        "implementation": {"extractor": "cpp_contracts.ir", "version": 1},
        "profiles": [profile],
    }
    contracts = {"types": [{"id": "t0", "name": "Scalar"}], "contracts": contracts_list}
    joined = {("c++23-dev", c["target_id"]): c for c in contracts_list}
    ast = {
        "profiles": [{"id": "c++23-dev", "status": "inventoried", "observations": observations}],
        "inventory": {"profiles": [{"id": "c++23-dev", "input_fingerprint": "pf-c++23-dev", "functions": functions}]},
    }
    lock_file = root / "toolchain.lock.json"
    lock_file.write_text(json.dumps({"antt": {"revision": "rev-pinned-antt"}}))
    return ir, contracts, joined, ast, lock_file, (fid_ok, fid_unsup, fid_incomp)


class PropagationAndSummaryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_construct_coverage_matrix_covers_all_five_issue15_domains(self):
        from cpp_contracts.preservation.loop_generate import SEMANTICS as LOOP_SEMANTICS
        from cpp_contracts.preservation.state import SEMANTICS as STATE_SEMANTICS

        expected_domains = {"control_flow", "arithmetic", "heap_lifetime", "loops", "exceptions"}
        for sem in (check.SEMANTICS, STATE_SEMANTICS, LOOP_SEMANTICS):
            cov = construct_coverage(sem)
            self.assertEqual(set(cov), expected_domains)
            for domain, entry in cov.items():
                self.assertIn("supported", entry, f"{sem}.{domain}")
                self.assertIn("unsupported", entry, f"{sem}.{domain}")
        self.assertEqual(construct_coverage(check.SEMANTICS)["heap_lifetime"]["supported"], [])
        self.assertTrue(construct_coverage(STATE_SEMANTICS)["heap_lifetime"]["supported"])
        self.assertTrue(construct_coverage(STATE_SEMANTICS)["exceptions"]["supported"])
        self.assertEqual(construct_coverage(STATE_SEMANTICS)["loops"]["supported"], [])
        self.assertTrue(construct_coverage(LOOP_SEMANTICS)["loops"]["supported"])
        with_builtin = construct_coverage(STATE_SEMANTICS, builtin_targets=("clang:" + "9" * 64,))
        self.assertIn("pinned-builtin-move-998", with_builtin["heap_lifetime"]["supported"])
        with self.assertRaises(VerificationError):
            construct_coverage("unknown-semantics")

    def test_assess_emits_verified_summary_and_propagates_unsupported_and_assumptions(self):
        ir, contracts, joined, ast, lock_file, (fid_ok, fid_unsup, fid_incomp) = build_assess_fixture(
            self.root, flags=("-std=c++23", "-O2", "-fno-omit-frame-pointer"), include_unsupported=True
        )
        tools = FakeAnTTTools(self.root)
        out = self.root / "assess-out"
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            report = check.assess(self.root, self.root / "db.json", self.root / "p.json", lock_file, out, tools)
            self.assertTrue(check.require_current_inputs(report, self.root, self.root / "db.json", self.root / "p.json", lock_file, tools))

        summary = report["preservation_summary"]
        self.assertTrue(verify_preservation_summary(summary))
        # Standalone preservation_summary(report) reproduces exact same summary & fingerprint!
        self.assertEqual(preservation_summary(report), summary)
        self.assertEqual(summary["outcome"], "unproved")
        self.assertTrue(summary["propagates_unsupported"])
        self.assertEqual(summary["counts"]["total_functions"], 3)
        self.assertEqual(summary["counts"]["checked_relations"], 1)
        self.assertEqual(summary["counts"]["unsupported_functions"], 1)
        self.assertEqual(summary["counts"]["incomplete_functions"], 1)

        # Compiler inputs, exact flags, and source locations are retained
        self.assertEqual(summary["compiler_inputs"]["toolchain"]["clang"], "22.1.0")
        self.assertEqual(
            summary["compiler_inputs"]["profiles"][0]["compiler_flags"]["ctx0"],
            ["-std=c++23", "-O2", "-fno-omit-frame-pointer"],
        )
        ok_entry = next(f for f in summary["functions"] if f["target_id"] == fid_ok)
        self.assertIsNotNone(ok_entry["source_location"])
        self.assertEqual(ok_entry["compiler_flags_by_context"]["ctx0"], ["-std=c++23", "-O2", "-fno-omit-frame-pointer"])

        # Direct unsupported target propagates "unsupported" even when incoming executable claim claims "proved"
        claim_unsup = propagate_to_claim(summary, {"outcome": "proved", "assumptions": ["abi-x86-64"]}, target_id=fid_unsup)
        self.assertEqual(claim_unsup["outcome"], "unsupported")
        self.assertTrue(claim_unsup["unsupported_constructs"])
        self.assertIn("abi-x86-64", claim_unsup["assumptions"])
        self.assertEqual(claim_unsup["preservation_evidence"]["summary_fingerprint"], summary["fingerprint"])

        # Supported caller depending on an unsupported or incomplete callee MUST inherit "unsupported"
        for dep_id in (fid_unsup, fid_incomp, "clang:" + "f" * 64):
            with self.subTest(dep_id=dep_id):
                caller_claim = propagate_to_claim(
                    summary,
                    {"outcome": "proved", "dependencies": [dep_id], "assumptions": ["host-linux"]},
                    target_id=fid_ok,
                )
                self.assertEqual(caller_claim["outcome"], "unsupported")
                self.assertTrue(any(u["target_id"] == dep_id for u in caller_claim["unsupported_constructs"]))
                self.assertIn("host-linux", caller_claim["assumptions"])

        # Supported target with no unsupported deps still cannot promote executable claim to "proved"
        clean_claim = propagate_to_claim(summary, {"outcome": "proved", "assumptions": ["x86-64"]}, target_id=fid_ok)
        self.assertEqual(clean_claim["outcome"], "unproved")
        self.assertEqual(clean_claim["unsupported_constructs"], [])
        self.assertTrue(clean_claim["required_pending"])

        # Unknown target_id or profile_id is refused
        with self.assertRaisesRegex(VerificationError, "absent"):
            propagate_to_claim(summary, {"outcome": "unproved"}, target_id="clang:" + "e" * 64)
        with self.assertRaisesRegex(VerificationError, "profile"):
            propagate_to_claim(summary, {"outcome": "unproved"}, profile_id="nonexistent")

        # Tampered summary is rejected by verify_preservation_summary and propagate_to_claim
        tampered = copy.deepcopy(summary)
        tampered["unsupported_constructs"] = []
        with self.assertRaisesRegex(VerificationError, "fingerprint"):
            verify_preservation_summary(tampered)
        with self.assertRaisesRegex(VerificationError, "fingerprint"):
            propagate_to_claim(tampered, {"outcome": "unproved"})

    def test_stateful_and_function_level_assumptions_propagate_into_claims(self):
        ir, contracts, joined, ast, lock_file, (fid_ok, _, _) = build_assess_fixture(
            self.root, extra_fn_assumption="custom-callee-assumption-v1", include_unsupported=False
        )
        # Re-use _assess with stateful semantics and a dummy generator that writes a minimal project
        tools = FakeAnTTTools(self.root)
        from cpp_contracts.preservation.state import SEMANTICS as STATE_SEMANTICS

        def fake_gen(observation, ir_, profile, function, contract, contracts_, project, antt_root):
            project = Path(project)
            (project / "src").mkdir(parents=True)
            (project / "antt-project.json").write_text("{}\n")
            (project / "inputs.json").write_text(json.dumps({"ast_observation": observation}))
            (project / "src/Lib.antt").write_text("-- stub\n")

        out = self.root / "stateful-out"
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            report = check._assess(
                self.root,
                self.root / "db.json",
                self.root / "p.json",
                lock_file,
                out,
                tools,
                relation_generator=fake_gen,
                semantics=STATE_SEMANTICS,
                external_assumptions=tuple(check._expected_assumptions(STATE_SEMANTICS)),
            )
        summary = report["preservation_summary"]
        self.assertIn("standard-scalar-allocation-v1", summary["assumptions"]["external_assumptions"])
        self.assertIn("cxx-scalar-exception-unwinding-v1", summary["assumptions"]["external_assumptions"])
        self.assertIn("restricted-cpp-ast-state-model-v5", summary["assumptions"]["external_assumptions"])
        self.assertIn("custom-callee-assumption-v1", summary["assumptions"]["external_assumptions"])
        self.assertIn(f"c++23-dev::{fid_ok}", summary["assumptions"]["function_assumptions"])

        propagated = propagate_to_claim(summary, {"outcome": "conditional", "assumptions": ["backend-x86-64"]}, target_id=fid_ok)
        for expected in (
            "backend-x86-64",
            "standard-scalar-allocation-v1",
            "cxx-scalar-exception-unwinding-v1",
            "restricted-cpp-ast-state-model-v5",
            "custom-callee-assumption-v1",
        ):
            self.assertIn(expected, propagated["assumptions"])

    def test_tool_error_dominates_summary_and_dependent_claim_propagation(self):
        ir, contracts, joined, ast, lock_file, (fid_ok, _, _) = build_assess_fixture(
            self.root, include_unsupported=True
        )
        tools = FakeAnTTTools(self.root, status_by_target={fid_ok: "tool-error"})
        out = self.root / "tool-error-out"
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            report = check.assess(self.root, self.root / "db.json", self.root / "p.json", lock_file, out, tools)
        self.assertEqual(report["outcome"], "tool-error")
        summary = report["preservation_summary"]
        self.assertEqual(summary["outcome"], "tool-error")
        self.assertEqual(summary["counts"]["tool_error_functions"], 1)
        claim = propagate_to_claim(summary, {"outcome": "proved"}, target_id=fid_ok)
        self.assertEqual(claim["outcome"], "tool-error")

    def test_write_state_project_retains_function_level_assumptions_in_inputs_json(self):
        px = ast_parm("x", 10, U32)
        obs = ast_func_obs([ast_ret(ast_ref(px))], parameters=[px])
        fid = obs["target_id"]
        fn = ir_func(
            fid,
            "ns::assumed_fn",
            [ir_param("p0", "x", 10, IR_U32)],
            ir_scope("s0", [ir_ret("r0", ir_load("l0", "p0"))]),
            assumptions=["explicit-function-assumption-v1"],
        )
        ir_rep = wrap_lifetime_ir([fn])
        c_rep, c = empty_contracts(fid)
        src = AstState(obs)
        tgt = Reify(ir_rep, "c++23-dev", fid, c_rep)
        proj = write_state_project(obs, ir_rep, ir_rep["profiles"][0], fn, c, c_rep, src, tgt, self.root / "state-proj", self.root / "antt")
        inputs = json.loads((proj / "inputs.json").read_text())
        self.assertIn("explicit-function-assumption-v1", inputs["external_assumptions"])
        self.assertIn("restricted-cpp-ast-state-model-v5", inputs["external_assumptions"])


# ---------------------------------------------------------------------------
# 4. Multi-Axis Invalidation (Source, Contract, Compiler/Flags, Profile, Model)
# ---------------------------------------------------------------------------

class MultiAxisInvalidationTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_assessment_snapshots_verifier_but_retained_bindings_recheck_it(self):
        ir, contracts, joined, ast, lock_file, _ = build_assess_fixture(self.root)
        inputs = (self.root, self.root / "db.json", self.root / "p.json", lock_file)
        tools = FakeAnTTTools(self.root)
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            with patch.object(check, "verification_identity", wraps=check.verification_identity) as identity, \
                 patch.object(verification, "implementation_identity", identity):
                report = check.assess(*inputs, self.root / "assessment", tools)
                self.assertEqual(identity.call_count, 2)

            # Rebuild all bindings independently, including unsupported and incomplete targets.
            self.assertTrue(check.require_current_inputs(report, *inputs, tools))
            backend = report["verification_implementation"]
            changed = {**backend, "fingerprint": "changed"}
            with patch.object(verification, "implementation_identity", side_effect=[backend, changed, backend]), \
                 self.assertRaisesRegex(VerificationError, "function binding is stale"):
                check.require_current_inputs(report, *inputs, tools)

        bindings = [f["binding"]["verification"]["backend"] for f in report["profiles"][0]["functions"]]
        bindings[0]["files"].clear()
        bindings[0]["fingerprint"] = "tampered"
        self.assertEqual(backend, check.verification_identity())
        self.assertEqual(bindings[1:], [backend, backend])

    def test_transient_scalar_model_change_during_generation_aborts_assessment(self):
        ir, contracts, joined, ast, lock_file, _ = build_assess_fixture(self.root, include_unsupported=False)
        out = self.root / "assessment"
        model = Path(verification.__file__).with_name("Scalar.antt")
        read_bytes = Path.read_bytes

        # Only the generator sees the edit. Both verifier scans see the original file.
        def transient_read(path):
            data = read_bytes(path)
            return data + b"\n-- transient edit\n" if path == model else data

        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast), \
             patch.object(Path, "read_bytes", transient_read), \
             self.assertRaisesRegex(VerificationError, "Scalar[.]antt"):
            check.assess(self.root, self.root / "db.json", self.root / "p.json", lock_file, out, FakeAnTTTools(self.root))
        self.assertFalse((out / "report.json").exists())

    def test_verifier_change_before_publication_aborts_assessment(self):
        ir, contracts, joined, ast, lock_file, _ = build_assess_fixture(self.root)
        backend = check.verification_identity()
        out = self.root / "assessment"
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast), \
             patch.object(check, "verification_identity", side_effect=[backend, {**backend, "fingerprint": "changed"}]), \
             self.assertRaisesRegex(VerificationError, "changed during preservation checking"):
            check.assess(self.root, self.root / "db.json", self.root / "p.json", lock_file, out, FakeAnTTTools(self.root))
        self.assertFalse((out / "report.json").exists())

    def test_invalidation_across_source_contract_compiler_flags_profile_and_model(self):
        ir, contracts, joined, ast, lock_file, (fid_ok, _, _) = build_assess_fixture(
            self.root, flags=("-std=c++23", "-O2"), include_unsupported=False
        )
        tools = FakeAnTTTools(self.root)
        out = self.root / "fresh-out"
        req = (self.root, self.root / "db.json", self.root / "p.json", lock_file, tools)

        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            report = check.assess(self.root, self.root / "db.json", self.root / "p.json", lock_file, out, tools)
            self.assertTrue(check.require_current_inputs(report, *req))

        # Every single invalidation axis must deterministically fail require_current_inputs
        def check_mutated(mutate_inputs):
            ir2, c2, j2, ast2 = copy.deepcopy(ir), copy.deepcopy(contracts), copy.deepcopy(joined), copy.deepcopy(ast)
            mutate_inputs(ir2, c2, j2, ast2)
            with patch.object(check, "source_inputs", return_value=(ir2, c2, j2)), \
                 patch.object(check, "capture", return_value=ast2):
                with self.assertRaises(VerificationError):
                    check.require_current_inputs(report, *req)

        axes = [
            # Axis 1: Source changes
            ("source-buffer-bytes", lambda i, c, j, a: a["profiles"][0]["observations"][0]["parsed_buffers"][0].__setitem__("base64", "Ly8gbXV0YXRlZA==")),
            ("source-revision", lambda i, c, j, a: i.__setitem__("source_revision", "9" * 40)),
            ("source-dirty", lambda i, c, j, a: i.__setitem__("source_dirty", True)),
            ("source-fingerprint", lambda i, c, j, a: i["profiles"][0]["functions"][0].__setitem__("source_fingerprint", "sf-mutated")),
            # Axis 2: Contract changes
            ("contract-fingerprint", lambda i, c, j, a: (c["contracts"][0].__setitem__("contract_fingerprint", "cf-mutated"), j[("c++23-dev", fid_ok)].__setitem__("contract_fingerprint", "cf-mutated"))),
            ("contract-predicate", lambda i, c, j, a: c["contracts"][0]["predicates"]["requires"].append({"op": "literal", "value": True})),
            ("type-contract-change", lambda i, c, j, a: c["types"].append({"id": "t1", "name": "Added"})),
            # Axis 3: Compiler / flags changes
            ("compiler-flags-O2-to-O3", lambda i, c, j, a: a["profiles"][0]["observations"][0]["arguments"].__setitem__(1, "-O3")),
            ("compiler-version", lambda i, c, j, a: i["toolchain"].__setitem__("clang", "23.0.0")),
            # Axis 4: Profile changes
            ("profile-definitions", lambda i, c, j, a: i["profile_definitions"]["c++23-dev"].__setitem__("flags", ["-std=c++23", "-O0"])),
            ("profile-input-fingerprint", lambda i, c, j, a: i["profiles"][0].__setitem__("input_fingerprint", "pf-mutated")),
            # Axis 5: Model / extractor identity changes
            ("extractor-implementation", lambda i, c, j, a: i["implementation"].__setitem__("version", 2)),
        ]
        for label, mutator in axes:
            with self.subTest(axis=label):
                check_mutated(mutator)

        # Axis 5b: Checker tool identity change (AnTT revision/binary change)
        changed_tools = FakeAnTTTools(self.root / "other-tools", revision="rev-other")
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            with self.assertRaises(VerificationError):
                check.require_current_inputs(report, self.root, self.root / "db.json", self.root / "p.json", lock_file, changed_tools)

        # Axis 5c: Tampered embedded preservation_summary or compiler_flags on report
        for label, mutate_report in (
            ("summary-tampered", lambda r: r["preservation_summary"]["assumptions"]["external_assumptions"].append("injected")),
            ("flags-tampered", lambda r: r["profiles"][0]["functions"][0]["compiler_flags"].__setitem__("ctx0", ["-O0"])),
            ("assumptions-tampered", lambda r: r["profiles"][0]["functions"][0]["assumptions"].append("hidden")),
        ):
            tampered = copy.deepcopy(report)
            mutate_report(tampered)
            with self.subTest(report_tamper=label), \
                 patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
                 patch.object(check, "capture", return_value=ast):
                with self.assertRaises(VerificationError):
                    check.require_current_inputs(tampered, *req)

        # Axis 5d: Generated .antt model file mutation invalidates evidence
        rel_project = Path(report["profiles"][0]["functions"][0]["relations"][0]["project"])
        model_file = rel_project / "src/AstScalar.antt"
        original_bytes = model_file.read_bytes()
        model_file.write_bytes(original_bytes + b"\n-- tampered\n")
        with patch.object(check, "source_inputs", return_value=(ir, contracts, joined)), \
             patch.object(check, "capture", return_value=ast):
            with self.assertRaisesRegex(VerificationError, "generated preservation model"):
                check.require_current_inputs(report, *req)
        model_file.write_bytes(original_bytes)

    def test_mid_run_toctou_source_mutation_aborts_assess(self):
        ir1, c1, j1, ast1, lock_file, _ = build_assess_fixture(self.root, flags=("-std=c++23", "-O2"), include_unsupported=False)
        ir2, c2, j2, ast2 = copy.deepcopy(ir1), copy.deepcopy(c1), copy.deepcopy(j1), copy.deepcopy(ast1)
        # Mutate compiler flag between initial capture and final re-capture!
        ast2["profiles"][0]["observations"][0]["arguments"] = ["-std=c++23", "-O3"]
        tools = FakeAnTTTools(self.root)
        with patch.object(check, "source_inputs", side_effect=[(ir1, c1, j1), (ir2, c2, j2)]), \
             patch.object(check, "capture", side_effect=[ast1, ast2]):
            with self.assertRaisesRegex(VerificationError, "changed during preservation checking"):
                check.assess(self.root, self.root / "db.json", self.root / "p.json", lock_file, self.root / "toctou", tools)


if __name__ == "__main__":
    unittest.main()
