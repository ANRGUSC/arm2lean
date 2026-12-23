"""Translate the pinned mathematical contracts to Lean without inspecting machine code."""
import csv
import hashlib
from pathlib import Path

import z3 as z


def load_contracts(diverse: Path):
    """Check all pins and execute only the verified contract bytes."""
    inputs = {}
    manifest = Path(__file__).resolve().parents[1] / "benchmarks" / "inputs.sha256"
    for line in manifest.read_text().splitlines():
        digest, name = line.split()
        raw = (diverse / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"unexpected source hash for {name}")
        inputs[name] = raw
    rows = list(csv.DictReader(inputs["benchmark.tsv"].decode().splitlines(), delimiter="\t"))
    namespace = {}
    exec(compile(inputs["specifications.py"], "specifications.py", "exec"), namespace)
    return rows, namespace


def contract(row: dict, diverse: Path):
    rows, namespace = load_contracts(diverse)
    category = row.get("category", row.get("family"))
    if not any((r["category"], r["id"]) == (category, row["id"]) for r in rows):
        raise ValueError("contract outside pinned cohort")
    result = namespace[category](row["id"], *z.BitVecs("x y z", 32))
    if not z.is_bv(result) or result.size() != 32:
        raise ValueError("expected a 32-bit contract")
    return result


_INFIX = {
    "bvadd": "+", "bvsub": "-", "bvmul": "*", "bvurem": "%",
    "bvand": "&&&", "bvor": "|||", "bvxor": "^^^", "=": "==", "distinct": "!=",
}
_PREFIX = {"not": "!", "bvnot": "~~~", "bvneg": "-"}
_COMPARE = {
    "bvult": "ult", "bvule": "ule", "bvugt": "ult", "bvuge": "ule",
    "bvslt": "slt", "bvsle": "sle", "bvsgt": "slt", "bvsge": "sle",
}


def expression(term) -> str:
    """Syntax-directed translation preserving widths, operand order and signedness."""
    op = term.decl().name()
    if z.is_bv_value(term):
        return f"{term.as_long()}#{term.size()}"
    if term.decl().kind() == z.Z3_OP_UNINTERPRETED:
        if z.is_const(term) and op in ("x", "y", "z") and term.size() == 32:
            return op
        raise ValueError(f"unexpected free symbol {op}")
    args = [expression(a) for a in term.children()]
    if op == "if":
        p, t, f = args
        return f"(if {p} then {t} else {f})"
    if op in ("and", "or") and args:
        sep = " && " if op == "and" else " || "
        return f"({sep.join(args)})"
    if op in _PREFIX:
        return f"({_PREFIX[op]}{args[0]})"
    if op == "extract":
        _, low = term.params()
        return f"(BitVec.extractLsb' {low} {term.size()} {args[0]})"
    if op in ("sign_extend", "zero_extend"):
        fn = "signExtend" if op == "sign_extend" else "zeroExtend"
        return f"(BitVec.{fn} {term.size()} {args[0]})"
    if len(args) != 2:
        raise ValueError(f"unsupported expression {term.sexpr()}")
    a, b = args
    if op in _INFIX:
        return f"({a} {_INFIX[op]} {b})"
    if op in _COMPARE:
        if op in ("bvugt", "bvuge", "bvsgt", "bvsge"):
            a, b = b, a
        return f"(BitVec.{_COMPARE[op]} {a} {b})"
    if op == "concat":
        return f"(BitVec.append {a} {b})"
    if op in ("bvashr", "bvlshr", "bvshl"):
        constant = z.is_bv_value(term.arg(1))
        if constant:
            b = str(term.arg(1).as_long())
        if op == "bvashr":
            fn = "sshiftRight" if constant else "sshiftRight'"
            return f"(BitVec.{fn} {a} {b})"
        shift = ">>>" if op == "bvlshr" else "<<<"
        return f"({a} {shift} {b})"
    if op in ("bvudiv", "bvsdiv"):
        # SMT-LIB and Lean differ on division by zero.
        if z.is_bv_value(term.arg(1)) and term.arg(1).as_long() != 0:
            return f"({a} / {b})" if op == "bvudiv" else f"(BitVec.sdiv {a} {b})"
        if op == "bvudiv":
            width = term.size()
            return f"(if {b} == 0#{width} then {(1 << width) - 1}#{width} else {a} / {b})"
        return f"(BitVec.smtSDiv {a} {b})"
    raise ValueError(f"unsupported operator {op}")


def spec(row: dict, diverse: Path) -> str:
    return expression(contract(row, diverse))
