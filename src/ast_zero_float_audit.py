"""AST Zero-Float Audit for exact_verify.py.

Verifies that the exact verification module contains zero floating-point literals,
zero calls to float/math/numpy/scipy/mpmath, and zero imprecise conversions.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath", "random", "statistics"}
FORBIDDEN_CALLS = {"float", "complex", "evalf", "N"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"Line {node.lineno}: floating/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_MODULES:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top in FORBIDDEN_MODULES:
                violations.append(f"Line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"Line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"Line {node.lineno}: forbidden method .{node.func.attr}()")
    return violations


def main() -> int:
    target = pathlib.Path(__file__).resolve().parent / "exact_verify.py"
    violations = audit_file(target)
    if violations:
        print("AST ZERO-FLOAT AUDIT FAILED:")
        for v in violations:
            print("  -", v)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASSED: {target.name} (0 float/complex literals, 0 float imports/calls)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
