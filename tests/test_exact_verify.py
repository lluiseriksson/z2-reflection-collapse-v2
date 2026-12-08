"""Pytest verification suite for ARR-2026-223XBWQ8PQ8Z2RDS (v2)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    violations = ast_zero_float_audit.audit_file(ROOT / "src" / "exact_verify.py")
    assert violations == [], f"AST zero-float violations: {violations}"


def test_suite1_walsh_spectral() -> None:
    res = exact_verify.suite1_walsh_spectral()
    assert res["passed"] is True
    assert res["row_count"] == 30


def test_suite2_bond_and_site_exact_collapse() -> None:
    res = exact_verify.suite2_bond_and_site_exact_collapse()
    assert res["passed"] is True
    assert res["cell_count"] == 18


def test_suite3_sharpness_witness() -> None:
    res = exact_verify.suite3_sharpness_witness()
    assert res["passed"] is True
    assert res["witness_count"] == 12


def test_suite4_os_reconstruction_and_transfer() -> None:
    res = exact_verify.suite4_os_reconstruction_and_transfer()
    assert res["passed"] is True
    assert res["row_count"] == 6


def test_suite5_periodic_vs_open_boundaries() -> None:
    res = exact_verify.suite5_periodic_vs_open_boundaries()
    assert res["passed"] is True
    assert res["counterexample"]["W_periodic"] == "16"
    assert res["counterexample"]["W_open_single_bond"] == "8"
