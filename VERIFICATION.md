# Verification Report — ARR-2026-223XBWQ8PQ8Z2RDS (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies; zero Mathlib)
- **Compiler Flags:** `-DwarningAsError=true`
- **Build Result:** `lake build` succeeded (7 jobs, 0 errors, 0 warnings)
- **Sorry / Native Decide:** `0 sorry`, `0 native_decide`
- **Axiom Audit (`lean/AuditAxioms.lean`):** All **46 audited theorems** (3 rational-core lemmas + 43 domain theorems) depend exclusively on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## 2. AST-Audited Zero-Float Exact Python/SymPy Verification

- **AST Audit:** `python src/ast_zero_float_audit.py` — PASSED (`0` float/complex literals, `0` forbidden imports/calls)
- **Exact Suites (`src/exact_verify.py` -> `data/exact_tables.json`):** All 5 suites passed with exact rational arithmetic (`fractions.Fraction` and `sympy.Rational`):
  - Suite 1: Walsh–Hadamard spectral decomposition & min eigenvalues across 30 $(L, a, b)$ cells ($L = 0, \dots, 4$) + symbolic $\sinh/\cosh$ verification
  - Suite 2: Brute-force exact bond & site matrix collapse identities + exact pivoted Schur-complement Hermitian Gram PSD over $\mathbb{Q}[i]$ across 18 $(L, m, a, b)$ cells
  - Suite 3: Exact right inverse $\Phi_m J_m = I$ and whole-path antiferromagnetic sharpness witnesses across 12 cells + analytic Gate C check
  - Suite 4: OS Hilbert-space dimensions, shift-transfer intertwining, partition-function trace law $Z_N = \langle w, \widetilde{T}^{N-1} w \rangle_{w^{-1}}$, and OS Cauchy–Schwarz across 6 cells
  - Suite 5: Periodic single-bond counterexample ($16 \neq 8$) and exact $K \otimes K$ / $W_0^{-1} \otimes W_0^{-1}$ periodic factorizations
- **Pytest:** `pytest -W error -v` — 6/6 passed.
