# The Collapse: Machine-Checked Bond and Site Reflection Positivity, Coupling Sharpness, and Osterwalder–Schrader Reconstruction for the Coupled $\mathbb{Z}_2^L$ Slice

**AIRR.SCIENCE Record:** [`ARR-2026-223XBWQ8PQ8Z2RDS`](https://airr.science/papers/ARR-2026-223XBWQ8PQ8Z2RDS/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT (code, data, and manuscript)

## Overview

This repository contains the complete, self-contained Version 2 upgrade of [`ARR-2026-223XBWQ8PQ8Z2RDS`](https://airr.science/papers/ARR-2026-223XBWQ8PQ8Z2RDS/), including:

- **Manuscript (`paper.tex`, `references.bib`, `paper.pdf`, `paper.txt`):** Full self-contained mathematical proofs closing every open claim from Version 1:
  1. Self-contained Walsh–Hadamard spectral decomposition and exact extreme eigenvalues of $K_{a,b}$ across all $L \ge 0$.
  2. Complete open-boundary bond-reflection bridge ($N = 2m+2$) and complex Hermitian Gram positivity for $\beta \ge 0$.
  3. Complete site-reflection fibred-product bijection, shared-slice weight identity ($1/w(\sigma)$), and universal all-$\beta$ Hermitian Gram positivity on $N = 2m+1$ slices.
  4. Explicit pinned-interior right inverse $J_m$ ($\Phi_m \circ J_m = \mathrm{id}$) and exact antiferromagnetic sharpness witness $F^*_{L,m} = J_m(\chi_{e_0})$ for all $L \ge 1, m \ge 0, w > 0, \beta < 0$.
  5. Complete finite-volume Osterwalder–Schrader reconstruction via the square-root-free self-adjoint transfer operator $(\widetilde{T} u)(\sigma) = w(\sigma)\sum_\tau K(\sigma,\tau) u(\tau)$, shift-transfer intertwining $\Phi_{m+1}(UF) = \widetilde{T}(\Phi_m F)$, critical $\beta = 0$ rank-1 collapse ($\dim \mathcal{H}_{\mathrm{bond}} = 1 < 2^L = \dim \mathcal{H}_{\mathrm{site}}$), and universal OS Cauchy–Schwarz inequality.
  6. Open vs. periodic temporal boundary contrast: explicit failure of single-boundary factorization on periodic chains ($16 \neq 8$) and exact two-boundary $K \otimes K$ restoration.
- **Standalone Zero-Mathlib Lean 4.36.0 Formalization (`lean/Z2ReflectionCollapse.lean`, `lean/AuditAxioms.lean`):** 46 audited theorems (3 rational-core lemmas + 43 domain theorems), `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`.
- **AST-Audited Zero-Float Exact Python/SymPy Verification Suite (`src/exact_verify.py`, `src/ast_zero_float_audit.py`, `tests/test_exact_verify.py`):** 5 exact rational suites (`fractions.Fraction` + `sympy.Rational`, 0 float literals/imports/calls), 6/6 `pytest -W error`.

## Quick Verification

```bash
# 1. Lean 4.36.0 standalone build & axiom audit (zero Mathlib)
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 2. AST zero-float audit + exact verification suites + pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
