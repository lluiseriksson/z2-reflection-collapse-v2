# The Collapse: Machine-Checked Bond and Site Reflection Positivity, Coupling Sharpness, and Osterwalder–Schrader Reconstruction for the Coupled Z_2^L Slice

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Record:** `ARR-2026-223XBWQ8PQ8Z2RDS` (Version 2)  
**Canonical URL:** https://airr.science/papers/ARR-2026-223XBWQ8PQ8Z2RDS/  
**Code & Formal Proofs:** https://github.com/lluiseriksson/z2-reflection-collapse-v2 (release `v1.0.0`, MIT)

## Summary

Version 2 of `ARR-2026-223XBWQ8PQ8Z2RDS` provides a complete, self-contained mathematical-physics and formally verified treatment of finite-volume Osterwalder–Schrader reflection positivity on one-dimensional chains of coupled $\mathbb{Z}_2^L$ slices with arbitrary strictly positive slice weights $w : \mathbb{Z}_2^L \to \mathbb{R}_{>0}$ and symmetric Ising transfer kernels $K_{a,b}$.

All previously open items from Version 1 are closed with complete written proofs, 46 audited standalone zero-Mathlib Lean 4.36.0 theorems (`-DwarningAsError=true`, `0 sorry`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`), and an AST-audited zero-floating-point exact rational Python/SymPy suite (5 suites, 6/6 `pytest -W error`):

1. Self-contained Walsh–Hadamard spectral decomposition and exact extreme eigenvalues of $K_{a,b}$ across all $L \ge 0$.
2. Open-boundary bond-reflection bridge on $2m+2$ slices and Hermitian Gram positivity for $\beta \ge 0$.
3. Fibred-product site-reflection bijection, exact shared-slice weight identity $W_{2m+1}(\mathrm{join}_S(a,b)) w(\sigma) = W_{m+1}(a) W_{m+1}(b)$, and universal all-$\beta$ Hermitian Gram positivity on $2m+1$ slices.
4. Universal surjectivity of boundary collapse $\Phi_m$ via the pinned-interior right inverse $J_m$ and exact antiferromagnetic sharpness witness $F^*_{L,m} = J_m(\chi_{e_0})$ for all $L \ge 1, m \ge 0, w > 0, \beta < 0$.
5. Complete finite-volume OS reconstruction via the square-root-free self-adjoint transfer operator $\widetilde{T}$, shift-transfer intertwining $\Phi_{m+1}(UF) = \widetilde{T}(\Phi_m F)$, critical $\beta = 0$ rank-1 collapse ($\dim \mathcal{H}_{\mathrm{bond}} = 1 < 2^L = \dim \mathcal{H}_{\mathrm{site}}$), and universal OS Cauchy–Schwarz inequality.
6. Explicit open vs. periodic temporal boundary contrast: failure of single-boundary factorization on periodic chains ($16 \neq 8$) and exact two-boundary $K \otimes K$ restoration.
