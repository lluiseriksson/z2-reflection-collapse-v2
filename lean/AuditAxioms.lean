import Z2ReflectionCollapse

open Z2ReflectionCollapse

-- Core exact rational & complexification lemmas (5)
#print axioms RatQ.add_comm
#print axioms RatQ.mul_inv_cancel
#print axioms RatQ.disc_nonneg_cauchy
#print axioms complexQuad_eq
#print axioms complexQuad_psd

-- Self-contained Walsh-Hadamard spectral theory for K_ising (8)
#print axioms K_ising_symm
#print axioms K_ising_pos
#print axioms K_ising_L0
#print axioms K_ising_walsh_decomp
#print axioms K_ising_psd_of_ge
#print axioms walsh_orthogonality
#print axioms K_ising_eigen_action
#print axioms K_ising_e0_quad
#print axioms lambdaS_min_neg
#print axioms lambdaS_min_nonneg

-- Open-boundary Gibbs weight, collapse linearity & surjectivity (5)
#print axioms gibbsW_snoc
#print axioms gibbsW_reverse
#print axioms gibbsW_prepend
#print axioms collapse_sum
#print axioms collapse_pinnedLift

-- Bond reflection bridge, positivity & exact sharpness (7)
#print axioms joinBond_pastBond_revBond
#print axioms thetaBond_involutive
#print axioms gibbsW_joinBond
#print axioms gibbsW_thetaBond
#print axioms bondMeasPairing_eq_collapse
#print axioms bondMeasPairing_gram_psd
#print axioms bondMeasPairing_neg_witness
#print axioms bond_os_iff

-- Site reflection bridge & universal all-beta positivity (6)
#print axioms splitSite_joinSite
#print axioms joinSite_splitSite
#print axioms thetaSite_involutive
#print axioms gibbsW_joinSite_mul
#print axioms siteMeasPairing_eq_collapse
#print axioms siteMeasPairing_gram_psd_all_beta

-- OS reconstruction, null spaces, shift-transfer intertwining & Cauchy-Schwarz (8)
#print axioms site_null_iff_collapse_zero
#print axioms bond_zero_beta_rank_one
#print axioms bond_null_strict_beta_iff
#print axioms transferOp_selfAdjoint
#print axioms collapse_shift_eq_transfer
#print axioms bond_eq_ipW_transfer
#print axioms site_shift_eq_ipW_transfer_sq
#print axioms os_cauchy_schwarz

-- Periodic vs. open temporal boundary contrast (4)
#print axioms gibbsWPer_joinBond
#print axioms periodic_breaks_single_bond_factorization
#print axioms bondPerPairing_eq_twoBdry
#print axioms bondPerPairing_psd
