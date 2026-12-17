import Proofs.General.AuxLemmas639

namespace aux_sym_5167.AuxNs5216.AuxNs3226

open aux_sym_5167.V.aux_sym_956

theorem le_of_alg_hom_lem_47 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K}
    (Δ : AuxNs4000 Y) (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) {j : Fin Δ.count} {z : K}
    (hz : Δ.aux_decl_540 O j z) : O.valuation z ≤ 1 := by
  obtain ⟨b, l, hO, aux_sym_6589, -⟩ := hz
  rw [aux_sym_6589, ValuationSubring.valuation_le_one_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.sum_div]
  refine sum_mem fun m hm => ?_
  have aux_sym_8921 : ∑ i, m i = Δ.deg j := by
    have h := Δ.homogeneous j l (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← aux_sym_8921, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  exact mul_mem (hk _) (prod_mem fun i _ => pow_mem (hO i) _)

end aux_sym_5167.AuxNs5216.AuxNs3226
