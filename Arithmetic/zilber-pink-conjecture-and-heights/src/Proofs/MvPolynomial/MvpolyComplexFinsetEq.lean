module

public import Proofs.MvPolynomial.MvpolyMatrixDet32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem aeval_eq_of_mvpoly_lem_116 {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous w k) (h : ℂ) (x : ι → ℂ) :
    aeval (fun i => h ^ w i * x i) G = h ^ k * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem aux_lem_23742 : auxDef_12755 := by
  intro aux_sym_5952 g M hM aux_sym_7333 γ hγ σ ζ hζ
  obtain ⟨h_step_52202, h_step_46912, h_step_30651, -, hτ⟩ := aux_sym_5952 g M hM aux_sym_7333 γ hγ
  refine ⟨σ.trans h_step_52202, fun c => ζ c * h_step_46912 (σ c),
    fun c => by rw [mul_pow, hζ, h_step_30651, one_mul], fun τ h_step_52148 => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ h_step_52148
  refine ⟨h, hh, fun k G hG => ?_⟩
  have aux_sym_1515 : matrixComplexProdDef_2 σ ζ (matrixComplexDef_22 γ τ) = fun i => h ^ auxDef_1708 g M i *
      matrixComplexProdDef_2 (σ.trans h_step_52202) (fun c => ζ c * h_step_46912 (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [matrixComplexProdDef_2, auxDef_1708, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [matrixComplexProdDef_2, auxDef_1708, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [aux_sym_1515, aeval_eq_of_mvpoly_lem_116 _ hG]

end aux_sym_5167.aux_sym_6953
