module

public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem witt_subspace_eq_of_mvpoly_poly_lem_212 {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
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

theorem witt_subspace_eq_lem_2556 : IsWittSubspaceEqPred1418 := by
  intro matrix_eq_zero_lem_168 g M hM prop_fld_1538 γ hγ σ ζ hζ
  obtain ⟨h_step_hyp_58984, h_step_hyp_52984, h_step_hyp_34782, -, hτ⟩ := matrix_eq_zero_lem_168 g M hM prop_fld_1538 γ hγ
  refine ⟨σ.trans h_step_hyp_58984, fun c => ζ c * h_step_hyp_52984 (σ c),
    fun c => by rw [mul_pow, hζ, h_step_hyp_34782, one_mul], fun τ h_mem_hyp_4058 => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ h_mem_hyp_4058
  refine ⟨h, hh, fun k G hG => ?_⟩
  have zmodDef_48 : matrixDef_870 σ ζ (matrixMatrixDef_50 γ τ) = fun i => h ^ polynomialRingsDef_156 g M i *
      matrixDef_870 (σ.trans h_step_hyp_58984) (fun c => ζ c * h_step_hyp_52984 (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [matrixDef_870, polynomialRingsDef_156, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [matrixDef_870, polynomialRingsDef_156, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [zmodDef_48, witt_subspace_eq_of_mvpoly_poly_lem_212 _ hG]

end Arithmetic2.AbelianHeights
