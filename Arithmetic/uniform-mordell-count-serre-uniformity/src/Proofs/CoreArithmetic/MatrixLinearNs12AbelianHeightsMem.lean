module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNs2520

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix
open scoped MatrixGroups

namespace CoreArithmeticNs284

theorem abelian_heights_mem_of_matrix_zmod_lem_2 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodMatrixDef_20 J) : -g ∈ matrixZmodMatrixDef_20 J := by
  simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj] at hg ⊢
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (neg_eq_iff_eq_neg.mpr h)

theorem core_arithmetic_eq_of_prime_zmod_lem_24 {p : ℕ} [Fact p.Prime] {β β' : ZMod p} {v v' : Fin 3 → ZMod p}
    (core_arithmetic_eq_lem_15176 : v ⬝ᵥ v ≠ 0) (hlen : v' ⬝ᵥ v' = v ⬝ᵥ v) (h : β • v = β' • v') : β' = β ∨ β' = -β := by
  have hd : (β • v) ⬝ᵥ (β • v) = (β' • v') ⬝ᵥ (β' • v') := by rw [h]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hlen] at hd
  have hsq : β' ^ 2 = β ^ 2 := by
    apply mul_right_cancel₀ core_arithmetic_eq_lem_15176
    linear_combination -hd
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end CoreArithmeticNs284

open CoreArithmeticNs284 in
theorem abs_eq_lem_1552 : CoreArithmeticNs284 := by
  intro hinj p _ hp J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 g hg g' hg' v v' core_arithmetic_eq_lem_15176 hlen h_step_hyp_48100 h_le_hyp_11718 hq h_eq_hyp_9068
  rcases core_arithmetic_eq_of_prime_zmod_lem_24 core_arithmetic_eq_lem_15176 hlen h_eq_hyp_9068 with hβ | hβ
  · have hc : g' 1 0 = g 1 0 := _root_.inv_inj.mp hβ
    have ha : g' 0 0 = g 0 0 := by
      rw [hc] at hq
      exact ((div_left_inj' h_step_hyp_48100).mp hq).symm
    refine Or.inl ⟨(hinj p hp J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 g hg g' hg' ha.symm hc.symm).symm, ?_⟩
    rw [hβ] at h_eq_hyp_9068
    exact (smul_right_injective _ (inv_ne_zero h_step_hyp_48100) h_eq_hyp_9068).symm
  · have hc : g' 1 0 = -g 1 0 := by rw [← _root_.inv_inj, inv_neg, hβ]
    have ha : g' 0 0 = -g 0 0 := by
      rw [hc, div_neg, eq_neg_iff_add_eq_zero, ← add_div, div_eq_zero_iff] at hq
      rcases hq with hq | hq
      · linear_combination hq
      · exact absurd hq h_step_hyp_48100
    have hng := abelian_heights_mem_of_matrix_zmod_lem_2              hg
    refine Or.inr ⟨(hinj p hp J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 (-g) hng g' hg' ?_ ?_).symm, ?_⟩
    · simp [Matrix.SpecialLinearGroup.coe_neg, ha]
    · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
    · rw [hβ, neg_smul, ← smul_neg] at h_eq_hyp_9068
      have := (smul_right_injective _ (inv_ne_zero h_step_hyp_48100) h_eq_hyp_9068)
      rw [this, neg_neg]

end Arithmetic2.Variants.MatrixLinearNs12
