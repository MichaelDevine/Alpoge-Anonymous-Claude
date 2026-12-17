module
public import Proofs.Matrix.MatrixDetTrace26

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix
open scoped MatrixGroups

namespace AuxNs533

theorem mem_of_matrix_zmod_lem_6 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodFinsetDef_7 J) : -g ∈ matrixZmodFinsetDef_7 J := by
  simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj] at hg ⊢
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (neg_eq_iff_eq_neg.mpr h)

theorem aux_sym_9518 {p : ℕ} [Fact p.Prime] {β β' : ZMod p} {v v' : Fin 3 → ZMod p}
    (aux_sym_6589 : v ⬝ᵥ v ≠ 0) (hlen : v' ⬝ᵥ v' = v ⬝ᵥ v) (h : β • v = β' • v') : β' = β ∨ β' = -β := by
  have hd : (β • v) ⬝ᵥ (β • v) = (β' • v') ⬝ᵥ (β' • v') := by rw [h]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hlen] at hd
  have hsq : β' ^ 2 = β ^ 2 := by
    apply mul_right_cancel₀ aux_sym_6589
    linear_combination -hd
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end AuxNs533

open AuxNs533 in
theorem aux_lem_33313 : AuxNs533 := by
  intro hinj p _ hp J aux_sym_6778 aux_sym_6395 g hg g' hg' v v' aux_sym_6589 hlen h_step_42554 h_step_42131 hq h_step_51869
  rcases aux_sym_9518 aux_sym_6589 hlen h_step_51869 with hβ | hβ
  · have hc : g' 1 0 = g 1 0 := _root_.inv_inj.mp hβ
    have ha : g' 0 0 = g 0 0 := by
      rw [hc] at hq
      exact ((div_left_inj' h_step_42554).mp hq).symm
    refine Or.inl ⟨(hinj p hp J aux_sym_6778 aux_sym_6395 g hg g' hg' ha.symm hc.symm).symm, ?_⟩
    rw [hβ] at h_step_51869
    exact (smul_right_injective _ (inv_ne_zero h_step_42554) h_step_51869).symm
  · have hc : g' 1 0 = -g 1 0 := by rw [← _root_.inv_inj, inv_neg, hβ]
    have ha : g' 0 0 = -g 0 0 := by
      rw [hc, div_neg, eq_neg_iff_add_eq_zero, ← add_div, div_eq_zero_iff] at hq
      rcases hq with hq | hq
      · linear_combination hq
      · exact absurd hq h_step_42554
    have hng := mem_of_matrix_zmod_lem_6              hg
    refine Or.inr ⟨(hinj p hp J aux_sym_6778 aux_sym_6395 (-g) hng g' hg' ?_ ?_).symm, ?_⟩
    · simp [Matrix.SpecialLinearGroup.coe_neg, ha]
    · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
    · rw [hβ, neg_smul, ← smul_neg] at h_step_51869
      have := (smul_right_injective _ (inv_ne_zero h_step_42554) h_step_51869)
      rw [this, neg_neg]

end aux_sym_5167.AuxNs105.aux_sym_66
