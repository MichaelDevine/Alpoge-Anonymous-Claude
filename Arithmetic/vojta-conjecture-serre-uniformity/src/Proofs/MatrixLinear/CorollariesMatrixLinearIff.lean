module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma matrix_linear_iff_lem_1174 (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hden : ((g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
      Complex.I_im, mul_one, sub_self, zero_add, zero_re, Int.cast_eq_zero, add_im, mul_im,
      add_zero, zero_im] at h1 h2
    rw [h1, h2] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_I]
  simp only [eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, Complex.ext_iff]
  simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
    Complex.I_im, mul_one, sub_self, zero_add, zero_mul, add_im, mul_im, add_zero, one_mul,
    zero_sub, Int.cast_inj]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by exact_mod_cast h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h2, h1⟩

private lemma matrix_linear_iff_lem_1006 (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔
      g ∈ ({1, -1, ModularGroup.S, -ModularGroup.S} : Finset SL(2, ℤ)) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨matrix_det_le_of_cont_lem, hbc⟩ := (matrix_linear_iff_lem_1174 g).1 h
    have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    rw [← matrix_det_le_of_cont_lem, hbc] at diff_det_eq_of_matrix_lem_6
    have polynomial_rings_lt_lem_106 : g 0 0 ≤ 1 := by nlinarith [sq_nonneg (g 1 0)]
    have matrix_linear_eq_lem_2406 : -1 ≤ g 0 0 := by nlinarith [sq_nonneg (g 1 0)]
    have hc1 : g 1 0 ≤ 1 := by nlinarith [sq_nonneg (g 0 0)]
    have norm_le_lem_26 : -1 ≤ g 1 0 := by nlinarith [sq_nonneg (g 0 0)]
    have schemes_curves_eq_lem_3492 : ∀ M : SL(2, ℤ), M 0 0 = g 0 0 → M 0 1 = g 0 1 → M 1 0 = g 1 0 →
        M 1 1 = g 1 1 → g = M := by
      intro M h_step_hyp_49946 matrix_linear_le_lem_662 h_step_hyp_48100 h_step_hyp_13094
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094]
    interval_cases hA : g 0 0 <;> interval_cases hC : g 1 0 <;> simp at diff_det_eq_of_matrix_lem_6
    · exact Or.inr (Or.inl (schemes_curves_eq_lem_3492 _ (by simp) (by simp [hbc]) (by simp) (by simp [← matrix_det_le_of_cont_lem])))
    · exact Or.inr (Or.inr (Or.inr (schemes_curves_eq_lem_3492 _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← matrix_det_le_of_cont_lem]))))
    · exact Or.inr (Or.inr (Or.inl (schemes_curves_eq_lem_3492 _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← matrix_det_le_of_cont_lem]))))
    · exact Or.inl (schemes_curves_eq_lem_3492 _ (by simp) (by simp [hbc]) (by simp) (by simp [← matrix_det_le_of_cont_lem]))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul]
    · rw [matrix_linear_iff_lem_1174, ModularGroup.coe_S]; simp
    · rw [ModularGroup.SL_neg_smul, matrix_linear_iff_lem_1174, ModularGroup.coe_S]; simp

theorem card_eq_lem_30 :
    Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.I = UpperHalfPlane.I} = 4 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight matrix_linear_iff_lem_1006), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

end Corollaries
