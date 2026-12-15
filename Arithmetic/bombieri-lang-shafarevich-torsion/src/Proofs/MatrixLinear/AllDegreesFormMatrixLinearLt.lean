import Proofs.MatrixLinear.AllDegreesFormMatrixLinearMem
import Proofs.MatrixLinear.AllDegreesFormNormEq162

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

theorem matrix_linear_lt_lem_184 : LinIndepSubmoduleNormStruct2 := by
  intro E _ _ d b ρ hb h_step_hyp_56120 hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have h_card_eq_hyp_50 : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have h_step_hyp_21568 := norm_prod_le_of_lin_indep_lem b hb h_step_hyp_56120 i j hij
  rw [hm, h_card_eq_hyp_50] at h_step_hyp_21568
  obtain ⟨y, h_eq_hyp_114, hy0, h_step_hyp_11338, h_step_hyp_37882⟩ := norm_prod_exists_of_lin_indep_lem b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have h_lt_hyp_344 : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) h_lt_hyp_344.ne').mp key
  have h1 := hρ y h_eq_hyp_114 hy0 h_step_hyp_11338
  have h_lt_hyp_184 : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have h_finrank_le_hyp_74 : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith

end Arithmetic2.AllDegreesForm
