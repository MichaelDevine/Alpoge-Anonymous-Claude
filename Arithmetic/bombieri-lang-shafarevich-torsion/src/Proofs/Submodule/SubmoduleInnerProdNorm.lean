import Proofs.Submodule.SubmoduleLinIndepLinearMapMem
import Proofs.Matrix.MatrixDetSubmoduleEq6

namespace aux_sym_5167.aux_sym_10058
open scoped InnerProductSpace
open InnerProductSpace Submodule

theorem aux_lem_12770 : submoduleLinIndepInnerProdDef_3 := by
  intro E _ _ d b ρ hb h_step_49685 hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have h_step_32804 : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have h_step_19072 := norm_finset_le_of_lin_indep_lem b hb h_step_49685 i j hij
  rw [hm, h_step_32804] at h_step_19072
  obtain ⟨y, h_step_749, hy0, h_step_9959, h_step_33460⟩ := norm_finset_ne_zero_of_lin_indep_lem b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have h_step_8699 : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) h_step_8699.ne').mp key
  have h1 := hρ y h_step_749 hy0 h_step_9959
  have h_step_4685 : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have h_step_23904 : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith

end aux_sym_5167.aux_sym_10058
