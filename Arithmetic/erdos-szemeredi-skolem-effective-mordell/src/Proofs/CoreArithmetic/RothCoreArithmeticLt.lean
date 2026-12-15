module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth

theorem core_arithmetic_lt_lem_312 : IsMatrixLinearLePred156 := by
  intro d K e t₀ k κ β η s L M IsSubmoduleAbsExistsPred58 G witt_subspace_eq_lem_1574 hs h_step_hyp_10500 h_le_hyp_5230 h_step_hyp_56530 hL h_le_hyp_11634 hM ht₀ h_step_hyp_41638 hlu hG hκ
  have h_le_hyp_332 : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast witt_subspace_eq_lem_1574
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have val_fld_2864 : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have h_eq_hyp_430 : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have h_le_hyp_7728 : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_56530 hK0, mul_nonneg he0 hs0]
  have val_fld_2332 : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg val_fld_2864 (mul_nonneg hs0 core_arithmetic_exists_lem_828), sub_nonneg.2 hM, mul_nonneg val_fld_2864 (sub_nonneg.2 h_le_hyp_5230)]
  have h_coeff_eq_hyp_6 : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * h_eq_hyp_430
  have h_le_hyp_15216 : (K : ℝ) * ((1 - η) * L) ≤ K * IsSubmoduleAbsExistsPred58 := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG val_fld_2864
  have key : (K : ℝ) * IsSubmoduleAbsExistsPred58 + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * IsSubmoduleAbsExistsPred58 - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL val_fld_2332]

end Arithmetic2.Roth
