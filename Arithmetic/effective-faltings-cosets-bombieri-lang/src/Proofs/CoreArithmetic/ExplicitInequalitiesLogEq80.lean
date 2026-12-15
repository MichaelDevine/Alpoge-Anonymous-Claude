module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrence126

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

namespace CoreArithmeticNs1422

theorem log_eq_lem_80 (r H A : ℕ) :
    Real.log (linearRecurrenceDef_126 r H A) =
      (16 * r * (A + 1) : ℝ) * (Real.log 3 + Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)) := by
  have hP : (((r + 1) * (H + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((linearRecurrenceDef_126 r H A : ℕ) : ℝ) =
      (3 * (((r + 1) * (H + 1) : ℕ) : ℝ)) ^ (16 * r * (A + 1)) := by
    simp only [linearRecurrenceDef_126]
    push_cast
    ring
  rw [hcast, Real.log_pow, Real.log_mul (by norm_num) hP]
  push_cast
  ring

theorem log_lt_lem_20 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_le_lem_1116 (r H : ℕ) : 0 ≤ Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) := by
  apply Real.log_nonneg
  have : (1 : ℕ) ≤ (r + 1) * (H + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

end CoreArithmeticNs1422

open CoreArithmeticNs1422 in
theorem core_arithmetic_eq_lem_17834 : CoreArithmeticNs1422 := by
  intro r H A hr
  rw [log_eq_lem_80]
  have h3 := log_lt_lem_20
  have hP := log_le_lem_1116 r H
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : (0 : ℝ) ≤ A := by positivity
  set ArtinGaloisNs1838 := Real.log 3
  set IsMatrixLinearIffPred88 := Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)
  set L2 := Real.log 2
  constructor
  · nlinarith [mul_nonneg hA hP, mul_nonneg (mul_nonneg hA hP) (sub_nonneg.mpr hr'),
      mul_nonneg hA (sub_nonneg.mpr hr'), mul_le_mul_of_nonneg_left h3.le (mul_nonneg (by linarith : (0:ℝ) ≤ r) hA),
      mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ 0.7 - L2),
      mul_pos (by linarith : (0:ℝ) < r) (by linarith : (0:ℝ) < ArtinGaloisNs1838)]
  · nlinarith [mul_nonneg hP (sub_nonneg.mpr hr'), mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ ArtinGaloisNs1838 + IsMatrixLinearIffPred88),
      mul_le_mul_of_nonneg_left h3.le (by linarith : (0:ℝ) ≤ r)]

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
