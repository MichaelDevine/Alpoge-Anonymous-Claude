module
public import Proofs.Polynomial.PolyComplexNorm4

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

namespace AuxNs2480

theorem log_lem_28 (r H A : ℕ) :
    Real.log (auxDef_7264 r H A) =
      (16 * r * (A + 1) : ℝ) * (Real.log 3 + Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)) := by
  have hP : (((r + 1) * (H + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast : ((auxDef_7264 r H A : ℕ) : ℝ) =
      (3 * (((r + 1) * (H + 1) : ℕ) : ℝ)) ^ (16 * r * (A + 1)) := by
    simp only [auxDef_7264]
    push_cast
    ring
  rw [hcast, Real.log_pow, Real.log_mul (by norm_num) hP]
  push_cast
  ring

theorem log_lt_lem_13 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_le_lem_603 (r H : ℕ) : 0 ≤ Real.log (((r + 1) * (H + 1) : ℕ) : ℝ) := by
  apply Real.log_nonneg
  have : (1 : ℕ) ≤ (r + 1) * (H + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

end AuxNs2480

open AuxNs2480 in
theorem aux_lem_23144 : AuxNs2480 := by
  intro r H A hr
  rw [log_lem_28]
  have h3 := log_lt_lem_13
  have hP := log_le_lem_603 r H
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : (0 : ℝ) ≤ A := by positivity
  set aux_sym_6390 := Real.log 3
  set aux_sym_7822 := Real.log (((r + 1) * (H + 1) : ℕ) : ℝ)
  set L2 := Real.log 2
  constructor
  · nlinarith [mul_nonneg hA hP, mul_nonneg (mul_nonneg hA hP) (sub_nonneg.mpr hr'),
      mul_nonneg hA (sub_nonneg.mpr hr'), mul_le_mul_of_nonneg_left h3.le (mul_nonneg (by linarith : (0:ℝ) ≤ r) hA),
      mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ 0.7 - L2),
      mul_pos (by linarith : (0:ℝ) < r) (by linarith : (0:ℝ) < aux_sym_6390)]
  · nlinarith [mul_nonneg hP (sub_nonneg.mpr hr'), mul_nonneg (mul_nonneg hA (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ aux_sym_6390 + aux_sym_7822),
      mul_le_mul_of_nonneg_left h3.le (by linarith : (0:ℝ) ≤ r)]

end aux_sym_5167.AuxNs6011.AuxNs3439
