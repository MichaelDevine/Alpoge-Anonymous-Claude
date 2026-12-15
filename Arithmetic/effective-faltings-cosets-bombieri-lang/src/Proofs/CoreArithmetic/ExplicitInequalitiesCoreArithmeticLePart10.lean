module
public import Proofs.LinearRecurrence.ExplicitInequalitiesCoreArithmeticNs2778

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

open Real

namespace CoreArithmeticNs3252

theorem core_arithmetic_le_lem_5248 {H : ℝ} (hH : 2 ≤ H) : 1 + log H ≤ 3 * log H := by
  have h2 : log 2 ≤ log H := Real.log_le_log (by norm_num) hH
  have h2' := Real.log_two_gt_d9
  linarith

theorem core_arithmetic_le_lem_6780 {q A n : ℕ} {H : ℝ} (hH : 2 ≤ H) :
    ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ ((3 * q * A : ℕ) : ℝ) * log H := by
  have hL := core_arithmetic_le_lem_5248 hH
  have diff_on_diff_exists_lem_8 : 0 ≤ log H := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ 1 + log H := by linarith
  have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ q * A * (1 + log H) := by
        gcongr
        linarith
    _ ≤ q * A * (3 * log H) := by gcongr
    _ = ((3 * q * A : ℕ) : ℝ) * log H := by push_cast; ring

end CoreArithmeticNs3252

open CoreArithmeticNs3252 in
theorem core_arithmetic_le_lem_1902 : CoreArithmeticNs3252 := by
  intro q H A n hH
  have h_lt_hyp_1960 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have h_norm_lt_hyp_74 : (0 : ℝ) < H := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h_norm_lt_hyp_74, mul_comm (log (H : ℝ))]
  exact Real.exp_le_exp.mpr (core_arithmetic_le_lem_6780 h_lt_hyp_1960)

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
