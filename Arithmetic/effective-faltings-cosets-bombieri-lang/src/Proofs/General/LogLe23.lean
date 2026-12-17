module
public import Proofs.Polynomial.PolyExpLog

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

open Real

namespace AuxNs5551

theorem log_le_lem_679 {H : ℝ} (hH : 2 ≤ H) : 1 + log H ≤ 3 * log H := by
  have h2 : log 2 ≤ log H := Real.log_le_log (by norm_num) hH
  have h2' := Real.log_two_gt_d9
  linarith

theorem aux_lem_33159 {q A n : ℕ} {H : ℝ} (hH : 2 ≤ H) :
    ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ ((3 * q * A : ℕ) : ℝ) * log H := by
  have hL := log_le_lem_679 hH
  have aux_sym_5417 : 0 ≤ log H := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ 1 + log H := by linarith
  have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ q * A * (1 + log H) := by
        gcongr
        linarith
    _ ≤ q * A * (3 * log H) := by gcongr
    _ = ((3 * q * A : ℕ) : ℝ) * log H := by push_cast; ring

end AuxNs5551

open AuxNs5551 in
theorem aux_lem_9045 : AuxNs5551 := by
  intro q H A n hH
  have h_step_47210 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have h_step_41758 : (0 : ℝ) < H := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h_step_41758, mul_comm (log (H : ℝ))]
  exact Real.exp_le_exp.mpr (aux_lem_33159 h_step_47210)

end aux_sym_5167.AuxNs6011.AuxNs3439
