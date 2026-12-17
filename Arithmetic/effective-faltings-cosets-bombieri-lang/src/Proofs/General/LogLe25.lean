import Proofs.NumberField.NumberFieldMvpolyPoly93

namespace aux_sym_5167.AuxNs409.AuxNs3282

private theorem log_le_lem_176 (r n : ℕ) : Real.log (auxDef_1875 r n) ≤ r * ((auxDef_811 r n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (auxDef_811 r n : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  unfold auxDef_1875
  push_cast
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

private theorem log_le_lem_350 (r n : ℕ) (hn : 1 ≤ n) (hr : r + 1 ≤ n) :
    Real.log (((n + 1) ^ r * auxDef_7239 n : ℕ) : ℝ) ≤ 2 * n * (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold auxDef_7239
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem aux_lem_6455 : logDef_27 := by
  intro r n hn hr
  have hR : (1 : ℝ) ≤ auxDef_1875 r n := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK : (1 : ℝ) ≤ (((n + 1) ^ r * auxDef_7239 n : ℕ) : ℝ) := by
    have : 1 ≤ (n + 1) ^ r * auxDef_7239 n :=
      Nat.one_le_iff_ne_zero.mpr (by unfold auxDef_7239; positivity)
    exact_mod_cast this
  have h_step_35672 := log_le_lem_176 r n
  have h_step_10913 := log_le_lem_350 r n hn hr
  have h_step_33487 : 0 ≤ Real.log (auxDef_1875 r n) := Real.log_nonneg hR
  unfold auxDef_1556
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  set K : ℝ := (((n + 1) ^ r * auxDef_7239 n : ℕ) : ℝ)
  have h1 : (auxDef_1875 r n : ℝ) * Real.log (auxDef_1875 r n) ≤ auxDef_1875 r n * (r * ((auxDef_811 r n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h_step_35672 (by positivity)
  have h2 : ((r * auxDef_2815 r n * auxDef_1875 r n : ℕ) : ℝ) * Real.log K ≤
      ((r * auxDef_2815 r n * auxDef_1875 r n : ℕ) : ℝ) * (2 * n * (n + 1)) :=
    mul_le_mul_of_nonneg_left h_step_10913 (by positivity)
  push_cast at h1 h2 ⊢
  linarith

end aux_sym_5167.AuxNs409.AuxNs3282
