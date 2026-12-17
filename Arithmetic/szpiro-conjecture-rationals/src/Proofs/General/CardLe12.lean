module
public import Proofs.Computability.CoprimeComputableFinset2

@[expose] public section

namespace AuxNs3019.AuxNs2509

private theorem aux_le_lem_10306 {Z : ℝ} (aux_sym_5944 : 0 < Z) (hZ' : Z ≤ 6912) :
    1 / 5 ≤ Z ^ (-(1 : ℝ) / 6) := by
  have h : Z ^ ((1 : ℝ) / 6) ≤ 5 :=
    calc Z ^ ((1 : ℝ) / 6) ≤ ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow aux_sym_5944.le (by norm_num; linarith) (by norm_num)
      _ = 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [neg_div, Real.rpow_neg aux_sym_5944.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos aux_sym_5944 _) h

private theorem aux_eq_lem_4231 (B : ℤ) : auxDef_6541 0 B = 1 := by
  simp [auxDef_6541, auxDef_4728]

private theorem aux_eq_lem_6735 {A : ℤ} (hA : A ≠ 0) : auxDef_6541 A 0 = 1728 := by
  have h : auxDef_4728 A 0 = 1728 := by
    rw [auxDef_4728, aux_sym_2112]
    push_cast
    field_simp
    ring
  rw [auxDef_6541, h]
  rfl

theorem aux_lem_11080 : auxDef_6160 := by
  intro C₁ C₂ h_step_40194 h_step_53000 aux_sym_5952 n X Z hX aux_sym_5944 S hS
  have h_step_13827 : 0 < Z := by linarith
  have hXZ : 0 ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by positivity
  simp only [auxDef_12471]
  push_cast
  rcases le_or_gt Z 6912 with h_step_44884 | h_step_40506
  · have hcard := h_step_53000 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    have aux_sym_5406 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have h_step_36200 := aux_le_lem_10306 h_step_13827 h_step_44884
    have aux_sym_3753 : 1 ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by linarith
    calc (S.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := hcard
      _ ≤ C₂ n * (X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6))) := by
          gcongr
          exact aux_sym_5406.trans (le_mul_of_one_le_right (by positivity) aux_sym_3753)
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₁ n)) hXZ]
  · have h_step_16059 : ∀ q ∈ S, auxDef_10215 X (Z / 6912) q.1 q.2 := by
      intro q hq
      obtain ⟨h_step_23599, hD, hN, hj⟩ := hS q hq
      have hA : q.1 ≠ 0 := by
        intro h
        rw [h, aux_eq_lem_4231] at hj
        push_cast at hj
        linarith
      have hB : q.2 ≠ 0 := by
        intro h
        rw [h, aux_eq_lem_6735 hA] at hj
        push_cast at hj
        linarith
      refine ⟨h_step_23599, hA, hB, hD, hN, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      calc Z ≤ auxDef_6541 q.1 q.2 := hj
        _ ≤ ((6912 * aux_sym_3874 q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast aux_sym_5952 q.1 q.2 hD
        _ = aux_sym_3874 q.1 q.2 * 6912 := by push_cast; ring
    have hcard :=
      h_step_40194 n X (Z / 6912) hX (by rw [le_div_iff₀ (by norm_num)]; linarith) S h_step_16059
    have h_step_36200 := aux_le_lem_10306 (Z := 6912) (by norm_num) le_rfl
    have h_step_28710 : 0 ≤ Z ^ (-(1 : ℝ) / 6) := by positivity
    have hc : (Z / 6912) ^ (-(1 : ℝ) / 6) ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by
      rw [Real.div_rpow h_step_13827.le (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h_step_36200 h_step_28710]
    calc (S.card : ℝ)
        ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (Z / 6912) ^ (-(1 : ℝ) / 6) := hcard
      _ ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6)) := by gcongr
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₂ n)) hXZ]

end AuxNs3019.AuxNs2509
