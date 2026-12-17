module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2966.AuxNs4248

theorem log_le_lem_550 : ∃ C : ℝ, 0 < C ∧ ∀ R Θ aux_sym_9065 : ℝ, 1 ≤ R → 0 ≤ Θ → 100 ≤ aux_sym_9065 →
    ∃ ν : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ ν ∧
      8 + ν * aux_sym_9065 * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
        C * aux_sym_9065 * R * Real.log (2 * R * (1 + Θ)) ^ 2 := by
  refine ⟨200, by norm_num, ?_⟩
  intro R Θ aux_sym_9065 hR hΘ hc
  have h_step_12408 : (0 : ℝ) ≤ R := by linarith
  have h_step_11209 : 0 ≤ R * Θ := mul_nonneg h_step_12408 hΘ
  set Y := 3 * R * (1 + Θ) with hY
  set X := 2 * R * (1 + Θ) with hX
  have h_step_35208 : 3 ≤ Y := by rw [hY]; nlinarith
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have h_step_48149 : 0 < Y := by linarith
  have h_step_24650 : 0 < X := by linarith
  have hYX : Y ≤ 2 * X := by rw [hY, hX]; nlinarith
  have hex : ∃ n : ℕ, Y ^ 2 ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y ^ 2) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  obtain ⟨ν, hν, h_step_19520⟩ : ∃ ν : ℕ, Y ^ 2 ≤ 2 ^ ν ∧ ∀ m < ν, ¬ Y ^ 2 ≤ 2 ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have h_step_12390 : ν ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hν
    nlinarith
  have aux_sym_10764 : (2 : ℝ) ^ ν ≤ 2 * Y ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    have hk := h_step_19520 k (by omega)
    push_neg at hk
    rw [pow_succ]
    linarith
  refine ⟨ν, hν, ?_⟩
  have ha : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have aux_sym_8854 : Real.log 2 ≤ Real.log X := (Real.log_le_log_iff (by norm_num) h_step_24650).2 hX2
  have h_step_17229 : 0 ≤ Real.log X := by linarith
  have h_step_8188 : Real.log Y ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) h_step_24650.ne']
    exact (Real.log_le_log_iff h_step_48149 (by linarith)).2 hYX
  have h_step_35533 : (ν : ℝ) * Real.log 2 ≤ 3 * Real.log 2 + 2 * Real.log X := by
    have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).2 aux_sym_10764
    rw [Real.log_mul (by norm_num) (pow_pos h_step_48149 2).ne', Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hK : Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤ 8 * Real.log X := by
    have he : (2 : ℝ) ^ (ν + 1) * (3 * R) * (1 + Θ) = 2 * 2 ^ ν * Y := by rw [hY]; ring
    rw [he, Real.log_mul (by positivity) h_step_48149.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have h_step_51379 : (ν : ℝ) * Real.log X ≤ 7.25 * Real.log X ^ 2 := by
    have h1 : (ν : ℝ) * Real.log 2 * Real.log X ≤ (3 * Real.log 2 + 2 * Real.log X) * Real.log X :=
      mul_le_mul_of_nonneg_right h_step_35533 h_step_17229
    have h2 : (ν : ℝ) * Real.log X * 0.6931471803 ≤ (ν : ℝ) * Real.log X * Real.log 2 :=
      mul_le_mul_of_nonneg_left ha.le (by positivity)
    have h3 : Real.log 2 * Real.log X ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_right aux_sym_8854 h_step_17229
    nlinarith
  have hP : (100 : ℝ) ≤ aux_sym_9065 * R := by nlinarith
  have aux_sym_7560 : (0.48 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
  have hPl : (100 : ℝ) * 0.48 ≤ aux_sym_9065 * R * Real.log X ^ 2 :=
    mul_le_mul hP aux_sym_7560 (by norm_num) (by linarith)
  have hA : (ν : ℝ) * aux_sym_9065 * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
      (ν : ℝ) * aux_sym_9065 * (3 * R) * (8 * Real.log X) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hB : aux_sym_9065 * R * ((ν : ℝ) * Real.log X) ≤ aux_sym_9065 * R * (7.25 * Real.log X ^ 2) :=
    mul_le_mul_of_nonneg_left h_step_51379 (by linarith)
  nlinarith

end aux_sym_10207.AuxNs2966.AuxNs4248
