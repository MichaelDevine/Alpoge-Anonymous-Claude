module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs1954

theorem log_le_lem_1034 : ∃ C : ℝ, 0 < C ∧ ∀ R Θ artinGaloisDef_1328 : ℝ, 1 ≤ R → 0 ≤ Θ → 100 ≤ artinGaloisDef_1328 →
    ∃ ν : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ ν ∧
      8 + ν * artinGaloisDef_1328 * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
        C * artinGaloisDef_1328 * R * Real.log (2 * R * (1 + Θ)) ^ 2 := by
  refine ⟨200, by norm_num, ?_⟩
  intro R Θ artinGaloisDef_1328 hR hΘ hc
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := by linarith
  have h_step_hyp_12692 : 0 ≤ R * Θ := mul_nonneg h_step_hyp_14068 hΘ
  set Y := 3 * R * (1 + Θ) with hY
  set X := 2 * R * (1 + Θ) with hX
  have h_step_hyp_39882 : 3 ≤ Y := by rw [hY]; nlinarith
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have h_lt_hyp_2004 : 0 < Y := by linarith
  have h_norm_lt_hyp_42 : 0 < X := by linarith
  have hYX : Y ≤ 2 * X := by rw [hY, hX]; nlinarith
  have hex : ∃ n : ℕ, Y ^ 2 ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y ^ 2) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  obtain ⟨ν, hν, h_step_hyp_22074⟩ : ∃ ν : ℕ, Y ^ 2 ≤ 2 ^ ν ∧ ∀ m < ν, ¬ Y ^ 2 ≤ 2 ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have h_lt_hyp_468 : ν ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hν
    nlinarith
  have mvpoly_poly_ideal_exists_lem_42 : (2 : ℝ) ^ ν ≤ 2 * Y ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    have hk := h_step_hyp_22074 k (by omega)
    push_neg at hk
    rw [pow_succ]
    linarith
  refine ⟨ν, hν, ?_⟩
  have ha : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have matrix_linear_ne_zero_lem_686 : Real.log 2 ≤ Real.log X := (Real.log_le_log_iff (by norm_num) h_norm_lt_hyp_42).2 hX2
  have h_ne_zero_hyp_608 : 0 ≤ Real.log X := by linarith
  have h_log_hyp_74 : Real.log Y ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) h_norm_lt_hyp_42.ne']
    exact (Real.log_le_log_iff h_lt_hyp_2004 (by linarith)).2 hYX
  have h_le_hyp_9968 : (ν : ℝ) * Real.log 2 ≤ 3 * Real.log 2 + 2 * Real.log X := by
    have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).2 mvpoly_poly_ideal_exists_lem_42
    rw [Real.log_mul (by norm_num) (pow_pos h_lt_hyp_2004 2).ne', Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hK : Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤ 8 * Real.log X := by
    have he : (2 : ℝ) ^ (ν + 1) * (3 * R) * (1 + Θ) = 2 * 2 ^ ν * Y := by rw [hY]; ring
    rw [he, Real.log_mul (by positivity) h_lt_hyp_2004.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have h_log_le_hyp_1116 : (ν : ℝ) * Real.log X ≤ 7.25 * Real.log X ^ 2 := by
    have h1 : (ν : ℝ) * Real.log 2 * Real.log X ≤ (3 * Real.log 2 + 2 * Real.log X) * Real.log X :=
      mul_le_mul_of_nonneg_right h_le_hyp_9968 h_ne_zero_hyp_608
    have h2 : (ν : ℝ) * Real.log X * 0.6931471803 ≤ (ν : ℝ) * Real.log X * Real.log 2 :=
      mul_le_mul_of_nonneg_left ha.le (by positivity)
    have h3 : Real.log 2 * Real.log X ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_right matrix_linear_ne_zero_lem_686 h_ne_zero_hyp_608
    nlinarith
  have hP : (100 : ℝ) ≤ artinGaloisDef_1328 * R := by nlinarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (0.48 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
  have hPl : (100 : ℝ) * 0.48 ≤ artinGaloisDef_1328 * R * Real.log X ^ 2 :=
    mul_le_mul hP polynomial_rings_mem_of_mvpoly_poly_lem_170 (by norm_num) (by linarith)
  have hA : (ν : ℝ) * artinGaloisDef_1328 * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
      (ν : ℝ) * artinGaloisDef_1328 * (3 * R) * (8 * Real.log X) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hB : artinGaloisDef_1328 * R * ((ν : ℝ) * Real.log X) ≤ artinGaloisDef_1328 * R * (7.25 * Real.log X ^ 2) :=
    mul_le_mul_of_nonneg_left h_log_le_hyp_1116 (by linarith)
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs1954
