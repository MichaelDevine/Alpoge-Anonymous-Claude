module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2
public import Proofs.ComplexAnalytic.CorollariesAbsMem252

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem core_arithmetic_eq_lem_6858 : IsAbelianHeightsLePred22 := by
  intro C hC h_step_hyp_57512 h_step_hyp_15638 hLP h_le_hyp_1434 h_mem_hyp_3946 h_step_hyp_52294
  obtain ⟨U, b', val_fld_4958, polynomial_rings_le_lem_644, h_lt_hyp_20, h_le_hyp_8378⟩ := hLP
  have zmodDef_324 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hmax : max (C : ℝ) 1 = C := max_eq_left zmodDef_324
  intro M w hM hw hinv m γ hinj
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_le_hyp_11368 : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_le_hyp_13354 : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log ((C : ℝ) / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_le_hyp_11368).trans zmodDef_324))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_le_hyp_13354)
    refine h_step_hyp_52294 C hC M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact ComplexAnalyticNs124.analytic_prop_of_has_sum_norm_lem ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_le_hyp_2440 : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_le_hyp_1434 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_le_hyp_2440
  obtain ⟨Y, h_mem_hyp_2608, h_le_hyp_11368, h_step_hyp_56102⟩ := core_arithmetic_ne_zero_of_poly_lem_2 M hM B hB0
  have h_lt_hyp_2004 : 0 < Y := lt_of_lt_of_le (by positivity) h_mem_hyp_2608
  obtain ⟨K₀, hK₀, hK⟩ := norm_abs_le_of_poly_lem M hM Y h_lt_hyp_2004 B
    fun τ hτ ↦ (h_step_hyp_56102 τ hτ).2
  obtain ⟨matrix_linear_exists_lem_1118, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨MatrixLinearNs1958, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine h_step_hyp_52294 C hC M m Y (log 3 + 2 * log m + 2 * log (max matrix_linear_exists_lem_1118 1 ^ m * max MatrixLinearNs1958 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM h_mem_hyp_2608 h_le_hyp_11368 fun D hD ↦ ?_
  have key := ComplexAnalyticNs124.complex_analytic_prop_of_has_sum_norm_lem_2 h_step_hyp_57512 h_step_hyp_15638 h_mem_hyp_3946 (C : ℝ) U b' val_fld_4958 polynomial_rings_le_lem_644 h_lt_hyp_20 h_le_hyp_8378 M hM w u b
    hu hwu hb hinv m hm γ hinj B A hB0 hA hAB Y h_mem_hyp_2608 h_le_hyp_11368 K₀ hK₀ hK (max matrix_linear_exists_lem_1118 1) (max MatrixLinearNs1958 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD
  rw [hmax] at key
  exact key

end Corollaries
