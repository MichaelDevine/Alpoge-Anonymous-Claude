module
public import Proofs.Weierstrass.MeasureWeierstrassComplex
public import Proofs.Polynomial.PolyPowerSeriesComplexMem

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem aux_lem_8793 : auxDef_2821 := by
  intro C hC h_step_50900 h_step_13802 hLP h_step_5293 h_step_50880 h_step_46287
  obtain ⟨U, b', aux_sym_8118, aux_sym_3777, h_step_832, h_step_29993⟩ := hLP
  have aux_sym_8794 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hmax : max (C : ℝ) 1 = C := max_eq_left aux_sym_8794
  intro M w hM hw hinv m γ hinj
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_step_40752 : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_step_48145 : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log ((C : ℝ) / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_step_40752).trans aux_sym_8794))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_step_48145)
    refine h_step_46287 C hC M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact AuxNs4400.complex_dist_of_norm_lem_2 ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_step_8946 : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_step_5293 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_step_8946
  obtain ⟨Y, h_step_33655, h_step_40752, h_step_49671⟩ := eval_ne_zero_of_poly_complex_lem M hM B hB0
  have h_step_48149 : 0 < Y := lt_of_lt_of_le (by positivity) h_step_33655
  obtain ⟨K₀, hK₀, hK⟩ := norm_eval_le_of_poly_lem_2 M hM Y h_step_48149 B
    fun τ hτ ↦ (h_step_49671 τ hτ).2
  obtain ⟨aux_sym_8085, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨aux_sym_7659, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine h_step_46287 C hC M m Y (log 3 + 2 * log m + 2 * log (max aux_sym_8085 1 ^ m * max aux_sym_7659 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM h_step_33655 h_step_40752 fun D hD ↦ ?_
  have key := AuxNs4400.log_le_of_poly_complex_lem h_step_50900 h_step_13802 h_step_50880 (C : ℝ) U b' aux_sym_8118 aux_sym_3777 h_step_832 h_step_29993 M hM w u b
    hu hwu hb hinv m hm γ hinj B A hB0 hA hAB Y h_step_33655 h_step_40752 K₀ hK₀ hK (max aux_sym_8085 1) (max aux_sym_7659 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD
  rw [hmax] at key
  exact key

end AuxNs3019
