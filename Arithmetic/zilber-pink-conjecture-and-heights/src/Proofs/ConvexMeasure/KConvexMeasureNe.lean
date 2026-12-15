import Mathlib
import Proofs.CoreArithmetic.KNormEq240

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem convex_measure_ne_zero_lem_46 (h0 : ConvexMeasureNs1902) {z : ℂ} (h : 12 ≤ z.im) : absDef_232 z ≠ 0 := by
  intro e
  have := norm_le_lem_614 h0 h
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem inj (h0 : ConvexMeasureNs1902) {z w : ℂ} (hz : 12 < z.im) (hw : 12 < w.im) (hr : |z.re - w.re| < 2)
    (e : coreArithmeticDef_14 z = coreArithmeticDef_14 w) : z = w := by
  have cS : Convex ℝ {c : ℂ | 12 < c.im} := convex_halfSpace_im_gt 12
  have mvpoly_poly_deriv_exists_lem_18 : ‖absDef_232 w - absDef_232 z‖ ≤ 1 / 10 ^ 20 * ‖w - z‖ :=
    cS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun c => coreArithmeticDef_1614 / 3 * PolynomialRingsNs360.complexAnalyticDef_42 (c / 6) ^ 2 * (coreArithmeticDef_14 c - coreArithmeticDef_2286 c * coreArithmeticDef_2204 c))
      (fun c hc => (has_deriv_prop_lem_30 h0 (show 0 < c.im by have : 12 < c.im := hc; linarith)).hasDerivWithinAt)
      (fun c hc => norm_le_lem_42 h0 (le_of_lt hc)) hz hw
  have core_arithmetic_eq_zero_lem_70 := norm_le_lem_614 h0 hz.le
  have tensorPower := norm_le_lem_614 h0 hw.le
  have h_eq_hyp_3114 := convex_measure_ne_zero_lem_46 h0 hz.le
  have core_arithmetic_eq_lem_12000 := convex_measure_ne_zero_lem_46 h0 hw.le
  have matrixLinearDef_936 : coreArithmeticDef_14 z ≠ 0 := by
    intro k
    apply h_eq_hyp_3114
    simp [absDef_232, k]
  have x1 : ∀ c, PolynomialRingsNs360.complexAnalyticDef_42 (c / 6) ^ 2 = Complex.exp (coreArithmeticDef_1614 * c / 3) := fun c => by
    show Complex.exp (2 * Real.pi * Complex.I * (c / 6)) ^ 2 = Complex.exp (coreArithmeticDef_1614 * c / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [coreArithmeticDef_1614]
    push_cast
    ring
  have key : Complex.exp (coreArithmeticDef_1614 * (w - z) / 3) = absDef_232 w / absDef_232 z := by
    rw [show coreArithmeticDef_1614 * (w - z) / 3 = coreArithmeticDef_1614 * w / 3 - coreArithmeticDef_1614 * z / 3 by ring, Complex.exp_sub, ← x1, ← x1]
    simp only [absDef_232]
    rw [← e, mul_div_mul_left _ _ matrixLinearDef_936]
  have h_norm_le_hyp_28 : (99 / 100 : ℝ) ≤ ‖absDef_232 z‖ := by linarith [norm_le_lem_622 core_arithmetic_eq_zero_lem_70]
  set η := absDef_232 w / absDef_232 z - 1 with hη
  have h_step_hyp_41670 : η = (absDef_232 w - absDef_232 z) / absDef_232 z := by rw [hη]; field_simp
  have h_norm_le_hyp_56 : ‖η‖ ≤ 1 / 2 := by
    rw [h_step_hyp_41670, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le (absDef_232 w - 1) (absDef_232 z - 1)
    rw [show absDef_232 w - 1 - (absDef_232 z - 1) = absDef_232 w - absDef_232 z by ring] at this
    linarith
  have h_norm_le_hyp_86 : ‖η‖ ≤ 2 / 10 ^ 20 * ‖w - z‖ := by
    rw [h_step_hyp_41670, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - z)]
  have core_arithmetic_eq_lem_15176 : ‖Complex.log (1 + η)‖ ≤ 3 / 2 * ‖η‖ := Complex.norm_log_one_add_half_le_self h_norm_le_hyp_56
  have ev : Complex.exp (Complex.log (1 + η)) = 1 + η := Complex.exp_log (by
    rw [hη, add_sub_cancel]; exact div_ne_zero core_arithmetic_eq_lem_12000 h_eq_hyp_3114)
  have norm_sum_le_lem_4 : Complex.exp (coreArithmeticDef_1614 * (w - z) / 3) = Complex.exp (Complex.log (1 + η)) := by
    rw [key, ev, hη]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 norm_sum_le_lem_4
  set v := Complex.log (1 + η)
  have matrix_exists_lem_118 : (coreArithmeticDef_1614 * (w - z) / 3).im = 2 * Real.pi * (w.re - z.re) / 3 := by
    simp [coreArithmeticDef_1614]
    try ring
  have h_eq_hyp_9512 : (v + n * (2 * Real.pi * Complex.I)).im = v.im + 2 * Real.pi * n := by
    simp
    try ring
  have h1 : 2 * Real.pi * (w.re - z.re) / 3 = v.im + 2 * Real.pi * n := by rw [← matrix_exists_lem_118, ← h_eq_hyp_9512, hn]
  have h_abs_le_hyp_182 : |v.im| ≤ 3 / 4 := (Complex.abs_im_le_norm v).trans (by linarith)
  have core_arithmetic_ne_zero_lem_70 := Real.pi_gt_three
  have linear_recurrence_eq_lem_486 : |(n : ℝ) - (w.re - z.re) / 3| ≤ 1 / 8 := by
    have a : |2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3)| ≤ 3 / 4 := by
      rw [show 2 * Real.pi * ((n : ℝ) - (w.re - z.re) / 3) = -v.im by linarith, abs_neg]
      exact h_abs_le_hyp_182
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at a
    nlinarith [abs_nonneg ((n : ℝ) - (w.re - z.re) / 3)]
  have a1 := abs_le.1 linear_recurrence_eq_lem_486
  have a2 := abs_lt.1 hr
  have n1 : (n : ℝ) < 1 := by linarith
  have polynomial_rings_not_lem_24 : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast polynomial_rings_not_lem_24
    omega
  rw [n0, Int.cast_zero, zero_mul, add_zero] at hn
  have u1 : ‖coreArithmeticDef_1614 * (w - z) / 3‖ = ‖coreArithmeticDef_1614‖ / 3 * ‖w - z‖ := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    ring
  have core_arithmetic_eq_lem_20322 : 2 * ‖w - z‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by
    have := norm_le_lem_332
    have b : ‖coreArithmeticDef_1614 * (w - z) / 3‖ ≤ 3 / 10 ^ 20 * ‖w - z‖ := by rw [hn]; linarith
    rw [u1] at b
    nlinarith [norm_nonneg (w - z)]
  have : ‖w - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

def hasDerivDef_8 (z : ℂ) : ℂ := (coreArithmeticDef_14 z)⁻¹

theorem has_deriv_prop_lem_28 (h0 : ConvexMeasureNs1902) {z : ℂ} (hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4) (hn : coreArithmeticDef_14 z ≠ 0) :
    HasDerivAt hasDerivDef_8 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (coreArithmeticDef_2204 z * hasDerivDef_8 z * hasDerivDef_8 z / 3)) z := by
  have k := (h0.1 z hz).2.2.2.2.2.1.inv hn
  refine k.congr_deriv ?_
  simp only [hasDerivDef_8]
  field_simp
  try ring

theorem convex_measure_prop_lem_706 (h0 : ConvexMeasureNs1902) (hd : DerivStruct2) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ PolynomialRingsNs360.MatrixLinearNs4) (hi : InjOn coreArithmeticDef_14 U)
    (hn2 : ∀ z ∈ U, coreArithmeticDef_14 z ≠ 0) (hn3 : ∀ z ∈ U, coreArithmeticDef_2204 z ≠ 0) : CoreArithmeticNs228 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 9 := by
  have P := core_arithmetic_prop_lem_848 h0 hd hU hs (Or.inl ⟨hi, hn3⟩)
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ z ∈ U, HasDerivAt hasDerivDef_8 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (coreArithmeticDef_2204 z * hasDerivDef_8 z * hasDerivDef_8 z / 3)) z :=
    fun z hz => has_deriv_prop_lem_28 h0 (hs hz) (hn2 z hz)
  have h_diff_on_diff_hyp_2 : DifferentiableOn ℂ hasDerivDef_8 U := fun z hz => (mvpoly_poly_tot_deg_le_lem_236 z hz).differentiableAt.differentiableWithinAt
  have finrank_det_le_of_submodule_matrix_lem : (coreArithmeticDef_2084 U).G ⊆ ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8).G := fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, MatrixLinearNs2040 (coreArithmeticDef_2084 U) d f → MatrixLinearNs2040 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) d f :=
    fun hf => CoreArithmeticNs820.up (C := coreArithmeticDef_2084 U) (D := (coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) subset_rfl finrank_det_le_of_submodule_matrix_lem hf
  have core_arithmetic_eq_zero_lem_70 : IsCoreArithmeticEqPred2632 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 1 hasDerivDef_8 := core_arithmetic_iff_lem_1048.2 ⟨MatrixLinearNs2040.gen (mem_insert _ _),
    MatrixLinearNs2040.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  have h_step_hyp_10954 : IsCoreArithmeticEqPred2632 ((coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) 1 coreArithmeticDef_2204 := fun l => u (core_arithmetic_ne_zero_lem_70 U l)
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, fun g hg => finrank_det_le_of_submodule_matrix_lem hg⟩
  · rintro g (rfl | rfl | hg)
    exacts [core_arithmetic_eq_of_diff_on_diff_lem hU h_diff_on_diff_hyp_2, core_arithmetic_eq_of_diff_on_diff_lem_4 hU h_diff_on_diff_hyp_2, P.smooth.2 g hg]
  · have x1 := core_arithmetic_eq_lem_19688 (C := coreArithmeticDef_2084 U) (f := coreArithmeticDef_14) (by simp [coreArithmeticDef_2084]) (by simp [coreArithmeticDef_2084])
    exact (hd.2.2 (coreArithmeticDef_2084 U) 5 2 P.smooth P.base).2.1 hasDerivDef_8 (fun p => coreArithmeticDef_14 p.1 * p.2 - 1) (core_arithmetic_prop_of_diff_on_diff_lem_2 hU h_diff_on_diff_hyp_2)
      (core_arithmetic_eq_lem_25582 (core_arithmetic_eq_lem_146 x1 has_deriv_eq_lem_24) (core_arithmetic_eq_lem_9790 2 1)) fun z hz => ⟨by simp [hasDerivDef_8, hn2 z hz], coreArithmeticDef_14 z, hn2 z hz,
        ((hasDerivAt_id (hasDerivDef_8 z)).const_mul (coreArithmeticDef_14 z) |>.sub_const 1).congr_deriv (by simp)⟩
  · have a := deriv_eq_of_has_deriv_lem_12 (D := (coreArithmeticDef_2084 U).matrix_linear_eventually_lem_2 hasDerivDef_8) (α := 3) (fun z hz => ⟨(h0.1 z (hs hz)).1, mvpoly_poly_tot_deg_le_lem_236 z hz⟩)
      (core_arithmetic_subset_lem_40 (fun z => by ring) (core_arithmetic_eq_lem_1006 (le_refl 3) (core_arithmetic_eq_lem_146 (core_arithmetic_eq_lem_146 (core_arithmetic_eq_lem_146 h_step_hyp_10954 core_arithmetic_eq_zero_lem_70) core_arithmetic_eq_zero_lem_70) (core_arithmetic_eq_lem_9790 0 (1 / 3)))))
    rintro g (rfl | rfl | hg) e
    exacts [(a e).1, (a e).2, u (P.fr g hg e)]

end CoreArithmeticNs2978

end

end MatrixLinearNs610.K
