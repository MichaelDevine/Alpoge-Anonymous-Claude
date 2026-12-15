import Mathlib
import Proofs.ConvexMeasure.KConvexMeasureNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs2978

open CoreArithmeticNs820

theorem deriv_eq_of_has_deriv_lem_6 {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).re) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).re := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.reCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).re) =
      ⇑Complex.reCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem deriv_eq_of_has_deriv_lem_8 {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).im) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).im := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.imCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).im) =
      ⇑Complex.imCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem abs_le_lem_256 {g c d e : ℂ} (matrix_linear_mem_lem_2216 : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * matrix_linear_mem_lem_2216
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, matrix_linear_mem_lem_2216, norm_one]
  have polynomial_rings_not_lem_24 : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← polynomial_rings_not_lem_24]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem norm_eq_lem_216 {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem core_arithmetic_eq_lem_3242 (h0 : ConvexMeasureNs1902) (a : ℂ) {z : ℂ} (hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4) (hn : coreArithmeticDef_14 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * coreArithmeticDef_2286 w * (hasDerivDef_8 w * hasDerivDef_8 w))
      (coreArithmeticDef_2286 z * hasDerivDef_8 z ^ 2 * (1 + (z - a) * coreArithmeticDef_1614 * (coreArithmeticDef_660 z / 6 + 2 / 3 * (coreArithmeticDef_1016 z / coreArithmeticDef_482 z)))) z := by
  obtain ⟨s0, -, -, -, core_arithmetic_eq_lem_10620, -, -, -⟩ := h0.1 z hz
  have mvpoly_poly_tot_deg_le_lem_236 := has_deriv_prop_lem_28 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul core_arithmetic_eq_lem_10620).fun_mul (mvpoly_poly_tot_deg_le_lem_236.fun_mul mvpoly_poly_tot_deg_le_lem_236)
  refine k.congr_deriv ?_
  have q0 : coreArithmeticDef_482 z ≠ 0 := by
    intro q
    apply hn
    simp [coreArithmeticDef_14, q]
  simp only [hasDerivDef_8, coreArithmeticDef_14, coreArithmeticDef_2204, core_arithmetic_le_lem_14]
  field_simp
  ring

theorem has_deriv_eq_lem_62 (h0 : ConvexMeasureNs1902) (a : ℂ) {z : ℂ} (hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4) (hn : coreArithmeticDef_14 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * coreArithmeticDef_2286 w * (core_arithmetic_le_lem_14 w - coreArithmeticDef_2204 w * hasDerivDef_8 w))
      (coreArithmeticDef_2286 z * (core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) + (z - a) * coreArithmeticDef_1614 * coreArithmeticDef_2286 z ^ 2 *
        ((core_arithmetic_le_lem_14 z - coreArithmeticDef_2204 z * hasDerivDef_8 z) ^ 2 / 12 + 720 * hasDerivDef_8 z ^ 2)) z := by
  obtain ⟨s0, -, matrix_linear_prop_of_submodule_lem_68, -, core_arithmetic_eq_lem_10620, -, d3, IsConvexMeasureLePred102, -⟩ := h0.1 z hz
  have mvpoly_poly_tot_deg_le_lem_236 := has_deriv_prop_lem_28 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul core_arithmetic_eq_lem_10620).fun_mul (IsConvexMeasureLePred102.fun_sub (d3.fun_mul mvpoly_poly_tot_deg_le_lem_236))
  refine k.congr_deriv ?_
  have hc : coreArithmeticDef_14 z * hasDerivDef_8 z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * coreArithmeticDef_1614 * coreArithmeticDef_2286 z ^ 2 * coreArithmeticDef_14 z * (-1 / 3 - 5 * (coreArithmeticDef_14 z * hasDerivDef_8 z - 1) / 12)) * hc +
    ((z - a) * coreArithmeticDef_1614 * coreArithmeticDef_2286 z ^ 2 * (5 / 12) * hasDerivDef_8 z ^ 2) * matrix_linear_prop_of_submodule_lem_68

end CoreArithmeticNs2978

end

end MatrixLinearNs610.K
