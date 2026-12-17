import Mathlib
import Proofs.Convex.ConvexComplexDerivNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K

open Metric Set Module

noncomputable section

namespace aux_sym_8014

open aux_sym_2033

theorem complex_deriv_lem_159 {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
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

theorem complex_deriv_lem_180 {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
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

theorem complex_le_lem_5 {g c d e : ℂ} (aux_sym_8786 : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * aux_sym_8786
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, aux_sym_8786, norm_one]
  have aux_sym_6544 : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← aux_sym_6544]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem complex_norm_lem_6 {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem aux_sym_1538 (h0 : aux_sym_9461) (a : ℂ) {z : ℂ} (hz : z ∈ aux_sym_1422.AuxNs14) (hn : aux_decl_48 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * aux_sym_8567 w * (aux_sym_9820 w * aux_sym_9820 w))
      (aux_sym_8567 z * aux_sym_9820 z ^ 2 * (1 + (z - a) * complexDef_343 * (aux_sym_2418 z / 6 + 2 / 3 * (aux_sym_3783 z / aux_sym_1855 z)))) z := by
  obtain ⟨s0, -, -, -, aux_sym_4711, -, -, -⟩ := h0.1 z hz
  have aux_sym_9322 := deriv_of_complex_lem_29 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul aux_sym_4711).fun_mul (aux_sym_9322.fun_mul aux_sym_9322)
  refine k.congr_deriv ?_
  have q0 : aux_sym_1855 z ≠ 0 := by
    intro q
    apply hn
    simp [aux_decl_48, q]
  simp only [aux_sym_9820, aux_decl_48, aux_sym_8244, aux_sym_74]
  field_simp
  ring

theorem aux_sym_5488 (h0 : aux_sym_9461) (a : ℂ) {z : ℂ} (hz : z ∈ aux_sym_1422.AuxNs14) (hn : aux_decl_48 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * aux_sym_8567 w * (aux_sym_74 w - aux_sym_8244 w * aux_sym_9820 w))
      (aux_sym_8567 z * (aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) + (z - a) * complexDef_343 * aux_sym_8567 z ^ 2 *
        ((aux_sym_74 z - aux_sym_8244 z * aux_sym_9820 z) ^ 2 / 12 + 720 * aux_sym_9820 z ^ 2)) z := by
  obtain ⟨s0, -, aux_sym_7068, -, aux_sym_4711, -, d3, aux_sym_8177, -⟩ := h0.1 z hz
  have aux_sym_9322 := deriv_of_complex_lem_29 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul aux_sym_4711).fun_mul (aux_sym_8177.fun_sub (d3.fun_mul aux_sym_9322))
  refine k.congr_deriv ?_
  have hc : aux_decl_48 z * aux_sym_9820 z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * complexDef_343 * aux_sym_8567 z ^ 2 * aux_decl_48 z * (-1 / 3 - 5 * (aux_decl_48 z * aux_sym_9820 z - 1) / 12)) * hc +
    ((z - a) * complexDef_343 * aux_sym_8567 z ^ 2 * (5 / 12) * aux_sym_9820 z ^ 2) * aux_sym_7068

end aux_sym_8014

end

end AuxNs1566.K
