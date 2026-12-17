import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivNormEqZero
import Proofs.Measure.MeasureIntegralComplexEq13
import Proofs.Measure.MeasureComplexFilterEq2
import Proofs.Measure.MeasurableMeasureIntegrableEqZero10
import Proofs.Measure.MeasureIntegrableIntegralEqZero13
import Proofs.Calculus.ComplexDerivFilterNe

namespace AuxNs288
namespace Core
namespace AuxNs147

open Complex Filter Topology MeasureTheory

private lemma aux_le_lem_4434 (P Q R : ℝ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (h_step_36633 : R ≤ P + Q) :
    1 / (P * Q * R) ≤ R ^ (-(7 / 4 : ℝ)) * (P ^ (-(5 / 4 : ℝ)) + Q ^ (-(5 / 4 : ℝ))) := by
  have hP0 : 0 < P := by linarith
  have h_step_17208 : 0 < Q := by linarith
  have h_step_12408 : 0 < R := by linarith
  have h_step_33036 : R ^ (-(7 / 4 : ℝ)) = (R * R ^ (3 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg h_step_12408.le, show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add h_step_12408,
      Real.rpow_one]
  have h_step_8735 : P ^ (-(5 / 4 : ℝ)) = (P * P ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hP0.le, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hP0,
      Real.rpow_one]
  have h_step_13123 : Q ^ (-(5 / 4 : ℝ)) = (Q * Q ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg h_step_17208.le, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h_step_17208,
      Real.rpow_one]
  have hu : 0 < R ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h_step_12408 _
  have aux_sym_6589 : 0 < P ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have hw : 0 < Q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h_step_17208 _
  have h_step_12564 : R ^ (3 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P + Q := by
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4) (p₁ := R) (p₂ := P)
      (by norm_num) (by norm_num) h_step_12408.le hP0.le (by norm_num)
    linarith
  have h_step_47066 : R ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) ≤ P + Q := by
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4) (p₁ := R) (p₂ := Q)
      (by norm_num) (by norm_num) h_step_12408.le h_step_17208.le (by norm_num)
    linarith
  rw [h_step_33036, h_step_8735, h_step_13123]
  set u := R ^ (3 / 4 : ℝ)
  set v := P ^ (1 / 4 : ℝ)
  set w := Q ^ (1 / 4 : ℝ)
  have key : 1 / (P * Q * R) = 1 / (R * P * (P + Q)) + 1 / (R * Q * (P + Q)) := by
    field_simp
    ring
  rw [key]
  have aux_sym_10627 := mul_add (R * u)⁻¹ (P * v)⁻¹ (Q * w)⁻¹
  have h1 : 1 / (R * P * (P + Q)) ≤ (R * u)⁻¹ * (P * v)⁻¹ := by
    rw [← mul_inv, one_div]
    apply inv_anti₀ (by positivity)
    calc R * u * (P * v) = R * P * (u * v) := by ring
      _ ≤ R * P * (P + Q) := by gcongr
  have h2 : 1 / (R * Q * (P + Q)) ≤ (R * u)⁻¹ * (Q * w)⁻¹ := by
    rw [← mul_inv, one_div]
    apply inv_anti₀ (by positivity)
    calc R * u * (Q * w) = R * Q * (u * w) := by ring
      _ ≤ R * Q * (P + Q) := by gcongr
  linarith

private lemma norm_le_of_complex_lem_90 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) (t : ℝ) :
    ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)‖ ≤
      12 * (x ^ 3 + 9 * x) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
        ((1 + |t|) ^ (-(5 / 4 : ℝ)) + (1 + |t - ρ.im|) ^ (-(5 / 4 : ℝ))) := by
  have h_step_36103 : (2 + (t : ℂ) * I - ρ).re = 3 / 2 := by simp [hρ]; norm_num
  have h_step_25725 : (2 + (t : ℂ) * I - ρ).im = t - ρ.im := by simp
  have h_step_32956 : ((2 : ℂ) - ρ).re = 3 / 2 := by simp [hρ]; norm_num
  have hB1 : 3 / 2 ≤ ‖2 + (t : ℂ) * I - ρ‖ := h_step_36103 ▸ re_le_norm _
  have h_step_22959 : |t - ρ.im| ≤ ‖2 + (t : ℂ) * I - ρ‖ := h_step_25725 ▸ abs_im_le_norm _
  have hD1 : 3 / 2 ≤ ‖(2 : ℂ) - ρ‖ := h_step_32956 ▸ re_le_norm _
  have hs0 : 2 + (t : ℂ) * I - ρ ≠ 0 := fun h => by rw [h, norm_zero] at hB1; linarith
  have aux_sym_6653 : (2 : ℂ) - ρ ≠ 0 := fun h => by rw [h, norm_zero] at hD1; linarith
  have aux_sym_8526 : 1 / (2 + (t : ℂ) * I - ρ) - 1 / (2 - ρ) =
      -((t : ℂ) * I) / ((2 + (t : ℂ) * I - ρ) * (2 - ρ)) := by
    field_simp
    ring
  have hnorm : ‖1 / (2 + (t : ℂ) * I - ρ) - 1 / (2 - ρ)‖ =
      |t| / (‖2 + (t : ℂ) * I - ρ‖ * ‖(2 : ℂ) - ρ‖) := by
    rw [aux_sym_8526, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
  have hW := norm_le_lem_118 x hx t
  have hA : 0 ≤ x ^ 3 + 9 * x := by positivity
  have h_step_40165 : ‖ρ‖ ≤ ‖(2 : ℂ) - ρ‖ + 2 := by
    have h := norm_sub_le (2 : ℂ) (2 - ρ)
    simp only [sub_sub_cancel] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have hγ : |ρ.im| ≤ |t| + |t - ρ.im| := by
    have h := abs_sub_abs_le_abs_sub ρ.im t
    rw [abs_sub_comm] at h
    linarith
  have h_step_36633 : 1 + ‖ρ‖ ≤ (1 + |t|) + (1 + |t - ρ.im|) := by
    have h := Complex.norm_le_abs_re_add_abs_im ρ
    rw [hρ] at h
    norm_num at h
    linarith
  have ha : |t| / (1 + t ^ 2) ≤ 2 / (1 + |t|) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  have hb : 1 / ‖2 + (t : ℂ) * I - ρ‖ ≤ 2 / (1 + |t - ρ.im|) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hd : 1 / ‖(2 : ℂ) - ρ‖ ≤ 3 / (1 + ‖ρ‖) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  rw [norm_mul, hnorm]
  calc |t| / (‖2 + (t : ℂ) * I - ρ‖ * ‖(2 : ℂ) - ρ‖) * ‖integralComplexDef_3 x (2 + t * I)‖
      ≤ |t| / (‖2 + (t : ℂ) * I - ρ‖ * ‖(2 : ℂ) - ρ‖) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) := by
        gcongr
    _ = (x ^ 3 + 9 * x) * (|t| / (1 + t ^ 2)) * (1 / ‖2 + (t : ℂ) * I - ρ‖) *
          (1 / ‖(2 : ℂ) - ρ‖) := by ring
    _ ≤ (x ^ 3 + 9 * x) * (2 / (1 + |t|)) * (2 / (1 + |t - ρ.im|)) * (3 / (1 + ‖ρ‖)) := by
        gcongr
    _ = 12 * (x ^ 3 + 9 * x) * (1 / ((1 + |t|) * (1 + |t - ρ.im|) * (1 + ‖ρ‖))) := by
        rw [one_div, mul_inv, mul_inv]; ring
    _ ≤ 12 * (x ^ 3 + 9 * x) * ((1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
          ((1 + |t|) ^ (-(5 / 4 : ℝ)) + (1 + |t - ρ.im|) ^ (-(5 / 4 : ℝ)))) := by
        gcongr
        exact aux_le_lem_4434 _ _ _ (by linarith [abs_nonneg t]) (by linarith [abs_nonneg (t - ρ.im)])
          (by linarith [norm_nonneg ρ]) h_step_36633
    _ = _ := by ring

private lemma integrable_sum_of_integral_lem {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ)
    (hf : ∀ i, Integrable (f i)) (hs : Summable fun i => ∫ t, ‖f i t‖) :
    Integrable (fun t => ∑' i, f i t) := by
  let G : ι → (ℝ →₁[volume] ℂ) := fun i => Integrable.toL1 (f i) (hf i)
  have hG : ∑' i, ‖G i‖ₑ ≠ ⊤ := by
    have : Summable fun i => ‖G i‖₊ := by
      rw [← NNReal.summable_coe]
      simpa [G, coe_nnnorm, L1.norm_of_fun_eq_integral_norm] using hs
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr this
  have h1 := Lp.coeFn_tsum hG
  have h2 : ∀ᵐ t ∂volume, ∀ i, G i t = f i t := ae_all_iff.mpr fun i => (hf i).coeFn_toL1
  refine (L1.integrable_coeFn (∑' i, G i)).congr ?_
  filter_upwards [h1, h2] with t aux_sym_799 aux_sym_4050
  rw [aux_sym_799]
  exact tsum_congr aux_sym_4050

private lemma integrable_of_complex_lem_3 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => (1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)) := by
  have h := (integrable_of_complex_lem_2 x hx ρ hρ).sub ((integrable_lem_20 x hx).const_mul (1 / (2 - ρ)))
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Pi.sub_apply]
  ring

private lemma integral_lem_17 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, (1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I) =
      2 * Real.pi * integralComplexDef_3 x ρ := by
  have e : (fun t : ℝ => (1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)) =
      fun t : ℝ => integralComplexDef_3 x (2 + t * I) / (2 + t * I - ρ) - 1 / (2 - ρ) * integralComplexDef_3 x (2 + t * I) := by
    funext t
    ring
  rw [e, integral_sub (integrable_of_complex_lem_2 x hx ρ hρ)
    ((integrable_lem_20 x hx).const_mul _), integral_const_mul, integral_eq_zero_lem_11 x hx,
    integral_eq_of_complex_lem_10 x hx ρ hρ]
  ring

private lemma integrable_lem_65 : Integrable (fun t : ℝ => (1 + |t|) ^ (-(5 / 4 : ℝ))) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 5 / 4) (by simp; norm_num)
  simpa [Real.norm_eq_abs] using this

private lemma integral_norm_le_of_complex_lem_3 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ∫ t : ℝ, ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)‖ ≤
      24 * (x ^ 3 + 9 * x) * (∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have h1 := integrable_lem_65
  have h2 := h1.comp_sub_right ρ.im
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ => (1 + |t|) ^ (-(5 / 4 : ℝ))) ρ.im
  calc ∫ t : ℝ, ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)‖
      ≤ ∫ t : ℝ, 12 * (x ^ 3 + 9 * x) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
          ((1 + |t|) ^ (-(5 / 4 : ℝ)) + (1 + |t - ρ.im|) ^ (-(5 / 4 : ℝ))) :=
        integral_mono (integrable_of_complex_lem_3 x hx ρ (by rw [hρ]; norm_num)).norm
          ((h1.add h2).const_mul _) (fun t => norm_le_of_complex_lem_90 x hx ρ hρ t)
    _ = 12 * (x ^ 3 + 9 * x) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
          ((∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) + ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) := by
        rw [integral_const_mul, integral_add h1 h2, hshift]
    _ = _ := by ring

private lemma ne_zero_of_complex_lem_21 (F : ℂ → ℂ) (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) : F 2 ≠ 0 :=
  fun h => by have := hz 2 h; norm_num at this

private lemma ne_zero_of_complex_lem_25 (F : ℂ → ℂ) (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (t : ℝ) :
    F (2 + t * I) ≠ 0 :=
  fun h => by have := hz _ h; norm_num at this

private lemma integrable_complex_lem_19 (F : ℂ → ℂ) (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ)
    (hx : 2 ≤ x) (ρ : {ρ : ℂ // F ρ = 0}) :
    Integrable (fun t : ℝ => (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I))) :=
  (integrable_of_complex_lem_3 x hx ρ (by rw [hz ρ ρ.2]; norm_num)).const_mul _

private lemma integral_complex_eq_zero_of_deriv_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => ∫ t : ℝ, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I))‖) := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun ρ => ?_)
    ((complex_norm_eq_zero_of_deriv_lem_5 F hF hG 2 (ne_zero_of_complex_lem_21 F hz)).mul_left
      (24 * (x ^ 3 + 9 * x) * ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))))
  have hρ : (ρ : ℂ).re = 1 / 2 := hz ρ ρ.2
  have e : ∀ t : ℝ, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I))‖ =
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
        ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)‖ := fun t => by
    rw [norm_mul, Complex.norm_natCast]
  simp_rw [e]
  rw [integral_const_mul]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
        ∫ t : ℝ, ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (24 * (x ^ 3 + 9 * x) *
          (∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
        gcongr
        exact integral_norm_le_of_complex_lem_3 x hx ρ hρ
    _ = _ := by ring

private lemma complex_of_deriv_lem_5 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x t : ℝ) :
    logDeriv F (2 + t * I) * integralComplexDef_3 x (2 + t * I) = logDeriv F 2 * integralComplexDef_3 x (2 + t * I) +
      ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
        ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)) := by
  have h := eq_of_complex_deriv_lem_24 F hF hG (2 + t * I) 2 (ne_zero_of_complex_lem_25 F hz t) (ne_zero_of_complex_lem_21 F hz)
  rw [sub_eq_iff_eq_add'] at h
  rw [h, add_mul, complex_sum_aux, ← tsum_mul_right]
  congr 1
  exact tsum_congr fun ρ => by ring

private lemma integrable_complex_eq_zero_of_deriv_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
        ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I))) := by
  have : Countable {ρ : ℂ // F ρ = 0} := (AuxNs282.eq_zero_of_complex_deriv_lem_18 F hF 2 (ne_zero_of_complex_lem_21 F hz)).to_subtype
  exact integrable_sum_of_integral_lem _ (integrable_complex_lem_19 F hz x hx)
    (integral_complex_eq_zero_of_deriv_lem F hF hG hz x hx)

theorem integrable_of_complex_deriv_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => logDeriv F (2 + t * I) * integralComplexDef_3 x (2 + t * I)) := by
  have h := ((integrable_lem_20 x hx).const_mul (logDeriv F 2)).add
    (integrable_complex_eq_zero_of_deriv_lem F hF hG hz x hx)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply]
  exact (complex_of_deriv_lem_5 F hF hG hz x t).symm

theorem integral_eq_of_complex_deriv_lem_2 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    ∫ t : ℝ, logDeriv F (2 + t * I) * integralComplexDef_3 x (2 + t * I) = 2 * Real.pi * complex_sum_aux F (integralComplexDef_3 x) := by
  have : Countable {ρ : ℂ // F ρ = 0} := (AuxNs282.eq_zero_of_complex_deriv_lem_18 F hF 2 (ne_zero_of_complex_lem_21 F hz)).to_subtype
  simp_rw [complex_of_deriv_lem_5 F hF hG hz x]
  rw [integral_add ((integrable_lem_20 x hx).const_mul _) (integrable_complex_eq_zero_of_deriv_lem F hF hG hz x hx),
    integral_const_mul, integral_eq_zero_lem_11 x hx, mul_zero, zero_add,
    ← integral_tsum_of_summable_integral_norm (integrable_complex_lem_19 F hz x hx)
      (integral_complex_eq_zero_of_deriv_lem F hF hG hz x hx)]
  have e : ∀ ρ : {ρ : ℂ // F ρ = 0}, ∫ t : ℝ, (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * integralComplexDef_3 x (2 + t * I)) =
      2 * Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℂ) * integralComplexDef_3 x ρ) := fun ρ => by
    rw [integral_const_mul, integral_lem_17 x hx ρ (by rw [hz ρ ρ.2]; norm_num)]
    ring
  rw [tsum_congr e, tsum_mul_left, complex_sum_aux]

end AuxNs147
end Core
end AuxNs288
