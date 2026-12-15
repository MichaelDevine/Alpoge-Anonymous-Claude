module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs308

open Complex MeasureTheory Set

theorem abs_exists_lem_470 {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hbv : BoundedVariationOn f (Icc 0 T)) (hz : ∀ u, u ∉ Icc 0 T → f u = 0) :
    ∃ M, ∀ u, |f u| ≤ M := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨|f 0| + (eVariationOn f (Icc 0 T)).toReal, fun u => ?_⟩
  have hV : 0 ≤ (eVariationOn f (Icc 0 T)).toReal := ENNReal.toReal_nonneg
  by_cases hu : u ∈ Icc 0 T
  · have h1 := hbv.sub_le hu h0
    have h2 := hbv.sub_le h0 hu
    rw [abs_le]
    constructor <;> linarith [le_abs_self (f 0), neg_abs_le (f 0)]
  · rw [hz u hu, abs_zero]; positivity

theorem integrable_eq_of_measurable_abs_lem_2 {f : ℝ → ℝ} {T M : ℝ} (hm : Measurable f)
    (hM : ∀ u, |f u| ≤ M) (hz : ∀ u, u ∉ Icc 0 T → f u = 0) :
    Integrable f ∧ Integrable fun u => f u ^ 2 := by
  have prop_fld_1538 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have key : ∀ (φ : ℝ → ℝ) (B : ℝ), Measurable φ → (∀ u, |φ u| ≤ B) →
      (∀ u, u ∉ Icc 0 T → φ u = 0) → Integrable φ := by
    intro φ B hφ hB h_step_hyp_53272
    have supp_coeff_le_of_mvpoly_poly_lem_80 : Integrable ((Icc 0 T).indicator fun _ => B) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
    refine supp_coeff_le_of_mvpoly_poly_lem_80.mono' hφ.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ Icc 0 T
    · rw [indicator_of_mem hu]; exact hB u
    · rw [indicator_of_notMem hu, h_step_hyp_53272 u hu, abs_zero]
  refine ⟨key f M hm hM hz, key (fun u => f u ^ 2) (M ^ 2) (hm.pow_const 2) (fun u => ?_)
    (fun u hu => by simp [hz u hu])⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM u) 2

theorem integral_eq_lem_370 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hz : ∀ u, u ∉ Icc 0 T → f u = 0) :
    ∫ u in (0 : ℝ)..T, f u = ∫ u, f u := by
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

theorem convex_measure_le_lem_972 {δ : ℝ} (hδ : 0 < δ) (prop_fld_1140 : δ ≤ 1 / 4) (t : ℝ) :
    ((1 / 2 + δ + t * I - 1 : ℂ)⁻¹).re ≤ 0 ∧ -4 ≤ ((1 / 2 + δ + t * I - 1 : ℂ)⁻¹).re := by
  have hz : (1 / 2 + δ + t * I - 1 : ℂ) = ((δ - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  have core_arithmetic_eq_of_has_deriv_lem_2 : (1 / 2 + δ + t * I - 1 : ℂ).re = δ - 1 / 2 := by rw [hz]; simp
  have core_arithmetic_eq_of_has_deriv_lem : (1 / 2 + δ + t * I - 1 : ℂ).im = t := by rw [hz]; simp
  rw [inv_re, normSq_apply, core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem]
  have hpos : 0 < (δ - 1 / 2) * (δ - 1 / 2) + t * t := by nlinarith [mul_self_nonneg t]
  constructor
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  · rw [le_div_iff₀ hpos]
    nlinarith [mul_self_nonneg t, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - δ)
      (by linarith : (0 : ℝ) ≤ 1 - 4 * δ)]

end ArtinDedekindLSeries.ConvexMeasureNs308
