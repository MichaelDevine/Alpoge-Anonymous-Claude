module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart33

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

namespace ConvexMeasureNs832
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem convex_measure_eq_lem_2998 (s : K) (ξ : FilteredRingGrading L.S) (a : ℝ) :
    (L.artin_galois_eventually_lem_124 s ξ).step a = L.ev s (ξ.step a) := rfl
theorem convex_measure_eq_zero_lem_584 (s : K) (x : M.F) : L.artin_galois_eventually_lem_124 s (L.convexMeasureDef_278 x) = x := by
  exact FilteredRingGrading.ext (funext fun a => L.prop_fld_1636 s _)
theorem convex_measure_eq_zero_lem_368 (x : M.F) : L.integralDef_50 (L.convexMeasureDef_278 x) = 0 := by
  simp [integralDef_50, convexMeasureDef_278, L.convex_measure_eq_zero_lem_658]
private theorem convex_measure_eq_zero_lem_604 (s : K) : L.artin_galois_eventually_lem_124 s 0 = 0 := by
  exact FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _
private theorem convex_measure_eq_zero_lem_650 : L.integralDef_50 0 = 0 := by
  simp [integralDef_50, FilteredRingGrading.convex_measure_ne_zero_lem_168, apply_ite L.dg, L.convex_measure_prop_lem_1690.top, L.convex_measure_prop_lem_1690.bot]
theorem abs_eq_lem_912 (s : K) (c : ℝ≥0) (ξ : FilteredRingGrading L.S) : L.artin_galois_eventually_lem_124 s (c • ξ) = c • L.artin_galois_eventually_lem_124 s ξ := by
  exact FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ c ξ
theorem convex_measure_eq_lem_6750 (s : K) (c : ℝ) (ξ : FilteredRingGrading L.S) :
    L.artin_galois_eventually_lem_124 s (ξ.convex_measure_eq_lem_126 c) = (L.artin_galois_eventually_lem_124 s ξ).convex_measure_eq_lem_126 c := rfl
theorem convex_measure_le_lem_2888 (s : K) (ξ : FilteredRingGrading L.S) : norm_integral_eq_of_measurable_lem (L.artin_galois_eventually_lem_124 s ξ) = norm_integral_eq_of_measurable_lem ξ := by
  exact (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ξ).2
private theorem convex_measure_le_lem_1876 (s : K) (ξ ζ : FilteredRingGrading L.S) : tensorLiouvilleDef_126 ξ ζ ≤ tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) := by
  exact (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ζ).1
theorem convex_measure_iff_lem_216 (s : K) (ξ ζ : FilteredRingGrading L.S) : dist (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) ≤ dist ξ ζ := by
  have h := (FilteredRingGrading.convex_measure_eq_lem_5148 (L.ev s) (L.core_arithmetic_eq_lem_11058 s) (L.scheme_eq_lem_162 s)).dist_le_mul ξ ζ
  rw [NNReal.coe_one, one_mul] at h
  exact h
theorem convex_measure_iff_lem_138 (s : K) {ξ : FilteredRingGrading L.S} : ConvexMeasureExactNs (L.artin_galois_eventually_lem_124 s ξ) R ↔ ConvexMeasureExactNs ξ R := by
  have top : ∀ x, L.ev s x = ⊤ ↔ x = ⊤ := fun x =>
    ⟨fun h => CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (by
      rw [← L.core_arithmetic_eq_lem_11058 s x, h, L.prop_fld_610, ← hM]; exact le_rfl),
      fun h => h ▸ L.scheme_eq_lem_162 s⟩
  have bot : ∀ x, L.ev s x = ⊥ ↔ x = ⊥ := fun x =>
    ⟨fun h => CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (le_of_eq (by rw [← L.core_arithmetic_eq_lem_11058 s x, h, CoreArithmeticExtendNs4.val_bot])),
      fun h => h ▸ L.convex_measure_eq_lem_7528 s⟩
  simp only [ConvexMeasureExactNs, artin_galois_eventually_lem_124, FilteredRingGrading.convex_measure_eq_lem_466, top, bot]
theorem abs_ne_zero_lem_36 (c : ℝ≥0) (ξ : FilteredRingGrading L.S) : L.integralDef_50 (c • ξ) = c * L.integralDef_50 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [CoreArithmeticNs3666.zero_smul', convex_measure_eq_zero_lem_650, ENNReal.coe_zero, zero_mul]
  · simp only [integralDef_50, FilteredRingGrading.convex_measure_eq_lem_7182 hc, div_eq_inv_mul]
    rw [← lintegral_map (L.convex_measure_prop_lem_1690.integrable_measurable_eq_lem_6 ξ) (measurable_const_mul ((c : ℝ)⁻¹)),
      Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hc)), lintegral_smul_measure,
      inv_inv, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
theorem convex_measure_le_lem_1510 (c : ℝ) (ξ : FilteredRingGrading L.S) : L.integralDef_50 (ξ.convex_measure_eq_lem_126 c) = L.integralDef_50 ξ := by
  simp only [integralDef_50, FilteredRingGrading.convex_measure_eq_zero_lem_412]
  exact lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
theorem sum_ne_lem_10 {ξ ζ : FilteredRingGrading L.S} (hξ : ConvexMeasureExactNs ξ R) (hζ : ConvexMeasureExactNs ζ R) :
    L.integralDef_50 (ξ ⊞₂ ζ) ≤ L.integralDef_50 ξ + L.integralDef_50 ζ := by
  exact L.convex_measure_prop_lem_1690.integral_le_lem_60 L.prop_fld_610 hξ hζ
private theorem sum_le_lem_414 {ξ : FilteredRingGrading L.S} (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R) (h₁ : L.integralDef_50 ξ ≠ ∞)
    {y : L.S} (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev s y)) (L.artin_galois_eventually_lem_124 s ξ) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator y) ξ) ≤
      (L.integralDef_50 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have e : ∀ s ∈ T, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev s y)) (L.artin_galois_eventually_lem_124 s ξ) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator y) ξ =
      ∫ a in -R..R, L.IsLogPrimeEqPred s (ξ.step a) y := by
    intro s _
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (FilteredRingGrading.propIndicator (L.ev s y)), CoreArithmeticNs3666.convex_measure_eq_lem_500 (FilteredRingGrading.propIndicator y),
      ((L.convex_measure_iff_lem_138 s).2 hξ).sum_mem_lem_1380 hR, hξ.sum_mem_lem_1380 hR, L.core_arithmetic_eq_lem_11058, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (integrable_eq_lem_118 (L.artin_galois_eventually_lem_124 s ξ) (L.ev s y) _ _)
        (integrable_eq_lem_118 ξ y _ _)]
    rfl
  have hl : ∀ s ∈ T, IntervalIntegrable (fun a => L.IsLogPrimeEqPred s (ξ.step a) y) volume (-R) R :=
    fun s _ => (integrable_eq_lem_118 (L.artin_galois_eventually_lem_124 s ξ) (L.ev s y) _ _).sub
      (integrable_eq_lem_118 ξ y _ _)
  rw [Finset.sum_congr rfl e,
    ← intervalIntegral.integral_finset_sum (f := fun s a => L.IsLogPrimeEqPred s (ξ.step a) y) hl]
  calc _ ≤ ∫ a in -R..R, ((L.dg (ξ.step a)).toReal + (L.dg y).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hl s hs).1,
            integrable_finset_sum T fun s hs => (hl s hs).2⟩
          ((integrable_supp_subset_lem h₁).intervalIntegrable.add intervalIntegrable_const) ?_
        filter_upwards [integrable_ne_lem h₁] with a ha
        have := sum_le_lem_446 ha hy T
        linarith [ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊔ y)),
          ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊓ y))]
    _ = _ := by
      rw [intervalIntegral.integral_add (integrable_supp_subset_lem h₁).intervalIntegrable
        intervalIntegrable_const, integral_eq_lem_116 hξ h₁, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
theorem sum_le_lem_376 {ξ ζ : FilteredRingGrading L.S} (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R) (hζ : ConvexMeasureExactNs ζ R)
    (h₁ : L.integralDef_50 ξ ≠ ∞)
    (h₂ : L.integralDef_50 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ) ≤
      2 * R * ((L.integralDef_50 ξ).toReal + (L.integralDef_50 ζ).toReal) := by
  have e : ∀ s ∈ T, tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ = ∫ a in -R..R,
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 s ξ).step a)) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (ξ.step a)) ζ) := by
    intro s _
    have hs := (L.convex_measure_iff_lem_138 s).2 hξ
    rw [FilteredRingGrading.integral_eq_lem_346 hR hs.1 hs.2, FilteredRingGrading.integral_eq_lem_346 hR hξ.1 hξ.2,
      intervalIntegral.integral_sub (FilteredRingGrading.integrable_eq_lem_222 _ _ _ _)
        (FilteredRingGrading.integrable_eq_lem_222 ξ ζ _ _),
      show (L.artin_galois_eventually_lem_124 s ζ).integrable_integral_eq_of_tendsto_lem = ζ.integrable_integral_eq_of_tendsto_lem from FilteredRingGrading.convex_measure_eq_lem_2214 _ _ _ ζ]
    ring
  have hi : ∀ s ∈ T, IntervalIntegrable (fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 s ξ).step a)) (L.artin_galois_eventually_lem_124 s ζ) -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (ξ.step a)) ζ) volume (-R) R := fun s _ =>
    (FilteredRingGrading.integrable_eq_lem_222 _ _ _ _).sub (FilteredRingGrading.integrable_eq_lem_222 _ _ _ _)
  rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finset_sum (f := fun s a =>
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((L.artin_galois_eventually_lem_124 s ξ).step a)) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (ξ.step a)) ζ) hi]
  calc _ ≤ ∫ a in -R..R, ((L.integralDef_50 ζ).toReal + 2 * R * (L.dg (ξ.step a)).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hi s hs).1,
            integrable_finset_sum T fun s hs => (hi s hs).2⟩
          (intervalIntegrable_const.add ((integrable_supp_subset_lem h₁).intervalIntegrable.const_mul _)) ?_
        filter_upwards [integrable_ne_lem h₁] with a ha using L.sum_le_lem_414 hR hζ h₂ ha T
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((integrable_supp_subset_lem h₁).intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_eq_lem_116 hξ h₁, smul_eq_mul]
      ring
theorem convex_measure_le_lem_4274 {ξ ζ : FilteredRingGrading L.S} (hν : CoreArithmeticNs48 ν π) (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R)
    (hζ : ConvexMeasureExactNs ζ R)
    (h₁ : L.integralDef_50 ξ ≠ ∞) (h₂ : L.integralDef_50 ζ ≠ ∞) :
    (𝔼 i, (tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 (ν i) ξ) (L.artin_galois_eventually_lem_124 (ν i) ζ) - tensorLiouvilleDef_126 ξ ζ)) ≤
      π * (2 * R * ((L.integralDef_50 ξ).toReal + (L.integralDef_50 ζ).toReal)) := by
  exact hν.convex_measure_le_of_sum_lem (f := fun s => tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ)
    (fun s => sub_nonneg.2 (L.convex_measure_le_lem_1876 s ξ ζ)) fun T => L.sum_le_lem_376 hR hξ hζ h₁ h₂ T
theorem convex_measure_le_lem_974 (s : K) (ξ ζ : FilteredRingGrading L.S) : dist (L.artin_galois_eventually_lem_124 s (ξ ⊞₂ ζ)) (L.artin_galois_eventually_lem_124 s ξ ⊞₂ L.artin_galois_eventually_lem_124 s ζ) ^ 2 ≤
    2 * (tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ) := by
  have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (L.artin_galois_eventually_lem_124 s (ξ ⊞₂ ζ)) (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ)
  have h2 := L.convex_measure_le_lem_1876 s (ξ ⊞₂ ζ) ξ
  have h3 := L.convex_measure_le_lem_1876 s (ξ ⊞₂ ζ) ζ
  have h4 := CoreArithmeticNs3666.convex_measure_le_lem_3684 ξ ξ ζ
  have h5 := CoreArithmeticNs3666.convex_measure_le_lem_3684 ζ ξ ζ
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (ξ ⊞₂ ζ)] at h2 h3
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h4 h5
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 ζ ξ] at h5
  rw [CoreArithmeticNs3666.abs_le_lem_16, L.convex_measure_le_lem_2888, CoreArithmeticNs3666.convex_measure_le_lem_3988, CoreArithmeticNs3666.convex_measure_le_lem_3988, L.convex_measure_le_lem_2888, L.convex_measure_le_lem_2888]
  linarith

private theorem convex_measure_eq_lem_1218 (z : ι → M.F) (ξ : FilteredRingGrading L.S) :
    L.InjTypeclass ν ϑ z ξ = (𝔼 i, norm_integral_eq_of_measurable_lem (z i) ^ 2) / 2 - L.convexMeasureDef_340 ν ϑ z ξ + norm_integral_eq_of_measurable_lem ξ ^ 2 / 2 := by
  simp only [InjTypeclass, convexMeasureDef_340, CoreArithmeticNs3666.abs_le_lem_16, convex_measure_le_lem_2888, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring
private theorem convex_measure_iff_lem_8 {z : ι → M.F} {ξ : FilteredRingGrading L.S} : L.ConvexMeasureNs24 ν ϑ z ξ ↔ L.integralDef_50 ξ ≠ ∞ ∧
    ∀ ζ, L.integralDef_50 ζ ≠ ∞ → L.convexMeasureDef_340 ν ϑ z ζ - tensorLiouvilleDef_126 ζ ξ ≤ L.convexMeasureDef_340 ν ϑ z ξ - norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  simp only [ConvexMeasureNs24, convex_measure_eq_lem_1218, CoreArithmeticNs3666.abs_le_lem_16]
  refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
private theorem convex_measure_eq_lem_2104 {L : Type*} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ⊤) x = x.integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul]
private theorem integrable_eq_lem_44 (s : K) (ξ : FilteredRingGrading L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => tensorLiouvilleDef_126 y (FilteredRingGrading.propIndicator (L.ev s (ξ.step c)))) volume a b := by
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_500 y]
  exact FilteredRingGrading.integrable_eq_lem_222 (L.artin_galois_eventually_lem_124 s ξ) y a b
omit [Nonempty ι] in
private theorem integrable_eq_lem_114 (z : ι → M.F) (ξ : FilteredRingGrading L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.convexMeasureDef_462 ν z (ξ.step c)) volume a b := by
  simp only [convexMeasureDef_462, Finset.expect_eq_sum_div_card]
  exact IntervalIntegrable.div_const
    ⟨integrable_finset_sum _ fun i _ => (L.integrable_eq_lem_44 (ν i) ξ (z i) a b).1,
      integrable_finset_sum _ fun i _ => (L.integrable_eq_lem_44 (ν i) ξ (z i) a b).2⟩ _
omit [Nonempty ι] in
private theorem integral_eq_lem_182 (z : ι → M.F) {ξ : FilteredRingGrading L.S} (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R)
    (h : L.integralDef_50 ξ ≠ ∞) : L.convexMeasureDef_340 ν ϑ z ξ = -R * L.convexMeasureDef_462 ν z ⊤ +
      ∫ a in -R..R, (L.convexMeasureDef_462 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have e1 : ∀ i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ) = -R * tensorLiouvilleDef_126 (z i) (FilteredRingGrading.propIndicator (L.ev (ν i) ⊤)) +
      ∫ a in -R..R, tensorLiouvilleDef_126 (z i) (FilteredRingGrading.propIndicator (L.ev (ν i) (ξ.step a))) := fun i => by
    have hi := (L.convex_measure_iff_lem_138 (ν i)).2 hξ
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ), FilteredRingGrading.integral_eq_lem_346 hR hi.1 hi.2, L.scheme_eq_lem_162,
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (z i) (FilteredRingGrading.propIndicator ⊤), convex_measure_eq_lem_2104]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => CoreArithmeticNs3666.convex_measure_eq_lem_500 _ _
  have val_fld_5684 : ∫ a in -R..R, L.convexMeasureDef_462 ν z (ξ.step a) =
      𝔼 i, ∫ a in -R..R, tensorLiouvilleDef_126 (z i) (FilteredRingGrading.propIndicator (L.ev (ν i) (ξ.step a))) := by
    simp only [convexMeasureDef_462, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      L.integrable_eq_lem_44 (ν i) ξ (z i) _ _]
  rw [intervalIntegral.integral_sub (L.integrable_eq_lem_114 z ξ _ _)
      ((integrable_supp_subset_lem h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_eq_lem_116 hξ h, val_fld_5684]
  simp only [convexMeasureDef_340, convexMeasureDef_462, e1, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
omit [Nonempty ι] in
private theorem convex_measure_le_lem_3482 (val_fld_2606 : 0 ≤ ϑ) {z : ι → M.F} {h : FilteredRingGrading L.S}
    (H : ∀ (ζ : FilteredRingGrading L.S) (A : ℝ≥0), ConvexMeasureExactNs ζ A → L.integralDef_50 ζ ≠ ∞ → L.convexMeasureDef_340 ν ϑ z ζ ≤ tensorLiouvilleDef_126 h ζ)
    {ζ : FilteredRingGrading L.S}
    (hζ : L.integralDef_50 ζ ≠ ∞) : L.convexMeasureDef_340 ν ϑ z ζ ≤ tensorLiouvilleDef_126 h ζ := by
  have hc : Continuous fun x => (𝔼 i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) x)) - tensorLiouvilleDef_126 h x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact ((continuous_finset_sum _ fun i _ => (cont_abs_lt_lem (z i)).comp
      (FilteredRingGrading.convex_measure_eq_lem_5148 _ _ _).continuous).div_const _).sub (cont_abs_lt_lem h)
  have := le_of_tendsto' ((hc.tendsto ζ).comp (FilteredRingGrading.tendsto_abs_integral_eq_lem ζ)) fun A =>
    show _ ≤ ϑ * (L.integralDef_50 ζ).toReal by
      have hA := H (ζ.convex_measure_le_lem_8 A) A (ConvexMeasureExactNs.convex_measure_le_lem_8 A ζ) (ne_top_of_le_ne_top hζ (convex_measure_le_lem_1860 A ζ))
      simp only [convexMeasureDef_340] at hA
      dsimp only [Function.comp_apply]
      nlinarith [mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (convex_measure_le_lem_1860 A ζ)) val_fld_2606]
  simp only [convexMeasureDef_340]
  linarith
theorem core_arithmetic_exists_of_closed_abs_lem (hν : CoreArithmeticNs48 ν π) (val_fld_2606 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, ConvexMeasureExactNs (z i) R) : ∃ ξ, L.ConvexMeasureNs24 ν ϑ z ξ ∧ ConvexMeasureExactNs ξ R := by
  obtain ⟨h, hR', hle, heq⟩ := L.convex_measure_ne_lem_130 hν val_fld_2606 hR hπ hz
  have hint : IntervalIntegrable (fun a => (L.dg (h.step a)).toReal) volume (-R) R :=
    (((L.integrable_eq_lem_114 z h _ _).sub (FilteredRingGrading.integrable_eq_lem_222 h h _ _)).div_const
      ϑ).congr fun a _ => by
        rw [← (heq a).2, sub_sub_cancel, mul_div_cancel_left₀ _ val_fld_2606.ne']
  have hfin : L.integralDef_50 h ≠ ∞ := convex_measure_ne_of_integrable_lem hR' (fun a => (heq a).1) hint
  have top : L.convexMeasureDef_462 ν z ⊤ = h.integrable_integral_eq_of_tendsto_lem := by
    have := (heq (-R)).2
    rwa [hR'.1, L.convex_measure_prop_lem_1690.top, ENNReal.toReal_zero, mul_zero, sub_zero, convex_measure_eq_lem_2104] at this
  have self : L.convexMeasureDef_340 ν ϑ z h = norm_integral_eq_of_measurable_lem h ^ 2 := by
    rw [L.integral_eq_lem_182 z hR hR' hfin, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, FilteredRingGrading.integral_eq_lem_346 hR hR'.1 hR'.2, top]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => (heq a).2
  refine ⟨h, L.convex_measure_iff_lem_8.2 ⟨hfin, fun ζ hζ => ?_⟩, hR'⟩
  rw [self, sub_self, sub_nonpos, CoreArithmeticNs3666.convex_measure_eq_lem_500]
  refine L.convex_measure_le_lem_3482 val_fld_2606.le (fun ζ A hA hfA => ?_) hζ
  rw [L.integral_eq_lem_182 z A.coe_nonneg hA hfA, CoreArithmeticNs3666.convex_measure_eq_lem_500,
    FilteredRingGrading.integral_eq_lem_346 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae (neg_le_self A.coe_nonneg)
    ((L.integrable_eq_lem_114 z ζ _ _).sub
      ((integrable_supp_subset_lem hfA).intervalIntegrable.const_mul ϑ))
    (FilteredRingGrading.integrable_eq_lem_222 ζ h _ _) ?_)
  filter_upwards [integrable_ne_lem hfA] with a ha using hle _ ha
variable {L} {z z' : ι → M.F} {ξ val_fld_48 : FilteredRingGrading L.S}

theorem ConvexMeasureNs24.convex_measure_eq_lem_2430 (h : L.ConvexMeasureNs24 ν ϑ z ξ) : L.convexMeasureDef_340 ν ϑ z ξ = norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  obtain ⟨hf, H⟩ := L.convex_measure_iff_lem_8.1 h
  have h0 := H 0 (by simp [convex_measure_eq_zero_lem_650])
  have h2 := H ((2 : ℝ≥0) • ξ) (by simp [abs_ne_zero_lem_36, ENNReal.mul_eq_top, hf])
  simp only [convexMeasureDef_340, convex_measure_eq_zero_lem_604, abs_eq_lem_912, convex_measure_eq_zero_lem_650, abs_ne_zero_lem_36, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578,
    CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_zero, ← Finset.mul_expect, Finset.expect_const_zero, NNReal.coe_ofNat] at h0 h2 ⊢
  linarith
theorem ConvexMeasureNs24.convex_measure_le_lem_3602 (h : L.ConvexMeasureNs24 ν ϑ z ξ) {ζ : FilteredRingGrading L.S} (hζ : L.integralDef_50 ζ ≠ ∞) :
    L.convexMeasureDef_340 ν ϑ z ζ ≤ tensorLiouvilleDef_126 ζ ξ := by
  have H := (L.convex_measure_iff_lem_8.1 h).2 ζ hζ
  rw [h.convex_measure_eq_lem_2430] at H
  linarith
theorem ConvexMeasureNs24.convex_measure_le_lem_474 (h : L.ConvexMeasureNs24 ν ϑ z ξ) : L.InjTypeclass ν ϑ z ξ ≤ (𝔼 i, norm_integral_eq_of_measurable_lem (z i) ^ 2) / 2 := by
  rw [L.convex_measure_eq_lem_1218 z ξ, h.convex_measure_eq_lem_2430]
  linarith [sq_nonneg (norm_integral_eq_of_measurable_lem ξ)]
theorem ConvexMeasureNs24.IsSumZmodLePred8 (h : L.ConvexMeasureNs24 ν ϑ z ξ) (h' : L.ConvexMeasureNs24 ν ϑ z' val_fld_48) :
    dist ξ val_fld_48 ≤ 𝔼 i, dist (z i) (z' i) := by
  have e1 := h.convex_measure_le_lem_3602 h'.1
  have e2 := h.convex_measure_eq_lem_2430
  have matrix_linear_eq_lem_9940 := h'.convex_measure_le_lem_3602 h.1
  have matrix_linear_eq_lem_662 := h'.convex_measure_eq_lem_2430
  simp only [convexMeasureDef_340] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have q := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    (CoreArithmeticNs3666.convex_measure_le_lem_486 (z i) (z' i) (L.artin_galois_eventually_lem_124 (ν i) ξ) (L.artin_galois_eventually_lem_124 (ν i) val_fld_48)).trans
      (mul_le_mul_of_nonneg_left (L.convex_measure_iff_lem_216 (ν i) ξ val_fld_48) dist_nonneg)
  rw [← Finset.expect_mul] at q
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at q
  have d := CoreArithmeticNs3666.abs_le_lem_16 ξ val_fld_48
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 val_fld_48 ξ] at e1
  have key : dist ξ val_fld_48 ^ 2 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ val_fld_48 := by linarith
  rcases (dist_nonneg : 0 ≤ dist ξ val_fld_48).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.expect_nonneg fun i _ => dist_nonneg
  · nlinarith

omit [Infinite K] in
private theorem convex_measure_eq_lem_2140 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (x y : M.F) : dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) = dist x y := by
  exact (ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ).dist_eq x y
private theorem convex_measure_prop_lem_2 (L : ConvexMeasureNs832 M hM) (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    ∃ Ψ : FilteredRingGrading L.S → FilteredRingGrading L.S, Isometry Ψ ∧
      (∀ ζ s, L.artin_galois_eventually_lem_124 s (Ψ ζ) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (L.artin_galois_eventually_lem_124 s ζ)) ∧
      (∀ ζ, L.integralDef_50 (Ψ ζ) ≤ L.integralDef_50 ζ) ∧ ∀ ζ R, ConvexMeasureExactNs ζ R → ConvexMeasureExactNs (Ψ ζ) R := by
  obtain ⟨ψ, core_arithmetic_eq_lem_15176, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_5466⟩ := L.push φ hφ
  refine ⟨FilteredRingGrading.convex_measure_prop_lem_10 ⟨ψ, OrderHomClass.mono ψ⟩ core_arithmetic_eq_lem_15176 (map_top ψ),
    FilteredRingGrading.convex_measure_eq_lem_2924 _ _ _ (fun a b => map_inf ψ a b), fun ζ s => ?_,
    fun ζ => lintegral_mono fun a => matrix_linear_eq_lem_5466 (ζ.step a), fun ζ R hζ => ⟨?_, fun a ha => ?_⟩⟩
  · exact FilteredRingGrading.ext (funext fun a => matrix_linear_eq_of_mvpoly_poly_lem_12 s _)
  · show ψ (ζ.step (-R)) = ⊤
    simp [hζ.1]
  · show ψ (ζ.step a) = ⊥
    simp [hζ.2 a ha]
theorem convex_measure_prop_lem_1022 (L : ConvexMeasureNs832 M hM) (φ φ' : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ'.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : FilteredRingGrading L.S → FilteredRingGrading L.S, Isometry Ψ ∧
      (∀ ζ s, L.artin_galois_eventually_lem_124 s (Ψ ζ) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (L.artin_galois_eventually_lem_124 s ζ)) ∧
      (∀ ζ, L.integralDef_50 (Ψ ζ) ≤ L.integralDef_50 ζ) ∧ (∀ ζ R, ConvexMeasureExactNs ζ R → ConvexMeasureExactNs (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : FilteredRingGrading L.S),
        0 ≤ ϑ →
        L.ConvexMeasureNs24 ν ϑ z ζ → L.ConvexMeasureNs24 ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, polynomial_rings_eq_lem_3886⟩ := L.convex_measure_prop_lem_2 φ hφ
  obtain ⟨h_step_hyp_19362, -, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, finrank_exists_lem_2, -⟩ := L.convex_measure_prop_lem_2 φ' hφ'
  refine ⟨Ψ, iso, ev, dg, polynomial_rings_eq_lem_3886, fun {ι} _ _ ν ϑ z ζ ζ' val_fld_2606 hζ hζ' => ?_⟩
  have d' : ∀ x y, dist x (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ' (hφ' Unit) y) = dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) x) y :=
    fun x y => by
      rw [← convex_measure_eq_lem_2140 φ' (hφ' Unit) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) x), show ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ' (hφ' Unit)
        (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) x) = x from FilteredRingGrading.ext (funext fun a => inv _)]
  have h1 := hζ.2 _ (ne_top_of_le_ne_top hζ'.1 (finrank_exists_lem_2 ζ'))
  have h2 := hζ'.2 _ (ne_top_of_le_ne_top hζ.1 (dg ζ))
  have h3 : L.InjTypeclass ν ϑ z (h_step_hyp_19362 ζ') ≤ L.InjTypeclass ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (z i)) ζ' := by
    simp only [InjTypeclass, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, d']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ'.1 (finrank_exists_lem_2 ζ')) val_fld_2606)
  have h4 : L.InjTypeclass ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.InjTypeclass ν ϑ z ζ := by
    simp only [InjTypeclass, ev, convex_measure_eq_lem_2140]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ.1 (dg ζ)) val_fld_2606)
  exact (dist_le_zero.1 (by
    nlinarith [sq_nonneg (dist (h_step_hyp_19362 ζ') ζ), dist_nonneg (x := Ψ ζ) (y := ζ')])).symm
end ConvexMeasureNs832

end PlacedTensorLiouville.MatrixLinearNs370
