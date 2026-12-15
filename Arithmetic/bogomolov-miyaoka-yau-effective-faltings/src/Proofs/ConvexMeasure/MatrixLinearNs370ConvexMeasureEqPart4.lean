module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExact
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

namespace ConvexMeasureNs832
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem convex_measure_eq_lem_2998 (s : K) (ξ : FilteredRingGrading L.S) (a : ℝ) : (L.artin_galois_eventually_lem_124 s ξ).step a = L.ev s (ξ.step a) := rfl

theorem convex_measure_eq_zero_lem_584 (s : K) (x : M.F) : L.artin_galois_eventually_lem_124 s (L.convexMeasureDef_278 x) = x :=
  FilteredRingGrading.ext (funext fun a => L.prop_fld_1636 s (x.step a))

theorem convex_measure_eq_zero_lem_368 (x : M.F) : L.integralDef_50 (L.convexMeasureDef_278 x) = 0 :=
  (lintegral_congr fun a => L.convex_measure_eq_zero_lem_658 (x.step a)).trans lintegral_zero

private theorem convex_measure_eq_zero_lem_604 (s : K) : L.artin_galois_eventually_lem_124 s 0 = 0 := by
  ext a
  rw [convex_measure_eq_lem_2998, FilteredRingGrading.convex_measure_ne_zero_lem_168, FilteredRingGrading.convex_measure_ne_zero_lem_168, apply_ite (L.ev s), L.scheme_eq_lem_162, L.convex_measure_eq_lem_7528]

private theorem convex_measure_eq_zero_lem_650 : L.integralDef_50 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, apply_ite L.dg, L.convex_measure_prop_lem_1690.top, L.convex_measure_prop_lem_1690.bot, ite_self]

theorem abs_eq_lem_912 (s : K) (c : ℝ≥0) (ξ : FilteredRingGrading L.S) : L.artin_galois_eventually_lem_124 s (c • ξ) = c • L.artin_galois_eventually_lem_124 s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', convex_measure_eq_zero_lem_604]
  · ext a
    rw [convex_measure_eq_lem_2998, FilteredRingGrading.convex_measure_eq_lem_7182 hc, FilteredRingGrading.convex_measure_eq_lem_7182 hc, convex_measure_eq_lem_2998]

theorem convex_measure_eq_lem_6750 (s : K) (c : ℝ) (ξ : FilteredRingGrading L.S) : L.artin_galois_eventually_lem_124 s (ξ.convex_measure_eq_lem_126 c) = (L.artin_galois_eventually_lem_124 s ξ).convex_measure_eq_lem_126 c := rfl

theorem convex_measure_le_lem_2888 (s : K) (ξ : FilteredRingGrading L.S) : norm_integral_eq_of_measurable_lem (L.artin_galois_eventually_lem_124 s ξ) = norm_integral_eq_of_measurable_lem ξ := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ξ).2

private theorem convex_measure_le_lem_1876 (s : K) (ξ ζ : FilteredRingGrading L.S) : tensorLiouvilleDef_126 ξ ζ ≤ tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) :=
  (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ζ).1

theorem convex_measure_iff_lem_216 (s : K) (ξ ζ : FilteredRingGrading L.S) : dist (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, convex_measure_le_lem_2888, convex_measure_le_lem_2888]
  linarith [L.convex_measure_le_lem_1876 s ξ ζ]

theorem convex_measure_iff_lem_138 (s : K) {ξ : FilteredRingGrading L.S} : ConvexMeasureExactNs (L.artin_galois_eventually_lem_124 s ξ) R ↔ ConvexMeasureExactNs ξ R := by
  refine ⟨fun h => ⟨CoreArithmeticExtendNs4.core_arithmetic_eq_lem_6356 ?_, fun a ha => CoreArithmeticExtendNs4.core_arithmetic_le_lem_3648 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [mass_2, ← L.core_arithmetic_eq_lem_11058 s, ← L.core_arithmetic_eq_lem_11058 s, ← convex_measure_eq_lem_2998, h.1, L.scheme_eq_lem_162]
  · rw [← L.core_arithmetic_eq_lem_11058 s, ← convex_measure_eq_lem_2998, h.2 a ha, CoreArithmeticExtendNs4.val_bot]
  · rw [convex_measure_eq_lem_2998, h.1, L.scheme_eq_lem_162]
  · rw [convex_measure_eq_lem_2998, h.2 a ha, L.convex_measure_eq_lem_7528]

theorem abs_ne_zero_lem_36 (c : ℝ≥0) (ξ : FilteredRingGrading L.S) : L.integralDef_50 (c • ξ) = c * L.integralDef_50 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', convex_measure_eq_zero_lem_650, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.convex_measure_prop_lem_1690.integrable_measurable_eq_lem_6 ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [integralDef_50, FilteredRingGrading.convex_measure_eq_lem_7182 hc, div_eq_mul_inv, h]

theorem convex_measure_le_lem_1510 (c : ℝ) (ξ : FilteredRingGrading L.S) : L.integralDef_50 (ξ.convex_measure_eq_lem_126 c) = L.integralDef_50 ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem sum_ne_lem_10 {ξ ζ : FilteredRingGrading L.S} (hξ : ConvexMeasureExactNs ξ R) (hζ : ConvexMeasureExactNs ζ R) : L.integralDef_50 (ξ ⊞₂ ζ) ≤ L.integralDef_50 ξ + L.integralDef_50 ζ :=
  L.convex_measure_prop_lem_1690.integral_le_lem_60 L.prop_fld_610 hξ hζ

private theorem sum_le_lem_414 {ξ : FilteredRingGrading L.S} (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R) (h₁ : L.integralDef_50 ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev s y)) (L.artin_galois_eventually_lem_124 s ξ) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator y) ξ) ≤
      (L.integralDef_50 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.IsLogPrimeEqPred s (ξ.step a) y) volume (-R) R := fun s =>
    (integrable_eq_lem_118 (L.artin_galois_eventually_lem_124 s ξ) (L.ev s y) _ _).sub (integrable_eq_lem_118 ξ y _ _)
  have card_le_lem_910 : ∀ s, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev s y)) (L.artin_galois_eventually_lem_124 s ξ) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator y) ξ = ∫ a in -R..R, L.IsLogPrimeEqPred s (ξ.step a) y := by
    intro s
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 _ ξ, ((L.convex_measure_iff_lem_138 s).2 hξ).sum_mem_lem_1380 hR, hξ.sum_mem_lem_1380 hR, L.core_arithmetic_eq_lem_11058, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (integrable_eq_lem_118 _ _ _ _)
        (integrable_eq_lem_118 _ _ _ _)]
    rfl
  have hD := (integrable_supp_subset_lem h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((integrable_ne_lem h₁).mono fun a ha => by
      have := sum_le_lem_446 ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    integral_eq_lem_116 hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [card_le_lem_910]
  linarith

theorem sum_le_lem_376 {ξ ζ : FilteredRingGrading L.S} (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R) (hζ : ConvexMeasureExactNs ζ R) (h₁ : L.integralDef_50 ξ ≠ ∞)
    (h₂ : L.integralDef_50 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ) ≤ 2 * R * ((L.integralDef_50 ξ).toReal + (L.integralDef_50 ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev s (ξ.step a))) (L.artin_galois_eventually_lem_124 s ζ) -
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (ξ.step a)) ζ) volume (-R) R := fun s =>
    (FilteredRingGrading.integrable_eq_lem_222 (L.artin_galois_eventually_lem_124 s ξ) _ _ _).sub (FilteredRingGrading.integrable_eq_lem_222 ξ _ _ _)
  have card_le_lem_910 : ∀ s, tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ =
      ∫ a in -R..R, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev s (ξ.step a))) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (ξ.step a)) ζ) := by
    intro s
    have hs := (L.convex_measure_iff_lem_138 s).2 hξ
    rw [FilteredRingGrading.integral_eq_lem_346 hR hs.1 hs.2, FilteredRingGrading.integral_eq_lem_346 hR hξ.1 hξ.2, artin_galois_eventually_lem_124, artin_galois_eventually_lem_124, FilteredRingGrading.convex_measure_eq_lem_2214, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (FilteredRingGrading.integrable_eq_lem_222 _ _ _ _)
        (FilteredRingGrading.integrable_eq_lem_222 _ _ _ _)]
    rfl
  have hD := ((integrable_supp_subset_lem h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.integralDef_50 ζ).toReal)).add hD)
    (ae_restrict_of_ae ((integrable_ne_lem h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.sum_le_lem_414 hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, integral_eq_lem_116 hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [card_le_lem_910]
  linarith

theorem convex_measure_le_lem_4274 {ξ ζ : FilteredRingGrading L.S} (hν : CoreArithmeticNs48 ν π) (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R) (hζ : ConvexMeasureExactNs ζ R)
    (h₁ : L.integralDef_50 ξ ≠ ∞) (h₂ : L.integralDef_50 ζ ≠ ∞) :
    (𝔼 i, (tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 (ν i) ξ) (L.artin_galois_eventually_lem_124 (ν i) ζ) - tensorLiouvilleDef_126 ξ ζ)) ≤
      π * (2 * R * ((L.integralDef_50 ξ).toReal + (L.integralDef_50 ζ).toReal)) :=
  hν.convex_measure_le_of_sum_lem (f := fun s => tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ) (fun s => sub_nonneg.2 (L.convex_measure_le_lem_1876 s ξ ζ))
    (L.sum_le_lem_376 hR hξ hζ h₁ h₂)

theorem convex_measure_le_lem_974 (s : K) (ξ ζ : FilteredRingGrading L.S) : dist (L.artin_galois_eventually_lem_124 s (ξ ⊞₂ ζ)) (L.artin_galois_eventually_lem_124 s ξ ⊞₂ L.artin_galois_eventually_lem_124 s ζ) ^ 2 ≤
    2 * (tensorLiouvilleDef_126 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) - tensorLiouvilleDef_126 ξ ζ) := by
  have det_eq_lem_278 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := CoreArithmeticNs176.convex_measure_le_lem_3406 ξ ζ ξ det_eq_lem_278
  have h₂ := CoreArithmeticNs176.convex_measure_le_lem_3406 ξ ζ ζ det_eq_lem_278
  have cn := CoreArithmeticNs176.convex_measure_le_lem_3406 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ) (L.artin_galois_eventually_lem_124 s (CoreArithmeticNs176.mid ξ ζ)) det_eq_lem_278
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.convex_measure_iff_lem_216 s (CoreArithmeticNs176.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.convex_measure_iff_lem_216 s (CoreArithmeticNs176.mid ξ ζ) ζ) 2
  have e₁ := abs_le_lem_16 ξ ζ
  have e₂ := abs_le_lem_16 (L.artin_galois_eventually_lem_124 s ξ) (L.artin_galois_eventually_lem_124 s ζ)
  rw [convex_measure_le_lem_2888, convex_measure_le_lem_2888] at e₂
  rw [dist_self, dist_comm ξ (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 _ _ _), ← CoreArithmeticNs176.mid] at h₁
  rw [dist_self, dist_comm ζ (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 _ _ _), dist_comm ζ ξ, ← CoreArithmeticNs176.mid] at h₂
  rw [← CoreArithmeticNs176.mid] at cn
  rw [box, box, abs_eq_lem_912, tensor_liouville_eq_lem_858, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem convex_measure_eq_lem_1218 (z : ι → M.F) (ξ : FilteredRingGrading L.S) :
    L.InjTypeclass ν ϑ z ξ = (𝔼 i, norm_integral_eq_of_measurable_lem (z i) ^ 2) / 2 - L.convexMeasureDef_340 ν ϑ z ξ + norm_integral_eq_of_measurable_lem ξ ^ 2 / 2 := by
  simp only [InjTypeclass, convexMeasureDef_340, abs_le_lem_16, convex_measure_le_lem_2888, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem convex_measure_iff_lem_8 {z : ι → M.F} {ξ : FilteredRingGrading L.S} : L.ConvexMeasureNs24 ν ϑ z ξ ↔ L.integralDef_50 ξ ≠ ∞ ∧
    ∀ ζ, L.integralDef_50 ζ ≠ ∞ → L.convexMeasureDef_340 ν ϑ z ζ - tensorLiouvilleDef_126 ζ ξ ≤ L.convexMeasureDef_340 ν ϑ z ξ - norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [convex_measure_eq_lem_1218, convex_measure_eq_lem_1218, abs_le_lem_16]
  constructor <;> intro h <;> linarith

private theorem convex_measure_eq_lem_2104 {L : Type*} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ⊤) x = x.integrable_integral_eq_of_tendsto_lem := by
  have e : (FilteredRingGrading.propIndicator ⊤ : FilteredRingGrading L) = FilteredRingGrading.const 1 := by
    ext a
    rw [FilteredRingGrading.convex_measure_le_lem_1502, FilteredRingGrading.convex_measure_le_lem_3048]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul]

private theorem integrable_eq_lem_44 (s : K) (ξ : FilteredRingGrading L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev s (ξ.step c))) y) volume a b :=
  FilteredRingGrading.integrable_eq_lem_222 (L.artin_galois_eventually_lem_124 s ξ) y a b

omit [Nonempty ι] in
private theorem integrable_eq_lem_114 (z : ι → M.F) (ξ : FilteredRingGrading L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.convexMeasureDef_462 ν z (ξ.step c)) volume a b := by
  simp only [convexMeasureDef_462, Fintype.expect_eq_sum_div_card, convex_measure_eq_lem_500 (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.integrable_eq_lem_44 (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem integral_eq_lem_182 (z : ι → M.F) {ξ : FilteredRingGrading L.S} (hR : 0 ≤ R) (hξ : ConvexMeasureExactNs ξ R) (h : L.integralDef_50 ξ ≠ ∞) :
    L.convexMeasureDef_340 ν ϑ z ξ = -R * L.convexMeasureDef_462 ν z ⊤ + ∫ a in -R..R, (L.convexMeasureDef_462 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have card_le_lem_910 : ∀ i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ) =
      -R * tensorLiouvilleDef_126 (z i) (FilteredRingGrading.propIndicator ⊤) + ∫ a in -R..R, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.convex_measure_iff_lem_138 (ν i)).2 hξ
    rw [convex_measure_eq_lem_500, FilteredRingGrading.integral_eq_lem_346 hR hs.1 hs.2, convex_measure_eq_lem_500 (z i), convex_measure_eq_lem_2104]
    rfl
  rw [intervalIntegral.integral_sub (L.integrable_eq_lem_114 z ξ _ _)
    ((integrable_supp_subset_lem h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_eq_lem_116 hξ h, convexMeasureDef_340, ← add_sub_assoc]
  simp only [card_le_lem_910, convexMeasureDef_462, L.scheme_eq_lem_162, Finset.expect_add_distrib, ← Finset.mul_expect, convex_measure_eq_lem_500 (z _) (FilteredRingGrading.propIndicator (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.integrable_eq_lem_44 (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem convex_measure_le_lem_3482 (val_fld_2606 : 0 ≤ ϑ) {z : ι → M.F} {h : FilteredRingGrading L.S}
    (H : ∀ (ζ : FilteredRingGrading L.S) (A : ℝ≥0), ConvexMeasureExactNs ζ A → L.integralDef_50 ζ ≠ ∞ → L.convexMeasureDef_340 ν ϑ z ζ ≤ tensorLiouvilleDef_126 h ζ) {ζ : FilteredRingGrading L.S}
    (hζ : L.integralDef_50 ζ ≠ ∞) : L.convexMeasureDef_340 ν ϑ z ζ ≤ tensorLiouvilleDef_126 h ζ := by
  have ev : ∀ s, Continuous (L.artin_galois_eventually_lem_124 s) := fun s =>
    (LipschitzWith.mk_one (L.convex_measure_iff_lem_216 s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ)) - ϑ * (L.integralDef_50 ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (cont_abs_lt_lem _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendsto_abs_integral_eq_lem ζ))
    (((cont_abs_lt_lem h).tendsto ζ).comp (tendsto_abs_integral_eq_lem ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (ConvexMeasureExactNs.convex_measure_le_lem_8 n ζ) (ne_top_of_le_ne_top hζ (convex_measure_le_lem_1860 n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (convex_measure_le_lem_1860 n ζ)) val_fld_2606) _

theorem core_arithmetic_exists_of_closed_abs_lem (hν : CoreArithmeticNs48 ν π) (val_fld_2606 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, ConvexMeasureExactNs (z i) R) : ∃ ξ, L.ConvexMeasureNs24 ν ϑ z ξ ∧ ConvexMeasureExactNs ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.convex_measure_ne_lem_130 hν val_fld_2606 hR hπ hz
  have top : L.convexMeasureDef_462 ν z ⊤ = h.integrable_integral_eq_of_tendsto_lem := by
    have e := (heq (-R)).2
    rwa [hh.1, L.convex_measure_prop_lem_1690.top, ENNReal.toReal_zero, mul_zero, sub_zero, convex_measure_eq_lem_2104] at e
  have fin : L.integralDef_50 h ≠ ∞ := by
    refine convex_measure_ne_of_integrable_lem hh (fun a => (heq a).1) ?_
    have int := ((L.integrable_eq_lem_114 (ν := ν) z h (-R) R).sub
      (FilteredRingGrading.integrable_eq_lem_222 h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ val_fld_2606.ne'] using int
  have self : L.convexMeasureDef_340 ν ϑ z h = norm_integral_eq_of_measurable_lem h ^ 2 := by
    simp only [L.integral_eq_lem_182 z hR hh fin, ← convex_measure_eq_zero_lem_266, FilteredRingGrading.integral_eq_lem_346 hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.convex_measure_iff_lem_8.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, convex_measure_eq_lem_500]
  refine L.convex_measure_le_lem_3482 val_fld_2606.le (fun ζ A hA hζ => ?_) hζ
  rw [L.integral_eq_lem_182 z A.coe_nonneg hA hζ, convex_measure_eq_lem_500, FilteredRingGrading.integral_eq_lem_346 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.integrable_eq_lem_114 z ζ _ _).sub ((integrable_supp_subset_lem hζ).intervalIntegrable.const_mul ϑ))
    (FilteredRingGrading.integrable_eq_lem_222 ζ h _ _) ?_)
  exact ae_restrict_of_ae ((integrable_ne_lem hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ val_fld_48 : FilteredRingGrading L.S}

theorem ConvexMeasureNs24.convex_measure_eq_lem_2430 (h : L.ConvexMeasureNs24 ν ϑ z ξ) : L.convexMeasureDef_340 ν ϑ z ξ = norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.convex_measure_iff_lem_8.1 h
  have h₀ := h 0 (by rw [convex_measure_eq_zero_lem_650]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [abs_ne_zero_lem_36]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.convexMeasureDef_340 ν ϑ z 0 = 0 := by simp [convexMeasureDef_340, convex_measure_eq_zero_lem_604, convex_measure_eq_zero_lem_650, convex_measure_eq_zero_lem_128]
  have e₂ : L.convexMeasureDef_340 ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.convexMeasureDef_340 ν ϑ z ξ := by
    simp only [convexMeasureDef_340, abs_eq_lem_912, abs_ne_zero_lem_36, convex_measure_eq_lem_5064, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, convex_measure_eq_zero_lem_578] at h₀
  rw [e₂, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, NNReal.coe_ofNat] at h₂
  linarith

theorem ConvexMeasureNs24.convex_measure_le_lem_3602 (h : L.ConvexMeasureNs24 ν ϑ z ξ) {ζ : FilteredRingGrading L.S} (hζ : L.integralDef_50 ζ ≠ ∞) : L.convexMeasureDef_340 ν ϑ z ζ ≤ tensorLiouvilleDef_126 ζ ξ := by
  linarith [(L.convex_measure_iff_lem_8.1 h).2 ζ hζ, h.convex_measure_eq_lem_2430]

theorem ConvexMeasureNs24.convex_measure_le_lem_474 (h : L.ConvexMeasureNs24 ν ϑ z ξ) : L.InjTypeclass ν ϑ z ξ ≤ (𝔼 i, norm_integral_eq_of_measurable_lem (z i) ^ 2) / 2 := by
  rw [convex_measure_eq_lem_1218, h.convex_measure_eq_lem_2430]
  linarith [sq_nonneg (norm_integral_eq_of_measurable_lem ξ)]

theorem ConvexMeasureNs24.IsSumZmodLePred8 (h : L.ConvexMeasureNs24 ν ϑ z ξ) (h' : L.ConvexMeasureNs24 ν ϑ z' val_fld_48) : dist ξ val_fld_48 ≤ 𝔼 i, dist (z i) (z' i) := by
  have convexMeasureDef_116 : (𝔼 i, (tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) ξ) - tensorLiouvilleDef_126 (z' i) (L.artin_galois_eventually_lem_124 (ν i) ξ) - tensorLiouvilleDef_126 (z i) (L.artin_galois_eventually_lem_124 (ν i) val_fld_48) +
      tensorLiouvilleDef_126 (z' i) (L.artin_galois_eventually_lem_124 (ν i) val_fld_48))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ val_fld_48 :=
    Finset.expect_le_expect fun i _ =>
      (convex_measure_le_lem_486 _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.convex_measure_iff_lem_216 _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at convexMeasureDef_116
  have h₁ := h.convex_measure_le_lem_3602 h'.1
  have h₂ := h'.convex_measure_le_lem_3602 h.1
  have h₃ := h.convex_measure_eq_lem_2430
  have h₄ := h'.convex_measure_eq_lem_2430
  have sq : dist ξ val_fld_48 * dist ξ val_fld_48 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ val_fld_48 := by
    rw [← sq, abs_le_lem_16]
    rw [convex_measure_eq_lem_500] at h₁
    simp only [convexMeasureDef_340] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := val_fld_48)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem convex_measure_eq_lem_2140 (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (x y : M.F) : dist (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) = dist x y :=
  FilteredRingGrading.convex_measure_eq_lem_2182 _ _ _ (map_inf (φ.app Unit)) x y

private theorem convex_measure_prop_lem_2 (L : ConvexMeasureNs832 M hM) (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    ∃ Ψ : FilteredRingGrading L.S → FilteredRingGrading L.S, Isometry Ψ ∧ (∀ ζ s, L.artin_galois_eventually_lem_124 s (Ψ ζ) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (L.artin_galois_eventually_lem_124 s ζ)) ∧
      (∀ ζ, L.integralDef_50 (Ψ ζ) ≤ L.integralDef_50 ζ) ∧ ∀ ζ R, ConvexMeasureExactNs ζ R → ConvexMeasureExactNs (Ψ ζ) R := by
  obtain ⟨ψ, core_arithmetic_eq_lem_15176, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_lem_5466⟩ := L.push φ hφ
  refine ⟨FilteredRingGrading.convex_measure_prop_lem_10 (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) core_arithmetic_eq_lem_15176 ψ.map_top',
    Isometry.of_dist_eq (FilteredRingGrading.convex_measure_eq_lem_2182 _ _ _ (map_inf ψ)), fun ζ s => FilteredRingGrading.ext (funext fun a => matrix_linear_eq_of_mvpoly_poly_lem_12 s _),
    fun ζ => lintegral_mono fun a => matrix_linear_eq_lem_5466 _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [FilteredRingGrading.convex_measure_eq_lem_466, h.1]; exact ψ.map_top'
  · rw [FilteredRingGrading.convex_measure_eq_lem_466, h.2 a ha]; exact ψ.map_bot'

theorem convex_measure_prop_lem_1022 (L : ConvexMeasureNs832 M hM) (φ φ' : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ'.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : FilteredRingGrading L.S → FilteredRingGrading L.S, Isometry Ψ ∧ (∀ ζ s, L.artin_galois_eventually_lem_124 s (Ψ ζ) = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (L.artin_galois_eventually_lem_124 s ζ)) ∧
      (∀ ζ, L.integralDef_50 (Ψ ζ) ≤ L.integralDef_50 ζ) ∧ (∀ ζ R, ConvexMeasureExactNs ζ R → ConvexMeasureExactNs (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : FilteredRingGrading L.S), 0 ≤ ϑ →
        L.ConvexMeasureNs24 ν ϑ z ζ → L.ConvexMeasureNs24 ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.convex_measure_prop_lem_2 φ hφ
  obtain ⟨h_step_hyp_19362, -, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, finrank_exists_lem_2, -⟩ := L.convex_measure_prop_lem_2 φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' val_fld_2606 h h' => ?_⟩
  have back : ∀ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ' (hφ' Unit) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) x) = x := fun x =>
    FilteredRingGrading.ext (funext fun a => inv _)
  have h₁ : L.InjTypeclass ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.InjTypeclass ν ϑ z ζ := by
    simp only [InjTypeclass, ev, convex_measure_eq_lem_2140]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.InjTypeclass ν ϑ z (h_step_hyp_19362 ζ') ≤ L.InjTypeclass ν ϑ (fun i => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (z i)) ζ' := by
    simp only [InjTypeclass, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, ← convex_measure_eq_lem_2140 φ' (hφ' Unit) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, finrank_exists_lem_2 ζ']
  have h₃ := h.2 (h_step_hyp_19362 ζ') (ne_top_of_le_ne_top h'.1 (finrank_exists_lem_2 ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (h_step_hyp_19362 ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end ConvexMeasureNs832

end PlacedTensorLiouville.MatrixLinearNs370
