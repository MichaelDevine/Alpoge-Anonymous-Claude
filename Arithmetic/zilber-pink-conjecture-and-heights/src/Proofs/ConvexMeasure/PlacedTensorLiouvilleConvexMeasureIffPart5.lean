module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.CoreArithmetic.WittSubspaceNs50OutCoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemIntegralPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1732Part2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem convex_measure_iff_lem_166 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {R : ℕ} :
    ConvexMeasureNs1194 y 1 R ↔ ConvexMeasureNs2026.ConvexMeasureNs836 y R := by
  simp only [ConvexMeasureNs1194, ConvexMeasureNs2026.ConvexMeasureNs836, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem ConvexMeasureNs1194.box {L : Type} [CoreArithmeticExtendNs4 L] {y z : FilteredRingGrading L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R)
    (hz : ConvexMeasureNs1194 z δ R') : ConvexMeasureNs1194 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [ConvexMeasureNs1194.convex_measure_eq_lem_718 hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [FilteredRingGrading.convex_measure_prop_lem_1492, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem ConvexMeasureNs1194.convex_measure_prop_lem_1492 {L : Type} [CoreArithmeticExtendNs4 L] {y z : FilteredRingGrading L} {δ R : ℝ} (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R)
    (hz : ConvexMeasureNs1194 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) *
          δ) := by
  rw [ConvexMeasureNs1194.convex_measure_eq_lem_718 hδ hy hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]; rfl
theorem ConvexMeasureNs1194.sum_integral_mem_lem_10 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R : ℝ} (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.convex_measure_le_lem_4 a))).trans
    (sum_mem_of_integral_lem hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem matrix_linear_le_lem_1636 (y z : A.M.F) : 0 ≤ A.suppSumDef ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private def integralDef_2 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.IsPolynomialRingsExistsPred102 ℓ (y.step a ⊓
      z.step (c - a)))

private theorem surj_integral_eq_lem (y z : A.M.F) : A.suppSumDef ℓ y z = ∫ c, (integralDef_2 ℓ y z c).toReal := rfl

private theorem convex_measure_eq_of_surj_lem_2 {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : integralDef_2 ℓ y' z' c = integralDef_2 ℓ y z (θ c) := by
  simp only [integralDef_2, hy, hz, h, FilteredRingGrading.convex_measure_eq_of_surj_lem θ hφ hy hz h]
  exact convex_measure_prop_of_surj_lem_4 (fun S => (A.pl ℓ).T.rel _ S)
    (fun b => A.IsPolynomialRingsExistsPred102 ℓ (y.step b ⊓ z.step (θ c - b))) hφ

private theorem sum_mem_lem_1278 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) :
    A.suppSumDef ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).propIndicator ℓ).toReal := by
  have hY := hy.convex_measure_eq_lem_4710 hδ le_rfl
  have IsConvexMeasureExistsPred82 := hz.convex_measure_eq_lem_4710 hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (sum_mem_of_integral_lem hδ (fun i => ((convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step
        (j * δ)) i).propIndicator ℓ).toReal) _ fun i hi => ?_)
  · rw [ConvexMeasureNs1194.convex_measure_eq_lem_718 hδ hy hz, ConvexMeasureNs1974.propIndicator, core_arithmetic_eq_lem_2532]
    refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.convex_measure_le_lem_3936 _ (Finset.sup_le fun a _ => ?_))
    · rw [Finset.sup_image, convex_measure_eq_of_prime_lem_40]; simp only [Function.comp_def, hz.convex_measure_eq_lem_6084 hδ c]
    · refine ((A.IsPolynomialRingsExistsPred102 ℓ).mono (ConvexMeasureNs1194.convex_measure_le_lem_1388 hδ hy c a)).trans ?_
      rw [hz.convex_measure_eq_lem_6084 hδ c, matrix_eq_lem_1782]
      exact (WittSubspaceNs50.abs_le_lem_564 (core_arithmetic_eq_lem_3022 hY.1) (core_arithmetic_eq_lem_3022 IsConvexMeasureExistsPred82.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [Finset.mem_Ioc, not_and_or] at hi
  rw [ConvexMeasureNs1974.propIndicator, core_arithmetic_eq_lem_2532, (A.pl ℓ).T.convex_measure_eq_zero_lem_766, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (IsConvexMeasureExistsPred82.2.symm.trans_le (IsConvexMeasureExistsPred82.1.anti (by omega)))
    rw [convex_measure_eq_of_prime_lem_40]
    refine ((A.IsPolynomialRingsExistsPred102 ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (Finset.mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [WittSubspaceNs50.abs_lt_lem_342 IsConvexMeasureExistsPred82.1 (by omega), matrix_eq_lem_1346]
    exact bot_le

private theorem convex_measure_eq_lem_5294 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) (i : ℤ) :
    (convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).propIndicator ℓ = (A.pl
        ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => A.IsPolynomialRingsExistsPred102 ℓ (y.step (j * δ) ⊓ z.step ((i -
          j : ℤ) * δ))) := by
  rw [ConvexMeasureNs1974.propIndicator, core_arithmetic_eq_lem_2532, convex_measure_eq_of_prime_lem_40, ConvexMeasureNs1194.convex_measure_prop_lem_1492 hδ hy hz] <;> rfl

theorem convex_measure_eq_lem_1678 (y z : A.M.F) (c c' : ℝ) : A.suppSumDef ℓ (y.convex_measure_eq_lem_126 c) (z.convex_measure_eq_lem_126 c') = A.suppSumDef ℓ y
    z := by
  simp_rw [surj_integral_eq_lem, convex_measure_eq_of_surj_lem_2 ℓ (OrderIso.subRight (c + c')) (OrderIso.subRight c).surjective
      (FilteredRingGrading.convex_measure_eq_zero_lem_412 y c)
    (FilteredRingGrading.convex_measure_eq_zero_lem_412 z c') fun x a => show x - a - c' = x - (c + c') - (a - c) by ring]
  exact integral_sub_right_eq_self (fun x => (integralDef_2 ℓ y z x).toReal) (c + c')

theorem abs_lt_lem_68 (ξ : ℝ≥0) (y z : A.M.F) : A.suppSumDef ℓ (ξ • y) (ξ • z) = ξ * A.suppSumDef ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_2218, ← FilteredRingGrading.convex_measure_eq_lem_136, sum_mem_lem_1278 ℓ one_pos ConvexMeasureNs1194.mvpoly_poly_eq_lem_20
      ConvexMeasureNs1194.mvpoly_poly_eq_lem_20]
  have h_step_hyp_30254 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  simp_rw [surj_integral_eq_lem, convex_measure_eq_of_surj_lem_2 ℓ (OrderIso.divRight₀ (ξ : ℝ) h_step_hyp_30254) (OrderIso.divRight₀ (ξ : ℝ)
      h_step_hyp_30254).surjective
    (FilteredRingGrading.convex_measure_eq_lem_7182 hξ y) (FilteredRingGrading.convex_measure_eq_lem_7182 hξ z) fun x a => sub_div x a (ξ : ℝ)]
  refine (Measure.integral_comp_div (fun x => (integralDef_2 ℓ y z x).toReal) ξ).trans ?_
  rw [abs_of_pos h_step_hyp_30254, smul_eq_mul]

theorem sum_mem_lem_1862 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) :
    A.suppSumDef ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.IsPolynomialRingsExistsPred102 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [sum_mem_lem_1278 ℓ hδ hy hz, convex_measure_eq_lem_5294 ℓ hδ hy hz]
end MatrixLinearNs110

namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F} {δ R : ℝ}
include d
open MatrixLinearNs110

private theorem convex_measure_eq_lem_3966 (δ R : ℝ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (i : ℤ) :
    (convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).CoreArithmeticNs3170 :=
  convex_measure_le_lem_1914 d (fun j => ⟨polynomial_rings_eq_lem_7266.2 _, abelianHeightsDef_16.2 _⟩) i

private theorem has_sum_sum_mem_of_log_prime_lem (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz :
    ConvexMeasureNs1194 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.suppSumDef ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).propIndicator
          ℓ).toReal) := by
  convert (hasSum_sum (s := Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((convex_measure_eq_lem_3966 d δ R polynomial_rings_eq_lem_7266 abelianHeightsDef_16 i).fin.convex_measure_eq_of_log_prime_lem hw).hasSum).mul_left δ using 1
  funext ℓ
  simp only [sum_mem_lem_1278 ℓ hδ hy hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem convex_measure_ne_of_prime_lem (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) 
    (hz : ConvexMeasureNs1194 z δ R) (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.IsPolynomialRingsExistsPred102 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ := by
  rw [← convex_measure_eq_lem_5294 ℓ hδ hy hz]
  exact (convex_measure_eq_lem_3966 d _ _ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 i).fin.core_arithmetic_exists_lem_6 ℓ

theorem log_prime_eq_lem_8 (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) 
    (hz : ConvexMeasureNs1194 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.suppSumDef ℓ y z := by
  exact (has_sum_sum_mem_of_log_prime_lem d hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem IsInjProdExistsPred (hδ : 0 < δ) (hR : δ ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz :
    ConvexMeasureNs1194 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c *
        Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.matrixPrimeDef_8 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.suppSumDef ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨q, hq, hq'⟩ := log_le_lem_1050 ((one_le_div hδ).2 hR)
  have hY := hy.convex_measure_eq_lem_4710 hδ le_rfl
  have IsConvexMeasureExistsPred82 := hz.convex_measure_eq_lem_4710 hδ le_rfl
  have key := sum_mem_of_log_prime_lem d hY.1 IsConvexMeasureExistsPred82.1 hq (hY.2.trans IsConvexMeasureExistsPred82.2.symm) (fun j => ⟨polynomial_rings_eq_lem_7266.2 _, abelianHeightsDef_16.2 _⟩)
      χ h₀ hw hχ
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e :=
      by
    rw [← mul_div_assoc]; field_simp
  simp only [WittSubspaceNs50.conv] at key
  simp only [ConvexMeasureNs1194.convex_measure_prop_lem_1492 hδ hy hz, (has_sum_sum_mem_of_log_prime_lem d hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz hw).tsum_eq]
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le
      he)]

end ConvexMeasureNs62
end PlacedTensorLiouville
