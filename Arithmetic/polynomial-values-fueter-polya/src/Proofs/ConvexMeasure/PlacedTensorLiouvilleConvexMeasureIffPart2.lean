module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
public import Proofs.CoreArithmetic.WittSubspaceNs50OutCoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemIntegral
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1732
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
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem ConvexMeasureNs1194.box {L : Type} [CoreArithmeticExtendNs4 L] {y z : FilteredRingGrading L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R') :
    ConvexMeasureNs1194 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.convex_measure_eq_lem_718 hδ hz, hy.convex_measure_eq_lem_718 hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem ConvexMeasureNs1194.convex_measure_prop_lem_1492 {L : Type} [CoreArithmeticExtendNs4 L] {y z : FilteredRingGrading L} {δ R : ℝ} (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.convex_measure_eq_lem_718 hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, WittSubspaceNs50.conv]
theorem ConvexMeasureNs1194.sum_integral_mem_lem_10 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R : ℝ} (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.convex_measure_eq_lem_4710 hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← sum_mem_of_integral_lem hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.convex_measure_le_lem_4]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem matrix_linear_le_lem_1636 (y z : A.M.F) : 0 ≤ A.suppSumDef ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def integralDef_2 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.IsPolynomialRingsExistsPred102 ℓ (y.step a ⊓ z.step (c - a)))

private theorem surj_integral_eq_lem (y z : A.M.F) : A.suppSumDef ℓ y z = ∫ c, (integralDef_2 ℓ y z c).toReal := rfl

private theorem convex_measure_eq_of_surj_lem_2 {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : integralDef_2 ℓ y' z' c = integralDef_2 ℓ y z (θ c) := by
  simp only [integralDef_2, FilteredRingGrading.convex_measure_eq_of_surj_lem θ hφ hy hz h, hy, hz, h]
  exact convex_measure_prop_of_surj_lem_4 _ (fun a => A.IsPolynomialRingsExistsPred102 ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem convex_measure_eq_lem_3968 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) (c : ℝ) : integralDef_2 ℓ y z c =
    (convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).propIndicator ℓ := by
  classical
  rw [integralDef_2, ConvexMeasureNs1974.propIndicator, core_arithmetic_eq_lem_2532, ← hy.convex_measure_eq_lem_718 hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.convex_measure_le_lem_3936 _ (Finset.sup_le fun a _ => ?_))
  · simp only [convex_measure_eq_of_prime_lem_40, Finset.sup_image, Function.comp_def, hz.convex_measure_eq_lem_6084 hδ, le_refl]
  · refine ((A.IsPolynomialRingsExistsPred102 ℓ).mono (hy.convex_measure_le_lem_1388 hδ c a)).trans ?_
    rw [hz.convex_measure_eq_lem_6084 hδ, matrix_eq_lem_1782]
    exact (WittSubspaceNs50.abs_le_lem_564 (core_arithmetic_eq_lem_3022 (hy.convex_measure_eq_lem_4710 hδ le_rfl).1) (core_arithmetic_eq_lem_3022 (hz.convex_measure_eq_lem_4710 hδ le_rfl).1).anti _ _).2 ℓ

private theorem sum_mem_lem_1278 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) :
    A.suppSumDef ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).propIndicator ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.convex_measure_eq_lem_4710 hδ le_rfl
  obtain ⟨IsConvexMeasureExistsPred82, hz'⟩ := hz.convex_measure_eq_lem_4710 hδ le_rfl
  simp only [surj_integral_eq_lem, convex_measure_eq_lem_3968 ℓ hδ hy hz]
  refine sum_mem_of_integral_lem hδ (fun i => ((convexMeasureDef_754 _ _ _ i).propIndicator ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.convex_measure_eq_zero_lem_766 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((WittSubspaceNs50.abs_le_lem_564 (core_arithmetic_eq_lem_3022 hY) (core_arithmetic_eq_lem_3022 IsConvexMeasureExistsPred82).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.IsPolynomialRingsExistsPred102 ℓ).mono (le_top.trans hy'.ge))
      ((A.IsPolynomialRingsExistsPred102 ℓ).mono (le_top.trans (hz'.ge.trans (IsConvexMeasureExistsPred82.anti (by omega)))))
  · rw [core_arithmetic_eq_lem_2532, WittSubspaceNs50.abs_lt_lem_342 IsConvexMeasureExistsPred82 (not_le.1 h), matrix_eq_lem_1346]
    exact bot_le

private theorem convex_measure_eq_lem_5294 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) (i : ℤ) :
    (convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).propIndicator ℓ =
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.IsPolynomialRingsExistsPred102 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [ConvexMeasureNs1974.propIndicator, core_arithmetic_eq_lem_2532, convex_measure_eq_of_prime_lem_40, hy.convex_measure_prop_lem_1492 hδ hz, WittSubspaceNs50.conv]

theorem convex_measure_eq_lem_1678 (y z : A.M.F) (c c' : ℝ) : A.suppSumDef ℓ (y.convex_measure_eq_lem_126 c) (z.convex_measure_eq_lem_126 c') = A.suppSumDef ℓ y z := by
  have h := convex_measure_eq_of_surj_lem_2 ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.convex_measure_eq_zero_lem_412 c) (z.convex_measure_eq_zero_lem_412 c') fun a b => by simp; ring
  simp only [surj_integral_eq_lem, h]
  exact integral_sub_right_eq_self (fun a => (integralDef_2 ℓ y z a).toReal) (c + c')

theorem abs_lt_lem_68 (ξ : ℝ≥0) (y z : A.M.F) : A.suppSumDef ℓ (ξ • y) (ξ • z) = ξ * A.suppSumDef ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [CoreArithmeticNs3666.zero_smul', CoreArithmeticNs3666.zero_smul', sum_mem_lem_1278 ℓ one_pos ConvexMeasureNs1194.mvpoly_poly_eq_lem_20 ConvexMeasureNs1194.mvpoly_poly_eq_lem_20]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := convex_measure_eq_of_surj_lem_2 ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (FilteredRingGrading.convex_measure_eq_lem_7182 hξ y) (FilteredRingGrading.convex_measure_eq_lem_7182 hξ z) fun a b => sub_div a b _
  simp only [surj_integral_eq_lem, h]
  exact (Measure.integral_comp_div (fun a => (integralDef_2 ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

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

private theorem convex_measure_eq_lem_3966 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (i : ℤ) :
    (convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).CoreArithmeticNs3170 :=
  convex_measure_le_lem_1914 d (fun _ => ⟨polynomial_rings_eq_lem_7266.2 _, abelianHeightsDef_16.2 _⟩) i

private theorem has_sum_sum_mem_of_log_prime_lem (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.suppSumDef ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).propIndicator ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.convex_measure_eq_lem_3966 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 i).fin.convex_measure_eq_of_log_prime_lem hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [sum_mem_lem_1278 ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem convex_measure_ne_of_prime_lem (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.IsPolynomialRingsExistsPred102 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  convex_measure_eq_lem_5294 ℓ hδ hy hz i ▸ (d.convex_measure_eq_lem_3966 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 i).fin.core_arithmetic_exists_lem_6 ℓ
theorem log_prime_eq_lem_8 (hδ : 0 < δ) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.suppSumDef ℓ y z :=
  (d.has_sum_sum_mem_of_log_prime_lem hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem IsInjProdExistsPred (hδ : 0 < δ) (hR : δ ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.matrixPrimeDef_8 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.suppSumDef ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.convex_measure_eq_lem_4710 hδ le_rfl
  obtain ⟨IsConvexMeasureExistsPred82, hz'⟩ := hz.convex_measure_eq_lem_4710 hδ le_rfl
  obtain ⟨q, hq, h_card_hyp_132⟩ := log_le_lem_1050 ((one_le_div hδ).2 hR)
  have h_exists_hyp_160 := sum_mem_of_log_prime_lem d hY IsConvexMeasureExistsPred82 hq (hy'.trans hz'.symm) (fun _ => ⟨polynomial_rings_eq_lem_7266.2 _, abelianHeightsDef_16.2 _⟩) χ h₀ hw hχ
  have ideal_iff_lem_88 : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left h_exists_hyp_160 hδ.le
  simp only [(d.has_sum_sum_mem_of_log_prime_lem hδ polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz hw).tsum_eq, hy.convex_measure_prop_lem_1492 hδ hz]
  simp only [WittSubspaceNs50.conv, mul_sub, mul_add] at this
  linarith

end ConvexMeasureNs62
end PlacedTensorLiouville
