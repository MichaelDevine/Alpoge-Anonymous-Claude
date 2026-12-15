module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : WittSubspaceNs1120 D)

theorem log_le_lem_452 {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) ≤ B ^ 2 * Real.log p := by
  haveI := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have hle : ∀ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold primeIntegralPrimeDef
  calc ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ)) ∂zmodDef_38 p ≤ ∫ _μ, B ^ 2 ∂zmodDef_38 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228, mul_comm]

theorem log_le_lem_1396 {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    matrixMatrixDef_4 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold matrixMatrixDef_4
  calc ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => log_le_lem_452 hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem log_le_of_zmod_lem_10 {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : towerBound → ZMod (p ^ n)} (hL : MatrixLinearNs1134 L) :
    norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6076 PolynomialRingsNs2078 ha ha hL]
  calc matrixMatrixDef_4 p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := log_le_lem_1396 (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem convex_measure_prop_of_zmod_lem_182 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {L : towerBound → ZMod (p ^ n)} (hL : MatrixLinearNs1134 L) :
    ConvexMeasureConeNs2 L (primeZmodDef_20 PolynomialRingsNs2078 n a L) := by
  refine ConvexMeasureConeNs2.mono (convex_measure_eq_lem_5850 PolynomialRingsNs2078 ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem convex_measure_le_of_log_zmod_lem_10 (hw : IsConvexMeasureIffPred8) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (h_eq_hyp_1426 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : towerBound → ZMod (p ^ n)} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n a L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := convex_measure_iff_lem_102.1 hL
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h0 : tensorLiouvilleDef_126 (primeZmodDef_20 PolynomialRingsNs2078 n a L) (primeZmodDef_20 PolynomialRingsNs2078 n c L') = 0 :=
    convex_measure_eq_zero_lem_192 hI ((convex_measure_eq_lem_180 PolynomialRingsNs2078 ha).coreArithmeticDef_824 L hL₁) (convex_measure_prop_of_zmod_lem_182 PolynomialRingsNs2078 ha hL₁) (convex_measure_prop_of_zmod_lem_182 PolynomialRingsNs2078 hc hL₂)
  have hx := log_le_of_zmod_lem_10 PolynomialRingsNs2078 prop_fld_1538 ha ha4 hL₁
  have hy := log_le_of_zmod_lem_10 PolynomialRingsNs2078 prop_fld_1538 hc h_eq_hyp_1426 hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n a L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [convex_measure_le_lem_3988, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 h2

end AnalyticZeroFree
