module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem convex_measure_le_of_abs_lem_44 {a a' : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (ha' : ConvexMeasureNs1910 n a') {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    finrankSubmoduleLogDef p n a a' ≤ n * (δ ^ 2 * (zmodDef_38 p).real Set.univ) := by
  have hm : ∀ m ∈ Finset.range n, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m)) ≤ δ ^ 2 * (zmodDef_38 p).real Set.univ := by
    intro m _
    have matrix_linear_exists_lem_288 : ∀ μ, (((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ : ℝ≥0) : ℝ) - (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m) μ : ℝ≥0)) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h m μ hμ) 2
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero]
        nlinarith [sq_nonneg δ]
    calc primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' m))
        ≤ ∫ _μ, δ ^ 2 ∂zmodDef_38 p := by
          unfold primeIntegralPrimeDef_4
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall matrix_linear_exists_lem_288)
      _ = δ ^ 2 * (zmodDef_38 p).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc finrankSubmoduleLogDef p n a a' ≤ ∑ _m ∈ Finset.range n, δ ^ 2 * (zmodDef_38 p).real Set.univ := Finset.sum_le_sum hm
    _ = n * (δ ^ 2 * (zmodDef_38 p).real Set.univ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem convex_measure_le_of_zmod_lem_86 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ primeZmodDef_24 p n N a c := by
  unfold primeZmodDef_24
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  refine setIntegral_nonneg (by unfold matrix_linear_eq_lem_80; exact measurableSet_Ioo) fun μ hμ => ?_
  have h := convex_measure_le_of_zmod_lem_80 (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ sumZmodZmodDef_20 N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (sumZmodZmodDef_20 N (a - c) m μ : ℝ) ≤ zmodZmodDef_270 N (a - c) m μ := by exact_mod_cast h
  nlinarith

end AnalyticZeroFree.Cone.CoreArithmeticNs2430
