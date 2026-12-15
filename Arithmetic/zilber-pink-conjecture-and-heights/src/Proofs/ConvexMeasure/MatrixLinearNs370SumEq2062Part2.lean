module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumLe4Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370CombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart60
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmodPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ContinuitySumMem1450

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) K]

theorem Plane.sum_eq_lem_2062 (P : Plane p M) :
    P.ConvexMeasureNs86.integrable_integral_eq_of_tendsto_lem = P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem := by
  exact CoreArithmeticContinuityNs.sum_eq_lem_2062 P P.combinatorics_graph_eq_of_zmod_lem_98
theorem Plane.sum_eq_lem_878 (P : Plane p M) : ∑ j, (P.zmodZmodDef_14 j).integrable_integral_eq_of_tendsto_lem + ∑ a, ∑ b, (P.zmodZmodDef_144 a b).integrable_integral_eq_of_tendsto_lem =
    (p + 1) * (P.c.z.integrable_integral_eq_of_tendsto_lem + ∑ j, ∑ a, (P.z j a).integrable_integral_eq_of_tendsto_lem) := by
  exact CoreArithmeticContinuityNs.sum_eq_lem_878 P
theorem Plane.count_2 (P : Plane p M) : ∑ j, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_14 j) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_144 a b) ^ 2 -
    p * (norm_integral_eq_of_measurable_lem P.c.z ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (P.z j a) ^ 2) ≤ norm_integral_eq_of_measurable_lem P.ConvexMeasureNs86 ^ 2 := by
  obtain ⟨n, hl, hu⟩ := (P.sum_le_lem_4.and P.IsAbsPropPred).exists
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    simpa using CoreArithmeticContinuityNs.card_sum_zmod_eq_lem (p := p) (1 : ℝ)
  have key := hl.trans hu
  simp only [polynomialRingsDef_558, matrixPrimeZmodDef, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, hc] at key
  linear_combination 2 * key + (2 * n + 3 - 2 * (p ^ 2 + p + 1) * P.c.R : ℝ) * P.sum_eq_lem_2062 +
    (2 * (p + 1) * P.c.R - 1 : ℝ) * P.sum_eq_lem_878
variable [CharP K p] [PerfectRing K p]
theorem CombinatoricsGraphNs350 (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z
    let h_step_hyp_24070 : M.F := ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z'
    ∑ j, norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 z₀ z j)) ^ 2 +
        ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodDef_70 z a b)) ^ 2 -
        p * (norm_integral_eq_of_measurable_lem z₀ ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (z j a) ^ 2) ≤
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (zmodZmodDef_272 p K)
              (zmodZmodDef_100 p fun j => (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 z₀ z j)).convexMeasureDef_436 f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • h_step_hyp_24070) ^ 2 := by
  exact CoreArithmeticContinuityNs.core_arithmetic_le_of_sum_zmod_lem Plane.count_2 Plane.combinatorics_graph_eq_of_zmod_lem_98 f c z s
end PlacedTensorLiouville.MatrixLinearNs370
