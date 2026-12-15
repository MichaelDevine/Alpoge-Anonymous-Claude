module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

structure ConvexMeasureNs30 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (matrixLinearDef_1292 : CoreArithmeticNs2422) (q q' : ℕ) [NeZero q] [NeZero q']
    (p g g' top : ℕ → ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  exp_le_lem_62 : lam ≤ 1
  polynomial_rings_exists_lem_300 : ConvexMeasureNs1482.IsTendstoEqPred20 sc
  exp_eventually_lem_18 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  convex_measure_eq_lem_2594 : AnalyticZeroFree.ConvexMeasureNs1910 sc.n p ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n g ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n g' ∧ AnalyticZeroFree.ConvexMeasureNs1910 sc.n top
  tiles : matrixLinearDef_1292.CoreArithmeticNs2604 p ∧ matrixLinearDef_1292.CoreArithmeticNs2604 g ∧ matrixLinearDef_1292.CoreArithmeticNs2604 g' ∧ matrixLinearDef_1292.CoreArithmeticNs2604 top
  matrix_linear_mem_lem_996 : ∀ j μ, g j μ = 0 ∨ g j μ = 1
  prop_fld_1710 : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1
  h_step_hyp_15658 : ∀ j μ, top j μ = 0 ∨ top j μ = 1
  core_arithmetic_le_lem_1050 : ∀ j μ, g j μ ≤ g' j μ
  finrank_submodule_le_lem_18 : ∀ j μ, p j μ ≤ lam
  matrix_linear_eq_lem_11828 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam
  le_top : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ
  abelian_heights_eq_lem_2442 : ∀ (a : ℕ → ℝ → ℝ≥0), AnalyticZeroFree.ConvexMeasureNs1910 sc.n a → matrixLinearDef_1292.CoreArithmeticNs2604 a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.ConvexMeasureNs1206 sc Q a)) ∧
      (∃ ζ : ZmodLogZmodStruct w sc q a, ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧ (∃ ζ : ZmodLogZmodStruct w sc q' a, ConvexMeasureNs1482.AbsZmodStruct2 ζ)
  qq : (q' : ℝ) * sc.T ^ 10 ≤ q
  polynomialRingsDef_220 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
