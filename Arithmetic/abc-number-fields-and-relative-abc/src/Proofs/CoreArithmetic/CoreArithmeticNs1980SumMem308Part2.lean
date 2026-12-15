import Proofs.CoreArithmetic.CoreArithmeticNs216CoreArithmeticEqPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs1980
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem sum_mem_lem_308 {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.MatrixLinearNs2764 (primeDef t)) :
    norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 t).matrix_linear_eq_lem_3254 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 (F.E.polynomialRingsDef_1168 (e + 1)) -
        (2 * F.E.PolynomialRingsNs1248 + 1) * ∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem - F.E.PolynomialRingsNs1248 * (F.E.PolynomialRingsNs1248 + 1) * A.M.mass_2 -
        (∑ v, (F.E.z v).integrable_integral_eq_of_tendsto_lem) ^ 2 := by
  have a := ConvexMeasureNs2026.Data2.sum_mem_lem_1246 F.E.toData2 ht.1
  have b := ConvexMeasureNs2026.Data2.sum_eq_lem_2154 F.E.toData2 ht.1
  rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 F.E.toData2 ht] at a b
  have hm : mass_2 (A.M.Sub Unit) = 1 := A.mass
  rw [FilteredRingGrading.convex_measure_eq_lem_4926 hm, SchemesCurvesNs262.convex_measure_eq_lem_120]
  rw [b]
  linarith

theorem core_arithmetic_le_lem_3832 (zmodZmodDef_144 : IsWittSubspaceEqPred1260) : IsWittSubspaceEqPred1072 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 s).matrix_linear_eq_lem_3254 := dist_nonneg
  have polynomial_rings_not_lem_24 : 0 ≤ norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 s').matrix_linear_eq_lem_3254 := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq polynomial_rings_not_lem_24, sum_mem_lem_308 F s (zmodZmodDef_144 F s hs),
      sum_mem_lem_308 F s' (zmodZmodDef_144 F s' hs')]

theorem core_arithmetic_eq_lem_8518 : IsCoreArithmeticEqPred2350 := fun _ _ _ zmodZmodDef_144 => core_arithmetic_le_lem_3832 zmodZmodDef_144

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs1980
