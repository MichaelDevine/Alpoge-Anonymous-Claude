module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.WittSubspace.PlacedTensorLiouvillePrimeZmodPrimePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_eq_zero_of_prime_lem (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (B : WittSubspaceNs122) :
    w.A.primeDef_126 P (B.top w.A.toConvexMeasureNs210) ⊞₂ w.A.primeDef_126 P (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = 0 := by
  have IsConvexMeasureExistsPred82 : B.Is (Quotient.mk'' : towerBound → Quotient B.polynomialRingsDef_42) := Setoid.ker_mk_eq B.polynomialRingsDef_42
  have htop : w.A.primeDef_126 P (B.top w.A.toConvexMeasureNs210) = B.top (w.A.res P) := by
    rw [IsConvexMeasureExistsPred82.top, convex_measure_eq_lem_3152 P IsConvexMeasureExistsPred82.core_arithmetic_eq_lem_236, ← IsConvexMeasureExistsPred82.top]
  have hneg : w.A.primeDef_126 P (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = B.mvpoly_poly_eq_lem_14 (w.A.res P) := by
    unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
    rw [convex_measure_eq_lem_3732, MatrixLinearNs110.witt_subspace_eq_of_prime_lem_82 _ _ (convex_measure_eq_lem_3806 _)]
  rw [htop, hneg, convex_measure_eq_lem_5090]
  exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := w.A.res P) B

theorem convex_measure_eq_zero_lem_150 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (B : WittSubspaceNs122) : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) := by
  have hnt : B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 ⊞₂ B.top w.A.toConvexMeasureNs210 = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := w.A.toConvexMeasureNs210) B
  have hsq : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) ^ 2 +
      2 * tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (B.top w.A.toConvexMeasureNs210) = 0 := by
    rw [← convex_measure_le_lem_3988, hnt, convex_measure_iff_lem_362]
    ring
  have hip := abs_le_lem_606 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (B.top w.A.toConvexMeasureNs210)
  have IsSumExistsPred28 : -(norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) * norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210)) ≤
      tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (B.top w.A.toConvexMeasureNs210) := by
    linarith [neg_abs_le (tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (B.top w.A.toConvexMeasureNs210))]
  have h1 : (norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) - norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210)) ^ 2 ≤ 0 := by nlinarith
  have h2 : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) - norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

theorem log_card_le_lem_222 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (B : WittSubspaceNs122) (Z : towerBound → Γ)
    (hB : B.Is Z) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (f : Γ → Δ) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (Z o))) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  have hloc : Loc Z := hB.core_arithmetic_eq_lem_236
  have hl : Loc (fun o => f (Z o)) := hloc.comp f
  calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (Z o))) ^ 2 = H (fun o => f (Z o)) := convex_measure_eq_lem_5852 hl
    _ ≤ H Z := log_card_sum_le_lem_82 hloc (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z f)
    _ = Real.log (Fintype.card Γ) := IsConvexMeasureExistsPred82.H

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966
