module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_of_inj_lem_30 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] {k : ℕ}
    {ν : Fin k → ℤ} (hν : Function.Injective ν) (ha : e.MatrixLinearNs364 a q) (wi : ℤ) (hk : 0 < k)
    (matrix_linear_exists_lem_288 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) {t : ℝ≥0} {R' R'' : ℕ}
    {y y' : ConvexMeasureNs1988 w (Box q)} {o' d : ℝ} (ht : 0 < t) (hR : R' ≤ R'')
    (hy : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) y) (R' / t) o') (hy' : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) y') (R'' / t) o')
    (hd : MatrixLinearExpansionNs y y' d) :
    MatrixLinearExpansionNs (e.injDef_16 hν wi t R' ha y) (e.injDef_16 hν wi t R'' ha y') (d + 4 * o' + 10 / t) := by
  have hcp : IsInjNeZeroPred ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v h => matrix_linear_exists_lem_288 v ?_⟩
    linear_combination h
  have h1 := convex_measure_prop_of_inj_lem_2 hν hcp hk ht hR (fun v => e.IsLogNeZeroPred (ν v) y) hy
  have val_fld_5684 : ∀ v, MatrixLinearExpansionNs (e.IsLogNeZeroPred (ν v) y) (e.IsLogNeZeroPred (ν v) y') d := fun v =>
    (hd.tensorLiouvilleDef_10 (e.core_arithmetic_prop_lem_1088 (ν v))).convex_measure_prop_lem_130 1 (e.convexMeasureDef_556 (ν v))
  have h2 := MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem hν hcp hk ht R'' val_fld_5684
  have h3 : MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.IsLogNeZeroPred (ν v) y)
      (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => e.IsLogNeZeroPred (ν v) y') (d + 4 * o' + 10 / t) := by
    intro X hX
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ 4 / (t : ℝ) := div_nonneg (by norm_num) t.2
    have := (dist_triangle _ _ _).trans (add_le_add (h1 X hX) (h2 X hX))
    have h_step_hyp_48100 : (10 : ℝ) / t = 4 / t + 2 / t + 4 / t := by ring
    linarith
  exact ((h3.tensorLiouvilleDef_10 (e.convex_measure_prop_lem_310 ha wi)).convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi)).ideal_exists_lem 1 e.convexMeasureDef_64 e.polynomialRingsDef_204

end ArtinDedekindLSeries.CoreArithmeticNs2200
