module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_2770 (x : w.A.M.F) : dist x 0 = norm_integral_eq_of_measurable_lem x := by
  have h := CoreArithmeticNs3666.abs_le_lem_16 x (0 : w.A.M.F)
  rw [convex_measure_iff_lem_82.2 rfl, convex_measure_eq_zero_lem_128] at h
  have h' : dist x 0 ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h'

theorem convex_measure_le_of_zmod_lem_68 {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {M : ℝ} (hy : ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (y.Y X) ≤ M)
    {X : towerBound → ∀ α, ZMod (q' α)} (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_of_inj_lem 1 q' y).Y X) ≤ M := by
  obtain ⟨A, hA, h_log_hyp_334⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) hX.1
  have h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A) := convex_measure_iff_lem_102.2 ⟨hX, hA, h_log_hyp_334.symm⟩
  have h_step_hyp_57240 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) := convex_measure_iff_lem_102.2 ⟨hA, hX, h_log_hyp_334⟩
  have h_coeff_eq_hyp_48 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => IsZmodZmodEqPred20 (A o) (X o)) X) :=
    MatrixLinearNs1134.wittSubspaceDef_454 h_step_hyp_57240 (fun d => Equiv.addRight (fun α => ((d α).val : ZMod (q α))))
  have hB : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (A o) (X o)) := (convex_measure_iff_lem_102.1 h_coeff_eq_hyp_48).1
  have h_step_hyp_41612 : absDef_484 X ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) = 0 :=
    ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_eq_lem_3932 w.A.toConvexMeasureNs210 hX.1 hA.1 h_log_hyp_334.symm (convex_measure_eq_lem_3976 (A := w.A) convex_measure_eq_zero_lem_180) (ConvexMeasureNs1524.zmod_eventually_lem_12 X) 1
  have core_arithmetic_eq_lem_15176 : (core_arithmetic_prop_of_inj_lem 1 q' y).Y X =
      absDef_484 X (y.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) := by
    show (push (IsZmodZmodPropPred32 1 q' y)).Y X = _
    rw [matrix_linear_eq_lem_12342 _ X A h_step_hyp_31534]
    rfl
  have prod_prop_lem : dist (y.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A)
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ≤ dist (y.Y (fun o => IsZmodZmodEqPred20 (A o) (X o))) 0 := by
    have h := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 (y.Y (fun o => IsZmodZmodEqPred20 (A o) (X o))) ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A)
      (0 : w.A.M.F) ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A)
    rwa [dist_self, add_zero] at h
  have hd : dist ((core_arithmetic_prop_of_inj_lem 1 q' y).Y X) 0 ≤ norm_integral_eq_of_measurable_lem (y.Y (fun o => IsZmodZmodEqPred20 (A o) (X o))) := by
    rw [core_arithmetic_eq_lem_15176, ← h_step_hyp_41612]
    refine (CoreArithmeticNs24.core_arithmetic_le_lem_4532 X _ _).trans (prod_prop_lem.trans (le_of_eq ?_))
    exact convex_measure_eq_lem_2770 _
  rw [← convex_measure_eq_lem_2770]
  exact hd.trans (hy _ hB)

end ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs720
