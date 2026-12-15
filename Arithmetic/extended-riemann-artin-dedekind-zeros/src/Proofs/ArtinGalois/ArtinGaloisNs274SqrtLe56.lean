module

public import Proofs.ArtinGalois.SchemesCurvesNs564Index
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs274

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_le_lem_56 (E : SchemesCurvesNs564 L) {r q : ℕ} [NeZero q] (σ : ℕ → ℝ) {s : ℝ} (h_le_hyp_11494 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ s) (X : towerBound → convexMeasureDef_696 E.w.D q) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ≤ r * s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
  have hs0 : 0 ≤ s := (h_le_hyp_11494 0).trans (hσ 0)
  have hF : ∀ j : ℕ, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) ≤ Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (E.tensor_liouville_le_lem_2 (j + 1) X) X := by
      intro ω ω' h
      have e1 : E.tensor_liouville_le_lem_2 (j + 1) X ω = E.tensor_liouville_le_lem_2 (j + 1) (fun _ => X ω) ω := rfl
      have e2 : E.tensor_liouville_le_lem_2 (j + 1) X ω' = E.tensor_liouville_le_lem_2 (j + 1) (fun _ => X ω') ω := rfl
      rw [e1, e2, h]
    have hsq : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) ^ 2 ≤ Fintype.card E.w.D * Real.log q := by
      rw [convex_measure_eq_lem_5852 (hX.1.convex_measure_eq_lem_7476 h_eq_hyp_9734)]
      refine (log_card_sum_le_lem_82 hX.1 h_eq_hyp_9734).trans_eq ?_
      rw [hX.H, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hw : ∀ j : ℕ, (((σ j - σ (j + 1)).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (by linarith [hσ j, h_le_hyp_11494 (j + 1)]) hs0
  have prod_prop_lem : ∀ (l : List ℕ) (u : ℕ → E.w.W.M.F),
      norm_integral_eq_of_measurable_lem ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun j => norm_integral_eq_of_measurable_lem (u j)).sum := by
    intro l u
    induction l with
    | nil => simp [norm_integral_eq_of_measurable_lem]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (ConvexMeasureNs506.convex_measure_le_lem_1508 _ _).trans (add_le_add le_rfl ih)
  have h_abs_hyp_36 : ∀ j : ℕ, norm_integral_eq_of_measurable_lem ((σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) ≤
      s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    rw [convex_measure_eq_lem_6884]
    exact mul_le_mul (hw j) (hF j) dist_nonneg hs0
  unfold SchemesCurvesNs564.prodDef_2 core_arithmetic_prop_lem_1546
  refine (prod_prop_lem _ _).trans ?_
  rw [Finset.sum_map_toList (s := Finset.range r) (f := fun j => norm_integral_eq_of_measurable_lem ((σ j - σ (j + 1)).toNNReal •
    IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)))]
  refine (Finset.sum_le_sum fun j _ => h_abs_hyp_36 j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs274

end
