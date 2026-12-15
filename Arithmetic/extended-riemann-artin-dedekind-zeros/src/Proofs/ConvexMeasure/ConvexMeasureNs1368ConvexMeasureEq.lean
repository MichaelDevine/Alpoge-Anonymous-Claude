module

public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1368

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_eq_lem_3646 {Γ Δ : Type} {X : towerBound → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

private theorem convex_measure_prop_lem_750 {Γ Δ : Type} {X : towerBound → Γ} (hX : Loc X) (f : Γ → Δ) :
    ConvexMeasureConeNs2 X (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (f ∘ X)) := by
  intro g hg
  refine convex_measure_eq_lem_6708 (convex_measure_eq_lem_3646 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

private theorem convex_measure_eq_lem_7604 {n n' : w.A.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (u : ℕ → w.A.M.F) (l : List ℕ)
    (hu : ∀ i ∈ l, FilteredRingGrading.WittSubspacePointsNs4 n n' (u i)) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (List.foldr (fun a b => box a b) 0 (l.map u)) ∧
      tensorLiouvilleDef_126 n (List.foldr (fun a b => box a b) 0 (l.map u)) = (l.map fun i => tensorLiouvilleDef_126 n (u i)).sum := by
  induction l with
  | nil => exact ⟨h.convex_measure_eq_lem_7012 0, by simp [convex_measure_eq_zero_lem_128]⟩
  | cons a l ih =>
    obtain ⟨hk, hs⟩ := ih fun i hi => hu i (by simp [hi])
    have ha := hu a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.convex_measure_eq_lem_6714 ha hk, by rw [h.convex_measure_eq_lem_5946 ha hk, hs]⟩

theorem convex_measure_eq_zero_lem_300 (B : WittSubspaceNs122) : (WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hIs : B.Is (Quotient.mk'' : towerBound → Quotient B.polynomialRingsDef_42) := Setoid.ker_mk_eq B.polynomialRingsDef_42
  rw [(WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) B).integrable_integral_eq_of_tendsto_lem, hIs.top, neg_eq_zero]
  exact (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hIs.core_arithmetic_eq_lem_236)).1

theorem convex_measure_prop_lem_548 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) (B : WittSubspaceNs122) (hB : B.Is X) :
    tensorLiouvilleDef_126 ((convexMeasureDef_10 (w := w) m v T).Y X) (WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B) =
      -∑ i ∈ Finset.range m, H (fun o => IsConvexMeasureLePred98 v i (T (X o))) := by
  have h_poly_hyp_12 : Loc X := hX.1
  have h_eq_hyp_6854 := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) B
  have h_step_hyp_58398 : FilteredRingGrading.WittSubspacePointsNs4 (WittSubspaceNs122.top w.A.toConvexMeasureNs210 B) (WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B)
      ((convexMeasureDef_10 (w := w) m v T).Y X) :=
    WittSubspaceNs122.convex_measure_eq_lem_4804 (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB (convex_measure_prop_lem_160 v T X hX))
  rw [h_eq_hyp_6854.core_arithmetic_eq_lem_22350 h_step_hyp_58398, convex_measure_eq_lem_500]
  congr 1
  have hk : ∀ i ∈ (Finset.range m).toList, FilteredRingGrading.WittSubspacePointsNs4 (WittSubspaceNs122.top w.A.toConvexMeasureNs210 B)
      (WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))) :=
    fun i _ => WittSubspaceNs122.convex_measure_eq_lem_4804 (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB (convex_measure_prop_lem_750 h_poly_hyp_12 (fun x => IsConvexMeasureLePred98 v i (T x))))
  change tensorLiouvilleDef_126 _ (core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))) = _
  unfold core_arithmetic_prop_lem_1546
  rw [(convex_measure_eq_lem_7604 h_eq_hyp_6854 _ _ hk).2, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.top]
  exact convex_measure_eq_lem_470 h_poly_hyp_12 (ConvexMeasureNs878.convex_measure_exists_lem_434 X (fun x => IsConvexMeasureLePred98 v i (T x)))

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1368
