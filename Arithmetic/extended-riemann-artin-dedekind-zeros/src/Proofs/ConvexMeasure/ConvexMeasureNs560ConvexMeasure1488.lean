module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.MatrixLinear.MatrixLinearNs1200MatrixLinearEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem convex_measure_prop_lem_1488 {Ξ h_step_hyp_16826 : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i)) : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.convex_measure_eq_lem_7012 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.convex_measure_eq_lem_6714 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem convex_measure_prop_lem_776 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (v : Node2) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)))
      (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v) := by
  obtain ⟨c, N, hN, he⟩ := ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1200.matrix_linear_exists_lem_164 S (ι := ι) (r := r) hW hUo hUI h_step_hyp_7150 v
  rw [he]
  have h_eq_hyp_3362 := (S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)).1
  refine FilteredRingGrading.WittSubspacePointsNs4.symm (convex_measure_prop_lem_1488 h_eq_hyp_3362 _ _ fun i _ => h_eq_hyp_3362.convex_measure_eq_lem_3316 ?_ _)
  exact S.matrix_linear_prop_lem_1434 (ι := ι) h_step_hyp_7150 (hN i)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
