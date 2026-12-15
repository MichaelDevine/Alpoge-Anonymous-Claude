module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDense
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

theorem Loc.convex_measure_exists_lem_58 {Z : towerBound → Γ} (h : Loc Z) : ∃ I, ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I :=
  h.imp fun _ => convex_measure_iff_lem_274.1
theorem convex_measure_le_lem_230 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
theorem convex_measure_eq_lem_7580 (Z : towerBound → Γ) (Z' : towerBound → Δ) : Setoid.ker (mvpoly_poly_eq_lem_28 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
theorem convex_measure_eq_lem_5882 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I) : artinGaloisDef_934 I (Setoid.ker Z) = H Z :=
  (convex_measure_le_lem_2870 (convex_measure_iff_lem_274.2 h)).symm
theorem convex_measure_eq_lem_3964 (g : convexMeasureDef_312) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : g • W.F x = W.F (x.move g.1) := W.convex_measure_eq_zero_lem_816 g h

theorem convex_measure_eq_lem_3392 {Z : towerBound → Γ} (h : Loc Z) : (ConvexMeasureNs406.F (Setoid.ker Z)).CombinatoricsGraphNs34 := h.convex_measure_exists_lem_58.imp fun _ => ConvexMeasureNs406.convex_measure_eq_lem_6660
theorem convex_measure_eq_lem_5350 (g : convexMeasureDef_312) {Z : towerBound → Γ} (h : Loc Z) : g • IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g Z) := by
  rw [IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, convex_measure_eq_lem_3964 g (convex_measure_eq_lem_3392 h), ConvexMeasureNs406.convex_measure_eq_lem_6484, convex_measure_eq_lem_5010]
theorem convex_measure_eq_lem_5488 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z Z') (h' : IsConvexMeasureEqPred184 Z' Z) : IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W Z' := by
  rw [IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, le_antisymm (convex_measure_le_lem_230 h') (convex_measure_le_lem_230 h)]
theorem convex_measure_eq_lem_6708 {Z : towerBound → Γ} (h : Loc Z) : ConvexMeasureConeNs2 Z (IsMvpolyPolyIdealEqZeroPred12 W Z) := fun g hg => by rw [convex_measure_eq_lem_5350 g h, hg]
theorem convex_measure_eq_zero_lem_496 [Fintype Γ] : Eqv (IsMvpolyPolyIdealEqZeroPred12 W : (towerBound → Γ) → W.M.F) := fun g _ hE => convex_measure_eq_lem_5350 g hE.1
theorem convex_measure_eq_zero_lem_312 (c : Γ) : IsMvpolyPolyIdealEqZeroPred12 W (fun _ => c) = 0 := by
  rw [IsMvpolyPolyIdealEqZeroPred12, show Setoid.ker (fun _ : towerBound => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.integral_ne_zero_lem_4
private theorem convex_measure_eq_lem_5172 {Z : towerBound → Γ} (h : Loc Z) : (ConvexMeasureNs406.F (Setoid.ker Z)).norm ^ 2 = H Z := by
  obtain ⟨I, hI⟩ := h.convex_measure_exists_lem_58
  rw [(ConvexMeasureNs406.convex_measure_eq_lem_6660 hI).combinatorics_graph_eq_lem, (ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 hI le_rfl).2, convex_measure_eq_lem_5882 hI]
theorem convex_measure_eq_lem_5534 {Z : towerBound → Γ} (h : Loc Z) : (IsMvpolyPolyIdealEqZeroPred12 W Z).schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_
  have map := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (ConvexMeasureNs406.F (Setoid.ker Z)).norm
  rw [mul_zero, mul_one] at map
  rw [IsMvpolyPolyIdealEqZeroPred12, ConvexMeasureNs826.convex_measure_eq_lem_1920, W.convex_measure_eq_lem_6322 (convex_measure_eq_lem_3392 h), IsAbsLePred54, ← convex_measure_eq_lem_5172 h, Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
theorem convex_measure_eq_lem_5852 {Z : towerBound → Γ} (h : Loc Z) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ^ 2 = H Z := by
  rw [IsMvpolyPolyIdealEqZeroPred12, (W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h)).2, convex_measure_eq_lem_5172 h]
theorem convex_measure_eq_lem_470 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') = H Z' := by
  obtain ⟨I, hI⟩ := h.convex_measure_exists_lem_58
  have chain := ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 hI (convex_measure_le_lem_230 h')
  rw [IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, W.convex_measure_eq_lem_3688 chain.1, chain.2, convex_measure_eq_lem_5882 (hI.trans (convex_measure_le_lem_230 h'))]
theorem convex_measure_eq_lem_5416 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ^ 2 = H Z - H Z' := by
  rw [abs_le_lem_16, convex_measure_eq_lem_5852 h, convex_measure_eq_lem_5852 (h.convex_measure_eq_lem_7476 h'), convex_measure_eq_lem_470 h h']
  ring
theorem convex_measure_le_lem_2762 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z') + √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z) := by
  obtain ⟨I, hI⟩ := (h.mvpoly_poly_eq_lem_28 h').convex_measure_exists_lem_58
  have h₁ : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I := hI.trans ((convex_measure_eq_lem_7580 Z Z').le.trans inf_le_left)
  have h₂ : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z') I := hI.trans ((convex_measure_eq_lem_7580 Z Z').le.trans inf_le_right)
  rw [← convex_measure_eq_lem_5882 hI, ← convex_measure_eq_lem_5882 h₁, ← convex_measure_eq_lem_5882 h₂, convex_measure_eq_lem_7580]
  exact W.convex_measure_le_of_abs_lem h₁ h₂
theorem convex_measure_eq_zero_lem_1022 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') :
    IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z Z') = IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z' ∧ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') = 0 := by
  have loc := h.1.mvpoly_poly_eq_lem_28 h.2.1
  obtain ⟨I, hI⟩ := loc.convex_measure_exists_lem_58
  have h₁ : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I := hI.trans ((convex_measure_eq_lem_7580 Z Z').le.trans inf_le_left)
  have h₂ : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z') I := hI.trans ((convex_measure_eq_lem_7580 Z Z').le.trans inf_le_right)
  have matrix_linear_eq_zero_lem_1342 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') = 0 := by
    have sq : dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ^ 2 = _ := W.convex_measure_eq_lem_4746 h₁ h₂
      (.inr (.inr (by rw [← convex_measure_eq_lem_7580, convex_measure_eq_lem_5882 hI, convex_measure_eq_lem_5882 h₁, convex_measure_eq_lem_5882 h₂, h.H])))
    rw [← convex_measure_eq_lem_7580, convex_measure_eq_lem_5882 hI, convex_measure_eq_lem_5882 h₁, convex_measure_eq_lem_5882 h₂, h.H, abs_le_lem_16, convex_measure_eq_lem_5852 h.1, convex_measure_eq_lem_5852 h.2.1] at sq
    linarith
  have sum : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z') ^ 2 = H Z + H Z' := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_5852 h.1, convex_measure_eq_lem_5852 h.2.1, matrix_linear_eq_zero_lem_1342, mul_zero, add_zero]
  refine ⟨convex_measure_eq_lem_7478 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 ?_) ?_, matrix_linear_eq_zero_lem_1342⟩
  · rw [sum, convex_measure_eq_lem_5852 loc, h.H]
  · rw [sum, convex_measure_eq_lem_470 loc fun _ _ e => congrArg Prod.fst e, convex_measure_eq_lem_470 loc fun _ _ e => congrArg Prod.snd e]

theorem convex_measure_eq_lem_924 (g : convexMeasureDef_312) (y : W.M.F) : (g • y).schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 ∧ (g • y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem :=
  ⟨FilteredRingGrading.convex_measure_eq_lem_2496 _ (W.prop_fld_1460 g Unit) (W.act.hom g).matrix_linear_eq_lem_13016 y, W.convex_measure_eq_lem_6816 g y⟩
theorem convex_measure_eq_lem_2236 (g : convexMeasureDef_312) {n n' y : W.M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 n n' y) : FilteredRingGrading.WittSubspacePointsNs4 (g • n) (g • n') (g • y) := fun a => by
  have ind : FilteredRingGrading.propIndicator ((g • y).step a) = g • FilteredRingGrading.propIndicator (y.step a) :=
    (FilteredRingGrading.convex_measure_eq_lem_568 _ (W.prop_fld_1460 g Unit) (W.act.hom g).matrix_linear_eq_lem_13016 _).symm
  rw [FilteredRingGrading.ConvexMeasureShiftNs2, ind, convex_measure_eq_lem_3466, convex_measure_eq_lem_3466]
  exact h a
theorem convex_measure_eq_lem_1442 (g : convexMeasureDef_312) {n n' : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : FilteredRingGrading.ConvexMeasureShiftNs (g • n) (g • n') := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, ← convex_measure_eq_lem_3814, h, convex_measure_eq_zero_lem_972]

end PlacedTensorLiouville.MatrixLinearNs370
