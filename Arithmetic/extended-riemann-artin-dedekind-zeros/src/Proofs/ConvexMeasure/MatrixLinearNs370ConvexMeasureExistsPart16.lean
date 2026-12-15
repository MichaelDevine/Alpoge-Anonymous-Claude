module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

theorem Loc.convex_measure_exists_lem_58 {Z : towerBound → Γ} (h : Loc Z) : ∃ I, ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I :=
  h.imp fun _ => convex_measure_iff_lem_274.mp

theorem convex_measure_le_lem_230 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z' Z) :
    Setoid.ker Z ≤ Setoid.ker Z' := fun ω ω' => h ω ω'

theorem convex_measure_eq_lem_7580 (Z : towerBound → Γ) (Z' : towerBound → Δ) :
    Setoid.ker (mvpoly_poly_eq_lem_28 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => by simp [Setoid.inf_iff_and, Prod.ext_iff]

theorem convex_measure_eq_lem_5882 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I) :
    artinGaloisDef_934 I (Setoid.ker Z) = H Z := (convex_measure_le_lem_2870 (convex_measure_iff_lem_274.mpr h)).symm

theorem convex_measure_eq_lem_3964 (g : convexMeasureDef_312) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : g • W.F x = W.F (x.move g.1) :=
  ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ g h

theorem convex_measure_eq_lem_3392 {Z : towerBound → Γ} (h : Loc Z) : (ConvexMeasureNs406.F (Setoid.ker Z)).CombinatoricsGraphNs34 :=
  (Loc.convex_measure_exists_lem_58 h).imp fun _ => ConvexMeasureNs406.convex_measure_eq_lem_6660

theorem convex_measure_eq_lem_5350 (g : convexMeasureDef_312) {Z : towerBound → Γ} (h : Loc Z) : g • IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g Z) := by
  rw [IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, convex_measure_eq_lem_3964 g (convex_measure_eq_lem_3392 h), ConvexMeasureNs406.convex_measure_eq_lem_6484, convex_measure_eq_lem_5010]

theorem convex_measure_eq_lem_5488 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : IsConvexMeasureEqPred184 Z Z') (h' : IsConvexMeasureEqPred184 Z' Z) :
    IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W Z' := by rw [IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, le_antisymm (convex_measure_le_lem_230 h') (convex_measure_le_lem_230 h)]

theorem convex_measure_eq_lem_6708 {Z : towerBound → Γ} (h : Loc Z) : ConvexMeasureConeNs2 Z (IsMvpolyPolyIdealEqZeroPred12 W Z) := fun g hg => by rw [convex_measure_eq_lem_5350 g h, hg]

theorem convex_measure_eq_zero_lem_496 [Fintype Γ] : Eqv (IsMvpolyPolyIdealEqZeroPred12 W : (towerBound → Γ) → W.M.F) := fun g _ hE => convex_measure_eq_lem_5350 g hE.1

theorem convex_measure_eq_zero_lem_312 (c : Γ) : IsMvpolyPolyIdealEqZeroPred12 W (fun _ => c) = 0 := by
  rw [IsMvpolyPolyIdealEqZeroPred12, show Setoid.ker (fun _ : towerBound => c) = ⊤ from eq_top_iff.2 fun _ _ _ => rfl]; exact W.integral_ne_zero_lem_4

theorem convex_measure_eq_lem_470 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') = H Z' := by
  obtain ⟨I, hI⟩ := Loc.convex_measure_exists_lem_58 h
  obtain ⟨hc, hi⟩ := ConvexMeasureNs406.combinatorics_graph_eq_lem_3946 hI (convex_measure_le_lem_230 h')
  rw [IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, W.convex_measure_eq_lem_3688 hc, hi, convex_measure_eq_lem_5882 (le_trans hI (convex_measure_le_lem_230 h'))]

theorem convex_measure_eq_lem_5852 {Z : towerBound → Γ} (h : Loc Z) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ^ 2 = H Z :=
  (CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 _).symm.trans (convex_measure_eq_lem_470 h fun _ _ e => e)

private theorem abs_eq_lem_1536 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I, ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I ∧ ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z') I ∧
      ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker (mvpoly_poly_eq_lem_28 Z Z')) I :=
  (Loc.convex_measure_exists_lem_58 (h.mvpoly_poly_eq_lem_28 h')).imp fun _ hI =>
    ⟨le_trans hI (convex_measure_le_lem_230 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z Z')),
      le_trans hI (convex_measure_le_lem_230 (CombinatoricsGraphNs104.inj_eq_lem_156 Z Z')), hI⟩

theorem convex_measure_eq_lem_5534 {Z : towerBound → Γ} (h : Loc Z) :
    (IsMvpolyPolyIdealEqZeroPred12 W Z).schemes_curves_eq_lem_2 = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal := by
  refine FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_
  show _ = ConvexMeasureNs826.matrixLinearDef_900 _
  rw [← convex_measure_eq_lem_5852 (W := W) h, IsMvpolyPolyIdealEqZeroPred12, (W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h)).2, W.convex_measure_eq_lem_6322 (convex_measure_eq_lem_3392 h), IsAbsLePred54,
    show {z : ℝ | a ≤ (ConvexMeasureNs406.F (Setoid.ker Z)).norm * z} =
      ((ConvexMeasureNs406.F (Setoid.ker Z)).norm * ·) ⁻¹' Set.Ici a from rfl,
    ← map_measureReal_apply (measurable_const_mul _) measurableSet_Ici,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 2; ext; simp [sq_nonneg]

theorem convex_measure_eq_lem_5416 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ^ 2 = H Z - H Z' := by
  have hip := convex_measure_eq_lem_470 (W := W) h h'
  unfold CoreArithmeticNs3666.tensorLiouvilleDef_126 at hip; rw [convex_measure_eq_lem_5852 h, convex_measure_eq_lem_5852 (h.convex_measure_eq_lem_7476 h')] at hip; linarith

theorem convex_measure_le_lem_2762 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    dist (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') ≤ √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z') + √(H (mvpoly_poly_eq_lem_28 Z Z') - H Z) := by
  obtain ⟨I, h₁, h₂, h₃⟩ := abs_eq_lem_1536 h h'
  have e := W.convex_measure_le_of_abs_lem h₁ h₂
  rwa [← convex_measure_eq_lem_7580, convex_measure_eq_lem_5882 h₁, convex_measure_eq_lem_5882 h₂, convex_measure_eq_lem_5882 h₃] at e

theorem convex_measure_eq_zero_lem_1022 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') :
    IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z Z') = IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z' ∧ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') = 0 := by
  have hp := h.1.mvpoly_poly_eq_lem_28 h.2.1
  obtain ⟨I, h₁, h₂, h₃⟩ := abs_eq_lem_1536 h.1 h.2.1
  have hs := W.convex_measure_eq_lem_4746 h₁ h₂
  rw [← convex_measure_eq_lem_7580, convex_measure_eq_lem_5882 h₁, convex_measure_eq_lem_5882 h₂, convex_measure_eq_lem_5882 h₃, h.H] at hs
  have h_step_hyp_7524 : CoreArithmeticNs3666.tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z') = 0 := by
    unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; rw [convex_measure_eq_lem_5852 h.1, convex_measure_eq_lem_5852 h.2.1, IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, hs (Or.inr (Or.inr rfl))]; ring
  have hb := CoreArithmeticNs3666.convex_measure_le_lem_3988 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W Z')
  rw [h_step_hyp_7524, convex_measure_eq_lem_5852 h.1, convex_measure_eq_lem_5852 h.2.1] at hb
  refine ⟨CoreArithmeticNs3666.convex_measure_eq_lem_7478 ((sq_le_sq₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)).1
    (by rw [convex_measure_eq_lem_5852 hp, h.H, hb]; linarith)) ?_, h_step_hyp_7524⟩
  rw [hb, convex_measure_eq_lem_470 hp (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z Z'),
    convex_measure_eq_lem_470 hp (CombinatoricsGraphNs104.inj_eq_lem_156 Z Z')]
  linarith

theorem convex_measure_eq_lem_924 (g : convexMeasureDef_312) (y : W.M.F) : (g • y).schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 ∧ (g • y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem :=
  ⟨ConvexMeasureNs826.convex_measure_eq_lem_1608 _ (W.prop_fld_1460 g Unit) y, W.convex_measure_eq_lem_6816 g y⟩

theorem convex_measure_eq_lem_2236 (g : convexMeasureDef_312) {n n' y : W.M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 n n' y) :
    FilteredRingGrading.WittSubspacePointsNs4 (g • n) (g • n') (g • y) := fun a => by
  have e : g • FilteredRingGrading.propIndicator (y.step a) = FilteredRingGrading.propIndicator ((g • y).step a) :=
    (FilteredRingGrading.convex_measure_eq_lem_568 _ _ _ _ : ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom g) (W.prop_fld_1460 g Unit) (FilteredRingGrading.propIndicator (y.step a)) = _)
  have tensorLiouvilleDef_126 : ∀ x z : W.M.F, CoreArithmeticNs3666.tensorLiouvilleDef_126 (g • x) (g • z) = CoreArithmeticNs3666.tensorLiouvilleDef_126 x z := W.convex_measure_eq_lem_6266 g
  simpa only [FilteredRingGrading.ConvexMeasureShiftNs2, ← e, tensorLiouvilleDef_126] using h a

theorem convex_measure_eq_lem_1442 (g : convexMeasureDef_312) {n n' : W.M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : FilteredRingGrading.ConvexMeasureShiftNs (g • n) (g • n') :=
  ConvexMeasureNs826.convex_measure_eq_lem_2072 _ (W.prop_fld_1460 g Unit) h

end PlacedTensorLiouville.MatrixLinearNs370
