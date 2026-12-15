module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

section WittSubspaceNs1054
variable {I J : Finset CombinatoricsGraphNs16}
private theorem convex_measure_eq_lem_2152 (I : Finset CombinatoricsGraphNs16) : (ConvexMeasureNs406.F (coreArithmeticDef_826 I)).ConvexMeasureNs1992 I := ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl
private theorem convex_measure_eq_lem_6534 (I : Finset CombinatoricsGraphNs16) : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I).ConvexMeasureNs1992 I := ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top

private theorem convex_measure_eq_lem_6122 (I J : Finset CombinatoricsGraphNs16) :
    (ConvexMeasureNs406.F (coreArithmeticDef_826 I)).add (ConvexMeasureNs406.F (coreArithmeticDef_826 J)) = ConvexMeasureNs406.F (coreArithmeticDef_826 (I ∪ J)) := by
  funext t
  simp only [ConvexMeasureNs406.add, ConvexMeasureNs406.F, convex_measure_eq_lem_2564]
  split_ifs <;> simp
private theorem disjoint_eq_lem_50 (I J : Finset CombinatoricsGraphNs16) : (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I).add (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ J) = ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ (I ∪ J) := by
  funext t
  simp only [ConvexMeasureNs406.add, ConvexMeasureNs406.ArtinGaloisNs2422, convex_measure_eq_lem_2692, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem disjoint_eq_lem_12 (hd : Disjoint I J) : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) :=
  (congrArg W.F (convex_measure_eq_lem_6122 I J)).symm.trans (W.add I J _ _ (convex_measure_eq_lem_2152 I) (convex_measure_eq_lem_2152 J) hd)
theorem convex_measure_eq_of_disjoint_lem_66 (hd : Disjoint I J) : convexMeasureDef_424 W (I ∪ J) = convexMeasureDef_424 W I ⊞₂ convexMeasureDef_424 W J :=
  (congrArg W.F (disjoint_eq_lem_50 I J)).symm.trans (W.add I J _ _ (convex_measure_eq_lem_6534 I) (convex_measure_eq_lem_6534 J) hd)
theorem disjoint_eq_lem_36 (I : Finset CombinatoricsGraphNs16) : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) := W.convex_measure_eq_lem_4324 I
private theorem convex_measure_prop_of_disjoint_lem_18 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) (hd : Disjoint I J) :
    ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) (convexMeasureDef_424 W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.convex_measure_eq_zero_of_disjoint_lem_6 h (convex_measure_eq_lem_2152 J) hd) (W.convex_measure_eq_zero_of_disjoint_lem_6 h (convex_measure_eq_lem_6534 J) hd)).trans (add_zero 0)
theorem convex_measure_eq_of_disjoint_lem_68 (hd : Disjoint I J) : convexMeasureDef_424 W I = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) ⊞₂ convexMeasureDef_424 W (I ∪ J) := by
  rw [convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J))]
  exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 ((convex_measure_eq_lem_5090 _ _).trans (disjoint_eq_lem_36 J)) (convex_measure_prop_of_disjoint_lem_18 (convex_measure_eq_lem_6534 I) hd).symm).symm
theorem convex_measure_eq_zero_of_disjoint_lem (hd : Disjoint I J) : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J)) ⊞₂ convexMeasureDef_424 W J := by
  rw [disjoint_eq_lem_12 hd]
  exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 (disjoint_eq_lem_36 J) (convex_measure_prop_of_disjoint_lem_18 (convex_measure_eq_lem_2152 I) hd)).symm

private theorem convex_measure_eq_zero_lem_400 (I : Finset CombinatoricsGraphNs16) : (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)).integrable_integral_eq_of_tendsto_lem = 0 := (W.convex_measure_eq_zero_lem_364 ⟨I, convex_measure_eq_lem_2152 I⟩).1

theorem convex_measure_prop_lem_556 {S : W.M.Sub Unit} (h : S ∈ W.M.ConvexMeasureGenNs (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) Unit) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) S := by
  refine ConvexMeasureNs826.matrix_linear_prop_lem_266 (disjoint_eq_lem_36 I) (convex_measure_eq_zero_lem_400 I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.convex_measure_prop_of_disjoint_lem on (ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [ConvexMeasureNs406.convex_measure_eq_lem_310] at this
theorem convex_measure_eq_lem_4306 {S : W.M.Sub Unit} (h : ConvexMeasureNs1804 W I S) : FilteredRingGrading.ConvexMeasureShiftNs2 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) S := by
  refine ConvexMeasureNs826.matrix_linear_prop_lem_266 (disjoint_eq_lem_36 I) (convex_measure_eq_zero_lem_400 I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.convex_measure_prop_of_disjoint_lem ConvexMeasureNs406.combinatorics_graph_prop_lem_654 on hd a
  rwa [ConvexMeasureNs406.add_comm', ConvexMeasureNs406.convex_measure_eq_lem_310] at this

theorem ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 [W.IsDense] {y : W.M.F} (h : ConvexMeasureConeNs26 I y) : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) y := by
  obtain ⟨α, h₀, h₁⟩ := ConvexMeasureNs210.IsDense.matrix_linear_mem_of_mvpoly_poly_lem_134 (W := W)
  refine ((disjoint_eq_lem_36 I).polynomial_rings_iff_lem_330 y).2 ((closed_abs_eq_zero_lem_2 _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, sum_ne_zero_of_abs_lem, -, IsCombinatoricsGraphIffPred16⟩ := convex_measure_exists_lem_360 y (half_pos hε)
  obtain ⟨D, hd, matrix_eq_zero_lem_168⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have matrix_linear_eq_lem_3368 := disjoint_eq_lem_36 (W := W) (I ∪ D)
  have cc := abs_eq_zero_lem_22 matrix_linear_eq_lem_3368
  have hz : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ D))) (convexMeasureDef_424 W (I ∪ D)) z := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 z).1 fun t =>
    convex_measure_prop_lem_556 (ConvexMeasureNs826.matrix_linear_subset_lem_88 (disjoint_mem_lem_4 matrix_eq_zero_lem_168) (ConvexMeasureNs826.matrix_linear_exists_lem_1358 (IsCombinatoricsGraphIffPred16 t)))
  have top : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 D)) (convexMeasureDef_424 W D) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ D))) := by
    have := W.convex_measure_prop_of_disjoint_lem (convex_measure_eq_lem_2152 D) (convex_measure_eq_lem_2152 I) hd.symm
    rwa [convex_measure_eq_lem_6122, Finset.union_comm] at this
  have neg : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 D)) (convexMeasureDef_424 W D) (convexMeasureDef_424 W (I ∪ D)) := by
    have := W.convex_measure_prop_of_disjoint_lem (convex_measure_eq_lem_6534 D) (convex_measure_eq_lem_6534 I) hd.symm
    rwa [disjoint_eq_lem_50, Finset.union_comm] at this
  have abs_le_lem_984 := ConvexMeasureNs826.abs_prop_lem_36 h₀ h₁ (disjoint_eq_lem_36 D) (convex_measure_eq_zero_lem_400 D) matrix_linear_eq_lem_3368 top neg fun t => convex_measure_eq_lem_4306 (h.IsTensorLiouvilleLtPred hd.symm t)
  rw [(disjoint_eq_lem_36 D).polynomial_rings_iff_lem_330] at top neg abs_le_lem_984
  refine ⟨proj _ y, ?_, ((convex_measure_le_lem_2912 cc y hz).trans sum_ne_zero_of_abs_lem).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, convex_measure_eq_zero_of_disjoint_lem hd, convex_measure_eq_of_disjoint_lem_68 hd, convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 D))]
  exact (convex_measure_eq_zero_lem_826 ((convex_measure_eq_lem_5090 _ _).trans (disjoint_eq_lem_36 D)) matrix_linear_eq_lem_3368 (ConvexMeasureNs1122.symm top) (ConvexMeasureNs1122.symm neg)).2 _ (ConvexMeasureNs1122.symm abs_le_lem_984)
    (abelian_heights_mem_of_submodule_lem_2 cc y)
end WittSubspaceNs1054

namespace WittSubspaceNs122
theorem Is.top {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) : B.top W = IsMvpolyPolyIdealEqZeroPred12 W Z := by rw [WittSubspaceNs122.top, ← h]; rfl
theorem convex_measure_eq_zero_of_disjoint_lem (B : WittSubspaceNs122) : B.top W = B.g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 B.I) := by
  rw [IsMvpolyPolyIdealEqZeroPred12, convex_measure_iff_lem_304, convex_measure_eq_lem_3964 B.g ⟨_, convex_measure_eq_lem_2152 B.I⟩, ConvexMeasureNs406.convex_measure_eq_lem_6484]
  rfl
theorem matrix_linear_eq_lem_3368 (B : WittSubspaceNs122) : FilteredRingGrading.ConvexMeasureShiftNs (B.top W) (B.mvpoly_poly_eq_lem_14 W) := by
  rw [convex_measure_eq_zero_of_disjoint_lem]
  exact convex_measure_eq_lem_1442 B.g (disjoint_eq_lem_36 B.I)
theorem convex_measure_le_lem_2758 (g : convexMeasureDef_312) (B : WittSubspaceNs122) : (B.move g).top W = g • B.top W ∧ (B.move g).mvpoly_poly_eq_lem_14 W = g • B.mvpoly_poly_eq_lem_14 W := by
  rw [convex_measure_eq_zero_of_disjoint_lem, convex_measure_eq_zero_of_disjoint_lem]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem core_arithmetic_eq_zero_of_matrix_zmod_lem (B : WittSubspaceNs122) :
    B.mvpoly_poly_eq_lem_14 W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.polynomial_rings_iff_lem_290 else ⊤ := by
  rw [WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_424, convex_measure_eq_lem_3964 B.g ⟨_, convex_measure_eq_lem_6534 B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [ConvexMeasureNs406.move, ConvexMeasureNs406.ArtinGaloisNs2422, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem convex_measure_eq_lem_6070 {B B' : WittSubspaceNs122} (h : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290) : B.mvpoly_poly_eq_lem_14 W = B'.mvpoly_poly_eq_lem_14 W := by rw [core_arithmetic_eq_zero_of_matrix_zmod_lem, core_arithmetic_eq_zero_of_matrix_zmod_lem, h]
private theorem MatrixLinearNs2764.congr {B B' : WittSubspaceNs122} (h : B.polynomialRingsDef_42 = B'.polynomialRingsDef_42) (h' : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290) {y : W.M.F} (hy : B.MatrixLinearNs2764 W y) :
    B'.MatrixLinearNs2764 W y := by
  have back : ∀ {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, ConvexMeasureNs106.move_mul, e, ← ConvexMeasureNs106.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := ConvexMeasureNs352.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem convex_measure_iff_lem_244 {B B' : WittSubspaceNs122} (h : B.polynomialRingsDef_42 = B'.polynomialRingsDef_42) (h' : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290) (y : W.M.F) :
    B.MatrixLinearNs2764 W y ↔ B'.MatrixLinearNs2764 W y := ⟨MatrixLinearNs2764.congr h h', MatrixLinearNs2764.congr h.symm h'.symm⟩
theorem matrix_linear_eq_lem_3086 (B : WittSubspaceNs122) : B.ArtinGaloisNs2186 (B.top W) ∧ B.ArtinGaloisNs2186 (B.mvpoly_poly_eq_lem_14 W) := by
  rw [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.ArtinGaloisNs2186, convex_measure_eq_zero_of_disjoint_lem, WittSubspaceNs122.mvpoly_poly_eq_lem_14, inv_smul_smul, inv_smul_smul]
  exact ⟨convex_measure_exists_lem_350 (convex_measure_eq_lem_2152 B.I), convex_measure_exists_lem_350 (convex_measure_eq_lem_6534 B.I)⟩
private theorem convex_measure_le_lem_4386 {g : convexMeasureDef_312} {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} {Z : towerBound → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (convex_measure_eq_lem_1760 g⁻¹ Z) := by
  rw [← ConvexMeasureNs106.convex_measure_iff_lem_210 g.1, convex_measure_eq_lem_5010, ← ConvexMeasureNs106.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem MatrixLinearNs30.symm {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) : B.MatrixLinearNs30 B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem MatrixLinearNs30.coreArithmeticDef_324 {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.mvpoly_poly_eq_lem_14 W = B₁.mvpoly_poly_eq_lem_14 W ⊞₂ B₂.mvpoly_poly_eq_lem_14 W ∧ B₁.mvpoly_poly_eq_lem_14 W = B₂.top W ⊞₂ B.mvpoly_poly_eq_lem_14 W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : WittSubspaceNs122} {I}, B.polynomialRingsDef_42 = (WittSubspaceNs122.mk g I).polynomialRingsDef_42 → B.top W = g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := fun {B I} e => by
    rw [← convex_measure_eq_zero_of_disjoint_lem ⟨g, I⟩, WittSubspaceNs122.top, WittSubspaceNs122.top, e]
  have neg : ∀ {B : WittSubspaceNs122} {I}, B.polynomial_rings_iff_lem_290 = (WittSubspaceNs122.mk g I).polynomial_rings_iff_lem_290 → B.mvpoly_poly_eq_lem_14 W = g • convexMeasureDef_424 W I := convex_measure_eq_lem_6070
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, ← disjoint_eq_lem_12 hd, ← convex_measure_eq_of_disjoint_lem_68 hd,
    ← convex_measure_eq_of_disjoint_lem_66 hd]
  exact ⟨rfl, rfl, rfl⟩
theorem MatrixLinearNs30.on {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) {y : W.M.F} (hy : B₁.ArtinGaloisNs2186 y) : B.ArtinGaloisNs2186 y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (convex_measure_iff_lem_140 v c y).2 (ConvexMeasureConeNs26.mono ((convex_measure_iff_lem_140 v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem MatrixLinearNs30.IsTensorLiouvilleLtPred {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) {y : W.M.F} (hy : B.MatrixLinearNs2764 W y) : B₁.MatrixLinearNs2764 W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (convex_measure_iff_lem_244 v₁ c₁ y).2 (ConvexMeasureNs352.mono ((convex_measure_iff_lem_244 v c y).1 hy) Finset.subset_union_left)
theorem closed_abs_eq_lem_18 (B : WittSubspaceNs122) : ConvexMeasureConeNs22 {y | B.MatrixLinearNs2764 W y} ∧ IsClosed {y | B.MatrixLinearNs2764 W y} := by
  obtain ⟨cone, closed⟩ := closed_abs_eq_lem_14 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, WittSubspaceNs122.MatrixLinearNs2764, convex_measure_eq_zero_lem_972]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, WittSubspaceNs122.MatrixLinearNs2764, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, WittSubspaceNs122.MatrixLinearNs2764, convex_measure_eq_lem_3814]
    exact cone.box _ hx _ hy
private theorem convex_measure_prop_lem_222 {B : WittSubspaceNs122} {y : W.M.F}
    (h : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 B.I)) (convexMeasureDef_424 W B.I) (B.g⁻¹ • y)) : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y := by
  have := convex_measure_eq_lem_2236 B.g h
  rwa [smul_inv_smul, ← convex_measure_eq_zero_of_disjoint_lem] at this
theorem convex_measure_prop_of_zmod_lem_20 {B : WittSubspaceNs122} {y : W.M.F} (h : B.MatrixLinearNs2764 W y) : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y :=
  convex_measure_prop_lem_222 fun t => convex_measure_eq_lem_4306 (h t)
end WittSubspaceNs122

variable [W.IsDense]
theorem WittSubspaceNs122.MatrixLinearNs30.convex_measure_eq_lem_2674 {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) {y : W.M.F} (hy : B₂.ArtinGaloisNs2186 y) : B₁.MatrixLinearNs2764 W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (WittSubspaceNs122.convex_measure_iff_lem_244 v₁ c₁ y).2 (ConvexMeasureConeNs26.IsTensorLiouvilleLtPred ((WittSubspaceNs122.convex_measure_iff_lem_140 v₂ c₂ y).1 hy) hd)
theorem ConvexMeasureConeNs2.IsTensorLiouvilleLtPred {Z : towerBound → Γ} {y : W.M.F} (h : ConvexMeasureConeNs2 Z y) {B : WittSubspaceNs122} (IsConvexMeasureExistsPred82 : B.IsConvexMeasureLePred66 Z) : B.MatrixLinearNs2764 W y := by
  obtain ⟨A, hA⟩ := (IsConvexMeasureExistsPred82.1.convex_measure_eq_lem_1760 B.g⁻¹).convex_measure_exists_lem_58
  have on : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker (convex_measure_eq_lem_1760 B.g⁻¹ Z)) (A \ B.I) :=
    (convex_measure_eq_lem_1586 A B.I).le.trans (sup_le hA (WittSubspaceNs122.convex_measure_le_lem_4386 IsConvexMeasureExistsPred82.2))
  exact ((h.smul B.g⁻¹).convex_measure_prop_lem_1182 (convex_measure_iff_lem_274.2 on)).IsTensorLiouvilleLtPred Finset.disjoint_sdiff
theorem WittSubspaceNs122.convex_measure_eq_lem_4804 {B : WittSubspaceNs122} {y : W.M.F} (h : B.ArtinGaloisNs2186 y) : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y :=
  WittSubspaceNs122.convex_measure_prop_lem_222 (ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 h)
theorem WittSubspaceNs122.convex_measure_eq_lem_2624 {B : WittSubspaceNs122} {x y : W.M.F} (hx : B.ArtinGaloisNs2186 x) (hy : B.ArtinGaloisNs2186 y) :
    tensorLiouvilleDef_126 (B.top W) (x ⊞₂ y) = tensorLiouvilleDef_126 (B.top W) x + tensorLiouvilleDef_126 (B.top W) y :=
  ConvexMeasureNs1122.convex_measure_eq_lem_5946 B.matrix_linear_eq_lem_3368 ((B.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 x).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 hx)) ((B.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 y).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 hy))
theorem convex_measure_eq_lem_2624 [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {x y : W.M.F} (hx : ConvexMeasureConeNs2 E x) (hy : ConvexMeasureConeNs2 E y) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (x ⊞₂ y) = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) x + tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) y := by
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  rw [← hB.top]
  exact WittSubspaceNs122.convex_measure_eq_lem_2624 (hx.on hB.ge) (hy.on hB.ge)

end PlacedTensorLiouville.MatrixLinearNs370
