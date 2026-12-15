module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1164

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

section WittSubspaceNs1054

variable {I J : Finset CombinatoricsGraphNs16}

private theorem disjoint_eq_lem_52 (I : Finset CombinatoricsGraphNs16) : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = W.F (ConvexMeasureNs406.F (coreArithmeticDef_826 I)) := by
  rw [IsMvpolyPolyIdealEqZeroPred12, convex_measure_iff_lem_304]

private theorem convex_measure_prop_of_disjoint_lem_12 {I D : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I)
    (h : Disjoint I D) : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 D)) (convexMeasureDef_424 W D) (W.F x) := by
  rw [disjoint_eq_lem_52]
  show tensorLiouvilleDef_126 (W.F x) (W.F (ConvexMeasureNs406.F (coreArithmeticDef_826 D))) + tensorLiouvilleDef_126 (W.F x) (W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ D)) = 0
  rw [W.convex_measure_eq_zero_of_disjoint_lem_6 hx (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl) h, W.convex_measure_eq_zero_of_disjoint_lem_6 hx (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top) h, add_zero]

private theorem convex_measure_eq_zero_lem_62 {I D : Finset CombinatoricsGraphNs16} (h : Disjoint I D) :
    ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 D)) (convexMeasureDef_424 W D) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) :=
  disjoint_eq_lem_52 (W := W) I ▸ convex_measure_prop_of_disjoint_lem_12 (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl) h

theorem disjoint_eq_lem_12 (hd : Disjoint I J) : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) := by
  rw [← (convex_measure_eq_zero_lem_1022 (convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I)
    (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 J) hd)).1, IsMvpolyPolyIdealEqZeroPred12, IsMvpolyPolyIdealEqZeroPred12, convex_measure_eq_lem_7580, convex_measure_iff_lem_304, convex_measure_iff_lem_304, convex_measure_iff_lem_304, convex_measure_eq_lem_2564]

theorem convex_measure_eq_of_disjoint_lem_66 (hd : Disjoint I J) : convexMeasureDef_424 W (I ∪ J) = convexMeasureDef_424 W I ⊞₂ convexMeasureDef_424 W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top) (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top) hd
  simp only [ConvexMeasureNs406.ArtinGaloisNs2422, ConvexMeasureNs406.add, convex_measure_eq_lem_2692]; split_ifs <;> first | rfl | simp

theorem disjoint_eq_lem_36 (I : Finset CombinatoricsGraphNs16) : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) :=
  disjoint_eq_lem_52 (W := W) I ▸ W.convex_measure_eq_lem_4324 I

theorem convex_measure_eq_of_disjoint_lem_68 (hd : Disjoint I J) : convexMeasureDef_424 W I = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J) ⊞₂ convexMeasureDef_424 W (I ∪ J) := by
  rw [convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_5090]
  exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 ((convex_measure_eq_lem_5090 _ _).trans (disjoint_eq_lem_36 J))
    (convex_measure_prop_of_disjoint_lem_12 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top) hd).symm).symm

theorem convex_measure_eq_zero_of_disjoint_lem (hd : Disjoint I J) : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I ∪ J)) ⊞₂ convexMeasureDef_424 W J := by
  rw [disjoint_eq_lem_12 hd]; exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 (disjoint_eq_lem_36 J) (convex_measure_eq_zero_lem_62 hd)).symm

theorem convex_measure_prop_lem_556 {S : W.M.Sub Unit} (h : S ∈ W.M.ConvexMeasureGenNs (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) Unit) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) S := by
  rw [disjoint_eq_lem_52]
  refine ConvexMeasureNs826.matrix_linear_prop_lem_266 (W.convex_measure_eq_lem_4324 I) (W.convex_measure_eq_zero_lem_364 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [ConvexMeasureNs406.convex_measure_eq_lem_310] using
    W.convex_measure_prop_of_disjoint_lem hx (ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (I := ∅)) (Finset.disjoint_empty_right I) a

theorem convex_measure_eq_lem_4306 {S : W.M.Sub Unit} (h : ConvexMeasureNs1804 W I S) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) S := by
  rw [disjoint_eq_lem_52]
  refine ConvexMeasureNs826.matrix_linear_prop_lem_266 (W.convex_measure_eq_lem_4324 I) (W.convex_measure_eq_zero_lem_364 ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [ConvexMeasureNs406.add_comm', ConvexMeasureNs406.convex_measure_eq_lem_310] using W.convex_measure_prop_of_disjoint_lem (ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (I := I)) hx hd a

theorem ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 [W.IsDense] {y : W.M.F} (h : ConvexMeasureConeNs26 I y) :
    FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) y := by
  obtain ⟨α, α₀, α₁⟩ := ConvexMeasureNs210.IsDense.matrix_linear_mem_of_mvpoly_poly_lem_134 W
  rw [(disjoint_eq_lem_36 I).convex_measure_iff_lem_44]
  refine (closed_abs_eq_zero_lem_2 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, IsCombinatoricsGraphIffPred16⟩ := convex_measure_exists_lem_360 y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have h_step_hyp_41280 := disjoint_eq_lem_36 (W := W) (J \ I)
  have h_eq_hyp_5562 : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_424 W (J \ I)) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (J \ I))) := (convex_measure_eq_lem_5090 _ _).trans h_step_hyp_41280
  have h_eq_hyp_3310 := disjoint_eq_lem_36 (W := W) (I ∪ J \ I)
  have pm := disjoint_eq_lem_12 (W := W) hID ▸ ConvexMeasureNs1122.box h_step_hyp_41280 (convex_measure_eq_zero_lem_62 hID) (convex_measure_eq_lem_1828 h_step_hyp_41280)
  have pm' := convex_measure_eq_of_disjoint_lem_66 (W := W) hID ▸
    ConvexMeasureNs1122.box h_step_hyp_41280 (convex_measure_prop_of_disjoint_lem_12 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top) hID) (convex_measure_eq_lem_1828 h_eq_hyp_5562).symm
  have h_eq_hyp_1236 := ConvexMeasureNs826.abs_prop_lem_36 α₀ α₁ h_step_hyp_41280
    (disjoint_eq_lem_52 (W := W) _ ▸ (W.convex_measure_eq_zero_lem_364 ⟨_, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩).1) h_eq_hyp_3310
    (h_step_hyp_41280.convex_measure_iff_lem_44.2 pm) (h_step_hyp_41280.convex_measure_iff_lem_44.2 pm') (convex_measure_eq_lem_4306 <| ConvexMeasureConeNs26.IsTensorLiouvilleLtPred h hID.symm ·)
  have IsNormAbsLtPred := CoreArithmeticNs3666.convex_measure_eq_zero_lem_826 h_eq_hyp_5562 h_eq_hyp_3310 pm.symm pm'.symm
  have polynomial_rings_prop_lem_2038 := (show FilteredRingGrading.ConvexMeasureShiftNs _ _ from IsNormAbsLtPred.1).convex_measure_iff_lem_44.2
    (IsNormAbsLtPred.2 _ (h_step_hyp_41280.convex_measure_iff_lem_44.1 h_eq_hyp_1236).symm (CoreArithmeticNs176.abelian_heights_mem_of_submodule_lem_2 (abs_eq_zero_lem_22 h_eq_hyp_3310) y))
  rw [← convex_measure_eq_zero_of_disjoint_lem hID, convex_measure_eq_lem_5090, ← convex_measure_eq_of_disjoint_lem_68 hID] at polynomial_rings_prop_lem_2038
  refine ⟨_, (disjoint_eq_lem_36 I).convex_measure_iff_lem_44.1 polynomial_rings_prop_lem_2038, (CoreArithmeticNs176.convex_measure_le_lem_2912 (abs_eq_zero_lem_22 h_eq_hyp_3310) y
    (h_eq_hyp_3310.convex_measure_iff_lem_44.1 fun t => convex_measure_prop_lem_556 (ConvexMeasureNs826.matrix_linear_subset_lem_88 (disjoint_mem_lem_4 ?_)
      (ConvexMeasureNs826.matrix_linear_exists_lem_1358 (IsCombinatoricsGraphIffPred16 t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end WittSubspaceNs1054

namespace WittSubspaceNs122

private theorem submodule_eq_lem_124 (g : convexMeasureDef_312) : (⊥ : ConvexMeasureNs106 CombinatoricsGraphNs16).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [ConvexMeasureNs106.move]; simp

private theorem convex_measure_eq_lem_548 (g : convexMeasureDef_312) : (⊤ : ConvexMeasureNs106 CombinatoricsGraphNs16).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [ConvexMeasureNs106.move]

theorem Is.top {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) : B.top W = IsMvpolyPolyIdealEqZeroPred12 W Z := by
  simp only [WittSubspaceNs122.top, IsMvpolyPolyIdealEqZeroPred12, show Setoid.ker Z = B.polynomialRingsDef_42 from h]

theorem convex_measure_eq_zero_of_disjoint_lem (B : WittSubspaceNs122) : B.top W = B.g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 B.I) := by
  rw [convex_measure_eq_lem_5350 B.g (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 B.I)]
  simp only [WittSubspaceNs122.top, IsMvpolyPolyIdealEqZeroPred12, convex_measure_eq_lem_5010, convex_measure_iff_lem_304, WittSubspaceNs122.polynomialRingsDef_42]

theorem matrix_linear_eq_lem_3368 (B : WittSubspaceNs122) : FilteredRingGrading.ConvexMeasureShiftNs (B.top W) (B.mvpoly_poly_eq_lem_14 W) :=
  (WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem (W := W) B) ▸ convex_measure_eq_lem_1442 B.g (disjoint_eq_lem_36 B.I)

theorem convex_measure_le_lem_2758 (g : convexMeasureDef_312) (B : WittSubspaceNs122) :
    (B.move g).top W = g • B.top W ∧ (B.move g).mvpoly_poly_eq_lem_14 W = g • B.mvpoly_poly_eq_lem_14 W := by
  simp [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem, WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.move, mul_smul]

theorem convex_measure_eq_lem_6070 {B B' : WittSubspaceNs122} (h : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290) : B.mvpoly_poly_eq_lem_14 W = B'.mvpoly_poly_eq_lem_14 W := by
  simp only [WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_424]; repeat rw [convex_measure_eq_lem_3964 _ ⟨_, ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top⟩]
  congr 1; funext t; simp only [ConvexMeasureNs406.move, ConvexMeasureNs406.ArtinGaloisNs2422, top_inf_eq]
  split_ifs <;> first | exact h | rw [submodule_eq_lem_124, submodule_eq_lem_124] | rw [convex_measure_eq_lem_548, convex_measure_eq_lem_548]

theorem convex_measure_iff_lem_244 {B B' : WittSubspaceNs122} (h : B.polynomialRingsDef_42 = B'.polynomialRingsDef_42) (h' : B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290) (y : W.M.F) :
    B.MatrixLinearNs2764 W y ↔ B'.MatrixLinearNs2764 W y := by
  suffices ∀ {B B' : WittSubspaceNs122}, B.polynomialRingsDef_42 = B'.polynomialRingsDef_42 → B.polynomial_rings_iff_lem_290 = B'.polynomial_rings_iff_lem_290 → WittSubspaceNs122.MatrixLinearNs2764 W B y → WittSubspaceNs122.MatrixLinearNs2764 W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' core_arithmetic_eq_lem_15176 hc hy
  have back {V U} (e : ConvexMeasureNs106.move B.g.1 V = ConvexMeasureNs106.move B'.g.1 U) : ConvexMeasureNs106.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (ConvexMeasureNs106.move (B'.g⁻¹).1) e).trans (congrArg (ConvexMeasureNs106.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [WittSubspaceNs122.MatrixLinearNs2764, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    ConvexMeasureNs352.move (back core_arithmetic_eq_lem_15176) (back hc) hy

theorem matrix_linear_eq_lem_3086 (B : WittSubspaceNs122) : B.ArtinGaloisNs2186 (B.top W) ∧ B.ArtinGaloisNs2186 (B.mvpoly_poly_eq_lem_14 W) := by
  simp only [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem, WittSubspaceNs122.mvpoly_poly_eq_lem_14, inv_smul_smul, IsMvpolyPolyIdealEqZeroPred12, convex_measure_iff_lem_304, convexMeasureDef_424]
  exact ⟨convex_measure_exists_lem_350 (ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl), convex_measure_exists_lem_350 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top)⟩

theorem MatrixLinearNs30.symm {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) : B.MatrixLinearNs30 B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem MatrixLinearNs30.coreArithmeticDef_324 {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.mvpoly_poly_eq_lem_14 W = B₁.mvpoly_poly_eq_lem_14 W ⊞₂ B₂.mvpoly_poly_eq_lem_14 W ∧ B₁.mvpoly_poly_eq_lem_14 W = B₂.top W ⊞₂ B.mvpoly_poly_eq_lem_14 W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : WittSubspaceNs122} {I : Finset CombinatoricsGraphNs16} (core_arithmetic_eq_lem_15176 : C.polynomialRingsDef_42 = ({ g := g, I := I } : WittSubspaceNs122).polynomialRingsDef_42) :
      C.top W = g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := by simp only [WittSubspaceNs122.top, core_arithmetic_eq_lem_15176]; exact WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem _
  have neg {C : WittSubspaceNs122} {I : Finset CombinatoricsGraphNs16} (hc : C.polynomial_rings_iff_lem_290 = ({ g := g, I := I } : WittSubspaceNs122).polynomial_rings_iff_lem_290) :
      C.mvpoly_poly_eq_lem_14 W = g • convexMeasureDef_424 W I := WittSubspaceNs122.convex_measure_eq_lem_6070 hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, MatrixLinearNs370.disjoint_eq_lem_12 hd, convex_measure_eq_lem_3814]
  · rw [neg h', neg h₁', neg h₂', MatrixLinearNs370.convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_3814]
  · rw [neg h₁', top h₂, neg h', MatrixLinearNs370.convex_measure_eq_of_disjoint_lem_68 hd, convex_measure_eq_lem_3814]

theorem MatrixLinearNs30.on {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) {y : W.M.F} (hy : B₁.ArtinGaloisNs2186 y) : B.ArtinGaloisNs2186 y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (convex_measure_iff_lem_140 h h' y).2 fun k I' hr hdis =>
    (convex_measure_iff_lem_140 h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem MatrixLinearNs30.IsTensorLiouvilleLtPred {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) {y : W.M.F} (hy : B.MatrixLinearNs2764 W y) :
    B₁.MatrixLinearNs2764 W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (WittSubspaceNs122.convex_measure_iff_lem_244 h₁ h₁' y).2
    (ConvexMeasureNs352.mono ((WittSubspaceNs122.convex_measure_iff_lem_244 h h' y).1 hy) Finset.subset_union_left)

theorem closed_abs_eq_lem_18 (B : WittSubspaceNs122) : ConvexMeasureConeNs22 {y | B.MatrixLinearNs2764 W y} ∧ IsClosed {y | B.MatrixLinearNs2764 W y} := by
  obtain ⟨cone, closed⟩ := closed_abs_eq_lem_14 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (convex_measure_eq_zero_lem_972 (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (convex_measure_eq_lem_360 W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (convex_measure_eq_lem_3814 B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem matrix_iff_lem_180 {B : WittSubspaceNs122} {y : W.M.F}
    (h : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 B.I)) (convexMeasureDef_424 W B.I) (B.g⁻¹ • y)) : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y := by
  have IsSumEqZeroPred6 := convex_measure_eq_lem_2236 B.g h
  rwa [smul_inv_smul, ← WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem] at IsSumEqZeroPred6

theorem convex_measure_prop_of_zmod_lem_20 {B : WittSubspaceNs122} {y : W.M.F} (h : B.MatrixLinearNs2764 W y) : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y :=
  matrix_iff_lem_180 fun a => convex_measure_eq_lem_4306 (h a)

end WittSubspaceNs122

variable [W.IsDense]

theorem WittSubspaceNs122.MatrixLinearNs30.convex_measure_eq_lem_2674 {B B₁ B₂ : WittSubspaceNs122} (h : B.MatrixLinearNs30 B₁ B₂) {y : W.M.F} (hy : B₂.ArtinGaloisNs2186 y) :
    B₁.MatrixLinearNs2764 W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (WittSubspaceNs122.convex_measure_iff_lem_244 h₁ h₁' y).2 (ConvexMeasureConeNs26.IsTensorLiouvilleLtPred ((WittSubspaceNs122.convex_measure_iff_lem_140 h₂ h₂' y).1 hy) hd)

theorem ConvexMeasureConeNs2.IsTensorLiouvilleLtPred {Z : towerBound → Γ} {y : W.M.F} (h : ConvexMeasureConeNs2 Z y) {B : WittSubspaceNs122} (IsConvexMeasureExistsPred82 : B.IsConvexMeasureLePred66 Z) : B.MatrixLinearNs2764 W y := by
  obtain ⟨⟨J, matrix_eq_zero_lem_168⟩, hle⟩ := CombinatoricsGraphNs104.disjoint_eq_lem_70 B ▸ CombinatoricsGraphNs104.convex_measure_eq_lem_7504 IsConvexMeasureExistsPred82 B.g⁻¹
  have dep : DependsOn (convex_measure_eq_lem_1760 B.g⁻¹ Z) ((J \ B.I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    convex_measure_iff_lem_274.2 (show coreArithmeticDef_826 (J \ B.I) ≤ _ from
      convex_measure_eq_lem_1586 J B.I ▸ sup_le (convex_measure_iff_lem_274.1 matrix_eq_zero_lem_168) hle)
  exact ConvexMeasureConeNs26.IsTensorLiouvilleLtPred (fun k I' hr hdis =>
    ConvexMeasureConeNs2.smul h B.g⁻¹ k (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem WittSubspaceNs122.convex_measure_eq_lem_4804 {B : WittSubspaceNs122} {y : W.M.F} (h : B.ArtinGaloisNs2186 y) : FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y :=
  WittSubspaceNs122.matrix_iff_lem_180 (ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 h)

theorem WittSubspaceNs122.convex_measure_eq_lem_2624 {B : WittSubspaceNs122} {x y : W.M.F} (hx : B.ArtinGaloisNs2186 x) (hy : B.ArtinGaloisNs2186 y) :
    tensorLiouvilleDef_126 (B.top W) (x ⊞₂ y) = tensorLiouvilleDef_126 (B.top W) x + tensorLiouvilleDef_126 (B.top W) y :=
  FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_5946 (WittSubspaceNs122.matrix_linear_eq_lem_3368 B) (WittSubspaceNs122.convex_measure_eq_lem_4804 hx) (WittSubspaceNs122.convex_measure_eq_lem_4804 hy)

theorem convex_measure_eq_lem_2624 [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {x y : W.M.F} (hx : ConvexMeasureConeNs2 E x)
    (hy : ConvexMeasureConeNs2 E y) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (x ⊞₂ y) = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) x + tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hE <| convex_measure_prop_of_disjoint_lem_2
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← WittSubspaceNs122.Is.top hB]
  exact WittSubspaceNs122.convex_measure_eq_lem_2624 (ConvexMeasureConeNs2.on hx hB.ge) (ConvexMeasureConeNs2.on hy hB.ge)

end PlacedTensorLiouville.MatrixLinearNs370
