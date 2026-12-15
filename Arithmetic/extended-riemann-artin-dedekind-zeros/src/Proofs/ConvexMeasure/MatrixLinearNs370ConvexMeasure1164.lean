module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

private theorem convex_measure_prop_lem_1164 {r s : Setoid (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {ω μ ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem convex_measure_eq_lem_1586 (A I : Finset CombinatoricsGraphNs16) : coreArithmeticDef_826 (A \ I) = coreArithmeticDef_826 A ⊔ IsTensorLiouvilleLtPred I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (CombinatoricsGraphNs422.combinatorics_graph_le_lem_1876 Finset.sdiff_subset) CombinatoricsGraphNs422.combinatorics_graph_le_lem_64)
  simp only [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Finset.mem_sdiff] at h
  exact convex_measure_prop_lem_1164 (μ := fun n => if n ∈ I then ω n else ω' n)
    (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun _ _ => by grind) (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun _ _ => by grind)

theorem convex_measure_mem_lem_118 (A I : Finset CombinatoricsGraphNs16) : IsTensorLiouvilleLtPred (A \ I) = coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384, Finset.mem_sdiff]; grind

theorem convex_measure_eq_lem_2564 (I J : Finset CombinatoricsGraphNs16) : coreArithmeticDef_826 (I ∪ J) = coreArithmeticDef_826 I ⊓ coreArithmeticDef_826 J :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_2564 I J

theorem convex_measure_eq_lem_2692 (I J : Finset CombinatoricsGraphNs16) : IsTensorLiouvilleLtPred (I ∪ J) = IsTensorLiouvilleLtPred I ⊔ IsTensorLiouvilleLtPred J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (CombinatoricsGraphNs422.combinatorics_graph_le_lem_794 Finset.subset_union_left) (CombinatoricsGraphNs422.combinatorics_graph_le_lem_794 Finset.subset_union_right))
  simp only [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384, Finset.mem_union, not_or] at h
  exact convex_measure_prop_lem_1164 (μ := fun n => if n ∈ I then ω' n else ω n)
    (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun _ _ => by grind) (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun _ _ => by grind)

theorem combinatorics_graph_eq_of_disjoint_lem_34 {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred I := by
  rw [CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_34 hd, ConvexMeasureNs106.convex_measure_eq_lem_182, hg.convex_measure_eq_lem_6970.1,
    (hg.mono Finset.subset_union_right).convex_measure_eq_lem_6970.2]

theorem convex_measure_mem_lem_412 (g : convexMeasureDef_312) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem convex_measure_mem_lem_92 {g : convexMeasureDef_312} {J J' : Finset CombinatoricsGraphNs16} (h₁ : (coreArithmeticDef_826 J).move g.1 = coreArithmeticDef_826 J')
    (h₂ : (IsTensorLiouvilleLtPred J).move g.1 = IsTensorLiouvilleLtPred J') {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J) :
    (W.act.hom g).app Unit U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.core_arithmetic_eq_lem_21950 g x a ⟨_, hx⟩⟩

theorem disjoint_mem_lem_4 {I J : Finset CombinatoricsGraphNs16} (h : I ⊆ J) :
    convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I ⊆ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 hx h, e⟩

theorem convex_measure_eq_of_disjoint_lem_42 {g : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.core_arithmetic_eq_lem_21950 g x a hx, hxJ.convex_measure_eq_of_disjoint_lem_18 hg hd]

theorem ConvexMeasureNs1804.move {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h₁ : (coreArithmeticDef_826 I').move g.1 = coreArithmeticDef_826 I)
    (h₂ : (IsTensorLiouvilleLtPred I').move g.1 = IsTensorLiouvilleLtPred I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : ConvexMeasureNs1804 W I' S) :
    ConvexMeasureNs1804 W I ((W.act.hom g).app ι S) := by
  refine ConvexMeasureNs826.matrix_linear_mem_lem_574 (W.prop_fld_1460 g ι) (fun U hU => ?_) h
  obtain ⟨J, matrix_eq_zero_lem_168, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, h_step_hyp_51370⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).convex_measure_eq_lem_6970
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, matrix_eq_zero_lem_168.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, convex_measure_mem_lem_92 ?_ ?_ (disjoint_mem_lem_4 hJ' hU)⟩
  · rw [convex_measure_eq_lem_1586, ConvexMeasureNs106.convex_measure_iff_lem_254, hfB, h₂, ← convex_measure_eq_lem_1586]
  · rw [convex_measure_mem_lem_118, ConvexMeasureNs106.convex_measure_eq_lem_182, h₁, h_step_hyp_51370, ← convex_measure_mem_lem_118]

theorem ConvexMeasureNs352.move {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h₁ : (coreArithmeticDef_826 I').move g.1 = coreArithmeticDef_826 I)
    (h₂ : (IsTensorLiouvilleLtPred I').move g.1 = IsTensorLiouvilleLtPred I) {y : W.M.F} (h : ConvexMeasureNs352 W I' y) :
    ConvexMeasureNs352 W I (g • y) := fun t => ConvexMeasureNs1804.move h₁ h₂ (h t)

theorem closed_abs_eq_lem_16 (𝒰 : Set (W.M.Sub Unit)) : ConvexMeasureNs1130 (W.M.ConvexMeasureGenNs 𝒰 Unit) where
  top := by
    rw [← CoreArithmeticNs170.Sub.matrix_abs_lt_lem (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact ConvexMeasureNs826.convex_measure_mem_lem_376 (CoreArithmeticNs170.ConvexMeasureNs104.comap 0 (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit))
  bot := ConvexMeasureNs826.convex_measure_mem_lem_376 (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit)
  sup := (ConvexMeasureNs826.convex_measure_iff_lem_240 𝒰).sup
  inf := (ConvexMeasureNs826.convex_measure_iff_lem_240 𝒰).inf
  lim := fun _ => ConvexMeasureNs826.matrix_linear_mem_lem_34

theorem closed_abs_eq_lem_14 (I : Finset CombinatoricsGraphNs16) :
    ConvexMeasureConeNs22 {y | ConvexMeasureNs352 W I y} ∧ IsClosed {y | ConvexMeasureNs352 W I y} :=
  have h := closed_abs_eq_lem_16 (W := W) (IsDisjointAbsExistsPred W I)
  ⟨⟨h.convex_measure_ne_zero_lem_168, fun c _ => h.convex_measure_eq_lem_7182 c, fun _ hx _ => h.convex_measure_prop_lem_1492 hx⟩, h.closed_abs_mem_lem⟩

theorem ConvexMeasureNs352.mono {I J : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureNs352 W I y)
    (matrix_eq_zero_lem_168 : J ⊆ I) : ConvexMeasureNs352 W J y :=
  fun t => ConvexMeasureNs826.matrix_linear_subset_lem_88 (𝒰 := IsDisjointAbsExistsPred W I) (𝒰' := IsDisjointAbsExistsPred W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left matrix_eq_zero_lem_168, hU⟩) (h t)

theorem ConvexMeasureNs352.g {I I' : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureNs352 W I y) {g : convexMeasureDef_312}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : ConvexMeasureNs352 W I (g • y) := by
  refine h.move ?_ (combinatorics_graph_eq_of_disjoint_lem_34 hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, convex_measure_eq_lem_1586, ConvexMeasureNs106.convex_measure_iff_lem_254,
    (hg.mono Finset.subset_union_right).convex_measure_eq_lem_6970.1, hg.convex_measure_eq_lem_6970.2]

theorem convex_measure_prop_lem_890 {I : Finset CombinatoricsGraphNs16} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.ConvexMeasureGenNs (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) Unit) : ConvexMeasureConeNs26 I y :=
  fun g _ hg hd => FilteredRingGrading.ext (funext fun t => by
    rw [convex_measure_mem_lem_412]
    exact ConvexMeasureNs826.matrix_linear_eq_lem_9376 (W.prop_fld_1460 g Unit)
        (fun _ => convex_measure_eq_of_disjoint_lem_42 hg hd.symm) (h t))

theorem convex_measure_exists_lem_350 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) : ConvexMeasureConeNs26 I (W.F x) :=
  convex_measure_prop_lem_890 fun t => ConvexMeasureNs826.convex_measure_mem_lem_376 (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

theorem convex_measure_exists_lem_498 {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 W.IsAbsExistsPred4 ι S) :
    ∃ I, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, matrix_eq_zero_lem_168⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (disjoint_mem_lem_4 Finset.subset_union_left hU);
        exact matrix_eq_zero_lem_168.mono fun _ hU => .gen (disjoint_mem_lem_4 Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

theorem convex_measure_exists_lem_190 {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, CoreArithmeticNs170.ConvexMeasureNs104 W.IsAbsExistsPred4 ι T ∧ ConvexMeasureNs2062.convexMeasureDef_34 S T < ε :=
  (show S ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 ι by rw [ConvexMeasureNs210.IsDense.dense]; trivial) ε hε

theorem convex_measure_exists_lem_360 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset CombinatoricsGraphNs16) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, IsCombinatoricsGraphIffPred16⟩ := Metric.dense_iff.1
    (FilteredRingGrading.abs_mem_lem_246 (𝒟 := {S | CoreArithmeticNs170.ConvexMeasureNs104 W.IsAbsExistsPred4 Unit S}) (.gen W.convex_measure_mem_lem_316) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => convex_measure_exists_lem_190 a) y ε hε
  have := fin.fintype
  choose names h_step_hyp_38256 using fun S : Set.range z.step => convex_measure_exists_lem_498 (S.2.choose_spec ▸ IsCombinatoricsGraphIffPred16 _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (h_step_hyp_38256 ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (disjoint_mem_lem_4 (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

private theorem convex_measure_eq_lem_3518 {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (convexMeasureDef_94 τ))
    (A : Finset CombinatoricsGraphNs16) : ConvexMeasureNs106.move (convexMeasureDef_264 τ) (coreArithmeticDef_826 (A.image (convexMeasureDef_94 τ))) = coreArithmeticDef_826 A ∧
      ConvexMeasureNs106.move (convexMeasureDef_264 τ) (IsTensorLiouvilleLtPred (A.image (convexMeasureDef_94 τ))) = IsTensorLiouvilleLtPred A := by
  have point (ω : towerBound) (m : CombinatoricsGraphNs16) : convexMeasureDef_264 τ ω (convexMeasureDef_94 τ m) = ω m := by
    simp only [convexMeasureDef_264, convexMeasureDef_94, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [ConvexMeasureNs106.move, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_2634 inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem ConvexMeasureConeNs26.IsTensorLiouvilleLtPred {I I' : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureConeNs26 I y) (hd : Disjoint I' I) :
    ConvexMeasureNs352 W I' y := by
  refine (closed_abs_eq_lem_14 I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, IsCombinatoricsGraphIffPred16⟩ := convex_measure_exists_lem_360 y (half_pos hε)
  obtain ⟨g, I'', core_arithmetic_eq_lem_5888, ex⟩ := disjoint_exists_lem_6 I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at core_arithmetic_eq_lem_5888
  have fix : g • y = y := h g _ (CombinatoricsGraphNs702.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, core_arithmetic_eq_lem_5888.2.1.symm⟩)
  obtain ⟨τ, hg, inv, IsAbsExistsPred156, -⟩ := ex
  obtain ⟨h_step_hyp_62020, h_step_hyp_42538⟩ := convex_measure_eq_lem_3518 inv I'
  rw [← hg, IsAbsExistsPred156] at h_step_hyp_62020 h_step_hyp_42538
  refine ⟨g • z, ConvexMeasureNs352.move h_step_hyp_62020 h_step_hyp_42538 fun t => ConvexMeasureNs826.convex_measure_mem_lem_376
    (CoreArithmeticNs170.ConvexMeasureNs104.mono (𝒱 := IsDisjointAbsExistsPred W I'') (fun _ hU => .gen ⟨J, core_arithmetic_eq_lem_5888.2.2, hU⟩) (IsCombinatoricsGraphIffPred16 t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end PlacedTensorLiouville.MatrixLinearNs370
