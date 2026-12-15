module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

theorem convex_measure_eq_lem_1586 (A I : Finset CombinatoricsGraphNs16) : coreArithmeticDef_826 (A \ I) = coreArithmeticDef_826 A ⊔ IsTensorLiouvilleLtPred I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (CombinatoricsGraphNs422.combinatorics_graph_le_lem_1876 Finset.sdiff_subset) CombinatoricsGraphNs422.combinatorics_graph_le_lem_64)
  refine (coreArithmeticDef_826 A ⊔ IsTensorLiouvilleLtPred I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := coreArithmeticDef_826 A) (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := IsTensorLiouvilleLtPred I) (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => ?_))
  split_ifs with h
  exacts [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem convex_measure_mem_lem_118 (A I : Finset CombinatoricsGraphNs16) : IsTensorLiouvilleLtPred (A \ I) = coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred A := by
  refine le_antisymm (le_inf (fun a b e => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e n (by simp [hn]))
    (CombinatoricsGraphNs422.combinatorics_graph_le_lem_794 Finset.sdiff_subset)) fun a b e => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e.1 n hI, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem convex_measure_eq_lem_2564 (I J : Finset CombinatoricsGraphNs16) : coreArithmeticDef_826 (I ∪ J) = coreArithmeticDef_826 I ⊓ coreArithmeticDef_826 J :=
  Setoid.ext fun _ _ => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.trans (Finset.forall_mem_union.trans (and_congr CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488 CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488).symm)
theorem convex_measure_eq_lem_2692 (I J : Finset CombinatoricsGraphNs16) : IsTensorLiouvilleLtPred (I ∪ J) = IsTensorLiouvilleLtPred I ⊔ IsTensorLiouvilleLtPred J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (CombinatoricsGraphNs422.combinatorics_graph_le_lem_794 Finset.subset_union_left) (CombinatoricsGraphNs422.combinatorics_graph_le_lem_794 Finset.subset_union_right))
  refine (IsTensorLiouvilleLtPred I ⊔ IsTensorLiouvilleLtPred J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := IsTensorLiouvilleLtPred I) (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := IsTensorLiouvilleLtPred J) (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e n (by simp [h, hn])]
theorem combinatorics_graph_eq_of_disjoint_lem_34 {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred I := by
  have split : IsTensorLiouvilleLtPred I = coreArithmeticDef_826 I' ⊓ IsTensorLiouvilleLtPred (I ∪ I') := by
    rw [← convex_measure_mem_lem_118, Finset.union_sdiff_cancel_right hd]
  rw [split, ConvexMeasureNs106.convex_measure_eq_lem_182, hg.convex_measure_eq_lem_6970.1, (hg.mono Finset.subset_union_right).convex_measure_eq_lem_6970.2]

theorem convex_measure_mem_lem_412 (g : convexMeasureDef_312) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem convex_measure_mem_lem_92 {g : convexMeasureDef_312} {J J' : Finset CombinatoricsGraphNs16} (h₁ : (coreArithmeticDef_826 J).move g.1 = coreArithmeticDef_826 J')
    (h₂ : (IsTensorLiouvilleLtPred J).move g.1 = IsTensorLiouvilleLtPred J') {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J) :
    (W.act.hom g).app Unit U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.core_arithmetic_eq_lem_21950 g x a hx⟩

theorem disjoint_mem_lem_4 {I J : Finset CombinatoricsGraphNs16} (h : I ⊆ J) : convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I ⊆ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.convex_measure_eq_lem_60 h, e⟩

theorem convex_measure_eq_of_disjoint_lem_42 {g : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.core_arithmetic_eq_lem_21950 g x a hx, on.convex_measure_eq_of_disjoint_lem_18 hg hd]

theorem ConvexMeasureNs1804.move {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h₁ : (coreArithmeticDef_826 I').move g.1 = coreArithmeticDef_826 I)
    (h₂ : (IsTensorLiouvilleLtPred I').move g.1 = IsTensorLiouvilleLtPred I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : ConvexMeasureNs1804 W I' S) :
    ConvexMeasureNs1804 W I ((W.act.hom g).app ι S) := by
  refine ConvexMeasureNs826.matrix_linear_mem_lem_574 (W.prop_fld_1460 g ι) (𝒰 := IsDisjointAbsExistsPred W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).convex_measure_eq_lem_6970
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, convex_measure_mem_lem_92 (J := (A ∪ J) \ I') ?_ ?_
    (disjoint_mem_lem_4 (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [convex_measure_eq_lem_1586, convex_measure_eq_lem_1586, ConvexMeasureNs106.convex_measure_iff_lem_254, keep.1, h₂]
  · rw [convex_measure_mem_lem_118, convex_measure_mem_lem_118, ConvexMeasureNs106.convex_measure_eq_lem_182, keep.2, h₁]

theorem ConvexMeasureNs352.move {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h₁ : (coreArithmeticDef_826 I').move g.1 = coreArithmeticDef_826 I)
    (h₂ : (IsTensorLiouvilleLtPred I').move g.1 = IsTensorLiouvilleLtPred I) {y : W.M.F} (h : ConvexMeasureNs352 W I' y) : ConvexMeasureNs352 W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem closed_abs_eq_lem_16 (𝒰 : Set (W.M.Sub Unit)) : ConvexMeasureNs1130 (W.M.ConvexMeasureGenNs 𝒰 Unit) :=
  ⟨ConvexMeasureNs826.matrix_linear_exists_lem_1358 (.top _), ConvexMeasureNs826.matrix_linear_exists_lem_1358 (.bot _), (ConvexMeasureNs826.convex_measure_iff_lem_240 𝒰).sup, (ConvexMeasureNs826.convex_measure_iff_lem_240 𝒰).inf,
    fun _ => ConvexMeasureNs826.matrix_linear_mem_lem_34⟩

theorem closed_abs_eq_lem_14 (I : Finset CombinatoricsGraphNs16) : ConvexMeasureConeNs22 {y | ConvexMeasureNs352 W I y} ∧ IsClosed {y | ConvexMeasureNs352 W I y} :=
  have h := closed_abs_eq_lem_16 (IsDisjointAbsExistsPred W I)
  ⟨⟨h.convex_measure_ne_zero_lem_168, fun c _ => h.convex_measure_eq_lem_7182 c, fun _ hx _ hy => h.convex_measure_prop_lem_1492 hx hy⟩, h.closed_abs_mem_lem⟩
theorem ConvexMeasureNs352.mono {I J : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureNs352 W I y) (matrix_eq_zero_lem_168 : J ⊆ I) : ConvexMeasureNs352 W J y :=
  fun t => ConvexMeasureNs826.matrix_linear_subset_lem_88 (𝒰 := IsDisjointAbsExistsPred W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left matrix_eq_zero_lem_168, hU.2⟩) (h t)
theorem ConvexMeasureNs352.g {I I' : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureNs352 W I y) {g : convexMeasureDef_312} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : ConvexMeasureNs352 W I (g • y) :=
  h.move (hg.convex_measure_eq_of_disjoint_lem_18 hd.symm le_rfl) (combinatorics_graph_eq_of_disjoint_lem_34 hg hd)
theorem convex_measure_prop_lem_890 {I : Finset CombinatoricsGraphNs16} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.ConvexMeasureGenNs (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) Unit) : ConvexMeasureConeNs26 I y := fun g _ hg hd =>
  FilteredRingGrading.ext (funext fun t =>
    ConvexMeasureNs826.matrix_linear_eq_lem_9376 (W.prop_fld_1460 g Unit) (fun _ hU => convex_measure_eq_of_disjoint_lem_42 hg hd.symm hU) (h t))
theorem convex_measure_exists_lem_350 {I : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.ConvexMeasureNs1992 I) : ConvexMeasureConeNs26 I (W.F x) := fun g _ hg hd => by
  rw [convex_measure_eq_lem_3964 g ⟨I, h⟩, h.convex_measure_eq_of_disjoint_lem_18 hg hd.symm]

theorem convex_measure_exists_lem_498 {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : CoreArithmeticNs170.ConvexMeasureNs104 W.IsAbsExistsPred4 ι S) :
    ∃ I, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset CombinatoricsGraphNs16}, I ⊆ J →
      CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) ι S → CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F J) ι S :=
    fun hIJ => CoreArithmeticNs170.ConvexMeasureNs104.mono fun _ hU => .gen (disjoint_mem_lem_4 hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem convex_measure_exists_lem_190 {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, CoreArithmeticNs170.ConvexMeasureNs104 W.IsAbsExistsPred4 ι T ∧ ConvexMeasureNs2062.convexMeasureDef_34 S T < ε :=
  (ConvexMeasureNs210.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem convex_measure_exists_lem_360 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset CombinatoricsGraphNs16) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, IsCombinatoricsGraphIffPred16⟩ := Metric.dense_iff.1 (FilteredRingGrading.abs_mem_lem_246 (𝒟 := {S | CoreArithmeticNs170.ConvexMeasureNs104 W.IsAbsExistsPred4 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => convex_measure_exists_lem_190 S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact convex_measure_exists_lem_498 (IsCombinatoricsGraphIffPred16 t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (disjoint_mem_lem_4 (Finset.subset_biUnion_of_mem I mem) hU)
theorem ConvexMeasureConeNs26.IsTensorLiouvilleLtPred {I I' : Finset CombinatoricsGraphNs16} {y : W.M.F} (h : ConvexMeasureConeNs26 I y) (hd : Disjoint I' I) :
    ConvexMeasureNs352 W I' y := by
  intro t ε hε
  obtain ⟨T, hT, sum_ne_zero_of_abs_lem⟩ := convex_measure_exists_lem_190 (y.step t) hε
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := convex_measure_exists_lem_498 hT
  obtain ⟨σ, size, core_arithmetic_eq_lem_6448, core_arithmetic_eq_lem_5888, fix⟩ := disjoint_eq_lem_2 I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : convexMeasureDef_312 := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, core_arithmetic_eq_lem_5888.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 core_arithmetic_eq_lem_5888 (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, core_arithmetic_eq_lem_6448, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).abs_sum_exists_of_deg_lem (fun U hU => .gen ?_) matrix_eq_zero_lem_168, ?_⟩
  · exact ⟨_, hJ', convex_measure_mem_lem_92 (move J).1 (move J).2 hU⟩
  · rw [← hy, convex_measure_mem_lem_412]
    exact (ConvexMeasureNs826.matrix_linear_le_lem_160 (W.prop_fld_1460 γ Unit) _ _).trans_lt sum_ne_zero_of_abs_lem

end PlacedTensorLiouville.MatrixLinearNs370
