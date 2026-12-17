module

public import Proofs.Measure.MeasureFilterDistExists2
public import Proofs.Measure.MeasureIntegrableFilterDefs
public import Proofs.Measure.MeasureMatrixSubmoduleLe
import Proofs.Finset.FinsetIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

theorem eq_of_finset_lem_90 (A I : Finset aux_sym_247) : aux_sym_3124 (A \ I) = aux_sym_3124 A ⊔ aux_sym_90 I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (AuxNs2836.aux_le_lem_6321 Finset.sdiff_subset) AuxNs2836.aux_le_lem_240)
  refine (aux_sym_3124 A ⊔ aux_sym_90 I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := aux_sym_3124 A) (AuxNs2836.aux_iff_lem_2007.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := aux_sym_90 I) (AuxNs2836.aux_sym_8342.2 fun n hn => ?_))
  split_ifs with h
  exacts [AuxNs2836.aux_iff_lem_2007.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem eq_of_finset_lem_94 (A I : Finset aux_sym_247) : aux_sym_90 (A \ I) = aux_sym_3124 I ⊓ aux_sym_90 A := by
  refine le_antisymm (le_inf (fun a b e => AuxNs2836.aux_iff_lem_2007.2 fun n hn => AuxNs2836.aux_sym_8342.1 e n (by simp [hn]))
    (AuxNs2836.aux_le_lem_2711 Finset.sdiff_subset)) fun a b e => AuxNs2836.aux_sym_8342.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [AuxNs2836.aux_iff_lem_2007.1 e.1 n hI, AuxNs2836.aux_sym_8342.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem eq_of_finset_lem_153 (I J : Finset aux_sym_247) : aux_sym_3124 (I ∪ J) = aux_sym_3124 I ⊓ aux_sym_3124 J :=
  Setoid.ext fun _ _ => AuxNs2836.aux_iff_lem_2007.trans (Finset.forall_mem_union.trans (and_congr AuxNs2836.aux_iff_lem_2007 AuxNs2836.aux_iff_lem_2007).symm)
theorem eq_of_finset_lem_162 (I J : Finset aux_sym_247) : aux_sym_90 (I ∪ J) = aux_sym_90 I ⊔ aux_sym_90 J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (AuxNs2836.aux_le_lem_2711 Finset.subset_union_left) (AuxNs2836.aux_le_lem_2711 Finset.subset_union_right))
  refine (aux_sym_90 I ⊔ aux_sym_90 J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := aux_sym_90 I) (AuxNs2836.aux_sym_8342.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := aux_sym_90 J) (AuxNs2836.aux_sym_8342.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, AuxNs2836.aux_sym_8342.1 e n (by simp [h, hn])]
theorem aux_eq_lem_9596 {g : auxDef_4947} {I I' : Finset aux_sym_247} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (aux_sym_90 I).move g.1 = aux_sym_90 I := by
  have split : aux_sym_90 I = aux_sym_3124 I' ⊓ aux_sym_90 (I ∪ I') := by
    rw [← eq_of_finset_lem_94, Finset.union_sdiff_cancel_right hd]
  rw [split, aux_sym_384.aux_eq_lem_387, hg.eq_of_finset_lem_403.1, (hg.mono Finset.subset_union_right).eq_of_finset_lem_403.2]

theorem aux_eq_lem_12783 (g : auxDef_4947) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem mem_of_finset_lem_21 {g : auxDef_4947} {J J' : Finset aux_sym_247} (h₁ : (aux_sym_3124 J).move g.1 = aux_sym_3124 J')
    (h₂ : (aux_sym_90 J).move g.1 = aux_sym_90 J') {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F J) :
    (W.act.hom g).app Unit U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.aux_sym_9433 g x a hx⟩

theorem subset_of_finset_lem_5 {I J : Finset aux_sym_247} (h : I ⊆ J) : finsetDef_67 aux_sym_1917.AuxNs392 W.F I ⊆ finsetDef_67 aux_sym_1917.AuxNs392 W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.aux_lem_256 h, e⟩

theorem eq_of_finset_lem_263 {g : auxDef_4947} {I J : Finset aux_sym_247} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.aux_sym_9433 g x a hx, on.aux_eq_lem_4608 hg hd]

theorem AuxNs5562.move {g : auxDef_4947} {I I' : Finset aux_sym_247} (h₁ : (aux_sym_3124 I').move g.1 = aux_sym_3124 I)
    (h₂ : (aux_sym_90 I').move g.1 = aux_sym_90 I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : AuxNs5562 W I' S) :
    AuxNs5562 W I ((W.act.hom g).app ι S) := by
  refine aux_sym_3844.aux_mem_lem_587 (W.fld_1840 g ι) (𝒰 := finsetDef_246 W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).eq_of_finset_lem_403
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, mem_of_finset_lem_21 (J := (A ∪ J) \ I') ?_ ?_
    (subset_of_finset_lem_5 (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [eq_of_finset_lem_90, eq_of_finset_lem_90, aux_sym_384.aux_eq_lem_11064, keep.1, h₂]
  · rw [eq_of_finset_lem_94, eq_of_finset_lem_94, aux_sym_384.aux_eq_lem_387, keep.2, h₁]

theorem AuxNs1285.move {g : auxDef_4947} {I I' : Finset aux_sym_247} (h₁ : (aux_sym_3124 I').move g.1 = aux_sym_3124 I)
    (h₂ : (aux_sym_90 I').move g.1 = aux_sym_90 I) {y : W.M.F} (h : AuxNs1285 W I' y) : AuxNs1285 W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem aux_lem_27251 (𝒰 : Set (W.M.Sub Unit)) : AuxNs3635 (W.M.aux_sym_995 𝒰 Unit) :=
  ⟨aux_sym_3844.aux_mem_lem_2453 (.top _), aux_sym_3844.aux_mem_lem_2453 (.bot _), (aux_sym_3844.aux_lem_20972 𝒰).sup, (aux_sym_3844.aux_lem_20972 𝒰).inf,
    fun _ => aux_sym_3844.aux_mem_lem_40⟩

theorem of_finset_lem_292 (I : Finset aux_sym_247) : AuxNs5943 {y | AuxNs1285 W I y} ∧ IsClosed {y | AuxNs1285 W I y} :=
  have h := aux_lem_27251 (finsetDef_246 W I)
  ⟨⟨h.aux_sym_8603, fun c _ => h.aux_sym_10291 c, fun _ hx _ hy => h.aux_lem_27740 hx hy⟩, h.aux_lem_288⟩
theorem AuxNs1285.mono {I J : Finset aux_sym_247} {y : W.M.F} (h : AuxNs1285 W I y) (aux_sym_5952 : J ⊆ I) : AuxNs1285 W J y :=
  fun t => aux_sym_3844.aux_lem_29683 (𝒰 := finsetDef_246 W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left aux_sym_5952, hU.2⟩) (h t)
theorem AuxNs1285.g {I I' : Finset aux_sym_247} {y : W.M.F} (h : AuxNs1285 W I y) {g : auxDef_4947} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : AuxNs1285 W I (g • y) :=
  h.move (hg.aux_eq_lem_4608 hd.symm le_rfl) (aux_eq_lem_9596 hg hd)
theorem of_finset_lem_191 {I : Finset aux_sym_247} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.aux_sym_995 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) Unit) : AuxNs6681 I y := fun g _ hg hd =>
  aux_sym_6440.ext (funext fun t =>
    aux_sym_3844.aux_eq_lem_11019 (W.fld_1840 g Unit) (fun _ hU => eq_of_finset_lem_263 hg hd.symm hU) (h t))
theorem of_finset_lem_247 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) : AuxNs6681 I (W.F x) := fun g _ hg hd => by
  rw [aux_eq_lem_8788 g ⟨I, h⟩, h.aux_eq_lem_4608 hg hd.symm]

theorem aux_exists_lem_524 {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : AuxStruct26.AuxNs457 W.aux_decl_72 ι S) :
    ∃ I, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset aux_sym_247}, I ⊆ J →
      AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) ι S → AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F J) ι S :=
    fun hIJ => AuxStruct26.AuxNs457.mono fun _ hU => .gen (subset_of_finset_lem_5 hIJ hU)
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
theorem aux_lt_lem_486 {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, AuxStruct26.AuxNs457 W.aux_decl_72 ι T ∧ AuxStruct315.aux_decl_247 S T < ε :=
  (AuxStruct53.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem dist_finset_le_lem_9 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset aux_sym_247) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, aux_sym_4681⟩ := Metric.dense_iff.1 (aux_sym_6440.aux_mem_lem_1588 (𝒟 := {S | AuxStruct26.AuxNs457 W.aux_decl_72 Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => aux_lt_lem_486 S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact aux_exists_lem_524 (aux_sym_4681 t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (subset_of_finset_lem_5 (Finset.subset_biUnion_of_mem I mem) hU)
theorem AuxNs6681.aux_sym_90 {I I' : Finset aux_sym_247} {y : W.M.F} (h : AuxNs6681 I y) (hd : Disjoint I' I) :
    AuxNs1285 W I' y := by
  intro t ε hε
  obtain ⟨T, hT, aux_sym_3679⟩ := aux_lt_lem_486 (y.step t) hε
  obtain ⟨J, aux_sym_5952⟩ := aux_exists_lem_524 hT
  obtain ⟨σ, size, aux_sym_2919, aux_sym_2695, fix⟩ := aux_eq_lem_272 I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := finset_eq_lem_144 σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : auxDef_4947 := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, aux_sym_2695.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 aux_sym_2695 (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, aux_sym_2919, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).aux_sym_133 (fun U hU => .gen ?_) aux_sym_5952, ?_⟩
  · exact ⟨_, hJ', mem_of_finset_lem_21 (move J).1 (move J).2 hU⟩
  · rw [← hy, aux_eq_lem_12783]
    exact (aux_sym_3844.aux_le_lem_668 (W.fld_1840 γ Unit) _ _).trans_lt aux_sym_3679

end aux_sym_4249.aux_sym_1256
