module

public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureIntegrableEventuallyDefs
public import Proofs.Measure.MeasureMatrixSubmoduleLe3
import Proofs.Finset.FinsetIff3

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

private theorem aux_lem_22100 {r s : Setoid (auxDef_77 aux_sym_247)} {ω μ ω' : auxDef_77 aux_sym_247} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem eq_of_finset_lem_90 (A I : Finset aux_sym_247) : aux_sym_3124 (A \ I) = aux_sym_3124 A ⊔ aux_sym_90 I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (AuxNs2836.aux_le_lem_6321 Finset.sdiff_subset) AuxNs2836.aux_le_lem_240)
  simp only [AuxNs2836.aux_iff_lem_2007, Finset.mem_sdiff] at h
  exact aux_lem_22100 (μ := fun n => if n ∈ I then ω n else ω' n)
    (AuxNs2836.aux_iff_lem_2007.2 fun _ _ => by grind) (AuxNs2836.aux_sym_8342.2 fun _ _ => by grind)

theorem eq_of_finset_lem_94 (A I : Finset aux_sym_247) : aux_sym_90 (A \ I) = aux_sym_3124 I ⊓ aux_sym_90 A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, AuxNs2836.aux_iff_lem_2007, AuxNs2836.aux_sym_8342, Finset.mem_sdiff]; grind

theorem eq_of_finset_lem_153 (I J : Finset aux_sym_247) : aux_sym_3124 (I ∪ J) = aux_sym_3124 I ⊓ aux_sym_3124 J :=
  aux_sym_1069.eq_of_finset_lem_153 I J

theorem eq_of_finset_lem_162 (I J : Finset aux_sym_247) : aux_sym_90 (I ∪ J) = aux_sym_90 I ⊔ aux_sym_90 J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (AuxNs2836.aux_le_lem_2711 Finset.subset_union_left) (AuxNs2836.aux_le_lem_2711 Finset.subset_union_right))
  simp only [AuxNs2836.aux_sym_8342, Finset.mem_union, not_or] at h
  exact aux_lem_22100 (μ := fun n => if n ∈ I then ω' n else ω n)
    (AuxNs2836.aux_sym_8342.2 fun _ _ => by grind) (AuxNs2836.aux_sym_8342.2 fun _ _ => by grind)

theorem aux_eq_lem_9596 {g : auxDef_4947} {I I' : Finset aux_sym_247} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (aux_sym_90 I).move g.1 = aux_sym_90 I := by
  rw [aux_sym_1069.eq_of_finset_lem_217 hd, aux_sym_384.aux_eq_lem_387, hg.eq_of_finset_lem_403.1,
    (hg.mono Finset.subset_union_right).eq_of_finset_lem_403.2]

theorem aux_eq_lem_12783 (g : auxDef_4947) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem mem_of_finset_lem_21 {g : auxDef_4947} {J J' : Finset aux_sym_247} (h₁ : (aux_sym_3124 J).move g.1 = aux_sym_3124 J')
    (h₂ : (aux_sym_90 J).move g.1 = aux_sym_90 J') {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F J) :
    (W.act.hom g).app Unit U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.aux_sym_9433 g x a ⟨_, hx⟩⟩

theorem subset_of_finset_lem_5 {I J : Finset aux_sym_247} (h : I ⊆ J) :
    finsetDef_67 aux_sym_1917.AuxNs392 W.F I ⊆ finsetDef_67 aux_sym_1917.AuxNs392 W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, AuxNs2836.aux_lem_14577 hx h, e⟩

theorem eq_of_finset_lem_263 {g : auxDef_4947} {I J : Finset aux_sym_247} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ finsetDef_67 aux_sym_1917.AuxNs392 W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.aux_sym_9433 g x a hx, hxJ.aux_eq_lem_4608 hg hd]

theorem AuxNs5562.move {g : auxDef_4947} {I I' : Finset aux_sym_247} (h₁ : (aux_sym_3124 I').move g.1 = aux_sym_3124 I)
    (h₂ : (aux_sym_90 I').move g.1 = aux_sym_90 I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : AuxNs5562 W I' S) :
    AuxNs5562 W I ((W.act.hom g).app ι S) := by
  refine aux_sym_3844.aux_mem_lem_587 (W.fld_1840 g ι) (fun U hU => ?_) h
  obtain ⟨J, aux_sym_5952, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, h_step_45495⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).eq_of_finset_lem_403
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, aux_sym_5952.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, mem_of_finset_lem_21 ?_ ?_ (subset_of_finset_lem_5 hJ' hU)⟩
  · rw [eq_of_finset_lem_90, aux_sym_384.aux_eq_lem_11064, hfB, h₂, ← eq_of_finset_lem_90]
  · rw [eq_of_finset_lem_94, aux_sym_384.aux_eq_lem_387, h₁, h_step_45495, ← eq_of_finset_lem_94]

theorem AuxNs1285.move {g : auxDef_4947} {I I' : Finset aux_sym_247} (h₁ : (aux_sym_3124 I').move g.1 = aux_sym_3124 I)
    (h₂ : (aux_sym_90 I').move g.1 = aux_sym_90 I) {y : W.M.F} (h : AuxNs1285 W I' y) :
    AuxNs1285 W I (g • y) := fun t => AuxNs5562.move h₁ h₂ (h t)

theorem aux_lem_27251 (𝒰 : Set (W.M.Sub Unit)) : AuxNs3635 (W.M.aux_sym_995 𝒰 Unit) where
  top := by
    rw [← AuxStruct26.Sub.matrix_eq_lem (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact aux_sym_3844.aux_sym_7752 (AuxStruct26.AuxNs457.comap 0 (AuxStruct26.AuxNs457.bot Unit))
  bot := aux_sym_3844.aux_sym_7752 (AuxStruct26.AuxNs457.bot Unit)
  sup := (aux_sym_3844.aux_lem_20972 𝒰).sup
  inf := (aux_sym_3844.aux_lem_20972 𝒰).inf
  lim := fun _ => aux_sym_3844.aux_mem_lem_40

theorem of_finset_lem_292 (I : Finset aux_sym_247) :
    AuxNs5943 {y | AuxNs1285 W I y} ∧ IsClosed {y | AuxNs1285 W I y} :=
  have h := aux_lem_27251 (W := W) (finsetDef_246 W I)
  ⟨⟨h.aux_sym_8603, fun c _ => h.aux_sym_10291 c, fun _ hx _ => h.aux_lem_27740 hx⟩, h.aux_lem_288⟩

theorem AuxNs1285.mono {I J : Finset aux_sym_247} {y : W.M.F} (h : AuxNs1285 W I y)
    (aux_sym_5952 : J ⊆ I) : AuxNs1285 W J y :=
  fun t => aux_sym_3844.aux_lem_29683 (𝒰 := finsetDef_246 W I) (𝒰' := finsetDef_246 W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left aux_sym_5952, hU⟩) (h t)

theorem AuxNs1285.g {I I' : Finset aux_sym_247} {y : W.M.F} (h : AuxNs1285 W I y) {g : auxDef_4947}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : AuxNs1285 W I (g • y) := by
  refine h.move ?_ (aux_eq_lem_9596 hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, eq_of_finset_lem_90, aux_sym_384.aux_eq_lem_11064,
    (hg.mono Finset.subset_union_right).eq_of_finset_lem_403.1, hg.eq_of_finset_lem_403.2]

theorem of_finset_lem_191 {I : Finset aux_sym_247} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.aux_sym_995 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) Unit) : AuxNs6681 I y :=
  fun g _ hg hd => aux_sym_6440.ext (funext fun t => by
    rw [aux_eq_lem_12783]
    exact aux_sym_3844.aux_eq_lem_11019 (W.fld_1840 g Unit)
        (fun _ => eq_of_finset_lem_263 hg hd.symm) (h t))

theorem of_finset_lem_247 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) : AuxNs6681 I (W.F x) :=
  of_finset_lem_191 fun t => aux_sym_3844.aux_sym_7752 (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

theorem aux_exists_lem_524 {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : AuxStruct26.AuxNs457 W.aux_decl_72 ι S) :
    ∃ I, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, aux_sym_5952⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (subset_of_finset_lem_5 Finset.subset_union_left hU);
        exact aux_sym_5952.mono fun _ hU => .gen (subset_of_finset_lem_5 Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

theorem aux_lt_lem_486 {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, AuxStruct26.AuxNs457 W.aux_decl_72 ι T ∧ AuxStruct315.aux_decl_247 S T < ε :=
  (show S ∈ W.M.aux_sym_995 W.aux_decl_72 ι by rw [AuxStruct53.IsDense.dense]; trivial) ε hε

theorem dist_finset_le_lem_9 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset aux_sym_247) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, aux_sym_4681⟩ := Metric.dense_iff.1
    (aux_sym_6440.aux_mem_lem_1588 (𝒟 := {S | AuxStruct26.AuxNs457 W.aux_decl_72 Unit S}) (.gen W.aux_mem_lem_1565) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => aux_lt_lem_486 a) y ε hε
  have := fin.fintype
  choose names h_step_33781 using fun S : Set.range z.step => aux_exists_lem_524 (S.2.choose_spec ▸ aux_sym_4681 _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (h_step_33781 ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (subset_of_finset_lem_5 (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

private theorem eq_of_finset_lem_200 {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (auxDef_1269 τ))
    (A : Finset aux_sym_247) : aux_sym_384.move (auxDef_4104 τ) (aux_sym_3124 (A.image (auxDef_1269 τ))) = aux_sym_3124 A ∧
      aux_sym_384.move (auxDef_4104 τ) (aux_sym_90 (A.image (auxDef_1269 τ))) = aux_sym_90 A := by
  have point (ω : aux_sym_1797) (m : aux_sym_247) : auxDef_4104 τ ω (auxDef_1269 τ m) = ω m := by
    simp only [auxDef_4104, auxDef_1269, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [aux_sym_384.move, aux_sym_1069.aux_eq_lem_7160 inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, AuxNs2836.aux_iff_lem_2007, AuxNs2836.aux_sym_8342]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem AuxNs6681.aux_sym_90 {I I' : Finset aux_sym_247} {y : W.M.F} (h : AuxNs6681 I y) (hd : Disjoint I' I) :
    AuxNs1285 W I' y := by
  refine (of_finset_lem_292 I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, aux_sym_4681⟩ := dist_finset_le_lem_9 y (half_pos hε)
  obtain ⟨g, I'', aux_sym_2695, ex⟩ := finset_exists_lem_3 I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at aux_sym_2695
  have fix : g • y = y := h g _ (AuxNs4454.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, aux_sym_2695.2.1.symm⟩)
  obtain ⟨τ, hg, inv, aux_sym_4418, -⟩ := ex
  obtain ⟨h_step_54902, h_step_37553⟩ := eq_of_finset_lem_200 inv I'
  rw [← hg, aux_sym_4418] at h_step_54902 h_step_37553
  refine ⟨g • z, AuxNs1285.move h_step_54902 h_step_37553 fun t => aux_sym_3844.aux_sym_7752
    (AuxStruct26.AuxNs457.mono (𝒱 := finsetDef_246 W I'') (fun _ hU => .gen ⟨J, aux_sym_2695.2.2, hU⟩) (aux_sym_4681 t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end aux_sym_4249.aux_sym_1256
