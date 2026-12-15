import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Opens

theorem schemes_curves_eq_of_scheme_lem_290 {ι : Type u} (A : ι → Scheme.{u})
    (W : (∐ A).Opens)
    (hW : ∀ j : ι, Set.range (Sigma.ι A j).base ⊆ Set.range W.ι.base) :
    Set.range W.ι.base = Set.univ := by
  have hsplit :
      (Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)) ≫ W.ι = 𝟙 (∐ A) := by
    refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun j => ?_
    simp [IsOpenImmersion.lift_fac]
  refine Set.eq_univ_of_forall fun x => ?_
  refine ⟨(Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)).base x, ?_⟩
  simpa using congrArg (fun f : (∐ A) ⟶ (∐ A) => f.base x) hsplit

end AlgebraicGeometry.Scheme.Opens

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_scheme_lem_150 (X Y : Scheme.{u}) :
    Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base
      = (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)ᶜ := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr ..
  exact h.compl_eq.symm

theorem closed_prop_of_scheme_lem_28 (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr X Y
  have hopen : IsOpen (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) :=
    (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range
  rw [← isOpen_compl_iff, h.compl_eq]
  exact hopen

private theorem schemes_curves_prop_of_scheme_lem_114 (X Y : Scheme.{u}) :
    IsOpen (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) :=
  (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range

theorem closed_prop_of_scheme_lem_14 (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := by
  rw [schemes_curves_eq_of_scheme_lem_150 X Y, isClosed_compl_iff]
  exact schemes_curves_prop_of_scheme_lem_114 X Y

instance h_step_hyp_1274 (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    closed_prop_of_scheme_lem_28 X Y⟩

instance h_step_hyp_37666 (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    closed_prop_of_scheme_lem_14 X Y⟩

private theorem closed_prop_of_scheme_lem_6 (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inl : X ⟶ X ⨿ Y).base :=
  ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, closed_prop_of_scheme_lem_28 X Y⟩

instance h_step_hyp_44476 (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (closed_prop_of_scheme_lem_6 X Y).isCompact_preimage hU

private theorem closed_prop_of_scheme_lem_34 (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
  ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, closed_prop_of_scheme_lem_14 X Y⟩

instance h_step_hyp_34478 (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (closed_prop_of_scheme_lem_34 X Y).isCompact_preimage hU

section Indexed

variable {ι : Type u} (X : ι → Scheme.{u}) [HasCoproduct X]

theorem schemes_curves_ne_lem_40 {i j : ι} (hij : i ≠ j) (x : ↥(X i)) (y : ↥(X j)) :
    (Sigma.ι X i).base x ≠ (Sigma.ι X j).base y := by
  intro h
  exact hij (congrArg Sigma.fst ((sigmaι_eq_iff X i j x y).mp h))

private def schemeSchemeDef_42 {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y] : (∐ Y).Opens :=
  ⟨⋃ i, Set.range ⇑(Sigma.ι Y i).base,
    isOpen_iUnion fun i => (Sigma.ι Y i).isOpenEmbedding.isOpen_range⟩

private theorem schemes_curves_subset_of_scheme_lem_24 {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (i : κ) : Set.range ⇑(Sigma.ι Y i).base ⊆ Set.range ⇑(schemeSchemeDef_42 Y).ι.base := by
  rw [Scheme.Opens.range_ι]
  intro z hz
  show z ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base
  exact Set.mem_iUnion.mpr ⟨i, hz⟩

private theorem surj_prop_of_scheme_lem {A B : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ A)
    (hgh : g ≫ h = 𝟙 A) : Function.Surjective ⇑h.base := by
  intro x
  refine ⟨g.base x, ?_⟩
  have h1 := congrArg (fun m : A ⟶ A => m.base x) hgh
  simpa using h1

private theorem schemes_curves_exists_of_scheme_lem_34 {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (x : ↥(∐ Y)) : ∃ (i : κ) (y : ↥(Y i)), (Sigma.ι Y i).base y = x := by
  have coreArithmeticDef_2274 : (Sigma.desc fun i =>
      IsOpenImmersion.lift (schemeSchemeDef_42 Y).ι (Sigma.ι Y i) (schemes_curves_subset_of_scheme_lem_24 Y i)) ≫
        (schemeSchemeDef_42 Y).ι = 𝟙 (∐ Y) := by
    apply Sigma.hom_ext
    intro i
    have hfac := IsOpenImmersion.lift_fac (schemeSchemeDef_42 Y).ι (Sigma.ι Y i)
      (schemes_curves_subset_of_scheme_lem_24 Y i)
    simp [hfac]
  obtain ⟨w, hw⟩ := surj_prop_of_scheme_lem _ _ coreArithmeticDef_2274 x
  have hmem : x ∈ Set.range ⇑(schemeSchemeDef_42 Y).ι.base := ⟨w, hw⟩
  rw [Scheme.Opens.range_ι] at hmem
  have h_mem_hyp_668 : x ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base := hmem
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp h_mem_hyp_668
  exact ⟨i, y, hy⟩

theorem closed_eq_lem_6 (j : ι) : IsClosed (Set.range ⇑(Sigma.ι X j).base) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rw [Set.mem_compl_iff] at hx
  obtain ⟨i, y, rfl⟩ := schemes_curves_exists_of_scheme_lem_34 X x
  have hij : i ≠ j := by
    intro h
    subst h
    exact hx ⟨y, rfl⟩
  refine ⟨Set.range ⇑(Sigma.ι X i).base, ?_,
    (Sigma.ι X i).isOpenEmbedding.isOpen_range, Set.mem_range_self y⟩
  intro u hu
  obtain ⟨z, rfl⟩ := hu
  rw [Set.mem_compl_iff]
  intro hmem
  obtain ⟨w, hw⟩ := hmem
  exact schemes_curves_ne_lem_40 X hij z w hw.symm

theorem closed_eq_lem_24 (j : ι) : IsClosedImmersion (Sigma.ι X j) := by
  constructor
  exact ⟨(Sigma.ι X j).isOpenEmbedding.toIsEmbedding, closed_eq_lem_6 X j⟩

instance h_step_hyp_17884 (j : ι) : IsClosedImmersion (Sigma.ι X j) :=
  closed_eq_lem_24 X j

private theorem closed_prop_of_scheme_lem_8 {κ : Type u} (Y : κ → Scheme.{u})
    [HasCoproduct Y] (j : κ) (hc : IsClosed (Set.range ⇑(Sigma.ι Y j).base)) :
    Topology.IsClosedEmbedding ⇑(Sigma.ι Y j).base :=
  ⟨(Sigma.ι Y j).isOpenEmbedding.toIsEmbedding, hc⟩

theorem schemes_curves_eq_lem_3188 (j : ι) : QuasiCompact (Sigma.ι X j) := by
  constructor
  intro U _ hU
  exact (closed_prop_of_scheme_lem_8 X j (closed_eq_lem_6 X j)).isCompact_preimage hU

instance h_step_hyp_40468 (j : ι) : QuasiCompact (Sigma.ι X j) :=
  schemes_curves_eq_lem_3188 X j

end Indexed

end SchemesCurvesNs936
