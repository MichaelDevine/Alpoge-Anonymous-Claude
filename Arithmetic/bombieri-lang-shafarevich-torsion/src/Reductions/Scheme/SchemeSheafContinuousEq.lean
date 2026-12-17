import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeContinuousIUnionIff
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafComap7

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem comap_i_sup_eq_of_scheme_lem_2 {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem comap_i_sup_eq_of_scheme_lem_3 {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem comap_eq_of_scheme_lem_27 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.aux_sym_4451 Y k' q g).boundary.get (schemeDef_32 T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.aux_sym_4451 Y k' q g).boundary.get (schemeDef_32 T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (AuxNs6492.eq_of_scheme_lem_155 T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem comap_of_scheme_finset_lem_3 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary (J.image (schemeDef_32 T Y k' q g)) =
      (sheafFinsetListDef T.boundary J).comap g := by
  rw [i_sup_eq_of_sheaf_finset_lem, i_sup_eq_of_sheaf_finset_lem, comap_i_sup_eq_of_scheme_lem_3]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [comap_eq_of_scheme_lem_27]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← comap_eq_of_scheme_lem_27 T Y k' q g j]
    exact le_iSup_of_le (schemeDef_32 T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem of_scheme_finset_lem (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary
          (J.image (schemeDef_32 T Y k' q g))).support :
        Set ↥(T.aux_sym_4451 Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) := by
  have h : sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary (J.image (schemeDef_32 T Y k' q g))
      = (sheafFinsetListDef T.boundary J).comap g := comap_of_scheme_finset_lem_3 T Y k' q g J
  have h2 : (↑((sheafFinsetListDef T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    comap_eq_of_scheme_sheaf_lem g (sheafFinsetListDef T.boundary J)
  rw [h]
  exact h2

theorem iff_of_scheme_finset_lem (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary (J.image (schemeDef_32 T Y k' q g)) ↔
      AuxNs1347 C' (⇑g ⁻¹' (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := iff_of_scheme_sheaf_lem_5 (T.aux_sym_4451 Y k' q g).boundary
      (J.image (schemeDef_32 T Y k' q g)) C'
  rw [of_scheme_finset_lem T Y k' q g J] at h1
  exact h1

theorem AuxNs1347.aux_lem_288 {Y : Scheme.{u}} {C S : Set ↥Y} (h : AuxNs1347 C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have aux_sym_446 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp aux_sym_446

theorem AuxNs1347.aux_exists_lem_78 {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : AuxNs1347 C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have aux_sym_446 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have h_step_36440 : IsClosed C := closure_eq_iff_isClosed.mp aux_sym_446
  exact QuasiSober.sober hirr h_step_36440

private theorem i_union_lem_9 {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu aux_sym_6589 h_step_16173 h_step_48803
  obtain ⟨x, hxU, hxu⟩ := h_step_16173
  obtain ⟨y, hyU, hyv⟩ := h_step_48803
  obtain ⟨t₁, h_step_49422, h_step_9779⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, h_step_28349, h_step_50330⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | aux_sym_8036
  · obtain ⟨z, hzt, h_step_10725⟩ := hirr t₁ h_step_49422 u v hu aux_sym_6589 ⟨x, h_step_9779, hxu⟩ ⟨y, h_step_50330, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_step_49422, hzt⟩, h_step_10725⟩
  · rcases hcc h_step_49422 h_step_28349 aux_sym_8036 with h | h
    · obtain ⟨z, hzt, h_step_10725⟩ := hirr t₂ h_step_28349 u v hu aux_sym_6589 ⟨x, h h_step_9779, hxu⟩ ⟨y, h_step_50330, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, h_step_28349, hzt⟩, h_step_10725⟩
    · obtain ⟨z, hzt, h_step_10725⟩ := hirr t₁ h_step_49422 u v hu aux_sym_6589 ⟨x, h_step_9779, hxu⟩ ⟨y, h h_step_50330, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_step_49422, hzt⟩, h_step_10725⟩

theorem subset_of_scheme_lem_12 {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (h_step_109 : A ⊆ S) :
    ∃ C : Set ↥Y, AuxNs1347 C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c h_step_13127 hcc aux_sym_7077
    obtain ⟨t, htc⟩ := aux_sym_7077
    have aux_sym_8036 : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (h_step_13127 htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨aux_sym_8036, i_union_lem_9 c hcc
        fun s hs => (h_step_13127 hs).1.2⟩, Set.sUnion_subset fun s hs => (h_step_13127 hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, h_step_109⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' h_step_23800 h_step_25089
  exact subset_antisymm (hmax.2 ⟨hC', h_step_25089⟩ h_step_23800) h_step_23800

theorem AuxNs1347.aux_lem_20380 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : AuxNs1347 C' (⇑g ⁻¹' S)) {aux_sym_444 : ↥Y} (h_step_26704 : IsGenericPoint aux_sym_444 C') :
    AuxNs1347 (closure {g aux_sym_444}) S ∧ Set.MapsTo (⇑g) C' (closure {g aux_sym_444}) := by
  have h_step_2214 : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := h_step_2214
  have h_step_26644 : closure ({aux_sym_444} : Set ↥Y) = C' := h_step_26704
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have h_step_5657 : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have h_step_26267 : aux_sym_444 ∈ C' := by
    rw [← h_step_26644]
    exact subset_closure rfl
  have h_step_2469 : g aux_sym_444 ∈ S := hsub h_step_26267
  have h_step_24856 : closure ({g aux_sym_444} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_step_2469)
  have h_step_1131 : IsIrreducible (closure ({g aux_sym_444} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g aux_sym_444} : Set ↥X)) := by
    intro y hy
    refine h_step_5657 y aux_sym_444 ?_
    rw [h_step_26644]
    exact hy
  have h_step_26588 : IsIrreducible (closure ({g aux_sym_444} : Set ↥X)) ∧
      closure ({g aux_sym_444} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g aux_sym_444} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g aux_sym_444} : Set ↥X) := by
    refine ⟨h_step_1131, h_step_24856, ?_⟩
    intro E hE hDE h_step_39188
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have h_step_13428 : closure ({η} : Set ↥X) = closure E := hη
    have h_step_19536 : g aux_sym_444 ∈ E := hDE (subset_closure rfl)
    have h_step_4023 : (η : ↥X) ⤳ g aux_sym_444 := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [h_step_13428]
      exact subset_closure h_step_19536
    obtain ⟨h_step_31874, hspec, h_step_27380⟩ := hg h_step_4023
    have h_step_448 : g h_step_31874 = η := h_step_27380
    have h_step_26869 : aux_sym_444 ∈ closure ({h_step_31874} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have h_step_22208 : closure E ⊆ S := hS.closure_subset_iff.mpr h_step_39188
    have h_step_45345 : closure ({h_step_31874} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g h_step_31874} : Set ↥X) := h_step_5657 z h_step_31874 hz
      rw [h_step_448, h_step_13428] at h3
      exact h_step_22208 h3
    have h_step_34046 : C' ⊆ closure ({h_step_31874} : Set ↥Y) := by
      rw [← h_step_26644]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_step_26869) isClosed_closure
    have heq : closure ({h_step_31874} : Set ↥Y) = C' :=
      hmax (closure ({h_step_31874} : Set ↥Y)) isIrreducible_singleton.closure h_step_34046 h_step_45345
    have h_step_3473 : h_step_31874 ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have h_step_37539 : η ∈ closure ({g aux_sym_444} : Set ↥X) := by
      have h4 := hmaps h_step_3473
      rwa [h_step_448] at h4
    have h_step_6584 : closure E ⊆ closure ({g aux_sym_444} : Set ↥X) := by
      rw [← h_step_13428]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_step_37539) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure h_step_6584) hDE
  exact ⟨h_step_26588, hmaps⟩

theorem eq_of_scheme_lem_511 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : AuxNs1347 C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, AuxNs1347 C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (aux_sym_444 : ↥Y) (ξ : ↥X), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have h_step_13787 : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := AuxNs1347.aux_exists_lem_78 hC hS
  have h_step_23702 : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, h_step_20122⟩ := hC
  have h_step_22649 : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [h_step_23702]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr h_step_22649
  obtain ⟨y₀, h_step_53134, h_step_99⟩ := hg hspec
  have h_step_12056 : g y₀ = ξ := h_step_99
  have h_step_24888 : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp h_step_53134
  have h_step_19889 : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [h_step_23702] at h1
  have h_step_1696 : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [h_step_12056]; exact hCS h_step_19889
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr h_step_1696) h_step_13787
  obtain ⟨C', hC', h_step_3388⟩ :=
    subset_of_scheme_lem_12 (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have h_step_27290 : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact h_step_3388 (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := AuxNs1347.aux_lem_20380 g hg hS hC' hζ
    obtain ⟨h_step_26754, h_step_45345, -⟩ := hcomp
    have h_step_5183 : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [h_step_5183]; exact h_step_27290
    have aux_sym_10106 := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at aux_sym_10106
    rw [h_step_12056] at aux_sym_10106
    have h_step_30178 : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← h_step_23702]
      exact closure_minimal (Set.singleton_subset_iff.mpr aux_sym_10106) isClosed_closure
    exact h_step_20122 (closure ({g ζ} : Set ↥X)) h_step_26754 h_step_30178 h_step_45345
  obtain ⟨h_step_10285, h_step_48321⟩ := AuxNs1347.aux_exists_lem_78 hC' h_step_13787
  have h_step_12187 : Set.MapsTo (⇑g) C' C := by
    have h7 := (AuxNs1347.aux_lem_20380 g hg hS hC' h_step_48321).2
    rwa [key h_step_10285 h_step_48321] at h7
  refine ⟨C', hC', h_step_3388 h_step_24888, h_step_12187, ?_⟩
  intro ζ ξ₂ h_step_5188 h_step_14454
  have h_step_21241 : closure ({g ζ} : Set ↥X) = C := key ζ h_step_5188
  have h_step_256 : closure ({ξ₂} : Set ↥X) = C := h_step_14454
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [h_step_256, ← h_step_21241]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have aux_sym_3668 : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [h_step_21241, ← h_step_256]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr aux_sym_3668).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem comap_exists_of_scheme_sheaf_lem {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def schemeSheafComapDef_5 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (comap_exists_of_scheme_sheaf_lem W g).choose

theorem comap_of_scheme_sheaf_lem_65 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (schemeSheafComapDef_5 W g) (W.comap g).subschemeι W.subschemeι g :=
  (comap_exists_of_scheme_sheaf_lem W g).choose_spec

theorem comap_eq_of_scheme_sheaf_lem_171 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    schemeSheafComapDef_5 W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (comap_of_scheme_sheaf_lem_65 W g).w

theorem aux_sym_9355 (T : AuxNs6492.{u}) (_hT : T.AuxNs91)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_step_8125 : (T.aux_sym_4451 Y k' q g).AuxNs91)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
      (J.image (schemeDef_32 T Y k' q g))) :
    ∃ C ∈ aux_decl_433 T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    (sheafFinsetListDef T.boundary J).support.2
  have hcomp : AuxNs1347 C'
      (⇑g ⁻¹' (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme)) :=
    (iff_of_scheme_finset_lem T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨h_step_30717, h_step_17685⟩ := AuxNs1347.aux_exists_lem_78 hcomp hS'
  obtain ⟨h_step_27299, hmaps⟩ := AuxNs1347.aux_lem_20380 g hg hS hcomp h_step_17685
  refine ⟨closure ({g h_step_30717} : Set ↥T.scheme),
    (iff_of_scheme_sheaf_lem_5 T.boundary J (closure ({g h_step_30717} : Set ↥T.scheme))).mpr h_step_27299, hmaps, ?_⟩
  intro aux_sym_444 ξ h_step_26704 hξ
  have h1 : aux_sym_444 = h_step_30717 := h_step_26704.eq h_step_17685
  have h2 : IsGenericPoint (g h_step_30717) (closure ({g h_step_30717} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem aux_sym_9783 (T : AuxNs6492.{u}) (_hT : T.AuxNs91)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_step_8125 : (T.aux_sym_4451 Y k' q g).AuxNs91)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ aux_decl_433 T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
        (J.image (schemeDef_32 T Y k' q g)),
      y ∈ C' ∧
        ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    (sheafFinsetListDef T.boundary J).support.2
  have aux_sym_9176 : AuxNs1347 C (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    (iff_of_scheme_sheaf_lem_5 T.boundary J C).mp hC
  obtain ⟨C', h_step_55538, h_step_50458, hmaps, hgen⟩ :=
    eq_of_scheme_lem_511 g hg hS aux_sym_9176 y hy
  exact ⟨C', (iff_of_scheme_finset_lem T Y k' q g J C').mpr h_step_55538, h_step_50458, hgen⟩

private def schemeSheafDef_50 {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem of_scheme_lem_88 {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem scheme_comap_exists_of_sheaf_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((schemeSheafDef_50 W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((schemeSheafDef_50 W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((schemeSheafDef_50 W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (schemeSheafComapDef_5 W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (comap_eq_of_scheme_sheaf_lem_171 W g)
  have h_step_10179 : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(schemeSheafComapDef_5 W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [h_step_10179]
    exact hA.preimage (schemeSheafComapDef_5 W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : schemeSheafDef_50 (W.comap g) (⇑g ⁻¹' A) hopen
      = schemeSheafComapDef_5 W g ⁻¹ᵁ schemeSheafDef_50 W A hA := by
    apply TopologicalSpace.Opens.ext
    exact h_step_10179
  rw [hV]
  have h_step_49918 := (AlgebraicGeometry.isPullback_morphismRestrict (schemeSheafComapDef_5 W g)
    (schemeSheafDef_50 W A hA)).paste_vert (comap_of_scheme_sheaf_lem_65 W g)
  have := of_scheme_lem_446 h_step_49918
  exact (comap_eq_of_scheme_lem_39 h_step_49918).symm

theorem aux_sym_3365 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.aux_sym_4451 Y k' q g).AuxNs91)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ aux_decl_433 T.boundary J)
    (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ h_step_39707 : IsOpen (⇑(sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary
            (J.image (schemeDef_32 T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
              (J.image (schemeDef_32 T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).comap g =
        schemeSheafFinsetDef_4 (T.aux_sym_4451 Y k' q g).boundary
          (J.image (schemeDef_32 T Y k' q g))
          {C' : Set ↥Y | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
              (J.image (schemeDef_32 T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_39707 := by
  classical
  have := hT.aux_lem_606
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have h_step_4856 : IsClosed (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    (sheafFinsetListDef T.boundary J).support.2
  have h_step_4674 : IsClosed (⇑g ⁻¹' (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme)) :=
    h_step_4856.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
        (J.image (schemeDef_32 T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, h_step_22111, hmaps⟩, h_step_50458⟩
      exact ⟨C, h_step_22111, hmaps h_step_50458⟩
    · rintro ⟨C, h_step_22111, h_step_32025⟩
      obtain ⟨C', h_step_9386, h_step_50458, hgen⟩ :=
        aux_sym_9783 T hT Y k' q g hT' J C (h𝒞 h_step_22111) y h_step_32025
      obtain ⟨C₀, h_step_15502, h_step_48715, h_step_27306⟩ :=
        aux_sym_9355 T hT Y k' q g hT' J C' h_step_9386
      obtain ⟨aux_sym_444, h_step_26704⟩ := AuxNs1347.aux_exists_lem_78
        ((iff_of_scheme_finset_lem T Y k' q g J C').mp h_step_9386) h_step_4674
      obtain ⟨ξ, hξ⟩ := AuxNs1347.aux_exists_lem_78
        ((iff_of_scheme_sheaf_lem_5 T.boundary J C).mp (h𝒞 h_step_22111)) h_step_4856
      obtain ⟨h_step_30717, h_step_17685⟩ := AuxNs1347.aux_exists_lem_78
        ((iff_of_scheme_sheaf_lem_5 T.boundary J C₀).mp h_step_15502) h_step_4856
      have h1 : g aux_sym_444 = ξ := hgen aux_sym_444 ξ h_step_26704 hξ
      have h2 : g aux_sym_444 = h_step_30717 := h_step_27306 aux_sym_444 h_step_30717 h_step_26704 h_step_17685
      have h_step_50772 : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have h_step_7772 : closure ({h_step_30717} : Set ↥T.scheme) = C₀ := h_step_17685
      have h3 : C₀ = C := by rw [← h_step_7772, ← h_step_50772, ← h1, ← h2]
      refine ⟨C', ⟨h_step_9386, C, h_step_22111, ?_⟩, h_step_50458⟩
      rw [← h3]
      exact h_step_48715
  have hqc := of_scheme_lem_88
    (schemeSheafDef_50 (sheafFinsetListDef T.boundary J) (⋃₀ 𝒞) aux_sym_9255).ι
    (sheafFinsetListDef T.boundary J).subschemeι hns
  obtain ⟨h', aux_sym_5181⟩ := scheme_comap_exists_of_sheaf_lem_2 g (sheafFinsetListDef T.boundary J)
    (sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary (J.image (schemeDef_32 T Y k' q g)))
    (comap_of_scheme_finset_lem_3 T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
        (J.image (schemeDef_32 T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU aux_sym_9255 hqc
  exact ⟨h', aux_sym_5181⟩

def listComapDef (T : AuxNs6492.{u}) : Prop :=
  ∀ x ∈ aux_sym_2398 T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem list_comap_iff_lem (T : AuxNs6492.{u}) :
    listComapDef T ↔
      ∀ x ∈ aux_sym_2398 T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end AuxNs6572

end
