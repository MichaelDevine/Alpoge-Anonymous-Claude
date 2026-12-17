import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafSubmoduleEq8
import Reductions.Scheme.SchemeSheafIUnion
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafContinuousNonempty
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem aux_sym_8708 {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem mem_of_finset_i_union_lem {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (aux_sym_446 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert aux_sym_446 hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ h_step_6494
    obtain ⟨x, hx⟩ := hs.1
    have hx' := h_step_6494 hx
    simp at hx'
  · intro a G _ ih h_step_42591 h_step_6494
    have h_step_22519 : IsClosed a := h_step_42591 a (Finset.mem_insert_self a G)
    have h_step_38074 : ∀ Z ∈ G, IsClosed Z := fun Z aux_sym_5944 => h_step_42591 Z (Finset.mem_insert_of_mem aux_sym_5944)
    have h_step_47787 : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z aux_sym_5944 => h_step_38074 Z aux_sym_5944)
    have h_step_45345 : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := h_step_6494 hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases aux_sym_8708 hs h_step_22519 h_step_47787 h_step_45345 with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, aux_sym_5944, h_step_44884⟩ := ih h_step_38074 hh
      exact ⟨Z, Finset.mem_insert_of_mem aux_sym_5944, h_step_44884⟩

theorem mem_of_i_union_lem_2 {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (aux_sym_446 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, aux_sym_5944, h_step_48637⟩ :=
    mem_of_finset_i_union_lem hs hF.toFinset
      (fun Z aux_sym_5944 => aux_sym_446 Z (hF.mem_toFinset.mp aux_sym_5944))
      (by
        intro y hy
        obtain ⟨Z, h_step_27221, h_step_38787⟩ := hsub hy
        refine ⟨Z, ?_, h_step_38787⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using h_step_27221)
  exact ⟨Z, hF.mem_toFinset.mp aux_sym_5944, h_step_48637⟩

private theorem aux_eq_lem_14428 {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem aux_lem_13281 {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (h_step_4819 : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu aux_sym_6589 aux_sym_10045 aux_sym_4750
  obtain ⟨U, hU, h_step_21540⟩ := aux_eq_lem_14428 hf hu
  obtain ⟨V, hV, h_step_46993⟩ := aux_eq_lem_14428 hf aux_sym_6589
  obtain ⟨x, hxt, hxu⟩ := aux_sym_10045
  obtain ⟨y, aux_sym_5826, hyv⟩ := aux_sym_4750
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [h_step_21540]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [h_step_46993]; exact hyv
    exact hy'
  obtain ⟨z, hzt, h_step_25586, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, aux_sym_5826, hyV⟩
  obtain ⟨w, rfl⟩ := h_step_4819 hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := h_step_25586
    rw [h_step_21540] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [h_step_46993] at hw
    exact hw

theorem aux_lem_27090 {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (h_step_4819 : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, aux_lem_13281 hf h_step_4819 ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := h_step_4819 hz
  exact ⟨w, hz⟩

theorem subset_of_scheme_lem_3 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_7070 i ⊆
      irreducibleComponents ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270 i) := by
  intro C hC
  exact (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_iff_lem_1941 i C).mp hC).1

theorem of_scheme_lem_70 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeSheafDef_60 i).subschemeι

theorem i_union_of_scheme_lem (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272) :
    Set.range ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base =
      ⋃₀ ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_7070 i) := by
  have h_step_46910 : TopologicalSpace.NoetherianSpace
      ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270 i) :=
    AuxNs3914.aux_sym_4934 ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A)
      (AuxNs2584.aux_le_lem_7975 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base =
      (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeSheafDef_60 i).support :
        Set ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeSheafDef_60 i)
  rw [h1, AuxNs2614.scheme_sheaf_eq_lem_20, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    AuxNs2614.aux_eq_lem_3259, AuxNs2614.i_union_eq_lem_14]

theorem aux_lem_33107 (A : schemeSheafListDef_50.{u}) (hA : AuxNs6718 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_158 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  show (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeSheafDef_64
      (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272 = ⊤
  have htop : (AuxNs2584.schemeDef_185 k Y aux_sym_9633 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A).ideal
      ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A).aux_sym_272 = ⊤ := by
    have h := hA.h_step_37548 k (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_2645
      (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_4708
      (AlgebraicGeometry.Scheme.Hom.ker (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).emb)
      (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).fld_1829
      ([] : List (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_2645.IdealSheafData)
      (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheaf_list_fld
    rw [AuxNs1599.aux_eq_lem_7390] at h
    exact h
  have hno : ∀ C : Set ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270
        (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272),
      C ∉ irreducibleComponents ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270
        (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have h_step_11304 : IsClosed (⇑(((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A).auxDef_6486
        ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A).aux_sym_272).base '' C) :=
      (AuxNs3914.aux_sym_7417
        ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, h_step_26621⟩ := AuxNs2584.aux_lem_17860 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A
      ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A).aux_sym_272 le_rfl C hC ξ hξ h_step_11304
    rw [htop] at h_step_26621
    have aux_sym_3145 : (0 : ℕ∞) = 1 := (sheaf_eq_zero_lem _).symm.trans h_step_26621
    simp at aux_sym_3145
  have : IsEmpty ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270
      (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeSheafDef_64
      (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272).support :
      Set ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217
        (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).mpr hsupp

theorem aux_lem_7425 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_18 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ i hi j hj C hC h_step_18504
  have hle : i ≤ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272 := le_of_lt hi
  have h_step_46910 : TopologicalSpace.NoetherianSpace
      ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270 i) :=
    AuxNs3914.aux_sym_4934 ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A)
      (AuxNs2584.aux_le_lem_7975 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base :=
    of_scheme_lem_70 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i
  have hrange : Set.range ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base =
      ⋃₀ ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_7070 i) :=
    i_union_of_scheme_lem A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i hi
  have h_step_7044 : (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_7070 i ⊆
      irreducibleComponents ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270 i) :=
    subset_of_scheme_lem_3 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i
  have hfin : ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_7070 i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset h_step_7044
  have h_step_40295 : IsIrreducible C := hC.1
  have h_step_52174 :
      IsIrreducible (⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base '' C) :=
    h_step_40295.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, h_step_15502, h_step_12312⟩ :=
    mem_of_i_union_lem_2 h_step_52174 hfin
      (fun Z aux_sym_5944 => isClosed_of_mem_irreducibleComponents _ (h_step_7044 aux_sym_5944))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have h_step_2088 : C₀ ∈ irreducibleComponents
      ↥((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).schemeDef_270 i) := h_step_7044 h_step_15502
  have h_step_50638 :
      C₀ ⊆ Set.range ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem h_step_15502
  have hpre : IsIrreducible
      (⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base ⁻¹' C₀) :=
    aux_lem_27090 hfemb h_step_50638 h_step_2088.1
  have h_step_30178 : C ⊆ ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base ⁻¹' C₀ :=
    fun z hz => h_step_12312 ⟨z, hz, rfl⟩
  have h_step_44749 : ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre h_step_30178
  have h_step_5657 : ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base '' C = C₀ := by
    refine Set.Subset.antisymm h_step_12312 ?_
    intro z hz
    obtain ⟨w, rfl⟩ := h_step_50638 hz
    exact ⟨w, h_step_44749 hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober h_step_2088.1 (isClosed_of_mem_irreducibleComponents _ h_step_2088)
  have h_step_15498 : ξ ∈ ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base '' C := by
    rw [h_step_5657]
    exact hξ.mem
  obtain ⟨w, h_step_52511, hw⟩ := h_step_15498
  have hmem : ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base ξ ∈
      ⇑((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i ≫
        (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base '' C := by
    refine ⟨w, h_step_52511, ?_⟩
    show ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base
        (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_10336 i).base w) =
      ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6486 i).base ξ
    rw [hw]
  have hx := h_step_18504 hmem
  have h_step_45022 := AuxNs3914.aux_lem_7765
    ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A)
    (AuxNs2584.aux_le_lem_7975 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A) i hle
    C₀ h_step_2088 ξ hξ
  exact AuxNs2584.of_sheaf_lem_18 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) A i hle
    (((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_20 i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx h_step_45022

end AuxNs6572

end
