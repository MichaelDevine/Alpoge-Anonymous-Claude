import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeContinuousIUnionMem
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem aux_iff_lem_949 {α : Type*}
    [TopologicalSpace α] (s : Set α) :
    s ∈ irreducibleComponents α ↔
      IsIrreducible s ∧ ∀ t : Set α, IsIrreducible t → s ⊆ t → t ⊆ s :=
  ⟨fun h => ⟨h.1, fun _ ht hst => h.2 ht hst⟩, fun h => ⟨h.1, fun t ht hst => h.2 t ht hst⟩⟩

private theorem aux_iff_lem_1997 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsClosedEmbedding f) {S : Set β}
    (hr : Set.range f = S) (C : Set β) :
    (IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set β, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C)
      ↔ ∃ D ∈ irreducibleComponents α, f '' D = C := by
  constructor
  · rintro ⟨hirr, hsub, hmax⟩
    have h_step_2826 : C ⊆ Set.range f := by rw [hr]; exact hsub
    have h_step_5657 : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset h_step_2826
    refine ⟨f ⁻¹' C, (aux_iff_lem_949 _).mpr ⟨?_, ?_⟩, h_step_5657⟩
    · exact aux_lem_15791 hf.toIsEmbedding hirr h_step_2826
    · intro t ht h_step_21322 x hx
      have h_step_15832 : IsIrreducible (f '' t) := ht.image f hf.continuous.continuousOn
      have h_step_2179 : C ⊆ f '' t := by
        rw [← h_step_5657]
        exact Set.image_mono h_step_21322
      have htS : f '' t ⊆ S := by
        rw [← hr]
        exact Set.image_subset_range _ _
      have heq : f '' t = C := hmax _ h_step_15832 h_step_2179 htS
      have hmem : f x ∈ C := by
        rw [← heq]
        exact ⟨x, hx, rfl⟩
      exact hmem
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨h_step_1131, h_step_36227⟩ := (aux_iff_lem_949 _).mp hD
    refine ⟨h_step_1131.image f hf.continuous.continuousOn, ?_, ?_⟩
    · rw [← hr]
      exact Set.image_subset_range _ _
    · intro C' hC' h_step_6494 hS'
      have h_step_13728 : C' ⊆ Set.range f := by rw [hr]; exact hS'
      have h_step_46238 : IsIrreducible (f ⁻¹' C') :=
        aux_lem_15791 hf.toIsEmbedding hC' h_step_13728
      have h_step_3639 : D ⊆ f ⁻¹' C' := fun x hx => h_step_6494 ⟨x, hx, rfl⟩
      have h1 : f ⁻¹' C' ⊆ D := h_step_36227 _ h_step_46238 h_step_3639
      have h2 : f '' (f ⁻¹' C') = C' := Set.image_preimage_eq_of_subset h_step_13728
      apply Set.Subset.antisymm
      · rw [← h2]
        exact Set.image_mono h1
      · exact h_step_6494

theorem iff_of_scheme_sheaf_lem_2 {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ aux_decl_433 L J ↔
      ∃ D ∈ irreducibleComponents ↥(sheafFinsetListDef L J).subscheme,
        ⇑(sheafFinsetListDef L J).subschemeι '' D = C := by
  have h_step_13798 : Topology.IsClosedEmbedding ⇑(sheafFinsetListDef L J).subschemeι :=
    Scheme.Hom.isClosedEmbedding (sheafFinsetListDef L J).subschemeι
  have hrange : Set.range ⇑(sheafFinsetListDef L J).subschemeι
      = (↑(sheafFinsetListDef L J).support : Set ↥Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  exact aux_iff_lem_1997 h_step_13798 hrange C

theorem of_scheme_sheaf_lem_315 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) (hC : C ∈ aux_decl_433 L J) : IsClosed C := by
  obtain ⟨D, hD, rfl⟩ := (iff_of_scheme_sheaf_lem_2 L J C).mp hC
  exact (Scheme.Hom.isClosedEmbedding (sheafFinsetListDef L J).subschemeι).isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ hD)

theorem aux_sym_3284 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : Finset (Fin T.boundary.length)) : (aux_decl_433 T.boundary J).Finite := by
  have := hT.aux_lem_606
  have : TopologicalSpace.NoetherianSpace ↥(sheafFinsetListDef T.boundary J).subscheme := inferInstance
  have h : aux_decl_433 T.boundary J =
      (fun D => ⇑(sheafFinsetListDef T.boundary J).subschemeι '' D) ''
        irreducibleComponents ↥(sheafFinsetListDef T.boundary J).subscheme := by
    ext C
    rw [iff_of_scheme_sheaf_lem_2]
    exact Iff.rfl
  rw [h]
  exact Set.Finite.image _ (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ..)

private theorem eq_of_finset_lem_88 (T : AuxNs6492.{u})
    (J : Finset (Fin T.boundary.length))
    (aux_sym_4595 : AlgebraicGeometry.Smooth ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535)) :
    ∀ C₁ ∈ irreducibleComponents ↥(sheafFinsetListDef T.boundary J).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(sheafFinsetListDef T.boundary J).subscheme,
        (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
  have := aux_sym_4595
  rintro C₁ h₁ C₂ h₂ ⟨x, hx₁, hx₂⟩
  exact eq_of_scheme_lem_489 _
    (fun z => of_scheme_lem_67 ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535) z)
    h₁ h₂ hx₁ hx₂

theorem of_finset_lem_232 (T : AuxNs6492.{u})
    (J : Finset (Fin T.boundary.length))
    (aux_sym_4595 : AlgebraicGeometry.Smooth ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535))
    (C C' : Set ↥T.scheme) (hC : C ∈ aux_decl_433 T.boundary J)
    (hC' : C' ∈ aux_decl_433 T.boundary J) (aux_sym_8036 : C ≠ C') : Disjoint C C' := by
  obtain ⟨D, hD, rfl⟩ := (iff_of_scheme_sheaf_lem_2 _ _ _).mp hC
  obtain ⟨D', hD', rfl⟩ := (iff_of_scheme_sheaf_lem_2 _ _ _).mp hC'
  have hinj : Function.Injective ⇑(sheafFinsetListDef T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (sheafFinsetListDef T.boundary J).subschemeι).injective
  rw [Set.disjoint_left]
  rintro x ⟨d, hd, rfl⟩ ⟨d', hd', he⟩
  have h_step_12493 : d' = d := hinj he
  subst h_step_12493
  have h_step_3639 : D = D' :=
    eq_of_finset_lem_88 T J aux_sym_4595 D hD D' hD' ⟨d', hd, hd'⟩
  exact aux_sym_8036 (by rw [h_step_3639])

theorem i_union_of_finset_lem_2 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : Finset (Fin T.boundary.length))
    (aux_sym_4595 : AlgebraicGeometry.Smooth ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535))
    (𝒞 : Set (Set ↥T.scheme)) (h𝒞 : 𝒞 ⊆ aux_decl_433 T.boundary J) :
    IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞) := by
  have := hT.aux_lem_606
  have : TopologicalSpace.NoetherianSpace ↥(sheafFinsetListDef T.boundary J).subscheme := inferInstance
  have hinj : Function.Injective ⇑(sheafFinsetListDef T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (sheafFinsetListDef T.boundary J).subschemeι).injective
  have key : ⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 =
      ⋃₀ {D : Set ↥(sheafFinsetListDef T.boundary J).subscheme |
        D ∈ irreducibleComponents ↥(sheafFinsetListDef T.boundary J).subscheme ∧
          ⇑(sheafFinsetListDef T.boundary J).subschemeι '' D ∈ 𝒞} := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨C, h_step_22111, hxC⟩ := hx
      obtain ⟨D, hD, rfl⟩ := (iff_of_scheme_sheaf_lem_2 _ _ _).mp (h𝒞 h_step_22111)
      obtain ⟨d, hd, hde⟩ := hxC
      have hdx : d = x := hinj hde
      subst hdx
      exact ⟨D, ⟨hD, h_step_22111⟩, hd⟩
    · rintro x ⟨D, ⟨hD, h_step_19261⟩, hxD⟩
      exact ⟨⇑(sheafFinsetListDef T.boundary J).subschemeι '' D, h_step_19261, ⟨x, hxD, rfl⟩⟩
  rw [key]
  exact i_union_lem_12
    (eq_of_finset_lem_88 T J aux_sym_4595) (fun D hD => hD.1)

theorem i_union_eq_of_finset_lem_4 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ aux_decl_433 T.boundary J)
    (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (↑(schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).support : Set ↥T.scheme) = ⋃₀ 𝒞 := by
  have := hT.aux_lem_606
  have : TopologicalSpace.NoetherianSpace ↥(sheafFinsetListDef T.boundary J).subscheme := inferInstance
  have hqc : QuasiCompact ((schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255).ι ≫
      (sheafFinsetListDef T.boundary J).subschemeι) := inferInstance
  have hsub : ⋃₀ 𝒞 ⊆ Set.range ⇑(sheafFinsetListDef T.boundary J).subschemeι := by
    rintro x ⟨C, hC, hxC⟩
    obtain ⟨D, hD, rfl⟩ := (iff_of_scheme_sheaf_lem_2 _ _ _).mp (h𝒞 hC)
    obtain ⟨d, hd, rfl⟩ := hxC
    exact ⟨d, rfl⟩
  have h0 : ⇑((schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255).ι ≫ (sheafFinsetListDef T.boundary J).subschemeι)
      = ⇑(sheafFinsetListDef T.boundary J).subschemeι ∘ ⇑(schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255).ι := rfl
  have aux_sym_4352 : Set.range ⇑(schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255).ι
      = ⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 :=
    Scheme.Opens.range_ι _
  have hrange : Set.range ⇑((schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255).ι ≫
      (sheafFinsetListDef T.boundary J).subschemeι) = ⋃₀ 𝒞 := by
    rw [h0, Set.range_comp, aux_sym_4352]
    exact Set.image_preimage_eq_of_subset hsub
  have hfin : 𝒞.Finite := (aux_sym_3284 T hT J).subset h𝒞
  have hclosed : IsClosed (⋃₀ 𝒞) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion
      (fun C hC => of_scheme_sheaf_lem_315 T.boundary J C (h𝒞 hC))
  have h1 : (↑(schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).support : Set ↥T.scheme)
      = closure (Set.range ⇑((schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255).ι ≫
          (sheafFinsetListDef T.boundary J).subschemeι)) :=
    Scheme.Hom.support_ker _
  rw [h1, hrange]
  exact hclosed.closure_eq

end AuxNs6572

end
