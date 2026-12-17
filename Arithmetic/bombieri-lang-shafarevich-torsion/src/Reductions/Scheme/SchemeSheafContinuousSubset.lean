import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafComapEq3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem aux_subset_lem_178 {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (A : Set α) (hA : IsClosed A) (C : Set α)
    (hC : IsIrreducible C) (hCA : C ⊆ A)
    (hmax : ∀ C' : Set α, IsIrreducible C' → C ⊆ C' → C' ⊆ A → C' = C) :
    ∃ O : Set α, IsOpen O ∧ (O ∩ A).Nonempty ∧ O ∩ A ⊆ C := by
  classical
  obtain ⟨S, hirr, hsup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible
      (⟨A, hA⟩ : TopologicalSpace.Closeds α)
  have hcoe : ∀ S' : Finset (TopologicalSpace.Closeds α),
      ((S'.sup id : TopologicalSpace.Closeds α) : Set α) = ⋃ k ∈ S', (k : Set α) := by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · simp
    · intro a S'' _ ih
      simp [Finset.sup_insert, ih]
  have hA' : A = ⋃ k ∈ S, (k : Set α) :=
    (congrArg (fun s : TopologicalSpace.Closeds α => (s : Set α)) hsup).trans (hcoe S)
  obtain ⟨T, h_step_53689⟩ : ∃ T : Finset (TopologicalSpace.Closeds α),
      T = S.filter (fun k : TopologicalSpace.Closeds α => ¬ ((k : Set α) ⊆ C)) := ⟨_, rfl⟩
  have h_step_51829 : ∀ k : TopologicalSpace.Closeds α,
      k ∈ T ↔ k ∈ S ∧ ¬ ((k : Set α) ⊆ C) := by
    intro k
    rw [h_step_53689]
    exact Finset.mem_filter
  have h_step_19373 : IsClosed (⋃ k ∈ T, (k : Set α)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun k _ => k.2)
  refine ⟨(⋃ k ∈ T, (k : Set α))ᶜ, h_step_19373.isOpen_compl, ?_, ?_⟩
  · by_contra hemp
    have h_step_20999 : A ⊆ ⋃ k ∈ T, (k : Set α) := by
      intro z hz
      by_contra hz'
      exact hemp ⟨z, hz', hz⟩
    obtain ⟨s, h_step_53037, hCs⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp hC
        (T.image fun k : TopologicalSpace.Closeds α => (k : Set α))
        (by
          intro z hz
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
          exact k.2)
        (by
          refine hCA.trans (h_step_20999.trans ?_)
          intro z hz
          obtain ⟨k, hk, aux_sym_6646⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sUnion.mpr
            ⟨(k : Set α), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), aux_sym_6646⟩)
    obtain ⟨k, h_step_33949, rfl⟩ := Finset.mem_image.mp h_step_53037
    have h_step_16911 : k ∈ S := ((h_step_51829 k).mp h_step_33949).1
    have h_step_54914 : (k : Set α) ⊆ A := by
      rw [hA']
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨k, h_step_16911, hz⟩
    exact ((h_step_51829 k).mp h_step_33949).2 (le_of_eq (hmax (k : Set α) (hirr ⟨k, h_step_16911⟩) hCs h_step_54914))
  · rintro z ⟨h_step_27609, h_step_19002⟩
    rw [hA'] at h_step_19002
    obtain ⟨k, h_step_16911, aux_sym_6646⟩ := Set.mem_iUnion₂.mp h_step_19002
    by_cases hk : (k : Set α) ⊆ C
    · exact hk aux_sym_6646
    · exact absurd (Set.mem_iUnion₂.mpr ⟨k, (h_step_51829 k).mpr ⟨h_step_16911, hk⟩, aux_sym_6646⟩) h_step_27609

theorem aux_eq_lem_1541 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : α → Prop) (q : β → Prop) (f : α → β) (e : {x : α // p x} ≃ₜ {y : β // q y})
    (he : ∀ x : {x : α // p x}, ((e x : β)) = f (x : α))
    (ξ : β) (hξ : q ξ) (y : α) (hy : p y) (hs : f y ∈ closure ({ξ} : Set β)) :
    ∃ x : α, p x ∧ f x = ξ ∧ y ∈ closure ({x} : Set α) := by
  refine ⟨((e.symm ⟨ξ, hξ⟩ : {x : α // p x}) : α), (e.symm ⟨ξ, hξ⟩).2, ?_, ?_⟩
  · have h1 := he (e.symm ⟨ξ, hξ⟩)
    rw [← h1]
    simp
  · have h2 : ((e ⟨y, hy⟩ : {z : β // q z}) : β) ∈ closure ({ξ} : Set β) := by
      rw [he ⟨y, hy⟩]
      exact hs
    have h3 : (e ⟨y, hy⟩) ∈ closure ({(⟨ξ, hξ⟩ : {z : β // q z})} : Set {z : β // q z}) := by
      rw [closure_subtype, Set.image_singleton]
      exact h2
    have h4 := Set.mem_image_of_mem (⇑e.symm) h3
    rw [e.symm.image_closure, Set.image_singleton, Homeomorph.symm_apply_apply] at h4
    have h5 := closure_subtype.mp h4
    rwa [Set.image_singleton] at h5

theorem eq_of_scheme_sheaf_lem_277 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : AuxNs5124 π Z) (ξ : ↥X) (hξ : ξ ∉ Z.support)
    (y : ↥X') (hy : π y ∉ Z.support) (hs : π y ∈ closure ({ξ} : Set ↥X)) :
    ∃ x : ↥X', π x = ξ ∧ y ∈ closure ({x} : Set ↥X') := by
  have h1 := h.aux_decl_105 Z.support.compl
  rw [scheme_comap_eq_of_sheaf_lem_6 Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.of_scheme_sheaf_lem_145
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have h_step_26704 : ξ ∈ Z.support.compl := hξ
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  obtain ⟨x, -, hx1, hx2⟩ :=
    aux_eq_lem_1541 (fun a : ↥X' => a ∈ (π ⁻¹ᵁ Z.support.compl))
      (fun b : ↥X => b ∈ Z.support.compl) (fun a => (⇑π.base) a) e he ξ h_step_26704 y hy' hs
  exact ⟨x, hx1, hx2⟩

theorem eq_of_scheme_sheaf_lem_64 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : AuxNs5124 π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.aux_decl_105 Z.support.compl
  rw [scheme_comap_eq_of_sheaf_lem_6 Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.of_scheme_sheaf_lem_145
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)

theorem of_scheme_sheaf_lem_15 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (y : ↥X') (hy : π y ∉ Z.support) :
    y ∉ (schemeSheafComapDef_21 π Z).support := by
  have h1 : (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X')
      = ⇑π.base ⁻¹' ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  intro hmem
  have h_step_25680 : y ∈ (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := hmem
  rw [h1] at h_step_25680
  exact hy h_step_25680

theorem scheme_sheaf_eq_lem_9 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.aux_sym_535) →
        AuxNs3933 T.aux_sym_535 Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              AuxNs1347 C' (↑(schemeSheafDef_9 π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (schemeSheafComapDef_21 π Z).support ∧
                AuxNs1347 C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z h_step_12129 h_step_39552 X' π hπ D h_step_29706 C' hC'
  have h_step_30957 : AlgebraicGeometry.IsNoetherian T.scheme := hT.aux_lem_606
  have h_step_3672 : AlgebraicGeometry.IsNoetherian X' := of_scheme_sheaf_lem_34 hπ
  have h_step_12519 : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have h_step_32977 : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨h_step_21357, h_step_9847, h_step_16302⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have h_step_4856 : IsClosed (↑(schemeSheafDef_9 π Z D).support : Set ↥X') :=
    (schemeSheafDef_9 π Z D).support.2
  have h_step_26927 : (↑(schemeSheafDef_9 π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    of_scheme_sheaf_lem_252 π Z D
  have h_step_54998 : IsClosed C' := by
    have h1 : closure C' = C' :=
      h_step_16302 (closure C') h_step_21357.closure subset_closure
        (h_step_4856.closure_subset_iff.mpr h_step_9847)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober h_step_21357 h_step_54998
  have h_step_42377 : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, h_step_23690, h_step_17529, h_step_51658⟩ :=
    aux_subset_lem_178 (↑(schemeSheafDef_9 π Z D).support : Set ↥X')
      h_step_4856 C' h_step_21357 h_step_9847 h_step_16302
  obtain ⟨w, h_step_18087, h_step_53232⟩ := h_step_17529
  have h_step_3140 : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← h_step_26927]; exact h_step_53232
  obtain ⟨a, h_step_15612, h_step_43564⟩ := mem_closure_iff.mp h_step_3140 O h_step_23690 h_step_18087
  have h_step_31782 : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := h_step_43564
  have haS : a ∈ (↑(schemeSheafDef_9 π Z D).support : Set ↥X') := by
    rw [h_step_26927]
    exact subset_closure h_step_43564
  have h_step_22561 : a ∈ C' := h_step_51658 ⟨h_step_15612, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have h_step_34449 : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := h_step_31782.2
  have h_step_30904 : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [h_step_42377]; exact h_step_22561
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen h_step_34449
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have h_step_3126 : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := h_step_30904
  have h_step_14255 : η' ∈ (↑(schemeSheafDef_9 π Z D).support : Set ↥X') := by
    refine h_step_9847 ?_
    rw [← h_step_42377]
    exact subset_closure rfl
  have h_step_5915 : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← h_step_26927]; exact h_step_14255
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have h_step_40295 : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have h_step_30178 : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_step_5915) D.support.2
  have h_step_20122 : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ h_step_46368 h_step_44590 h_step_8921
    obtain ⟨ξ, h_step_14454⟩ := QuasiSober.sober h_step_46368.closure isClosed_closure
    have h_step_49982 : closure ({ξ} : Set ↥T.scheme) = closure C₂ := h_step_14454
    have h_step_13483 : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← h_step_49982]; exact subset_closure rfl
      exact (closure_minimal h_step_8921 D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [h_step_49982]
      exact subset_closure (h_step_44590 (subset_closure rfl))
    have h_step_19607 : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact h_step_3126 ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      eq_of_scheme_sheaf_lem_277 π Z hπ ξ h_step_19607 η' h_step_3126 hspec
    have h_step_7377 : (⇑π.base) x = ξ := hx1
    have h_step_52958 : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [h_step_7377]
      exact ⟨h_step_13483, h_step_19607⟩
    have hxS : x ∈ (↑(schemeSheafDef_9 π Z D).support : Set ↥X') := by
      rw [h_step_26927]
      exact subset_closure h_step_52958
    have h_step_26810 : closure ({x} : Set ↥X') ⊆ (↑(schemeSheafDef_9 π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) h_step_4856
    have h_step_45345 : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← h_step_42377]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      h_step_16302 (closure ({x} : Set ↥X')) isIrreducible_singleton.closure h_step_45345 h_step_26810
    have h_step_16718 : x ∈ closure ({η'} : Set ↥X') := by
      rw [h_step_42377, ← heq]
      exact subset_closure rfl
    have h_step_5657 : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, h_step_16718, rfl⟩
    rw [Set.image_singleton] at h_step_5657
    have h_step_19889 : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← h_step_7377]; exact h_step_5657
    refine Set.Subset.antisymm ?_ h_step_44590
    refine subset_trans subset_closure ?_
    rw [← h_step_49982]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_step_19889) isClosed_closure
  have hcomp : AuxNs1347 (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨h_step_40295, h_step_30178, h_step_20122⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), h_step_42377.symm,
    of_scheme_sheaf_lem_15 π Z η' h_step_3126, hcomp, ?_, rfl⟩
  intro hsub
  exact h_step_3126 (hsub (subset_closure rfl))

end AuxNs6572

end
