import Mathlib
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafCompact

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

variable {α : Type*} [TopologicalSpace α]

private theorem ring_hom_eq_lem_58 {R S : Type*} [CommRing R] [CommRing S] [_root_.IsReduced S]
    (φ : R →+* S) : (RingHom.ker φ).radical = RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have hx : φ x ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsNilpotent.eq_zero ⟨n, hx⟩

theorem i_union_lem_7 [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    IsClosed (⋃₀ S) := by
  have hfin : S.Finite :=
    Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents) hS
  rw [Set.sUnion_eq_biUnion]
  refine hfin.isClosed_biUnion ?_
  intro s hs
  apply isClosed_of_mem_irreducibleComponents
  exact hS hs

theorem i_union_lem_5 [NoetherianSpace α]
    (S : Set (Set α)) :
    IsOpen ((⋃₀ (irreducibleComponents α \ S))ᶜ) :=
  (i_union_lem_7 Set.sdiff_subset).isOpen_compl

theorem i_union_subset_lem_2 (S : Set (Set α)) :
    (⋃₀ (irreducibleComponents α \ S))ᶜ ⊆ ⋃₀ S := by
  intro x hx
  rw [Set.mem_compl_iff] at hx
  have hmem : x ∈ irreducibleComponent x := by apply mem_irreducibleComponent
  have hcomp : irreducibleComponent x ∈ irreducibleComponents α := by
    apply irreducibleComponent_mem_irreducibleComponents
  by_cases hC : irreducibleComponent x ∈ S
  · exact ⟨irreducibleComponent x, hC, hmem⟩
  · exact (hx ⟨irreducibleComponent x, ⟨hcomp, hC⟩, hmem⟩).elim

theorem i_union_eq_lem_12 [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    closure ((⋃₀ (irreducibleComponents α \ S))ᶜ) = ⋃₀ S := by
  have h_step_22980 : IsClosed (⋃₀ (irreducibleComponents α \ S)) :=
    i_union_lem_7 Set.sdiff_subset
  apply Set.Subset.antisymm
  · exact closure_minimal (i_union_subset_lem_2 S)
      (i_union_lem_7 hS)
  · rintro x ⟨C, hCS, hxC⟩
    have h_step_54506 : C ∈ irreducibleComponents α := hS hCS
    have h_step_40295 : IsIrreducible C := h_step_54506.1
    have hnot : ¬ C ⊆ ⋃₀ (irreducibleComponents α \ S) := by
      intro hsub
      have hfin : (irreducibleComponents α \ S).Finite :=
        Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents)
          Set.sdiff_subset
      obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.mp h_step_40295 hfin.toFinset
        (fun z hz => isClosed_of_mem_irreducibleComponents z (hfin.mem_toFinset.mp hz).1)
        (by rwa [hfin.coe_toFinset])
      have hD' : D ∈ irreducibleComponents α \ S := hfin.mem_toFinset.mp hD
      have h_step_7549 : D ⊆ C := h_step_54506.2 hD'.1.1 hCD
      exact hD'.2 (by rw [Set.Subset.antisymm h_step_7549 hCD]; exact hCS)
    obtain ⟨y, h_step_32025, h_step_38787⟩ := Set.not_subset.mp hnot
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨z, hz, h_step_49849, h_step_1294⟩ := h_step_40295.2 o (⋃₀ (irreducibleComponents α \ S))ᶜ ho
      h_step_22980.isOpen_compl ⟨x, hxC, hxo⟩ ⟨y, h_step_32025, h_step_38787⟩
    exact ⟨z, h_step_49849, h_step_1294⟩

theorem scheme_sheaf_eq_lem_8 {X : Scheme.{u}} {Z₁ Z₂ : Closeds ↥X}
    (h : (Z₁ : Set ↥X) = (Z₂ : Set ↥X)) :
    Scheme.IdealSheafData.vanishingIdeal Z₁ = Scheme.IdealSheafData.vanishingIdeal Z₂ := by
  have aux_sym_5944 : Z₁ = Z₂ := SetLike.coe_injective h
  rw [aux_sym_5944]

def schemeIUnionDef (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) : X.Opens :=
  ⟨(⋃₀ (irreducibleComponents ↥X \ S))ᶜ,
    i_union_lem_5 S⟩

@[simp]
theorem i_union_eq_of_scheme_lem_3 (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) :
    (schemeIUnionDef X S : Set ↥X) = (⋃₀ (irreducibleComponents ↥X \ S))ᶜ :=
  rfl

private theorem scheme_eq_lem_12 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  show (Scheme.Hom.ker g).radical ≤
    Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (CommRingCat.Hom.hom (g.app U.1))
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U
  have := AlgebraicGeometry.IsReduced.component_reduced (X := X) (g ⁻¹ᵁ U.1)
  have hle : (Scheme.Hom.ker g).ideal U ≤ RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
    unfold AlgebraicGeometry.Scheme.Hom.ker
    exact Scheme.IdealSheafData.ideal_ofIdeals_le _ U
  rw [Scheme.IdealSheafData.radical_ideal]
  calc ((Scheme.Hom.ker g).ideal U).radical
      ≤ (RingHom.ker (CommRingCat.Hom.hom (g.app U.1))).radical := Ideal.radical_mono hle
    _ = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := ring_hom_eq_lem_58 _

private theorem scheme_sheaf_eq_lem_15 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] {Z : Closeds ↥Y}
    (aux_sym_5944 : ((Scheme.Hom.ker g).support : Set ↥Y) = (Z : Set ↥Y)) :
    Scheme.Hom.ker g = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← scheme_sheaf_eq_lem_8 aux_sym_5944, Scheme.IdealSheafData.vanishingIdeal_support,
    scheme_eq_lem_12 g]

theorem scheme_sheaf_of_i_union_lem {X X' : Scheme.{u}} (f : X' ⟶ X)
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced X']
    [NoetherianSpace ↥X] [NoetherianSpace ↥X'] [AlgebraicGeometry.Flat f]
    {S : Set (Set ↥X)} (hS : S ⊆ irreducibleComponents ↥X)
    {Z : Closeds ↥X} (aux_sym_5944 : (Z : Set ↥X) = ⋃₀ S)
    {Z' : Closeds ↥X'} (hZ' : (Z' : Set ↥X') = f.base ⁻¹' (⋃₀ S)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal Z' := by
  have aux_sym_1386 : QuasiCompact (schemeIUnionDef X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have aux_sym_5010 : QuasiCompact (f ⁻¹ᵁ schemeIUnionDef X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have h_step_47787 : closure ((schemeIUnionDef X S : X.Opens) : Set ↥X) = (Z : Set ↥X) := by
    rw [i_union_eq_of_scheme_lem_3, aux_sym_5944]
    exact i_union_eq_lem_12 hS
  have h1 : (schemeIUnionDef X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    apply scheme_sheaf_eq_lem_15
    rw [Scheme.Hom.support_ker, ← h_step_47787]
    congr 1
    exact Scheme.Opens.range_ι _
  have h_step_32144 :
      closure ((f ⁻¹ᵁ schemeIUnionDef X S : X'.Opens) : Set ↥X') = (Z' : Set ↥X') := by
    have aux_sym_446 : IsClosed (⇑f.base ⁻¹' (⋃₀ S)) := by
      rw [← hZ']; exact Z'.2
    rw [hZ']
    show closure (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ))
        = ⇑f.base ⁻¹' (⋃₀ S)
    apply Set.Subset.antisymm
    · exact closure_minimal
        (Set.preimage_mono (i_union_subset_lem_2 S)) aux_sym_446
    · intro x' hx'
      have hx'' : f.base x' ∈ ⋃₀ S := hx'
      obtain ⟨C, hCS, hfx⟩ := hx''
      have h_step_54506 : C ∈ irreducibleComponents ↥X := hS hCS
      obtain ⟨η, hη⟩ :=
        QuasiSober.sober h_step_54506.1 (isClosed_of_mem_irreducibleComponents C h_step_54506)
      have h_step_14036 : η ∈ (⋃₀ (irreducibleComponents ↥X \ S))ᶜ := by
        rintro ⟨D, ⟨h_step_717, h_step_48966⟩, h_step_15859⟩
        have hCD : C ⊆ D := by
          rw [← hη]
          exact (isClosed_of_mem_irreducibleComponents D h_step_717).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr h_step_15859)
        have h_step_7549 : D ⊆ C := h_step_54506.2 h_step_717.1 hCD
        exact h_step_48966 (Set.Subset.antisymm hCD h_step_7549 ▸ hCS)
      have hspec : η ⤳ f.base x' := by
        rw [specializes_iff_mem_closure, hη]
        exact hfx
      obtain ⟨y', h_step_51238, h_step_50739⟩ := AlgebraicGeometry.Flat.generalizingMap f hspec
      have h_step_46255 : f.base y' ∈ ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ) := by
        rw [h_step_50739]; exact h_step_14036
      have h_step_24341 : y' ∈ (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ)) := h_step_46255
      exact closure_mono (Set.singleton_subset_iff.mpr h_step_24341)
        (specializes_iff_mem_closure.mp h_step_51238)
  have h2 : (f ⁻¹ᵁ schemeIUnionDef X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z' := by
    apply scheme_sheaf_eq_lem_15
    rw [Scheme.Hom.support_ker, ← h_step_32144]
    congr 1
    exact Scheme.Opens.range_ι _
  have hpb := isPullback_morphismRestrict f (schemeIUnionDef X S)
  have h4 := comap_eq_of_scheme_lem_39 hpb
  rw [← h1, ← h2, h4]

end AuxNs6572
