import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafComapEq3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Submodule.SubmoduleIdealLocalRing
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem ideal_local_ring_le_of_ring_hom_lem {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (g : S →+* R) (hgf : g.comp f = RingHom.id R) :
    Ideal.map f (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply hx
  have h3 : g (f x) = x := by
    rw [← RingHom.comp_apply, hgf, RingHom.id_apply]
  have h2 := hu.map g
  rwa [h3] at h2

theorem ideal_eq_of_local_ring_ring_hom_lem {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : g.comp f = RingHom.id R) (hfg : f.comp g = RingHom.id S) (I : Ideal R) :
    aux_sym_8641 (Ideal.map f I) = aux_sym_8641 I := by
  have hf := ideal_local_ring_le_of_ring_hom_lem f g hgf
  have hg := ideal_local_ring_le_of_ring_hom_lem g f hfg
  have h1 := le_of_ideal_local_ring_lem f hf I
  have h3 := le_of_ideal_local_ring_lem g hg (Ideal.map f I)
  rw [Ideal.map_map, hgf, Ideal.map_id] at h3
  exact le_antisymm h3 h1

theorem comap_eq_of_scheme_sheaf_lem_195 {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (x : X) [IsIso (f.stalkMap x)] :
    aux_sym_9990 (J.comap f) x = aux_sym_9990 J (f.base x) := by
  have hgf : ((inv (f.stalkMap x)).hom).comp ((f.stalkMap x).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  have hfg : ((f.stalkMap x).hom).comp ((inv (f.stalkMap x)).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  simp only [eq_of_sheaf_lem_11]
  rw [comap_of_scheme_sheaf_lem_79]
  exact ideal_eq_of_local_ring_ring_hom_lem _ _ hgf hfg _

theorem of_scheme_sheaf_lem_264 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : AuxNs5124 π Z) (x : X₁) (hx : π.base x ∉ Z.support) :
    IsIso (π.stalkMap x) := by
  have h1 := h.aux_decl_105 Z.support.compl
  rw [scheme_comap_eq_of_sheaf_lem_6 Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.of_scheme_sheaf_lem_145
  have h_step_36207 : IsOpenImmersion (π ∣_ Z.support.compl) := IsOpenImmersion.of_isIso _
  have hxV : x ∈ π ⁻¹ᵁ Z.support.compl := hx
  let y : ↥((π ⁻¹ᵁ Z.support.compl).toScheme) := ⟨x, hxV⟩
  have aux_sym_4074 : IsIso ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := inferInstance
  have h_step_21889 : IsOpenImmersion
      ((π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl) := inferInstance
  have hB : IsIso (((π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl).stalkMap y) :=
    inferInstance
  have hcomp : Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π
      = (π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl :=
    (morphismRestrict_ι π Z.support.compl).symm
  have hA : IsIso ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π).stalkMap y) := by
    rw [hcomp]
    exact hB
  have e2 : (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π).stalkMap y
      = π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
        ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y := Scheme.Hom.stalkMap_comp _ _ _
  have hC : IsIso (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
      ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := by
    rw [e2] at hA
    exact hA
  have hr : π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
      = (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
          ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y)
        ≫ inv ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hfin : IsIso (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)) := by
    rw [hr]
    infer_instance
  exact hfin

namespace SchemeSheafNs2

theorem subset_of_scheme_sheaf_lem_20 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : AuxNs5124 π Z) (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData)
    (μ : ℕ) (hA : schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π)
    (aux_sym_5944 : (Z.support : Set ↥X) ⊆ aux_sym_2398 A μ) :
    aux_sym_2398 A₁ μ ⊆ (⇑π.base) ⁻¹' aux_sym_2398 A μ := by
  intro x hx
  by_cases h_step_48475 : π.base x ∈ Z.support
  · exact aux_sym_5944 h_step_48475
  · have := of_scheme_sheaf_lem_264 π Z hπ x h_step_48475
    have hle : sheafIdealDef (A.comap π) x ≤ sheafIdealDef A₁ x := by
      rw [← hA, eq_of_sheaf_lem_50]
      exact le_trans Ideal.mul_le_inf inf_le_right
    have h2 : aux_sym_9990 A₁ x ≤ aux_sym_9990 (A.comap π) x := le_of_ideal_lem_14 hle
    have h3 : aux_sym_9990 (A.comap π) x = aux_sym_9990 A (π.base x) :=
      comap_eq_of_scheme_sheaf_lem_195 π A x
    show (μ : ℕ∞) ≤ aux_sym_9990 A (π.base x)
    calc (μ : ℕ∞) ≤ aux_sym_9990 A₁ x := hx
      _ ≤ aux_sym_9990 (A.comap π) x := h2
      _ = aux_sym_9990 A (π.base x) := h3

end SchemeSheafNs2

end AuxNs6572
