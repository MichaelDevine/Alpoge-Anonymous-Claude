import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.MatrixLinear.SchemesCurvesNs936IdealAbsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem ideal_le_lem_48 {R S : Type*} [CommRing R] [IsLocalRing R]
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

theorem ideal_eq_lem_322 {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : g.comp f = RingHom.id R) (hfg : f.comp g = RingHom.id S) (I : Ideal R) :
    IsIdealAbsIdealIffPred4 (Ideal.map f I) = IsIdealAbsIdealIffPred4 I := by
  have hf := ideal_le_lem_48 f g hgf
  have hg := ideal_le_lem_48 g f hfg
  have h1 := matrix_linear_le_of_ideal_lem_56 f hf I
  have h3 := matrix_linear_le_of_ideal_lem_56 g hg (Ideal.map f I)
  rw [Ideal.map_map, hgf, Ideal.map_id] at h3
  exact le_antisymm h3 h1

theorem schemes_curves_eq_of_ideal_scheme_lem_958 {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (x : X) [IsIso (f.stalkMap x)] :
    idealIdealDef_62 (J.comap f) x = idealIdealDef_62 J (f.base x) := by
  have hgf : ((inv (f.stalkMap x)).hom).comp ((f.stalkMap x).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  have hfg : ((f.stalkMap x).hom).comp ((inv (f.stalkMap x)).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  simp only [schemes_curves_eq_of_ideal_lem_52]
  rw [schemes_curves_eq_of_ideal_scheme_lem_734]
  exact ideal_eq_lem_322 _ _ hgf hfg _

theorem schemes_curves_prop_of_ideal_supp_lem_86 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : SchemesCurvesNs742 π Z) (x : X₁) (hx : π.base x ∉ Z.support) :
    IsIso (π.stalkMap x) := by
  have h1 := h.core_arithmetic_prop_of_inj_lem Z.support.compl
  rw [supp_scheme_eq_of_ideal_lem Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.schemes_curves_prop_of_ideal_scheme_lem_276
  have h_step_hyp_40996 : IsOpenImmersion (π ∣_ Z.support.compl) := IsOpenImmersion.of_isIso _
  have hxV : x ∈ π ⁻¹ᵁ Z.support.compl := hx
  let y : ↥((π ⁻¹ᵁ Z.support.compl).toScheme) := ⟨x, hxV⟩
  have det_eq_lem_132 : IsIso ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := inferInstance
  have h_step_hyp_24736 : IsOpenImmersion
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

namespace SchemesCurvesNs22

theorem schemes_curves_subset_of_ideal_supp_lem_2 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData)
    (μ : ℕ) (hA : idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π)
    (IsConvexMeasureExistsPred82 : (Z.support : Set ↥X) ⊆ IsIdealAbsIdealIffPred2 A μ) :
    IsIdealAbsIdealIffPred2 A₁ μ ⊆ (⇑π.base) ⁻¹' IsIdealAbsIdealIffPred2 A μ := by
  intro x hx
  by_cases h_step_hyp_54742 : π.base x ∈ Z.support
  · exact IsConvexMeasureExistsPred82 h_step_hyp_54742
  · have := schemes_curves_prop_of_ideal_supp_lem_86 π Z hπ x h_step_hyp_54742
    have hle : IsIdealPrimeAbsExistsPred4 (A.comap π) x ≤ IsIdealPrimeAbsExistsPred4 A₁ x := by
      rw [← hA, schemes_curves_eq_of_ideal_lem_438]
      exact le_trans Ideal.mul_le_inf inf_le_right
    have h2 : idealIdealDef_62 A₁ x ≤ idealIdealDef_62 (A.comap π) x := ideal_abs_le_lem hle
    have h3 : idealIdealDef_62 (A.comap π) x = idealIdealDef_62 A (π.base x) :=
      schemes_curves_eq_of_ideal_scheme_lem_958 π A x
    show (μ : ℕ∞) ≤ idealIdealDef_62 A (π.base x)
    calc (μ : ℕ∞) ≤ idealIdealDef_62 A₁ x := hx
      _ ≤ idealIdealDef_62 (A.comap π) x := h2
      _ = idealIdealDef_62 A (π.base x) := h3

end SchemesCurvesNs22

end SchemesCurvesNs936
