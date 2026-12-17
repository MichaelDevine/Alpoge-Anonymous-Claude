import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Polynomial.PolySubmoduleLinearMapMem
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace AuxNs6572

universe u

variable {R : Type u} [CommRing R]

def schemeSheafIdealDef_3 (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)

theorem scheme_sheaf_lem_18 (I : Ideal R) :
    schemeSheafIdealDef_3 I =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I) := rfl

theorem scheme_ideal_lem_2 (I : Ideal R) :
    (schemeSheafIdealDef_3 I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I :=
  Scheme.IdealSheafData.eq_of_scheme_ideal_lem_7 _

def schemeIdealDef_6 (I : Ideal R) (a : ↥I) :
    CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) ≅
      Γ(schemeIdealDef_5 I, schemeIdealDef I a ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).symm ≪≫
    ((schemeIdealDef I a).appIso ⊤).symm

theorem scheme_of_ideal_lem_3 (I : Ideal R) (a : ↥I) :
    (schemeIdealDef_6 I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).inv ≫
        ((schemeIdealDef I a).appIso ⊤).inv := rfl

theorem scheme_of_ideal_lem (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :
    (schemeIdealDef_6 I a).hom.hom x =
      ((schemeIdealDef I a).appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso
            (CommRingCat.of
              (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).inv.hom x) := rfl

private theorem eq_of_scheme_lem_385 {Z : Scheme.{u}} {A : CommRingCat.{u}} (U : Z.Opens) (hU : U = ⊤)
    (φ : A ⟶ Γ(Z, U)) (h : (⊤ : Z.Opens) ≤ U) (ψ : A ⟶ Γ(Z, (⊤ : Z.Opens)))
    (hφ : HEq φ ψ) : φ ≫ Z.presheaf.map (homOfLE h).op = ψ := by
  subst hU
  obtain rfl : φ = ψ := eq_of_heq hφ
  rw [show (homOfLE h : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 (⊤ : Z.Opens) from rfl]
  simp

private theorem aux_eq_lem_10738 {Z S : Scheme.{u}} (f : Z ⟶ S)
    (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  eq_of_scheme_lem_385 (f ⁻¹ᵁ (⊤ : S.Opens)) (le_antisymm le_top h) (f.app ⊤) h f.appTop HEq.rfl

private theorem eq_of_scheme_lem_464 {Z X S : Scheme.{u}} (g : Z ⟶ X)
    [IsOpenImmersion g] (p : X ⟶ S)
    (e : (g ''ᵁ (⊤ : Z.Opens)) ≤ p ⁻¹ᵁ (⊤ : S.Opens)) :
    p.appLE ⊤ (g ''ᵁ ⊤) e ≫ (g.appIso ⊤).hom = (g ≫ p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact aux_eq_lem_10738 (g ≫ p) _

theorem scheme_of_ideal_lem_2 (I : Ideal R) (a : ↥I) :
    CommRingCat.ofHom (ringHomDef_81 I a) ≫ (schemeIdealDef_6 I a).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (SchemePolyNs.schemeIdealRingHomDef I).appLE ⊤ (schemeIdealDef I a ''ᵁ ⊤)
          (le_top.trans_eq (Scheme.Hom.preimage_top (SchemePolyNs.schemeIdealRingHomDef I)).symm) := by
  rw [scheme_of_ideal_lem_3, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    eq_of_scheme_lem_464, scheme_alg_hom_of_ideal_lem, alg_hom_of_ideal_lem_3]
  exact Scheme.ΓSpecIso_inv_naturality _

theorem ideal_comap_lem (I : Ideal R) (a : ↥I)
    (hW : IsAffineOpen (schemeIdealDef I a ''ᵁ ⊤)) :
    ((schemeSheafIdealDef_3 I).comap (SchemePolyNs.schemeIdealRingHomDef I)).ideal ⟨_, hW⟩ =
      Ideal.span {(schemeIdealDef_6 I a).hom.hom (ringHomDef_81 I a (a : R))} := by
  have hcomp := congrArg CommRingCat.Hom.hom (scheme_of_ideal_lem_2 I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  have key : Ideal.map ((SchemePolyNs.schemeIdealRingHomDef I).appLE ⊤ (schemeIdealDef I a ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (SchemePolyNs.schemeIdealRingHomDef I)).symm)).hom
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
      = Ideal.span {(schemeIdealDef_6 I a).hom.hom (ringHomDef_81 I a (a : R))} := by
    rw [Ideal.map_map, ← hcomp, ← Ideal.map_map, ideal_eq_lem_19, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (schemeSheafIdealDef_3 I) (SchemePolyNs.schemeIdealRingHomDef I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (SchemePolyNs.schemeIdealRingHomDef I)).symm)]
  rw [scheme_ideal_lem_2]
  exact key

theorem aux_sym_1551 (I : Ideal R) :
    AuxNs5008 ((schemeSheafIdealDef_3 I).comap (SchemePolyNs.schemeIdealRingHomDef I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (schemeIdealDef I a).base :=
    ⟨(idealDef_25 I).idx x, (idealDef_25 I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a))))).image_of_isOpenImmersion
      (schemeIdealDef I a)
  refine ⟨⟨_, hW⟩, (schemeIdealDef_6 I a).hom.hom (ringHomDef_81 I a (a : R)), ?_, ?_,
    ideal_comap_lem I a hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact aux_mem_lem_282 (schemeIdealDef_6 I a) (mem_of_ideal_lem_39 I a)

end AuxNs6572
