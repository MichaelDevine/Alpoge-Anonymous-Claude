import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemesCurvesNs936

universe u

variable {R : Type u} [CommRing R]

def idealSchemeIdealDef_16 (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)

theorem ideal_scheme_eq_lem_60 (I : Ideal R) :
    idealSchemeIdealDef_16 I =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I) := rfl

theorem ideal_scheme_eq_lem_56 (I : Ideal R) :
    (idealSchemeIdealDef_16 I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I :=
  Scheme.IdealSheafData.ideal_scheme_eq_lem_24 _

def idealDef_298 (I : Ideal R) (a : ↥I) :
    CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) ≅
      Γ(idealSchemeIdealDef_6 I, idealDef_34 I a ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).symm ≪≫
    ((idealDef_34 I a).appIso ⊤).symm

theorem scheme_eq_of_ideal_lem_42 (I : Ideal R) (a : ↥I) :
    (idealDef_298 I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).inv ≫
        ((idealDef_34 I a).appIso ⊤).inv := rfl

theorem scheme_eq_of_ideal_lem_2 (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :
    (idealDef_298 I a).hom.hom x =
      ((idealDef_34 I a).appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso
            (CommRingCat.of
              (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).inv.hom x) := rfl

private theorem schemes_curves_eq_of_scheme_lem_856 {Z : Scheme.{u}} {A : CommRingCat.{u}} (U : Z.Opens) (hU : U = ⊤)
    (φ : A ⟶ Γ(Z, U)) (h : (⊤ : Z.Opens) ≤ U) (ψ : A ⟶ Γ(Z, (⊤ : Z.Opens)))
    (hφ : HEq φ ψ) : φ ≫ Z.presheaf.map (homOfLE h).op = ψ := by
  subst hU
  obtain rfl : φ = ψ := eq_of_heq hφ
  rw [show (homOfLE h : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 (⊤ : Z.Opens) from rfl]
  simp

private theorem schemes_curves_eq_lem_2634 {Z S : Scheme.{u}} (f : Z ⟶ S)
    (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  schemes_curves_eq_of_scheme_lem_856 (f ⁻¹ᵁ (⊤ : S.Opens)) (le_antisymm le_top h) (f.app ⊤) h f.appTop HEq.rfl

private theorem schemes_curves_eq_of_scheme_lem_1038 {Z X S : Scheme.{u}} (g : Z ⟶ X)
    [IsOpenImmersion g] (p : X ⟶ S)
    (e : (g ''ᵁ (⊤ : Z.Opens)) ≤ p ⁻¹ᵁ (⊤ : S.Opens)) :
    p.appLE ⊤ (g ''ᵁ ⊤) e ≫ (g.appIso ⊤).hom = (g ≫ p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact schemes_curves_eq_lem_2634 (g ≫ p) _

theorem scheme_eq_of_ideal_lem_30 (I : Ideal R) (a : ↥I) :
    CommRingCat.ofHom (idealDef_158 I a) ≫ (idealDef_298 I a).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (SchemesCurvesNs310.idealDef_60 I).appLE ⊤ (idealDef_34 I a ''ᵁ ⊤)
          (le_top.trans_eq (Scheme.Hom.preimage_top (SchemesCurvesNs310.idealDef_60 I)).symm) := by
  rw [scheme_eq_of_ideal_lem_42, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    schemes_curves_eq_of_scheme_lem_1038, schemes_curves_eq_of_ideal_lem_82, schemes_curves_eq_of_ideal_lem_300]
  exact Scheme.ΓSpecIso_inv_naturality _

theorem ideal_eq_lem_200 (I : Ideal R) (a : ↥I)
    (hW : IsAffineOpen (idealDef_34 I a ''ᵁ ⊤)) :
    ((idealSchemeIdealDef_16 I).comap (SchemesCurvesNs310.idealDef_60 I)).ideal ⟨_, hW⟩ =
      Ideal.span {(idealDef_298 I a).hom.hom (idealDef_158 I a (a : R))} := by
  have hcomp := congrArg CommRingCat.Hom.hom (scheme_eq_of_ideal_lem_30 I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  have key : Ideal.map ((SchemesCurvesNs310.idealDef_60 I).appLE ⊤ (idealDef_34 I a ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (SchemesCurvesNs310.idealDef_60 I)).symm)).hom
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
      = Ideal.span {(idealDef_298 I a).hom.hom (idealDef_158 I a (a : R))} := by
    rw [Ideal.map_map, ← hcomp, ← Ideal.map_map, ideal_eq_lem_132, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealSchemeIdealDef_16 I) (SchemesCurvesNs310.idealDef_60 I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (SchemesCurvesNs310.idealDef_60 I)).symm)]
  rw [ideal_scheme_eq_lem_56]
  exact key

theorem schemes_curves_prop_of_ideal_lem_30 (I : Ideal R) :
    SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (SchemesCurvesNs310.idealDef_60 I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (idealDef_34 I a).base :=
    ⟨(idealDef_62 I).idx x, (idealDef_62 I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a))))).image_of_isOpenImmersion
      (idealDef_34 I a)
  refine ⟨⟨_, hW⟩, (idealDef_298 I a).hom.hom (idealDef_158 I a (a : R)), ?_, ?_,
    ideal_eq_lem_200 I a hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact schemes_curves_mem_lem_52 (idealDef_298 I a) (schemes_curves_mem_of_ideal_lem_76 I a)

end SchemesCurvesNs936
