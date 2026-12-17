import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafListDef_19 (T : AuxNs6492.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base))
    (aux_sym_4484 : B.IdealSheafData) (EB : List B.IdealSheafData),
    (AuxNs6492.mk T.base B pB aux_sym_4484 T.mult EB).AuxNs91 →
    b ≫ T.aux_sym_535 = pB →
    ∀ (Q : Scheme.{u}) (q : Q ⟶ B) (p : Q ⟶ Y), IsPullback q p b g →
    ∀ (A : B.IdealSheafData) (y : ↥Q),
      aux_sym_9990 (A.comap q) y = aux_sym_9990 A (q.base y)

theorem of_scheme_lem_483 (T : AuxNs6492.{u}) (_hT : T.AuxNs91)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] :
    schemeSheafListDef_19 T g := by
  intro B b pB aux_sym_4484 EB hB hcomm Q q p hpb A y
  have : CharZero T.base := hB.charZero
  have : AlgebraicGeometry.Smooth pB := hB.smooth
  have : AlgebraicGeometry.Smooth q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Smooth) hpb.flip inferInstance
  exact aux_sym_7727 T.base pB q A y

theorem of_ring_hom_lem_63 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    (_hT : T.AuxNs91) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    schemeSheafListDef_19 T (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by
  intro B b pB aux_sym_4484 EB hB hcomm Q q p hpb A y
  have h_step_34892 : IsPullback q (p ≫ pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) pB
      (schemeRingHomDef_25 T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
  have he : h_step_34892.isoPullback.hom ≫ pullback.fst pB (schemeRingHomDef_25 T.base L f) = q :=
    h_step_34892.isoPullback_hom_fst
  have : IsOpenImmersion h_step_34892.isoPullback.hom := inferInstance
  have h_step_2030 := hG.fld_576 (AuxNs6492.mk T.base B pB aux_sym_4484 T.mult EB) hB L f A
      (h_step_34892.isoPullback.hom.base y)
  have hq : (pullback.fst pB (schemeRingHomDef_25 T.base L f)).base (h_step_34892.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc aux_sym_9990 (A.comap q) y
      = aux_sym_9990 (A.comap (h_step_34892.isoPullback.hom ≫
          pullback.fst pB (schemeRingHomDef_25 T.base L f))) y := by
        rw [he]
    _ = aux_sym_9990 ((A.comap (pullback.fst pB (schemeRingHomDef_25 T.base L f))).comap
          h_step_34892.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = aux_sym_9990 (A.comap (pullback.fst pB (schemeRingHomDef_25 T.base L f)))
          (h_step_34892.isoPullback.hom.base y) :=
        comap_eq_of_scheme_sheaf_lem_133 _ _ y
    _ = aux_sym_9990 A ((pullback.fst pB (schemeRingHomDef_25 T.base L f)).base
          (h_step_34892.isoPullback.hom.base y)) := h_step_2030
    _ = aux_sym_9990 A (q.base y) := by rw [hq]

end AuxNs6572

end
